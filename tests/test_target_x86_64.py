"""End-to-end & fail-closed tests for Linux x86-64 target machine-code verification (#203).

Tests BOTH real Clang 22.1.8 (C++23) AND real rustc 1.99 object code emission
and LLVM IR refinement across `dev` (-O0) and `release` (-O2), replaying
IR-bound & machine-code-bound AnTT obligations through BOTH AnTT kernels
(`antt check src` + `antt-core --kernel both`) with ZERO `--allow-axioms` and
ZERO `--allow-holes`.
"""

from __future__ import annotations

from dataclasses import replace
import hashlib
from pathlib import Path
import struct
import tempfile
import unittest

from cpp_contracts.executable.llvm_ir import (
    buf_append_spec,
    check_correspondence,
    scalar_convert_add_spec,
    slice_lookup_spec,
)
from cpp_contracts.executable.target_x86_64 import (
    DecodeError,
    ElfFunctionSymbol,
    ElfObjectArtifact,
    ElfObjectError,
    ElfRelocation,
    RUST_CHECKED_OF_FIXTURE,
    TargetExtractionOutput,
    X86ProofReplayError,
    attach_x86_dual_kernel_replay,
    check_x86_64_refinement,
    decode_function_bytes,
    extract_target_artifacts,
    extract_target_features_from_ir,
    extract_target_validation_fixture,
    generate_x86_antt_obligations,
    make_target_profile,
    parse_elf64_object_bytes,
    target_spec_for,
    validate_x86_64_evidence,
    verify_x86_antt_obligations,
)


def _patch_function_bytes(
    elf_obj: ElfObjectArtifact,
    symbol_name: str,
    new_bytes: bytes,
    *,
    relocations: tuple[ElfRelocation, ...] | None = None,
) -> ElfObjectArtifact:
    """Return a copy of `elf_obj` with mutated raw machine bytes (and optional relocations) for `symbol_name`."""
    orig = elf_obj.get_function(symbol_name)
    new_fn = ElfFunctionSymbol(
        name=orig.name,
        section_name=orig.section_name,
        section_index=orig.section_index,
        offset_in_section=orig.offset_in_section,
        file_offset=orig.file_offset,
        size=len(new_bytes),
        binding=orig.binding,
        visibility=orig.visibility,
        raw_bytes=new_bytes,
        bytes_sha256=hashlib.sha256(new_bytes).hexdigest(),
        relocations=orig.relocations if relocations is None else relocations,
    )
    new_funcs = dict(elf_obj.functions)
    new_funcs[symbol_name] = new_fn
    new_sha = hashlib.sha256(elf_obj.object_sha256.encode() + new_bytes).hexdigest()
    return replace(elf_obj, functions=new_funcs, object_sha256=new_sha)


class TestTargetX86_64Verification(unittest.TestCase):
    """Real toolchain + dual-kernel AnTT verification across C++23 and Rust."""

    _tmp_ctx: tempfile.TemporaryDirectory[str]
    _work_dir: Path
    _fixtures: dict[tuple[str, str], TargetExtractionOutput]
    _rust_of_fixture: TargetExtractionOutput

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp_ctx = tempfile.TemporaryDirectory(prefix="cpp_contracts_203_")
        cls._work_dir = Path(cls._tmp_ctx.name)
        cls._fixtures = {}
        for lang in ("cpp", "rust"):
            for prof in ("dev", "release"):
                cls._fixtures[(lang, prof)] = extract_target_validation_fixture(
                    cls._work_dir / f"{lang}_{prof}",
                    language=lang,
                    profile_id=prof,
                )
        of_src = cls._work_dir / "rust_checked_of.rs"
        of_src.write_text(RUST_CHECKED_OF_FIXTURE)
        cls._rust_of_fixture = extract_target_artifacts(
            of_src,
            cls._work_dir / "rust_of_release",
            profile=make_target_profile("rust", "release"),
            stem="rust_checked_of",
        )

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp_ctx.cleanup()

    def _run_full_verified(
        self,
        ext: TargetExtractionOutput,
        scenario: str,
        *,
        symbol_name: str | None = None,
        source_status: str = "unproved",
        llvm_status: str = "unproved",
    ) -> tuple[dict, object, object]:
        spec = target_spec_for(
            scenario,
            ext.profile.language,
            ext.profile.profile_id,
            symbol_name=symbol_name,
            declared_features=ext.target_features,
            source_correspondence_status=source_status,
            llvm_ir_correspondence_status=llvm_status,
        )
        res = check_x86_64_refinement(
            ext.llvm_module,
            ext.elf_object,
            spec,
            target_cpu=ext.target_cpu,
            target_features=ext.target_features,
            extraction_receipt=ext.receipt,
        )
        self.assertEqual(res.x86_64_refinement, "proved", f"{scenario} ({ext.profile.language}/{ext.profile.profile_id}) failed: {res.violations} {res.unsupported_constructs}")
        self.assertEqual(res.dual_kernel_replay, "unproved")
        self.assertEqual(res.overall_outcome, "unproved")
        self.assertFalse(res.progress["discharged_by_safety"])
        self.assertTrue(res.progress["acyclic_cfg_proved"])

        proof_dir = self._work_dir / f"proof_{ext.profile.language}_{ext.profile.profile_id}_{spec.symbol_name}_{id(res)}"
        gen = generate_x86_antt_obligations(res, spec, proof_dir)
        receipt = verify_x86_antt_obligations(gen)
        self.assertEqual(receipt.status, "proved", f"AnTT dual-kernel failed:\n{receipt.elaboration_log}\n{receipt.kernel_log}")
        self.assertEqual(receipt.kernel_mode, "both")
        self.assertTrue(receipt.axioms_none)
        self.assertTrue(receipt.holes_zero)
        self.assertIn("kernel: new", receipt.kernel_log)
        self.assertIn("kernel: proved", receipt.kernel_log)
        self.assertIn("axioms: none", receipt.kernel_log)
        self.assertIn("0 with holes", receipt.elaboration_log)

        evidence = attach_x86_dual_kernel_replay(res, receipt)
        fn_sym = ext.elf_object.get_function(spec.symbol_name)
        ok, errs = validate_x86_64_evidence(
            evidence,
            expected_symbol=spec.symbol_name,
            expected_object_sha256=ext.elf_object.object_sha256,
            expected_symbol_bytes_sha256=fn_sym.bytes_sha256,
            expected_llvm_ir_sha256=ext.llvm_module.raw_sha256,
            expected_target_features=ext.target_features,
        )
        self.assertTrue(ok, f"validate_x86_64_evidence rejected valid evidence: {errs}")
        return evidence, res, receipt

    # ------------------------------------------------------------------
    # Positive End-to-End Tests (Real clang++ & rustc -> .ll + .o -> AnTT both kernels)
    # ------------------------------------------------------------------

    def test_01_extraction_receipts_and_elf64_parsing(self) -> None:
        for (lang, prof), ext in self._fixtures.items():
            self.assertEqual(ext.receipt["evidence_kind"], "x86_64-compilation-extraction-only")
            self.assertEqual(ext.elf_object.machine, 62)
            self.assertFalse(ext.elf_object.executable_stack)
            for sym in ("scalar_convert_add", "signed_add_checked", "slice_lookup", "buf_append", "spill_and_call"):
                fn = ext.elf_object.get_function(sym)
                self.assertGreater(fn.size, 0, f"{lang}/{prof}/{sym} empty")
            # Compilation/extraction receipt alone MUST be rejected as preservation evidence!
            ok, errs = validate_x86_64_evidence(ext.receipt)
            self.assertFalse(ok)
            self.assertTrue(any("not accepted" in e for e in errs))

    def test_02_scalar_convert_add_all_profiles_and_201_composition(self) -> None:
        for (lang, prof), ext in self._fixtures.items():
            # Also verify #201 LLVM IR correspondence directly on the SAME emitted .ll!
            ir_spec = scalar_convert_add_spec(lang, prof)
            ir_res = check_correspondence(ir_spec, ext.llvm_module)
            self.assertEqual(ir_res.llvm_refinement, "proved", f"#201 IR check failed for {lang}/{prof}: {ir_res.violations}")

            ev, _res, _rcpt = self._run_full_verified(
                ext, "scalar_convert_add", source_status="unproved", llvm_status=ir_res.llvm_refinement
            )
            # Stage separation: upstream source_correspondence is still unproved -> overall MUST be conditional!
            self.assertEqual(ev["source_correspondence"], "unproved")
            self.assertEqual(ev["llvm_ir_correspondence"], "proved")
            self.assertEqual(ev["x86_64_refinement"], "proved")
            self.assertEqual(ev["dual_kernel_replay"], "proved")
            self.assertEqual(ev["overall_outcome"], "conditional")

            # When upstream source AND llvm_ir are both proved and 0 external relocations exist -> overall is proved!
            ev_full, _, _ = self._run_full_verified(
                ext, "scalar_convert_add", source_status="proved", llvm_status="proved"
            )
            self.assertEqual(ev_full["overall_outcome"], "proved")

    def test_03_signed_add_checked_all_profiles_and_of_flag(self) -> None:
        for (lang, prof), ext in self._fixtures.items():
            ev, res, _ = self._run_full_verified(ext, "signed_add_checked")
            self.assertEqual(res.extracted_facts.extracted_out_store_width, 4)
            self.assertEqual(ev["overall_outcome"], "conditional")

        # Also verify Rust `a.checked_add(b)` at -O2 lowering directly to `addl` + `jo` (OF flag!)
        fn_sym = self._rust_of_fixture.elf_object.get_function("signed_add_checked_of")
        decoded = decode_function_bytes(fn_sym.raw_bytes, relocations=fn_sym.relocations, declared_features=self._rust_of_fixture.target_features)
        self.assertTrue(any(i.mnemonic == "jcc" and i.cond == "o" for i in decoded.instructions), "expected `jo` instruction for checked_add")
        ev_of, res_of, _ = self._run_full_verified(
            self._rust_of_fixture, "signed_add_checked", symbol_name="signed_add_checked_of"
        )
        self.assertEqual(res_of.extracted_facts.extracted_out_store_width, 4)
        self.assertEqual(ev_of["x86_64_refinement"], "proved")

    def test_04_slice_lookup_all_profiles(self) -> None:
        for (lang, prof), ext in self._fixtures.items():
            ir_spec = slice_lookup_spec(lang, prof)
            ir_res = check_correspondence(ir_spec, ext.llvm_module)
            self.assertEqual(ir_res.llvm_refinement, "proved", f"#201 IR check failed for {lang}/{prof}: {ir_res.violations}")

            ev, res, _ = self._run_full_verified(ext, "slice_lookup", llvm_status=ir_res.llvm_refinement)
            self.assertEqual(res.extracted_facts.extracted_cmp_pred, "ult")
            self.assertEqual(res.extracted_facts.extracted_ext_kind, "zero")
            if lang == "rust" and prof == "dev":
                # Rust -O0 emits a dead panic_null_pointer_dereference call: proved unreachable AND recorded!
                dead_panics = [r for r in res.unresolved_relocations if r.classification == "dead-panic-call"]
                self.assertGreaterEqual(len(dead_panics), 1, "expected dead Rust -O0 panic relocation to be recorded")
            self.assertEqual(ev["overall_outcome"], "conditional")

    def test_05_buf_append_all_profiles(self) -> None:
        for (lang, prof), ext in self._fixtures.items():
            ir_spec = buf_append_spec(lang, prof)
            ir_res = check_correspondence(ir_spec, ext.llvm_module)
            self.assertEqual(ir_res.llvm_refinement, "proved", f"#201 IR check failed for {lang}/{prof}: {ir_res.violations}")

            ev, res, _ = self._run_full_verified(ext, "buf_append", llvm_status=ir_res.llvm_refinement)
            self.assertEqual(res.extracted_facts.extracted_cmp_pred, "ult")
            self.assertEqual(res.extracted_facts.extracted_byte_store_width, 1)
            self.assertEqual(res.extracted_facts.extracted_len_store_width, 8)
            if lang == "rust" and prof == "dev":
                dead_panics = [r for r in res.unresolved_relocations if r.classification == "dead-panic-call"]
                self.assertGreaterEqual(len(dead_panics), 2, "expected null-deref and add-overflow dead panic relocations")
            self.assertEqual(ev["overall_outcome"], "conditional")

    def test_06_spill_and_call_relocations_and_stack_alignment(self) -> None:
        for (lang, prof), ext in self._fixtures.items():
            # Even if upstream source & llvm_ir were both proved, unresolved external_sink linkage keeps outcome conditional!
            ev, res, _ = self._run_full_verified(
                ext, "spill_and_call", source_status="proved", llvm_status="proved"
            )
            self.assertEqual(res.extracted_facts.callee_saved_mask, 63)
            self.assertEqual(res.extracted_facts.rsp_delta_at_ret, 0)
            self.assertTrue(res.extracted_facts.call_stack_aligned_all)
            self.assertEqual(len(res.extracted_facts.call_rsp_sub_values), 2)
            ext_relocs = [r for r in res.unresolved_relocations if r.classification == "external-call"]
            self.assertGreaterEqual(len(ext_relocs), 1)
            self.assertTrue(all(r.symbol_name == "external_sink" and r.linkage_required for r in ext_relocs))
            self.assertEqual(ev["overall_outcome"], "conditional")
            self.assertTrue(ev["progress"]["requires_callee_termination"])

    # ------------------------------------------------------------------
    # Fail-Closed Negative Controls (BOTH Python checker AND real dual-kernel AnTT reject!)
    # ------------------------------------------------------------------

    def test_07_negative_mutated_branch_slice_lookup_and_buf_append_and_signed(self) -> None:
        # 1. slice_lookup C++ -O2: mutate `jae` (0x73) -> `ja` (0x77, off-by-one idx <= len!)
        ext = self._fixtures[("cpp", "release")]
        orig = ext.elf_object.get_function("slice_lookup").raw_bytes
        idx_jae = orig.index(b"\x73\x04")
        mut_bytes = orig[:idx_jae] + b"\x77\x04" + orig[idx_jae + 2 :]
        mut_elf = _patch_function_bytes(ext.elf_object, "slice_lookup", mut_bytes)
        spec = target_spec_for("slice_lookup", "cpp", "release", declared_features=ext.target_features)
        res = check_x86_64_refinement(ext.llvm_module, mut_elf, spec, target_features=ext.target_features)
        self.assertEqual(res.x86_64_refinement, "violated")
        self.assertEqual(res.extracted_facts.extracted_cmp_pred, "ule")
        # Probe REAL dual-kernel AnTT with the mutated extracted facts -> MUST REJECT!
        gen = generate_x86_antt_obligations(res, spec, self._work_dir / "neg_branch_slice", allow_violated_probe=True)
        rcpt = verify_x86_antt_obligations(gen)
        self.assertNotEqual(rcpt.status, "proved")

        # 2. buf_append C++ -O2: mutate `jae` (0x73) -> `jb` (0x72, inverted!)
        orig_b = ext.elf_object.get_function("buf_append").raw_bytes
        idx_b = orig_b.index(b"\x73\x0b")
        mut_b = orig_b[:idx_b] + b"\x72\x0b" + orig_b[idx_b + 2 :]
        mut_elf_b = _patch_function_bytes(ext.elf_object, "buf_append", mut_b)
        spec_b = target_spec_for("buf_append", "cpp", "release", declared_features=ext.target_features)
        res_b = check_x86_64_refinement(ext.llvm_module, mut_elf_b, spec_b, target_features=ext.target_features)
        self.assertEqual(res_b.x86_64_refinement, "violated")
        gen_b = generate_x86_antt_obligations(res_b, spec_b, self._work_dir / "neg_branch_buf", allow_violated_probe=True)
        rcpt_b = verify_x86_antt_obligations(gen_b)
        self.assertNotEqual(rcpt_b.status, "proved")

        # 3. signed_add_checked C++ -O2: mutate `jne` (0x75) -> `je` (0x74, inverted overflow check!)
        orig_s = ext.elf_object.get_function("signed_add_checked").raw_bytes
        idx_s = orig_s.index(b"\x75\x04")
        mut_s = orig_s[:idx_s] + b"\x74\x04" + orig_s[idx_s + 2 :]
        mut_elf_s = _patch_function_bytes(ext.elf_object, "signed_add_checked", mut_s)
        spec_s = target_spec_for("signed_add_checked", "cpp", "release", declared_features=ext.target_features)
        res_s = check_x86_64_refinement(ext.llvm_module, mut_elf_s, spec_s, target_features=ext.target_features)
        self.assertEqual(res_s.x86_64_refinement, "violated")
        gen_s = generate_x86_antt_obligations(res_s, spec_s, self._work_dir / "neg_branch_signed", allow_violated_probe=True)
        rcpt_s = verify_x86_antt_obligations(gen_s)
        self.assertNotEqual(rcpt_s.status, "proved")

    def test_08_negative_mutated_calling_convention_and_clobbered_callee_saved_and_stack(self) -> None:
        ext = self._fixtures[("cpp", "release")]

        # 1. Swap arg registers in slice_lookup: `cmpq %rsi, %rdx` (48 39 f2) -> `cmpq %rdx, %rsi` (48 39 d6)
        orig_sl = ext.elf_object.get_function("slice_lookup").raw_bytes
        self.assertIn(b"\x48\x39\xf2", orig_sl)
        mut_sl = orig_sl.replace(b"\x48\x39\xf2", b"\x48\x39\xd6", 1)
        mut_elf = _patch_function_bytes(ext.elf_object, "slice_lookup", mut_sl)
        spec_sl = target_spec_for("slice_lookup", "cpp", "release", declared_features=ext.target_features)
        res_sl = check_x86_64_refinement(ext.llvm_module, mut_elf, spec_sl, target_features=ext.target_features)
        self.assertEqual(res_sl.x86_64_refinement, "violated")
        gen_sl = generate_x86_antt_obligations(res_sl, spec_sl, self._work_dir / "neg_abi_swap", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_sl).status, "proved")

        # 2. Wrong arg register in scalar_convert_add: `leal (%rdi,%rdx), %eax` (8d 04 17) instead of (%rdi,%rsi) (8d 04 37)
        mut_sc = b"\x8d\x04\x17\xc3"
        mut_elf_sc = _patch_function_bytes(ext.elf_object, "scalar_convert_add", mut_sc)
        spec_sc = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=ext.target_features)
        res_sc = check_x86_64_refinement(ext.llvm_module, mut_elf_sc, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_sc.x86_64_refinement, "violated")

        # 3. Clobber callee-saved `rbx` in scalar_convert_add: `xorl %ebx, %ebx` (31 db) + `leal (%rdi,%rsi), %eax; ret`
        mut_clobber = b"\x31\xdb\x8d\x04\x37\xc3"
        mut_elf_cl = _patch_function_bytes(ext.elf_object, "scalar_convert_add", mut_clobber)
        res_cl = check_x86_64_refinement(ext.llvm_module, mut_elf_cl, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_cl.x86_64_refinement, "violated")
        self.assertNotEqual(res_cl.extracted_facts.callee_saved_mask, 63)
        gen_cl = generate_x86_antt_obligations(res_cl, spec_sc, self._work_dir / "neg_callee_saved", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_cl).status, "proved")

        # 4. Unaligned stack at `call` in spill_and_call: replace `pushq %rax` (50) with `nop` (90) and `addq $8, %rsp` with nops!
        orig_sp = ext.elf_object.get_function("spill_and_call")
        b_sp = bytearray(orig_sp.raw_bytes)
        # In C++ -O2 spill_and_call: offset 7 is `pushq %rax` (0x50) for 16-byte stack alignment!
        idx_push_rax = b_sp.index(0x50)
        b_sp[idx_push_rax] = 0x90  # nop -> rsp is now 8 mod 16 at call!
        mut_elf_sp = _patch_function_bytes(ext.elf_object, "spill_and_call", bytes(b_sp))
        spec_sp = target_spec_for("spill_and_call", "cpp", "release", declared_features=ext.target_features)
        res_sp = check_x86_64_refinement(ext.llvm_module, mut_elf_sp, spec_sp, target_features=ext.target_features)
        self.assertEqual(res_sp.x86_64_refinement, "violated")
        self.assertTrue(any("mod 16" in v for v in res_sp.violations))

        # 5. Unbalanced stack at `ret`: `subq $8, %rsp; leal (%rdi,%rsi), %eax; ret`
        mut_unbal = b"\x48\x83\xec\x08\x8d\x04\x37\xc3"
        mut_elf_ub = _patch_function_bytes(ext.elf_object, "scalar_convert_add", mut_unbal)
        res_ub = check_x86_64_refinement(ext.llvm_module, mut_elf_ub, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_ub.x86_64_refinement, "violated")
        self.assertEqual(res_ub.extracted_facts.rsp_delta_at_ret, -8)
        gen_ub = generate_x86_antt_obligations(res_ub, spec_sc, self._work_dir / "neg_unbal_rsp", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_ub).status, "proved")

    def test_09_negative_mutated_store_widths(self) -> None:
        ext = self._fixtures[("cpp", "release")]

        # 1. signed_add_checked: mutate 4-byte `movl %ecx, (%rdx)` (89 0a) -> 8-byte `movq %rcx, (%rdx)` (48 89 0a)
        # Keep branch displacement intact by putting REX.W in front and adjusting `jne +4` -> `jne +5`
        orig_s = ext.elf_object.get_function("signed_add_checked").raw_bytes
        mut_s = orig_s.replace(b"\x75\x04\x89\x0a", b"\x75\x05\x48\x89\x0a", 1)
        self.assertNotEqual(mut_s, orig_s)
        mut_elf_s = _patch_function_bytes(ext.elf_object, "signed_add_checked", mut_s)
        spec_s = target_spec_for("signed_add_checked", "cpp", "release", declared_features=ext.target_features)
        res_s = check_x86_64_refinement(ext.llvm_module, mut_elf_s, spec_s, target_features=ext.target_features)
        self.assertEqual(res_s.x86_64_refinement, "violated")
        self.assertEqual(res_s.extracted_facts.extracted_out_store_width, 8)
        gen_s = generate_x86_antt_obligations(res_s, spec_s, self._work_dir / "neg_width_signed", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_s).status, "proved")

        # 2. buf_append: mutate 8-byte `incq 0x8(%rdi)` (48 ff 47 08) -> 4-byte `incl 0x8(%rdi)` (90 ff 47 08)
        orig_b = ext.elf_object.get_function("buf_append").raw_bytes
        self.assertIn(b"\x48\xff\x47\x08", orig_b)
        mut_b_len = orig_b.replace(b"\x48\xff\x47\x08", b"\x90\xff\x47\x08", 1)
        mut_elf_bl = _patch_function_bytes(ext.elf_object, "buf_append", mut_b_len)
        spec_b = target_spec_for("buf_append", "cpp", "release", declared_features=ext.target_features)
        res_bl = check_x86_64_refinement(ext.llvm_module, mut_elf_bl, spec_b, target_features=ext.target_features)
        self.assertEqual(res_bl.x86_64_refinement, "violated")
        self.assertEqual(res_bl.extracted_facts.extracted_len_store_width, 4)
        gen_bl = generate_x86_antt_obligations(res_bl, spec_b, self._work_dir / "neg_width_buflen", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_bl).status, "proved")

        # 3. buf_append: mutate 1-byte `movb %sil, (%rdx,%rax)` (40 88 34 02) -> 2-byte `movw %si, (%rdx,%rax)` (66 89 34 02)
        self.assertIn(b"\x40\x88\x34\x02", orig_b)
        mut_b_byte = orig_b.replace(b"\x40\x88\x34\x02", b"\x66\x89\x34\x02", 1)
        mut_elf_bb = _patch_function_bytes(ext.elf_object, "buf_append", mut_b_byte)
        res_bb = check_x86_64_refinement(ext.llvm_module, mut_elf_bb, spec_b, target_features=ext.target_features)
        self.assertEqual(res_bb.x86_64_refinement, "violated")
        self.assertEqual(res_bb.extracted_facts.extracted_byte_store_width, 2)
        gen_bb = generate_x86_antt_obligations(res_bb, spec_b, self._work_dir / "neg_width_bufbyte", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_bb).status, "proved")

    def test_10_negative_signed_vs_unsigned_extension_mismatch(self) -> None:
        ext = self._fixtures[("cpp", "release")]

        # 1. slice_lookup: mutate `movzbl (%rdi,%rdx), %eax` (0f b6 04 17) -> `movsbl (%rdi,%rdx), %eax` (0f be 04 17)
        orig_sl = ext.elf_object.get_function("slice_lookup").raw_bytes
        self.assertIn(b"\x0f\xb6\x04\x17", orig_sl)
        mut_sl = orig_sl.replace(b"\x0f\xb6\x04\x17", b"\x0f\xbe\x04\x17", 1)
        mut_elf = _patch_function_bytes(ext.elf_object, "slice_lookup", mut_sl)
        spec_sl = target_spec_for("slice_lookup", "cpp", "release", declared_features=ext.target_features)
        res_sl = check_x86_64_refinement(ext.llvm_module, mut_elf, spec_sl, target_features=ext.target_features)
        self.assertEqual(res_sl.x86_64_refinement, "violated")
        self.assertEqual(res_sl.extracted_facts.extracted_ext_kind, "sign")
        gen_sl = generate_x86_antt_obligations(res_sl, spec_sl, self._work_dir / "neg_ext_movsbl", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_sl).status, "proved")

        # 2. scalar_convert_add: add `movslq %eax, %rax` (48 63 c0) after `leal (%rdi,%rsi), %eax`
        mut_sc = b"\x8d\x04\x37\x48\x63\xc0\xc3"
        mut_elf_sc = _patch_function_bytes(ext.elf_object, "scalar_convert_add", mut_sc)
        spec_sc = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=ext.target_features)
        res_sc = check_x86_64_refinement(ext.llvm_module, mut_elf_sc, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_sc.x86_64_refinement, "violated")
        self.assertEqual(res_sc.extracted_facts.extracted_ext_kind, "sign")
        gen_sc = generate_x86_antt_obligations(res_sc, spec_sc, self._work_dir / "neg_ext_movslq", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_sc).status, "proved")

    def test_11_negative_unadvertised_features_unknown_opcode_loops_indirect_and_relocs(self) -> None:
        ext = self._fixtures[("cpp", "release")]
        spec_sc = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=ext.target_features)

        # 1. Inject `endbr64` (F3 0F 1E FA) WITHOUT "ibt" in declared_features -> violated!
        endbr_bytes = b"\xf3\x0f\x1e\xfa\x8d\x04\x37\xc3"
        mut_ibt = _patch_function_bytes(ext.elf_object, "scalar_convert_add", endbr_bytes)
        res_no_ibt = check_x86_64_refinement(ext.llvm_module, mut_ibt, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_no_ibt.x86_64_refinement, "violated")
        self.assertTrue(any("unadvertised" in v for v in res_no_ibt.violations))
        gen_ibt = generate_x86_antt_obligations(res_no_ibt, spec_sc, self._work_dir / "neg_unadv_ibt", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_ibt).status, "proved")
        # Positive control: WITH "ibt" explicitly declared, `endbr64` succeeds!
        feats_with_ibt = tuple(sorted(set(ext.target_features) | {"ibt"}))
        spec_ibt = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=feats_with_ibt)
        res_with_ibt = check_x86_64_refinement(ext.llvm_module, mut_ibt, spec_ibt, target_features=feats_with_ibt)
        self.assertEqual(res_with_ibt.x86_64_refinement, "proved")

        # 2. Inject VEX/AVX instruction (`c5 f8 77` = vzeroupper) -> violated (unadvertised 'avx')!
        mut_avx = _patch_function_bytes(ext.elf_object, "scalar_convert_add", b"\xc5\xf8\x77\x8d\x04\x37\xc3")
        res_avx = check_x86_64_refinement(ext.llvm_module, mut_avx, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_avx.x86_64_refinement, "violated")
        self.assertTrue(any("avx" in v for v in res_avx.violations))

        # 2b. Inject `cmove %esi, %eax` (0f 44 c6) when "cmov" is REMOVED from declared_features -> violated!
        cmov_bytes = b"\x39\xf7\x8d\x04\x37\x0f\x44\xc6\xc3"
        feats_no_cmov = tuple(f for f in ext.target_features if f != "cmov")
        spec_no_cmov = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=feats_no_cmov)
        mut_cmov = _patch_function_bytes(ext.elf_object, "scalar_convert_add", cmov_bytes)
        res_no_cmov = check_x86_64_refinement(ext.llvm_module, mut_cmov, spec_no_cmov, target_features=feats_no_cmov)
        self.assertEqual(res_no_cmov.x86_64_refinement, "violated")
        self.assertTrue(any("cmov" in v for v in res_no_cmov.violations))

        # 2c. Stray/unattached relocation on non-relocatable instruction (`leal`) -> DecodeError!
        stray_reloc = ElfRelocation(
            offset_in_function=0,
            section_offset=0,
            r_type=4,
            r_type_name="R_X86_64_PLT32",
            symbol_index=99,
            symbol_name="stray_sym",
            symbol_bind="GLOBAL",
            symbol_type="NOTYPE",
            symbol_section=None,
            is_undefined=True,
            addend=-4,
        )
        with self.assertRaises(DecodeError):
            decode_function_bytes(b"\x8d\x04\x37\xc3", relocations=(stray_reloc,))

        # 2d. LLVM IR drift vs object code (mutated IR replaces `add` with `sub`) -> violated!
        from cpp_contracts.executable.llvm_ir import parse_llvm_ir
        drifted_ir_text = ext.llvm_ir_text.replace("add i32", "sub i32", 1)
        self.assertNotEqual(drifted_ir_text, ext.llvm_ir_text)
        drifted_mod = parse_llvm_ir(drifted_ir_text)
        res_drift = check_x86_64_refinement(drifted_mod, ext.elf_object, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_drift.x86_64_refinement, "violated")
        self.assertTrue(any("symbolic IR-to-x86-64 mismatch" in v for v in res_drift.violations))

        # 3. Unknown opcode (`0f 06` = clts) -> unsupported!
        mut_unk = _patch_function_bytes(ext.elf_object, "scalar_convert_add", b"\x0f\x06\xc3")
        res_unk = check_x86_64_refinement(ext.llvm_module, mut_unk, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_unk.x86_64_refinement, "unsupported")

        # 4. Self-loop (`eb fe` = jmp 0) -> unsupported (cyclic CFG rejected; progress fails closed)!
        mut_loop = _patch_function_bytes(ext.elf_object, "scalar_convert_add", b"\xeb\xfe")
        res_loop = check_x86_64_refinement(ext.llvm_module, mut_loop, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_loop.x86_64_refinement, "unsupported")
        self.assertFalse(res_loop.progress["acyclic_cfg_proved"])

        # 5. Indirect jump (`ff e0` = jmp *%rax) -> unsupported!
        mut_ind = _patch_function_bytes(ext.elf_object, "scalar_convert_add", b"\xff\xe0")
        res_ind = check_x86_64_refinement(ext.llvm_module, mut_ind, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_ind.x86_64_refinement, "unsupported")

        # 6. Overlapping / mid-instruction jump (`eb 01 48 89 c0 c3` jumps into middle of `48 89 c0`) -> decode error!
        with self.assertRaises(DecodeError):
            decode_function_bytes(b"\xeb\x01\x48\x89\xc0\xc3")

        # 7. Unrecorded / unexpected relocation pointing to unknown symbol `secret_backdoor` -> violated/unsupported!
        fake_reloc = ElfRelocation(
            offset_in_function=1,
            section_offset=1,
            r_type=4,
            r_type_name="R_X86_64_PLT32",
            symbol_index=99,
            symbol_name="secret_backdoor",
            symbol_bind="GLOBAL",
            symbol_type="NOTYPE",
            symbol_section=None,
            is_undefined=True,
            addend=-4,
        )
        # Call instruction with unexpected callee relocation -> unsupported (refuses to axiomatize!)
        mut_call = _patch_function_bytes(
            ext.elf_object,
            "scalar_convert_add",
            b"\x48\x83\xec\x08\xe8\x00\x00\x00\x00\x48\x83\xc4\x08\xc3",
            relocations=(replace(fake_reloc, offset_in_function=5, section_offset=5),),
        )
        res_call = check_x86_64_refinement(ext.llvm_module, mut_call, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_call.x86_64_refinement, "unsupported")

        # 8. ELF64 parser rejects corrupted magic & executable .note.GNU-stack!
        with self.assertRaises(ElfObjectError):
            parse_elf64_object_bytes(b"NOT_AN_ELF" + b"\x00" * 64)
        # Patch .note.GNU-stack sh_flags to SHF_EXECINSTR (0x4) in real .o bytes -> ElfObjectError!
        raw_obj = bytearray(ext.object_path.read_bytes())
        e_shoff = struct.unpack_from("<Q", raw_obj, 40)[0]
        e_shentsize, e_shnum = struct.unpack_from("<HH", raw_obj, 58)
        gnu_sec = next(s for s in ext.elf_object.sections if s.name == ".note.GNU-stack")
        sh_flags_off = e_shoff + gnu_sec.index * e_shentsize + 8
        struct.pack_into("<Q", raw_obj, sh_flags_off, 0x4)
        with self.assertRaises(ElfObjectError):
            parse_elf64_object_bytes(bytes(raw_obj))

    def test_12_negative_forged_and_cross_function_receipt_replay(self) -> None:
        ext_rel = self._fixtures[("cpp", "release")]
        ext_dev = self._fixtures[("cpp", "dev")]
        ev_sc, res_sc, rcpt_sc = self._run_full_verified(ext_rel, "scalar_convert_add")
        _ev_sl, res_sl, _rcpt_sl = self._run_full_verified(ext_rel, "slice_lookup")
        _ev_dev, res_dev, _rcpt_dev = self._run_full_verified(ext_dev, "scalar_convert_add")

        # 1. Cross-function receipt attachment MUST raise X86ProofReplayError!
        with self.assertRaises(X86ProofReplayError):
            attach_x86_dual_kernel_replay(res_sl, rcpt_sc)

        # 2. Cross-profile receipt attachment (release receipt on dev result) MUST raise X86ProofReplayError!
        with self.assertRaises(X86ProofReplayError):
            attach_x86_dual_kernel_replay(res_dev, rcpt_sc)

        # 3. Non-checked evidence kinds rejected!
        for fake_kind in ("compilation-only", "hash-only", "differential-run-only", "disassembly-only"):
            ok, _ = validate_x86_64_evidence({"evidence_kind": fake_kind})
            self.assertFalse(ok)

        # 4. Tampered object_sha256, symbol_bytes_sha256, target_features, overall_outcome, progress, or kernel_receipt!
        for field, bad_val in (
            ("object_sha256", "0" * 64),
            ("symbol_bytes_sha256", "f" * 64),
            ("target_features", ["x86-64", "avx512f"]),
            ("overall_outcome", "proved"),
            ("progress", {**ev_sc["progress"], "discharged_by_safety": True}),
        ):
            tampered = dict(ev_sc)
            tampered[field] = bad_val
            ok, errs = validate_x86_64_evidence(tampered)
            self.assertFalse(ok, f"expected tampered {field} to fail validation")
            self.assertTrue(errs)

        # 5. Forged kernel receipt (axioms_none=False or kernel_mode="proved") rejected!
        for kfield, kval in (("axioms_none", False), ("holes_zero", False), ("kernel_mode", "proved")):
            tampered = dict(ev_sc)
            tampered["kernel_receipt"] = {**ev_sc["kernel_receipt"], kfield: kval}
            ok, _ = validate_x86_64_evidence(tampered)
            self.assertFalse(ok, f"expected tampered kernel_receipt.{kfield} to fail validation")

    # ------------------------------------------------------------------
    # Review Cycle 1 Adversarial Regression Controls (All 8 Findings!)
    # ------------------------------------------------------------------

    def test_13_adversarial_llvm_ir_semantic_drift_rejected_by_python_and_antt(self) -> None:
        from cpp_contracts.executable.llvm_ir import parse_llvm_ir

        ext = self._fixtures[("cpp", "release")]

        # 1. Mutate slice_lookup LLVM IR `icmp ult` -> `icmp ule` while keeping .o unchanged!
        drifted_sl = ext.llvm_ir_text.replace("icmp ult i64 %2, %1", "icmp ule i64 %2, %1", 1)
        if drifted_sl == ext.llvm_ir_text:
            drifted_sl = ext.llvm_ir_text.replace("icmp ult i64", "icmp ule i64", 1)
        self.assertNotEqual(drifted_sl, ext.llvm_ir_text)
        spec_sl = target_spec_for("slice_lookup", "cpp", "release", declared_features=ext.target_features)
        res_sl = check_x86_64_refinement(parse_llvm_ir(drifted_sl), ext.elf_object, spec_sl, target_features=ext.target_features)
        self.assertEqual(res_sl.x86_64_refinement, "violated")
        gen_sl = generate_x86_antt_obligations(res_sl, spec_sl, self._work_dir / "adv_ir_ult_ule", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_sl).status, "proved")

        # 2. Mutate scalar_convert_add LLVM IR `zext i32` -> `sext i32`!
        drifted_sc = ext.llvm_ir_text.replace("zext i32", "sext i32", 1)
        self.assertNotEqual(drifted_sc, ext.llvm_ir_text)
        spec_sc = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=ext.target_features)
        res_sc = check_x86_64_refinement(parse_llvm_ir(drifted_sc), ext.elf_object, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_sc.x86_64_refinement, "violated")
        gen_sc = generate_x86_antt_obligations(res_sc, spec_sc, self._work_dir / "adv_ir_zext_sext", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_sc).status, "proved")

        # 3. Mutate signed_add_checked LLVM IR return value to constant `ret i32 42`!
        drifted_ret = ext.llvm_ir_text.replace("ret i32 %12", "ret i32 42", 1)
        self.assertNotEqual(drifted_ret, ext.llvm_ir_text)
        spec_sa = target_spec_for("signed_add_checked", "cpp", "release", declared_features=ext.target_features)
        res_sa = check_x86_64_refinement(parse_llvm_ir(drifted_ret), ext.elf_object, spec_sa, target_features=ext.target_features)
        self.assertEqual(res_sa.x86_64_refinement, "violated")
        gen_sa = generate_x86_antt_obligations(res_sa, spec_sa, self._work_dir / "adv_ir_ret42", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_sa).status, "proved")

    def test_14_adversarial_backdoor_branch_and_cmove_rejected_by_python_and_antt(self) -> None:
        ext = self._fixtures[("cpp", "release")]
        spec_sc = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=ext.target_features)

        # 1. Multi-path backdoor branch on rare input a == 0x12345 (completely invisible to concrete point tests!):
        #    81 ff 45 23 01 00   cmp $0x12345, %edi
        #    75 06               jne +6
        #    b8 63 00 00 00      mov $99, %eax
        #    c3                  ret
        #    8d 04 37            leal (%rdi,%rsi), %eax
        #    c3                  ret
        backdoor_br = b"\x81\xff\x45\x23\x01\x00\x75\x06\xb8\x63\x00\x00\x00\xc3\x8d\x04\x37\xc3"
        mut_br = _patch_function_bytes(ext.elf_object, "scalar_convert_add", backdoor_br)
        res_br = check_x86_64_refinement(ext.llvm_module, mut_br, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_br.x86_64_refinement, "violated")
        gen_br = generate_x86_antt_obligations(res_br, spec_sc, self._work_dir / "adv_backdoor_br", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_br).status, "proved")

        # 2. Single-path cmove backdoor on rare input a == 0x12345:
        #    8d 04 37            leal (%rdi,%rsi), %eax
        #    b9 63 00 00 00      mov $99, %ecx
        #    81 ff 45 23 01 00   cmp $0x12345, %edi
        #    0f 44 c1            cmove %ecx, %eax
        #    c3                  ret
        backdoor_cmov = b"\x8d\x04\x37\xb9\x63\x00\x00\x00\x81\xff\x45\x23\x01\x00\x0f\x44\xc1\xc3"
        mut_cm = _patch_function_bytes(ext.elf_object, "scalar_convert_add", backdoor_cmov)
        res_cm = check_x86_64_refinement(ext.llvm_module, mut_cm, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_cm.x86_64_refinement, "violated")
        gen_cm = generate_x86_antt_obligations(res_cm, spec_sc, self._work_dir / "adv_backdoor_cmov", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_cm).status, "proved")

    def test_15_adversarial_relocation_addend_offset_jcc_straddle_and_missing_gnu_stack(self) -> None:
        ext = self._fixtures[("cpp", "release")]

        # 1. Bad PC-relative addend (`addend=0` instead of `-4`) on `call rel32` -> DecodeError!
        bad_addend = ElfRelocation(
            offset_in_function=1, section_offset=1, r_type=4, r_type_name="R_X86_64_PLT32",
            symbol_index=1, symbol_name="external_sink", symbol_bind="GLOBAL",
            symbol_type="NOTYPE", symbol_section=None, is_undefined=True, addend=0, patch_width=4,
        )
        with self.assertRaises(DecodeError):
            decode_function_bytes(b"\xe8\x00\x00\x00\x00\xc3", relocations=(bad_addend,))

        # 2. Relocation shifted onto opcode byte `0xE8` (offset 0 instead of 1) -> DecodeError!
        opcode_reloc = replace(bad_addend, offset_in_function=0, section_offset=0, addend=-5)
        with self.assertRaises(DecodeError):
            decode_function_bytes(b"\xe8\x00\x00\x00\x00\xc3", relocations=(opcode_reloc,))

        # 3. Relocation attached to conditional branch `jcc` (`0f 84 00 00 00 00`) -> DecodeError!
        jcc_reloc = replace(bad_addend, offset_in_function=2, section_offset=2, addend=-4)
        with self.assertRaises(DecodeError):
            decode_function_bytes(b"\x0f\x84\x00\x00\x00\x00\xc3", relocations=(jcc_reloc,))

        # 4. Relocation straddling function boundary in raw ELF64 `.o` -> ElfObjectError!
        raw_obj = bytearray(ext.object_path.read_bytes())
        rela_text = next(s for s in ext.elf_object.sections if s.name == ".rela.text")
        fn_sp = ext.elf_object.get_function("spill_and_call")
        # Shift first relocation in .rela.text to `fn_sp.offset_in_section - 2` so its 4-byte patch straddles start!
        struct.pack_into("<Q", raw_obj, rela_text.sh_offset, fn_sp.offset_in_section - 2)
        with self.assertRaises(ElfObjectError):
            parse_elf64_object_bytes(bytes(raw_obj))

        # 5. Missing `.note.GNU-stack` in raw ELF64 `.o` -> ElfObjectError (Linux ld defaults to exec stack)!
        raw_no_gnu = bytearray(ext.object_path.read_bytes())
        idx_name = raw_no_gnu.index(b".note.GNU-stack\x00")
        raw_no_gnu[idx_name : idx_name + 15] = b".note.XXX-stack"
        with self.assertRaises(ElfObjectError):
            parse_elf64_object_bytes(bytes(raw_no_gnu))
        # Also defense-in-depth in check_x86_64_refinement!
        no_gnu_art = replace(ext.elf_object, has_gnu_stack_note=False)
        spec_sc = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=ext.target_features)
        res_no_gnu = check_x86_64_refinement(ext.llvm_module, no_gnu_art, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_no_gnu.x86_64_refinement, "violated")

    def test_16_adversarial_abi_stack_sub64_undef_66_prefix_and_feature_scoping(self) -> None:
        ext = self._fixtures[("cpp", "release")]
        spec_sc = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=ext.target_features)
        spec_sp = target_spec_for("spill_and_call", "cpp", "release", declared_features=ext.target_features)

        # 1. Positive `rsp_delta = +8` at `call` (clobbers return address!) -> violated!
        #    48 83 c4 08   addq $8, %rsp (now rsp_delta=+8, (8+8)%16==0, but > 0!)
        #    e8 00 00 00 00 call external_sink
        #    48 83 ec 08   subq $8, %rsp
        #    c3            ret
        pos_rsp_bytes = b"\x48\x83\xc4\x08\xe8\x00\x00\x00\x00\x48\x83\xec\x08\xc3"
        pos_reloc = ElfRelocation(
            offset_in_function=5, section_offset=5, r_type=4, r_type_name="R_X86_64_PLT32",
            symbol_index=1, symbol_name="external_sink", symbol_bind="GLOBAL",
            symbol_type="NOTYPE", symbol_section=None, is_undefined=True, addend=-4, patch_width=4,
        )
        mut_pos = _patch_function_bytes(ext.elf_object, "spill_and_call", pos_rsp_bytes, relocations=(pos_reloc,))
        res_pos = check_x86_64_refinement(ext.llvm_module, mut_pos, spec_sp, target_features=ext.target_features)
        self.assertEqual(res_pos.x86_64_refinement, "violated")
        self.assertTrue(any("positive rsp_delta" in v for v in res_pos.violations))

        # 2. Reading below 128-byte red zone after raising rsp -> violated!
        #    48 83 ec 10            subq $16, %rsp (rsp=-16)
        #    89 bc 24 88 ff ff ff   movl %edi, -120(%rsp) -> slot at -136
        #    48 83 c4 10            addq $16, %rsp (rsp=0 -> -136 is now BELOW -128 red zone!)
        #    8b 84 24 78 ff ff ff   movl -136(%rsp), %eax
        #    c3                     ret
        below_rz = b"\x48\x83\xec\x10\x89\xbc\x24\x88\xff\xff\xff\x48\x83\xc4\x10\x8b\x84\x24\x78\xff\xff\xff\xc3"
        mut_rz = _patch_function_bytes(ext.elf_object, "scalar_convert_add", below_rz)
        res_rz = check_x86_64_refinement(ext.llvm_module, mut_rz, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_rz.x86_64_refinement, "violated")
        self.assertTrue(any("red zone" in v for v in res_rz.violations))

        # 3. Reading undefined upper 32 bits of sub-64-bit `u32` param (`movq %rdi, %rax; addq %rsi, %rax; ret`) -> violated & AnTT rejects!
        undef_upper = b"\x48\x89\xf8\x48\x01\xf0\xc3"
        mut_uu = _patch_function_bytes(ext.elf_object, "scalar_convert_add", undef_upper)
        res_uu = check_x86_64_refinement(ext.llvm_module, mut_uu, spec_sc, target_features=ext.target_features)
        self.assertEqual(res_uu.x86_64_refinement, "violated")
        gen_uu = generate_x86_antt_obligations(res_uu, spec_sc, self._work_dir / "adv_undef_upper", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_uu).status, "proved")

        # 4. `0x66` operand-size prefix on stack/branch opcodes -> DecodeError!
        for bad_66 in (
            b"\x66\x68\x00\x00\x00\x00\xc3",        # 66 push imm32
            b"\x66\x6a\x00\xc3",                    # 66 push imm8
            b"\x66\xe8\x00\x00\x00\x00\xc3",        # 66 call rel32
            b"\x66\xe9\x00\x00\x00\x00\xc3",        # 66 jmp rel32
            b"\x66\xeb\x00\xc3",                    # 66 jmp rel8
            b"\x66\x0f\x84\x00\x00\x00\x00\xc3",    # 66 je rel32
            b"\x66\xff\xd0\xc3",                    # 66 call *%rax
            b"\x66\xff\xe0",                        # 66 jmp *%rax
            b"\x66\xff\x34\x24\xc3",                # 66 push (%rsp)
        ):
            with self.assertRaises(DecodeError, msg=f"expected DecodeError for 0x66-prefixed {bad_66.hex()}"):
                decode_function_bytes(bad_66)

        # 5. Function-scoped LLVM target features & non-self-authorizing ELF `.note.gnu.property`!
        fake_ir_extra = ext.llvm_ir_text + '\ndefine void @unrelated_avx() #99 { ret void }\nattributes #99 = { "target-features"="+avx2" }\n'
        _cpu, sc_feats = extract_target_features_from_ir(fake_ir_extra, ext.elf_object, function_name="scalar_convert_add")
        self.assertNotIn("avx2", sc_feats)
        # Self-authorizing ELF .note.gnu.property (`ibt` / `x86-64-v3`) MUST NOT widen features and MUST fail closed!
        prop_elf = replace(ext.elf_object, gnu_property_features=("ibt",), gnu_isa_needed=("x86-64-v3",))
        _cpu2, feats2 = extract_target_features_from_ir(ext.llvm_ir_text, prop_elf, function_name="scalar_convert_add")
        self.assertNotIn("ibt", feats2)
        res_prop = check_x86_64_refinement(ext.llvm_module, prop_elf, spec_sc, target_features=feats2)
        self.assertEqual(res_prop.x86_64_refinement, "violated")
        self.assertTrue(any(".note.gnu.property" in v for v in res_prop.violations))

        # 6. Swapping ABI arg registers in `spill_and_call` (`addq %rdx, %rdi` instead of `addq %rsi, %rdi` for call 0!)
        #    breaks BOTH symbolic refinement AND real dual-kernel AnTT (`call0_arg_refinement`)!
        orig_sp_bytes = ext.elf_object.get_function("spill_and_call").raw_bytes
        self.assertIn(b"\x48\x01\xf7", orig_sp_bytes)  # addq %rsi, %rdi
        swapped_sp = orig_sp_bytes.replace(b"\x48\x01\xf7", b"\x48\x01\xd7", 1)  # addq %rdx, %rdi!
        mut_swapped = _patch_function_bytes(ext.elf_object, "spill_and_call", swapped_sp)
        res_swapped = check_x86_64_refinement(ext.llvm_module, mut_swapped, spec_sp, target_features=ext.target_features)
        self.assertEqual(res_swapped.x86_64_refinement, "violated")
        gen_swapped = generate_x86_antt_obligations(res_swapped, spec_sp, self._work_dir / "adv_swap_spill", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_swapped).status, "proved")

    # ------------------------------------------------------------------
    # Review Cycle 2 Adversarial Regression Controls (All 6 Findings!)
    # ------------------------------------------------------------------

    def test_17_adversarial_partial_merge_xorb_ff_rip_reloc_and_64bit_of(self) -> None:
        ext = self._fixtures[("cpp", "release")]
        spec_sa = target_spec_for("signed_add_checked", "cpp", "release", declared_features=ext.target_features)
        spec_sc = target_spec_for("scalar_convert_add", "cpp", "release", declared_features=ext.target_features)
        spec_ba = target_spec_for("buf_append", "cpp", "release", declared_features=ext.target_features)

        # 1. XPartialMerge upper-bit preservation: `movl $0xdeadbe00, %eax; movb $0, %al; ret`
        #    Must produce 0xdeadbe00, NOT 0! Fails BOTH Python refinement AND real AnTT!
        orig_sa = ext.elf_object.get_function("signed_add_checked").raw_bytes
        # Replace `xorl %eax, %eax` (31 c0) on ok path with `movl $0xdeadbe00, %eax; movb $0, %al` (b8 00 be ad de b0 00)
        # Adjust `jne +4` -> `jne +9` (from 4 bytes to 9 bytes before ret)
        mut_pm = orig_sa.replace(b"\x75\x04\x89\x0a\x31\xc0", b"\x75\x09\x89\x0a\xb8\x00\xbe\xad\xde\xb0\x00", 1)
        self.assertNotEqual(mut_pm, orig_sa)
        res_pm = check_x86_64_refinement(ext.llvm_module, _patch_function_bytes(ext.elf_object, "signed_add_checked", mut_pm), spec_sa, target_features=ext.target_features)
        self.assertEqual(res_pm.x86_64_refinement, "violated")
        gen_pm = generate_x86_antt_obligations(res_pm, spec_sa, self._work_dir / "adv2_partial_merge", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_pm).status, "proved")

        # 1b. Nested XPartialMerge with undefined upper bits:
        #     `40 b7 00` (movb $0, %dil) + `66 bf 01 00` (movw $1, %di) + `48 89 f8` (movq %rdi, %rax) + `c3` (ret)
        nested_pm = b"\x40\xb7\x00\x66\xbf\x01\x00\x48\x89\xf8\xc3"
        res_npm = check_x86_64_refinement(ext.llvm_module, _patch_function_bytes(ext.elf_object, "scalar_convert_add", nested_pm), spec_sc, target_features=ext.target_features)
        self.assertEqual(res_npm.x86_64_refinement, "violated")
        self.assertIn("m_undef", res_npm.extracted_facts.x86_ret_antt)
        gen_npm = generate_x86_antt_obligations(res_npm, spec_sc, self._work_dir / "adv2_nested_pm", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_npm).status, "proved")

        # 2. `xorb $-1, %al` produces {0xFF, 0xFE} (NOT {0, 1}!) when returned without `& 1`!
        #    In buf_append: replace `setb %al` (0f 92 c0) with `setae %al; xorb $-1, %al` (0f 93 c0 34 ff)
        orig_ba = ext.elf_object.get_function("buf_append").raw_bytes
        self.assertIn(b"\x0f\x92\xc0", orig_ba)
        mut_xor = orig_ba.replace(b"\x0f\x92\xc0", b"\x0f\x93\xc0\x34\xff", 1)
        res_xor = check_x86_64_refinement(ext.llvm_module, _patch_function_bytes(ext.elf_object, "buf_append", mut_xor), spec_ba, target_features=ext.target_features)
        self.assertEqual(res_xor.x86_64_refinement, "violated")
        gen_xor = generate_x86_antt_obligations(res_xor, spec_ba, self._work_dir / "adv2_xorb_ff", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_xor).status, "proved")

        # 3. Live store to `.Lanon.0(%rip)` -> rejected as violated (NOT silently ignored / dead-panic-rodata)!
        #    48 89 3d 00 00 00 00   movq %rdi, 0(%rip)  [R_X86_64_PC32 .Lanon.0-4]
        #    8d 04 37               leal (%rdi,%rsi), %eax
        #    c3                     ret
        lanon_reloc = ElfRelocation(
            offset_in_function=3, section_offset=3, r_type=2, r_type_name="R_X86_64_PC32",
            symbol_index=1, symbol_name=".Lanon.0", symbol_bind="LOCAL",
            symbol_type="OBJECT", symbol_section=".rodata", is_undefined=False, addend=-4, patch_width=4,
        )
        live_ro_store = b"\x48\x89\x3d\x00\x00\x00\x00\x8d\x04\x37\xc3"
        res_ros = check_x86_64_refinement(
            ext.llvm_module,
            _patch_function_bytes(ext.elf_object, "scalar_convert_add", live_ro_store, relocations=(lanon_reloc,)),
            spec_sc,
            target_features=ext.target_features,
        )
        self.assertEqual(res_ros.x86_64_refinement, "violated")

        # 3b. Live `leaq .Lanon.0(%rip), %rcx` executed on live path -> MUST NOT be classified as dead-panic-rodata!
        live_ro_lea = b"\x48\x8d\x0d\x00\x00\x00\x00\x8d\x04\x37\xc3"
        res_rol = check_x86_64_refinement(
            ext.llvm_module,
            _patch_function_bytes(ext.elf_object, "scalar_convert_add", live_ro_lea, relocations=(lanon_reloc,)),
            spec_sc,
            target_features=ext.target_features,
        )
        self.assertEqual(res_rol.x86_64_refinement, "violated")
        self.assertTrue(any("live execution of .rodata/.Lanon" in v for v in res_rol.violations))

        # 4. 64-bit `addq %rcx, %rax; jo` (m_add_of 64) vs 32-bit `signed_add_checked_of` (m_add_of 32)!
        #    48 63 c7  movslq %edi, %rax
        #    48 63 ce  movslq %esi, %rcx
        #    48 01 c8  addq %rcx, %rax   (sets 64-bit OF — NEVER overflows for two 32-bit sign-extended values!)
        #    70 05     jo +5
        #    89 02     movl %eax, (%rdx)
        #    31 c0     xorl %eax, %eax
        #    c3        ret
        #    b8 ff ff ff ff  movl $-1, %eax
        #    c3        ret
        of64_bytes = b"\x48\x63\xc7\x48\x63\xce\x48\x01\xc8\x70\x05\x89\x02\x31\xc0\xc3\xb8\xff\xff\xff\xff\xc3"
        ext_of = self._rust_of_fixture
        spec_of = target_spec_for("signed_add_checked", "rust", "release", symbol_name="signed_add_checked_of", declared_features=ext_of.target_features)
        res_of64 = check_x86_64_refinement(
            ext_of.llvm_module,
            _patch_function_bytes(ext_of.elf_object, "signed_add_checked_of", of64_bytes),
            spec_of,
            target_features=ext_of.target_features,
        )
        self.assertEqual(res_of64.x86_64_refinement, "violated")
        self.assertIn("m_add_of 64", res_of64.extracted_facts.x86_ret_antt)
        gen_of64 = generate_x86_antt_obligations(res_of64, spec_of, self._work_dir / "adv2_of64", allow_violated_probe=True)
        self.assertNotEqual(verify_x86_antt_obligations(gen_of64).status, "proved")

    def test_18_adversarial_multistore_ir_mixed_widths_66_movsxd_and_dbg_feature_scoping(self) -> None:
        from cpp_contracts.executable.llvm_ir import parse_llvm_ir

        ext = self._fixtures[("cpp", "release")]

        # 1. Multi-store LLVM IR in signed_add_checked (extra store i32 to %2) -> rejected!
        dup_sa_ir = ext.llvm_ir_text.replace(
            "store i32 %10, ptr %2, align 4",
            "store i32 %10, ptr %2, align 4\n  store i32 99, ptr %2, align 4",
            1,
        )
        self.assertNotEqual(dup_sa_ir, ext.llvm_ir_text)
        spec_sa = target_spec_for("signed_add_checked", "cpp", "release", declared_features=ext.target_features)
        res_dupsa = check_x86_64_refinement(parse_llvm_ir(dup_sa_ir), ext.elf_object, spec_sa, target_features=ext.target_features)
        self.assertEqual(res_dupsa.x86_64_refinement, "violated")

        # 2. Mixed store widths {1, 4} across x86-64 paths in signed_add_checked -> NEVER collapse via max(ws) to 4!
        #    Two in-range branches: if edi == 0 store 1 byte (`movb %cl, (%rdx)`), else store 4 bytes (`movl %ecx, (%rdx)`):
        #    01 f7        addl %esi, %edi
        #    70 0e        jo +14 (to err)
        #    85 ff        testl %edi, %edi
        #    74 05        je +5 (to byte_store)
        #    89 3a        movl %edi, (%rdx)
        #    31 c0        xorl %eax, %eax
        #    c3           ret
        #    40 88 3a     movb %dil, (%rdx)
        #    31 c0        xorl %eax, %eax
        #    c3           ret
        #    b8 ff ff ff ff  movl $-1, %eax
        #    c3           ret
        mixed_w_bytes = b"\x01\xf7\x70\x0f\x85\xff\x74\x05\x89\x3a\x31\xc0\xc3\x40\x88\x3a\x31\xc0\xc3\xb8\xff\xff\xff\xff\xc3"
        res_mw = check_x86_64_refinement(ext.llvm_module, _patch_function_bytes(ext.elf_object, "signed_add_checked", mixed_w_bytes), spec_sa, target_features=ext.target_features)
        self.assertEqual(res_mw.x86_64_refinement, "violated")
        self.assertEqual(res_mw.extracted_facts.x86_out_store_width, 0)

        # 3. `66 63` movsxd and non-REX.W `63` movsxd -> DecodeError!
        with self.assertRaises(DecodeError):
            decode_function_bytes(b"\x66\x63\xc7\xc3")
        with self.assertRaises(DecodeError):
            decode_function_bytes(b"\x63\xc7\xc3")

        # 4. Per-function feature scoping with `!dbg !1` metadata AND module-level intersection NOT bleeding `+avx2`!
        dbg_ir = (
            'target triple = "x86_64-unknown-linux-gnu"\n'
            'define i64 @scalar_convert_add(i32 %0, i32 %1) #0 !dbg !1 {\n'
            '  %3 = add i32 %0, %1\n'
            '  %4 = zext i32 %3 to i64\n'
            '  ret i64 %4\n'
            '}\n'
            'define void @other_avx() #1 !dbg !2 {\n'
            '  ret void\n'
            '}\n'
            'attributes #0 = { "target-cpu"="x86-64" "target-features"="+cmov,+sse2" }\n'
            'attributes #1 = { "target-cpu"="x86-64" "target-features"="+cmov,+sse2,+avx2" }\n'
            '!1 = distinct !DISubprogram(name: "scalar_convert_add")\n'
            '!2 = distinct !DISubprogram(name: "other_avx")\n'
        )
        _c0, f_mod = extract_target_features_from_ir(dbg_ir, ext.elf_object)
        _c1, f_sc = extract_target_features_from_ir(dbg_ir, ext.elf_object, function_name="scalar_convert_add")
        _c2, f_avx = extract_target_features_from_ir(dbg_ir, ext.elf_object, function_name="other_avx")
        self.assertNotIn("avx2", f_mod)
        self.assertNotIn("avx2", f_sc)
        self.assertIn("avx2", f_avx)


if __name__ == "__main__":
    unittest.main()
