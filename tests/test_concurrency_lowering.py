"""Comprehensive positive & fail-closed negative control tests for #205.

Covers BOTH Rust (driver stream publication/observation/teardown atomics,
pinned Future::poll, Waker, drop flags, Drop, Rust executor fairness #211/#216)
AND C++/Seastar (std::atomic, systemwide_memory_barrier, C++23 coroutine frame
lowering & HALO elision, RAII GateHolder/DeferGuard destructors, cooperative
shard-reactor fairness #212/#216), replaying concrete artifact-bound obligations
through BOTH AnTT kernels (`antt-core --kernel both`) with ZERO skips.
"""

from __future__ import annotations

import copy
from dataclasses import replace
from pathlib import Path
import re
import tempfile
import unittest

from cpp_contracts.executable.concurrency_lowering import (
    DEFAULT_TOOLCHAIN_IMAGE,
    ConcurrencyProofError,
    CoroutineEdge,
    ExitPathDropRecord,
    PinHaloSpec,
    ResourceDropCheck,
    attach_concurrency_replay,
    build_concurrency_analysis,
    check_coroutine_lowering,
    check_publication_protocol,
    cpp_seastar_coroutine_spec,
    cpp_seastar_protocol_spec,
    detect_toolchain_mode,
    extract_builtin_fixture,
    generate_concurrency_obligations,
    order_ge,
    rust_stream_future_spec,
    rust_stream_protocol_spec,
    tso_fence_ok,
    tso_load_ok,
    tso_rmw_ok,
    tso_store_ok,
    tso_store_with_fence_ok,
    validate_concurrency_lowering_evidence,
    verify_concurrency_obligations,
)

TOOLCHAIN_AVAILABLE, CONTAINER_IMAGE = detect_toolchain_mode(DEFAULT_TOOLCHAIN_IMAGE)


class TestMemoryOrderLatticeAndTsoRules(unittest.TestCase):
    """Exact partial-order lattice and x86-64 TSO lowering soundness rules."""

    def test_memory_ordering_partial_order(self) -> None:
        for order in ("nonatomic", "relaxed", "acquire", "release", "acq_rel", "seq_cst"):
            self.assertTrue(order_ge(order, order))
            self.assertTrue(order_ge("seq_cst", order))
            self.assertTrue(order_ge(order, "nonatomic"))
        # acquire and release are strictly incomparable!
        self.assertFalse(order_ge("acquire", "release"))
        self.assertFalse(order_ge("release", "acquire"))
        self.assertTrue(order_ge("acq_rel", "acquire"))
        self.assertTrue(order_ge("acq_rel", "release"))
        self.assertFalse(order_ge("relaxed", "release"))
        self.assertFalse(order_ge("relaxed", "acquire"))
        self.assertFalse(order_ge("acq_rel", "seq_cst"))

    def test_x86_tso_lowering_rules(self) -> None:
        self.assertTrue(tso_load_ok("acquire", "x86_mov_load"))
        self.assertTrue(tso_load_ok("seq_cst", "x86_mov_load"))
        self.assertFalse(tso_load_ok("release", "x86_mov_load"))
        self.assertFalse(tso_load_ok("acquire", "x86_none"))

        self.assertTrue(tso_store_ok("release", "x86_mov_store"))
        self.assertFalse(tso_store_ok("seq_cst", "x86_mov_store"))
        self.assertTrue(tso_store_ok("seq_cst", "x86_xchg"))
        self.assertTrue(tso_store_ok("seq_cst", "x86_lock_rmw"))
        self.assertTrue(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_mfence"))
        self.assertTrue(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_lock_or_fence"))
        self.assertTrue(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_sys_barrier"))
        self.assertFalse(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_none"))
        self.assertFalse(tso_store_with_fence_ok("seq_cst", "x86_mov_store", "x86_sfence"))

        self.assertTrue(tso_rmw_ok("acq_rel", "x86_lock_rmw"))
        self.assertTrue(tso_rmw_ok("seq_cst", "x86_xchg"))
        self.assertFalse(tso_rmw_ok("acq_rel", "x86_mov_store"))

        self.assertTrue(tso_fence_ok("seq_cst", "x86_mfence"))
        self.assertTrue(tso_fence_ok("seq_cst", "x86_lock_or_fence"))
        self.assertTrue(tso_fence_ok("seq_cst", "x86_sys_barrier"))
        self.assertFalse(tso_fence_ok("seq_cst", "x86_compiler_barrier"))
        self.assertFalse(tso_fence_ok("seq_cst", "x86_sfence"))
        self.assertFalse(tso_fence_ok("seq_cst", "x86_lfence"))
        self.assertFalse(tso_fence_ok("seq_cst", "x86_none"))


class TestConcurrencyLoweringEndToEnd(unittest.TestCase):
    """Real rustc + clang++ -std=c++23 + objdump + dual-kernel AnTT verification."""

    @classmethod
    def setUpClass(cls) -> None:
        if not TOOLCHAIN_AVAILABLE:
            raise RuntimeError(
                "Required real toolchain (rustc, clang++, objdump, antt, antt-core or podman image "
                f"{DEFAULT_TOOLCHAIN_IMAGE}) is unavailable; tests must not skip."
            )
        cls._tmp = tempfile.TemporaryDirectory(prefix="cpp_contracts_205_")
        cls.work = Path(cls._tmp.name)
        cls.rust_art = extract_builtin_fixture(
            cls.work / "rust_o2", language="rust", opt_level=2, container_image=CONTAINER_IMAGE
        )
        cls.rust_art_o3 = extract_builtin_fixture(
            cls.work / "rust_o3", language="rust", opt_level=3, container_image=CONTAINER_IMAGE
        )
        cls.rust_art_o0 = extract_builtin_fixture(
            cls.work / "rust_o0", language="rust", opt_level=0, container_image=CONTAINER_IMAGE
        )
        cls.cpp_art = extract_builtin_fixture(
            cls.work / "cpp_o2", language="cpp", opt_level=2, container_image=CONTAINER_IMAGE
        )
        cls.cpp_art_o3 = extract_builtin_fixture(
            cls.work / "cpp_o3", language="cpp", opt_level=3, container_image=CONTAINER_IMAGE
        )

        # Positive analyses + dual-kernel AnTT replays reused by negative receipt/tamper tests
        cls.rust_mem = check_publication_protocol(
            rust_stream_protocol_spec(), cls.rust_art.llvm_ir_text, cls.rust_art.disassembly_text
        )
        cls.rust_coro = check_coroutine_lowering(
            rust_stream_future_spec(), cls.rust_art.llvm_ir_text, cls.rust_art.disassembly_text
        )
        cls.rust_analysis = build_concurrency_analysis(
            cls.rust_art, cls.rust_mem, cls.rust_coro, source_correspondence="unproved"
        )
        cls.rust_proj = generate_concurrency_obligations(
            cls.rust_analysis, cls.work / "proof_rust_o2", package="rust_stream_proof"
        )
        cls.rust_receipt = verify_concurrency_obligations(
            cls.rust_proj, container_image=CONTAINER_IMAGE
        )
        cls.rust_evidence = attach_concurrency_replay(cls.rust_analysis, cls.rust_receipt)

        cls.cpp_mem = check_publication_protocol(
            cpp_seastar_protocol_spec(), cls.cpp_art.llvm_ir_text, cls.cpp_art.disassembly_text
        )
        cls.cpp_coro = check_coroutine_lowering(
            cpp_seastar_coroutine_spec(halo_elided=True),
            cls.cpp_art.llvm_ir_text,
            cls.cpp_art.disassembly_text,
        )
        cls.cpp_analysis = build_concurrency_analysis(
            cls.cpp_art, cls.cpp_mem, cls.cpp_coro, source_correspondence="proved"
        )
        cls.cpp_proj = generate_concurrency_obligations(
            cls.cpp_analysis, cls.work / "proof_cpp_o2", package="cpp_seastar_proof"
        )
        cls.cpp_receipt = verify_concurrency_obligations(
            cls.cpp_proj, container_image=CONTAINER_IMAGE
        )
        cls.cpp_evidence = attach_concurrency_replay(cls.cpp_analysis, cls.cpp_receipt)

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp.cleanup()

    def _assert_dual_kernel_rejected(self, analysis, name: str) -> None:
        """Feed violated analysis into REAL AnTT dual-kernel probe and assert rejection."""
        proj = generate_concurrency_obligations(
            analysis,
            self.work / f"neg_probe_{name}",
            package=f"neg_{name}",
            allow_violated_probe=True,
        )
        receipt = verify_concurrency_obligations(proj, container_image=CONTAINER_IMAGE)
        self.assertEqual(
            receipt.status,
            "unproved",
            f"expected real AnTT to reject mutated obligation {name!r}, got {receipt.status}\n"
            f"elab:\n{receipt.elaboration_log}\nkern:\n{receipt.kernel_log}",
        )
        self.assertNotEqual(receipt.elaboration_exit_code, 0)

    # ------------------------------------------------------------------
    # Positive Real-Toolchain Tests (Rust + C++/Seastar)
    # ------------------------------------------------------------------

    def test_rust_o2_positive_dual_kernel_replay(self) -> None:
        self.assertEqual(self.rust_mem.status, "proved", self.rust_mem.violations)
        self.assertIsNone(self.rust_mem.dekker_counterexample)
        self.assertEqual(self.rust_coro.safety_status, "proved", self.rust_coro.violations)
        self.assertEqual(self.rust_coro.progress["status"], "conditional")
        self.assertIs(self.rust_coro.progress["discharged_by_safety"], False)
        self.assertTrue(self.rust_coro.extracted_facts.ir_cfgs_acyclic)
        self.assertTrue(self.rust_coro.extracted_facts.internal_edges_acyclic)

        r = self.rust_receipt
        self.assertEqual(r.status, "proved", f"{r.reason}\n{r.elaboration_log}\n{r.kernel_log}")
        self.assertEqual(r.kernel_mode, "both")
        self.assertTrue(r.axioms_none)
        self.assertTrue(r.holes_zero)
        self.assertEqual(r.elaboration_exit_code, 0)
        self.assertEqual(r.kernel_exit_code, 0)
        self.assertIn("kernel: new", r.kernel_log)
        self.assertIn("kernel: proved", r.kernel_log)
        self.assertIn("axioms: none", r.kernel_log)
        self.assertIn("0 with holes", r.elaboration_log)
        self.assertTrue(r.kernel_log.rstrip().endswith("passed"))
        self.assertEqual(len(r.theorems_verified), 10)

        ok, msg = validate_concurrency_lowering_evidence(self.rust_evidence)
        self.assertTrue(ok, msg)
        self.assertEqual(self.rust_evidence["overall_outcome"], "conditional")

    def test_rust_o3_and_cpp_o3_positive_checks(self) -> None:
        rust_o3_mem = check_publication_protocol(
            rust_stream_protocol_spec(),
            self.rust_art_o3.llvm_ir_text,
            self.rust_art_o3.disassembly_text,
        )
        rust_o3_coro = check_coroutine_lowering(
            rust_stream_future_spec(),
            self.rust_art_o3.llvm_ir_text,
            self.rust_art_o3.disassembly_text,
        )
        self.assertEqual(rust_o3_mem.status, "proved", rust_o3_mem.violations)
        self.assertEqual(rust_o3_coro.safety_status, "proved", rust_o3_coro.violations)

        cpp_o3_mem = check_publication_protocol(
            cpp_seastar_protocol_spec(),
            self.cpp_art_o3.llvm_ir_text,
            self.cpp_art_o3.disassembly_text,
        )
        cpp_o3_coro = check_coroutine_lowering(
            cpp_seastar_coroutine_spec(halo_elided=True),
            self.cpp_art_o3.llvm_ir_text,
            self.cpp_art_o3.disassembly_text,
        )
        self.assertEqual(cpp_o3_mem.status, "proved", cpp_o3_mem.violations)
        self.assertEqual(cpp_o3_coro.safety_status, "proved", cpp_o3_coro.violations)

    def test_rust_o0_uninlined_atomic_callees_fail_closed(self) -> None:
        # At rustc -C opt-level=0, AtomicU8::store/load/cmpxchg are NOT inlined into
        # rust_stream_publish; the verifier MUST NOT silently assume un-inlined callees!
        mem = check_publication_protocol(
            rust_stream_protocol_spec(),
            self.rust_art_o0.llvm_ir_text,
            self.rust_art_o0.disassembly_text,
        )
        self.assertEqual(mem.status, "violated")
        # Meanwhile coroutine CFG & wake extraction still verifies cleanly at -O0!
        coro = check_coroutine_lowering(
            rust_stream_future_spec(),
            self.rust_art_o0.llvm_ir_text,
            self.rust_art_o0.disassembly_text,
        )
        self.assertEqual(coro.safety_status, "proved", coro.violations)
        self.assertIs(coro.progress["discharged_by_safety"], False)

    def test_cpp_seastar_o2_positive_dual_kernel_replay(self) -> None:
        self.assertEqual(self.cpp_mem.status, "proved", self.cpp_mem.violations)
        self.assertTrue(self.cpp_mem.extracted_facts.sys_barrier_observed)
        self.assertIsNone(self.cpp_mem.dekker_counterexample)

        self.assertEqual(self.cpp_coro.safety_status, "proved", self.cpp_coro.violations)
        self.assertEqual(self.cpp_coro.progress["status"], "conditional")
        self.assertIs(self.cpp_coro.progress["discharged_by_safety"], False)
        # Confirm real Clang-lowered C++23 coroutine ramp + .resume + .destroy extracted!
        summary_names = {s.function_name for s in self.cpp_coro.extracted_facts.ir_summaries}
        self.assertIn("seastar_coro_stream_op", summary_names)
        self.assertIn("seastar_coro_stream_op.resume", summary_names)
        self.assertIn("seastar_coro_stream_op.destroy", summary_names)
        resume_sum = next(
            s for s in self.cpp_coro.extracted_facts.ir_summaries if s.function_name == "seastar_coro_stream_op.resume"
        )
        self.assertTrue(resume_sum.found_in_ir and resume_sum.found_in_x86)
        self.assertTrue(resume_sum.has_final_null_resume)
        self.assertTrue(resume_sum.has_wake_call_ir and resume_sum.has_wake_call_x86)

        r = self.cpp_receipt
        self.assertEqual(r.status, "proved", f"{r.reason}\n{r.elaboration_log}\n{r.kernel_log}")
        self.assertEqual(r.kernel_mode, "both")
        self.assertTrue(r.axioms_none)
        self.assertTrue(r.holes_zero)
        self.assertIn("kernel: new", r.kernel_log)
        self.assertIn("kernel: proved", r.kernel_log)
        self.assertIn("axioms: none", r.kernel_log)
        self.assertIn("0 with holes", r.elaboration_log)
        self.assertEqual(len(r.theorems_verified), 10)

        ok, msg = validate_concurrency_lowering_evidence(self.cpp_evidence)
        self.assertTrue(ok, msg)
        # Even with source_correspondence="proved", progress is conditional on #212/#216 fairness!
        self.assertEqual(self.cpp_evidence["overall_outcome"], "conditional")

    # ------------------------------------------------------------------
    # Negative Controls: Memory Ordering & Competing Publication/Teardown
    # ------------------------------------------------------------------

    def test_negative_weaken_release_to_relaxed_rejected_by_checker_and_antt(self) -> None:
        mutated_ir = self.rust_art.llvm_ir_text.replace(" release,", " monotonic,", 1)
        self.assertNotEqual(mutated_ir, self.rust_art.llvm_ir_text)
        mem = check_publication_protocol(
            rust_stream_protocol_spec(), mutated_ir, self.rust_art.disassembly_text
        )
        self.assertEqual(mem.status, "violated")
        self.assertTrue(any("weakens LLVM ordering" in v for v in mem.violations))
        analysis = build_concurrency_analysis(self.rust_art, mem, self.rust_coro)
        self._assert_dual_kernel_rejected(analysis, "weaken_release")

    def test_negative_weaken_acquire_to_relaxed_rejected(self) -> None:
        mutated_ir = self.cpp_art.llvm_ir_text.replace(" acquire,", " monotonic,", 1)
        self.assertNotEqual(mutated_ir, self.cpp_art.llvm_ir_text)
        mem = check_publication_protocol(
            cpp_seastar_protocol_spec(), mutated_ir, self.cpp_art.disassembly_text
        )
        self.assertEqual(mem.status, "violated")
        self.assertTrue(any("weakens LLVM ordering" in v for v in mem.violations))
        analysis = build_concurrency_analysis(self.cpp_art, mem, self.cpp_coro)
        self._assert_dual_kernel_rejected(analysis, "weaken_acquire")

    def test_negative_missing_seqcst_fence_and_dekker_counterexample_rejected(self) -> None:
        # Strip `xchgb` -> `movb` and remove `lock` + `orl` from seqcst_publish in x86-64 disassembly!
        mutated_asm = re.sub(r"\bxchgb\b", "movb", self.rust_art.disassembly_text)
        mutated_asm = re.sub(r"^\s*[0-9a-f]+:\s+lock\s*$", "", mutated_asm, flags=re.MULTILINE)
        mutated_asm = re.sub(r"^\s*[0-9a-f]+:\s+orl\s+\$0x0,.*$", "", mutated_asm, flags=re.MULTILINE)
        mem = check_publication_protocol(
            rust_stream_protocol_spec(), self.rust_art.llvm_ir_text, mutated_asm
        )
        self.assertEqual(mem.status, "violated")
        self.assertIsNotNone(mem.dekker_counterexample)
        self.assertFalse(mem.dekker_counterexample["left_observes"])
        self.assertFalse(mem.dekker_counterexample["right_observes"])
        analysis = build_concurrency_analysis(self.rust_art, mem, self.rust_coro)
        self._assert_dual_kernel_rejected(analysis, "missing_seqcst_fence")

    def test_negative_competing_publication_teardown_race_rejected(self) -> None:
        # Weaken teardown cmpxchg from `acq_rel` to `monotonic` AND strip LOCK prefix!
        mutated_ir = self.cpp_art.llvm_ir_text.replace(" acq_rel acquire", " monotonic monotonic")
        self.assertNotEqual(mutated_ir, self.cpp_art.llvm_ir_text)
        mutated_asm = re.sub(
            r"(<cpp_seastar_teardown_cas>:.*?)lock\s*\n\s*[0-9a-f]+:\s*cmpxchgb",
            r"\1        10: cmpxchgb",
            self.cpp_art.disassembly_text,
            flags=re.DOTALL,
        )
        mem = check_publication_protocol(cpp_seastar_protocol_spec(), mutated_ir, mutated_asm)
        self.assertEqual(mem.status, "violated")
        self.assertTrue(any("teardown" in v for v in mem.violations))
        analysis = build_concurrency_analysis(self.cpp_art, mem, self.cpp_coro)
        self._assert_dual_kernel_rejected(analysis, "teardown_race")

    def test_negative_payload_store_reordered_after_publish_rejected(self) -> None:
        # Swap the payload store and release atomic store inside `cpp_seastar_publish` in LLVM IR!
        pattern = re.compile(
            r"(define dso_local void @cpp_seastar_publish[^{]*\{\n)(.*?)(^\})",
            re.DOTALL | re.MULTILINE,
        )
        m = pattern.search(self.cpp_art.llvm_ir_text)
        self.assertIsNotNone(m)
        body_lines = m.group(2).splitlines()
        store_idx = [i for i, l in enumerate(body_lines) if l.strip().startswith("store ")]
        self.assertGreaterEqual(len(store_idx), 2)
        i0, i1 = store_idx[0], store_idx[1]
        body_lines[i0], body_lines[i1] = body_lines[i1], body_lines[i0]
        mutated_ir = (
            self.cpp_art.llvm_ir_text[: m.start(2)]
            + "\n".join(body_lines)
            + "\n"
            + self.cpp_art.llvm_ir_text[m.end(2) :]
        )
        mem = check_publication_protocol(
            cpp_seastar_protocol_spec(), mutated_ir, self.cpp_art.disassembly_text
        )
        self.assertEqual(mem.status, "violated")
        self.assertTrue(any("does not write payload before atomic publication" in v for v in mem.violations))
        analysis = build_concurrency_analysis(self.cpp_art, mem, self.cpp_coro)
        self._assert_dual_kernel_rejected(analysis, "payload_after_publish")

    def test_negative_x86_reordered_publish_and_observe_rejected(self) -> None:
        # 1. Swap payload store (offset 0) and release store (offset 8) in x86-64 `rust_stream_publish`!
        pub_pat = re.compile(
            r"(<rust_stream_publish>:\n)(.*?)(\n\s*[0-9a-f]+:\s+retq)",
            re.DOTALL,
        )
        m = pub_pat.search(self.rust_art.disassembly_text)
        self.assertIsNotNone(m)
        insns = [l for l in m.group(2).splitlines() if l.strip()]
        self.assertGreaterEqual(len(insns), 2)
        swapped_asm = (
            self.rust_art.disassembly_text[: m.start(2)]
            + "\n".join(reversed(insns))
            + self.rust_art.disassembly_text[m.end(2) :]
        )
        mem = check_publication_protocol(
            rust_stream_protocol_spec(), self.rust_art.llvm_ir_text, swapped_asm
        )
        self.assertEqual(mem.status, "violated")
        self.assertTrue(any("does not emit payload store before publication store" in v for v in mem.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, mem, self.rust_coro), "x86_pub_reorder"
        )

        # 2. Swap acquire load (offset 8) and payload load (offset 0) in x86-64 `rust_stream_observe`!
        obs_asm = self.rust_art.disassembly_text.replace(
            "movzbl\t0x8(%rdi), %eax", "__TMP_LOAD__"
        ).replace(
            "movq\t(%rdi), %rcx", "movzbl\t0x8(%rdi), %eax"
        ).replace(
            "__TMP_LOAD__", "movq\t(%rdi), %rcx"
        )
        mem2 = check_publication_protocol(
            rust_stream_protocol_spec(), self.rust_art.llvm_ir_text, obs_asm
        )
        self.assertEqual(mem2.status, "violated")
        self.assertTrue(any("loads payload before atomic state load" in v for v in mem2.violations))
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, mem2, self.rust_coro), "x86_obs_reorder"
        )

    def test_negative_admitted_store_load_reordering_rejected(self) -> None:
        mem = check_publication_protocol(
            cpp_seastar_protocol_spec(),
            self.cpp_art.llvm_ir_text,
            self.cpp_art.disassembly_text,
            allow_store_load_reordering=True,
        )
        self.assertEqual(mem.status, "violated")
        self.assertIsNotNone(mem.dekker_counterexample)
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, mem, self.cpp_coro), "admit_sl_reorder"
        )

    def test_negative_stripped_drop_body_rejected(self) -> None:
        drop_pat = re.compile(
            r"(define void @rust_stream_future_drop[^{]*\{\n)(.*?)(^\})",
            re.DOTALL | re.MULTILINE,
        )
        m = drop_pat.search(self.rust_art.llvm_ir_text)
        self.assertIsNotNone(m)
        stripped_ir = (
            self.rust_art.llvm_ir_text[: m.start(2)]
            + "start:\n  ret void\n"
            + self.rust_art.llvm_ir_text[m.end(2) :]
        )
        coro = check_coroutine_lowering(
            rust_stream_future_spec(), stripped_ir, self.rust_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("performs no cleanup or destructor store" in v for v in coro.violations))

    def test_negative_missing_exit_path_unsupported(self) -> None:
        base = rust_stream_future_spec()
        partial_exits = tuple(ep for ep in base.exit_paths if ep.exit_kind != "unwind")
        bad_spec = replace(base, exit_paths=partial_exits)
        coro = check_coroutine_lowering(
            bad_spec, self.rust_art.llvm_ir_text, self.rust_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "unsupported")
        self.assertTrue(any("unwind" in u for u in coro.unsupported_constructs))

    def test_negative_singlethread_syncscope_rejected(self) -> None:
        mutated_ir = self.rust_art.llvm_ir_text.replace(
            " release,", ' syncscope("singlethread") release,', 1
        )
        mem = check_publication_protocol(
            rust_stream_protocol_spec(), mutated_ir, self.rust_art.disassembly_text
        )
        self.assertEqual(mem.status, "violated")
        self.assertTrue(any("singlethread" in v for v in mem.violations))

    def test_negative_missing_seastar_systemwide_memory_barrier_rejected(self) -> None:
        mutated_asm = self.cpp_art.disassembly_text.replace(
            "seastar_systemwide_memory_barrier", "noop_stub_fn"
        )
        mem = check_publication_protocol(
            cpp_seastar_protocol_spec(), self.cpp_art.llvm_ir_text, mutated_asm
        )
        self.assertEqual(mem.status, "violated")
        self.assertTrue(any("systemwide_memory_barrier" in v for v in mem.violations))
        analysis = build_concurrency_analysis(self.cpp_art, mem, self.cpp_coro)
        self._assert_dual_kernel_rejected(analysis, "missing_sys_barrier")

    # ------------------------------------------------------------------
    # Negative Controls: Coroutine Resume States, Pinning & HALO Elision
    # ------------------------------------------------------------------

    def test_negative_corrupted_resume_after_complete_rejected(self) -> None:
        base = rust_stream_future_spec()
        bad_edge = CoroutineEdge(3, 1, "resume", is_internal_step=False, source_permitted=True)
        bad_spec = replace(base, edges=(*base.edges, bad_edge))
        coro = check_coroutine_lowering(
            bad_spec, self.rust_art.llvm_ir_text, self.rust_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("terminal state" in v for v in coro.violations))
        analysis = build_concurrency_analysis(self.rust_art, self.rust_mem, coro)
        self._assert_dual_kernel_rejected(analysis, "resume_after_complete")

    def test_negative_resume_after_cancel_rejected(self) -> None:
        base = cpp_seastar_coroutine_spec()
        bad_edge = CoroutineEdge(4, 2, "resume", is_internal_step=False, source_permitted=True)
        bad_spec = replace(base, edges=(*base.edges, bad_edge))
        coro = check_coroutine_lowering(
            bad_spec, self.cpp_art.llvm_ir_text, self.cpp_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("terminal state" in v for v in coro.violations))
        analysis = build_concurrency_analysis(self.cpp_art, self.cpp_mem, coro)
        self._assert_dual_kernel_rejected(analysis, "resume_after_cancel")

    def test_negative_corrupted_out_of_range_discriminant_rejected(self) -> None:
        base = rust_stream_future_spec()
        bad_edge = CoroutineEdge(1, 99, "resume", is_internal_step=False, source_permitted=False)
        bad_spec = replace(base, edges=(*base.edges, bad_edge))
        coro = check_coroutine_lowering(
            bad_spec, self.rust_art.llvm_ir_text, self.rust_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("corrupted coroutine state discriminant" in v for v in coro.violations))
        analysis = build_concurrency_analysis(self.rust_art, self.rust_mem, coro)
        self._assert_dual_kernel_rejected(analysis, "corrupt_discriminant")

    def test_negative_pin_and_halo_violations_rejected(self) -> None:
        # 1. Broken Pin address stability in Rust
        rust_base = rust_stream_future_spec()
        bad_pin = replace(
            rust_base,
            pin_halo=PinHaloSpec(True, False, True, False, True),
        )
        coro_pin = check_coroutine_lowering(
            bad_pin, self.rust_art.llvm_ir_text, self.rust_art.disassembly_text
        )
        self.assertEqual(coro_pin.safety_status, "violated")
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.rust_art, self.rust_mem, coro_pin), "broken_pin"
        )

        # 2. Escaping HALO stack-elided frame in C++/Seastar
        cpp_base = cpp_seastar_coroutine_spec(halo_elided=True)
        bad_halo = replace(
            cpp_base,
            pin_halo=PinHaloSpec(True, True, True, True, False),
        )
        coro_halo = check_coroutine_lowering(
            bad_halo, self.cpp_art.llvm_ir_text, self.cpp_art.disassembly_text
        )
        self.assertEqual(coro_halo.safety_status, "violated")
        self._assert_dual_kernel_rejected(
            build_concurrency_analysis(self.cpp_art, self.cpp_mem, coro_halo), "escaping_halo"
        )

    # ------------------------------------------------------------------
    # Negative Controls: Omitted Drop (0) & Double Drop (2) Across Exits
    # ------------------------------------------------------------------

    def test_negative_omitted_drop_on_every_exit_path_rejected(self) -> None:
        base = rust_stream_future_spec()
        for exit_kind in (
            "completion",
            "error",
            "unwind",
            "cancel_before_suspend",
            "cancel_after_suspend",
        ):
            with self.subTest(exit_kind=exit_kind):
                mutated_exits = tuple(
                    ExitPathDropRecord(
                        exit_kind,
                        (ResourceDropCheck("stream_holder", True, 0, 0, 1, True),),
                    )
                    if ep.exit_kind == exit_kind
                    else ep
                    for ep in base.exit_paths
                )
                bad_spec = replace(base, exit_paths=mutated_exits)
                coro = check_coroutine_lowering(
                    bad_spec, self.rust_art.llvm_ir_text, self.rust_art.disassembly_text
                )
                self.assertEqual(coro.safety_status, "violated")
                self.assertTrue(any("omitted drop" in v for v in coro.violations))
                if exit_kind in {"unwind", "cancel_before_suspend", "cancel_after_suspend"}:
                    analysis = build_concurrency_analysis(self.rust_art, self.rust_mem, coro)
                    self._assert_dual_kernel_rejected(analysis, f"omit_drop_{exit_kind}")

    def test_negative_double_drop_rejected_by_checker_and_antt(self) -> None:
        base = cpp_seastar_coroutine_spec()
        mutated_exits = tuple(
            ExitPathDropRecord(
                "cancel_after_suspend",
                (
                    ResourceDropCheck("gate_holder", True, 2, 2, 1, True),
                    ResourceDropCheck("defer_guard", True, 1, 1, 1, True),
                ),
            )
            if ep.exit_kind == "cancel_after_suspend"
            else ep
            for ep in base.exit_paths
        )
        bad_spec = replace(base, exit_paths=mutated_exits)
        coro = check_coroutine_lowering(
            bad_spec, self.cpp_art.llvm_ir_text, self.cpp_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("double/multi drop" in v for v in coro.violations))
        analysis = build_concurrency_analysis(self.cpp_art, self.cpp_mem, coro)
        self._assert_dual_kernel_rejected(analysis, "double_drop_cancel_after")

    # ------------------------------------------------------------------
    # Negative Controls: Infinite Internal Loop & Dropped Wake Registration
    # ------------------------------------------------------------------

    def test_negative_injected_internal_self_loop_rejected(self) -> None:
        base = rust_stream_future_spec()
        loop_edge = CoroutineEdge(1, 1, "internal_step", is_internal_step=True, source_permitted=True)
        bad_spec = replace(
            base,
            edges=(*base.edges, loop_edge),
            allowed_source_edges=base.allowed_source_edges | {(1, 1, "internal_step")},
        )
        coro = check_coroutine_lowering(
            bad_spec, self.rust_art.llvm_ir_text, self.rust_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("infinite internal execution loop" in v for v in coro.violations))
        analysis = build_concurrency_analysis(self.rust_art, self.rust_mem, coro)
        self._assert_dual_kernel_rejected(analysis, "internal_self_loop")

    def test_negative_injected_ir_cfg_cycle_rejected(self) -> None:
        # Inject a genuine infinite loop basic block backedge inside `seastar_coro_stream_op.resume`!
        marker = "define internal fastcc void @seastar_coro_stream_op.resume"
        idx = self.cpp_art.llvm_ir_text.find(marker)
        self.assertNotEqual(idx, -1)
        brace = self.cpp_art.llvm_ir_text.find("{", idx)
        injected_ir = (
            self.cpp_art.llvm_ir_text[: brace + 1]
            + "\n  br label %injected_spin\ninjected_spin:\n  br label %injected_spin\n"
            + self.cpp_art.llvm_ir_text[brace + 1 :]
        )
        coro = check_coroutine_lowering(
            cpp_seastar_coroutine_spec(), injected_ir, self.cpp_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("internal CFG cycle" in v for v in coro.violations))
        analysis = build_concurrency_analysis(self.cpp_art, self.cpp_mem, coro)
        self._assert_dual_kernel_rejected(analysis, "ir_cfg_cycle")

    def test_negative_dropped_waker_registration_rejected(self) -> None:
        base = rust_stream_future_spec()
        mutated_edges = tuple(
            replace(e, wake_registered_x86=False) if e.requires_wake else e for e in base.edges
        )
        bad_spec = replace(base, edges=mutated_edges)
        coro = check_coroutine_lowering(
            bad_spec, self.rust_art.llvm_ir_text, self.rust_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("dropped wake registration" in v for v in coro.violations))
        analysis = build_concurrency_analysis(self.rust_art, self.rust_mem, coro)
        self._assert_dual_kernel_rejected(analysis, "dropped_waker")

    # ------------------------------------------------------------------
    # Negative Controls: Stage Separation, Forgery & Cross-Artifact Replay
    # ------------------------------------------------------------------

    def test_negative_discharged_by_safety_true_rejected(self) -> None:
        base = cpp_seastar_coroutine_spec()
        bad_fairness = replace(base.fairness, discharged_by_safety=True)
        bad_spec = replace(base, fairness=bad_fairness)
        coro = check_coroutine_lowering(
            bad_spec, self.cpp_art.llvm_ir_text, self.cpp_art.disassembly_text
        )
        self.assertEqual(coro.safety_status, "violated")
        self.assertTrue(any("discharged_by_safety" in v for v in coro.violations))

        tampered = copy.deepcopy(self.cpp_evidence)
        tampered["progress"]["discharged_by_safety"] = True
        ok, reason = validate_concurrency_lowering_evidence(tampered)
        self.assertFalse(ok)
        self.assertIn("discharged_by_safety", reason)

    def test_negative_non_preservation_evidence_kinds_rejected(self) -> None:
        # Extraction receipt itself must NEVER pass preservation validation!
        ok, reason = validate_concurrency_lowering_evidence(self.rust_art.receipt)
        self.assertFalse(ok)
        self.assertIn("concurrency-extraction-only", reason)

        for bogus_kind in (
            "compilation-only",
            "hash-only",
            "differential-run-only",
            "disassembly-only",
        ):
            forged = copy.deepcopy(self.rust_evidence)
            forged["evidence_kind"] = bogus_kind
            ok, _ = validate_concurrency_lowering_evidence(forged)
            self.assertFalse(ok, f"expected {bogus_kind!r} to be rejected")

    def test_negative_tampered_and_cross_artifact_receipts_rejected(self) -> None:
        # 1. Cross-artifact replay: attach Rust dual-kernel receipt to C++/Seastar analysis -> raises!
        with self.assertRaises(ConcurrencyProofError):
            attach_concurrency_replay(self.cpp_analysis, self.rust_receipt)

        # 2. Tamper overall_outcome from "conditional" to "proved"
        tampered_outcome = copy.deepcopy(self.cpp_evidence)
        tampered_outcome["overall_outcome"] = "proved"
        ok, _ = validate_concurrency_lowering_evidence(tampered_outcome)
        self.assertFalse(ok)

        # 3. Tamper kernel_receipt axioms_none / holes_zero / kernel_mode
        for field_name, bad_val in (
            ("axioms_none", False),
            ("holes_zero", False),
            ("kernel_mode", "new"),
            ("theorems_verified", []),
        ):
            tampered = copy.deepcopy(self.rust_evidence)
            tampered["kernel_receipt"][field_name] = bad_val
            ok, _ = validate_concurrency_lowering_evidence(tampered)
            self.assertFalse(ok, f"expected tampering {field_name}={bad_val!r} to fail closed")

        # 4. Tamper extracted facts inside evidence (fingerprint mismatch)
        tampered_facts = copy.deepcopy(self.rust_evidence)
        tampered_facts["memory_ordering"]["extracted_facts"]["pub_llvm_order"] = "relaxed"
        ok, reason = validate_concurrency_lowering_evidence(tampered_facts)
        self.assertFalse(ok)
        self.assertIn("analysis_fingerprint", reason)


if __name__ == "__main__":
    unittest.main()
