"""Comprehensive positive and fail-closed negative control tests for M2 LLVM IR correspondence (#201)."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.executable.llvm_ir import (
    DEFAULT_TOOLCHAIN_IMAGE,
    X86_64_LINUX_DATALAYOUT,
    X86_64_LINUX_TRIPLE,
    DataLayout,
    DiscriminantSpec,
    FieldSpec,
    LlvmParseError,
    ProofReplayError,
    SourceFunctionSpec,
    StructLayoutSpec,
    alignment_divides,
    attach_dual_kernel_replay,
    buf_append_spec,
    check_correspondence,
    compute_gep_offset,
    compute_type_layout,
    extract_validation_fixture,
    generate_antt_obligations,
    make_profile,
    parse_llvm_ir,
    parse_llvm_type,
    scalar_convert_add_spec,
    slice_lookup_spec,
    spec_from_shared_unit,
    validate_preservation_evidence,
    verify_antt_obligations,
)
from cpp_contracts.shared.schema import canonical_digest, unit_fingerprint


def _detect_toolchain_mode() -> tuple[bool, str | None]:
    """Return (available, container_image_or_None) for real Clang/rustc/AnTT execution."""
    if shutil.which("antt") and shutil.which("antt-core") and shutil.which("clang++") and shutil.which("rustc"):
        return True, None
    if shutil.which("podman"):
        probe = subprocess.run(
            ["podman", "image", "exists", DEFAULT_TOOLCHAIN_IMAGE],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if probe.returncode == 0:
            return True, DEFAULT_TOOLCHAIN_IMAGE
    return False, None


TOOLCHAIN_AVAILABLE, CONTAINER_IMAGE = _detect_toolchain_mode()


# Representative real LLVM IR snippets (for fast deterministic unit + negative mutation tests
# independent of container startup latency; real Clang/rustc extraction is tested below too).
SAMPLE_SCALAR_O2_LL = f"""\
source_filename = "sample.rs"
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"

define noundef range(i64 0, 4294967296) i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) unnamed_addr #0 {{
start:
  %_3 = add i32 %b, %a
  %_0 = zext i32 %_3 to i64
  ret i64 %_0
}}
"""

SAMPLE_SLICE_O2_LL = f"""\
source_filename = "sample.cpp"
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"

define dso_local range(i32 -1, 256) i32 @slice_lookup(ptr readonly captures(none) %0, i64 %1, i64 noundef %2) local_unnamed_addr #1 {{
  %4 = icmp ult i64 %2, %1
  br i1 %4, label %5, label %9

5:                                                ; preds = %3
  %6 = getelementptr inbounds nuw i8, ptr %0, i64 %2
  %7 = load i8, ptr %6, align 1, !tbaa !7
  %8 = zext i8 %7 to i32
  br label %9

9:                                                ; preds = %3, %5
  %10 = phi i32 [ %8, %5 ], [ -1, %3 ]
  ret i32 %10
}}
"""

SAMPLE_BUF_RUST_O2_LL = f"""\
source_filename = "sample.rs"
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"

define noundef i1 @buf_append(ptr noalias nofree noundef align 8 captures(none) dereferenceable(24) %b, i8 noundef zeroext %val) unnamed_addr #0 {{
start:
  %0 = getelementptr inbounds nuw i8, ptr %b, i64 8
  %_4 = load i64, ptr %0, align 8, !noundef !5
  %1 = getelementptr inbounds nuw i8, ptr %b, i64 16
  %_5 = load i64, ptr %1, align 8, !noundef !5
  %_3 = icmp ult i64 %_4, %_5
  br i1 %_3, label %bb1, label %bb3

bb1:                                              ; preds = %start
  %_7 = load ptr, ptr %b, align 8, !noundef !5
  %_6 = getelementptr inbounds nuw i8, ptr %_7, i64 %_4
  store i8 %val, ptr %_6, align 1
  %2 = add nuw i64 %_4, 1
  store i64 %2, ptr %0, align 8
  br label %bb3

bb3:                                              ; preds = %start, %bb1
  ret i1 %_3
}}
"""

SAMPLE_BUF_CPP_O0_LL = f"""\
source_filename = "sample.cpp"
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"

%struct.ByteBuf = type {{ ptr, i64, i64 }}

define dso_local zeroext i1 @buf_append(ptr noundef %0, i8 noundef zeroext %1) #0 {{
  %3 = alloca i1, align 1
  %4 = alloca ptr, align 8
  %5 = alloca i8, align 1
  store ptr %0, ptr %4, align 8
  store i8 %1, ptr %5, align 1
  %6 = load ptr, ptr %4, align 8
  %7 = getelementptr inbounds nuw %struct.ByteBuf, ptr %6, i32 0, i32 1
  %8 = load i64, ptr %7, align 8
  %9 = load ptr, ptr %4, align 8
  %10 = getelementptr inbounds nuw %struct.ByteBuf, ptr %9, i32 0, i32 2
  %11 = load i64, ptr %10, align 8
  %12 = icmp ult i64 %8, %11
  br i1 %12, label %13, label %28

13:                                               ; preds = %2
  %14 = load i8, ptr %5, align 1
  %15 = load ptr, ptr %4, align 8
  %16 = getelementptr inbounds nuw %struct.ByteBuf, ptr %15, i32 0, i32 0
  %17 = load ptr, ptr %16, align 8
  %18 = load ptr, ptr %4, align 8
  %19 = getelementptr inbounds nuw %struct.ByteBuf, ptr %18, i32 0, i32 1
  %20 = load i64, ptr %19, align 8
  %21 = getelementptr inbounds nuw i8, ptr %17, i64 %20
  store i8 %14, ptr %21, align 1
  %22 = load ptr, ptr %4, align 8
  %23 = getelementptr inbounds nuw %struct.ByteBuf, ptr %22, i32 0, i32 1
  %24 = load i64, ptr %23, align 8
  %25 = add i64 %24, 1
  %26 = load ptr, ptr %4, align 8
  %27 = getelementptr inbounds nuw %struct.ByteBuf, ptr %26, i32 0, i32 1
  store i64 %25, ptr %27, align 8
  store i1 true, ptr %3, align 1
  br label %29

28:                                               ; preds = %2
  store i1 false, ptr %3, align 1
  br label %29

29:                                               ; preds = %28, %13
  %30 = load i1, ptr %3, align 1
  ret i1 %30
}}
"""


class TestDataLayoutAndParser(unittest.TestCase):
    def test_datalayout_struct_and_gep_equivalence(self):
        dl = DataLayout.parse(X86_64_LINUX_DATALAYOUT)
        self.assertEqual(dl.endianness, "little")
        self.assertEqual(dl.pointer_width_bits, 64)
        self.assertEqual(dl.pointer_align_bytes, 8)
        self.assertEqual(dl.int_align_bytes(64), 8)
        self.assertEqual(dl.int_align_bytes(32), 4)
        self.assertEqual(dl.int_align_bytes(8), 1)

        named = {
            "%struct.SliceView": parse_llvm_type("{ ptr, i64 }"),
            "%struct.ByteBuf": parse_llvm_type("{ ptr, i64, i64 }"),
            "%struct.Packed": parse_llvm_type("<{ i8, i64 }>"),
        }
        buf_layout = compute_type_layout(parse_llvm_type("%struct.ByteBuf"), dl, named)
        self.assertEqual(buf_layout.size_bytes, 24)
        self.assertEqual(buf_layout.abi_align_bytes, 8)
        self.assertEqual(buf_layout.field_offsets, (0, 8, 16))

        packed_layout = compute_type_layout(parse_llvm_type("%struct.Packed"), dl, named)
        self.assertEqual(packed_layout.size_bytes, 9)
        self.assertEqual(packed_layout.abi_align_bytes, 1)
        self.assertEqual(packed_layout.field_offsets, (0, 1))

        # -O0 struct GEP and -O2 byte GEP must resolve to the exact same byte offset (16).
        o0_gep = compute_gep_offset(
            parse_llvm_type("%struct.ByteBuf"),
            [(parse_llvm_type("i32"), "0"), (parse_llvm_type("i32"), "2")],
            dl,
            named,
        )
        o2_gep = compute_gep_offset(
            parse_llvm_type("i8"),
            [(parse_llvm_type("i64"), "16")],
            dl,
            named,
        )
        self.assertTrue(o0_gep.is_constant and o2_gep.is_constant)
        self.assertEqual(o0_gep.const_offset_bytes, 16)
        self.assertEqual(o2_gep.const_offset_bytes, 16)

    def test_alignment_divides_rules(self):
        self.assertTrue(alignment_divides(8, 8))
        self.assertTrue(alignment_divides(8, 4))
        self.assertTrue(alignment_divides(8, 1))
        self.assertFalse(alignment_divides(8, 16))
        self.assertFalse(alignment_divides(1, 4))
        self.assertFalse(alignment_divides(8, 0))
        self.assertFalse(alignment_divides(8, 3))

    def test_canonicalization_and_metadata_parsing(self):
        mod1 = parse_llvm_ir(SAMPLE_SCALAR_O2_LL)
        mod2 = parse_llvm_ir("; leading comment\n\n" + SAMPLE_SCALAR_O2_LL + "\n; trailing\n")
        self.assertEqual(mod1.canonical_digest(), mod2.canonical_digest())
        self.assertNotEqual(mod1.raw_sha256, mod2.raw_sha256)

        mutated = parse_llvm_ir(SAMPLE_SCALAR_O2_LL.replace("add i32", "add nuw i32"))
        self.assertNotEqual(mod1.canonical_digest(), mutated.canonical_digest())

    def test_empty_ir_fails_parse(self):
        with self.assertRaises(LlvmParseError):
            parse_llvm_ir("   \n  ")


class TestFailClosedNegativeControls(unittest.TestCase):
    """Every negative control MUST fail closed (violated / unsupported / rejected)."""

    def test_negative_alter_parameter_alignment(self):
        mutated = SAMPLE_BUF_RUST_O2_LL.replace("align 8", "align 16", 1)
        spec = buf_append_spec("rust", "release")
        res = check_correspondence(spec, parse_llvm_ir(mutated))
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertEqual(res.overall_outcome, "violated")
        self.assertTrue(any("align 16" in v for v in res.violations))

    def test_negative_alter_load_store_alignment(self):
        mutated = SAMPLE_BUF_RUST_O2_LL.replace("load i64, ptr %0, align 8", "load i64, ptr %0, align 16")
        spec = buf_append_spec("rust", "release")
        res = check_correspondence(spec, parse_llvm_ir(mutated))
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertTrue(any("load align 16" in v for v in res.violations))

        mutated_byte = SAMPLE_SLICE_O2_LL.replace("load i8, ptr %6, align 1", "load i8, ptr %6, align 4")
        res_slice = check_correspondence(slice_lookup_spec("cpp", "release"), parse_llvm_ir(mutated_byte))
        self.assertEqual(res_slice.llvm_refinement, "violated")
        self.assertTrue(any("load align 4" in v for v in res_slice.violations))

    def test_negative_inject_unjustified_nuw_nsw_exact(self):
        spec = scalar_convert_add_spec("rust", "release")
        for flag in ("nuw", "nsw"):
            mutated = SAMPLE_SCALAR_O2_LL.replace("add i32 %b, %a", f"add {flag} i32 %b, %a")
            res = check_correspondence(spec, parse_llvm_ir(mutated))
            self.assertEqual(res.llvm_refinement, "violated", f"expected {flag} injection to be rejected")
            self.assertEqual(res.overall_outcome, "violated")
            self.assertTrue(any(f"`{flag}`" in v for v in res.violations))

        # Inject `disjoint` poison flag on `or` without disjoint-bits precondition
        or_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %q = or disjoint i32 %a, %b
  %r = zext i32 %q to i64
  ret i64 %r
}}
"""
        res_disjoint = check_correspondence(spec, parse_llvm_ir(or_ll))
        self.assertEqual(res_disjoint.llvm_refinement, "violated")
        self.assertTrue(any("`disjoint`" in v for v in res_disjoint.violations))

    def test_negative_alter_struct_field_offset_and_gep_index(self):
        # 1. Alter byte offset 8 -> 12 in -O2 IR
        mutated_off = SAMPLE_BUF_RUST_O2_LL.replace("i8, ptr %b, i64 8", "i8, ptr %b, i64 12")
        res_off = check_correspondence(buf_append_spec("rust", "release"), parse_llvm_ir(mutated_off))
        self.assertEqual(res_off.llvm_refinement, "violated")
        self.assertTrue(any("offset 12" in v for v in res_off.violations))

        # 2. Swap len (8) and cap (16) offsets in -O2 IR -> caught by exact semantic boundary check!
        swapped = SAMPLE_BUF_RUST_O2_LL.replace("i64 8", "i64 99").replace("i64 16", "i64 8").replace("i64 99", "i64 16")
        res_swap = check_correspondence(buf_append_spec("rust", "release"), parse_llvm_ir(swapped))
        self.assertEqual(res_swap.llvm_refinement, "violated")

        # 3. Alter -O0 struct GEP field index (i32 1 -> i32 2)
        mutated_o0 = SAMPLE_BUF_CPP_O0_LL.replace(
            "%7 = getelementptr inbounds nuw %struct.ByteBuf, ptr %6, i32 0, i32 1",
            "%7 = getelementptr inbounds nuw %struct.ByteBuf, ptr %6, i32 0, i32 2",
        )
        res_o0 = check_correspondence(buf_append_spec("cpp", "dev"), parse_llvm_ir(mutated_o0))
        self.assertEqual(res_o0.llvm_refinement, "violated")

        # 4. Alter named struct definition layout (%struct.ByteBuf = type { ptr, i32, i64 })
        mutated_struct = SAMPLE_BUF_CPP_O0_LL.replace(
            "%struct.ByteBuf = type { ptr, i64, i64 }",
            "%struct.ByteBuf = type { ptr, i32, i32 }",
        )
        res_struct = check_correspondence(buf_append_spec("cpp", "dev"), parse_llvm_ir(mutated_struct))
        self.assertEqual(res_struct.llvm_refinement, "violated")
        self.assertTrue(any("layout mismatch" in v for v in res_struct.violations))

    def test_negative_unjustified_noalias_and_nonnull(self):
        # C++ `ByteBuf*` does NOT guarantee `noalias` unless __restrict
        mutated_noalias = SAMPLE_BUF_CPP_O0_LL.replace("ptr noundef %0", "ptr noalias noundef %0")
        res_noalias = check_correspondence(buf_append_spec("cpp", "dev"), parse_llvm_ir(mutated_noalias))
        self.assertEqual(res_noalias.llvm_refinement, "violated")
        self.assertTrue(any("noalias" in v for v in res_noalias.violations))

        # slice_lookup allows empty slice (len == 0) with null ptr -> `nonnull` is unjustified!
        mutated_nonnull = SAMPLE_SLICE_O2_LL.replace("ptr readonly", "ptr nonnull readonly")
        res_nonnull = check_correspondence(slice_lookup_spec("cpp", "release"), parse_llvm_ir(mutated_nonnull))
        self.assertEqual(res_nonnull.llvm_refinement, "violated")
        self.assertTrue(any("nonnull" in v for v in res_nonnull.violations))

    def test_negative_unsupported_intrinsic_and_external_call_and_inline_asm(self):
        spec = scalar_convert_add_spec("rust", "release")

        # 1. Unsupported LLVM intrinsic (@llvm.bswap.i32) -> MUST be `unsupported`, NEVER `proved`!
        intrinsic_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare i32 @llvm.bswap.i32(i32)
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %s = add i32 %a, %b
  %sw = call i32 @llvm.bswap.i32(i32 %s)
  %r = zext i32 %sw to i64
  ret i64 %r
}}
"""
        res_intr = check_correspondence(spec, parse_llvm_ir(intrinsic_ll))
        self.assertEqual(res_intr.llvm_refinement, "unsupported")
        self.assertEqual(res_intr.overall_outcome, "unsupported")
        self.assertTrue(any("llvm.bswap.i32" in u for u in res_intr.unsupported_constructs))

        # 2. Unknown external call -> MUST be `unsupported` (never silent axiom!)
        ext_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare i32 @unverified_helper(i32, i32)
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %s = call i32 @unverified_helper(i32 %a, i32 %b)
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_ext = check_correspondence(spec, parse_llvm_ir(ext_ll))
        self.assertEqual(res_ext.llvm_refinement, "unsupported")
        self.assertTrue(any("unverified_helper" in u for u in res_ext.unsupported_constructs))

        # 3. Inline assembly -> MUST be `unsupported`!
        asm_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %s = call i32 asm "addl $1, $0", "=r,r,0"(i32 %b, i32 %a)
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_asm = check_correspondence(spec, parse_llvm_ir(asm_ll))
        self.assertEqual(res_asm.llvm_refinement, "unsupported")
        self.assertTrue(any("inline assembly" in u for u in res_asm.unsupported_constructs))

    def test_negative_swap_dev_release_receipt_and_mutate_datalayout_triple(self):
        mod = parse_llvm_ir(SAMPLE_SCALAR_O2_LL)
        # Construct a valid `dev` receipt, then try to validate it against a `release` spec!
        dev_payload = {
            "evidence_kind": "llvm-ir-extraction-only",
            "language": "rust",
            "profile_id": "dev",
            "opt_level": 0,
            "llvm_ir_sha256": mod.raw_sha256,
            "target_triple": X86_64_LINUX_TRIPLE,
            "target_datalayout": X86_64_LINUX_DATALAYOUT,
        }
        dev_receipt = {**dev_payload, "receipt_fingerprint": canonical_digest(dev_payload)}

        release_spec = scalar_convert_add_spec("rust", "release")
        res_swapped = check_correspondence(release_spec, mod, extraction_receipt=dev_receipt)
        self.assertEqual(res_swapped.llvm_refinement, "violated")
        self.assertTrue(any("profile mismatch" in v for v in res_swapped.violations))

        # Mutate target datalayout (e.g. big-endian `E-` or altered i64 alignment `i64:32`)
        bad_dl = SAMPLE_SCALAR_O2_LL.replace("i64:64", "i64:32")
        res_dl = check_correspondence(release_spec, parse_llvm_ir(bad_dl))
        self.assertEqual(res_dl.llvm_refinement, "violated")
        self.assertTrue(any("datalayout mismatch" in v for v in res_dl.violations))

        # Mutate target triple
        bad_triple = SAMPLE_SCALAR_O2_LL.replace(X86_64_LINUX_TRIPLE, "aarch64-unknown-linux-gnu")
        res_triple = check_correspondence(release_spec, parse_llvm_ir(bad_triple))
        self.assertEqual(res_triple.llvm_refinement, "violated")
        self.assertTrue(any("triple mismatch" in v for v in res_triple.violations))

    def test_negative_reject_compilation_hash_differential_disassembly_only_evidence(self):
        for fake_kind in (
            "llvm-ir-extraction-only",
            "compilation-only",
            "hash-only",
            "differential-run-only",
            "disassembly-only",
        ):
            ok, reason = validate_preservation_evidence({
                "evidence_kind": fake_kind,
                "llvm_refinement": "proved",
                "dual_kernel_replay": "proved",
                "kernel_receipt": {"kernel_mode": "both", "axioms_none": True},
            })
            self.assertFalse(ok, f"{fake_kind} MUST be rejected")
            self.assertIn("cannot establish preservation", reason)

        # Also reject checked llvm_refinement WITHOUT dual_kernel_replay (even with allowlisted kind)!
        res = check_correspondence(scalar_convert_add_spec("rust", "release"), parse_llvm_ir(SAMPLE_SCALAR_O2_LL))
        self.assertEqual(res.llvm_refinement, "proved")
        self.assertEqual(res.dual_kernel_replay, "not-run")
        self.assertEqual(res.overall_outcome, "unproved")
        ok, reason = validate_preservation_evidence(res.to_dict())
        self.assertFalse(ok)
        self.assertIn("checked-llvm-ir-correspondence", reason)

        # Even if evidence_kind is forged to the allowlisted kind without dual_kernel_replay -> rejected!
        forged = {**res.to_dict(), "evidence_kind": "checked-llvm-ir-correspondence"}
        ok2, reason2 = validate_preservation_evidence(forged)
        self.assertFalse(ok2)
        self.assertIn("overall_outcome", reason2)

    def test_negative_untracked_inlined_callee_and_split_fragment(self):
        inlined_ll = SAMPLE_SCALAR_O2_LL.replace(
            "%_3 = add i32 %b, %a",
            "%_3 = add i32 %b, %a, !dbg !12",
        ) + """
!10 = distinct !DISubprogram(name: "helper_add", linkageName: "_ZN4core10helper_addE")
!11 = !DILocation(line: 4, column: 5, scope: !10)
!12 = !DILocation(line: 9, column: 3, scope: !10, inlinedAt: !11)
"""
        spec = scalar_convert_add_spec("rust", "release")
        res_inlined = check_correspondence(spec, parse_llvm_ir(inlined_ll))
        self.assertEqual(res_inlined.llvm_refinement, "unsupported")
        self.assertEqual(len(res_inlined.inlining_and_splitting["inlined_callees"]), 1)

        split_ll = SAMPLE_BUF_RUST_O2_LL + """
define internal void @buf_append.cold() {
entry:
  unreachable
}
"""
        res_split = check_correspondence(buf_append_spec("rust", "release"), parse_llvm_ir(split_ll))
        self.assertEqual(res_split.llvm_refinement, "unsupported")
        self.assertEqual(res_split.inlining_and_splitting["split_fragments"], ["buf_append.cold"])

    def test_negative_off_by_one_bounds_check(self):
        # Change `icmp ult` -> `icmp ule` in slice_lookup -> caught symbolically!
        buggy = SAMPLE_SLICE_O2_LL.replace("icmp ult i64 %2, %1", "icmp ule i64 %2, %1")
        res = check_correspondence(slice_lookup_spec("cpp", "release"), parse_llvm_ir(buggy))
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertTrue(any("predicate is 'ule'" in v for v in res.violations))

    def test_enum_discriminant_layout_positive_and_negative(self):
        enum_layout = StructLayoutSpec(
            name="OptionU64",
            llvm_type_names=("%enum.OptionU64",),
            size_bytes=16,
            align_bytes=8,
            fields=(
                FieldSpec("tag", 0, 0, 1, 1, "i8"),
                FieldSpec("payload", 1, 8, 8, 8, "i64"),
            ),
            discriminant=DiscriminantSpec(tag_offset_bytes=0, tag_bits=8, signed=False, valid_tags=(0, 1)),
        )
        base_spec = scalar_convert_add_spec("rust", "release")
        spec = SourceFunctionSpec(**{**base_spec.__dict__, "struct_layouts": (enum_layout,)})

        ok_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
%enum.OptionU64 = type {{ i8, i64 }}
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_ok = check_correspondence(spec, parse_llvm_ir(ok_ll))
        self.assertEqual(res_ok.llvm_refinement, "proved")
        self.assertTrue(any(o.location == "%enum.OptionU64.discriminant" and o.status == "discharged" for o in res_ok.obligations))

        # Mutate discriminant tag width i8 -> i32 -> MUST fail closed!
        bad_ll = ok_ll.replace("%enum.OptionU64 = type { i8, i64 }", "%enum.OptionU64 = type { i32, i64 }")
        res_bad = check_correspondence(spec, parse_llvm_ir(bad_ll))
        self.assertEqual(res_bad.llvm_refinement, "violated")
        self.assertTrue(any("discriminant tag type" in v for v in res_bad.violations))

    def test_modeled_overflow_intrinsic_and_declared_inlining_and_proof_refusal(self):
        # Modeled llvm.uadd.with.overflow.i32 + extractvalue when explicitly permitted by spec
        intr_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare {{ i32, i1 }} @llvm.uadd.with.overflow.i32(i32, i32)
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %ov = call {{ i32, i1 }} @llvm.uadd.with.overflow.i32(i32 %a, i32 %b), !dbg !12
  %sum = extractvalue {{ i32, i1 }} %ov, 0
  %r = zext i32 %sum to i64
  ret i64 %r
}}
!10 = distinct !DISubprogram(name: "wrapping_add", linkageName: "_ZN4core12wrapping_addE")
!11 = !DILocation(line: 2, column: 1, scope: !10)
!12 = !DILocation(line: 5, column: 3, scope: !10, inlinedAt: !11)
"""
        base = scalar_convert_add_spec("rust", "release")
        spec_allowed = SourceFunctionSpec(
            **{
                **base.__dict__,
                "allowed_intrinsics": (*base.allowed_intrinsics, "llvm.uadd.with.overflow."),
                "allowed_inlined_callees": ("_ZN4core12wrapping_addE",),
            }
        )
        res = check_correspondence(spec_allowed, parse_llvm_ir(intr_ll))
        self.assertEqual(res.llvm_refinement, "proved")
        self.assertEqual(res.inlining_and_splitting["inlined_callees"][0]["callee"], "_ZN4core12wrapping_addE")

        # generate_antt_obligations MUST refuse violated correspondence by default!
        bad_res = check_correspondence(base, parse_llvm_ir(SAMPLE_SCALAR_O2_LL.replace("add i32", "add nuw i32")))
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ProofReplayError):
                generate_antt_obligations(bad_res, base, tmp)


class TestSharedSchemaAdapter(unittest.TestCase):
    def test_adapt_validated_rust_shared_unit(self):
        span = {
            "begin": {"file": "src/lib.rs", "line": 1, "column": 1, "offset": 0},
            "end": {"file": "src/lib.rs", "line": 3, "column": 1, "offset": 40},
        }
        u32_ty = {"kind": "integer", "bits": 32, "signed": False, "source_type": "u32"}
        u64_ty = {"kind": "integer", "bits": 64, "signed": False, "source_type": "u64"}
        unit = {
            "target_id": "rustc:" + "a" * 64,
            "qualified_name": "demo::scalar_convert_add",
            "language": "rust",
            "profile_id": "release",
            "source": span,
            "extraction_status": "extracted",
            "closure_status": "extracted",
            "unsupported_reason": None,
            "parameters": [
                {"id": "p0", "name": "a", "type": u32_ty, "source": span},
                {"id": "p1", "name": "b", "type": u32_ty, "source": span},
            ],
            "result_type": u64_ty,
            "body": {
                "id": "s0",
                "op": "scope",
                "source": span,
                "type": u64_ty,
                "cleanup": {"order": "reverse-completed-declarations", "transition": "end-scalar-lifetime"},
                "statements": [
                    {
                        "id": "s1",
                        "op": "return",
                        "source": span,
                        "type": u64_ty,
                        "value": {
                            "id": "e0",
                            "op": "convert",
                            "source": span,
                            "type": u64_ty,
                            "rule": "congruent-modulo-destination-width",
                            "requires": [],
                            "outcomes": ["normal"],
                            "value": {
                                "id": "e1",
                                "op": "binary",
                                "source": span,
                                "type": u32_ty,
                                "operator": "+",
                                "domain": {"arithmetic": "machine", "type": u32_ty, "overflow": "modulo-2^bits"},
                                "requires": [],
                                "outcomes": ["normal"],
                                "left": {"id": "e2", "op": "parameter", "source": span, "type": u32_ty, "parameter": "p0", "requires": []},
                                "right": {"id": "e3", "op": "parameter", "source": span, "type": u32_ty, "parameter": "p1", "requires": []},
                            },
                        },
                    }
                ],
            },
            "dependencies": [],
            "assumptions": [],
            "contract": {
                "status": "ready",
                "requires": [],
                "ensures": [],
                "outcomes": {"throws": [], "panics": "forbidden"},
                "modifies": [],
                "models": {},
                "proof": None,
                "annotation_source": {"file": "src/lib.rs", "line": 1},
                "contract_fingerprint": "b" * 64,
            },
            "freshness": {
                "source_fingerprint": "c" * 64,
                "dependency_fingerprint": "d" * 64,
                "ir_fingerprint": "e" * 64,
                "contract_fingerprint": "b" * 64,
                "profile_input_fingerprint": "f" * 64,
                "compiler_fingerprint": "1" * 64,
                "frontend_fingerprint": "2" * 64,
            },
            "source_receipt": {
                "language": "rust",
                "crate_name": "demo",
                "def_path": "demo::scalar_convert_add",
                "mir_stage": "optimized",
                "target_triple": X86_64_LINUX_TRIPLE,
                "profile_name": "release",
                "macro_version": "1.0.0",
                "pointer_width": 64,
                "mutable_parameters": [],
            },
        }
        unit["unit_fingerprint"] = unit_fingerprint(unit)

        spec = spec_from_shared_unit(unit, function_name="scalar_convert_add", profile=make_profile("rust", "release"))
        self.assertEqual(spec.language, "rust")
        self.assertEqual(spec.return_type, "i64")
        self.assertEqual(len(spec.arithmetic_rules), 1)
        self.assertEqual(spec.arithmetic_rules[0].overflow_mode, "wrapping")

        # Valid wrapping LLVM IR passes; injected `nuw`, `sub`-for-`add`, and `ret poison` ALL fail closed!
        ok_res = check_correspondence(spec, parse_llvm_ir(SAMPLE_SCALAR_O2_LL))
        self.assertEqual(ok_res.llvm_refinement, "proved")
        bad_nuw = check_correspondence(
            spec, parse_llvm_ir(SAMPLE_SCALAR_O2_LL.replace("add i32", "add nuw i32"))
        )
        self.assertEqual(bad_nuw.llvm_refinement, "violated")

        bad_sub = check_correspondence(
            spec, parse_llvm_ir(SAMPLE_SCALAR_O2_LL.replace("add i32 %b, %a", "sub i32 %a, %b"))
        )
        self.assertEqual(bad_sub.llvm_refinement, "violated")
        self.assertTrue(any("symbolic mismatch" in v for v in bad_sub.violations))

        bad_poison_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  ret i64 poison
}}
"""
        bad_poison = check_correspondence(spec, parse_llvm_ir(bad_poison_ll))
        self.assertEqual(bad_poison.llvm_refinement, "violated")
        self.assertTrue(any("poison" in v for v in bad_poison.violations))

        # Unknown behavior_kind MUST fail closed as `unsupported` (never `proved`!)
        unknown_spec = SourceFunctionSpec(**{**spec.__dict__, "behavior_kind": "unmodeled_custom_kind"})
        res_unknown = check_correspondence(unknown_spec, parse_llvm_ir(SAMPLE_SCALAR_O2_LL))
        self.assertEqual(res_unknown.llvm_refinement, "unsupported")
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ProofReplayError):
                generate_antt_obligations(res_unknown, unknown_spec, tmp, allow_violated_probe=True)

        # If real toolchain is available, replay shared_scalar_unit through BOTH AnTT kernels (positive + sub-negative)!
        if TOOLCHAIN_AVAILABLE:
            with tempfile.TemporaryDirectory(prefix="llvm-m2-shared-") as tmp:
                gen_ok = generate_antt_obligations(ok_res, spec, Path(tmp) / "ok")
                rec_ok = verify_antt_obligations(gen_ok, container_image=CONTAINER_IMAGE)
                self.assertEqual(rec_ok.status, "proved")
                self.assertTrue(rec_ok.axioms_none and rec_ok.holes_zero)

                gen_sub = generate_antt_obligations(bad_sub, spec, Path(tmp) / "sub", allow_violated_probe=True)
                rec_sub = verify_antt_obligations(gen_sub, container_image=CONTAINER_IMAGE)
                self.assertEqual(rec_sub.status, "unproved")


class TestAdversarialCycle1Regressions(unittest.TestCase):
    """Dedicated adversarial regression tests for all 6 Cycle 1 review findings."""

    def test_backdoor_branch_and_loop_rejected(self):
        spec = scalar_convert_add_spec("rust", "release")
        # 1. Backdoor branch triggering only on a == 12345 (defeats finite test vectors!)
        backdoor_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %trap = icmp eq i32 %a, 12345
  br i1 %trap, label %evil, label %normal
evil:
  ret i64 999999
normal:
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_bd = check_correspondence(spec, parse_llvm_ir(backdoor_ll))
        self.assertEqual(res_bd.llvm_refinement, "violated")
        self.assertEqual(res_bd.extracted_facts.symbolic_paths_explored, 2)

        # 2. Cyclic CFG (loop) -> rejected fail-closed as `unsupported`!
        loop_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  br label %loop
loop:
  br label %loop
}}
"""
        res_loop = check_correspondence(spec, parse_llvm_ir(loop_ll))
        self.assertEqual(res_loop.llvm_refinement, "unsupported")
        self.assertTrue(any("loop" in u or "cyclic" in u for u in res_loop.unsupported_constructs))

    def test_volatile_atomic_samesign_nneg_undef_poison_untaken_branch(self):
        spec_buf = buf_append_spec("rust", "release")
        # 1. volatile load & atomic store -> unsupported
        vol_ll = SAMPLE_BUF_RUST_O2_LL.replace("load i64, ptr %0", "load volatile i64, ptr %0")
        res_vol = check_correspondence(spec_buf, parse_llvm_ir(vol_ll))
        self.assertEqual(res_vol.llvm_refinement, "unsupported")

        atom_ll = SAMPLE_BUF_RUST_O2_LL.replace("store i8 %val", "store atomic i8 %val")
        res_atom = check_correspondence(spec_buf, parse_llvm_ir(atom_ll))
        self.assertEqual(res_atom.llvm_refinement, "unsupported")

        # 2. icmp samesign and zext nneg -> violated
        samesign_ll = SAMPLE_SLICE_O2_LL.replace("icmp ult", "icmp samesign ult")
        res_ss = check_correspondence(slice_lookup_spec("cpp", "release"), parse_llvm_ir(samesign_ll))
        self.assertEqual(res_ss.llvm_refinement, "violated")
        self.assertTrue(any("samesign" in v for v in res_ss.violations))

        nneg_ll = SAMPLE_SCALAR_O2_LL.replace("zext i32", "zext nneg i32")
        res_nneg = check_correspondence(scalar_convert_add_spec("rust", "release"), parse_llvm_ir(nneg_ll))
        self.assertEqual(res_nneg.llvm_refinement, "violated")
        self.assertTrue(any("nneg" in v for v in res_nneg.violations))

        # 3. static undef/poison on an untaken branch -> violated
        undef_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  br i1 true, label %ok, label %dead
dead:
  %u = add i32 %a, undef
  %ur = zext i32 %u to i64
  ret i64 %ur
ok:
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_undef = check_correspondence(scalar_convert_add_spec("rust", "release"), parse_llvm_ir(undef_ll))
        self.assertEqual(res_undef.llvm_refinement, "violated")
        self.assertTrue(any("undef" in v for v in res_undef.violations))

        # 4. shift opcodes (`shl`/`lshr`/`ashr`) fail closed as unsupported (poison on overshift)
        shl_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %s = shl nuw i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_shl = check_correspondence(scalar_convert_add_spec("rust", "release"), parse_llvm_ir(shl_ll))
        self.assertEqual(res_shl.llvm_refinement, "unsupported")

    def test_ub_return_attrs_param_attrs_and_metadata_rejected(self):
        spec_sc = scalar_convert_add_spec("rust", "release")
        # Tight/false return range(i64 0, 100)
        bad_ret_range = SAMPLE_SCALAR_O2_LL.replace("range(i64 0, 4294967296)", "range(i64 0, 100)")
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(bad_ret_range)).llvm_refinement, "violated")

        # Unjustified return nopoison
        bad_ret_np = SAMPLE_SCALAR_O2_LL.replace("define noundef ", "define noundef nopoison ")
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(bad_ret_np)).llvm_refinement, "violated")

        # Unjustified param range / nopoison / dead_on_return / initializes
        for attr in ("range(i32 0, 10)", "nopoison", "dead_on_return", "initializes((0, 4))"):
            mut = SAMPLE_SCALAR_O2_LL.replace("i32 noundef %a", f"i32 noundef {attr} %a")
            res = check_correspondence(spec_sc, parse_llvm_ir(mut))
            self.assertEqual(res.llvm_refinement, "violated", f"expected param attr {attr} to fail closed")

        # Unjustified load/store UB metadata (!range, !nonnull, !noalias, !alias.scope, !align, !dereferenceable)
        spec_buf = buf_append_spec("rust", "release")
        for md in ("!range !9", "!nonnull !9", "!noalias !9", "!alias.scope !9", "!align !9", "!dereferenceable !9"):
            mut = SAMPLE_BUF_RUST_O2_LL.replace("!noundef !5", md, 1)
            res = check_correspondence(spec_buf, parse_llvm_ir(mut))
            self.assertEqual(res.llvm_refinement, "violated", f"expected metadata {md} to fail closed")

        # !noundef rejected when source spec does NOT guarantee initialized loads
        spec_no_noundef = SourceFunctionSpec(**{**spec_buf.__dict__, "loads_guaranteed_noundef": False})
        self.assertEqual(check_correspondence(spec_no_noundef, parse_llvm_ir(SAMPLE_BUF_RUST_O2_LL)).llvm_refinement, "violated")

    def test_fake_panic_symbol_landingpad_module_asm_variadic_globals_aliases_vectors_bundles(self):
        spec_sc = scalar_convert_add_spec("rust", "release")
        # 1. Fake panic helper @evil_panicking_exfil MUST NOT be whitelisted!
        evil_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare void @evil_panicking_exfil()
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  call void @evil_panicking_exfil()
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(evil_ll)).llvm_refinement, "unsupported")

        # 2. Arbitrary landingpad cleanup -> unsupported
        lp_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
bad_lp:
  %lp = landingpad {{ ptr, i32 }} cleanup
  unreachable
}}
"""
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(lp_ll)).llvm_refinement, "unsupported")

        # 3. module asm -> unsupported
        asm_mod_ll = 'module asm "nop"\n' + SAMPLE_SCALAR_O2_LL
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(asm_mod_ll)).llvm_refinement, "unsupported")

        # 4. global alias -> unsupported
        alias_ll = "@sneaky = alias i64 (i32, i32), ptr @scalar_convert_add\n" + SAMPLE_SCALAR_O2_LL
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(alias_ll)).llvm_refinement, "unsupported")

        # 5. mutable global -> unsupported
        glob_ll = "@global_counter = global i64 0, align 8\n" + SAMPLE_SCALAR_O2_LL
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(glob_ll)).llvm_refinement, "unsupported")

        # 6. variadic function `...` -> unsupported
        var_ll = SAMPLE_SCALAR_O2_LL.replace("i32 noundef %b)", "i32 noundef %b, ...)")
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(var_ll)).llvm_refinement, "unsupported")

        # 7. vector type `<4 x i32>` -> cleanly returns unsupported (no DataLayoutError crash!)
        vec_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define <4 x i32> @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  ret <4 x i32> zeroinitializer
}}
"""
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(vec_ll)).llvm_refinement, "unsupported")

        # 8. call with operand bundle `[ "deopt"(i32 0) ]` -> parsed non-greedily & rejected as unsupported
        bundle_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare void @llvm.lifetime.start.p0(i64, ptr)
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  call void @llvm.lifetime.start.p0(i64 4, ptr null) [ "deopt"(i32 0) ]
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        mod_b = parse_llvm_ir(bundle_ll)
        call_inst = mod_b.functions["scalar_convert_add"].blocks[0].instructions[0]
        self.assertTrue(call_inst.operands["has_operand_bundles"])
        self.assertEqual(len(call_inst.operands["args"]), 2)
        self.assertEqual(check_correspondence(spec_sc, mod_b).llvm_refinement, "unsupported")

        # 9. unlabeled entry block with named params defaults to "0"
        unlabeled_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        self.assertEqual(parse_llvm_ir(unlabeled_ll).functions["scalar_convert_add"].blocks[0].label, "0")

        # 10. load from unknown provenance (null) -> unsupported (never skips alignment check!)
        null_load_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %x = load i32, ptr null, align 16
  %r = zext i32 %x to i64
  ret i64 %r
}}
"""
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(null_load_ll)).llvm_refinement, "unsupported")

        # 11. dynamic alloca count -> unsupported
        dyn_alloca_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %buf = alloca i8, i32 %a, align 1
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        self.assertEqual(check_correspondence(spec_sc, parse_llvm_ir(dyn_alloca_ll)).llvm_refinement, "unsupported")

    def test_extraction_receipt_compiler_and_flag_tampering_rejected(self):
        mod = parse_llvm_ir(SAMPLE_SCALAR_O2_LL)
        rust_dev_spec = scalar_convert_add_spec("rust", "dev")
        # Forge a receipt claiming rust/dev but running clang++ -O3 -fno-strict-overflow!
        bad_payload = {
            "evidence_kind": "llvm-ir-extraction-only",
            "language": "rust",
            "profile_id": "dev",
            "opt_level": 0,
            "overflow_checks": True,
            "compiler": {"name": "clang++"},
            "command": ["clang++", "-O3", "-fno-strict-overflow", "x.cpp", "-o", "x.ll"],
            "llvm_ir_sha256": mod.raw_sha256,
            "target_triple": X86_64_LINUX_TRIPLE,
            "target_datalayout": X86_64_LINUX_DATALAYOUT,
        }
        bad_receipt = {**bad_payload, "receipt_fingerprint": canonical_digest(bad_payload)}
        res = check_correspondence(rust_dev_spec, mod, extraction_receipt=bad_receipt)
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertTrue(any("compiler mismatch" in v for v in res.violations))
        self.assertTrue(any("command" in v for v in res.violations))


class TestAdversarialCycle2Regressions(unittest.TestCase):
    """Dedicated adversarial regression tests for all 8 Cycle 2 review findings."""

    def test_signed_overflow_intrinsic_fails_closed_unsupported(self):
        base = scalar_convert_add_spec("rust", "release")
        spec = SourceFunctionSpec(
            **{
                **base.__dict__,
                "allowed_intrinsics": (*base.allowed_intrinsics, "llvm.sadd.with.overflow."),
            }
        )
        sadd_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare {{ i32, i1 }} @llvm.sadd.with.overflow.i32(i32, i32)
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %ov = call {{ i32, i1 }} @llvm.sadd.with.overflow.i32(i32 %a, i32 %b)
  %s = extractvalue {{ i32, i1 }} %ov, 0
  %f = extractvalue {{ i32, i1 }} %ov, 1
  br i1 %f, label %trap, label %ok
trap:
  unreachable
ok:
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res = check_correspondence(spec, parse_llvm_ir(sadd_ll))
        self.assertEqual(res.llvm_refinement, "unsupported")
        self.assertTrue(any("llvm.sadd.with.overflow.i32" in u for u in res.unsupported_constructs))

    def test_speculative_unguarded_load_and_gep_before_bounds_check_rejected(self):
        # Hoist GEP inbounds + load i8 BEFORE `icmp ult i64 %2, %1`!
        hoisted_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define dso_local range(i32 -1, 256) i32 @slice_lookup(ptr readonly captures(none) %0, i64 %1, i64 noundef %2) {{
  %6 = getelementptr inbounds nuw i8, ptr %0, i64 %2
  %7 = load i8, ptr %6, align 1
  %4 = icmp ult i64 %2, %1
  br i1 %4, label %5, label %9
5:
  %8 = zext i8 %7 to i32
  br label %9
9:
  %10 = phi i32 [ %8, %5 ], [ -1, %3 ]
  ret i32 %10
}}
"""
        res = check_correspondence(slice_lookup_spec("cpp", "release"), parse_llvm_ir(hoisted_ll))
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertTrue(any("speculative/unguarded" in v for v in res.violations))

    def test_dead_sdiv_by_zero_and_div_rem_rejected(self):
        spec = scalar_convert_add_spec("rust", "release")
        for op in ("sdiv", "udiv", "srem", "urem"):
            dead_div_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %boom = {op} i32 %a, 0
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
            res = check_correspondence(spec, parse_llvm_ir(dead_div_ll))
            self.assertEqual(res.llvm_refinement, "unsupported", f"expected dead {op} to fail closed")

    def test_unterminated_basic_block_and_invoke_intrinsic_rejected(self):
        spec = scalar_convert_add_spec("rust", "release")
        # 1. Backdoor branch landing in an unterminated block MUST fail closed!
        unterm_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %t = icmp eq i32 %a, 12345
  br i1 %t, label %bad, label %ok
bad:
  %dead = add i32 %a, 1
ok:
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_unterm = check_correspondence(spec, parse_llvm_ir(unterm_ll))
        self.assertEqual(res_unterm.llvm_refinement, "violated")
        self.assertTrue(any("terminator" in v for v in res_unterm.violations))

        # 2. `invoke` targeting LLVM intrinsic -> unsupported!
        inv_intr_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare void @llvm.lifetime.start.p0(i64, ptr)
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  invoke void @llvm.lifetime.start.p0(i64 4, ptr null) to label %ok unwind label %ok
ok:
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_inv = check_correspondence(spec, parse_llvm_ir(inv_intr_ll))
        self.assertEqual(res_inv.llvm_refinement, "unsupported")
        self.assertTrue(any("invoke targeting LLVM intrinsic" in u for u in res_inv.unsupported_constructs))

    def test_buf_append_32bit_truncated_guard_and_unguarded_null_check_rejected(self):
        spec = buf_append_spec("rust", "release")
        # 1. 32-bit truncated len/cap comparison (`icmp ult i32 %len32, %cap32`) -> violated!
        trunc_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define noundef i1 @buf_append(ptr noalias nofree noundef align 8 captures(none) dereferenceable(24) %b, i8 noundef zeroext %val) {{
start:
  %0 = getelementptr inbounds nuw i8, ptr %b, i64 8
  %_4 = load i32, ptr %0, align 8
  %1 = getelementptr inbounds nuw i8, ptr %b, i64 16
  %_5 = load i32, ptr %1, align 8
  %_3 = icmp ult i32 %_4, %_5
  br i1 %_3, label %bb1, label %bb3
bb1:
  %_7 = load ptr, ptr %b, align 8
  %_4w = load i64, ptr %0, align 8
  %_6 = getelementptr inbounds nuw i8, ptr %_7, i64 %_4w
  store i8 %val, ptr %_6, align 1
  %2 = add i64 %_4w, 1
  store i64 %2, ptr %0, align 8
  br label %bb3
bb3:
  ret i1 %_3
}}
"""
        res_trunc = check_correspondence(spec, parse_llvm_ir(trunc_ll))
        self.assertEqual(res_trunc.llvm_refinement, "violated")
        self.assertTrue(any("does not match declared field 'i64'" in v or "width is i32" in v for v in res_trunc.violations))

        # Also test explicit `trunc i64 -> i32` before `icmp ult i32` (loads valid i64, compares truncated i32!)
        trunc_cmp_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define noundef i1 @buf_append(ptr noalias nofree noundef align 8 captures(none) dereferenceable(24) %b, i8 noundef zeroext %val) {{
start:
  %0 = getelementptr inbounds nuw i8, ptr %b, i64 8
  %_4 = load i64, ptr %0, align 8
  %1 = getelementptr inbounds nuw i8, ptr %b, i64 16
  %_5 = load i64, ptr %1, align 8
  %t4 = trunc i64 %_4 to i32
  %t5 = trunc i64 %_5 to i32
  %_3 = icmp ult i32 %t4, %t5
  br i1 %_3, label %bb1, label %bb3
bb1:
  %_7 = load ptr, ptr %b, align 8
  %_6 = getelementptr inbounds nuw i8, ptr %_7, i64 %_4
  store i8 %val, ptr %_6, align 1
  %2 = add i64 %_4, 1
  store i64 %2, ptr %0, align 8
  br label %bb3
bb3:
  ret i1 %_3
}}
"""
        res_tcmp = check_correspondence(spec, parse_llvm_ir(trunc_cmp_ll))
        self.assertEqual(res_tcmp.llvm_refinement, "violated")
        self.assertTrue(any("width is i32" in v for v in res_tcmp.violations))

        # 2. Unguarded b->ptr == null panic BEFORE `len < cap` MUST NOT be pruned!
        unguarded_null_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare void @_RNvNtCshsQAVp5ESaY_4core9panicking30panic_null_pointer_dereference()
define noundef i1 @buf_append(ptr noalias nofree noundef align 8 captures(none) dereferenceable(24) %b, i8 noundef zeroext %val) {{
start:
  %_p = load ptr, ptr %b, align 8
  %pi = ptrtoint ptr %_p to i64
  %is_null = icmp eq i64 %pi, 0
  br i1 %is_null, label %panic, label %cont
panic:
  call void @_RNvNtCshsQAVp5ESaY_4core9panicking30panic_null_pointer_dereference()
  unreachable
cont:
  %0 = getelementptr inbounds nuw i8, ptr %b, i64 8
  %_4 = load i64, ptr %0, align 8
  %1 = getelementptr inbounds nuw i8, ptr %b, i64 16
  %_5 = load i64, ptr %1, align 8
  %_3 = icmp ult i64 %_4, %_5
  br i1 %_3, label %bb1, label %bb3
bb1:
  %_6 = getelementptr inbounds nuw i8, ptr %_p, i64 %_4
  store i8 %val, ptr %_6, align 1
  %2 = add nuw i64 %_4, 1
  store i64 %2, ptr %0, align 8
  br label %bb3
bb3:
  ret i1 %_3
}}
"""
        res_null = check_correspondence(spec, parse_llvm_ir(unguarded_null_ll))
        self.assertEqual(res_null.llvm_refinement, "violated")
        self.assertTrue(any("reaches panic" in v for v in res_null.violations))

    def test_signed_widening_and_signed_predicates_fail_closed_unsupported(self):
        span = {
            "begin": {"file": "src/lib.rs", "line": 1, "column": 1, "offset": 0},
            "end": {"file": "src/lib.rs", "line": 3, "column": 1, "offset": 40},
        }
        i32_ty = {"kind": "integer", "bits": 32, "signed": True, "source_type": "i32"}
        i64_ty = {"kind": "integer", "bits": 64, "signed": True, "source_type": "i64"}
        bool_ty = {"kind": "bool", "bits": 1, "signed": False}

        def make_unit(body_node, ret_ty):
            u = {
                "target_id": "rustc:" + "a" * 64,
                "qualified_name": "demo::signed_fn",
                "language": "rust",
                "profile_id": "release",
                "source": span,
                "extraction_status": "extracted",
                "closure_status": "extracted",
                "unsupported_reason": None,
                "parameters": [
                    {"id": "p0", "name": "a", "type": i32_ty, "source": span},
                    {"id": "p1", "name": "b", "type": i32_ty, "source": span},
                ],
                "result_type": ret_ty,
                "body": body_node,
                "dependencies": [],
                "assumptions": [],
                "contract": {
                    "status": "ready", "requires": [], "ensures": [],
                    "outcomes": {"throws": [], "panics": "forbidden"},
                    "modifies": [], "models": {}, "proof": None,
                    "annotation_source": {"file": "src/lib.rs", "line": 1},
                    "contract_fingerprint": "b" * 64,
                },
                "freshness": {
                    "source_fingerprint": "c" * 64, "dependency_fingerprint": "d" * 64,
                    "ir_fingerprint": "e" * 64, "contract_fingerprint": "b" * 64,
                    "profile_input_fingerprint": "f" * 64, "compiler_fingerprint": "1" * 64,
                    "frontend_fingerprint": "2" * 64,
                },
                "source_receipt": {
                    "language": "rust", "crate_name": "demo", "def_path": "demo::signed_fn",
                    "mir_stage": "optimized", "target_triple": X86_64_LINUX_TRIPLE,
                    "profile_name": "release", "macro_version": "1.0.0",
                    "pointer_width": 64, "mutable_parameters": [],
                },
            }
            u["unit_fingerprint"] = unit_fingerprint(u)
            return u

        # 1. Signed widening i32 -> i64 MUST NOT lower to zext (fails closed as unsupported!)
        widen_body = {
            "id": "s0", "op": "scope", "source": span, "type": i64_ty,
            "cleanup": {"order": "reverse-completed-declarations", "transition": "end-scalar-lifetime"},
            "statements": [{
                "id": "s1", "op": "return", "source": span, "type": i64_ty,
                "value": {
                    "id": "e0", "op": "convert", "source": span, "type": i64_ty,
                    "rule": "congruent-modulo-destination-width",
                    "requires": [], "outcomes": ["normal"],
                    "value": {"id": "e1", "op": "parameter", "source": span, "type": i32_ty, "parameter": "p0", "requires": []},
                },
            }],
        }
        u_widen = make_unit(widen_body, i64_ty)
        spec_widen = spec_from_shared_unit(u_widen, function_name="signed_fn", profile=make_profile("rust", "release"))
        zext_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @signed_fn(i32 noundef %a, i32 noundef %b) {{
start:
  %r = zext i32 %a to i64
  ret i64 %r
}}
"""
        self.assertEqual(check_correspondence(spec_widen, parse_llvm_ir(zext_ll)).llvm_refinement, "unsupported")

        # 2. Signed comparison (sgt vs slt) MUST NOT collapse to p_other -> fails closed as unsupported!
        cmp_body = {
            "id": "s0", "op": "scope", "source": span, "type": bool_ty,
            "cleanup": {"order": "reverse-completed-declarations", "transition": "end-scalar-lifetime"},
            "statements": [{
                "id": "s1", "op": "return", "source": span, "type": bool_ty,
                "value": {
                    "id": "e0", "op": "binary", "source": span, "type": bool_ty,
                    "operator": "<",
                    "domain": {"arithmetic": "non-arithmetic", "type": bool_ty, "overflow": "not-applicable"},
                    "requires": [], "outcomes": ["normal"],
                    "left": {"id": "e1", "op": "parameter", "source": span, "type": i32_ty, "parameter": "p0", "requires": []},
                    "right": {"id": "e2", "op": "parameter", "source": span, "type": i32_ty, "parameter": "p1", "requires": []},
                },
            }],
        }
        u_cmp = make_unit(cmp_body, bool_ty)
        spec_cmp = spec_from_shared_unit(u_cmp, function_name="signed_fn", profile=make_profile("rust", "release"))
        sgt_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i1 @signed_fn(i32 noundef %a, i32 noundef %b) {{
start:
  %c = icmp sgt i32 %a, %b
  ret i1 %c
}}
"""
        self.assertEqual(check_correspondence(spec_cmp, parse_llvm_ir(sgt_ll)).llvm_refinement, "unsupported")

    def test_per_site_unguarded_add_nuw_before_guard_rejected(self):
        spec = buf_append_spec("rust", "release")
        # Inject unguarded `%bad_nuw = add nuw i64 %_5, 1` BEFORE `len < cap`!
        bad_nuw_ll = SAMPLE_BUF_RUST_O2_LL.replace(
            "%_3 = icmp ult i64 %_4, %_5",
            "%bad_nuw = add nuw i64 %_5, 1\n  %_3 = icmp ult i64 %_4, %_5",
        )
        res = check_correspondence(spec, parse_llvm_ir(bad_nuw_ll))
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertTrue(res.extracted_facts.extracted_has_forbidden_flag)
        self.assertTrue(any("per-site poison flag" in v for v in res.violations))

        if TOOLCHAIN_AVAILABLE:
            with tempfile.TemporaryDirectory(prefix="llvm-m2-persite-") as tmp:
                gen = generate_antt_obligations(res, spec, Path(tmp) / "p", allow_violated_probe=True)
                rec = verify_antt_obligations(gen, container_image=CONTAINER_IMAGE)
                self.assertEqual(rec.status, "unproved")

    def test_spec_fingerprint_extracted_facts_tamper_compact_flags_and_returned_attr(self):
        # 1. SourceFunctionSpec.fingerprint() MUST change when parameters / arithmetic_rules / return_range change
        s1 = scalar_convert_add_spec("rust", "release")
        s2 = SourceFunctionSpec(**{**s1.__dict__, "return_range": (0, 100)})
        s3 = SourceFunctionSpec(**{**s1.__dict__, "arithmetic_rules": ()})
        self.assertNotEqual(s1.fingerprint(), s2.fingerprint())
        self.assertNotEqual(s1.fingerprint(), s3.fingerprint())

        # 2. Compact rustc flags (`-Copt-level=3`, `-Coverflow-checks=off`) in extraction receipt -> rejected!
        mod = parse_llvm_ir(SAMPLE_SCALAR_O2_LL)
        dev_spec = scalar_convert_add_spec("rust", "dev")
        compact_payload = {
            "evidence_kind": "llvm-ir-extraction-only",
            "language": "rust",
            "profile_id": "dev",
            "opt_level": 0,
            "overflow_checks": True,
            "compiler": {"name": "rustc"},
            "command": [
                "rustc", "--crate-type=lib", "-C", "opt-level=0", "-C", "overflow-checks=on",
                "--emit=llvm-ir", "-Copt-level=3", "-Coverflow-checks=off", "x.rs", "-o", "x.ll",
            ],
            "source_path": "x.rs",
            "llvm_ir_path": "x.ll",
            "llvm_ir_sha256": mod.raw_sha256,
            "target_triple": X86_64_LINUX_TRIPLE,
            "target_datalayout": X86_64_LINUX_DATALAYOUT,
        }
        compact_receipt = {**compact_payload, "receipt_fingerprint": canonical_digest(compact_payload)}
        res_compact = check_correspondence(dev_spec, mod, extraction_receipt=compact_receipt)
        self.assertEqual(res_compact.llvm_refinement, "violated")
        self.assertTrue(any("does not match exact profile command" in v for v in res_compact.violations))

        # 3. `returned` parameter attribute MUST fail closed as violated!
        ret_attr_ll = SAMPLE_SCALAR_O2_LL.replace("i32 noundef %a", "i32 noundef returned %a")
        res_ret_attr = check_correspondence(s1, parse_llvm_ir(ret_attr_ll))
        self.assertEqual(res_ret_attr.llvm_refinement, "violated")
        self.assertTrue(any("`returned`" in v for v in res_ret_attr.violations))

        # 4. Post-attachment tampering of `extracted_facts` MUST fail `validate_preservation_evidence`!
        if TOOLCHAIN_AVAILABLE:
            with tempfile.TemporaryDirectory(prefix="llvm-m2-tamper-") as tmp:
                res_ok = check_correspondence(s1, mod)
                gen = generate_antt_obligations(res_ok, s1, Path(tmp) / "ok")
                rec = verify_antt_obligations(gen, container_image=CONTAINER_IMAGE)
                attached = attach_dual_kernel_replay(res_ok, rec, s1, mod)
                self.assertTrue(validate_preservation_evidence(attached)[0])

                tampered = copy.deepcopy(attached)
                tampered["extracted_facts"]["symbolic_paths_explored"] = 999
                ok_t, reason_t = validate_preservation_evidence(tampered)
                self.assertFalse(ok_t)
                self.assertIn("correspondence_fingerprint", reason_t)


class TestAdversarialCycle3Regressions(unittest.TestCase):
    """Dedicated adversarial regression tests for all Cycle 3 review findings."""

    def test_direct_constant_load_on_slice_data_before_bounds_check_rejected(self):
        # `%spec_ub = load i8, ptr %0, align 1` directly on slice_data before `idx < len`!
        spec_load_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define dso_local range(i32 -1, 256) i32 @slice_lookup(ptr readonly captures(none) %0, i64 %1, i64 noundef %2) {{
  %spec_ub = load i8, ptr %0, align 1
  %4 = icmp ult i64 %2, %1
  br i1 %4, label %5, label %9
5:
  %6 = getelementptr inbounds nuw i8, ptr %0, i64 %2
  %7 = load i8, ptr %6, align 1
  %8 = zext i8 %7 to i32
  br label %9
9:
  %10 = phi i32 [ %8, %5 ], [ -1, %3 ]
  ret i32 %10
}}
"""
        res = check_correspondence(slice_lookup_spec("cpp", "release"), parse_llvm_ir(spec_load_ll))
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertTrue(any("speculative/unguarded byte_load" in v for v in res.violations))

    def test_constant_gep_on_buffer_data_and_nonnull_downgrade_on_arbitrary_offset(self):
        # 1. Constant non-zero GEP on slice_data before bounds check -> violated!
        const_gep_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define dso_local range(i32 -1, 256) i32 @slice_lookup(ptr readonly captures(none) %0, i64 %1, i64 noundef %2) {{
  %bad_gep = getelementptr inbounds i8, ptr %0, i64 4
  %4 = icmp ult i64 %2, %1
  br i1 %4, label %5, label %9
5:
  %6 = getelementptr inbounds nuw i8, ptr %0, i64 %2
  %7 = load i8, ptr %6, align 1
  %8 = zext i8 %7 to i32
  br label %9
9:
  %10 = phi i32 [ %8, %5 ], [ -1, %3 ]
  ret i32 %10
}}
"""
        res_cg = check_correspondence(slice_lookup_spec("cpp", "release"), parse_llvm_ir(const_gep_ll))
        self.assertEqual(res_cg.llvm_refinement, "violated")

        # 2. `(b->ptr - 8) == null` panic branch MUST NOT be pruned by nonnull_kind propagation!
        neg_off_null_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare void @_RNvNtCshsQAVp5ESaY_4core9panicking30panic_null_pointer_dereference()
define noundef i1 @buf_append(ptr noalias nofree noundef align 8 captures(none) dereferenceable(24) %b, i8 noundef zeroext %val) {{
start:
  %0 = getelementptr inbounds nuw i8, ptr %b, i64 8
  %_4 = load i64, ptr %0, align 8
  %1 = getelementptr inbounds nuw i8, ptr %b, i64 16
  %_5 = load i64, ptr %1, align 8
  %_3 = icmp ult i64 %_4, %_5
  br i1 %_3, label %bb1, label %bb3
bb1:
  %_7 = load ptr, ptr %b, align 8
  %shifted = getelementptr i8, ptr %_7, i64 -8
  %pi = ptrtoint ptr %shifted to i64
  %is_null = icmp eq i64 %pi, 0
  br i1 %is_null, label %panic, label %ok
panic:
  call void @_RNvNtCshsQAVp5ESaY_4core9panicking30panic_null_pointer_dereference()
  unreachable
ok:
  %_6 = getelementptr inbounds nuw i8, ptr %_7, i64 %_4
  store i8 %val, ptr %_6, align 1
  %2 = add nuw i64 %_4, 1
  store i64 %2, ptr %0, align 8
  br label %bb3
bb3:
  ret i1 %_3
}}
"""
        res_neg = check_correspondence(buf_append_spec("rust", "release"), parse_llvm_ir(neg_off_null_ll))
        self.assertEqual(res_neg.llvm_refinement, "violated")
        self.assertTrue(any("reaches panic" in v for v in res_neg.violations))

    def test_shift_overshift_poison_and_branch_on_poison_rejected(self):
        spec = scalar_convert_add_spec("rust", "release")
        for op in ("shl", "lshr", "ashr"):
            overshift_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %p = {op} i32 %a, 32
  %c = icmp eq i32 %p, 0
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  %sel = select i1 %c, i64 %r, i64 %r
  ret i64 %sel
}}
"""
            res = check_correspondence(spec, parse_llvm_ir(overshift_ll))
            self.assertEqual(res.llvm_refinement, "unsupported", f"expected {op} overshift to fail closed")

    def test_out_of_bounds_struct_and_stack_alloca_load_store_rejected(self):
        # 1. `load i128, ptr %1, align 8` at ByteBuf+16 (reads 16 bytes -> past dereferenceable(24)!)
        oob_struct_ll = SAMPLE_BUF_RUST_O2_LL.replace(
            "%_5 = load i64, ptr %1, align 8, !noundef !5",
            "%_5w = load i128, ptr %1, align 8, !noundef !5\n  %_5 = trunc i128 %_5w to i64",
        )
        res_oob_s = check_correspondence(buf_append_spec("rust", "release"), parse_llvm_ir(oob_struct_ll))
        self.assertEqual(res_oob_s.llvm_refinement, "violated")
        self.assertTrue(any("out-of-bounds load" in v for v in res_oob_s.violations))

        # 2. `alloca i8, align 8` + `store i64 0, ptr %slot, align 8` (writes 8 bytes into 1-byte stack slot!)
        oob_stack_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %slot = alloca i8, align 8
  store i64 0, ptr %slot, align 8
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_oob_stack = check_correspondence(scalar_convert_add_spec("rust", "release"), parse_llvm_ir(oob_stack_ll))
        self.assertEqual(res_oob_stack.llvm_refinement, "violated")
        self.assertTrue(any("out-of-bounds store" in v for v in res_oob_stack.violations))

    def test_ptrtoint_to_i1_does_not_falsely_prune_panic_branch(self):
        # `ptrtoint ptr %slot to i1` tests the LSB of an align-1 stack slot, NOT nullness!
        p2i_i1_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare void @_RNvNtCshsQAVp5ESaY_4core9panicking30panic_null_pointer_dereference()
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %slot = alloca i8, align 1
  %lsb = ptrtoint ptr %slot to i1
  br i1 %lsb, label %panic, label %ok
panic:
  call void @_RNvNtCshsQAVp5ESaY_4core9panicking30panic_null_pointer_dereference()
  unreachable
ok:
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res = check_correspondence(scalar_convert_add_spec("rust", "release"), parse_llvm_ir(p2i_i1_ll))
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertTrue(any("reaches panic" in v for v in res.violations))

    def test_validate_preservation_evidence_rejects_inconsistent_proved_when_source_unproved(self):
        if not TOOLCHAIN_AVAILABLE:
            return
        from cpp_contracts.executable.llvm_ir import compute_evidence_fingerprint

        spec = scalar_convert_add_spec("rust", "release")  # source_correspondence_status = "unproved"
        mod = parse_llvm_ir(SAMPLE_SCALAR_O2_LL)
        res = check_correspondence(spec, mod)
        with tempfile.TemporaryDirectory(prefix="llvm-m2-stage-") as tmp:
            gen = generate_antt_obligations(res, spec, Path(tmp) / "ok")
            rec = verify_antt_obligations(gen, container_image=CONTAINER_IMAGE)
            attached = attach_dual_kernel_replay(res, rec, spec, mod)
            self.assertEqual(attached["source_correspondence"], "unproved")
            self.assertEqual(attached["overall_outcome"], "conditional")
            self.assertTrue(validate_preservation_evidence(attached)[0])

            # Forge overall_outcome="proved" with recomputed evidence_fingerprint while source_correspondence="unproved"!
            forged = copy.deepcopy(attached)
            forged["overall_outcome"] = "proved"
            forged["evidence_fingerprint"] = compute_evidence_fingerprint(forged)
            ok_f, reason_f = validate_preservation_evidence(forged)
            self.assertFalse(ok_f)
            self.assertIn("inconsistent stage separation", reason_f)


class TestAdversarialCycle4Regressions(unittest.TestCase):
    """Dedicated adversarial regression tests for all 5 Cycle 4 review findings."""

    def test_stack_mem_typed_byte_ranges_truncation_partial_init_overlap_and_ptr_punning(self):
        spec = scalar_convert_add_spec("rust", "release")

        # 1. Silent 8-bit truncation via stack_mem: store i32 -> load i8 -> store i8 -> load i32
        trunc_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %slot = alloca i32, align 4
  %s = add i32 %a, %b
  store i32 %s, ptr %slot, align 4
  %b0 = load i8, ptr %slot, align 1
  %r = zext i8 %b0 to i64
  ret i64 %r
}}
"""
        self.assertIn(check_correspondence(spec, parse_llvm_ir(trunc_ll)).llvm_refinement, {"violated", "unsupported"})

        # 2. Partial-init undef read: alloca i64, store i32 at +4, load i64 at +0
        partial_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %slot = alloca i64, align 8
  %hi = getelementptr i8, ptr %slot, i64 4
  store i32 %a, ptr %hi, align 4
  %v = load i64, ptr %slot, align 8
  ret i64 %v
}}
"""
        self.assertIn(check_correspondence(spec, parse_llvm_ir(partial_ll)).llvm_refinement, {"violated", "unsupported"})

        # 3. Overlapping i128 overwrite on stack_mem: store i64 at +0 then store i128 at +0
        overlap_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %slot = alloca i128, align 16
  %s = add i32 %a, %b
  %w = zext i32 %s to i64
  store i64 %w, ptr %slot, align 8
  store i128 0, ptr %slot, align 16
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        self.assertEqual(check_correspondence(spec, parse_llvm_ir(overlap_ll)).llvm_refinement, "unsupported")

        # 4. i64 -> ptr stack punning: store i64 0 into stack slot, load ptr from same slot
        pun_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %slot = alloca i64, align 8
  store i64 0, ptr %slot, align 8
  %p = load ptr, ptr %slot, align 8
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        self.assertEqual(check_correspondence(spec, parse_llvm_ir(pun_ll)).llvm_refinement, "unsupported")

    def test_load_ptr_from_non_pointer_struct_field_rejected(self):
        # Load `ptr` from ByteBuf+8 (`len`, which is `i64` and can be 0!) -> MUST NOT prune panic or pass!
        bad_ptr_load_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare void @_RNvNtCshsQAVp5ESaY_4core9panicking30panic_null_pointer_dereference()
define noundef i1 @buf_append(ptr noalias nofree noundef align 8 captures(none) dereferenceable(24) %b, i8 noundef zeroext %val) {{
start:
  %0 = getelementptr inbounds nuw i8, ptr %b, i64 8
  %_4 = load i64, ptr %0, align 8
  %1 = getelementptr inbounds nuw i8, ptr %b, i64 16
  %_5 = load i64, ptr %1, align 8
  %_3 = icmp ult i64 %_4, %_5
  br i1 %_3, label %bb1, label %bb3
bb1:
  %fake_ptr = load ptr, ptr %0, align 8
  %pi = ptrtoint ptr %fake_ptr to i64
  %is_null = icmp eq i64 %pi, 0
  br i1 %is_null, label %panic, label %ok
panic:
  call void @_RNvNtCshsQAVp5ESaY_4core9panicking30panic_null_pointer_dereference()
  unreachable
ok:
  %_7 = load ptr, ptr %b, align 8
  %_6 = getelementptr inbounds nuw i8, ptr %_7, i64 %_4
  store i8 %val, ptr %_6, align 1
  %2 = add nuw i64 %_4, 1
  store i64 %2, ptr %0, align 8
  br label %bb3
bb3:
  ret i1 %_3
}}
"""
        res = check_correspondence(buf_append_spec("rust", "release"), parse_llvm_ir(bad_ptr_load_ll))
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertTrue(any("does not match declared field 'i64'" in v for v in res.violations))

    def test_use_after_llvm_lifetime_end_rejected(self):
        spec = scalar_convert_add_spec("rust", "release")
        # Both 2-arg `(i64 4, ptr %slot)` and LLVM 22 1-arg `(ptr %slot)` forms MUST fail closed!
        for decl, call in (
            ("declare void @llvm.lifetime.end.p0(i64, ptr)", "call void @llvm.lifetime.end.p0(i64 4, ptr %slot)"),
            ("declare void @llvm.lifetime.end.p0(ptr)", "call void @llvm.lifetime.end.p0(ptr %slot)"),
        ):
            uaf_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
{decl}
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %slot = alloca i32, align 4
  %s = add i32 %a, %b
  store i32 %s, ptr %slot, align 4
  {call}
  %dead = load i32, ptr %slot, align 4
  %r = zext i32 %dead to i64
  ret i64 %r
}}
"""
            res = check_correspondence(spec, parse_llvm_ir(uaf_ll))
            self.assertEqual(res.llvm_refinement, "violated")
            self.assertTrue(any("llvm.lifetime.end" in v for v in res.violations))

    def test_invalid_bitcast_width_and_ptr_int_rejected(self):
        spec = scalar_convert_add_spec("rust", "release")
        # 1. Unequal width bitcast i64 -> i8 -> i64
        bad_w_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %s = add i32 %a, %b
  %w = zext i32 %s to i64
  %t = bitcast i64 %w to i8
  %u = bitcast i8 %t to i64
  ret i64 %u
}}
"""
        res_w = check_correspondence(spec, parse_llvm_ir(bad_w_ll))
        self.assertEqual(res_w.llvm_refinement, "violated")
        self.assertTrue(any("invalid bitcast" in v for v in res_w.violations))

        # 2. ptr -> i64 bitcast
        bad_p_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %slot = alloca i32, align 4
  %x = bitcast ptr %slot to i64
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res_p = check_correspondence(spec, parse_llvm_ir(bad_p_ll))
        self.assertEqual(res_p.llvm_refinement, "violated")
        self.assertTrue(any("invalid bitcast" in v for v in res_p.violations))

    def test_validate_preservation_evidence_rejects_violated_source_with_conditional_overall(self):
        if not TOOLCHAIN_AVAILABLE:
            return
        from cpp_contracts.executable.llvm_ir import compute_evidence_fingerprint

        spec = scalar_convert_add_spec("rust", "release")
        mod = parse_llvm_ir(SAMPLE_SCALAR_O2_LL)
        res = check_correspondence(spec, mod)
        with tempfile.TemporaryDirectory(prefix="llvm-m2-src-allow-") as tmp:
            gen = generate_antt_obligations(res, spec, Path(tmp) / "ok")
            rec = verify_antt_obligations(gen, container_image=CONTAINER_IMAGE)
            attached = attach_dual_kernel_replay(res, rec, spec, mod)
            self.assertTrue(validate_preservation_evidence(attached)[0])

            for bad_src in ("violated", "unsupported", "tool-error"):
                forged = copy.deepcopy(attached)
                forged["source_correspondence"] = bad_src
                forged["overall_outcome"] = "conditional"
                forged["evidence_fingerprint"] = compute_evidence_fingerprint(forged)
                ok_f, reason_f = validate_preservation_evidence(forged)
                self.assertFalse(ok_f, f"expected source_correspondence={bad_src!r} to be rejected")
                self.assertIn("invalid source_correspondence", reason_f)


class TestAdversarialCycle5Regressions(unittest.TestCase):
    """Dedicated adversarial regression tests for all 3 Cycle 5 review findings."""

    def test_aggregate_punning_on_stack_mem_fails_closed(self):
        # Store `{ i32, i1 }` (8 bytes with padding) then load `{ i32, i32 }` (8 bytes!) -> MUST fail closed!
        base = scalar_convert_add_spec("rust", "release")
        spec = SourceFunctionSpec(
            **{
                **base.__dict__,
                "allowed_intrinsics": (*base.allowed_intrinsics, "llvm.uadd.with.overflow."),
            }
        )
        agg_pun_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
declare {{ i32, i1 }} @llvm.uadd.with.overflow.i32(i32, i32)
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %slot = alloca {{ i32, i32 }}, align 4
  %ov = call {{ i32, i1 }} @llvm.uadd.with.overflow.i32(i32 %a, i32 %b)
  store {{ i32, i1 }} %ov, ptr %slot, align 4
  %punned = load {{ i32, i32 }}, ptr %slot, align 4
  %s = extractvalue {{ i32, i32 }} %punned, 0
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
        res = check_correspondence(spec, parse_llvm_ir(agg_pun_ll))
        self.assertEqual(res.llvm_refinement, "unsupported")
        self.assertTrue(any("stack load type mismatch" in u for u in res.unsupported_constructs))

    def test_bitcast_aggregate_float_and_cross_addrspace_rejected(self):
        spec = scalar_convert_add_spec("rust", "release")
        cases = [
            ("float", "%x = bitcast i32 %a to float"),
            ("aggregate", "%x = bitcast i32 %a to { i32 }"),
            ("addrspace", "%slot = alloca i32, align 4\n  %x = bitcast ptr %slot to ptr addrspace(1)"),
        ]
        for label, snippet in cases:
            ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  {snippet}
  %s = add i32 %a, %b
  %r = zext i32 %s to i64
  ret i64 %r
}}
"""
            res = check_correspondence(spec, parse_llvm_ir(ll))
            self.assertEqual(res.llvm_refinement, "violated", f"expected {label} bitcast to fail closed")
            self.assertTrue(any("invalid bitcast" in v for v in res.violations))

    def test_finalize_propagates_source_failure_and_rejects_unknown_source_status(self):
        mod = parse_llvm_ir(SAMPLE_SCALAR_O2_LL)
        for bad_status, expected in (
            ("violated", "violated"),
            ("unsupported", "unsupported"),
            ("tool-error", "tool-error"),
            ("bogus-status", "tool-error"),
        ):
            spec = scalar_convert_add_spec("rust", "release", source_correspondence_status=bad_status)
            res = check_correspondence(spec, mod, dual_kernel_replay="proved")
            self.assertEqual(res.llvm_refinement, "proved")
            self.assertEqual(res.overall_outcome, expected)


@unittest.skipUnless(TOOLCHAIN_AVAILABLE, "pinned Clang/rustc/AnTT toolchain container unavailable")
class TestRealToolchainExtractionAndDualKernelReplay(unittest.TestCase):
    """End-to-end real Clang 22.1.8 + rustc extraction AND `antt-core --kernel both` replay."""

    def test_positive_all_scenarios_both_languages_both_profiles_and_dual_kernel(self):
        with tempfile.TemporaryDirectory(prefix="llvm-m2-e2e-") as tmp:
            root = Path(tmp)
            for language in ("cpp", "rust"):
                for profile_id in ("dev", "release", "release-o3"):
                    ext = extract_validation_fixture(
                        root / f"extract_{language}_{profile_id}",
                        language=language,
                        profile_id=profile_id,
                        container_image=CONTAINER_IMAGE,
                    )
                    # Raw extraction receipt alone MUST be rejected as preservation evidence!
                    ok_raw, _ = validate_preservation_evidence(ext.receipt)
                    self.assertFalse(ok_raw)

                    for spec in (
                        scalar_convert_add_spec(language, profile_id),
                        slice_lookup_spec(language, profile_id),
                        buf_append_spec(language, profile_id),
                    ):
                        res = check_correspondence(spec, ext.module, extraction_receipt=ext.receipt)
                        self.assertEqual(
                            res.llvm_refinement,
                            "proved",
                            f"{language}/{profile_id}/{spec.function_name} failed: "
                            f"violations={res.violations} unsupported={res.unsupported_constructs}",
                        )
                        self.assertEqual(res.source_correspondence, "unproved")
                        self.assertEqual(res.dual_kernel_replay, "not-run")
                        self.assertEqual(res.overall_outcome, "unproved")
                        self.assertTrue(all(c["passed"] for c in res.boundary_checks))

                        # Generate AnTT obligations & verify through BOTH AnTT kernels!
                        proof_dir = root / f"proof_{language}_{profile_id}_{spec.function_name}"
                        gen = generate_antt_obligations(res, spec, proof_dir)
                        receipt = verify_antt_obligations(gen, container_image=CONTAINER_IMAGE)
                        self.assertEqual(
                            receipt.status,
                            "proved",
                            f"dual-kernel replay failed for {language}/{profile_id}/{spec.function_name}: "
                            f"reason={receipt.reason}\nelab={receipt.elaboration_log}\nkern={receipt.kernel_log}",
                        )
                        self.assertEqual(receipt.kernel_mode, "both")
                        self.assertTrue(receipt.axioms_none)
                        self.assertTrue(receipt.holes_zero)
                        self.assertEqual(len(receipt.theorems_verified), len(gen.theorems))

                        attached = attach_dual_kernel_replay(res, receipt, spec, ext.module)
                        self.assertEqual(attached["llvm_refinement"], "proved")
                        self.assertEqual(attached["dual_kernel_replay"], "proved")
                        # Upstream source edge is still unproved -> overall MUST be conditional, NOT proved!
                        self.assertEqual(attached["source_correspondence"], "unproved")
                        self.assertEqual(attached["overall_outcome"], "conditional")
                        ok_final, msg = validate_preservation_evidence(attached)
                        self.assertTrue(ok_final, msg)

                        # When upstream source_correspondence IS proved, composed outcome becomes proved.
                        proved_spec = copy.copy(spec)
                        proved_spec = type(spec)(**{**spec.__dict__, "source_correspondence_status": "proved"})
                        attached_full = attach_dual_kernel_replay(res, receipt, proved_spec, ext.module)
                        self.assertEqual(attached_full["overall_outcome"], "proved")

    def test_negative_dual_kernel_refuses_mutated_alignment_offset_and_nuw_obligations(self):
        """Even if correspondence checks were bypassed, AnTT itself MUST refuse ALL mutated obligations."""
        with tempfile.TemporaryDirectory(prefix="llvm-m2-neg-kernel-") as tmp:
            root = Path(tmp)
            spec_buf = buf_append_spec("rust", "release")
            spec_sc = scalar_convert_add_spec("rust", "release")
            spec_sl = slice_lookup_spec("cpp", "release")

            # 1. Mutated alignment: align 8 -> align 16
            mut_align = parse_llvm_ir(SAMPLE_BUF_RUST_O2_LL.replace("align 8", "align 16", 1))
            res_align = check_correspondence(spec_buf, mut_align)
            self.assertEqual(res_align.llvm_refinement, "violated")
            gen_align = generate_antt_obligations(res_align, spec_buf, root / "neg_align", allow_violated_probe=True)
            rec_align = verify_antt_obligations(gen_align, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_align.status, "unproved")

            # 2. Non-power-of-two alignment: align 3 alongside align 8 -> AnTT power-of-two check rejects!
            mut_align3 = parse_llvm_ir(SAMPLE_BUF_RUST_O2_LL.replace("load i64, ptr %0, align 8", "load i64, ptr %0, align 3"))
            res_align3 = check_correspondence(spec_buf, mut_align3)
            self.assertEqual(res_align3.llvm_refinement, "violated")
            gen_align3 = generate_antt_obligations(res_align3, spec_buf, root / "neg_align3", allow_violated_probe=True)
            rec_align3 = verify_antt_obligations(gen_align3, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_align3.status, "unproved")

            # 3. Swapped len (8) and cap (16) field offsets -> role-bound AnTT `field_offsets_ok` rejects!
            swapped = SAMPLE_BUF_RUST_O2_LL.replace("i64 8", "i64 99").replace("i64 16", "i64 8").replace("i64 99", "i64 16")
            res_swap = check_correspondence(spec_buf, parse_llvm_ir(swapped))
            self.assertEqual(res_swap.llvm_refinement, "violated")
            gen_swap = generate_antt_obligations(res_swap, spec_buf, root / "neg_swap", allow_violated_probe=True)
            rec_swap = verify_antt_obligations(gen_swap, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_swap.status, "unproved")

            # 4. `add nsw` in buf_append -> AnTT `overflow_flag_sound` rejects!
            mut_nsw = parse_llvm_ir(SAMPLE_BUF_RUST_O2_LL.replace("add nuw i64", "add nsw i64"))
            res_nsw = check_correspondence(spec_buf, mut_nsw)
            self.assertEqual(res_nsw.llvm_refinement, "violated")
            gen_nsw = generate_antt_obligations(res_nsw, spec_buf, root / "neg_nsw", allow_violated_probe=True)
            rec_nsw = verify_antt_obligations(gen_nsw, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_nsw.status, "unproved")

            # 5. `sub`-for-`add` in scalar_convert_add -> AnTT `behavior_refinement` rejects!
            mut_sub = parse_llvm_ir(SAMPLE_SCALAR_O2_LL.replace("add i32 %b, %a", "sub i32 %a, %b"))
            res_sub = check_correspondence(spec_sc, mut_sub)
            self.assertEqual(res_sub.llvm_refinement, "violated")
            gen_sub = generate_antt_obligations(res_sub, spec_sc, root / "neg_sub", allow_violated_probe=True)
            rec_sub = verify_antt_obligations(gen_sub, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_sub.status, "unproved")

            # 6. `icmp ule` in slice_lookup -> AnTT `behavior_refinement` rejects!
            mut_ule = parse_llvm_ir(SAMPLE_SLICE_O2_LL.replace("icmp ult i64 %2, %1", "icmp ule i64 %2, %1"))
            res_ule = check_correspondence(spec_sl, mut_ule)
            self.assertEqual(res_ule.llvm_refinement, "violated")
            gen_ule = generate_antt_obligations(res_ule, spec_sl, root / "neg_ule", allow_violated_probe=True)
            rec_ule = verify_antt_obligations(gen_ule, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_ule.status, "unproved")

            # 7. Cross-function and tampered receipt replay MUST fail closed!
            mod_sc = parse_llvm_ir(SAMPLE_SCALAR_O2_LL)
            mod_sl = parse_llvm_ir(SAMPLE_SLICE_O2_LL)
            res_sc_ok = check_correspondence(spec_sc, mod_sc)
            res_sl_ok = check_correspondence(spec_sl, mod_sl)
            gen_sc_ok = generate_antt_obligations(res_sc_ok, spec_sc, root / "pos_sc")
            rec_sc_ok = verify_antt_obligations(gen_sc_ok, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_sc_ok.status, "proved")

            # Cross-function replay: attaching scalar receipt to slice_lookup -> raises ProofReplayError!
            with self.assertRaises(ProofReplayError):
                attach_dual_kernel_replay(res_sl_ok, rec_sc_ok, spec_sl, mod_sl)

            # Tampering with attached evidence fingerprint or kernel_receipt fails validate_preservation_evidence!
            attached = attach_dual_kernel_replay(res_sc_ok, rec_sc_ok, spec_sc, mod_sc)
            self.assertTrue(validate_preservation_evidence(attached)[0])

            tampered_fp = {**attached, "evidence_fingerprint": "0" * 64}
            self.assertFalse(validate_preservation_evidence(tampered_fp)[0])

            tampered_kr = copy.deepcopy(attached)
            tampered_kr["kernel_receipt"]["holes_zero"] = False
            self.assertFalse(validate_preservation_evidence(tampered_kr)[0])

            tampered_fn = copy.deepcopy(attached)
            tampered_fn["kernel_receipt"]["function_name"] = "other_fn"
            self.assertFalse(validate_preservation_evidence(tampered_fn)[0])


if __name__ == "__main__":
    unittest.main()
