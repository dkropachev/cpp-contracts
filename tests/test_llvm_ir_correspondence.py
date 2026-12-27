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

        # Inject `exact` on a division without divisibility precondition
        div_ll = f"""\
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"
define i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) {{
start:
  %q = udiv exact i32 %a, %b
  %r = zext i32 %q to i64
  ret i64 %r
}}
"""
        res_exact = check_correspondence(spec, parse_llvm_ir(div_ll))
        self.assertEqual(res_exact.llvm_refinement, "violated")
        self.assertTrue(any("`exact`" in v for v in res_exact.violations))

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

        # Also reject checked llvm_refinement WITHOUT dual_kernel_replay!
        res = check_correspondence(scalar_convert_add_spec("rust", "release"), parse_llvm_ir(SAMPLE_SCALAR_O2_LL))
        self.assertEqual(res.llvm_refinement, "proved")
        self.assertEqual(res.dual_kernel_replay, "not-run")
        self.assertEqual(res.overall_outcome, "unproved")
        ok, reason = validate_preservation_evidence(res.to_dict())
        self.assertFalse(ok)
        self.assertIn("dual_kernel_replay", reason)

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
        # Change `icmp ult` -> `icmp ule` in slice_lookup -> boundary idx == len dereferences OOB!
        buggy = SAMPLE_SLICE_O2_LL.replace("icmp ult i64 %2, %1", "icmp ule i64 %2, %1")
        res = check_correspondence(slice_lookup_spec("cpp", "release"), parse_llvm_ir(buggy))
        self.assertEqual(res.llvm_refinement, "violated")
        self.assertTrue(any("boundary" in v or "mismatch" in v for v in res.violations))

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

        # Valid wrapping LLVM IR passes; injected `nuw` is rejected!
        ok_res = check_correspondence(spec, parse_llvm_ir(SAMPLE_SCALAR_O2_LL))
        self.assertEqual(ok_res.llvm_refinement, "proved")
        bad_res = check_correspondence(
            spec, parse_llvm_ir(SAMPLE_SCALAR_O2_LL.replace("add i32", "add nuw i32"))
        )
        self.assertEqual(bad_res.llvm_refinement, "violated")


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
        """Even if correspondence checks were bypassed, AnTT itself MUST refuse mutated obligations."""
        with tempfile.TemporaryDirectory(prefix="llvm-m2-neg-kernel-") as tmp:
            root = Path(tmp)

            # 1. Mutated alignment: align 8 -> align 16
            spec_buf = buf_append_spec("rust", "release")
            mut_align = parse_llvm_ir(SAMPLE_BUF_RUST_O2_LL.replace("align 8", "align 16", 1))
            res_align = check_correspondence(spec_buf, mut_align)
            self.assertEqual(res_align.llvm_refinement, "violated")
            gen_align = generate_antt_obligations(
                res_align, spec_buf, root / "neg_align", allow_violated_probe=True
            )
            rec_align = verify_antt_obligations(gen_align, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_align.status, "unproved")
            self.assertNotEqual(rec_align.elaboration_exit_code, 0)

            # 2. Mutated field offset: 8 -> 12
            mut_off = parse_llvm_ir(SAMPLE_BUF_RUST_O2_LL.replace("i8, ptr %b, i64 8", "i8, ptr %b, i64 12"))
            res_off = check_correspondence(spec_buf, mut_off)
            self.assertEqual(res_off.llvm_refinement, "violated")
            gen_off = generate_antt_obligations(
                res_off, spec_buf, root / "neg_offset", allow_violated_probe=True
            )
            rec_off = verify_antt_obligations(gen_off, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_off.status, "unproved")
            self.assertNotEqual(rec_off.elaboration_exit_code, 0)

            # 3. Mutated overflow flag: injected `nuw` on wrapping scalar add
            spec_sc = scalar_convert_add_spec("rust", "release")
            mut_nuw = parse_llvm_ir(SAMPLE_SCALAR_O2_LL.replace("add i32", "add nuw i32"))
            res_nuw = check_correspondence(spec_sc, mut_nuw)
            self.assertEqual(res_nuw.llvm_refinement, "violated")
            gen_nuw = generate_antt_obligations(
                res_nuw, spec_sc, root / "neg_nuw", allow_violated_probe=True
            )
            rec_nuw = verify_antt_obligations(gen_nuw, container_image=CONTAINER_IMAGE)
            self.assertEqual(rec_nuw.status, "unproved")
            self.assertNotEqual(rec_nuw.elaboration_exit_code, 0)


if __name__ == "__main__":
    unittest.main()
