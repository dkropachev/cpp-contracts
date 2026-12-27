"""Unified source/MIR semantic specifications for C++ (#15) and Rust (#197).

Defines the source-side contract, data layout, ABI, overflow, alignment,
aliasing, provenance, and behavioral semantics that emitted LLVM IR must refine.
Also adapts validated `cpp_contracts.shared.schema` v1 units (both `cpp` and
`rust`) directly into LLVM correspondence specifications.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
from typing import Any

from cpp_contracts.shared.schema import validate_unit

X86_64_LINUX_TRIPLE = "x86_64-unknown-linux-gnu"
X86_64_LINUX_DATALAYOUT = (
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
)

VALID_LANGUAGES = frozenset({"cpp", "rust"})
VALID_OVERFLOW_MODES = frozenset({
    "wrapping",
    "checked-no-unsigned-wrap",
    "checked-no-signed-wrap",
    "exact-div",
})


@dataclass(frozen=True)
class BuildProfile:
    profile_id: str  # e.g. "dev", "release", "c++23-dev", "rust-release"
    language: str  # "cpp" | "rust"
    opt_level: int  # 0, 2, 3
    overflow_checks: bool
    compiler_name: str  # "clang++" | "rustc"
    expected_triple: str = X86_64_LINUX_TRIPLE
    expected_datalayout: str = X86_64_LINUX_DATALAYOUT
    flags: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if self.language not in VALID_LANGUAGES:
            raise ValueError(f"unsupported language {self.language!r}")
        if self.opt_level not in {0, 1, 2, 3}:
            raise ValueError(f"unsupported opt_level {self.opt_level!r}")
        if not self.profile_id:
            raise ValueError("profile_id must be nonempty")

    def to_dict(self) -> dict[str, Any]:
        return {
            "profile_id": self.profile_id,
            "language": self.language,
            "opt_level": self.opt_level,
            "overflow_checks": self.overflow_checks,
            "compiler_name": self.compiler_name,
            "expected_triple": self.expected_triple,
            "expected_datalayout": self.expected_datalayout,
            "flags": list(self.flags),
        }

    def fingerprint(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(payload.encode()).hexdigest()


@dataclass(frozen=True)
class FieldSpec:
    name: str
    index: int
    offset_bytes: int
    size_bytes: int
    align_bytes: int
    llvm_type: str  # e.g. "ptr", "i64", "i8"


@dataclass(frozen=True)
class DiscriminantSpec:
    tag_offset_bytes: int
    tag_bits: int
    signed: bool
    valid_tags: tuple[int, ...]
    niche_encoding: bool = False


@dataclass(frozen=True)
class StructLayoutSpec:
    name: str
    llvm_type_names: tuple[str, ...]  # e.g. ("%struct.ByteBuf",)
    size_bytes: int
    align_bytes: int
    fields: tuple[FieldSpec, ...]
    discriminant: DiscriminantSpec | None = None

    def field_by_offset(self, offset_bytes: int) -> FieldSpec | None:
        for f in self.fields:
            if f.offset_bytes == offset_bytes:
                return f
        return None


@dataclass(frozen=True)
class ParameterContract:
    name: str
    llvm_type: str
    guaranteed_align: int | None = None
    nonnull: bool = False
    noalias: bool = False
    dereferenceable_bytes: int | None = None
    readonly: bool = False
    noundef: bool = True
    nopoison: bool = False
    value_range: tuple[int, int] | None = None
    points_to_struct: str | None = None
    element_align: int | None = None
    provenance: str = "value"  # "value" | "slice_data" | "struct_ptr" | "mut_struct_ptr"


@dataclass(frozen=True)
class ArithmeticRule:
    op: str  # "add", "sub", "mul", "sdiv", "udiv", "shl", "lshr", "ashr", "trunc"
    width_bits: int
    overflow_mode: str  # wrapping | checked-no-unsigned-wrap | checked-no-signed-wrap | exact-div
    justified_by_precondition: str | None = None

    def __post_init__(self) -> None:
        if self.overflow_mode not in VALID_OVERFLOW_MODES:
            raise ValueError(f"invalid overflow_mode {self.overflow_mode!r}")
        if self.overflow_mode != "wrapping" and not self.justified_by_precondition:
            raise ValueError(
                f"non-wrapping overflow_mode {self.overflow_mode!r} requires explicit justified_by_precondition"
            )


@dataclass(frozen=True)
class GepRule:
    base_role: str  # "struct_ptr" | "buffer_data" | "stack_slot"
    allowed_const_offsets: tuple[int, ...] = ()
    allow_dynamic_index: bool = False
    element_stride_bytes: int = 1
    inbounds_justified_by: str | None = None
    nuw_justified_by: str | None = None


@dataclass(frozen=True)
class SourceFunctionSpec:
    function_name: str
    qualified_name: str
    target_id: str
    language: str
    profile: BuildProfile
    behavior_kind: str  # "scalar_convert_add" | "slice_lookup" | "buffer_append" | "shared_scalar_unit"
    calling_conv: str
    return_type: str
    return_noundef: bool
    parameters: tuple[ParameterContract, ...]
    return_range: tuple[int, int] | None = None
    return_nonnull: bool = False
    return_noalias: bool = False
    return_align: int | None = None
    return_dereferenceable: int | None = None
    return_nopoison: bool = False
    loads_guaranteed_noundef: bool = True
    pointer_width_bits: int = 64
    pointer_align_bytes: int = 8
    struct_layouts: tuple[StructLayoutSpec, ...] = ()
    arithmetic_rules: tuple[ArithmeticRule, ...] = ()
    gep_rules: tuple[GepRule, ...] = ()
    allowed_intrinsics: tuple[str, ...] = (
        "llvm.lifetime.start.",
        "llvm.lifetime.end.",
        "llvm.expect.",
    )
    allowed_inlined_callees: tuple[str, ...] = ()
    allowed_split_fragments: tuple[str, ...] = ()
    preconditions: tuple[str, ...] = ()
    source_correspondence_status: str = "unproved"
    source_unit: dict[str, Any] | None = None

    def struct_by_name(self, name: str) -> StructLayoutSpec | None:
        for s in self.struct_layouts:
            if s.name == name or name in s.llvm_type_names:
                return s
        return None

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "qualified_name": self.qualified_name,
            "target_id": self.target_id,
            "language": self.language,
            "profile": self.profile.to_dict(),
            "behavior_kind": self.behavior_kind,
            "calling_conv": self.calling_conv,
            "return_type": self.return_type,
            "return_noundef": self.return_noundef,
            "return_range": list(self.return_range) if self.return_range is not None else None,
            "return_nonnull": self.return_nonnull,
            "return_noalias": self.return_noalias,
            "return_align": self.return_align,
            "return_dereferenceable": self.return_dereferenceable,
            "return_nopoison": self.return_nopoison,
            "loads_guaranteed_noundef": self.loads_guaranteed_noundef,
            "parameters": [
                {
                    "name": p.name,
                    "llvm_type": p.llvm_type,
                    "guaranteed_align": p.guaranteed_align,
                    "nonnull": p.nonnull,
                    "noalias": p.noalias,
                    "dereferenceable_bytes": p.dereferenceable_bytes,
                    "readonly": p.readonly,
                    "noundef": p.noundef,
                    "nopoison": p.nopoison,
                    "value_range": list(p.value_range) if p.value_range is not None else None,
                    "points_to_struct": p.points_to_struct,
                    "element_align": p.element_align,
                    "provenance": p.provenance,
                }
                for p in self.parameters
            ],
            "pointer_width_bits": self.pointer_width_bits,
            "pointer_align_bytes": self.pointer_align_bytes,
            "struct_layouts": [
                {
                    "name": s.name,
                    "llvm_type_names": list(s.llvm_type_names),
                    "size_bytes": s.size_bytes,
                    "align_bytes": s.align_bytes,
                    "fields": [
                        {
                            "name": f.name,
                            "index": f.index,
                            "offset_bytes": f.offset_bytes,
                            "size_bytes": f.size_bytes,
                            "align_bytes": f.align_bytes,
                            "llvm_type": f.llvm_type,
                        }
                        for f in s.fields
                    ],
                    "discriminant": (
                        {
                            "tag_offset_bytes": s.discriminant.tag_offset_bytes,
                            "tag_bits": s.discriminant.tag_bits,
                            "signed": s.discriminant.signed,
                            "valid_tags": list(s.discriminant.valid_tags),
                            "niche_encoding": s.discriminant.niche_encoding,
                        }
                        if s.discriminant is not None
                        else None
                    ),
                }
                for s in self.struct_layouts
            ],
            "arithmetic_rules": [
                {
                    "op": r.op,
                    "width_bits": r.width_bits,
                    "overflow_mode": r.overflow_mode,
                    "justified_by_precondition": r.justified_by_precondition,
                }
                for r in self.arithmetic_rules
            ],
            "gep_rules": [
                {
                    "base_role": g.base_role,
                    "allowed_const_offsets": list(g.allowed_const_offsets),
                    "allow_dynamic_index": g.allow_dynamic_index,
                    "element_stride_bytes": g.element_stride_bytes,
                    "inbounds_justified_by": g.inbounds_justified_by,
                    "nuw_justified_by": g.nuw_justified_by,
                }
                for g in self.gep_rules
            ],
            "allowed_intrinsics": list(self.allowed_intrinsics),
            "allowed_inlined_callees": list(self.allowed_inlined_callees),
            "allowed_split_fragments": list(self.allowed_split_fragments),
            "preconditions": list(self.preconditions),
            "source_correspondence_status": self.source_correspondence_status,
            "source_unit_fingerprint": (
                self.source_unit.get("unit_fingerprint") if isinstance(self.source_unit, dict) else None
            ),
        }

    def fingerprint(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(payload.encode()).hexdigest()


def make_profile(language: str, profile_id: str) -> BuildProfile:
    """Construct canonical dev (-O0) or release (-O2) profile for C++23 or Rust."""
    if language == "cpp":
        if profile_id == "dev":
            return BuildProfile(
                profile_id="dev",
                language="cpp",
                opt_level=0,
                overflow_checks=False,
                compiler_name="clang++",
                flags=("-std=c++23", "-O0", "-S", "-emit-llvm"),
            )
        if profile_id == "release":
            return BuildProfile(
                profile_id="release",
                language="cpp",
                opt_level=2,
                overflow_checks=False,
                compiler_name="clang++",
                flags=("-std=c++23", "-O2", "-S", "-emit-llvm"),
            )
        if profile_id == "release-o3":
            return BuildProfile(
                profile_id="release-o3",
                language="cpp",
                opt_level=3,
                overflow_checks=False,
                compiler_name="clang++",
                flags=("-std=c++23", "-O3", "-S", "-emit-llvm"),
            )
    elif language == "rust":
        if profile_id == "dev":
            return BuildProfile(
                profile_id="dev",
                language="rust",
                opt_level=0,
                overflow_checks=True,
                compiler_name="rustc",
                flags=("--crate-type=lib", "-C", "opt-level=0", "-C", "overflow-checks=on", "--emit=llvm-ir"),
            )
        if profile_id == "release":
            return BuildProfile(
                profile_id="release",
                language="rust",
                opt_level=2,
                overflow_checks=False,
                compiler_name="rustc",
                flags=("--crate-type=lib", "-C", "opt-level=2", "--emit=llvm-ir"),
            )
        if profile_id == "release-o3":
            return BuildProfile(
                profile_id="release-o3",
                language="rust",
                opt_level=3,
                overflow_checks=False,
                compiler_name="rustc",
                flags=("--crate-type=lib", "-C", "opt-level=3", "--emit=llvm-ir"),
            )
    raise ValueError(f"unknown ({language!r}, {profile_id!r}) build profile")


def scalar_convert_add_spec(
    language: str,
    profile_id: str,
    *,
    source_correspondence_status: str = "unproved",
) -> SourceFunctionSpec:
    """M2 validation scenario 1: wrapping u32 addition + zero-extending u32->u64 conversion."""
    profile = make_profile(language, profile_id)
    prefix = "clang" if language == "cpp" else "rustc"
    tid = f"{prefix}:" + hashlib.sha256(f"{language}:scalar_convert_add:{profile_id}".encode()).hexdigest()
    return SourceFunctionSpec(
        function_name="scalar_convert_add",
        qualified_name="m2::scalar_convert_add",
        target_id=tid,
        language=language,
        profile=profile,
        behavior_kind="scalar_convert_add",
        calling_conv="ccc",
        return_type="i64",
        return_noundef=True,
        return_range=(0, 4294967296),
        parameters=(
            ParameterContract(name="a", llvm_type="i32", guaranteed_align=4, noundef=True),
            ParameterContract(name="b", llvm_type="i32", guaranteed_align=4, noundef=True),
        ),
        arithmetic_rules=(
            ArithmeticRule(
                op="add",
                width_bits=32,
                overflow_mode="wrapping",
                justified_by_precondition=None,
            ),
        ),
        preconditions=(
            "a in [0, 2^32 - 1] (noundef)",
            "b in [0, 2^32 - 1] (noundef)",
            "addition wraps modulo 2^32 (nuw/nsw FORBIDDEN)",
        ),
        source_correspondence_status=source_correspondence_status,
    )


def slice_lookup_spec(
    language: str,
    profile_id: str,
    *,
    source_correspondence_status: str = "unproved",
) -> SourceFunctionSpec:
    """M2 validation scenario 2: slice/buffer bounds-checked byte lookup returning i32 (-1 OOB)."""
    profile = make_profile(language, profile_id)
    prefix = "clang" if language == "cpp" else "rustc"
    tid = f"{prefix}:" + hashlib.sha256(f"{language}:slice_lookup:{profile_id}".encode()).hexdigest()
    slice_struct = StructLayoutSpec(
        name="SliceView",
        llvm_type_names=("%struct.SliceView",),
        size_bytes=16,
        align_bytes=8,
        fields=(
            FieldSpec(name="ptr", index=0, offset_bytes=0, size_bytes=8, align_bytes=8, llvm_type="ptr"),
            FieldSpec(name="len", index=1, offset_bytes=8, size_bytes=8, align_bytes=8, llvm_type="i64"),
        ),
    )
    return SourceFunctionSpec(
        function_name="slice_lookup",
        qualified_name="m2::slice_lookup",
        target_id=tid,
        language=language,
        profile=profile,
        behavior_kind="slice_lookup",
        calling_conv="ccc",
        return_type="i32",
        return_noundef=True,
        return_range=(-1, 256),
        parameters=(
            ParameterContract(
                name="ptr",
                llvm_type="ptr",
                guaranteed_align=1,
                nonnull=False,  # empty slice (len == 0) may carry null/dangling pointer; nonnull only when len > 0
                noalias=False,
                readonly=True,
                noundef=True,
                element_align=1,
                provenance="slice_data",
            ),
            ParameterContract(name="len", llvm_type="i64", guaranteed_align=8, noundef=True),
            ParameterContract(name="idx", llvm_type="i64", guaranteed_align=8, noundef=True),
        ),
        struct_layouts=(slice_struct,),
        gep_rules=(
            GepRule(
                base_role="stack_slot",
                allowed_const_offsets=(0, 8),
                inbounds_justified_by="local stack alloca for SliceView { ptr, len }",
                nuw_justified_by="struct field offset within 16-byte stack frame",
            ),
            GepRule(
                base_role="buffer_data",
                allow_dynamic_index=True,
                element_stride_bytes=1,
                inbounds_justified_by="branch guard idx < len and slice validity [ptr, ptr + len)",
                nuw_justified_by="idx < len <= isize::MAX guarantees no unsigned address wrap",
            ),
        ),
        preconditions=(
            "valid readable slice [ptr, ptr + len) with align >= 1 when len > 0",
            "when len > 0, ptr != null and ptr + len does not wrap address space",
            "when idx < len, ptr[idx] is initialized u8",
        ),
        source_correspondence_status=source_correspondence_status,
    )


def buf_append_spec(
    language: str,
    profile_id: str,
    *,
    source_correspondence_status: str = "unproved",
) -> SourceFunctionSpec:
    """M2 validation scenario 3: stateful ByteBuf { ptr, len, cap } append with bounds check."""
    profile = make_profile(language, profile_id)
    prefix = "clang" if language == "cpp" else "rustc"
    tid = f"{prefix}:" + hashlib.sha256(f"{language}:buf_append:{profile_id}".encode()).hexdigest()
    buf_struct = StructLayoutSpec(
        name="ByteBuf",
        llvm_type_names=("%struct.ByteBuf",),
        size_bytes=24,
        align_bytes=8,
        fields=(
            FieldSpec(name="ptr", index=0, offset_bytes=0, size_bytes=8, align_bytes=8, llvm_type="ptr"),
            FieldSpec(name="len", index=1, offset_bytes=8, size_bytes=8, align_bytes=8, llvm_type="i64"),
            FieldSpec(name="cap", index=2, offset_bytes=16, size_bytes=8, align_bytes=8, llvm_type="i64"),
        ),
    )
    return SourceFunctionSpec(
        function_name="buf_append",
        qualified_name="m2::buf_append",
        target_id=tid,
        language=language,
        profile=profile,
        behavior_kind="buffer_append",
        calling_conv="ccc",
        return_type="i1",
        return_noundef=True,
        parameters=(
            ParameterContract(
                name="b",
                llvm_type="ptr",
                guaranteed_align=8,
                nonnull=True,
                noalias=(language == "rust"),  # Rust `&mut ByteBuf` guarantees noalias; C++ `ByteBuf*` does NOT unless __restrict
                dereferenceable_bytes=24,
                readonly=False,
                noundef=True,
                points_to_struct="ByteBuf",
                element_align=1,
                provenance="mut_struct_ptr",
            ),
            ParameterContract(name="val", llvm_type="i8", guaranteed_align=1, noundef=True),
        ),
        struct_layouts=(buf_struct,),
        arithmetic_rules=(
            ArithmeticRule(
                op="add",
                width_bits=64,
                overflow_mode="checked-no-unsigned-wrap",
                justified_by_precondition="branch guard len < cap and cap < 2^64 implies len + 1 <= cap < 2^64",
            ),
            ArithmeticRule(
                op="trunc",
                width_bits=1,
                overflow_mode="checked-no-unsigned-wrap",
                justified_by_precondition="boolean return slot only stores 0 or 1 so trunc nuw i8 to i1 never drops high bits",
            ),
        ),
        gep_rules=(
            GepRule(
                base_role="struct_ptr",
                allowed_const_offsets=(0, 8, 16),
                inbounds_justified_by="b is dereferenceable(24) and aligned(8) to ByteBuf",
                nuw_justified_by="struct offsets 0, 8, 16 < 24 within ByteBuf allocation",
            ),
            GepRule(
                base_role="buffer_data",
                allow_dynamic_index=True,
                element_stride_bytes=1,
                inbounds_justified_by="branch guard len < cap and valid writable allocation [b.ptr, b.ptr + b.cap)",
                nuw_justified_by="len < cap <= isize::MAX guarantees no unsigned address wrap",
            ),
        ),
        preconditions=(
            "b != null, align(b) >= 8, dereferenceable(24)",
            "b.len <= b.cap and when b.cap > 0, b.ptr points to valid writable [b.ptr, b.ptr + b.cap)",
            "for Rust &mut ByteBuf: exclusive mutable borrow guarantees noalias",
            "on append branch: b.len < b.cap implies b.len + 1 cannot wrap u64 (justifies add nuw)",
        ),
        source_correspondence_status=source_correspondence_status,
    )


def _shared_type_to_llvm(ty: dict[str, Any]) -> str:
    kind = ty["kind"]
    if kind == "bool":
        return "i1"
    if kind == "integer":
        return f"i{ty['bits']}"
    if kind in {"pointer", "reference"}:
        return "ptr"
    if kind in {"void", "unit"}:
        return "void"
    raise ValueError(f"unsupported shared schema type for LLVM correspondence: {ty!r}")


def _collect_shared_arithmetic_rules(node: dict[str, Any], out: list[ArithmeticRule]) -> None:
    op = node.get("op")
    if op == "scope":
        for stmt in node["statements"]:
            _collect_shared_arithmetic_rules(stmt, out)
    elif op == "return":
        _collect_shared_arithmetic_rules(node["value"], out)
    elif op == "if":
        _collect_shared_arithmetic_rules(node["condition"], out)
        _collect_shared_arithmetic_rules(node["then"], out)
        _collect_shared_arithmetic_rules(node["else"], out)
    elif op == "assert":
        _collect_shared_arithmetic_rules(node["condition"], out)
        _collect_shared_arithmetic_rules(node["then"], out)
    elif op == "binary":
        operator = node["operator"]
        domain = node["domain"]
        llvm_op = {"+": "add", "-": "sub", "*": "mul"}.get(operator)
        if llvm_op is not None:
            bits = domain["type"]["bits"]
            overflow = domain["overflow"]
            if overflow == "modulo-2^bits":
                out.append(ArithmeticRule(op=llvm_op, width_bits=bits, overflow_mode="wrapping"))
            else:
                mode = "checked-no-signed-wrap" if domain["type"]["signed"] else "checked-no-unsigned-wrap"
                out.append(
                    ArithmeticRule(
                        op=llvm_op,
                        width_bits=bits,
                        overflow_mode=mode,
                        justified_by_precondition=f"shared MIR guard {node['requires']}",
                    )
                )
        _collect_shared_arithmetic_rules(node["left"], out)
        _collect_shared_arithmetic_rules(node["right"], out)
    elif op == "unary":
        _collect_shared_arithmetic_rules(node["operand"], out)
    elif op == "convert":
        _collect_shared_arithmetic_rules(node["value"], out)
    elif op == "conditional":
        _collect_shared_arithmetic_rules(node["condition"], out)
        _collect_shared_arithmetic_rules(node["then"], out)
        _collect_shared_arithmetic_rules(node["else"], out)


def spec_from_shared_unit(
    unit: dict[str, Any],
    *,
    function_name: str,
    profile: BuildProfile,
    source_correspondence_status: str = "unproved",
) -> SourceFunctionSpec:
    """Adapt a validated `cpp_contracts.shared.schema` v1 unit (C++ or Rust) to SourceFunctionSpec."""
    validate_unit(unit)
    if unit["extraction_status"] != "extracted":
        raise ValueError(
            f"cannot establish LLVM correspondence for non-extracted unit ({unit['extraction_status']}): "
            f"{unit.get('unsupported_reason')}"
        )
    params = tuple(
        ParameterContract(
            name=p["name"] or p["id"],
            llvm_type=_shared_type_to_llvm(p["type"]),
            guaranteed_align=max(1, (p["type"].get("bits", 64) + 7) // 8)
            if p["type"]["kind"] in {"integer", "bool"}
            else 8,
            noundef=True,
        )
        for p in unit["parameters"]
    )
    arith_rules: list[ArithmeticRule] = []
    return_range: tuple[int, int] | None = None
    if unit["body"] is not None:
        _collect_shared_arithmetic_rules(unit["body"], arith_rules)
        # Infer proven return range when returning an unsigned widening conversion (e.g. u32 -> u64)
        body = unit["body"]
        if body.get("op") == "scope" and len(body.get("statements", [])) == 1:
            stmt = body["statements"][0]
            if stmt.get("op") == "return":
                val = stmt.get("value", {})
                if (
                    val.get("op") == "convert"
                    and val.get("rule") == "congruent-modulo-destination-width"
                    and val.get("type", {}).get("kind") == "integer"
                    and not val.get("type", {}).get("signed")
                    and val.get("value", {}).get("type", {}).get("kind") == "integer"
                    and not val.get("value", {}).get("type", {}).get("signed")
                ):
                    src_bits = val["value"]["type"]["bits"]
                    dst_bits = val["type"]["bits"]
                    if src_bits < dst_bits:
                        return_range = (0, 1 << src_bits)
    return SourceFunctionSpec(
        function_name=function_name,
        qualified_name=unit["qualified_name"],
        target_id=unit["target_id"],
        language=unit["language"],
        profile=profile,
        behavior_kind="shared_scalar_unit",
        calling_conv="ccc",
        return_type=_shared_type_to_llvm(unit["result_type"]),
        return_noundef=True,
        return_range=return_range,
        parameters=params,
        arithmetic_rules=tuple(arith_rules),
        preconditions=("validated cpp_contracts.shared.schema v1 unit",),
        source_correspondence_status=source_correspondence_status,
        source_unit=unit,
    )
