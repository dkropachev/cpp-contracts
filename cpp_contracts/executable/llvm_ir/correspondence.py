"""Checked MIR/Source-to-LLVM-IR correspondence relation (path-complete, fail-closed).

Establishes checked refinement between verified source/MIR semantics (both C++
extraction/MIR #15 and Rust lowered MIR #197) and real emitted LLVM IR (.ll):
  - Target triple, data layout, pointer width/alignment, struct/enum layouts
  - Calling conventions, variadic rejection, and ALL UB-introducing parameter/
    return attributes and load/store metadata
  - Role-bound struct field offsets and GEP `inbounds` / `nuw` / `nusw` justification
  - Every observed memory & parameter alignment (power-of-two divisibility) and
    pointer provenance across `alloca`/`gep`/`bitcast`/`select`/`phi`
  - Overflow/poison flags (`nsw`, `nuw`, `exact`, `disjoint`, `nneg`, `samesign`)
    and static `undef`/`poison` rejection across all blocks
  - Path-complete symbolic CFG verification over the acyclic LLVM IR subset
    (rejecting loops, backdoor branches, reachable panics, volatile/atomic ops,
    operand bundles, module asm, aliases, and unsupported intrinsics/calls)
  - Strict cryptographic binding of extraction receipts, correspondence results,
    and AnTT dual-kernel receipts; strict stage separation between
    `source_correspondence`, `llvm_refinement`, and `dual_kernel_replay`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import re
from typing import Any

from .datalayout import (
    DataLayout,
    DataLayoutError,
    alignment_divides,
    compute_gep_offset,
    compute_type_layout,
    parse_llvm_type,
)
from .parser import AttrValue, LlvmBasicBlock, LlvmFunction, LlvmInstruction, LlvmModule
from .source_spec import ArithmeticRule, GepRule, SourceFunctionSpec
from .symbolic import (
    RUST_PANIC_SYMBOL_RE,
    SymBinOp,
    SymByteLoad,
    SymCast,
    SymConst,
    SymEffect,
    SymExpr,
    SymFieldLoad,
    SymICmp,
    SymParam,
    SymPath,
    SymPtr,
    SymTuple,
    SymbolicUnsupportedError,
    SymbolicViolationError,
    combine_scalar_paths_to_sym,
    explore_symbolic_cfg,
    lower_shared_unit_body_to_sym,
    sym_expr_structurally_equiv,
    sym_expr_to_antt,
)

OUTCOMES = ("proved", "conditional", "violated", "unproved", "unsupported", "tool-error")

SUPPORTED_BEHAVIOR_KINDS = frozenset({
    "scalar_convert_add",
    "slice_lookup",
    "buffer_append",
    "shared_scalar_unit",
})

# Only unsigned overflow intrinsics have exact formulas here; signed sadd/ssub fail closed as unsupported.
MODELED_INTRINSIC_PREFIXES = (
    "llvm.lifetime.start.",
    "llvm.lifetime.end.",
    "llvm.expect.",
    "llvm.uadd.with.overflow.",
    "llvm.usub.with.overflow.",
)

# Immediate-UB division/remainder (udiv/sdiv/urem/srem) and poison-on-overshift
# opcodes (shl/lshr/ashr) are excluded and fail closed as unsupported.
SUPPORTED_OPCODES = frozenset({
    "add", "sub", "mul",
    "and", "or", "xor",
    "icmp", "zext", "sext", "trunc", "bitcast", "ptrtoint",
    "alloca", "load", "store", "getelementptr",
    "br", "switch", "phi", "select",
    "extractvalue", "insertvalue",
    "call", "invoke", "landingpad", "ret", "unreachable",
})

# `returned` is excluded so it fails closed unless explicitly modeled/justified.
_BENIGN_PARAM_ATTRS = frozenset({
    "zeroext", "signext", "nofree", "nocapture", "captures", "inreg",
})
_BENIGN_RETURN_ATTRS = frozenset({"zeroext", "signext", "inreg"})
_FORBIDDEN_UB_METADATA = frozenset({
    "!range", "!nonnull", "!align", "!dereferenceable", "!dereferenceable_or_null",
    "!noalias", "!alias.scope", "!invariant.load",
})


@dataclass(frozen=True)
class ObligationRecord:
    kind: str
    status: str  # discharged | violated | unsupported | pending-kernel
    location: str
    detail: str
    justified_by: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "status": self.status,
            "location": self.location,
            "detail": self.detail,
            "justified_by": self.justified_by,
        }


@dataclass(frozen=True)
class ExtractedLlvmFacts:
    """Concrete semantic facts extracted from the actual LLVM IR for AnTT proof generation."""
    function_name: str
    language: str
    profile_id: str
    opt_level: int
    pointer_width_bits: int
    pointer_align_bytes: int
    observed_field_offsets: tuple[int, ...]
    observed_field_roles: dict[str, int]
    observed_alignments: tuple[tuple[str, int, int], ...]  # (loc, guaranteed, observed)
    observed_add_flags: tuple[str, ...]
    observed_arith_flags: tuple[tuple[str, str, int, tuple[str, ...]], ...]
    observed_gep_flags: tuple[str, ...]
    observed_param_attrs: tuple[tuple[str, tuple[str, ...]], ...]
    extracted_sexpr_antt: str | None
    source_sexpr_antt: str | None
    extracted_cmp_pred: str | None
    extracted_oob_sentinel: int | None
    extracted_inc_op: str | None
    extracted_has_forbidden_flag: bool
    symbolic_paths_explored: int
    llvm_function_digest: str
    llvm_module_raw_sha256: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "language": self.language,
            "profile_id": self.profile_id,
            "opt_level": self.opt_level,
            "pointer_width_bits": self.pointer_width_bits,
            "pointer_align_bytes": self.pointer_align_bytes,
            "observed_field_offsets": list(self.observed_field_offsets),
            "observed_field_roles": dict(self.observed_field_roles),
            "observed_alignments": [
                {"location": loc, "guaranteed": g, "observed": o}
                for loc, g, o in self.observed_alignments
            ],
            "observed_add_flags": list(self.observed_add_flags),
            "observed_arith_flags": [
                {"location": loc, "opcode": op, "bits": b, "flags": list(fl)}
                for loc, op, b, fl in self.observed_arith_flags
            ],
            "observed_gep_flags": list(self.observed_gep_flags),
            "observed_param_attrs": [
                {"param": p, "attrs": list(a)} for p, a in self.observed_param_attrs
            ],
            "extracted_sexpr_antt": self.extracted_sexpr_antt,
            "source_sexpr_antt": self.source_sexpr_antt,
            "extracted_cmp_pred": self.extracted_cmp_pred,
            "extracted_oob_sentinel": self.extracted_oob_sentinel,
            "extracted_inc_op": self.extracted_inc_op,
            "extracted_has_forbidden_flag": self.extracted_has_forbidden_flag,
            "symbolic_paths_explored": self.symbolic_paths_explored,
            "llvm_function_digest": self.llvm_function_digest,
            "llvm_module_raw_sha256": self.llvm_module_raw_sha256,
        }


@dataclass(frozen=True)
class CorrespondenceResult:
    function_name: str
    target_id: str
    language: str
    profile_id: str
    spec_fingerprint: str
    source_correspondence: str
    llvm_refinement: str
    dual_kernel_replay: str
    overall_outcome: str
    obligations: tuple[ObligationRecord, ...]
    violations: tuple[str, ...]
    unsupported_constructs: tuple[str, ...]
    inlining_and_splitting: dict[str, Any]
    extracted_facts: ExtractedLlvmFacts | None
    boundary_checks: tuple[dict[str, Any], ...]
    trust_boundary: tuple[str, ...]
    correspondence_fingerprint: str
    evidence_fingerprint: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "target_id": self.target_id,
            "language": self.language,
            "profile_id": self.profile_id,
            "spec_fingerprint": self.spec_fingerprint,
            "source_correspondence": self.source_correspondence,
            "llvm_refinement": self.llvm_refinement,
            "dual_kernel_replay": self.dual_kernel_replay,
            "overall_outcome": self.overall_outcome,
            "obligations": [o.to_dict() for o in self.obligations],
            "violations": list(self.violations),
            "unsupported_constructs": list(self.unsupported_constructs),
            "inlining_and_splitting": self.inlining_and_splitting,
            "extracted_facts": self.extracted_facts.to_dict() if self.extracted_facts else None,
            "boundary_checks": list(self.boundary_checks),
            "trust_boundary": list(self.trust_boundary),
            "correspondence_fingerprint": self.correspondence_fingerprint,
            "evidence_fingerprint": self.evidence_fingerprint,
        }


TRUST_BOUNDARY_ITEMS = (
    "LLVM IR textual parser and DataLayout model fidelity to LLVM 22 LangRef",
    "Upstream Clang/rustc frontend-to-MIR correspondence (tracked separately in source_correspondence)",
    "LLVM backend MIR-to-machine-code lowering and linking remain OUTSIDE this LLVM IR edge",
    "AnTT elaborator and dual-kernel checker (antt-core --kernel both) + native Nat extension",
)


def _canonical_sha256(payload: dict[str, Any]) -> str:
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def compute_evidence_fingerprint(evidence: dict[str, Any]) -> str:
    extracted = evidence.get("extracted_facts") or {}
    payload = {
        "function_name": evidence.get("function_name"),
        "target_id": evidence.get("target_id"),
        "language": evidence.get("language"),
        "profile_id": evidence.get("profile_id"),
        "spec_fingerprint": evidence.get("spec_fingerprint"),
        "source_correspondence": evidence.get("source_correspondence"),
        "llvm_refinement": evidence.get("llvm_refinement"),
        "dual_kernel_replay": evidence.get("dual_kernel_replay"),
        "overall_outcome": evidence.get("overall_outcome"),
        "violations": list(evidence.get("violations") or []),
        "unsupported_constructs": list(evidence.get("unsupported_constructs") or []),
        "llvm_module_raw_sha256": extracted.get("llvm_module_raw_sha256")
        or evidence.get("llvm_module_raw_sha256"),
        "correspondence_fingerprint": evidence.get("correspondence_fingerprint"),
    }
    return _canonical_sha256(payload)


def compute_kernel_receipt_fingerprint(receipt: dict[str, Any]) -> str:
    payload = {k: v for k, v in receipt.items() if k != "receipt_fingerprint"}
    return _canonical_sha256(payload)


def compute_correspondence_fingerprint(evidence: dict[str, Any]) -> str:
    extracted = evidence.get("extracted_facts")
    llvm_sha = extracted.get("llvm_module_raw_sha256") if isinstance(extracted, dict) else None
    payload = {
        "function_name": evidence.get("function_name"),
        "target_id": evidence.get("target_id"),
        "language": evidence.get("language"),
        "profile_id": evidence.get("profile_id"),
        "spec_fingerprint": evidence.get("spec_fingerprint"),
        "llvm_refinement": evidence.get("llvm_refinement"),
        "llvm_module_raw_sha256": llvm_sha,
        "extracted_facts": extracted,
    }
    return _canonical_sha256(payload)


def validate_preservation_evidence(evidence: dict[str, Any]) -> tuple[bool, str]:
    """Fail-closed allowlist validator with cryptographic fingerprint & receipt binding."""
    if not isinstance(evidence, dict):
        return False, "preservation evidence must be a structured mapping"
    evidence_kind = evidence.get("evidence_kind")
    if evidence_kind != "checked-llvm-ir-correspondence":
        return (
            False,
            f"evidence_kind={evidence_kind!r} cannot establish preservation; "
            "requires 'checked-llvm-ir-correspondence' with checked MIR-to-LLVM refinement AND dual-kernel AnTT replay",
        )
    if evidence.get("overall_outcome") not in {"proved", "conditional"}:
        return False, f"overall_outcome={evidence.get('overall_outcome')!r} is not proved/conditional"
    # Enforce strict stage-separation consistency & source_correspondence allowlist!
    src_corr = evidence.get("source_correspondence")
    if src_corr not in {"proved", "unproved", "conditional"}:
        return (
            False,
            f"invalid source_correspondence={src_corr!r}: cannot claim preservation when upstream source edge is {src_corr!r}",
        )
    expected_overall = "proved" if src_corr == "proved" else "conditional"
    if evidence.get("overall_outcome") != expected_overall:
        return (
            False,
            f"inconsistent stage separation: source_correspondence={src_corr!r} requires "
            f"overall_outcome={expected_overall!r}, got {evidence.get('overall_outcome')!r}",
        )
    if evidence.get("llvm_refinement") != "proved":
        return False, f"llvm_refinement is {evidence.get('llvm_refinement')!r}, not 'proved'"
    if evidence.get("dual_kernel_replay") != "proved":
        return False, f"dual_kernel_replay is {evidence.get('dual_kernel_replay')!r}, not 'proved'"
    if evidence.get("violations"):
        return False, "evidence contains unresolved violations"
    if evidence.get("unsupported_constructs"):
        return False, "evidence contains unsupported constructs"

    # Recompute and verify BOTH evidence_fingerprint AND correspondence_fingerprint (covers extracted_facts!)
    expected_fp = compute_evidence_fingerprint(evidence)
    if evidence.get("evidence_fingerprint") != expected_fp:
        return False, "evidence_fingerprint mismatch (evidence payload tampered)"

    extracted = evidence.get("extracted_facts")
    if not isinstance(extracted, dict) or not extracted.get("llvm_module_raw_sha256"):
        return False, "missing extracted_facts.llvm_module_raw_sha256 binding"

    expected_corr_fp = compute_correspondence_fingerprint(evidence)
    if evidence.get("correspondence_fingerprint") != expected_corr_fp:
        return False, "correspondence_fingerprint mismatch (extracted_facts tampered)"

    kr = evidence.get("kernel_receipt")
    if not isinstance(kr, dict):
        return False, "missing kernel_receipt"
    if kr.get("status") != "proved":
        return False, f"kernel_receipt.status={kr.get('status')!r} != 'proved'"
    if kr.get("kernel_mode") != "both":
        return False, "dual-kernel replay must use --kernel both"
    if kr.get("axioms_none") is not True:
        return False, "missing verified dual-kernel axioms_none=True receipt"
    if kr.get("holes_zero") is not True:
        return False, "missing verified dual-kernel holes_zero=True receipt"
    if kr.get("elaboration_exit_code") != 0 or kr.get("kernel_exit_code") != 0:
        return False, "dual-kernel elaboration/kernel exit codes must both be 0"
    thms = kr.get("theorems_verified")
    if not isinstance(thms, list) or not thms:
        return False, "kernel_receipt.theorems_verified must be a nonempty list"

    # Verify kernel receipt cryptographic fingerprint & binding to this exact function/spec/module
    if kr.get("receipt_fingerprint") != compute_kernel_receipt_fingerprint(kr):
        return False, "kernel_receipt.receipt_fingerprint mismatch (receipt tampered)"
    if kr.get("function_name") != evidence.get("function_name"):
        return False, "kernel_receipt.function_name does not match evidence function_name"
    if kr.get("spec_fingerprint") != evidence.get("spec_fingerprint"):
        return False, "kernel_receipt.spec_fingerprint does not match evidence spec_fingerprint"
    if kr.get("llvm_ir_sha256") != extracted.get("llvm_module_raw_sha256"):
        return False, "kernel_receipt.llvm_ir_sha256 does not match evidence llvm_module_raw_sha256"
    if kr.get("correspondence_fingerprint") != evidence.get("correspondence_fingerprint"):
        return False, "kernel_receipt.correspondence_fingerprint does not match evidence correspondence_fingerprint"

    return True, "checked refinement, cryptographic bindings, and dual-kernel replay verified"


def _bit_width(ty_str: str) -> int:
    m = re.fullmatch(r"i(\d+)", ty_str.strip())
    if m:
        return int(m.group(1))
    if ty_str.strip() == "ptr":
        return 64
    return 0


def _mask(bits: int) -> int:
    return (1 << bits) - 1


def _to_signed(val: int, bits: int) -> int:
    val &= _mask(bits)
    sign_bit = 1 << (bits - 1)
    return val - (1 << bits) if (val & sign_bit) else val


def _parse_range_attr(value: str | None) -> tuple[int, int] | None:
    if not value:
        return None
    m = re.fullmatch(r"i\d+\s+(-?\d+)\s*,\s*(-?\d+)", value.strip())
    if not m:
        return None
    return int(m.group(1)), int(m.group(2))


def _range_contains(llvm_range: tuple[int, int], source_range: tuple[int, int]) -> bool:
    """Return True iff non-wrapping LLVM [l_lo, l_hi) covers source [s_lo, s_hi)."""
    l_lo, l_hi = llvm_range
    s_lo, s_hi = source_range
    if l_lo >= l_hi or s_lo >= s_hi:
        return False
    return l_lo <= s_lo and s_hi <= l_hi


@dataclass(frozen=True)
class _PtrOrigin:
    role: str  # "struct_ptr" | "buffer_data" | "stack_slot" | "unknown"
    base_name: str
    offset_bytes: int | None
    guaranteed_align: int
    field_name: str | None = None
    struct_name: str | None = None
    alloc_size: int | None = None
    points_to_role: str | None = None


def _check_extraction_receipt(
    receipt: dict[str, Any],
    spec: SourceFunctionSpec,
    module: LlvmModule,
    obligations: list[ObligationRecord],
    violations: list[str],
) -> None:
    if not isinstance(receipt, dict):
        violations.append("extraction receipt must be a dictionary")
        obligations.append(ObligationRecord("profile", "violated", "receipt", "malformed extraction receipt"))
        return

    expected_fp = receipt.get("receipt_fingerprint")
    payload = {k: v for k, v in receipt.items() if k != "receipt_fingerprint"}
    actual_fp = _canonical_sha256(payload)
    if expected_fp != actual_fp:
        msg = "extraction receipt fingerprint mismatch (receipt mutated)"
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))
        return

    if receipt.get("language") != spec.language:
        msg = f"receipt language {receipt.get('language')!r} != spec language {spec.language!r}"
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))

    if receipt.get("profile_id") != spec.profile.profile_id:
        msg = (
            f"profile mismatch: receipt profile {receipt.get('profile_id')!r} "
            f"!= expected profile {spec.profile.profile_id!r}"
        )
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))

    if receipt.get("opt_level") != spec.profile.opt_level:
        msg = (
            f"opt_level mismatch: receipt opt_level={receipt.get('opt_level')!r} "
            f"!= expected opt_level={spec.profile.opt_level!r}"
        )
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))

    if receipt.get("overflow_checks") != spec.profile.overflow_checks:
        msg = (
            f"overflow_checks mismatch: receipt overflow_checks={receipt.get('overflow_checks')!r} "
            f"!= expected {spec.profile.overflow_checks!r}"
        )
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))

    compiler = receipt.get("compiler")
    if not isinstance(compiler, dict) or compiler.get("name") != spec.profile.compiler_name:
        msg = (
            f"compiler mismatch: receipt compiler={compiler.get('name') if isinstance(compiler, dict) else compiler!r} "
            f"!= expected {spec.profile.compiler_name!r}"
        )
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))

    command = receipt.get("command")
    src_path = receipt.get("source_path")
    out_path = receipt.get("llvm_ir_path")
    if (
        not isinstance(command, list)
        or not isinstance(src_path, str)
        or not src_path
        or src_path.startswith("-")
        or not isinstance(out_path, str)
        or not out_path
        or out_path.startswith("-")
    ):
        msg = "receipt missing valid command, source_path, or llvm_ir_path"
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))
    else:
        expected_cmd = [spec.profile.compiler_name, *spec.profile.flags, src_path, "-o", out_path]
        if command != expected_cmd:
            msg = f"receipt command {command!r} does not match exact profile command {expected_cmd!r}"
            violations.append(msg)
            obligations.append(ObligationRecord("profile", "violated", "receipt", msg))

    if receipt.get("llvm_ir_sha256") != module.raw_sha256:
        msg = "LLVM IR SHA-256 differs from extraction receipt digest"
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))

    if receipt.get("target_triple") != module.target_triple:
        msg = "receipt target_triple differs from parsed LLVM module target_triple"
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))

    if receipt.get("target_datalayout") != module.target_datalayout:
        msg = "receipt target_datalayout differs from parsed LLVM module target_datalayout"
        violations.append(msg)
        obligations.append(ObligationRecord("profile", "violated", "receipt", msg))

    if not violations:
        obligations.append(
            ObligationRecord(
                "profile",
                "discharged",
                "receipt",
                f"bound profile={spec.profile.profile_id} opt_level={spec.profile.opt_level} "
                f"compiler={spec.profile.compiler_name} sha256={module.raw_sha256[:12]}",
                justified_by="exact extraction receipt fingerprint, compiler flags, and module digest match",
            )
        )


def _match_arith_rule(
    rules: tuple[ArithmeticRule, ...], op: str, width: int
) -> ArithmeticRule | None:
    for r in rules:
        if r.op == op and r.width_bits == width:
            return r
    return None


def _match_gep_rule(rules: tuple[GepRule, ...], role: str) -> GepRule | None:
    for r in rules:
        if r.base_role == role:
            return r
    return None


def _is_valid_rust_terminate_landingpad(bb: LlvmBasicBlock, spec: SourceFunctionSpec) -> bool:
    """Only accept Rust's unreachable `landingpad filter [0 x ptr] zeroinitializer -> panic_cannot_unwind -> unreachable`."""
    if spec.language != "rust" or len(bb.instructions) != 3:
        return False
    i0, i1, i2 = bb.instructions
    if i0.opcode != "landingpad":
        return False
    raw_lp = i0.operands.get("raw", "")
    if "filter [0 x ptr] zeroinitializer" not in raw_lp:
        return False
    if i1.opcode != "call":
        return False
    callee = i1.operands.get("callee", "")
    if not RUST_PANIC_SYMBOL_RE.match(callee) or "panic_cannot_unwind" not in callee:
        return False
    return i2.opcode == "unreachable"


def _scan_static_undef_poison(inst: LlvmInstruction) -> str | None:
    """Statically detect `undef` or `poison` tokens anywhere in an instruction (even untaken blocks)."""
    def check_val(v: Any) -> str | None:
        if isinstance(v, str):
            for tok in re.findall(r"\b(?:undef|poison)\b", v):
                return tok
        elif isinstance(v, list):
            for item in v:
                found = check_val(item)
                if found:
                    return found
        elif isinstance(v, dict):
            for item in v.values():
                found = check_val(item)
                if found:
                    return found
        return None
    return check_val(inst.operands)


def _check_return_attrs(
    fn: LlvmFunction,
    spec: SourceFunctionSpec,
    obligations: list[ObligationRecord],
    violations: list[str],
) -> None:
    for attr in fn.return_attrs:
        loc = f"{fn.name}.ret"
        if attr.name in _BENIGN_RETURN_ATTRS:
            continue
        if attr.name == "noundef":
            if not spec.return_noundef:
                msg = "unjustified return `noundef` attribute"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", loc, msg))
        elif attr.name == "nopoison":
            if not spec.return_nopoison:
                msg = "unjustified return `nopoison` attribute"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", loc, msg))
        elif attr.name == "nonnull":
            if not spec.return_nonnull:
                msg = "unjustified return `nonnull` attribute"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", loc, msg))
        elif attr.name == "noalias":
            if not spec.return_noalias:
                msg = "unjustified return `noalias` attribute"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", loc, msg))
        elif attr.name == "align":
            val = int(attr.value) if (attr.value and attr.value.isdigit()) else 0
            if spec.return_align is None or not alignment_divides(spec.return_align, val):
                msg = f"unjustified return `align {val}` (source guarantees {spec.return_align})"
                violations.append(msg)
                obligations.append(ObligationRecord("alignment", "violated", loc, msg))
        elif attr.name in {"dereferenceable", "dereferenceable_or_null"}:
            val = int(attr.value) if (attr.value and attr.value.isdigit()) else 0
            if spec.return_dereferenceable is None or val > spec.return_dereferenceable:
                msg = f"unjustified return `{attr.name}({val})` (source guarantees {spec.return_dereferenceable})"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", loc, msg))
        elif attr.name == "range":
            parsed = _parse_range_attr(attr.value)
            if parsed is None or spec.return_range is None or not _range_contains(parsed, spec.return_range):
                msg = (
                    f"unjustified return `range({attr.value})`: source return range is {spec.return_range}"
                )
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", loc, msg))
            else:
                obligations.append(
                    ObligationRecord(
                        "abi",
                        "discharged",
                        loc,
                        f"return range({attr.value}) covers source range {spec.return_range}",
                        justified_by="proven source return range",
                    )
                )
        else:
            msg = f"unjustified return UB/ABI attribute `{attr.name}`"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", loc, msg))


def _check_param_attrs(
    llvm_p: Any,
    spec_p: Any,
    observed_alignments: list[tuple[str, int, int]],
    obligations: list[ObligationRecord],
    violations: list[str],
) -> None:
    for attr in llvm_p.attrs:
        if attr.name in _BENIGN_PARAM_ATTRS:
            continue
        if attr.name == "align":
            p_align = int(attr.value) if (attr.value and attr.value.isdigit()) else 0
            guar = spec_p.guaranteed_align or 0
            observed_alignments.append((llvm_p.name, guar, p_align))
            if spec_p.guaranteed_align is None or not alignment_divides(spec_p.guaranteed_align, p_align):
                msg = (
                    f"unjustified parameter align {p_align} on {llvm_p.name}: "
                    f"source guarantees align {spec_p.guaranteed_align}"
                )
                violations.append(msg)
                obligations.append(ObligationRecord("alignment", "violated", llvm_p.name, msg))
            else:
                obligations.append(
                    ObligationRecord(
                        "alignment",
                        "discharged",
                        llvm_p.name,
                        f"param align {p_align} divides guaranteed align {spec_p.guaranteed_align}",
                        justified_by=f"source contract guarantees align >= {spec_p.guaranteed_align}",
                    )
                )
        elif attr.name == "nonnull":
            if not spec_p.nonnull:
                msg = f"unjustified `nonnull` attribute on parameter {llvm_p.name}"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))
        elif attr.name == "noalias":
            if not spec_p.noalias:
                msg = f"unjustified `noalias` attribute on parameter {llvm_p.name} (not guaranteed exclusive by source)"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))
        elif attr.name in {"dereferenceable", "dereferenceable_or_null"}:
            deref = int(attr.value) if (attr.value and attr.value.isdigit()) else 0
            if spec_p.dereferenceable_bytes is None or deref > spec_p.dereferenceable_bytes:
                msg = (
                    f"unjustified `{attr.name}({deref})` on {llvm_p.name}: "
                    f"source guarantees {spec_p.dereferenceable_bytes}"
                )
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))
        elif attr.name == "noundef":
            if not spec_p.noundef:
                msg = f"unjustified `noundef` attribute on parameter {llvm_p.name}"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))
        elif attr.name == "nopoison":
            if not spec_p.nopoison:
                msg = f"unjustified `nopoison` attribute on parameter {llvm_p.name}"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))
        elif attr.name == "readonly":
            if not spec_p.readonly:
                msg = f"inconsistent `readonly` attribute on mutable parameter {llvm_p.name}"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))
        elif attr.name == "writable":
            if not (spec_p.noalias and not spec_p.readonly):
                msg = f"unjustified `writable` attribute on parameter {llvm_p.name}"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))
        elif attr.name == "range":
            parsed = _parse_range_attr(attr.value)
            if parsed is None or spec_p.value_range is None or not _range_contains(parsed, spec_p.value_range):
                msg = f"unjustified parameter `range({attr.value})` on {llvm_p.name}"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))
        else:
            # Fail closed on dead_on_return, dead_on_unwind, initializes, writeonly, byval, sret, etc.
            msg = f"unjustified parameter UB/ABI attribute `{attr.name}` on {llvm_p.name}"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))


def _check_instruction_metadata(
    inst: LlvmInstruction,
    loc: str,
    spec: SourceFunctionSpec,
    obligations: list[ObligationRecord],
    violations: list[str],
) -> None:
    for kind, _ in inst.metadata:
        if kind in {"!dbg", "!guid", "!prof"}:
            continue
        if kind == "!tbaa":
            if spec.language != "cpp":
                msg = f"unjustified `!tbaa` aliasing metadata on non-C++ instruction at {loc}"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", loc, msg))
            continue
        if kind == "!noundef":
            if not (inst.opcode == "load" and spec.loads_guaranteed_noundef):
                msg = f"unjustified `!noundef` metadata at {loc}"
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", loc, msg))
            continue
        if kind in _FORBIDDEN_UB_METADATA:
            msg = f"unjustified UB/aliasing metadata `{kind}` at {loc}"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", loc, msg))
        else:
            msg = f"unmodeled instruction metadata `{kind}` at {loc}"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", loc, msg))


# ---------------------------------------------------------------------------
# Path-Complete Symbolic Behavioral Verification
# ---------------------------------------------------------------------------

@dataclass
class _SymbolicVerificationSummary:
    paths_explored: int = 0
    extracted_sexpr_antt: str | None = None
    source_sexpr_antt: str | None = None
    extracted_cmp_pred: str | None = None
    extracted_oob_sentinel: int | None = None
    extracted_inc_op: str | None = None
    observed_field_roles: dict[str, int] = field(default_factory=dict)
    per_site_forbidden_flag: bool = False


def _check_per_site_effects(
    paths: list[SymPath],
    spec: SourceFunctionSpec,
    obligations: list[ObligationRecord],
    violations: list[str],
    summary: _SymbolicVerificationSummary,
) -> None:
    """Verify execution-site guards for EVERY dynamic GEP inbounds, byte load/store, and poison flag."""
    exact_slice_guard = SymICmp("ult", 64, SymParam(2, "idx", 64), SymParam(1, "len", 64))
    exact_buf_guard = SymICmp("ult", 64, SymFieldLoad("param:0", 8, 64), SymFieldLoad("param:0", 16, 64))
    expected_len = SymFieldLoad("param:0", 8, 64)
    expected_one = SymConst(1, 64)

    for p in paths:
        for eff in p.effects:
            if eff.kind in {"gep_inbounds", "byte_load", "byte_store"}:
                if spec.behavior_kind == "slice_lookup":
                    if exact_slice_guard not in eff.path_conds:
                        msg = (
                            f"speculative/unguarded {eff.kind} at {eff.location}: "
                            "not dominated by bounds check `idx < len`"
                        )
                        violations.append(msg)
                        obligations.append(ObligationRecord("gep", "violated", eff.location, msg))
                    elif not sym_expr_structurally_equiv(eff.expr, SymParam(2, "idx", 64)):
                        msg = f"{eff.kind} offset {eff.expr} at {eff.location} does not match idx"
                        violations.append(msg)
                        obligations.append(ObligationRecord("gep", "violated", eff.location, msg))
                elif spec.behavior_kind == "buffer_append":
                    if exact_buf_guard not in eff.path_conds:
                        msg = (
                            f"speculative/unguarded {eff.kind} at {eff.location}: "
                            "not dominated by capacity check `len < cap`"
                        )
                        violations.append(msg)
                        obligations.append(ObligationRecord("gep", "violated", eff.location, msg))
                    elif not sym_expr_structurally_equiv(eff.expr, expected_len):
                        msg = f"{eff.kind} offset {eff.expr} at {eff.location} does not match ByteBuf.len"
                        violations.append(msg)
                        obligations.append(ObligationRecord("gep", "violated", eff.location, msg))
                else:
                    msg = f"unexpected {eff.kind} at {eff.location} for {spec.behavior_kind}"
                    violations.append(msg)
                    obligations.append(ObligationRecord("gep", "violated", eff.location, msg))

            elif eff.kind == "poison_arith":
                # Per-site justification of EVERY poison flag (nuw/nsw/exact/disjoint) under active path_conds!
                op = eff.target
                flags = eff.flags
                site_ok = False
                if spec.behavior_kind == "buffer_append":
                    if op == "add" and flags == ("nuw",) and isinstance(eff.expr, SymTuple) and len(eff.expr.elements) == 2:
                        l_op, r_op = eff.expr.elements
                        is_len_plus_1 = (
                            (sym_expr_structurally_equiv(l_op, expected_len) and r_op == expected_one)
                            or (sym_expr_structurally_equiv(r_op, expected_len) and l_op == expected_one)
                        )
                        if is_len_plus_1 and exact_buf_guard in eff.path_conds:
                            site_ok = True
                    elif op == "trunc" and flags == ("nuw",):
                        # Rust -O0 boolean return slot (`trunc nuw i8 %3 to i1`) where value is provably 0 or 1
                        if isinstance(eff.expr, SymConst) and eff.expr.value in {0, 1}:
                            site_ok = True
                if not site_ok:
                    summary.per_site_forbidden_flag = True
                    msg = (
                        f"unjustified per-site poison flag(s) {list(flags)} on `{op}` at {eff.location}: "
                        f"not discharged by active path conditions {eff.path_conds}"
                    )
                    violations.append(msg)
                    obligations.append(ObligationRecord("overflow", "violated", eff.location, msg))


def _verify_symbolic_behavior(
    module: LlvmModule,
    fn: LlvmFunction,
    spec: SourceFunctionSpec,
    obligations: list[ObligationRecord],
    violations: list[str],
    unsupported: list[str],
) -> _SymbolicVerificationSummary:
    summary = _SymbolicVerificationSummary()

    if spec.behavior_kind not in SUPPORTED_BEHAVIOR_KINDS:
        msg = f"unsupported behavior_kind {spec.behavior_kind!r}: cannot verify functional refinement"
        unsupported.append(msg)
        obligations.append(ObligationRecord("behavior", "unsupported", fn.name, msg))
        return summary

    try:
        paths = explore_symbolic_cfg(module, fn, spec)
    except SymbolicUnsupportedError as exc:
        msg = f"symbolic CFG exploration unsupported: {exc}"
        unsupported.append(msg)
        obligations.append(ObligationRecord("behavior", "unsupported", fn.name, msg))
        return summary
    except SymbolicViolationError as exc:
        msg = f"symbolic CFG exploration violated: {exc}"
        violations.append(msg)
        obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        return summary

    summary.paths_explored = len(paths)

    # Check per-site execution guards for EVERY dynamic GEP inbounds, byte load/store, and poison flag!
    _check_per_site_effects(paths, spec, obligations, violations, summary)

    # Reject ANY reachable panic or unreachable path on admitted inputs!
    for p in paths:
        if p.outcome in {"panic", "unreachable"}:
            msg = (
                f"admitted path reaches {p.outcome}"
                + (f" (@{p.panic_callee})" if p.panic_callee else "")
                + f" under path conditions {p.path_conds}"
            )
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))

    ret_paths = [p for p in paths if p.outcome == "return"]
    if not ret_paths:
        msg = "function has no reachable return paths"
        violations.append(msg)
        obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        return summary

    # 1. scalar_convert_add
    if spec.behavior_kind == "scalar_convert_add":
        expected_sym = SymCast("zext", 32, 64, SymBinOp("add", 32, SymParam(0, "a", 32), SymParam(1, "b", 32)))
        summary.source_sexpr_antt = sym_expr_to_antt(expected_sym)
        try:
            folded = combine_scalar_paths_to_sym(ret_paths, 64)
            summary.extracted_sexpr_antt = sym_expr_to_antt(folded)
        except (SymbolicUnsupportedError, SymbolicViolationError) as exc:
            msg = f"failed to extract scalar_convert_add symbolic expression: {exc}"
            unsupported.append(msg)
            obligations.append(ObligationRecord("behavior", "unsupported", fn.name, msg))
            return summary

        if any(p.writes for p in ret_paths):
            msg = "scalar_convert_add performs unexpected memory writes"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        elif not sym_expr_structurally_equiv(folded, expected_sym):
            msg = f"scalar_convert_add symbolic mismatch: LLVM computes {summary.extracted_sexpr_antt}, expected {summary.source_sexpr_antt}"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        else:
            obligations.append(
                ObligationRecord(
                    "behavior",
                    "discharged",
                    fn.name,
                    f"path-complete symbolic refinement verified across {len(ret_paths)} path(s): {summary.extracted_sexpr_antt}",
                    justified_by="acyclic symbolic CFG equivalence to source wrapping add + zext",
                )
            )
        return summary

    # 2. shared_scalar_unit (C++ #15 or Rust #197 validated shared schema unit!)
    if spec.behavior_kind == "shared_scalar_unit":
        if spec.source_unit is None:
            msg = "shared_scalar_unit requires spec.source_unit"
            unsupported.append(msg)
            obligations.append(ObligationRecord("behavior", "unsupported", fn.name, msg))
            return summary
        try:
            expected_sym = lower_shared_unit_body_to_sym(spec.source_unit)
            summary.source_sexpr_antt = sym_expr_to_antt(expected_sym)
            ret_bits = _bit_width(spec.return_type) or 64
            folded = combine_scalar_paths_to_sym(ret_paths, ret_bits)
            summary.extracted_sexpr_antt = sym_expr_to_antt(folded)
        except (SymbolicUnsupportedError, SymbolicViolationError) as exc:
            msg = f"shared_scalar_unit symbolic lowering/extraction unsupported: {exc}"
            unsupported.append(msg)
            obligations.append(ObligationRecord("behavior", "unsupported", fn.name, msg))
            return summary

        if any(p.writes for p in ret_paths):
            msg = "shared_scalar_unit performs unexpected memory writes"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        elif not sym_expr_structurally_equiv(folded, expected_sym):
            msg = (
                f"shared_scalar_unit symbolic mismatch: LLVM computes {summary.extracted_sexpr_antt}, "
                f"source MIR computes {summary.source_sexpr_antt}"
            )
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        else:
            obligations.append(
                ObligationRecord(
                    "behavior",
                    "discharged",
                    fn.name,
                    f"shared_scalar_unit path-complete symbolic match across {len(ret_paths)} path(s)",
                    justified_by="acyclic symbolic CFG equivalence to validated shared MIR body",
                )
            )
        return summary

    # 3. slice_lookup
    if spec.behavior_kind == "slice_lookup":
        if len(ret_paths) != 2:
            msg = f"slice_lookup expected exactly 2 symbolic return paths (in-bounds/OOB), found {len(ret_paths)}"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
            return summary
        if any(p.writes for p in ret_paths):
            msg = "slice_lookup must be read-only (found memory writes)"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
            return summary

        expected_load = SymCast("zext", 8, 32, SymByteLoad("param:0", SymParam(2, "idx", 64)))
        in_bounds_path: SymPath | None = None
        oob_path: SymPath | None = None
        for p in ret_paths:
            if p.return_val is not None and sym_expr_structurally_equiv(p.return_val, expected_load):
                in_bounds_path = p
            elif isinstance(p.return_val, SymConst):
                oob_path = p

        if in_bounds_path is None or oob_path is None:
            msg = f"slice_lookup paths do not match (byte load + OOB sentinel): {[p.return_val for p in ret_paths]}"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
            return summary

        assert isinstance(oob_path.return_val, SymConst)
        summary.extracted_oob_sentinel = oob_path.return_val.value

        # Check the exact guard predicate on the in-bounds path (strictly single 64-bit guard!)
        if len(in_bounds_path.path_conds) != 1 or not isinstance(in_bounds_path.path_conds[0], SymICmp):
            msg = f"slice_lookup in-bounds path must have exact single bounds icmp, found {in_bounds_path.path_conds}"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
            return summary
        g = in_bounds_path.path_conds[0]
        if g.bits != 64:
            msg = f"slice_lookup bounds check width is i{g.bits}, expected i64"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        p_idx = SymParam(2, "idx", 64)
        p_len = SymParam(1, "len", 64)
        if g.lhs == p_idx and g.rhs == p_len:
            summary.extracted_cmp_pred = g.pred
        elif g.lhs == p_len and g.rhs == p_idx:
            flip = {"ult": "ugt", "ugt": "ult", "ule": "uge", "uge": "ule", "eq": "eq", "ne": "ne"}
            summary.extracted_cmp_pred = flip.get(g.pred, g.pred)
        else:
            summary.extracted_cmp_pred = g.pred

        if summary.extracted_cmp_pred != "ult":
            msg = f"slice_lookup bounds check predicate is {summary.extracted_cmp_pred!r}, expected 'ult' (idx < len)"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        if summary.extracted_oob_sentinel != 0xFFFFFFFF:
            msg = f"slice_lookup OOB sentinel is {summary.extracted_oob_sentinel}, expected 4294967295 (-1)"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        if not violations:
            obligations.append(
                ObligationRecord(
                    "behavior",
                    "discharged",
                    fn.name,
                    "path-complete symbolic slice_lookup verified (pred=ult, load=zext(ptr[idx]), oob=-1)",
                    justified_by="acyclic symbolic CFG equivalence on both in-bounds and OOB paths",
                )
            )
        return summary

    # 4. buffer_append
    if spec.behavior_kind == "buffer_append":
        if len(ret_paths) != 2:
            msg = f"buf_append expected exactly 2 symbolic return paths (append/full), found {len(ret_paths)}"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
            return summary

        append_path: SymPath | None = None
        full_path: SymPath | None = None
        for p in ret_paths:
            if isinstance(p.return_val, SymConst) and (p.return_val.value & 1) == 1:
                append_path = p
            elif isinstance(p.return_val, SymConst) and (p.return_val.value & 1) == 0:
                full_path = p
            elif p.return_val is not None and p.writes:
                # e.g. `ret i1 %_3` where `%_3` is the branch condition (True on append_path!)
                if p.return_val in p.path_conds:
                    append_path = p
            elif p.return_val is not None and not p.writes:
                from .symbolic import sym_negate
                if sym_negate(p.return_val) in p.path_conds:
                    full_path = p

        if append_path is None or full_path is None:
            msg = "buf_append return paths do not partition cleanly into append (true) and full (false)"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
            return summary

        if full_path.writes:
            msg = "buf_append full/false path performs unexpected memory writes"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))

        # Inspect guard icmp on append_path (strictly single 64-bit guard!) to extract role-bound offsets & pred!
        if len(append_path.path_conds) != 1 or not isinstance(append_path.path_conds[0], SymICmp):
            msg = f"buf_append append path must have exact single capacity guard icmp, found {append_path.path_conds}"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
            return summary
        g = append_path.path_conds[0]
        summary.extracted_cmp_pred = g.pred
        if g.bits != 64:
            msg = f"buf_append capacity check width is i{g.bits}, expected i64"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        if isinstance(g.lhs, SymFieldLoad) and g.lhs.region == "param:0":
            if g.lhs.bits != 64:
                msg = f"buf_append len field load width is i{g.lhs.bits}, expected i64"
                violations.append(msg)
                obligations.append(ObligationRecord("layout", "violated", fn.name, msg))
            summary.observed_field_roles["len_read"] = g.lhs.offset
        if isinstance(g.rhs, SymFieldLoad) and g.rhs.region == "param:0":
            if g.rhs.bits != 64:
                msg = f"buf_append cap field load width is i{g.rhs.bits}, expected i64"
                violations.append(msg)
                obligations.append(ObligationRecord("layout", "violated", fn.name, msg))
            summary.observed_field_roles["cap_read"] = g.rhs.offset

        # Inspect writes on append_path (must be 1 i8 byte write to *ptr[len] and 1 i64 field write len' = len + 1)
        byte_writes = [w for w in append_path.writes if w.kind == "byte"]
        field_writes = [w for w in append_path.writes if w.kind == "field"]

        if len(byte_writes) != 1 or len(field_writes) != 1:
            msg = (
                f"buf_append append path expected 1 byte write + 1 field write, "
                f"found {len(byte_writes)} byte write(s) and {len(field_writes)} field write(s)"
            )
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
            return summary

        bw = byte_writes[0]
        fw = field_writes[0]
        if bw.bits != 8:
            msg = f"buf_append byte write width is i{bw.bits}, expected i8"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        if fw.bits != 64:
            msg = f"buf_append len field write width is i{fw.bits}, expected i64"
            violations.append(msg)
            obligations.append(ObligationRecord("layout", "violated", fn.name, msg))

        # Extract ptr_read offset from bw.region ("field_ptr:param:0@<off>")
        m_ptr_reg = re.fullmatch(r"field_ptr:param:0@(\d+)", bw.region)
        if m_ptr_reg:
            summary.observed_field_roles["ptr_read"] = int(m_ptr_reg.group(1))
        if isinstance(fw.offset, SymConst):
            summary.observed_field_roles["len_write"] = fw.offset.value

        # Extract increment opcode from fw.value
        if isinstance(fw.value, SymBinOp):
            summary.extracted_inc_op = fw.value.op
        else:
            summary.extracted_inc_op = "other"

        # Validate every role-bound offset, predicate, written byte, and increment semantics!
        if summary.observed_field_roles.get("ptr_read") != 0:
            msg = f"buf_append ptr field read offset is {summary.observed_field_roles.get('ptr_read')}, expected 0"
            violations.append(msg)
            obligations.append(ObligationRecord("layout", "violated", fn.name, msg))
        if summary.observed_field_roles.get("len_read") != 8:
            msg = f"buf_append len field read offset is {summary.observed_field_roles.get('len_read')}, expected 8"
            violations.append(msg)
            obligations.append(ObligationRecord("layout", "violated", fn.name, msg))
        if summary.observed_field_roles.get("cap_read") != 16:
            msg = f"buf_append cap field read offset is {summary.observed_field_roles.get('cap_read')}, expected 16"
            violations.append(msg)
            obligations.append(ObligationRecord("layout", "violated", fn.name, msg))
        if summary.observed_field_roles.get("len_write") != 8:
            msg = f"buf_append len field write offset is {summary.observed_field_roles.get('len_write')}, expected 8"
            violations.append(msg)
            obligations.append(ObligationRecord("layout", "violated", fn.name, msg))

        if summary.extracted_cmp_pred != "ult":
            msg = f"buf_append capacity check predicate is {summary.extracted_cmp_pred!r}, expected 'ult'"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))

        expected_len_sym = SymFieldLoad("param:0", 8, 64)
        expected_val_sym = SymParam(1, "val", 8)
        expected_inc_sym = SymBinOp("add", 64, expected_len_sym, SymConst(1, 64))

        if not sym_expr_structurally_equiv(bw.offset, expected_len_sym):
            msg = f"buf_append byte write offset {bw.offset} does not match ByteBuf.len"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        if not sym_expr_structurally_equiv(bw.value, expected_val_sym):
            msg = f"buf_append byte write value {bw.value} does not match val parameter"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))
        if not sym_expr_structurally_equiv(fw.value, expected_inc_sym):
            msg = f"buf_append updated len {fw.value} does not match len + 1"
            violations.append(msg)
            obligations.append(ObligationRecord("behavior", "violated", fn.name, msg))

        if not violations:
            obligations.append(
                ObligationRecord(
                    "behavior",
                    "discharged",
                    fn.name,
                    "path-complete symbolic buf_append verified (ptr@0, len@8, cap@16, pred=ult, len'=len+1)",
                    justified_by="acyclic symbolic CFG equivalence on both append and full paths",
                )
            )
        return summary

    return summary


# ---------------------------------------------------------------------------
# Main Entry Point: check_correspondence
# ---------------------------------------------------------------------------

def check_correspondence(
    source_spec: SourceFunctionSpec,
    llvm_module: LlvmModule,
    *,
    extraction_receipt: dict[str, Any] | None = None,
    dual_kernel_replay: str = "not-run",
) -> CorrespondenceResult:
    """Check path-complete, fail-closed MIR/source-to-LLVM-IR correspondence."""
    obligations: list[ObligationRecord] = []
    violations: list[str] = []
    unsupported: list[str] = []

    # 0. Module-level fail-closed checks (module asm, aliases, unsupported types, mutable globals)
    if llvm_module.module_asm:
        msg = f"module-level inline assembly is unsupported: {llvm_module.module_asm[0]}"
        unsupported.append(msg)
        obligations.append(ObligationRecord("intrinsic", "unsupported", "module", msg))
    if llvm_module.aliases:
        msg = f"LLVM global aliases/ifuncs are unsupported: {sorted(llvm_module.aliases)}"
        unsupported.append(msg)
        obligations.append(ObligationRecord("layout", "unsupported", "module", msg))
    if llvm_module.unsupported_module_items:
        msg = f"unsupported LLVM module type/item(s): {list(llvm_module.unsupported_module_items)}"
        unsupported.append(msg)
        obligations.append(ObligationRecord("layout", "unsupported", "module", msg))
    for gname, ginfo in sorted(llvm_module.globals.items()):
        if not (source_spec.language == "rust" and ginfo.get("is_private_const")):
            msg = f"unsupported module global @{gname}"
            unsupported.append(msg)
            obligations.append(ObligationRecord("layout", "unsupported", f"@{gname}", msg))

    # 1. Extraction receipt & profile binding check
    if extraction_receipt is not None:
        _check_extraction_receipt(extraction_receipt, source_spec, llvm_module, obligations, violations)

    # 2. Target triple & datalayout check
    if llvm_module.target_triple != source_spec.profile.expected_triple:
        msg = (
            f"target triple mismatch: LLVM has {llvm_module.target_triple!r}, "
            f"expected {source_spec.profile.expected_triple!r}"
        )
        violations.append(msg)
        obligations.append(ObligationRecord("datalayout", "violated", "module", msg))
    else:
        obligations.append(
            ObligationRecord(
                "datalayout",
                "discharged",
                "module.triple",
                f"target triple matches {llvm_module.target_triple!r}",
                justified_by="exact target triple binding",
            )
        )

    if llvm_module.target_datalayout != source_spec.profile.expected_datalayout or llvm_module.datalayout is None:
        msg = (
            f"target datalayout mismatch: LLVM has {llvm_module.target_datalayout!r}, "
            f"expected {source_spec.profile.expected_datalayout!r}"
        )
        violations.append(msg)
        obligations.append(ObligationRecord("datalayout", "violated", "module", msg))
    else:
        dl = llvm_module.datalayout
        if dl.pointer_width_bits != source_spec.pointer_width_bits or dl.pointer_align_bytes != source_spec.pointer_align_bytes:
            msg = (
                f"pointer layout mismatch: LLVM ({dl.pointer_width_bits}b, align {dl.pointer_align_bytes}) "
                f"!= source ({source_spec.pointer_width_bits}b, align {source_spec.pointer_align_bytes})"
            )
            violations.append(msg)
            obligations.append(ObligationRecord("datalayout", "violated", "module.pointer", msg))
        else:
            obligations.append(
                ObligationRecord(
                    "datalayout",
                    "discharged",
                    "module.datalayout",
                    f"datalayout endian={dl.endianness} ptr={dl.pointer_width_bits}b align={dl.pointer_align_bytes}",
                    justified_by="exact target datalayout binding",
                )
            )

    # 3. Struct & enum discriminant layout checks
    if llvm_module.datalayout is not None:
        for sspec in source_spec.struct_layouts:
            for llvm_ty_name in sspec.llvm_type_names:
                if llvm_ty_name in llvm_module.named_types:
                    try:
                        layout = compute_type_layout(
                            llvm_module.named_types[llvm_ty_name],
                            llvm_module.datalayout,
                            llvm_module.named_types,
                        )
                    except DataLayoutError as exc:
                        msg = f"unsupported layout for {llvm_ty_name}: {exc}"
                        unsupported.append(msg)
                        obligations.append(ObligationRecord("layout", "unsupported", llvm_ty_name, msg))
                        continue
                    expected_offsets = tuple(f.offset_bytes for f in sspec.fields)
                    if (
                        layout.size_bytes != sspec.size_bytes
                        or layout.abi_align_bytes != sspec.align_bytes
                        or layout.field_offsets != expected_offsets
                    ):
                        msg = (
                            f"struct {llvm_ty_name} layout mismatch: LLVM (size={layout.size_bytes}, "
                            f"align={layout.abi_align_bytes}, offsets={layout.field_offsets}) != "
                            f"source (size={sspec.size_bytes}, align={sspec.align_bytes}, offsets={expected_offsets})"
                        )
                        violations.append(msg)
                        obligations.append(ObligationRecord("layout", "violated", llvm_ty_name, msg))
                    else:
                        obligations.append(
                            ObligationRecord(
                                "layout",
                                "discharged",
                                llvm_ty_name,
                                f"size={layout.size_bytes} align={layout.abi_align_bytes} offsets={list(layout.field_offsets)}",
                                justified_by="LLVM DataLayout struct computation matches source layout",
                            )
                        )
                    if sspec.discriminant is not None:
                        disc = sspec.discriminant
                        resolved_struct = llvm_module.named_types[llvm_ty_name]
                        if disc.tag_offset_bytes not in layout.field_offsets:
                            msg = (
                                f"enum {llvm_ty_name} missing discriminant tag at offset {disc.tag_offset_bytes} "
                                f"(offsets={layout.field_offsets})"
                            )
                            violations.append(msg)
                            obligations.append(ObligationRecord("layout", "violated", llvm_ty_name, msg))
                        else:
                            tag_idx = layout.field_offsets.index(disc.tag_offset_bytes)
                            tag_ty = resolved_struct.fields[tag_idx]
                            if tag_ty.kind != "int" or tag_ty.bits != disc.tag_bits:
                                msg = (
                                    f"enum {llvm_ty_name} discriminant tag type {tag_ty.format()!r} != "
                                    f"expected i{disc.tag_bits}"
                                )
                                violations.append(msg)
                                obligations.append(ObligationRecord("layout", "violated", llvm_ty_name, msg))
                            else:
                                obligations.append(
                                    ObligationRecord(
                                        "layout",
                                        "discharged",
                                        f"{llvm_ty_name}.discriminant",
                                        f"tag i{disc.tag_bits} at offset {disc.tag_offset_bytes} "
                                        f"valid_tags={list(disc.valid_tags)}",
                                        justified_by="LLVM enum struct discriminant layout matches source spec",
                                    )
                                )

    # 4. Function presence, variadic, unsupported types, calling convention, signature, attributes
    fn = llvm_module.functions.get(source_spec.function_name)
    if fn is None:
        msg = f"function @{source_spec.function_name} not defined in LLVM module"
        violations.append(msg)
        obligations.append(ObligationRecord("abi", "violated", source_spec.function_name, msg))
        return _finalize(
            source_spec, llvm_module, obligations, violations, unsupported,
            inlining={"inlined_callees": [], "split_fragments": []},
            extracted_facts=None, boundary_checks=[], dual_kernel_replay=dual_kernel_replay,
        )

    if fn.is_variadic:
        msg = f"variadic function @{fn.name}(...) is unsupported"
        unsupported.append(msg)
        obligations.append(ObligationRecord("abi", "unsupported", fn.name, msg))

    if fn.unsupported_types:
        msg = f"function @{fn.name} uses unsupported LLVM type(s): {list(fn.unsupported_types)}"
        unsupported.append(msg)
        obligations.append(ObligationRecord("abi", "unsupported", fn.name, msg))

    if fn.calling_conv != source_spec.calling_conv:
        msg = f"calling convention mismatch: LLVM has {fn.calling_conv!r}, expected {source_spec.calling_conv!r}"
        violations.append(msg)
        obligations.append(ObligationRecord("abi", "violated", fn.name, msg))

    if fn.return_type.format() != source_spec.return_type and not fn.unsupported_types:
        msg = f"return type mismatch: LLVM has {fn.return_type.format()!r}, expected {source_spec.return_type!r}"
        violations.append(msg)
        obligations.append(ObligationRecord("abi", "violated", fn.name, msg))

    _check_return_attrs(fn, source_spec, obligations, violations)

    if len(fn.params) != len(source_spec.parameters):
        msg = f"parameter count mismatch: LLVM has {len(fn.params)}, expected {len(source_spec.parameters)}"
        violations.append(msg)
        obligations.append(ObligationRecord("abi", "violated", fn.name, msg))
        return _finalize(
            source_spec, llvm_module, obligations, violations, unsupported,
            inlining={"inlined_callees": llvm_module.inlined_callees(fn.name), "split_fragments": llvm_module.split_fragments(fn.name)},
            extracted_facts=None, boundary_checks=[], dual_kernel_replay=dual_kernel_replay,
        )

    observed_param_attrs: list[tuple[str, tuple[str, ...]]] = []
    observed_alignments: list[tuple[str, int, int]] = []
    ptr_origins: dict[str, _PtrOrigin] = {}

    for idx, (llvm_p, spec_p) in enumerate(zip(fn.params, source_spec.parameters)):
        observed_param_attrs.append(
            (llvm_p.name, tuple(f"{a.name}({a.value})" if a.value else a.name for a in llvm_p.attrs))
        )
        if llvm_p.ty.format() != spec_p.llvm_type and not fn.unsupported_types:
            msg = f"param {idx} ({llvm_p.name}) type {llvm_p.ty.format()!r} != expected {spec_p.llvm_type!r}"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))

        _check_param_attrs(llvm_p, spec_p, observed_alignments, obligations, violations)

        if llvm_p.ty.kind == "ptr":
            role = "struct_ptr" if spec_p.points_to_struct else "buffer_data"
            ptr_origins[llvm_p.name] = _PtrOrigin(
                role=role,
                base_name=llvm_p.name,
                offset_bytes=0,
                guaranteed_align=spec_p.guaranteed_align or 1,
                struct_name=spec_p.points_to_struct,
                alloc_size=spec_p.dereferenceable_bytes,
            )

    # 5. Track inlined callees & split function fragments
    inlined = llvm_module.inlined_callees(fn.name)
    splits = llvm_module.split_fragments(fn.name)
    for rec in inlined:
        if rec["callee"] not in source_spec.allowed_inlined_callees:
            msg = f"untracked inlined callee {rec['callee']!r} at {rec['debug_ref']} (line {rec['line']})"
            unsupported.append(msg)
            obligations.append(ObligationRecord("inlining", "unsupported", rec["debug_ref"], msg))
    for frag in splits:
        if frag not in source_spec.allowed_split_fragments:
            msg = f"untracked split/outlined function fragment @{frag}"
            unsupported.append(msg)
            obligations.append(ObligationRecord("inlining", "unsupported", frag, msg))

    # 6. Instruction-by-instruction static audit across ALL basic blocks (including untaken branches!)
    dl = llvm_module.datalayout
    observed_field_offsets: set[int] = set()
    observed_add_flags: set[str] = set()
    observed_arith_flags: list[tuple[str, str, int, tuple[str, ...]]] = []
    observed_gep_flags: set[str] = set()
    has_forbidden_flag = False
    stack_slot_stored_origin: dict[str, _PtrOrigin] = {}
    stack_struct_field_origin: dict[tuple[str, int], _PtrOrigin] = {}

    for bb in fn.blocks:
        for inst in bb.instructions:
            loc = f"{fn.name}:{bb.label}:{inst.dest or inst.opcode}"

            # 6a. Statically reject undef/poison operands anywhere in the function!
            bad_tok = _scan_static_undef_poison(inst)
            if bad_tok is not None:
                msg = f"static `{bad_tok}` operand forbidden at {loc}: {inst.raw}"
                violations.append(msg)
                obligations.append(ObligationRecord("overflow", "violated", loc, msg))

            # 6b. Check instruction-level UB/aliasing metadata
            _check_instruction_metadata(inst, loc, source_spec, obligations, violations)

            if inst.opcode not in SUPPORTED_OPCODES:
                msg = f"unsupported LLVM instruction opcode {inst.opcode!r}: {inst.raw}"
                unsupported.append(msg)
                obligations.append(ObligationRecord("intrinsic", "unsupported", loc, msg))
                continue

            # 6c. Strict landingpad validation
            if inst.opcode == "landingpad":
                if not _is_valid_rust_terminate_landingpad(bb, source_spec):
                    msg = f"unsupported landingpad block {bb.label!r}: only unreachable Rust panic_cannot_unwind filter is permitted"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("call", "unsupported", loc, msg))
                continue

            # 6d. Check icmp samesign and zext nneg poison flags
            if inst.opcode == "icmp" and "samesign" in inst.flags:
                has_forbidden_flag = True
                msg = f"unjustified `icmp samesign` poison flag at {loc}"
                violations.append(msg)
                obligations.append(ObligationRecord("overflow", "violated", loc, msg))
                continue

            if inst.opcode == "zext" and "nneg" in inst.flags:
                has_forbidden_flag = True
                msg = f"unjustified `zext nneg` poison flag at {loc}"
                violations.append(msg)
                obligations.append(ObligationRecord("overflow", "violated", loc, msg))
                continue

            # 6e. Validate bitcast (restricted strictly to matching int width or matching ptr address_space)
            if inst.opcode == "bitcast" and dl is not None:
                try:
                    src_ty = parse_llvm_type(inst.operands["src_type"])
                    dst_ty = parse_llvm_type(inst.operands["dst_type"])
                except DataLayoutError as exc:
                    msg = f"unsupported bitcast type at {loc}: {exc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("layout", "unsupported", loc, msg))
                    continue
                valid_bitcast = (
                    src_ty.kind in {"int", "ptr"}
                    and src_ty.kind == dst_ty.kind
                    and (
                        (src_ty.kind == "int" and src_ty.bits == dst_ty.bits)
                        or (src_ty.kind == "ptr" and src_ty.address_space == dst_ty.address_space)
                    )
                )
                if not valid_bitcast:
                    msg = f"invalid bitcast from {src_ty.format()!r} to {dst_ty.format()!r} at {loc}"
                    violations.append(msg)
                    obligations.append(ObligationRecord("layout", "violated", loc, msg))
                    continue
                src = inst.operands.get("value", "")
                if src in ptr_origins and dst_ty.kind == "ptr":
                    ptr_origins[inst.dest] = ptr_origins[src]
                continue

            if inst.opcode == "select":
                if inst.operands.get("type", "").strip() == "ptr":
                    o_t = ptr_origins.get(inst.operands.get("true_value", ""))
                    o_f = ptr_origins.get(inst.operands.get("false_value", ""))
                    if o_t is not None and o_f is not None:
                        ptr_origins[inst.dest] = _PtrOrigin(
                            role=o_t.role if o_t.role == o_f.role else "unknown",
                            base_name=o_t.base_name,
                            offset_bytes=o_t.offset_bytes if o_t.offset_bytes == o_f.offset_bytes else None,
                            guaranteed_align=min(o_t.guaranteed_align, o_f.guaranteed_align),
                            struct_name=o_t.struct_name if o_t.struct_name == o_f.struct_name else None,
                        )
                continue

            if inst.opcode == "phi":
                if inst.operands.get("type", "").strip() == "ptr":
                    inc_origins = [ptr_origins.get(inc["value"]) for inc in inst.operands.get("incoming", [])]
                    if inc_origins and all(o is not None for o in inc_origins):
                        first = inc_origins[0]
                        assert first is not None
                        ptr_origins[inst.dest] = _PtrOrigin(
                            role=first.role if all(o.role == first.role for o in inc_origins if o) else "unknown",
                            base_name=first.base_name,
                            offset_bytes=first.offset_bytes if all(o.offset_bytes == first.offset_bytes for o in inc_origins if o) else None,
                            guaranteed_align=min(o.guaranteed_align for o in inc_origins if o),
                            struct_name=first.struct_name if all(o.struct_name == first.struct_name for o in inc_origins if o) else None,
                        )
                continue

            # 6f. alloca (respecting element count!)
            if inst.opcode == "alloca" and dl is not None:
                try:
                    alloc_ty = parse_llvm_type(inst.operands["type"])
                    alloc_layout = compute_type_layout(alloc_ty, dl, llvm_module.named_types)
                except DataLayoutError as exc:
                    msg = f"unsupported alloca type at {loc}: {exc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("layout", "unsupported", loc, msg))
                    continue
                count_spec = inst.operands.get("count")
                elem_count = 1
                if count_spec is not None:
                    parts = count_spec.strip().split()
                    if len(parts) == 2 and re.fullmatch(r"\d+", parts[1]):
                        elem_count = int(parts[1])
                    else:
                        msg = f"dynamic alloca count ({count_spec!r}) is unsupported at {loc}"
                        unsupported.append(msg)
                        obligations.append(ObligationRecord("layout", "unsupported", loc, msg))
                        continue
                align = inst.operands["align"] or alloc_layout.abi_align_bytes
                s_spec = source_spec.struct_by_name(inst.operands["type"])
                ptr_origins[inst.dest] = _PtrOrigin(
                    role="stack_slot",
                    base_name=inst.dest,
                    offset_bytes=0,
                    guaranteed_align=align,
                    struct_name=s_spec.name if s_spec else None,
                    alloc_size=alloc_layout.size_bytes * elem_count,
                )

            # 6g. getelementptr
            elif inst.opcode == "getelementptr" and dl is not None:
                for f in inst.flags:
                    observed_gep_flags.add(f)
                base_ptr_name = inst.operands["ptr"]
                origin = ptr_origins.get(base_ptr_name)
                try:
                    base_ty = parse_llvm_type(inst.operands["base_type"])
                    idx_pairs = [(parse_llvm_type(x["type"]), x["value"]) for x in inst.operands["indices"]]
                    gep_res = compute_gep_offset(base_ty, idx_pairs, dl, llvm_module.named_types)
                except DataLayoutError as exc:
                    msg = f"unsupported GEP type/layout at {loc}: {exc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("gep", "unsupported", loc, msg))
                    continue

                if origin is None or origin.role == "unknown":
                    msg = f"GEP on pointer {base_ptr_name!r} with unknown provenance at {loc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("provenance", "unsupported", loc, msg))
                    continue

                gep_rule = _match_gep_rule(source_spec.gep_rules, origin.role)
                if gep_rule is None:
                    msg = f"GEP on role {origin.role!r} has no source correspondence rule at {loc}"
                    violations.append(msg)
                    obligations.append(ObligationRecord("gep", "violated", loc, msg))
                    continue

                if "inbounds" in inst.flags and not gep_rule.inbounds_justified_by:
                    msg = f"unjustified `inbounds` GEP flag on {origin.role} at {loc}"
                    violations.append(msg)
                    obligations.append(ObligationRecord("gep", "violated", loc, msg))
                if ("nuw" in inst.flags or "nusw" in inst.flags) and not gep_rule.nuw_justified_by:
                    msg = f"unjustified GEP wrap flag ({inst.flags}) on {origin.role} at {loc}"
                    violations.append(msg)
                    obligations.append(ObligationRecord("gep", "violated", loc, msg))

                if gep_res.is_constant:
                    total_off = (origin.offset_bytes or 0) + gep_res.const_offset_bytes
                    if origin.role == "struct_ptr":
                        observed_field_offsets.add(total_off)
                        if gep_rule.allowed_const_offsets and total_off not in gep_rule.allowed_const_offsets:
                            msg = (
                                f"struct GEP offset {total_off} not in allowed source field offsets "
                                f"{list(gep_rule.allowed_const_offsets)} at {loc}"
                            )
                            violations.append(msg)
                            obligations.append(ObligationRecord("layout", "violated", loc, msg))
                        s_spec = source_spec.struct_by_name(origin.struct_name or "")
                        field_spec = s_spec.field_by_offset(total_off) if s_spec else None
                        if s_spec is not None and field_spec is None:
                            msg = f"struct {s_spec.name} has no field at byte offset {total_off} ({loc})"
                            violations.append(msg)
                            obligations.append(ObligationRecord("layout", "violated", loc, msg))
                        else:
                            ptr_origins[inst.dest] = _PtrOrigin(
                                role="struct_ptr",
                                base_name=origin.base_name,
                                offset_bytes=total_off,
                                guaranteed_align=field_spec.align_bytes if field_spec else origin.guaranteed_align,
                                field_name=field_spec.name if field_spec else None,
                                struct_name=origin.struct_name,
                                alloc_size=origin.alloc_size,
                                points_to_role="buffer_data" if (field_spec and field_spec.llvm_type == "ptr") else None,
                            )
                            obligations.append(
                                ObligationRecord(
                                    "gep",
                                    "discharged",
                                    loc,
                                    f"struct field {s_spec.name if s_spec else '?'}.{field_spec.name if field_spec else '?'} at offset {total_off}",
                                    justified_by=gep_rule.inbounds_justified_by,
                                )
                            )
                    elif origin.role == "stack_slot":
                        if origin.alloc_size is not None and (total_off < 0 or total_off >= origin.alloc_size):
                            msg = f"stack slot GEP offset {total_off} outside alloca size {origin.alloc_size}"
                            violations.append(msg)
                            obligations.append(ObligationRecord("gep", "violated", loc, msg))
                        s_spec = source_spec.struct_by_name(origin.struct_name or "")
                        field_spec = s_spec.field_by_offset(total_off) if s_spec else None
                        ptr_origins[inst.dest] = _PtrOrigin(
                            role="stack_slot",
                            base_name=origin.base_name,
                            offset_bytes=total_off,
                            guaranteed_align=field_spec.align_bytes if field_spec else origin.guaranteed_align,
                            field_name=field_spec.name if field_spec else None,
                            struct_name=origin.struct_name,
                            alloc_size=origin.alloc_size,
                        )
                    elif origin.role == "buffer_data":
                        if total_off != 0:
                            msg = (
                                f"unjustified constant non-zero GEP offset {total_off} on buffer_data at {loc}"
                            )
                            violations.append(msg)
                            obligations.append(ObligationRecord("gep", "violated", loc, msg))
                        ptr_origins[inst.dest] = _PtrOrigin(
                            role="buffer_data",
                            base_name=origin.base_name,
                            offset_bytes=total_off,
                            guaranteed_align=gep_rule.element_stride_bytes,
                        )
                else:
                    if not gep_rule.allow_dynamic_index:
                        msg = f"unexpected dynamic GEP on role {origin.role!r} at {loc}"
                        violations.append(msg)
                        obligations.append(ObligationRecord("gep", "violated", loc, msg))
                    strides = {stride for _, _, stride in gep_res.dynamic_terms}
                    if strides != {gep_rule.element_stride_bytes}:
                        msg = (
                            f"dynamic GEP stride {sorted(strides)} != expected element stride "
                            f"{gep_rule.element_stride_bytes} at {loc}"
                        )
                        violations.append(msg)
                        obligations.append(ObligationRecord("layout", "violated", loc, msg))
                    else:
                        obligations.append(
                            ObligationRecord(
                                "gep",
                                "discharged",
                                loc,
                                f"dynamic {origin.role} GEP stride={gep_rule.element_stride_bytes} flags={list(inst.flags)}",
                                justified_by=gep_rule.inbounds_justified_by,
                            )
                        )
                    ptr_origins[inst.dest] = _PtrOrigin(
                        role="buffer_data",
                        base_name=origin.base_name,
                        offset_bytes=None,
                        guaranteed_align=gep_rule.element_stride_bytes,
                    )

            # 6h. store (reject volatile/atomic, fail closed if origin is None!)
            elif inst.opcode == "store" and dl is not None:
                if "volatile" in inst.flags or "atomic" in inst.flags:
                    msg = f"unsupported {inst.flags} store at {loc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("alignment", "unsupported", loc, msg))
                    continue
                ptr_name = inst.operands["ptr"]
                origin = ptr_origins.get(ptr_name)
                if origin is None:
                    msg = f"store through pointer {ptr_name!r} with unknown provenance at {loc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("provenance", "unsupported", loc, msg))
                    continue
                try:
                    val_ty = parse_llvm_type(inst.operands["value_type"])
                    val_layout = compute_type_layout(val_ty, dl, llvm_module.named_types)
                except DataLayoutError as exc:
                    msg = f"unsupported store type at {loc}: {exc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("layout", "unsupported", loc, msg))
                    continue
                req_align = inst.operands["align"] or val_layout.abi_align_bytes
                observed_alignments.append((loc, origin.guaranteed_align, req_align))
                if origin.role in {"struct_ptr", "stack_slot"}:
                    if (
                        origin.offset_bytes is None
                        or origin.alloc_size is None
                        or origin.offset_bytes < 0
                        or origin.offset_bytes + val_layout.size_bytes > origin.alloc_size
                    ):
                        msg = (
                            f"out-of-bounds store of {val_layout.size_bytes} bytes at {ptr_name} "
                            f"({origin.role} offset={origin.offset_bytes}, alloc_size={origin.alloc_size}) at {loc}"
                        )
                        violations.append(msg)
                        obligations.append(ObligationRecord("layout", "violated", loc, msg))
                if origin.role == "struct_ptr" and origin.struct_name:
                    s_spec = source_spec.struct_by_name(origin.struct_name)
                    if s_spec is not None and origin.offset_bytes is not None:
                        fspec = s_spec.field_by_offset(origin.offset_bytes)
                        if fspec is None or val_ty.format() != fspec.llvm_type:
                            msg = (
                                f"struct store type {val_ty.format()!r} at {s_spec.name}+{origin.offset_bytes} "
                                f"does not match declared field {fspec.llvm_type if fspec else None!r} at {loc}"
                            )
                            violations.append(msg)
                            obligations.append(ObligationRecord("layout", "violated", loc, msg))
                if not alignment_divides(origin.guaranteed_align, req_align):
                    msg = (
                        f"unjustified store align {req_align} on {ptr_name} ({origin.role}): "
                        f"source guarantees align {origin.guaranteed_align}"
                    )
                    violations.append(msg)
                    obligations.append(ObligationRecord("alignment", "violated", loc, msg))
                else:
                    obligations.append(
                        ObligationRecord(
                            "alignment",
                            "discharged",
                            loc,
                            f"store align {req_align} divides guaranteed align {origin.guaranteed_align}",
                            justified_by=f"{origin.role} alignment guarantee",
                        )
                    )
                val_name = inst.operands["value"]
                if val_ty.kind == "ptr" and val_name in ptr_origins and origin.role == "stack_slot":
                    if origin.offset_bytes in (None, 0):
                        stack_slot_stored_origin[origin.base_name] = ptr_origins[val_name]
                    if origin.offset_bytes is not None:
                        stack_struct_field_origin[(origin.base_name, origin.offset_bytes)] = ptr_origins[val_name]

            # 6i. load (reject volatile/atomic, fail closed if origin is None!)
            elif inst.opcode == "load" and dl is not None:
                if "volatile" in inst.flags or "atomic" in inst.flags:
                    msg = f"unsupported {inst.flags} load at {loc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("alignment", "unsupported", loc, msg))
                    continue
                ptr_name = inst.operands["ptr"]
                origin = ptr_origins.get(ptr_name)
                if origin is None:
                    msg = f"load through pointer {ptr_name!r} with unknown provenance at {loc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("provenance", "unsupported", loc, msg))
                    continue
                try:
                    load_ty = parse_llvm_type(inst.operands["type"])
                    load_layout = compute_type_layout(load_ty, dl, llvm_module.named_types)
                except DataLayoutError as exc:
                    msg = f"unsupported load type at {loc}: {exc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("layout", "unsupported", loc, msg))
                    continue
                req_align = inst.operands["align"] or load_layout.abi_align_bytes
                observed_alignments.append((loc, origin.guaranteed_align, req_align))
                if origin.role in {"struct_ptr", "stack_slot"}:
                    if (
                        origin.offset_bytes is None
                        or origin.alloc_size is None
                        or origin.offset_bytes < 0
                        or origin.offset_bytes + load_layout.size_bytes > origin.alloc_size
                    ):
                        msg = (
                            f"out-of-bounds load of {load_layout.size_bytes} bytes at {ptr_name} "
                            f"({origin.role} offset={origin.offset_bytes}, alloc_size={origin.alloc_size}) at {loc}"
                        )
                        violations.append(msg)
                        obligations.append(ObligationRecord("layout", "violated", loc, msg))
                matched_field_spec = None
                if origin.role == "struct_ptr" and origin.struct_name:
                    s_spec = source_spec.struct_by_name(origin.struct_name)
                    if s_spec is not None and origin.offset_bytes is not None:
                        matched_field_spec = s_spec.field_by_offset(origin.offset_bytes)
                        if matched_field_spec is None or load_ty.format() != matched_field_spec.llvm_type:
                            msg = (
                                f"struct load type {load_ty.format()!r} at {s_spec.name}+{origin.offset_bytes} "
                                f"does not match declared field {matched_field_spec.llvm_type if matched_field_spec else None!r} at {loc}"
                            )
                            violations.append(msg)
                            obligations.append(ObligationRecord("layout", "violated", loc, msg))
                if not alignment_divides(origin.guaranteed_align, req_align):
                    msg = (
                        f"unjustified load align {req_align} on {ptr_name} ({origin.role}): "
                        f"source guarantees align {origin.guaranteed_align}"
                    )
                    violations.append(msg)
                    obligations.append(ObligationRecord("alignment", "violated", loc, msg))
                else:
                    obligations.append(
                        ObligationRecord(
                            "alignment",
                            "discharged",
                            loc,
                            f"load align {req_align} divides guaranteed align {origin.guaranteed_align}",
                            justified_by=f"{origin.role} alignment guarantee",
                        )
                    )
                if load_ty.kind == "ptr":
                    if origin.role == "stack_slot":
                        key = (origin.base_name, origin.offset_bytes or 0)
                        if key in stack_struct_field_origin:
                            ptr_origins[inst.dest] = stack_struct_field_origin[key]
                        elif origin.base_name in stack_slot_stored_origin:
                            ptr_origins[inst.dest] = stack_slot_stored_origin[origin.base_name]
                    elif origin.role == "struct_ptr" and matched_field_spec is not None and matched_field_spec.llvm_type == "ptr":
                        if origin.offset_bytes == 0:
                            observed_field_offsets.add(0)
                        elem_align = 1
                        for p in source_spec.parameters:
                            if p.points_to_struct == origin.struct_name and p.element_align:
                                elem_align = p.element_align
                        ptr_origins[inst.dest] = _PtrOrigin(
                            role="buffer_data",
                            base_name=f"{origin.base_name}.ptr",
                            offset_bytes=0,
                            guaranteed_align=elem_align,
                        )

            # 6j. Overflow & poison flags on arithmetic / bitwise / trunc
            elif inst.opcode in {"add", "sub", "mul", "trunc", "or"}:
                poison_flags = tuple(f for f in inst.flags if f in {"nuw", "nsw", "exact", "disjoint"})
                width = _bit_width(
                    inst.operands["dst_type"] if inst.opcode == "trunc" else inst.operands["type"]
                )
                if inst.opcode == "add":
                    observed_add_flags.update(poison_flags)
                if poison_flags:
                    observed_arith_flags.append((loc, inst.opcode, width, poison_flags))
                    rule = _match_arith_rule(source_spec.arithmetic_rules, inst.opcode, width)
                    for flag in poison_flags:
                        allowed = False
                        reason = None
                        if rule is not None:
                            if flag == "nuw" and rule.overflow_mode == "checked-no-unsigned-wrap":
                                allowed = True
                                reason = rule.justified_by_precondition
                            elif flag == "nsw" and rule.overflow_mode == "checked-no-signed-wrap":
                                allowed = True
                                reason = rule.justified_by_precondition
                            elif flag == "exact" and rule.overflow_mode == "exact-div":
                                allowed = True
                                reason = rule.justified_by_precondition
                        if not allowed:
                            has_forbidden_flag = True
                            msg = (
                                f"unjustified poison/UB flag `{flag}` on `{inst.opcode} i{width}` at {loc}: "
                                f"source contract permits wrapping or lacks non-overflow precondition"
                            )
                            violations.append(msg)
                            obligations.append(ObligationRecord("overflow", "violated", loc, msg))
                        else:
                            obligations.append(
                                ObligationRecord(
                                    "overflow",
                                    "pending-kernel",
                                    loc,
                                    f"`{inst.opcode} {flag} i{width}` requires precondition discharge",
                                    justified_by=reason,
                                )
                            )

            # 6k. Calls, intrinsics, inline asm, operand bundles
            elif inst.opcode in {"call", "invoke"}:
                if inst.operands.get("is_inline_asm"):
                    msg = f"inline assembly is unsupported at {loc}: {inst.raw}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("intrinsic", "unsupported", loc, msg))
                    continue
                if inst.operands.get("has_operand_bundles"):
                    msg = f"call/invoke operand bundles are unsupported at {loc}: {inst.raw}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("call", "unsupported", loc, msg))
                    continue
                callee = inst.operands.get("callee", "")
                if inst.opcode == "invoke" and inst.operands.get("is_intrinsic"):
                    msg = f"invoke targeting LLVM intrinsic @{callee} is unsupported at {loc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("intrinsic", "unsupported", loc, msg))
                    continue
                if inst.operands.get("is_intrinsic"):
                    modeled = any(callee.startswith(p) for p in MODELED_INTRINSIC_PREFIXES)
                    permitted = any(callee.startswith(p) for p in source_spec.allowed_intrinsics)
                    if not (modeled and permitted):
                        msg = f"unsupported LLVM intrinsic @{callee} at {loc}"
                        unsupported.append(msg)
                        obligations.append(ObligationRecord("intrinsic", "unsupported", loc, msg))
                    else:
                        obligations.append(
                            ObligationRecord(
                                "intrinsic",
                                "discharged",
                                loc,
                                f"modeled LLVM intrinsic @{callee}",
                                justified_by="explicitly modeled intrinsic allowlist",
                            )
                        )
                elif source_spec.language == "rust" and RUST_PANIC_SYMBOL_RE.match(callee):
                    obligations.append(
                        ObligationRecord(
                            "call",
                            "discharged",
                            loc,
                            f"Rust core::panicking helper @{callee} (checked unreachable on admitted paths)",
                            justified_by="proven unreachable on all admitted symbolic paths",
                        )
                    )
                else:
                    msg = f"unsupported external or unmodeled call @{callee} at {loc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("call", "unsupported", loc, msg))

            # 6l. ptrtoint (only read-only null check; inttoptr is not in SUPPORTED_OPCODES)
            elif inst.opcode == "ptrtoint":
                obligations.append(
                    ObligationRecord(
                        "provenance",
                        "discharged",
                        loc,
                        f"read-only ptrtoint ({inst.dest}) for null-check guard (inttoptr forbidden)",
                        justified_by="no inttoptr provenance laundering in module",
                    )
                )

    # 7. Path-complete symbolic CFG verification (replaces finite-vector-only testing!)
    sym_summary = _SymbolicVerificationSummary()
    if not unsupported and llvm_module.datalayout is not None:
        sym_summary = _verify_symbolic_behavior(
            llvm_module, fn, source_spec, obligations, violations, unsupported
        )

    extracted = ExtractedLlvmFacts(
        function_name=fn.name,
        language=source_spec.language,
        profile_id=source_spec.profile.profile_id,
        opt_level=source_spec.profile.opt_level,
        pointer_width_bits=dl.pointer_width_bits if dl else 0,
        pointer_align_bytes=dl.pointer_align_bytes if dl else 0,
        observed_field_offsets=tuple(sorted(observed_field_offsets)),
        observed_field_roles=dict(sym_summary.observed_field_roles),
        observed_alignments=tuple(observed_alignments),
        observed_add_flags=tuple(sorted(observed_add_flags)),
        observed_arith_flags=tuple(observed_arith_flags),
        observed_gep_flags=tuple(sorted(observed_gep_flags)),
        observed_param_attrs=tuple(observed_param_attrs),
        extracted_sexpr_antt=sym_summary.extracted_sexpr_antt,
        source_sexpr_antt=sym_summary.source_sexpr_antt,
        extracted_cmp_pred=sym_summary.extracted_cmp_pred,
        extracted_oob_sentinel=sym_summary.extracted_oob_sentinel,
        extracted_inc_op=sym_summary.extracted_inc_op,
        extracted_has_forbidden_flag=(has_forbidden_flag or sym_summary.per_site_forbidden_flag),
        symbolic_paths_explored=sym_summary.paths_explored,
        llvm_function_digest=fn.canonical_digest(),
        llvm_module_raw_sha256=llvm_module.raw_sha256,
    )

    return _finalize(
        source_spec,
        llvm_module,
        obligations,
        violations,
        unsupported,
        inlining={"inlined_callees": inlined, "split_fragments": splits},
        extracted_facts=extracted,
        boundary_checks=[{"kind": "path-complete-symbolic-cfg", "paths_explored": sym_summary.paths_explored, "passed": not violations and not unsupported}],
        dual_kernel_replay=dual_kernel_replay,
    )


def _finalize(
    spec: SourceFunctionSpec,
    module: LlvmModule,
    obligations: list[ObligationRecord],
    violations: list[str],
    unsupported: list[str],
    *,
    inlining: dict[str, Any],
    extracted_facts: ExtractedLlvmFacts | None,
    boundary_checks: list[dict[str, Any]],
    dual_kernel_replay: str,
) -> CorrespondenceResult:
    if violations:
        llvm_refinement = "violated"
    elif unsupported:
        llvm_refinement = "unsupported"
    else:
        llvm_refinement = "proved"

    if spec.source_correspondence_status not in OUTCOMES:
        overall = "tool-error"
    elif llvm_refinement in {"violated", "unsupported", "tool-error"}:
        overall = llvm_refinement
    elif dual_kernel_replay == "tool-error":
        overall = "tool-error"
    elif spec.source_correspondence_status in {"violated", "unsupported", "tool-error"}:
        overall = spec.source_correspondence_status
    elif dual_kernel_replay == "proved":
        overall = "proved" if spec.source_correspondence_status == "proved" else "conditional"
    else:
        overall = "unproved"

    spec_fp = spec.fingerprint()
    corr_payload = {
        "function_name": spec.function_name,
        "target_id": spec.target_id,
        "language": spec.language,
        "profile_id": spec.profile.profile_id,
        "spec_fingerprint": spec_fp,
        "llvm_refinement": llvm_refinement,
        "llvm_module_raw_sha256": module.raw_sha256,
        "extracted_facts": extracted_facts.to_dict() if extracted_facts else None,
    }
    corr_fp = _canonical_sha256(corr_payload)

    ev_payload = {
        "function_name": spec.function_name,
        "target_id": spec.target_id,
        "language": spec.language,
        "profile_id": spec.profile.profile_id,
        "spec_fingerprint": spec_fp,
        "source_correspondence": spec.source_correspondence_status,
        "llvm_refinement": llvm_refinement,
        "dual_kernel_replay": dual_kernel_replay,
        "overall_outcome": overall,
        "violations": list(violations),
        "unsupported_constructs": list(unsupported),
        "llvm_module_raw_sha256": module.raw_sha256,
        "correspondence_fingerprint": corr_fp,
    }
    ev_fp = _canonical_sha256(ev_payload)

    return CorrespondenceResult(
        function_name=spec.function_name,
        target_id=spec.target_id,
        language=spec.language,
        profile_id=spec.profile.profile_id,
        spec_fingerprint=spec_fp,
        source_correspondence=spec.source_correspondence_status,
        llvm_refinement=llvm_refinement,
        dual_kernel_replay=dual_kernel_replay,
        overall_outcome=overall,
        obligations=tuple(obligations),
        violations=tuple(violations),
        unsupported_constructs=tuple(unsupported),
        inlining_and_splitting=inlining,
        extracted_facts=extracted_facts,
        boundary_checks=tuple(boundary_checks),
        trust_boundary=TRUST_BOUNDARY_ITEMS,
        correspondence_fingerprint=corr_fp,
        evidence_fingerprint=ev_fp,
    )
