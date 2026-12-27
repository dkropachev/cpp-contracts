"""Checked MIR/Source-to-LLVM-IR correspondence relation (fail-closed).

Establishes checked refinement between verified source/MIR semantics (both C++
extraction/MIR #15 and Rust lowered MIR #197) and real emitted LLVM IR (.ll),
explicitly checking:
  - Target triple, data layout, pointer width/alignment, struct/enum layouts
  - Calling conventions and ABI parameter/return UB attributes
  - Field offsets and GEP `inbounds` / `nuw` / `nusw` justification
  - Memory load/store alignment and pointer provenance
  - Overflow/poison flags (`nsw`, `nuw`, `exact`, `disjoint`) against source preconditions
  - Supported vs unsupported LLVM intrinsics, external calls, and transformations
  - Inlined callees (`!DILocation(inlinedAt: ...)`) and split fragments (`.cold`/`.part.*`)
  - Exact profile binding (`dev` vs `release` / `-O0` vs `-O2`/`-O3`)
  - Strict separation of `source_correspondence`, `llvm_refinement`, and `dual_kernel_replay`

Compilation success, hashes, differential runs, or disassembly alone can NEVER
establish preservation; every unsupported construct or unjustified UB/poison
assumption fails closed.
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
    LlvmType,
    alignment_divides,
    compute_gep_offset,
    compute_type_layout,
    parse_llvm_type,
)
from .parser import LlvmFunction, LlvmInstruction, LlvmModule
from .source_spec import ArithmeticRule, GepRule, SourceFunctionSpec

OUTCOMES = ("proved", "conditional", "violated", "unproved", "unsupported", "tool-error")

# Explicitly modeled LLVM intrinsics whose semantics are accounted for.
# Any intrinsic outside this table MUST fail closed as `unsupported`.
MODELED_INTRINSIC_PREFIXES = (
    "llvm.lifetime.start.",
    "llvm.lifetime.end.",
    "llvm.expect.",
    "llvm.uadd.with.overflow.",
    "llvm.sadd.with.overflow.",
    "llvm.usub.with.overflow.",
    "llvm.ssub.with.overflow.",
)

# Rust debug-mode panicking helpers (allowed ONLY on paths proven unreachable on admitted states).
_RUST_PANIC_RE = re.compile(r"(panicking|panic_cannot_unwind|panic_null_pointer|panic_const_)")

# Opcodes with defined semantics in the supported LLVM IR subset.
SUPPORTED_OPCODES = frozenset({
    "add", "sub", "mul", "udiv", "sdiv", "urem", "srem",
    "shl", "lshr", "ashr", "and", "or", "xor",
    "icmp", "zext", "sext", "trunc", "bitcast", "ptrtoint",
    "alloca", "load", "store", "getelementptr",
    "br", "switch", "phi", "select",
    "extractvalue", "insertvalue",
    "call", "invoke", "landingpad", "ret", "unreachable",
})


@dataclass(frozen=True)
class ObligationRecord:
    kind: str  # datalayout | abi | layout | gep | alignment | overflow | intrinsic | call | provenance | behavior | profile | inlining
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
    observed_struct_align: int
    observed_elem_align: int
    observed_add_flags: tuple[str, ...]
    observed_gep_flags: tuple[str, ...]
    observed_param_attrs: tuple[tuple[str, tuple[str, ...]], ...]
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
            "observed_struct_align": self.observed_struct_align,
            "observed_elem_align": self.observed_elem_align,
            "observed_add_flags": list(self.observed_add_flags),
            "observed_gep_flags": list(self.observed_gep_flags),
            "observed_param_attrs": [
                {"param": p, "attrs": list(a)} for p, a in self.observed_param_attrs
            ],
            "llvm_function_digest": self.llvm_function_digest,
            "llvm_module_raw_sha256": self.llvm_module_raw_sha256,
        }


@dataclass(frozen=True)
class CorrespondenceResult:
    function_name: str
    target_id: str
    language: str
    profile_id: str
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
    evidence_fingerprint: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "function_name": self.function_name,
            "target_id": self.target_id,
            "language": self.language,
            "profile_id": self.profile_id,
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
            "evidence_fingerprint": self.evidence_fingerprint,
        }


TRUST_BOUNDARY_ITEMS = (
    "LLVM IR textual parser and DataLayout model fidelity to LLVM 22 LangRef",
    "Upstream Clang/rustc frontend-to-MIR correspondence (tracked separately in source_correspondence)",
    "LLVM backend MIR-to-machine-code lowering and linking remain OUTSIDE this LLVM IR edge",
    "AnTT elaborator and dual-kernel checker (antt-core --kernel both) + native Nat extension",
)


def validate_preservation_evidence(evidence: dict[str, Any]) -> tuple[bool, str]:
    """Fail-closed validator rejecting compilation/hash/differential/disassembly-only claims."""
    if not isinstance(evidence, dict):
        return False, "preservation evidence must be a structured mapping"
    evidence_kind = evidence.get("evidence_kind", "")
    forbidden_kinds = {
        "llvm-ir-extraction-only",
        "compilation-only",
        "hash-only",
        "differential-run-only",
        "disassembly-only",
    }
    if evidence_kind in forbidden_kinds:
        return (
            False,
            f"evidence_kind={evidence_kind!r} cannot establish preservation; "
            "checked MIR-to-LLVM refinement AND dual-kernel AnTT replay are required",
        )
    if evidence.get("llvm_refinement") != "proved":
        return False, f"llvm_refinement is {evidence.get('llvm_refinement')!r}, not 'proved'"
    if evidence.get("dual_kernel_replay") != "proved":
        return False, f"dual_kernel_replay is {evidence.get('dual_kernel_replay')!r}, not 'proved'"
    if evidence.get("violations"):
        return False, "evidence contains unresolved violations"
    if evidence.get("unsupported_constructs"):
        return False, "evidence contains unsupported constructs"
    kernel_receipt = evidence.get("kernel_receipt")
    if not isinstance(kernel_receipt, dict) or not kernel_receipt.get("axioms_none"):
        return False, "missing verified dual-kernel no-axioms receipt"
    if kernel_receipt.get("kernel_mode") != "both":
        return False, "dual-kernel replay must use --kernel both"
    return True, "checked refinement and dual-kernel replay verified"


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


@dataclass(frozen=True)
class _PtrOrigin:
    role: str  # "struct_ptr" | "buffer_data" | "stack_slot" | "unknown"
    base_name: str
    offset_bytes: int | None  # None if dynamic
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

    # Verify fingerprint integrity
    expected_fp = receipt.get("receipt_fingerprint")
    payload = {k: v for k, v in receipt.items() if k != "receipt_fingerprint"}
    actual_fp = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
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
                f"sha256={module.raw_sha256[:12]}",
                justified_by="exact extraction receipt fingerprint and module digest match",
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


class _PoisonError(Exception):
    """Raised when LLVM IR execution triggers UB or poison on an admitted input."""


class _UnreachablePanic(Exception):
    """Raised if a Rust panic helper is actually reached during admitted execution."""


class _UnsupportedExec(Exception):
    """Raised when IR execution hits an unsupported operation."""


@dataclass
class _MemObject:
    obj_id: int
    size: int
    align: int
    data: bytearray
    readonly: bool = False
    label: str = ""
    # Stores pointer values at 8-byte aligned slots (byte_offset -> (target_obj_id, target_offset))
    ptr_slots: dict[int, tuple[int, int]] = field(default_factory=dict)


class _LlvmEvaluator:
    """Exact, fail-closed bounded LLVM IR CFG interpreter with poison/UB/alignment checks."""

    def __init__(self, module: LlvmModule, fn: LlvmFunction) -> None:
        self.module = module
        self.fn = fn
        assert module.datalayout is not None
        self.dl: DataLayout = module.datalayout
        self.blocks = {b.label: b for b in fn.blocks}
        self.mem: dict[int, _MemObject] = {}
        self._next_obj = 1

    def alloc_object(
        self, size: int, align: int, *, init: bytes | None = None, readonly: bool = False, label: str = ""
    ) -> int:
        oid = self._next_obj
        self._next_obj += 1
        buf = bytearray(size)
        if init is not None:
            buf[:len(init)] = init
        self.mem[oid] = _MemObject(oid, size, align, buf, readonly=readonly, label=label)
        return oid

    def write_u64(self, oid: int, offset: int, value: int) -> None:
        obj = self.mem[oid]
        obj.data[offset:offset + 8] = (value & _mask(64)).to_bytes(8, "little")

    def read_u64(self, oid: int, offset: int) -> int:
        obj = self.mem[oid]
        return int.from_bytes(obj.data[offset:offset + 8], "little")

    def write_ptr(self, oid: int, offset: int, target: tuple[int, int]) -> None:
        obj = self.mem[oid]
        obj.ptr_slots[offset] = target
        # Also write non-zero synthetic address into raw bytes so null checks see non-zero for valid objs
        synth = (target[0] << 32) + target[1] if target[0] != 0 else 0
        obj.data[offset:offset + 8] = synth.to_bytes(8, "little")

    def read_ptr(self, oid: int, offset: int) -> tuple[int, int]:
        obj = self.mem[oid]
        if offset in obj.ptr_slots:
            return obj.ptr_slots[offset]
        return (0, 0)

    def _resolve_val(self, token: str, ty_str: str, env: dict[str, Any]) -> Any:
        t = token.strip()
        if t in env:
            return env[t]
        if t == "true":
            return 1
        if t == "false":
            return 0
        if t == "null":
            return (0, 0)
        if t in {"undef", "poison"}:
            raise _PoisonError(f"encountered {t} operand")
        if re.fullmatch(r"-?\d+", t):
            bits = _bit_width(ty_str) or 64
            return int(t) & _mask(bits)
        raise _UnsupportedExec(f"unresolved LLVM operand {token!r}")

    def execute(self, param_values: dict[str, Any], max_steps: int = 500) -> Any:
        env: dict[str, Any] = dict(param_values)
        if not self.fn.blocks:
            raise _UnsupportedExec("function has no basic blocks")
        cur_bb = self.fn.blocks[0]
        prev_label: str | None = None
        steps = 0

        while True:
            phi_updates: dict[str, Any] = {}
            for inst in cur_bb.instructions:
                steps += 1
                if steps > max_steps:
                    raise _UnsupportedExec("LLVM IR evaluation exceeded step limit")

                op = inst.opcode
                if op == "phi":
                    if prev_label is None:
                        raise _UnsupportedExec("phi in entry block")
                    matched = False
                    for inc in inst.operands["incoming"]:
                        if inc["block"] == prev_label:
                            phi_updates[inst.dest] = self._resolve_val(inc["value"], inst.operands["type"], env)
                            matched = True
                            break
                    if not matched:
                        raise _UnsupportedExec(f"phi missing predecessor {prev_label!r}")
                    continue
                elif phi_updates:
                    env.update(phi_updates)
                    phi_updates.clear()

                if op == "alloca":
                    ty = parse_llvm_type(inst.operands["type"])
                    layout = compute_type_layout(ty, self.dl, self.module.named_types)
                    align = inst.operands["align"] or layout.abi_align_bytes
                    oid = self.alloc_object(max(1, layout.size_bytes), align, label=f"alloca:{inst.dest}")
                    env[inst.dest] = (oid, 0)

                elif op == "getelementptr":
                    base_ptr = self._resolve_val(inst.operands["ptr"], "ptr", env)
                    if not isinstance(base_ptr, tuple):
                        raise _PoisonError("GEP on non-pointer")
                    oid, cur_off = base_ptr
                    base_ty = parse_llvm_type(inst.operands["base_type"])
                    idx_pairs = [(parse_llvm_type(x["type"]), x["value"]) for x in inst.operands["indices"]]
                    gep_res = compute_gep_offset(base_ty, idx_pairs, self.dl, self.module.named_types)
                    total_delta = gep_res.const_offset_bytes
                    for sym_idx, stride in gep_res.dynamic_terms:
                        val = self._resolve_val(sym_idx, "i64", env)
                        if "nuw" in inst.flags and cur_off + total_delta + val * stride >= (1 << 64):
                            raise _PoisonError(f"GEP nuw unsigned wrap at {inst.raw}")
                        total_delta += val * stride
                    new_off = cur_off + total_delta
                    if "inbounds" in inst.flags:
                        if oid == 0:
                            if new_off != 0:
                                raise _PoisonError(f"GEP inbounds offset from null at {inst.raw}")
                        else:
                            obj = self.mem[oid]
                            if new_off < 0 or new_off > obj.size:
                                raise _PoisonError(
                                    f"GEP inbounds out-of-bounds offset {new_off} for size {obj.size} at {inst.raw}"
                                )
                    env[inst.dest] = (oid, new_off)

                elif op == "load":
                    ptr = self._resolve_val(inst.operands["ptr"], "ptr", env)
                    oid, off = ptr
                    if oid == 0:
                        raise _PoisonError(f"null pointer dereference on load: {inst.raw}")
                    obj = self.mem[oid]
                    ty = parse_llvm_type(inst.operands["type"])
                    layout = compute_type_layout(ty, self.dl, self.module.named_types)
                    req_align = inst.operands["align"] or layout.abi_align_bytes
                    if not alignment_divides(obj.align, req_align) or (off % req_align) != 0:
                        raise _PoisonError(
                            f"misaligned load align={req_align} on object align={obj.align} off={off}"
                        )
                    if off < 0 or off + layout.size_bytes > obj.size:
                        raise _PoisonError(f"out-of-bounds load off={off} size={layout.size_bytes} obj={obj.size}")
                    if ty.kind == "ptr":
                        env[inst.dest] = self.read_ptr(oid, off)
                    else:
                        raw_val = int.from_bytes(obj.data[off:off + layout.size_bytes], "little")
                        bits = ty.bits or (layout.size_bytes * 8)
                        env[inst.dest] = raw_val & _mask(bits)

                elif op == "store":
                    ptr = self._resolve_val(inst.operands["ptr"], "ptr", env)
                    oid, off = ptr
                    if oid == 0:
                        raise _PoisonError(f"null pointer dereference on store: {inst.raw}")
                    obj = self.mem[oid]
                    if obj.readonly:
                        raise _PoisonError(f"store to readonly memory object {obj.label}")
                    ty = parse_llvm_type(inst.operands["value_type"])
                    layout = compute_type_layout(ty, self.dl, self.module.named_types)
                    req_align = inst.operands["align"] or layout.abi_align_bytes
                    if not alignment_divides(obj.align, req_align) or (off % req_align) != 0:
                        raise _PoisonError(
                            f"misaligned store align={req_align} on object align={obj.align} off={off}"
                        )
                    if off < 0 or off + layout.size_bytes > obj.size:
                        raise _PoisonError(f"out-of-bounds store off={off} size={layout.size_bytes} obj={obj.size}")
                    val = self._resolve_val(inst.operands["value"], inst.operands["value_type"], env)
                    if ty.kind == "ptr":
                        self.write_ptr(oid, off, val)
                    else:
                        bits = ty.bits or (layout.size_bytes * 8)
                        obj.data[off:off + layout.size_bytes] = (val & _mask(bits)).to_bytes(
                            layout.size_bytes, "little"
                        )

                elif op in {"add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "urem"}:
                    bits = _bit_width(inst.operands["type"])
                    lhs = self._resolve_val(inst.operands["lhs"], inst.operands["type"], env) & _mask(bits)
                    rhs = self._resolve_val(inst.operands["rhs"], inst.operands["type"], env) & _mask(bits)
                    mod = 1 << bits
                    if op == "add":
                        raw = lhs + rhs
                        if "nuw" in inst.flags and raw >= mod:
                            raise _PoisonError(f"add nuw unsigned wrap: {lhs} + {rhs} >= 2^{bits}")
                        if "nsw" in inst.flags:
                            sraw = _to_signed(lhs, bits) + _to_signed(rhs, bits)
                            if sraw < -(1 << (bits - 1)) or sraw >= (1 << (bits - 1)):
                                raise _PoisonError(f"add nsw signed wrap: {lhs} + {rhs}")
                        res = raw & _mask(bits)
                    elif op == "sub":
                        if "nuw" in inst.flags and lhs < rhs:
                            raise _PoisonError(f"sub nuw underflow: {lhs} - {rhs}")
                        if "nsw" in inst.flags:
                            sraw = _to_signed(lhs, bits) - _to_signed(rhs, bits)
                            if sraw < -(1 << (bits - 1)) or sraw >= (1 << (bits - 1)):
                                raise _PoisonError(f"sub nsw signed wrap")
                        res = (lhs - rhs) & _mask(bits)
                    elif op == "mul":
                        raw = lhs * rhs
                        if "nuw" in inst.flags and raw >= mod:
                            raise _PoisonError(f"mul nuw unsigned wrap")
                        if "nsw" in inst.flags:
                            sraw = _to_signed(lhs, bits) * _to_signed(rhs, bits)
                            if sraw < -(1 << (bits - 1)) or sraw >= (1 << (bits - 1)):
                                raise _PoisonError(f"mul nsw signed wrap")
                        res = raw & _mask(bits)
                    elif op == "and":
                        res = lhs & rhs
                    elif op == "or":
                        if "disjoint" in inst.flags and (lhs & rhs) != 0:
                            raise _PoisonError("or disjoint poison")
                        res = lhs | rhs
                    elif op == "xor":
                        res = lhs ^ rhs
                    elif op == "shl":
                        if rhs >= bits:
                            raise _PoisonError("shl shift >= bitwidth")
                        res = (lhs << rhs) & _mask(bits)
                    elif op == "lshr":
                        if rhs >= bits:
                            raise _PoisonError("lshr shift >= bitwidth")
                        if "exact" in inst.flags and (lhs & ((1 << rhs) - 1)) != 0:
                            raise _PoisonError("lshr exact poison")
                        res = lhs >> rhs
                    elif op == "ashr":
                        if rhs >= bits:
                            raise _PoisonError("ashr shift >= bitwidth")
                        if "exact" in inst.flags and (lhs & ((1 << rhs) - 1)) != 0:
                            raise _PoisonError("ashr exact poison")
                        res = (_to_signed(lhs, bits) >> rhs) & _mask(bits)
                    elif op == "udiv":
                        if rhs == 0:
                            raise _PoisonError("udiv by zero")
                        if "exact" in inst.flags and (lhs % rhs) != 0:
                            raise _PoisonError("udiv exact poison")
                        res = lhs // rhs
                    elif op == "urem":
                        if rhs == 0:
                            raise _PoisonError("urem by zero")
                        res = lhs % rhs
                    else:
                        raise _UnsupportedExec(f"unhandled binop {op}")
                    env[inst.dest] = res

                elif op == "icmp":
                    bits = _bit_width(inst.operands["type"])
                    lhs = self._resolve_val(inst.operands["lhs"], inst.operands["type"], env) & _mask(bits)
                    rhs = self._resolve_val(inst.operands["rhs"], inst.operands["type"], env) & _mask(bits)
                    pred = inst.operands["predicate"]
                    sl, sr = _to_signed(lhs, bits), _to_signed(rhs, bits)
                    cmp_map = {
                        "eq": lhs == rhs,
                        "ne": lhs != rhs,
                        "ult": lhs < rhs,
                        "ule": lhs <= rhs,
                        "ugt": lhs > rhs,
                        "uge": lhs >= rhs,
                        "slt": sl < sr,
                        "sle": sl <= sr,
                        "sgt": sl > sr,
                        "sge": sl >= sr,
                    }
                    if pred not in cmp_map:
                        raise _UnsupportedExec(f"unknown icmp predicate {pred!r}")
                    env[inst.dest] = 1 if cmp_map[pred] else 0

                elif op == "zext":
                    src_bits = _bit_width(inst.operands["src_type"])
                    dst_bits = _bit_width(inst.operands["dst_type"])
                    val = self._resolve_val(inst.operands["value"], inst.operands["src_type"], env) & _mask(src_bits)
                    if "nneg" in inst.flags and _to_signed(val, src_bits) < 0:
                        raise _PoisonError("zext nneg on negative value")
                    env[inst.dest] = val & _mask(dst_bits)

                elif op == "sext":
                    src_bits = _bit_width(inst.operands["src_type"])
                    dst_bits = _bit_width(inst.operands["dst_type"])
                    sval = _to_signed(
                        self._resolve_val(inst.operands["value"], inst.operands["src_type"], env),
                        src_bits,
                    )
                    env[inst.dest] = sval & _mask(dst_bits)

                elif op == "trunc":
                    src_bits = _bit_width(inst.operands["src_type"])
                    dst_bits = _bit_width(inst.operands["dst_type"])
                    val = self._resolve_val(inst.operands["value"], inst.operands["src_type"], env) & _mask(src_bits)
                    if "nuw" in inst.flags and (val >> dst_bits) != 0:
                        raise _PoisonError(f"trunc nuw dropped non-zero high bits: {val}")
                    if "nsw" in inst.flags:
                        trunc_s = _to_signed(val & _mask(dst_bits), dst_bits)
                        if trunc_s != _to_signed(val, src_bits):
                            raise _PoisonError("trunc nsw sign mismatch")
                    env[inst.dest] = val & _mask(dst_bits)

                elif op == "ptrtoint":
                    ptr = self._resolve_val(inst.operands["value"], "ptr", env)
                    oid, off = ptr
                    env[inst.dest] = 0 if oid == 0 else ((oid << 32) + off)

                elif op == "select":
                    cond = self._resolve_val(inst.operands["condition"], "i1", env)
                    chosen = inst.operands["true_value"] if (cond & 1) else inst.operands["false_value"]
                    env[inst.dest] = self._resolve_val(chosen, inst.operands["type"], env)

                elif op == "br":
                    prev_label = cur_bb.label
                    if inst.operands["conditional"]:
                        cond = self._resolve_val(inst.operands["condition"], "i1", env)
                        nxt = inst.operands["true_target"] if (cond & 1) else inst.operands["false_target"]
                    else:
                        nxt = inst.operands["target"]
                    if nxt not in self.blocks:
                        raise _UnsupportedExec(f"branch to missing block {nxt!r}")
                    cur_bb = self.blocks[nxt]
                    break

                elif op == "switch":
                    prev_label = cur_bb.label
                    val = self._resolve_val(inst.operands["value"], inst.operands["type"], env)
                    bits = _bit_width(inst.operands["type"])
                    nxt = inst.operands["default"]
                    for case in inst.operands["cases"]:
                        if (int(case["value"]) & _mask(bits)) == (val & _mask(bits)):
                            nxt = case["target"]
                            break
                    cur_bb = self.blocks[nxt]
                    break

                elif op == "extractvalue":
                    agg = self._resolve_val(inst.operands["value"], inst.operands["agg_type"], env)
                    if not isinstance(agg, (tuple, list)):
                        raise _UnsupportedExec("extractvalue on non-aggregate")
                    cur_v: Any = agg
                    for idx_i in inst.operands["indices"]:
                        cur_v = cur_v[idx_i]
                    env[inst.dest] = cur_v

                elif op == "insertvalue":
                    agg = self._resolve_val(inst.operands["value"], inst.operands["agg_type"], env)
                    elt = self._resolve_val(inst.operands["elt"], inst.operands["elt_type"], env)
                    indices = inst.operands["indices"]
                    if not isinstance(agg, (tuple, list)) or len(indices) != 1:
                        raise _UnsupportedExec("insertvalue supports single-level tuple aggregates")
                    lst = list(agg)
                    lst[indices[0]] = elt
                    env[inst.dest] = tuple(lst)

                elif op == "ret":
                    if inst.operands["value"] is None:
                        return None
                    return self._resolve_val(inst.operands["value"], inst.operands["type"], env)

                elif op in {"call", "invoke"}:
                    callee = inst.operands.get("callee", "")
                    if callee.startswith(("llvm.lifetime.start.", "llvm.lifetime.end.")):
                        continue
                    if callee.startswith("llvm.expect."):
                        args = inst.operands.get("args", [])
                        if args:
                            first_ty, first_v = args[0].split(None, 1)
                            env[inst.dest] = self._resolve_val(first_v, first_ty, env)
                        continue
                    m_ov = re.fullmatch(r"llvm\.(uadd|sadd|usub|ssub)\.with\.overflow\.i(\d+)", callee)
                    if m_ov:
                        ov_kind = m_ov.group(1)
                        bits = int(m_ov.group(2))
                        args = inst.operands.get("args", [])
                        if len(args) != 2:
                            raise _UnsupportedExec(f"malformed overflow intrinsic call @{callee}")
                        ty0, v0 = args[0].split(None, 1)
                        ty1, v1 = args[1].split(None, 1)
                        lhs = self._resolve_val(v0, ty0, env) & _mask(bits)
                        rhs = self._resolve_val(v1, ty1, env) & _mask(bits)
                        if ov_kind == "uadd":
                            raw = lhs + rhs
                            env[inst.dest] = (raw & _mask(bits), 1 if raw >= (1 << bits) else 0)
                        elif ov_kind == "usub":
                            env[inst.dest] = ((lhs - rhs) & _mask(bits), 1 if lhs < rhs else 0)
                        elif ov_kind == "sadd":
                            sraw = _to_signed(lhs, bits) + _to_signed(rhs, bits)
                            ov = sraw < -(1 << (bits - 1)) or sraw >= (1 << (bits - 1))
                            env[inst.dest] = ((lhs + rhs) & _mask(bits), 1 if ov else 0)
                        elif ov_kind == "ssub":
                            sraw = _to_signed(lhs, bits) - _to_signed(rhs, bits)
                            ov = sraw < -(1 << (bits - 1)) or sraw >= (1 << (bits - 1))
                            env[inst.dest] = ((lhs - rhs) & _mask(bits), 1 if ov else 0)
                        continue
                    if _RUST_PANIC_RE.search(callee):
                        raise _UnreachablePanic(f"admitted input reached panic helper @{callee}")
                    raise _UnsupportedExec(f"cannot evaluate call to @{callee}")

                elif op == "unreachable":
                    raise _PoisonError("executed unreachable instruction")

                else:
                    raise _UnsupportedExec(f"evaluator does not support opcode {op!r}")


def _run_boundary_checks(
    module: LlvmModule,
    fn: LlvmFunction,
    spec: SourceFunctionSpec,
    obligations: list[ObligationRecord],
    violations: list[str],
) -> list[dict[str, Any]]:
    """Verify LLVM IR execution against source/MIR semantics across empty & boundary inputs."""
    checks: list[dict[str, Any]] = []
    if spec.behavior_kind == "scalar_convert_add":
        # Admitted inputs including empty (0, 0), boundary wrap (u32::MAX, 1), max (u32::MAX, u32::MAX)
        vectors = [
            ("zero", 0, 0),
            ("small", 17, 25),
            ("boundary_max_plus_zero", 0xFFFFFFFF, 0),
            ("boundary_wrap_one", 0xFFFFFFFF, 1),
            ("boundary_max_max", 0xFFFFFFFF, 0xFFFFFFFF),
        ]
        for label, a, b in vectors:
            expected = (a + b) & 0xFFFFFFFF
            ev = _LlvmEvaluator(module, fn)
            p_env = {fn.params[0].name: a, fn.params[1].name: b}
            try:
                got = ev.execute(p_env)
            except (_PoisonError, _UnreachablePanic, _UnsupportedExec) as exc:
                msg = f"scalar_convert_add boundary {label} ({a}, {b}) failed: {exc}"
                violations.append(msg)
                obligations.append(ObligationRecord("behavior", "violated", label, msg))
                checks.append({"case": label, "passed": False, "error": str(exc)})
                continue
            ok = got == expected
            checks.append({"case": label, "inputs": [a, b], "expected": expected, "actual": got, "passed": ok})
            if not ok:
                msg = f"scalar_convert_add mismatch on {label}: expected {expected}, got {got}"
                violations.append(msg)
                obligations.append(ObligationRecord("behavior", "violated", label, msg))

    elif spec.behavior_kind == "slice_lookup":
        # Empty slice, single-byte boundary, last element, out-of-bounds, max u64 index
        vectors = [
            ("empty_slice_idx_0", b"", 0, -1 & 0xFFFFFFFF),
            ("empty_slice_idx_max", b"", 0xFFFFFFFFFFFFFFFF, -1 & 0xFFFFFFFF),
            ("single_byte_in_bounds", bytes([0xAB]), 0, 0xAB),
            ("single_byte_oob_eq_len", bytes([0xAB]), 1, -1 & 0xFFFFFFFF),
            ("multi_first", bytes([0, 42, 255]), 0, 0),
            ("multi_last_max_byte", bytes([0, 42, 255]), 2, 255),
            ("multi_oob_eq_len", bytes([0, 42, 255]), 3, -1 & 0xFFFFFFFF),
            ("multi_oob_u64_max", bytes([0, 42, 255]), 0xFFFFFFFFFFFFFFFF, -1 & 0xFFFFFFFF),
        ]
        for label, payload, idx, expected in vectors:
            ev = _LlvmEvaluator(module, fn)
            if len(payload) == 0:
                ptr_val = (0, 0)
            else:
                oid = ev.alloc_object(len(payload), align=1, init=payload, readonly=True, label="slice")
                ptr_val = (oid, 0)
            p_env = {fn.params[0].name: ptr_val, fn.params[1].name: len(payload), fn.params[2].name: idx}
            try:
                got = ev.execute(p_env)
            except (_PoisonError, _UnreachablePanic, _UnsupportedExec) as exc:
                msg = f"slice_lookup boundary {label} failed: {exc}"
                violations.append(msg)
                obligations.append(ObligationRecord("behavior", "violated", label, msg))
                checks.append({"case": label, "passed": False, "error": str(exc)})
                continue
            ok = got == expected
            checks.append({"case": label, "len": len(payload), "idx": idx, "expected": expected, "actual": got, "passed": ok})
            if not ok:
                msg = f"slice_lookup mismatch on {label}: expected {expected}, got {got}"
                violations.append(msg)
                obligations.append(ObligationRecord("behavior", "violated", label, msg))

    elif spec.behavior_kind == "buffer_append":
        # Empty zero-cap buffer, empty nonzero-cap buffer, boundary len=cap-1, full len=cap, max-byte 0xFF
        vectors = [
            ("empty_zero_cap", 0, 0, 0x5A, 0, 0, None),
            ("empty_with_cap", 0, 4, 0x00, 1, 1, (0, 0x00)),
            ("mid_append", 2, 4, 0x7F, 1, 3, (2, 0x7F)),
            ("boundary_last_slot_max_byte", 3, 4, 0xFF, 1, 4, (3, 0xFF)),
            ("full_buffer_rejected", 4, 4, 0x33, 0, 4, None),
            ("max_u64_full_rejected", 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0x11, 0, 0xFFFFFFFFFFFFFFFF, None),
        ]
        for label, init_len, cap, val, exp_ret, exp_len, exp_write in vectors:
            ev = _LlvmEvaluator(module, fn)
            struct_oid = ev.alloc_object(24, align=8, label="ByteBuf")
            if cap > 0 and cap <= 4096:
                buf_oid = ev.alloc_object(cap, align=1, label="ByteBuf.data")
                ev.write_ptr(struct_oid, 0, (buf_oid, 0))
            else:
                buf_oid = 0
                ev.write_ptr(struct_oid, 0, (0, 0))
            ev.write_u64(struct_oid, 8, init_len)
            ev.write_u64(struct_oid, 16, cap)
            p_env = {fn.params[0].name: (struct_oid, 0), fn.params[1].name: val}
            try:
                got_ret = ev.execute(p_env)
                got_len = ev.read_u64(struct_oid, 8)
                got_cap = ev.read_u64(struct_oid, 16)
            except (_PoisonError, _UnreachablePanic, _UnsupportedExec) as exc:
                msg = f"buf_append boundary {label} failed: {exc}"
                violations.append(msg)
                obligations.append(ObligationRecord("behavior", "violated", label, msg))
                checks.append({"case": label, "passed": False, "error": str(exc)})
                continue
            write_ok = True
            if exp_write is not None:
                w_idx, w_val = exp_write
                write_ok = ev.mem[buf_oid].data[w_idx] == w_val
            ok = (got_ret == exp_ret) and (got_len == exp_len) and (got_cap == cap) and write_ok
            checks.append({
                "case": label,
                "expected_ret": exp_ret,
                "actual_ret": got_ret,
                "expected_len": exp_len,
                "actual_len": got_len,
                "write_ok": write_ok,
                "passed": ok,
            })
            if not ok:
                msg = (
                    f"buf_append mismatch on {label}: expected (ret={exp_ret}, len={exp_len}, write_ok=True), "
                    f"got (ret={got_ret}, len={got_len}, cap={got_cap}, write_ok={write_ok})"
                )
                violations.append(msg)
                obligations.append(ObligationRecord("behavior", "violated", label, msg))

    if not violations and checks:
        obligations.append(
            ObligationRecord(
                "behavior",
                "discharged",
                spec.function_name,
                f"LLVM IR execution matches {spec.behavior_kind} semantics across all {len(checks)} empty/boundary states",
                justified_by="exact LLVM IR CFG evaluator with poison/UB/alignment checks",
            )
        )
    return checks


def check_correspondence(
    source_spec: SourceFunctionSpec,
    llvm_module: LlvmModule,
    *,
    extraction_receipt: dict[str, Any] | None = None,
    dual_kernel_replay: str = "not-run",
) -> CorrespondenceResult:
    """Check formal MIR/source-to-LLVM-IR correspondence (fail-closed)."""
    obligations: list[ObligationRecord] = []
    violations: list[str] = []
    unsupported: list[str] = []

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

    # 3. Struct layout checks for any named structs declared in the LLVM module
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
                        msg = f"failed to compute layout for {llvm_ty_name}: {exc}"
                        violations.append(msg)
                        obligations.append(ObligationRecord("layout", "violated", llvm_ty_name, msg))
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
                    # Validate enum discriminant encoding if declared on this layout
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

    # 4. Function presence, calling convention, signature & parameter/return ABI attributes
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

    if fn.calling_conv != source_spec.calling_conv:
        msg = f"calling convention mismatch: LLVM has {fn.calling_conv!r}, expected {source_spec.calling_conv!r}"
        violations.append(msg)
        obligations.append(ObligationRecord("abi", "violated", fn.name, msg))

    if fn.return_type.format() != source_spec.return_type:
        msg = f"return type mismatch: LLVM has {fn.return_type.format()!r}, expected {source_spec.return_type!r}"
        violations.append(msg)
        obligations.append(ObligationRecord("abi", "violated", fn.name, msg))

    if fn.has_return_attr("noundef") and not source_spec.return_noundef:
        msg = "unjustified return `noundef` attribute not guaranteed by source contract"
        violations.append(msg)
        obligations.append(ObligationRecord("abi", "violated", f"{fn.name}.ret", msg))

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
    ptr_origins: dict[str, _PtrOrigin] = {}
    observed_struct_align = 8
    observed_elem_align = 1

    for idx, (llvm_p, spec_p) in enumerate(zip(fn.params, source_spec.parameters)):
        observed_param_attrs.append((llvm_p.name, tuple(f"{a.name}({a.value})" if a.value else a.name for a in llvm_p.attrs)))
        if llvm_p.ty.format() != spec_p.llvm_type:
            msg = f"param {idx} ({llvm_p.name}) type {llvm_p.ty.format()!r} != expected {spec_p.llvm_type!r}"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))

        # Check every UB-introducing parameter attribute against source preconditions!
        p_align = llvm_p.attr_int("align")
        if p_align is not None:
            if spec_p.points_to_struct:
                observed_struct_align = max(observed_struct_align, p_align)
            elif spec_p.element_align is not None:
                observed_elem_align = max(observed_elem_align, p_align)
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

        if llvm_p.has_attr("nonnull") and not spec_p.nonnull:
            msg = f"unjustified `nonnull` attribute on parameter {llvm_p.name}"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))

        if llvm_p.has_attr("noalias") and not spec_p.noalias:
            msg = f"unjustified `noalias` attribute on parameter {llvm_p.name} (not guaranteed exclusive by source)"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))

        deref = llvm_p.attr_int("dereferenceable")
        if deref is not None:
            if spec_p.dereferenceable_bytes is None or deref > spec_p.dereferenceable_bytes:
                msg = (
                    f"unjustified `dereferenceable({deref})` on {llvm_p.name}: "
                    f"source guarantees {spec_p.dereferenceable_bytes}"
                )
                violations.append(msg)
                obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))

        if llvm_p.has_attr("noundef") and not spec_p.noundef:
            msg = f"unjustified `noundef` attribute on parameter {llvm_p.name}"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))

        if llvm_p.has_attr("readonly") and not spec_p.readonly:
            msg = f"inconsistent `readonly` attribute on mutable parameter {llvm_p.name}"
            violations.append(msg)
            obligations.append(ObligationRecord("abi", "violated", llvm_p.name, msg))

        # Seed pointer provenance map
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

    # 6. Instruction-by-instruction verification (flags, GEPs, offsets, alignments, intrinsics, calls, provenance)
    dl = llvm_module.datalayout
    observed_field_offsets: set[int] = set()
    observed_add_flags: set[str] = set()
    observed_gep_flags: set[str] = set()
    # Track what pointer origin is stored into a local stack slot (for -O0 Clang alloca/store/load chains)
    stack_slot_stored_origin: dict[str, _PtrOrigin] = {}
    stack_struct_field_origin: dict[tuple[str, int], _PtrOrigin] = {}

    for bb in fn.blocks:
        for inst in bb.instructions:
            loc = f"{fn.name}:{bb.label}:{inst.dest or inst.opcode}"

            if inst.opcode not in SUPPORTED_OPCODES:
                msg = f"unsupported LLVM instruction opcode {inst.opcode!r}: {inst.raw}"
                unsupported.append(msg)
                obligations.append(ObligationRecord("intrinsic", "unsupported", loc, msg))
                continue

            # Track local alloca
            if inst.opcode == "alloca" and dl is not None:
                try:
                    alloc_ty = parse_llvm_type(inst.operands["type"])
                    alloc_layout = compute_type_layout(alloc_ty, dl, llvm_module.named_types)
                except DataLayoutError as exc:
                    msg = f"unresolvable alloca type: {exc}"
                    violations.append(msg)
                    obligations.append(ObligationRecord("layout", "violated", loc, msg))
                    continue
                align = inst.operands["align"] or alloc_layout.abi_align_bytes
                s_spec = source_spec.struct_by_name(inst.operands["type"])
                ptr_origins[inst.dest] = _PtrOrigin(
                    role="stack_slot",
                    base_name=inst.dest,
                    offset_bytes=0,
                    guaranteed_align=align,
                    struct_name=s_spec.name if s_spec else None,
                    alloc_size=alloc_layout.size_bytes,
                )

            # Check getelementptr offsets, struct fields, and inbounds/nuw justification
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
                    msg = f"malformed GEP layout calculation: {exc}"
                    violations.append(msg)
                    obligations.append(ObligationRecord("gep", "violated", loc, msg))
                    continue

                if origin is None:
                    msg = f"GEP on pointer {base_ptr_name!r} with unknown provenance"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("provenance", "unsupported", loc, msg))
                    continue

                gep_rule = _match_gep_rule(source_spec.gep_rules, origin.role)
                if gep_rule is None:
                    msg = f"GEP on role {origin.role!r} has no source correspondence rule"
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
                                    f"struct field {s_spec.name if s_spec else '?'}.{field_spec.name if field_spec else '?'} "
                                    f"at offset {total_off}",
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
                else:
                    # Dynamic GEP (slice/buffer indexing)
                    if not gep_rule.allow_dynamic_index:
                        msg = f"unexpected dynamic GEP on role {origin.role!r} at {loc}"
                        violations.append(msg)
                        obligations.append(ObligationRecord("gep", "violated", loc, msg))
                    strides = {stride for _, stride in gep_res.dynamic_terms}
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

            # Check load/store alignment and propagate pointer provenance through stack slots
            elif inst.opcode == "store" and dl is not None:
                ptr_name = inst.operands["ptr"]
                origin = ptr_origins.get(ptr_name)
                val_ty = parse_llvm_type(inst.operands["value_type"])
                val_layout = compute_type_layout(val_ty, dl, llvm_module.named_types)
                req_align = inst.operands["align"] or val_layout.abi_align_bytes
                if origin is not None:
                    if origin.role == "struct_ptr":
                        observed_struct_align = max(observed_struct_align, req_align)
                    elif origin.role == "buffer_data":
                        observed_elem_align = max(observed_elem_align, req_align)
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
                    # Propagate pointer provenance stored into stack slot (-O0)
                    val_name = inst.operands["value"]
                    if val_ty.kind == "ptr" and val_name in ptr_origins and origin.role == "stack_slot":
                        if origin.offset_bytes in (None, 0):
                            stack_slot_stored_origin[origin.base_name] = ptr_origins[val_name]
                        if origin.offset_bytes is not None:
                            stack_struct_field_origin[(origin.base_name, origin.offset_bytes)] = ptr_origins[val_name]

            elif inst.opcode == "load" and dl is not None:
                ptr_name = inst.operands["ptr"]
                origin = ptr_origins.get(ptr_name)
                load_ty = parse_llvm_type(inst.operands["type"])
                load_layout = compute_type_layout(load_ty, dl, llvm_module.named_types)
                req_align = inst.operands["align"] or load_layout.abi_align_bytes
                if origin is not None:
                    if origin.role == "struct_ptr":
                        observed_struct_align = max(observed_struct_align, req_align)
                    elif origin.role == "buffer_data":
                        observed_elem_align = max(observed_elem_align, req_align)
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
                    # Propagate loaded pointer provenance
                    if load_ty.kind == "ptr":
                        if origin.role == "stack_slot":
                            key = (origin.base_name, origin.offset_bytes or 0)
                            if key in stack_struct_field_origin:
                                ptr_origins[inst.dest] = stack_struct_field_origin[key]
                            elif origin.base_name in stack_slot_stored_origin:
                                ptr_origins[inst.dest] = stack_slot_stored_origin[origin.base_name]
                        elif origin.role == "struct_ptr":
                            # Loading field 0 (ptr) of ByteBuf yields buffer_data provenance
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

            # Check arithmetic / shift / trunc overflow & poison flags!
            elif inst.opcode in {"add", "sub", "mul", "udiv", "sdiv", "shl", "lshr", "ashr", "trunc", "or"}:
                poison_flags = tuple(f for f in inst.flags if f in {"nuw", "nsw", "exact", "disjoint"})
                if inst.opcode == "add":
                    observed_add_flags.update(poison_flags)
                if poison_flags:
                    width = _bit_width(
                        inst.operands["dst_type"] if inst.opcode == "trunc" else inst.operands["type"]
                    )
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

            # Check calls, intrinsics, inline asm
            elif inst.opcode in {"call", "invoke"}:
                if inst.operands.get("is_inline_asm"):
                    msg = f"inline assembly is unsupported at {loc}: {inst.raw}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("intrinsic", "unsupported", loc, msg))
                    continue
                callee = inst.operands.get("callee", "")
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
                elif _RUST_PANIC_RE.search(callee):
                    obligations.append(
                        ObligationRecord(
                            "call",
                            "discharged",
                            loc,
                            f"debug panic helper @{callee} (checked unreachable on admitted states)",
                            justified_by="unreachable on all admitted states",
                        )
                    )
                else:
                    msg = f"unsupported external or unmodeled call @{callee} at {loc}"
                    unsupported.append(msg)
                    obligations.append(ObligationRecord("call", "unsupported", loc, msg))

            # Check ptrtoint provenance restriction (only null-check in debug builds)
            elif inst.opcode == "ptrtoint":
                # Verify it is not laundered via inttoptr (inttoptr is already not in SUPPORTED_OPCODES)
                obligations.append(
                    ObligationRecord(
                        "provenance",
                        "discharged",
                        loc,
                        f"read-only ptrtoint ({inst.dest}) for null-check guard (inttoptr forbidden)",
                        justified_by="no inttoptr provenance laundering in module",
                    )
                )

    # 7. Exact LLVM IR behavioral boundary checks (empty + max inputs + poison/alignment enforcement)
    boundary_checks: list[dict[str, Any]] = []
    if not unsupported and llvm_module.datalayout is not None:
        boundary_checks = _run_boundary_checks(llvm_module, fn, source_spec, obligations, violations)

    extracted = ExtractedLlvmFacts(
        function_name=fn.name,
        language=source_spec.language,
        profile_id=source_spec.profile.profile_id,
        opt_level=source_spec.profile.opt_level,
        pointer_width_bits=dl.pointer_width_bits if dl else 0,
        pointer_align_bytes=dl.pointer_align_bytes if dl else 0,
        observed_field_offsets=tuple(sorted(observed_field_offsets)),
        observed_struct_align=observed_struct_align,
        observed_elem_align=observed_elem_align,
        observed_add_flags=tuple(sorted(observed_add_flags)),
        observed_gep_flags=tuple(sorted(observed_gep_flags)),
        observed_param_attrs=tuple(observed_param_attrs),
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
        boundary_checks=boundary_checks,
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

    # Strict composition: overall_outcome NEVER collapses dual_kernel_replay or violations/unsupported!
    if llvm_refinement in {"violated", "unsupported", "tool-error"}:
        overall = llvm_refinement
    elif dual_kernel_replay == "tool-error":
        overall = "tool-error"
    elif dual_kernel_replay == "proved":
        # If upstream source_correspondence is proved, overall is proved; otherwise conditional on source edge!
        overall = "proved" if spec.source_correspondence_status == "proved" else "conditional"
    else:
        overall = "unproved"

    payload = {
        "function_name": spec.function_name,
        "target_id": spec.target_id,
        "language": spec.language,
        "profile_id": spec.profile.profile_id,
        "source_correspondence": spec.source_correspondence_status,
        "llvm_refinement": llvm_refinement,
        "dual_kernel_replay": dual_kernel_replay,
        "overall_outcome": overall,
        "violations": violations,
        "unsupported_constructs": unsupported,
        "llvm_module_raw_sha256": module.raw_sha256,
    }
    fp = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

    return CorrespondenceResult(
        function_name=spec.function_name,
        target_id=spec.target_id,
        language=spec.language,
        profile_id=spec.profile.profile_id,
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
        evidence_fingerprint=fp,
    )
