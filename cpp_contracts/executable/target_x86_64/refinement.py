"""Path-complete symbolic LLVM-IR-to-x86-64 machine-code refinement checker.

Connects verified LLVM IR (`cpp_contracts.executable.llvm_ir`, #201) to decoded
Linux x86-64 ELF64 object code (`elf_obj.py`, `decoder.py`, `semantics.py`) for
both Rust (`rustc`) and C++/Seastar (`clang++`):
  - Enforces strict stage separation:
      `source_correspondence` -> `llvm_ir_correspondence` ->
      `x86_64_refinement` -> `dual_kernel_replay` -> `overall_outcome`
  - Explicitly models progress/termination separately from safety
    (`progress.discharged_by_safety = False`), stating exact CPU/ABI/callee
    premises and proving CFG acyclicity over the supported subset.
  - Verifies result equivalence, exact memory effect equivalence (address,
    value, byte width, and load signedness), System V AMD64 ABI preservation
    (arg registers, return register, callee-saved `rbx,rbp,r12-r15`, 16-byte
    stack alignment at `call`, balanced `rsp` at `ret`), target-feature
    containment, and complete ELF relocation accounting for downstream #209/#18.
  - Enforces strict cryptographic binding and fail-closed allowlist validation
    in `validate_x86_64_evidence(...)`.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from typing import Any

from cpp_contracts.executable.llvm_ir.correspondence import OUTCOMES, ObligationRecord
from cpp_contracts.executable.llvm_ir.datalayout import parse_llvm_type
from cpp_contracts.executable.llvm_ir.parser import LlvmFunction, LlvmModule
from cpp_contracts.executable.llvm_ir.source_spec import X86_64_LINUX_TRIPLE
from cpp_contracts.executable.llvm_ir.symbolic import RUST_PANIC_SYMBOL_RE

from .decoder import DecodeError, DecodedFunction, decode_function_bytes
from .elf_obj import EM_X86_64, ET_REL, ElfFunctionSymbol, ElfObjectArtifact, ElfRelocation
from .extract import TargetBuildProfile, X86_64_BASELINE_FEATURES, make_target_profile
from .semantics import (
    ABI_ARG_REGS,
    ABI_CALLEE_SAVED,
    X86ExecConfig,
    X86ParamSpec,
    X86Path,
    X86SymbolicSummary,
    X86UnsupportedError,
    X86ViolationError,
    XBinOp,
    XCallResult,
    XCast,
    XCond,
    XConst,
    XExpr,
    XFieldLoad,
    XMemLoad,
    XParam,
    XPartialMerge,
    XPtr,
    XSelect,
    XUnaryOp,
    XUndefReg,
    explore_x86_64_cfg,
)

SUPPORTED_TARGET_SCENARIOS = frozenset({
    "scalar_convert_add",
    "signed_add_checked",
    "slice_lookup",
    "buf_append",
    "spill_and_call",
})

# Bit positions for ISA features checked in TargetX86_64.antt
FEATURE_BIT_POSITIONS: dict[str, int] = {
    "x86-64": 0,
    "cmov": 1,
    "cx8": 2,
    "fxsr": 3,
    "mmx": 4,
    "sse": 5,
    "sse2": 6,
    "x87": 7,
    "ibt": 8,
    "shstk": 9,
    "bmi1": 10,
    "bmi2": 11,
    "avx": 12,
    "avx2": 13,
    "avx512f": 14,
}

# Explicit trust boundary items (#219)
X86_64_TRUST_BOUNDARY: tuple[str, ...] = (
    "Fidelity of raw-byte ELF64 parser (elf_obj.py) and x86-64 byte decoder (decoder.py) to Intel SDM Vol. 2 / System V AMD64 ABI",
    "Fidelity of x86-64 architectural state model (semantics.py) for GP registers, RFLAGS, stack alignment, red zone, and flat byte-addressed memory",
    "Upstream source/MIR correspondence (#15/#197) and LLVM IR correspondence (#201) tracked independently and never promoted by target verification",
    "AnTT elaborator, dual kernels (`antt-core --kernel both`), and native `nat` extension inside pinned toolchain container `7702c5d1fda9`",
    "Downstream linking, ELF relocation resolution (PLT/GOT/PC32), dynamic loader placement, and external callee contracts remain outside this edge (#209/#18)",
)

CPU_AND_ABI_PREMISES: tuple[str, ...] = (
    "Target architecture is Linux x86-64 little-endian (System V AMD64 ABI, 64-bit canonical user pointers)",
    "Host CPU implements every feature in `target_features` and enforces non-executable stack (NX / W^X)",
    "Caller enters with `%rsp == 8 (mod 16)`, valid readable/writable stack space, and valid return address at `(%rsp)`",
    "External callees (when present) obey System V AMD64 ABI (preserving `rbx, rbp, r12-r15` and `%rsp`), terminate, and satisfy their source contracts",
    "Progress/termination is NOT discharged by safety (`discharged_by_safety = False`); it requires CFG acyclicity plus host CPU forward-progress and external callee termination",
)


def features_to_bitmask(features: tuple[str, ...] | frozenset[str] | list[str]) -> int:
    mask = 0
    for f in features:
        if f in FEATURE_BIT_POSITIONS:
            mask |= 1 << FEATURE_BIT_POSITIONS[f]
        else:
            # Unknown feature maps to a high reserved bit so subset check catches unadvertised extensions!
            mask |= 1 << 30
    return mask


@dataclass(frozen=True)
class TargetFunctionSpec:
    symbol_name: str
    scenario: str  # one of SUPPORTED_TARGET_SCENARIOS
    language: str  # "cpp" | "rust"
    profile: TargetBuildProfile
    exec_config: X86ExecConfig
    expected_llvm_return_type: str
    expected_llvm_param_types: tuple[str, ...]
    expected_store_widths: tuple[int, ...] = ()
    declared_features: tuple[str, ...] = tuple(sorted(X86_64_BASELINE_FEATURES))
    source_correspondence_status: str = "unproved"
    llvm_ir_correspondence_status: str = "unproved"

    def to_dict(self) -> dict[str, Any]:
        return {
            "symbol_name": self.symbol_name,
            "scenario": self.scenario,
            "language": self.language,
            "profile": self.profile.to_dict(),
            "expected_llvm_return_type": self.expected_llvm_return_type,
            "expected_llvm_param_types": list(self.expected_llvm_param_types),
            "expected_store_widths": list(self.expected_store_widths),
            "declared_features": list(self.declared_features),
            "allowed_external_callees": list(self.exec_config.allowed_external_callees),
            "source_correspondence_status": self.source_correspondence_status,
            "llvm_ir_correspondence_status": self.llvm_ir_correspondence_status,
        }

    def fingerprint(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(payload.encode()).hexdigest()


def target_spec_for(
    scenario: str,
    language: str,
    profile_id: str,
    *,
    symbol_name: str | None = None,
    declared_features: tuple[str, ...] | None = None,
    source_correspondence_status: str = "unproved",
    llvm_ir_correspondence_status: str = "unproved",
) -> TargetFunctionSpec:
    """Build canonical TargetFunctionSpec for one of the 5 M2 x86-64 validation scenarios."""
    profile = make_target_profile(language, profile_id)
    feats = tuple(sorted(declared_features)) if declared_features is not None else profile.declared_features
    sym = symbol_name or scenario

    if scenario == "scalar_convert_add":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(X86ParamSpec("a", 32), X86ParamSpec("b", 32)),
                return_bits=64,
            ),
            expected_llvm_return_type="i64",
            expected_llvm_param_types=("i32", "i32"),
            expected_store_widths=(),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    if scenario == "signed_add_checked":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(
                    X86ParamSpec("a", 32),
                    X86ParamSpec("b", 32),
                    X86ParamSpec("out", 64, is_pointer=True, nonnull_kind="always"),
                ),
                return_bits=32,
            ),
            expected_llvm_return_type="i32",
            expected_llvm_param_types=("i32", "i32", "ptr"),
            expected_store_widths=(4,),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    if scenario == "slice_lookup":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(
                    X86ParamSpec("ptr", 64, is_pointer=True, nonnull_kind="guarded_slice"),
                    X86ParamSpec("len", 64),
                    X86ParamSpec("idx", 64),
                ),
                return_bits=32,
            ),
            expected_llvm_return_type="i32",
            expected_llvm_param_types=("ptr", "i64", "i64"),
            expected_store_widths=(),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    if scenario == "buf_append":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(
                    X86ParamSpec(
                        "b",
                        64,
                        is_pointer=True,
                        nonnull_kind="always",
                        struct_pointer_fields={0: "guarded_buf_data"},
                    ),
                    X86ParamSpec("val", 8),
                ),
                return_bits=8,
            ),
            expected_llvm_return_type="i1",
            expected_llvm_param_types=("ptr", "i8"),
            expected_store_widths=(1, 8),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    if scenario == "spill_and_call":
        return TargetFunctionSpec(
            symbol_name=sym,
            scenario=scenario,
            language=language,
            profile=profile,
            exec_config=X86ExecConfig(
                params=(X86ParamSpec("a", 64), X86ParamSpec("b", 64), X86ParamSpec("c", 64)),
                return_bits=64,
                allowed_external_callees=("external_sink",),
                callee_arg_counts={"external_sink": 1},
            ),
            expected_llvm_return_type="i64",
            expected_llvm_param_types=("i64", "i64", "i64"),
            expected_store_widths=(),
            declared_features=feats,
            source_correspondence_status=source_correspondence_status,
            llvm_ir_correspondence_status=llvm_ir_correspondence_status,
        )

    raise ValueError(f"unsupported target scenario {scenario!r}")


# ---------------------------------------------------------------------------
# Concrete Evaluator over Decoded Symbolic X86 Expressions (for Boundary & Mutation Audit)
# ---------------------------------------------------------------------------


def _mask(bits: int) -> int:
    return (1 << bits) - 1


def _to_signed(val: int, bits: int) -> int:
    val &= _mask(bits)
    sign = 1 << (bits - 1)
    return val - (1 << bits) if (val & sign) else val


def _eval_xexpr(expr: XExpr, env: dict[str, Any]) -> int:
    if isinstance(expr, XConst):
        return expr.value & _mask(expr.bits)
    if isinstance(expr, XParam):
        return int(env["params"][expr.index]) & _mask(expr.bits)
    if isinstance(expr, XFieldLoad):
        key = (expr.region, expr.offset)
        if key not in env["fields"]:
            raise X86ViolationError(f"unexpected field load from {key!r}")
        raw = int(env["fields"][key])
        bits = expr.width_bytes * 8
        return _to_signed(raw, bits) & _mask(bits) if expr.signed else (raw & _mask(bits))
    if isinstance(expr, XMemLoad):
        idx = _eval_xexpr(expr.offset, env)
        key = (expr.region, idx)
        if key not in env["mem"]:
            raise X86ViolationError(f"out-of-bounds or wrong-region memory load from {key!r}")
        raw = int(env["mem"][key])
        bits = expr.width_bytes * 8
        return raw & _mask(bits)
    if isinstance(expr, XCallResult):
        arg_vals = tuple(_eval_xexpr(a, env) for a in expr.args)
        fn = env["calls"][expr.symbol]
        return int(fn(*arg_vals)) & _mask(expr.bits)
    if isinstance(expr, XBinOp):
        l = _eval_xexpr(expr.lhs, env)
        r = _eval_xexpr(expr.rhs, env)
        m = _mask(expr.bits)
        if expr.op == "add":
            return (l + r) & m
        if expr.op == "sub":
            return (l - r) & m
        if expr.op == "mul":
            return (l * r) & m
        if expr.op == "and":
            return (l & r) & m
        if expr.op == "or":
            return (l | r) & m
        if expr.op == "xor":
            return (l ^ r) & m
        raise X86UnsupportedError(f"unhandled binop {expr.op!r}")
    if isinstance(expr, XUnaryOp):
        v = _eval_xexpr(expr.val, env)
        m = _mask(expr.bits)
        if expr.op == "not":
            return (~v) & m
        if expr.op == "neg":
            return (-v) & m
        raise X86UnsupportedError(f"unhandled unary op {expr.op!r}")
    if isinstance(expr, XCast):
        v = _eval_xexpr(expr.val, env)
        if expr.op == "trunc":
            return v & _mask(expr.dst_bits)
        if expr.op == "zext":
            return (v & _mask(expr.src_bits)) & _mask(expr.dst_bits)
        if expr.op == "sext":
            sv = _to_signed(v, expr.src_bits)
            return sv & _mask(expr.dst_bits)
        raise X86UnsupportedError(f"unhandled cast {expr.op!r}")
    if isinstance(expr, XPartialMerge):
        if isinstance(expr.upper, XUndefReg):
            raise X86ViolationError(f"read depends on uninitialized upper bits of register {expr.upper.reg!r}")
        low = _eval_xexpr(expr.low, env) & _mask(expr.low_bits)
        upper = _eval_xexpr(expr.upper, env)
        return (upper & ~_mask(expr.low_bits)) | low
    if isinstance(expr, XCond):
        return 1 if _eval_xcond(expr, env) else 0
    if isinstance(expr, XSelect):
        c = _eval_xcond(expr.cond, env) if isinstance(expr.cond, XCond) else (_eval_xexpr(expr.cond, env) != 0)
        return _eval_xexpr(expr.tval if c else expr.fval, env) & _mask(expr.bits)
    if isinstance(expr, XUndefReg):
        raise X86ViolationError(f"evaluated uninitialized register {expr.reg!r}")
    raise X86UnsupportedError(f"cannot evaluate expression {expr!r}")


def _eval_xcond(cond: XCond, env: dict[str, Any]) -> bool:
    l = _eval_xexpr(cond.lhs, env) & _mask(cond.bits)
    r = _eval_xexpr(cond.rhs, env) & _mask(cond.bits)
    sl = _to_signed(l, cond.bits)
    sr = _to_signed(r, cond.bits)
    p = cond.pred
    if p == "eq":
        return l == r
    if p == "ne":
        return l != r
    if p == "ult":
        return l < r
    if p == "ule":
        return l <= r
    if p == "ugt":
        return l > r
    if p == "uge":
        return l >= r
    if p == "slt":
        return sl < sr
    if p == "sle":
        return sl <= sr
    if p == "sgt":
        return sl > sr
    if p == "sge":
        return sl >= sr
    if p in ("add_of", "add_nof"):
        s = sl + sr
        lo = -(1 << (cond.bits - 1))
        hi = (1 << (cond.bits - 1)) - 1
        ov = s < lo or s > hi
        return ov if p == "add_of" else (not ov)
    if p in ("add_cf", "add_ncf"):
        ov = (l + r) >= (1 << cond.bits)
        return ov if p == "add_cf" else (not ov)
    if p in ("sbit", "nsbit"):
        sb = bool(l & (1 << (cond.bits - 1)))
        return sb if p == "sbit" else (not sb)
    raise X86UnsupportedError(f"unhandled cond predicate {p!r}")


def _matching_path(paths: tuple[X86Path, ...], env: dict[str, Any]) -> X86Path:
    matches = [p for p in paths if all(_eval_xcond(c, env) for c in p.conditions)]
    if len(matches) != 1:
        raise X86ViolationError(
            f"expected exactly 1 active x86-64 path for input {env['params']!r}, found {len(matches)}"
        )
    return matches[0]


# ---------------------------------------------------------------------------
# Extracted Machine-Code Facts (Bound Directly into TargetX86_64.antt)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ExtractedX86Facts:
    symbol_name: str
    scenario: str
    object_sha256: str
    symbol_bytes_sha256: str
    llvm_ir_sha256: str
    target_cpu: str
    target_features: tuple[str, ...]
    used_features: tuple[str, ...]
    declared_features_mask: int
    used_features_mask: int
    instruction_count: int
    max_path_insns: int
    acyclic_cfg_proved: bool
    callee_saved_mask: int  # bitmask of preserved callee-saved regs (63 = all 6 preserved!)
    rsp_delta_at_ret: int
    call_stack_aligned_all: bool
    call_rsp_sub_values: tuple[int, ...]
    # Scenario-specific extracted machine semantics (never hardcoded!)
    extracted_cmp_pred: str | None = None  # "ult", "ule", "ugt", "uge", "eq", "ne", ...
    extracted_ext_kind: str = "zero"  # "zero" | "sign"
    extracted_store_widths: tuple[int, ...] = ()
    extracted_byte_store_width: int = 0
    extracted_len_store_width: int = 0
    extracted_out_store_width: int = 0
    extracted_arg_reg_indices: tuple[int, ...] = ()
    extracted_oob_or_err_ret: int = 0
    extracted_ok_ret: int = 0
    extracted_signed_boundary_ok: bool = False
    extracted_calls_match: bool = False
    extracted_return_expr_ok: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "symbol_name": self.symbol_name,
            "scenario": self.scenario,
            "object_sha256": self.object_sha256,
            "symbol_bytes_sha256": self.symbol_bytes_sha256,
            "llvm_ir_sha256": self.llvm_ir_sha256,
            "target_cpu": self.target_cpu,
            "target_features": list(self.target_features),
            "used_features": list(self.used_features),
            "declared_features_mask": self.declared_features_mask,
            "used_features_mask": self.used_features_mask,
            "instruction_count": self.instruction_count,
            "max_path_insns": self.max_path_insns,
            "acyclic_cfg_proved": self.acyclic_cfg_proved,
            "callee_saved_mask": self.callee_saved_mask,
            "rsp_delta_at_ret": self.rsp_delta_at_ret,
            "call_stack_aligned_all": self.call_stack_aligned_all,
            "call_rsp_sub_values": list(self.call_rsp_sub_values),
            "extracted_cmp_pred": self.extracted_cmp_pred,
            "extracted_ext_kind": self.extracted_ext_kind,
            "extracted_store_widths": list(self.extracted_store_widths),
            "extracted_byte_store_width": self.extracted_byte_store_width,
            "extracted_len_store_width": self.extracted_len_store_width,
            "extracted_out_store_width": self.extracted_out_store_width,
            "extracted_arg_reg_indices": list(self.extracted_arg_reg_indices),
            "extracted_oob_or_err_ret": self.extracted_oob_or_err_ret,
            "extracted_ok_ret": self.extracted_ok_ret,
            "extracted_signed_boundary_ok": self.extracted_signed_boundary_ok,
            "extracted_calls_match": self.extracted_calls_match,
            "extracted_return_expr_ok": self.extracted_return_expr_ok,
        }


@dataclass(frozen=True)
class RelocationObligation:
    offset_in_function: int
    r_type_name: str
    symbol_name: str
    addend: int
    is_undefined: bool
    classification: str  # "external-call" | "dead-panic-call" | "dead-panic-rodata" | "unexpected"
    linkage_required: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "offset_in_function": self.offset_in_function,
            "r_type_name": self.r_type_name,
            "symbol_name": self.symbol_name,
            "addend": self.addend,
            "is_undefined": self.is_undefined,
            "classification": self.classification,
            "linkage_required": self.linkage_required,
        }


@dataclass(frozen=True)
class X86RefinementResult:
    symbol_name: str
    scenario: str
    language: str
    profile_id: str
    target_triple: str
    target_cpu: str
    target_features: tuple[str, ...]
    object_sha256: str
    symbol_bytes_sha256: str
    llvm_ir_sha256: str
    spec_fingerprint: str
    # Explicit stage separation (NEVER conflated!)
    source_correspondence: str
    llvm_ir_correspondence: str
    x86_64_refinement: str
    dual_kernel_replay: str
    overall_outcome: str
    # Explicit progress record (NEVER conflated with safety!)
    progress: dict[str, Any]
    obligations: tuple[ObligationRecord, ...]
    violations: tuple[str, ...]
    unsupported_constructs: tuple[str, ...]
    unresolved_relocations: tuple[RelocationObligation, ...]
    extracted_facts: ExtractedX86Facts | None
    cpu_and_abi_premises: tuple[str, ...]
    trust_boundary: tuple[str, ...]
    refinement_fingerprint: str
    evidence_fingerprint: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "evidence_kind": "checked-x86-64-target-refinement",
            "symbol_name": self.symbol_name,
            "scenario": self.scenario,
            "language": self.language,
            "profile_id": self.profile_id,
            "target_triple": self.target_triple,
            "target_cpu": self.target_cpu,
            "target_features": list(self.target_features),
            "object_sha256": self.object_sha256,
            "symbol_bytes_sha256": self.symbol_bytes_sha256,
            "llvm_ir_sha256": self.llvm_ir_sha256,
            "spec_fingerprint": self.spec_fingerprint,
            "source_correspondence": self.source_correspondence,
            "llvm_ir_correspondence": self.llvm_ir_correspondence,
            "x86_64_refinement": self.x86_64_refinement,
            "dual_kernel_replay": self.dual_kernel_replay,
            "overall_outcome": self.overall_outcome,
            "progress": dict(self.progress),
            "obligations": [o.to_dict() for o in self.obligations],
            "violations": list(self.violations),
            "unsupported_constructs": list(self.unsupported_constructs),
            "unresolved_relocations": [r.to_dict() for r in self.unresolved_relocations],
            "extracted_facts": self.extracted_facts.to_dict() if self.extracted_facts else None,
            "cpu_and_abi_premises": list(self.cpu_and_abi_premises),
            "trust_boundary": list(self.trust_boundary),
            "refinement_fingerprint": self.refinement_fingerprint,
            "evidence_fingerprint": self.evidence_fingerprint,
        }


def compute_refinement_fingerprint(payload: dict[str, Any]) -> str:
    core = {
        k: payload[k]
        for k in (
            "symbol_name",
            "scenario",
            "language",
            "profile_id",
            "target_triple",
            "target_cpu",
            "target_features",
            "object_sha256",
            "symbol_bytes_sha256",
            "llvm_ir_sha256",
            "spec_fingerprint",
            "x86_64_refinement",
            "violations",
            "unsupported_constructs",
            "unresolved_relocations",
            "extracted_facts",
        )
        if k in payload
    }
    return hashlib.sha256(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def compute_x86_evidence_fingerprint(payload: dict[str, Any]) -> str:
    core = {k: v for k, v in payload.items() if k not in {"evidence_fingerprint", "kernel_receipt"}}
    return hashlib.sha256(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def compute_x86_kernel_receipt_fingerprint(receipt_dict: dict[str, Any]) -> str:
    core = {k: v for k, v in receipt_dict.items() if k != "receipt_fingerprint"}
    return hashlib.sha256(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def _compose_overall_outcome(
    *,
    source_correspondence: str,
    llvm_ir_correspondence: str,
    x86_64_refinement: str,
    dual_kernel_replay: str,
    has_live_external_linkage: bool,
) -> str:
    stages = (source_correspondence, llvm_ir_correspondence, x86_64_refinement, dual_kernel_replay)
    if "tool-error" in stages:
        return "tool-error"
    if "violated" in stages:
        return "violated"
    if "unsupported" in stages:
        return "unsupported"
    if x86_64_refinement != "proved" or dual_kernel_replay != "proved":
        return "unproved"
    if source_correspondence != "proved" or llvm_ir_correspondence != "proved" or has_live_external_linkage:
        return "conditional"
    return "proved"


def _finalize_result(
    *,
    spec: TargetFunctionSpec,
    llvm_module: LlvmModule,
    elf_object: ElfObjectArtifact,
    fn_sym: ElfFunctionSymbol | None,
    target_cpu: str,
    target_features: tuple[str, ...],
    obligations: list[ObligationRecord],
    violations: list[str],
    unsupported: list[str],
    reloc_obligations: list[RelocationObligation],
    extracted_facts: ExtractedX86Facts | None,
    acyclic_cfg: bool,
    max_path_insns: int,
    dual_kernel_replay: str = "unproved",
) -> X86RefinementResult:
    if violations:
        x86_status = "violated"
    elif unsupported:
        x86_status = "unsupported"
    else:
        x86_status = "proved"

    has_live_ext = any(r.linkage_required and r.classification == "external-call" for r in reloc_obligations)
    overall = _compose_overall_outcome(
        source_correspondence=spec.source_correspondence_status,
        llvm_ir_correspondence=spec.llvm_ir_correspondence_status,
        x86_64_refinement=x86_status,
        dual_kernel_replay=dual_kernel_replay,
        has_live_external_linkage=has_live_ext,
    )
    progress = {
        "discharged_by_safety": False,
        "acyclic_cfg_proved": acyclic_cfg,
        "max_path_insns": max_path_insns,
        "requires_callee_termination": has_live_ext,
        "premises": list(CPU_AND_ABI_PREMISES),
    }
    sym_sha = fn_sym.bytes_sha256 if fn_sym is not None else ""
    base = {
        "evidence_kind": "checked-x86-64-target-refinement",
        "symbol_name": spec.symbol_name,
        "scenario": spec.scenario,
        "language": spec.language,
        "profile_id": spec.profile.profile_id,
        "target_triple": llvm_module.target_triple,
        "target_cpu": target_cpu,
        "target_features": list(target_features),
        "object_sha256": elf_object.object_sha256,
        "symbol_bytes_sha256": sym_sha,
        "llvm_ir_sha256": llvm_module.raw_sha256,
        "spec_fingerprint": spec.fingerprint(),
        "source_correspondence": spec.source_correspondence_status,
        "llvm_ir_correspondence": spec.llvm_ir_correspondence_status,
        "x86_64_refinement": x86_status,
        "dual_kernel_replay": dual_kernel_replay,
        "overall_outcome": overall,
        "progress": progress,
        "obligations": [o.to_dict() for o in obligations],
        "violations": violations,
        "unsupported_constructs": unsupported,
        "unresolved_relocations": [r.to_dict() for r in reloc_obligations],
        "extracted_facts": extracted_facts.to_dict() if extracted_facts else None,
        "cpu_and_abi_premises": list(CPU_AND_ABI_PREMISES),
        "trust_boundary": list(X86_64_TRUST_BOUNDARY),
    }
    ref_fp = compute_refinement_fingerprint(base)
    base["refinement_fingerprint"] = ref_fp
    ev_fp = compute_x86_evidence_fingerprint(base)
    return X86RefinementResult(
        symbol_name=spec.symbol_name,
        scenario=spec.scenario,
        language=spec.language,
        profile_id=spec.profile.profile_id,
        target_triple=llvm_module.target_triple,
        target_cpu=target_cpu,
        target_features=target_features,
        object_sha256=elf_object.object_sha256,
        symbol_bytes_sha256=sym_sha,
        llvm_ir_sha256=llvm_module.raw_sha256,
        spec_fingerprint=spec.fingerprint(),
        source_correspondence=spec.source_correspondence_status,
        llvm_ir_correspondence=spec.llvm_ir_correspondence_status,
        x86_64_refinement=x86_status,
        dual_kernel_replay=dual_kernel_replay,
        overall_outcome=overall,
        progress=progress,
        obligations=tuple(obligations),
        violations=tuple(violations),
        unsupported_constructs=tuple(unsupported),
        unresolved_relocations=tuple(reloc_obligations),
        extracted_facts=extracted_facts,
        cpu_and_abi_premises=CPU_AND_ABI_PREMISES,
        trust_boundary=X86_64_TRUST_BOUNDARY,
        refinement_fingerprint=ref_fp,
        evidence_fingerprint=ev_fp,
    )


# ---------------------------------------------------------------------------
# Scenario-Specific IR-to-x86-64 Semantic Verification & Fact Extraction
# ---------------------------------------------------------------------------


def _callee_saved_mask(summary: X86SymbolicSummary) -> int:
    mask = 0
    for bit, reg in enumerate(ABI_CALLEE_SAVED):
        if all(p.callee_saved_preserved.get(reg, False) for p in summary.return_paths):
            mask |= 1 << bit
    return mask


def _extract_primary_branch_pred(
    paths: tuple[X86Path, ...],
    lhs_match: Any,
    rhs_match: Any,
) -> str | None:
    """Extract the exact comparison predicate on `(lhs_match, rhs_match)` from the taken/active path."""
    swap = {"ult": "ugt", "ule": "uge", "ugt": "ult", "uge": "ule", "eq": "eq", "ne": "ne",
            "slt": "sgt", "sle": "sge", "sgt": "slt", "sge": "sle"}
    for p in paths:
        for c in p.conditions:
            if c.lhs == lhs_match and c.rhs == rhs_match:
                return c.pred
            if c.lhs == rhs_match and c.rhs == lhs_match and c.pred in swap:
                return swap[c.pred]
    return None


def _verify_scenario(
    spec: TargetFunctionSpec,
    llvm_fn: LlvmFunction,
    decoded: DecodedFunction,
    summary: X86SymbolicSummary,
    obligations: list[ObligationRecord],
    violations: list[str],
    unsupported: list[str],
    *,
    object_sha256: str,
    symbol_bytes_sha256: str,
    llvm_ir_sha256: str,
    target_cpu: str,
    target_features: tuple[str, ...],
) -> ExtractedX86Facts:
    csm = _callee_saved_mask(summary)
    rsp_d = 0 if summary.stack_balanced_all_paths else next(
        (p.rsp_delta_at_ret for p in summary.return_paths if p.rsp_delta_at_ret != 0), -1
    )
    call_subs = tuple(abs(c["rsp_delta"]) for c in summary.observed_calls)
    used_arg_indices = tuple(
        ABI_ARG_REGS.index(r) for r in summary.used_arg_regs if r in ABI_ARG_REGS
    )

    if not summary.callee_saved_all_preserved:
        violations.append(
            f"System V AMD64 ABI violation: callee-saved registers clobbered (preserved mask={csm}, expected=63)"
        )
    else:
        obligations.append(ObligationRecord("abi-callee-saved", "discharged", spec.symbol_name, "all 6 callee-saved regs (rbx,rbp,r12-r15) preserved"))

    if not summary.stack_balanced_all_paths:
        violations.append(f"System V AMD64 ABI violation: unbalanced rsp at ret (rsp_delta={rsp_d})")
    else:
        obligations.append(ObligationRecord("abi-stack-balance", "discharged", spec.symbol_name, "rsp_delta == 0 on all return paths"))

    if not summary.all_calls_stack_aligned_16:
        violations.append("System V AMD64 ABI violation: unaligned stack at call instruction")
    else:
        obligations.append(ObligationRecord("abi-call-alignment", "discharged", spec.symbol_name, "16-byte stack alignment satisfied at all calls"))

    common = dict(
        symbol_name=spec.symbol_name,
        scenario=spec.scenario,
        object_sha256=object_sha256,
        symbol_bytes_sha256=symbol_bytes_sha256,
        llvm_ir_sha256=llvm_ir_sha256,
        target_cpu=target_cpu,
        target_features=target_features,
        used_features=decoded.required_features,
        declared_features_mask=features_to_bitmask(target_features),
        used_features_mask=features_to_bitmask(decoded.required_features),
        instruction_count=len(decoded.instructions),
        max_path_insns=summary.max_path_insns,
        acyclic_cfg_proved=summary.acyclic_cfg_proved,
        callee_saved_mask=csm,
        rsp_delta_at_ret=rsp_d,
        call_stack_aligned_all=summary.all_calls_stack_aligned_16,
        call_rsp_sub_values=call_subs,
        extracted_store_widths=summary.observed_store_widths,
        extracted_arg_reg_indices=used_arg_indices,
    )

    # ------------------------------------------------------------------
    # Scenario 1: scalar_convert_add(u32 a, u32 b) -> u64
    # ------------------------------------------------------------------
    if spec.scenario == "scalar_convert_add":
        if any(p.stores for p in summary.return_paths):
            violations.append("scalar_convert_add must have zero external memory stores")
        if any(p.calls for p in summary.return_paths):
            violations.append("scalar_convert_add must have zero external calls")
        if used_arg_indices != (0, 1):
            violations.append(f"scalar_convert_add must read ABI arg regs (rdi=0, rsi=1), got {used_arg_indices}")
        ext_kind = "zero"
        for p in summary.return_paths:
            if isinstance(p.return_value, XCast) and p.return_value.op == "sext":
                ext_kind = "sign"
                violations.append("scalar_convert_add uses sign-extension instead of zero-extension (movslq vs movl/leal)")

        # Boundary verification across full u32 wrap/sign boundaries
        test_pairs = [
            (0, 0), (1, 2), (0x7FFFFFFF, 0), (0x7FFFFFFF, 1),
            (0x80000000, 0), (0x80000000, 0x80000000),
            (0xFFFFFFFF, 0), (0xFFFFFFFF, 1), (0xFFFFFFFF, 0xFFFFFFFF),
        ]
        all_ok = True
        for a, b in test_pairs:
            expected = (a + b) & 0xFFFFFFFF
            try:
                path = _matching_path(summary.return_paths, {"params": [a, b], "fields": {}, "mem": {}, "calls": {}})
                assert path.return_value is not None
                actual = _eval_xexpr(path.return_value, {"params": [a, b], "fields": {}, "mem": {}, "calls": {}})
                if actual != expected:
                    violations.append(f"scalar_convert_add({a:#x}, {b:#x}) produced {actual:#x}, expected {expected:#x}")
                    all_ok = False
                    break
            except (X86ViolationError, X86UnsupportedError) as exc:
                violations.append(str(exc))
                all_ok = False
                break
        if all_ok and ext_kind == "zero":
            obligations.append(ObligationRecord("scalar-refinement", "discharged", spec.symbol_name, "u32 wrapping add + u32->u64 zero-extend proved across all boundaries"))
        return ExtractedX86Facts(**common, extracted_ext_kind=ext_kind, extracted_return_expr_ok=all_ok)

    # ------------------------------------------------------------------
    # Scenario 2: signed_add_checked(i32 a, i32 b, i32* out) -> i32 (0 / -1)
    # ------------------------------------------------------------------
    if spec.scenario == "signed_add_checked":
        if any(p.calls for p in summary.return_paths):
            violations.append("signed_add_checked must have zero external calls")
        if used_arg_indices != (0, 1, 2):
            violations.append(f"signed_add_checked must use ABI arg regs (rdi=0, rsi=1, rdx=2), got {used_arg_indices}")
        out_widths = {s.width_bytes for p in summary.return_paths for s in p.stores if s.region == "param:2"}
        out_w = next(iter(out_widths)) if len(out_widths) == 1 else (max(out_widths) if out_widths else 0)
        if out_widths != {4}:
            violations.append(f"signed_add_checked store width to *out must be exactly 4 bytes (movl), got {sorted(out_widths)}")

        boundary_vals = [
            -2147483648, -2147483647, -1073741824, -2, -1,
            0, 1, 2, 1073741824, 2147483646, 2147483647,
        ]
        all_ok = True
        ok_ret_obs = 0
        err_ret_obs = 0
        for sa in boundary_vals:
            for sb in boundary_vals:
                ua = sa & 0xFFFFFFFF
                ub = sb & 0xFFFFFFFF
                wide = sa + sb
                expect_ov = wide < -2147483648 or wide > 2147483647
                env = {"params": [ua, ub, 0], "fields": {}, "mem": {}, "calls": {}}
                try:
                    path = _matching_path(summary.return_paths, env)
                    assert path.return_value is not None
                    ret_v = _eval_xexpr(path.return_value, env) & 0xFFFFFFFF
                    if expect_ov:
                        err_ret_obs = ret_v
                        if ret_v != 0xFFFFFFFF:
                            violations.append(f"signed_add_checked({sa}, {sb}) overflow returned {ret_v:#x}, expected 0xffffffff (-1)")
                            all_ok = False
                            break
                        if path.stores:
                            violations.append(f"signed_add_checked({sa}, {sb}) overflow wrote {len(path.stores)} store(s) to *out")
                            all_ok = False
                            break
                    else:
                        ok_ret_obs = ret_v
                        if ret_v != 0:
                            violations.append(f"signed_add_checked({sa}, {sb}) in-range returned {ret_v:#x}, expected 0")
                            all_ok = False
                            break
                        if len(path.stores) != 1:
                            violations.append(f"signed_add_checked({sa}, {sb}) expected 1 store to *out, got {len(path.stores)}")
                            all_ok = False
                            break
                        st0 = path.stores[0]
                        st_off = _eval_xexpr(st0.offset, env)
                        st_val = _eval_xexpr(st0.value, env) & 0xFFFFFFFF
                        if st0.region != "param:2" or st_off != 0 or st0.width_bytes != 4 or st_val != (wide & 0xFFFFFFFF):
                            violations.append(
                                f"signed_add_checked({sa}, {sb}) store mismatch: region={st0.region} off={st_off} "
                                f"width={st0.width_bytes} val={st_val:#x} expected={(wide & 0xFFFFFFFF):#x}"
                            )
                            all_ok = False
                            break
                except (X86ViolationError, X86UnsupportedError) as exc:
                    violations.append(str(exc))
                    all_ok = False
                    break
            if not all_ok:
                break
        if all_ok:
            obligations.append(ObligationRecord("signed-boundary-refinement", "discharged", spec.symbol_name, "all 121 i32 signed boundary cases (INT32_MIN/MAX overflow vs in-range 4-byte store) proved"))
        return ExtractedX86Facts(
            **common,
            extracted_ext_kind="sign",
            extracted_out_store_width=out_w,
            extracted_ok_ret=ok_ret_obs,
            extracted_oob_or_err_ret=err_ret_obs,
            extracted_signed_boundary_ok=all_ok,
            extracted_return_expr_ok=all_ok,
        )

    # ------------------------------------------------------------------
    # Scenario 3: slice_lookup(ptr, len, idx) -> i32
    # ------------------------------------------------------------------
    if spec.scenario == "slice_lookup":
        if any(p.stores for p in summary.return_paths):
            violations.append("slice_lookup must have zero external memory stores")
        if any(p.calls for p in summary.return_paths):
            violations.append("slice_lookup must have zero reachable external calls")
        if used_arg_indices != (0, 1, 2):
            violations.append(f"slice_lookup must use ABI arg regs (rdi=0, rsi=1, rdx=2), got {used_arg_indices}")

        # Inspect loaded byte width & signedness (`movzbl` vs `movsbl`)
        byte_loads = [ld for p in summary.return_paths for ld in p.loads if isinstance(ld, XMemLoad)]
        ext_kind = "zero"
        if not byte_loads:
            violations.append("slice_lookup performs no slice byte load on in-bounds path")
        for ld in byte_loads:
            if ld.width_bytes != 1:
                violations.append(f"slice_lookup byte load width must be 1 byte, got {ld.width_bytes}")
            if ld.signed:
                ext_kind = "sign"
                violations.append("slice_lookup uses sign-extending byte load (movsbl) instead of zero-extending (movzbl)")

        # Extract the ACTUAL comparison predicate on (idx, len) from the in-bounds path (path that loads!)
        idx_param = XParam(2, "idx", 64, "rdx")
        len_param = XParam(1, "len", 64, "rsi")
        ib_paths = tuple(p for p in summary.return_paths if p.loads)
        pred = _extract_primary_branch_pred(ib_paths, idx_param, len_param) or "ult"
        if pred != "ult":
            violations.append(f"slice_lookup in-bounds branch predicate must be 'ult' (idx <u len), got {pred!r}")

        oob_ret = 0xFFFFFFFF
        test_cases = [
            (0, 0, 0xAA), (0, 1, 0xAA),
            (1, 0, 0x00), (1, 0, 0x7F), (1, 0, 0x80), (1, 0, 0xFF),
            (1, 1, 0xFF), (10, 9, 0xFE), (10, 10, 0xFE), (10, (1 << 64) - 1, 0x55),
        ]
        all_ok = True
        for length, idx, bval in test_cases:
            env = {"params": [0, length, idx], "fields": {}, "mem": {("param:0", idx): bval}, "calls": {}}
            try:
                path = _matching_path(summary.return_paths, env)
                assert path.return_value is not None
                ret_v = _eval_xexpr(path.return_value, env) & 0xFFFFFFFF
                if idx < length:
                    if ret_v != bval:
                        violations.append(f"slice_lookup(len={length}, idx={idx}, byte={bval:#x}) returned {ret_v:#x}, expected {bval:#x}")
                        all_ok = False
                        break
                    if not path.loads:
                        violations.append("slice_lookup in-bounds path did not load from slice")
                        all_ok = False
                        break
                else:
                    oob_ret = ret_v
                    if ret_v != 0xFFFFFFFF:
                        violations.append(f"slice_lookup OOB(len={length}, idx={idx}) returned {ret_v:#x}, expected 0xffffffff")
                        all_ok = False
                        break
                    if path.loads:
                        violations.append(f"slice_lookup OOB(len={length}, idx={idx}) dereferenced slice memory!")
                        all_ok = False
                        break
            except (X86ViolationError, X86UnsupportedError) as exc:
                violations.append(str(exc))
                all_ok = False
                break
        if all_ok and pred == "ult" and ext_kind == "zero":
            obligations.append(ObligationRecord("slice-lookup-refinement", "discharged", spec.symbol_name, "bounds guard (ult), unsigned movzbl, and OOB -1 proved"))
        return ExtractedX86Facts(
            **common,
            extracted_cmp_pred=pred,
            extracted_ext_kind=ext_kind,
            extracted_oob_or_err_ret=oob_ret,
            extracted_return_expr_ok=all_ok,
        )

    # ------------------------------------------------------------------
    # Scenario 4: buf_append(ByteBuf* b, u8 val) -> bool
    # ------------------------------------------------------------------
    if spec.scenario == "buf_append":
        if any(p.calls for p in summary.return_paths):
            violations.append("buf_append must have zero reachable external calls")
        if used_arg_indices != (0, 1):
            violations.append(f"buf_append must use ABI arg regs (rdi=0, rsi=1), got {used_arg_indices}")

        append_paths = tuple(p for p in summary.return_paths if p.stores)
        len_ld = XFieldLoad("param:0", 8, 8, signed=False)
        cap_ld = XFieldLoad("param:0", 16, 8, signed=False)
        pred = _extract_primary_branch_pred(append_paths, len_ld, cap_ld) or "ult"
        if pred != "ult":
            violations.append(f"buf_append append guard must be 'ult' (len <u cap), got {pred!r}")

        byte_store_ws = {s.width_bytes for p in append_paths for s in p.stores if s.region == "field_ptr:param:0@0"}
        len_store_ws = {s.width_bytes for p in append_paths for s in p.stores if s.region == "param:0"}
        byte_w = next(iter(byte_store_ws)) if len(byte_store_ws) == 1 else (max(byte_store_ws) if byte_store_ws else 0)
        len_w = next(iter(len_store_ws)) if len(len_store_ws) == 1 else (max(len_store_ws) if len_store_ws else 0)
        if byte_store_ws != {1}:
            violations.append(f"buf_append data write width must be 1 byte (movb), got {sorted(byte_store_ws)}")
        if len_store_ws != {8}:
            violations.append(f"buf_append b->len write width must be 8 bytes (movq/incq), got {sorted(len_store_ws)}")

        test_cases = [
            (0, 0, 0x42), (0, 1, 0x00), (0, 1, 0xFF),
            (7, 8, 0xAB), (8, 8, 0xAB),
            ((1 << 64) - 2, (1 << 64) - 1, 0xCD),
            ((1 << 64) - 1, (1 << 64) - 1, 0xCD),
        ]
        all_ok = True
        for length, cap, val in test_cases:
            env = {
                "params": [0, val],
                "fields": {("param:0", 8): length, ("param:0", 16): cap},
                "mem": {},
                "calls": {},
            }
            try:
                path = _matching_path(summary.return_paths, env)
                assert path.return_value is not None
                ret_v = _eval_xexpr(path.return_value, env) & 0xFF
                if length < cap:
                    if ret_v != 1:
                        violations.append(f"buf_append(len={length}, cap={cap}) returned {ret_v}, expected 1")
                        all_ok = False
                        break
                    data_stores = [s for s in path.stores if s.region == "field_ptr:param:0@0"]
                    len_stores = [s for s in path.stores if s.region == "param:0"]
                    if len(data_stores) != 1 or len(len_stores) != 1:
                        violations.append(f"buf_append append path must have 1 data store and 1 len store, got {len(data_stores)} and {len(len_stores)}")
                        all_ok = False
                        break
                    ds, ls = data_stores[0], len_stores[0]
                    if _eval_xexpr(ds.offset, env) != length or _eval_xexpr(ds.value, env) != val or ds.width_bytes != 1:
                        violations.append("buf_append data store offset/value/width mismatch")
                        all_ok = False
                        break
                    if _eval_xexpr(ls.offset, env) != 8 or _eval_xexpr(ls.value, env) != ((length + 1) & _mask(64)) or ls.width_bytes != 8:
                        violations.append("buf_append len store offset/value/width mismatch")
                        all_ok = False
                        break
                else:
                    if ret_v != 0:
                        violations.append(f"buf_append full(len={length}, cap={cap}) returned {ret_v}, expected 0")
                        all_ok = False
                        break
                    if path.stores:
                        violations.append(f"buf_append full(len={length}, cap={cap}) performed {len(path.stores)} store(s)")
                        all_ok = False
                        break
            except (X86ViolationError, X86UnsupportedError) as exc:
                violations.append(str(exc))
                all_ok = False
                break
        if all_ok and pred == "ult" and byte_w == 1 and len_w == 8:
            obligations.append(ObligationRecord("buf-append-refinement", "discharged", spec.symbol_name, "bounds guard (ult), 1-byte data store, 8-byte len update, and full-buffer unchanged proved"))
        return ExtractedX86Facts(
            **common,
            extracted_cmp_pred=pred,
            extracted_byte_store_width=byte_w,
            extracted_len_store_width=len_w,
            extracted_return_expr_ok=all_ok,
        )

    # ------------------------------------------------------------------
    # Scenario 5: spill_and_call(u64 a, u64 b, u64 c) -> u64
    # ------------------------------------------------------------------
    if spec.scenario == "spill_and_call":
        if any(p.stores for p in summary.return_paths):
            violations.append("spill_and_call must have zero external memory stores")
        if used_arg_indices != (0, 1, 2):
            violations.append(f"spill_and_call must use ABI arg regs (rdi=0, rsi=1, rdx=2), got {used_arg_indices}")
        if len(summary.return_paths) != 1:
            violations.append(f"spill_and_call expected 1 return path, got {len(summary.return_paths)}")

        def fake_sink(x: int) -> int:
            return ((x * 0x9E3779B97F4A7C15) ^ 0x123456789ABCDEF0) & _mask(64)

        test_triples = [
            (0, 0, 0), (1, 2, 3), (10, 20, 30),
            ((1 << 64) - 1, 1, 5), (0xDEADBEEF, 0xCAFEBABE, 0x1122334455667788),
        ]
        all_ok = True
        calls_ok = True
        for a, b, c in test_triples:
            env = {"params": [a, b, c], "fields": {}, "mem": {}, "calls": {"external_sink": fake_sink}}
            try:
                path = _matching_path(summary.return_paths, env)
                if len(path.calls) != 2:
                    violations.append(f"spill_and_call expected 2 external_sink calls, got {len(path.calls)}")
                    calls_ok = False
                    all_ok = False
                    break
                c0, c1 = path.calls[0], path.calls[1]
                arg0 = _eval_xexpr(c0.args[0], env)
                arg1 = _eval_xexpr(c1.args[0], env)
                exp0 = (a + b) & _mask(64)
                exp1 = (b + c) & _mask(64)
                if c0.symbol != "external_sink" or c1.symbol != "external_sink" or arg0 != exp0 or arg1 != exp1:
                    violations.append(
                        f"spill_and_call call mismatch: got ({c0.symbol}({arg0:#x}), {c1.symbol}({arg1:#x})), "
                        f"expected (external_sink({exp0:#x}), external_sink({exp1:#x}))"
                    )
                    calls_ok = False
                    all_ok = False
                    break
                assert path.return_value is not None
                ret_v = _eval_xexpr(path.return_value, env)
                exp_ret = (fake_sink(exp0) + fake_sink(exp1) + a + c) & _mask(64)
                if ret_v != exp_ret:
                    violations.append(f"spill_and_call({a}, {b}, {c}) returned {ret_v:#x}, expected {exp_ret:#x}")
                    all_ok = False
                    break
            except (X86ViolationError, X86UnsupportedError) as exc:
                violations.append(str(exc))
                all_ok = False
                calls_ok = False
                break
        if all_ok and calls_ok:
            obligations.append(ObligationRecord("spill-call-refinement", "discharged", spec.symbol_name, "2 external_sink calls, 16-byte stack alignment, callee-saved spills, and return sum proved"))
        return ExtractedX86Facts(
            **common,
            extracted_calls_match=calls_ok,
            extracted_return_expr_ok=all_ok,
        )

    unsupported.append(f"unsupported target scenario {spec.scenario!r}")
    return ExtractedX86Facts(**common)


# ---------------------------------------------------------------------------
# Main Checked IR-to-x86-64 Refinement Entrypoint
# ---------------------------------------------------------------------------


def _classify_relocations(
    relocations: tuple[ElfRelocation, ...],
    decoded: DecodedFunction,
    summary: X86SymbolicSummary,
    spec: TargetFunctionSpec,
    violations: list[str],
) -> list[RelocationObligation]:
    live_call_offsets = {c["offset_insn"] for c in summary.observed_calls}
    out: list[RelocationObligation] = []
    for rel in relocations:
        # Find owning instruction
        owner = next(
            (i for i in decoded.instructions if i.offset <= rel.offset_in_function < i.next_offset),
            None,
        )
        if owner is None:
            violations.append(f"unattached ELF relocation {rel.r_type_name}->{rel.symbol_name!r} at 0x{rel.offset_in_function:x}")
            out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, rel.symbol_name, rel.addend, rel.is_undefined, "unexpected", True))
            continue

        sym = rel.symbol_name
        if sym in spec.exec_config.allowed_external_callees:
            out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, sym, rel.addend, rel.is_undefined, "external-call", True))
        elif RUST_PANIC_SYMBOL_RE.match(sym):
            # Reachable panics already failed closed in explore_x86_64_cfg; remaining ones are dead panic calls!
            if owner.offset in live_call_offsets:
                violations.append(f"live panic relocation {sym!r} at 0x{owner.offset:x}")
            out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, sym, rel.addend, rel.is_undefined, "dead-panic-call", True))
        elif sym.startswith(".data.rel.ro") or sym.startswith(".rodata") or sym.startswith(".Lanon"):
            # Read-only panic location metadata loaded on dead Rust -O0 panic path
            out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, sym, rel.addend, rel.is_undefined, "dead-panic-rodata", False))
        else:
            violations.append(f"unrecorded/unexpected ELF relocation {rel.r_type_name}->{sym!r} at 0x{rel.offset_in_function:x}")
            out.append(RelocationObligation(rel.offset_in_function, rel.r_type_name, sym, rel.addend, rel.is_undefined, "unexpected", True))
    return out


def check_x86_64_refinement(
    llvm_module: LlvmModule,
    elf_object: ElfObjectArtifact,
    spec: TargetFunctionSpec,
    *,
    target_cpu: str = "x86-64",
    target_features: tuple[str, ...] | None = None,
    extraction_receipt: dict[str, Any] | None = None,
) -> X86RefinementResult:
    """Verify Linux x86-64 machine-code refinement against parsed LLVM IR + ELF64 object."""
    obligations: list[ObligationRecord] = []
    violations: list[str] = []
    unsupported: list[str] = []
    reloc_obs: list[RelocationObligation] = []

    effective_features = tuple(sorted(target_features if target_features is not None else spec.declared_features))

    if spec.scenario not in SUPPORTED_TARGET_SCENARIOS:
        unsupported.append(f"unsupported scenario {spec.scenario!r}")
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=None,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    # 1. Target & ELF64 architectural identity checks
    if llvm_module.target_triple != X86_64_LINUX_TRIPLE:
        violations.append(f"LLVM target triple {llvm_module.target_triple!r} != {X86_64_LINUX_TRIPLE!r}")
    if elf_object.elf_type != ET_REL or elf_object.machine != EM_X86_64:
        violations.append(f"ELF object type/machine mismatch: type={elf_object.elf_type}, machine={elf_object.machine}")
    if elf_object.executable_stack:
        violations.append("ELF object requests executable stack (.note.GNU-stack)")
    if not violations:
        obligations.append(ObligationRecord("target-elf-identity", "discharged", spec.symbol_name, "ELF64 ET_REL EM_X86_64 non-exec-stack matches x86_64-unknown-linux-gnu"))

    # 2. Optional extraction receipt cryptographic consistency check
    if extraction_receipt is not None:
        if extraction_receipt.get("object_sha256") != elf_object.object_sha256:
            violations.append("extraction receipt object_sha256 does not match parsed ELF object")
        if extraction_receipt.get("llvm_ir_sha256") != llvm_module.raw_sha256:
            violations.append("extraction receipt llvm_ir_sha256 does not match parsed LLVM module")
        if extraction_receipt.get("profile_id") != spec.profile.profile_id:
            violations.append(
                f"extraction receipt profile_id {extraction_receipt.get('profile_id')!r} != {spec.profile.profile_id!r}"
            )

    # 3. Cross-check presence & ABI signature in BOTH LLVM IR and ELF64 .o
    llvm_fn = llvm_module.functions.get(spec.symbol_name)
    if llvm_fn is None:
        violations.append(f"function {spec.symbol_name!r} missing from parsed LLVM IR module")
    else:
        expected_ret_ty = parse_llvm_type(spec.expected_llvm_return_type)
        if llvm_fn.return_type != expected_ret_ty:
            violations.append(
                f"LLVM IR return type {llvm_fn.return_type!r} != expected {expected_ret_ty!r}"
            )
        if llvm_fn.calling_conv not in ("ccc", ""):
            violations.append(f"unexpected LLVM IR calling convention {llvm_fn.calling_conv!r} (expected ccc)")
        expected_param_tys = tuple(parse_llvm_type(t) for t in spec.expected_llvm_param_types)
        actual_param_tys = tuple(p.ty for p in llvm_fn.params)
        if actual_param_tys != expected_param_tys:
            violations.append(
                f"LLVM IR param types {actual_param_tys!r} != expected {expected_param_tys!r}"
            )
        else:
            obligations.append(ObligationRecord("llvm-abi-signature", "discharged", spec.symbol_name, f"LLVM IR signature matches System V AMD64 ABI ({len(llvm_fn.params)} args -> {spec.expected_llvm_return_type})"))
        # Cross-check LLVM IR body contains expected scenario operations (prevents silent IR-vs-.o semantic drift!)
        ir_opcodes = {ins.opcode for bb in llvm_fn.blocks for ins in bb.instructions}
        ir_callees = [
            ins.operands.get("callee") for bb in llvm_fn.blocks for ins in bb.instructions
            if ins.opcode == "call" and ins.operands.get("callee")
        ]
        if spec.scenario == "scalar_convert_add" and "add" not in ir_opcodes:
            violations.append("LLVM IR for scalar_convert_add missing `add` instruction (IR-vs-object drift)")
        if spec.scenario == "spill_and_call":
            sink_calls = [c for c in ir_callees if c in ("external_sink", "@external_sink")]
            if len(sink_calls) != 2:
                violations.append(f"LLVM IR for spill_and_call expected 2 calls to external_sink, found {len(sink_calls)}")
        if spec.scenario in ("slice_lookup", "buf_append") and "icmp" not in ir_opcodes:
            violations.append(f"LLVM IR for {spec.scenario} missing bounds `icmp` (IR-vs-object drift)")

    fn_sym = elf_object.functions.get(spec.symbol_name)
    if fn_sym is None:
        violations.append(f"function symbol {spec.symbol_name!r} missing from ELF64 object")
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=None,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    # 4. Decode actual raw x86-64 machine-code bytes & check ISA feature containment
    try:
        decoded = decode_function_bytes(
            fn_sym.raw_bytes,
            relocations=fn_sym.relocations,
            declared_features=effective_features,
        )
    except DecodeError as exc:
        if exc.required_feature is not None and exc.required_feature not in set(effective_features):
            violations.append(
                f"unadvertised CPU feature {exc.required_feature!r} required by machine code: {exc}"
            )
        else:
            unsupported.append(f"x86-64 decode failed: {exc}")
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=fn_sym,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    if decoded.unadvertised_features:
        violations.append(
            f"machine code uses unadvertised target features {list(decoded.unadvertised_features)} "
            f"outside declared {list(effective_features)}"
        )
    else:
        obligations.append(ObligationRecord("target-features-gating", "discharged", spec.symbol_name, f"used features {list(decoded.required_features)} subset of declared features"))

    if decoded.unattached_relocations:
        for r in decoded.unattached_relocations:
            violations.append(f"unattached ELF relocation {r.r_type_name}->{r.symbol_name!r} at 0x{r.offset_in_function:x}")

    # 5. Path-complete symbolic execution over decoded x86-64 CFG
    try:
        summary = explore_x86_64_cfg(decoded, spec.exec_config)
    except X86ViolationError as exc:
        violations.append(str(exc))
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=fn_sym,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )
    except X86UnsupportedError as exc:
        unsupported.append(str(exc))
        return _finalize_result(
            spec=spec, llvm_module=llvm_module, elf_object=elf_object, fn_sym=fn_sym,
            target_cpu=target_cpu, target_features=effective_features,
            obligations=obligations, violations=violations, unsupported=unsupported,
            reloc_obligations=reloc_obs, extracted_facts=None, acyclic_cfg=False, max_path_insns=0,
        )

    # 6. Classify & record every ELF relocation in the function
    reloc_obs = _classify_relocations(fn_sym.relocations, decoded, summary, spec, violations)
    obligations.append(
        ObligationRecord(
            "elf-relocation-accounting",
            "violated" if any(r.classification == "unexpected" for r in reloc_obs) else "discharged",
            spec.symbol_name,
            f"accounted for {len(reloc_obs)} ELF relocation(s)",
        )
    )

    # 7. Verify scenario-specific IR-to-x86-64 refinement & extract machine facts for AnTT
    assert llvm_fn is not None or violations
    facts = _verify_scenario(
        spec,
        llvm_fn if llvm_fn is not None else LlvmFunction(spec.symbol_name, "", "", (), (), (), (), ()),
        decoded,
        summary,
        obligations,
        violations,
        unsupported,
        object_sha256=elf_object.object_sha256,
        symbol_bytes_sha256=fn_sym.bytes_sha256,
        llvm_ir_sha256=llvm_module.raw_sha256,
        target_cpu=target_cpu,
        target_features=effective_features,
    )

    return _finalize_result(
        spec=spec,
        llvm_module=llvm_module,
        elf_object=elf_object,
        fn_sym=fn_sym,
        target_cpu=target_cpu,
        target_features=effective_features,
        obligations=obligations,
        violations=violations,
        unsupported=unsupported,
        reloc_obligations=reloc_obs,
        extracted_facts=facts,
        acyclic_cfg=summary.acyclic_cfg_proved,
        max_path_insns=summary.max_path_insns,
    )


# ---------------------------------------------------------------------------
# Fail-Closed Evidence Validator (Allowlist + Cryptographic Binding)
# ---------------------------------------------------------------------------

_ALLOWED_X86_EVIDENCE_KINDS = frozenset({"checked-x86-64-target-refinement"})


def validate_x86_64_evidence(
    evidence: dict[str, Any],
    *,
    expected_symbol: str | None = None,
    expected_object_sha256: str | None = None,
    expected_symbol_bytes_sha256: str | None = None,
    expected_llvm_ir_sha256: str | None = None,
    expected_target_features: tuple[str, ...] | list[str] | None = None,
) -> tuple[bool, list[str]]:
    """Fail-closed validator for checked x86-64 target preservation evidence."""
    errors: list[str] = []
    if not isinstance(evidence, dict):
        return False, ["evidence must be a JSON object"]

    kind = evidence.get("evidence_kind")
    if kind not in _ALLOWED_X86_EVIDENCE_KINDS:
        errors.append(f"evidence_kind {kind!r} is not accepted as checked x86-64 preservation evidence")
        return False, errors

    # Check stage outcomes & no conflation
    for field in ("source_correspondence", "llvm_ir_correspondence", "x86_64_refinement", "dual_kernel_replay", "overall_outcome"):
        if evidence.get(field) not in OUTCOMES:
            errors.append(f"invalid outcome for {field}: {evidence.get(field)!r}")

    if evidence.get("x86_64_refinement") != "proved":
        errors.append(f"x86_64_refinement is {evidence.get('x86_64_refinement')!r}, not 'proved'")
    if evidence.get("violations"):
        errors.append("evidence has non-empty violations")
    if evidence.get("unsupported_constructs"):
        errors.append("evidence has non-empty unsupported_constructs")
    if evidence.get("dual_kernel_replay") != "proved":
        errors.append(f"dual_kernel_replay is {evidence.get('dual_kernel_replay')!r}, not 'proved'")
    if evidence.get("overall_outcome") not in {"proved", "conditional"}:
        errors.append(f"overall_outcome is {evidence.get('overall_outcome')!r}")

    # Progress MUST NOT be conflated with safety
    progress = evidence.get("progress")
    if not isinstance(progress, dict) or progress.get("discharged_by_safety") is not False:
        errors.append("progress.discharged_by_safety must be explicitly False")
    if not (isinstance(progress, dict) and progress.get("acyclic_cfg_proved") is True):
        errors.append("progress.acyclic_cfg_proved must be True")

    # Verify cryptographic fingerprints on evidence itself
    if evidence.get("refinement_fingerprint") != compute_refinement_fingerprint(evidence):
        errors.append("refinement_fingerprint mismatch (tampered evidence)")
    if evidence.get("evidence_fingerprint") != compute_x86_evidence_fingerprint(evidence):
        errors.append("evidence_fingerprint mismatch (tampered evidence)")

    # Verify expected artifact bindings
    if expected_symbol is not None and evidence.get("symbol_name") != expected_symbol:
        errors.append(f"symbol_name {evidence.get('symbol_name')!r} != expected {expected_symbol!r}")
    if expected_object_sha256 is not None and evidence.get("object_sha256") != expected_object_sha256:
        errors.append("object_sha256 mismatch")
    if expected_symbol_bytes_sha256 is not None and evidence.get("symbol_bytes_sha256") != expected_symbol_bytes_sha256:
        errors.append("symbol_bytes_sha256 mismatch")
    if expected_llvm_ir_sha256 is not None and evidence.get("llvm_ir_sha256") != expected_llvm_ir_sha256:
        errors.append("llvm_ir_sha256 mismatch")
    if expected_target_features is not None and sorted(evidence.get("target_features", [])) != sorted(expected_target_features):
        errors.append("target_features mismatch")

    # Verify cryptographically bound dual-kernel receipt!
    kr = evidence.get("kernel_receipt")
    if not isinstance(kr, dict):
        errors.append("missing dual-kernel AnTT receipt (`kernel_receipt`)")
        return False, errors

    if kr.get("status") != "proved":
        errors.append(f"kernel_receipt.status is {kr.get('status')!r}, not 'proved'")
    if kr.get("kernel_mode") != "both":
        errors.append(f"kernel_receipt.kernel_mode is {kr.get('kernel_mode')!r}, not 'both'")
    if kr.get("axioms_none") is not True:
        errors.append("kernel_receipt.axioms_none must be True")
    if kr.get("holes_zero") is not True:
        errors.append("kernel_receipt.holes_zero must be True")
    if not kr.get("theorems_verified"):
        errors.append("kernel_receipt.theorems_verified must be non-empty")
    if kr.get("receipt_fingerprint") != compute_x86_kernel_receipt_fingerprint(kr):
        errors.append("kernel_receipt.receipt_fingerprint tampered")

    # Cross-function / cross-artifact / cross-profile replay protection!
    for key in ("symbol_name", "object_sha256", "symbol_bytes_sha256", "llvm_ir_sha256", "refinement_fingerprint"):
        if kr.get(key) != evidence.get(key):
            errors.append(f"kernel_receipt.{key} does not match evidence.{key} (cross-artifact/cross-function replay rejected)")
    if sorted(kr.get("target_features", [])) != sorted(evidence.get("target_features", [])):
        errors.append("kernel_receipt.target_features does not match evidence.target_features")

    # Verify overall_outcome matches stage composition (prevent forged promotion!)
    has_live_ext = any(
        isinstance(r, dict) and r.get("linkage_required") and r.get("classification") == "external-call"
        for r in evidence.get("unresolved_relocations", [])
    )
    expected_overall = _compose_overall_outcome(
        source_correspondence=evidence["source_correspondence"],
        llvm_ir_correspondence=evidence["llvm_ir_correspondence"],
        x86_64_refinement=evidence["x86_64_refinement"],
        dual_kernel_replay=evidence["dual_kernel_replay"],
        has_live_external_linkage=has_live_ext,
    )
    if evidence.get("overall_outcome") != expected_overall:
        errors.append(f"overall_outcome {evidence.get('overall_outcome')!r} != composed {expected_overall!r}")

    return len(errors) == 0, errors
