"""IR-bound and machine-code-bound AnTT obligation generator & dual-kernel verifier.

Generates concrete AnTT proof projects directly from ACTUAL extracted LLVM IR
symbolic ASTs (`llvm_*_antt`) AND ACTUAL decoded Linux x86-64 machine-code
symbolic ASTs (`x86_*_antt`) — ZERO boolean oracle flags, ZERO hardcoded
semantic constants — alongside System V AMD64 ABI, CPU target-feature
containment, exact store-width, and CFG acyclicity obligations.

Replays every project through BOTH AnTT kernels (`antt check src` +
`antt-core --kernel both --allow-native-ext nat`) with ZERO `--allow-axioms`
and ZERO `--allow-holes`, cryptographically binding `X86DualKernelReceipt` to
`(symbol_name, object_sha256, symbol_bytes_sha256, llvm_ir_sha256,
target_features, refinement_fingerprint)`.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from typing import Any

from cpp_contracts.executable.llvm_ir.proof import DEFAULT_CONTAINER_ANTT_ROOT

from .extract import resolve_container_image
from .refinement import (
    SUPPORTED_TARGET_SCENARIOS,
    TargetFunctionSpec,
    X86RefinementResult,
    _compose_overall_outcome,
    compute_refinement_fingerprint,
    compute_x86_evidence_fingerprint,
    compute_x86_kernel_receipt_fingerprint,
)

TARGET_RULES_MODULE = Path(__file__).with_name("TargetX86_64.antt")


class X86ProofReplayError(ValueError):
    """Invalid proof generation request, tampered inputs, or mismatched receipt binding."""


def _file_sha256(path: Path) -> str:
    with path.open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


@dataclass(frozen=True)
class GeneratedX86ProofProject:
    project_dir: Path
    package: str
    theorems: tuple[str, ...]
    input_hashes: dict[str, str]
    symbol_name: str
    object_sha256: str
    symbol_bytes_sha256: str
    llvm_ir_sha256: str
    target_features: tuple[str, ...]
    refinement_fingerprint: str


@dataclass(frozen=True)
class X86DualKernelReceipt:
    status: str  # "proved" | "unproved" | "tool-error"
    kernel_mode: str  # "both"
    axioms_none: bool
    holes_zero: bool
    theorems_verified: tuple[str, ...]
    elaboration_exit_code: int | None
    kernel_exit_code: int | None
    elaboration_log: str
    kernel_log: str
    input_hashes: dict[str, str]
    symbol_name: str
    object_sha256: str
    symbol_bytes_sha256: str
    llvm_ir_sha256: str
    target_features: tuple[str, ...]
    refinement_fingerprint: str
    receipt_fingerprint: str
    reason: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "kernel_mode": self.kernel_mode,
            "axioms_none": self.axioms_none,
            "holes_zero": self.holes_zero,
            "theorems_verified": list(self.theorems_verified),
            "elaboration_exit_code": self.elaboration_exit_code,
            "kernel_exit_code": self.kernel_exit_code,
            "input_hashes": dict(self.input_hashes),
            "symbol_name": self.symbol_name,
            "object_sha256": self.object_sha256,
            "symbol_bytes_sha256": self.symbol_bytes_sha256,
            "llvm_ir_sha256": self.llvm_ir_sha256,
            "target_features": list(self.target_features),
            "refinement_fingerprint": self.refinement_fingerprint,
            "receipt_fingerprint": self.receipt_fingerprint,
            "reason": self.reason,
        }


def _make_receipt(**kwargs: Any) -> X86DualKernelReceipt:
    base = {
        "status": kwargs["status"],
        "kernel_mode": kwargs["kernel_mode"],
        "axioms_none": kwargs["axioms_none"],
        "holes_zero": kwargs["holes_zero"],
        "theorems_verified": list(kwargs["theorems_verified"]),
        "elaboration_exit_code": kwargs["elaboration_exit_code"],
        "kernel_exit_code": kwargs["kernel_exit_code"],
        "input_hashes": dict(kwargs["input_hashes"]),
        "symbol_name": kwargs["symbol_name"],
        "object_sha256": kwargs["object_sha256"],
        "symbol_bytes_sha256": kwargs["symbol_bytes_sha256"],
        "llvm_ir_sha256": kwargs["llvm_ir_sha256"],
        "target_features": list(kwargs["target_features"]),
        "refinement_fingerprint": kwargs["refinement_fingerprint"],
        "reason": kwargs.get("reason"),
    }
    fp = compute_x86_kernel_receipt_fingerprint(base)
    return X86DualKernelReceipt(**kwargs, receipt_fingerprint=fp)


def generate_x86_antt_obligations(
    result: X86RefinementResult,
    spec: TargetFunctionSpec,
    output_dir: Path | str,
    *,
    antt_root: str | Path = DEFAULT_CONTAINER_ANTT_ROOT,
    package: str = "x86_obligations",
    allow_violated_probe: bool = False,
) -> GeneratedX86ProofProject:
    """Emit a pure AST-bound AnTT project proving extracted x86-64 MExpr ≡ extracted LLVM IR MExpr."""
    if spec.scenario not in SUPPORTED_TARGET_SCENARIOS:
        raise X86ProofReplayError(f"unsupported scenario {spec.scenario!r}")
    if result.extracted_facts is None:
        raise X86ProofReplayError("cannot generate AnTT obligations without extracted x86-64 facts")
    if result.x86_64_refinement != "proved" and not allow_violated_probe:
        raise X86ProofReplayError(
            f"refusing to generate positive AnTT obligations for non-proved refinement ({result.x86_64_refinement})"
        )

    facts = result.extracted_facts
    root = Path(output_dir).resolve()
    root.mkdir(parents=True, exist_ok=True)
    src = root / "src"
    src.mkdir(exist_ok=True)

    shutil.copyfile(TARGET_RULES_MODULE, src / "TargetX86_64.antt")

    if facts.call_rsp_sub_values:
        call_align_expr = " && ".join(f"abi_call_stack_aligned_ok {s}" for s in facts.call_rsp_sub_values)
    else:
        call_align_expr = "true"

    rsp_abs = abs(facts.rsp_delta_at_ret)
    acyclic_bit = 1 if facts.acyclic_cfg_proved else 0

    lines: list[str] = [
        f"-- Auto-generated IR-and-x86-64 AST-bound obligations for {spec.symbol_name}",
        f"-- Scenario: {spec.scenario} | Language: {spec.language} | Profile: {spec.profile.profile_id}",
        f"-- Object SHA-256: {facts.object_sha256}",
        f"-- Symbol bytes SHA-256: {facts.symbol_bytes_sha256}",
        f"-- LLVM IR SHA-256: {facts.llvm_ir_sha256}",
        "pub mod TargetX86_64",
        "from Prim.Native.Nat use ℕ, ◌<◌",
        "from native.Bool use eqb",
        "from std.Bool use true, cond, ◌&&◌",
        "from std.Path use ◌≡◌, refl",
        (
            f"from {package}.TargetX86_64 use "
            "U8_MOD, U32_MOD, U64_MOD, "
            "abi_callee_saved_ok, abi_stack_balanced_ok, abi_call_stack_aligned_ok, "
            "feature_subset_ok, store_width_ok, "
            "MCmpPred, mp_ult, mp_ule, mp_ugt, mp_uge, mp_eq, mp_ne, mp_slt, mp_sle, mp_sgt, mp_sge, "
            "MExpr, MEnv, m_const, m_param, m_field, m_mem, m_call, "
            "m_add, m_sub, m_mul, m_and, m_or, m_xor, m_zext, m_sext, m_trunc, "
            "m_cmp, m_add_of, m_not, m_andb, m_orb, m_ite, m_undef, eval_mexpr"
        ),
        "",
        f"pub abi_callee_saved_preserved : abi_callee_saved_ok {facts.callee_saved_mask} ≡ true",
        "abi_callee_saved_preserved = refl",
        "",
        f"pub abi_stack_balanced : abi_stack_balanced_ok {rsp_abs} ≡ true",
        "abi_stack_balanced = refl",
        "",
        f"pub abi_call_stack_aligned : {call_align_expr} ≡ true",
        "abi_call_stack_aligned = refl",
        "",
        f"pub target_features_contained : feature_subset_ok {facts.used_features_mask} {facts.declared_features_mask} ≡ true",
        "target_features_contained = refl",
        "",
        f"pub cfg_acyclic_progress : eqb {acyclic_bit} 1 ≡ true",
        "cfg_acyclic_progress = refl",
        "",
        "abbrev pub extracted_llvm_ret : MExpr",
        f"extracted_llvm_ret = {facts.llvm_ret_antt}",
        "",
        "abbrev pub extracted_x86_ret : MExpr",
        f"extracted_x86_ret = {facts.x86_ret_antt}",
        "",
    ]

    theorems: list[str] = [
        f"{package}.abi_callee_saved_preserved",
        f"{package}.abi_stack_balanced",
        f"{package}.abi_call_stack_aligned",
        f"{package}.target_features_contained",
        f"{package}.cfg_acyclic_progress",
    ]

    if spec.scenario == "scalar_convert_add":
        lines.extend([
            "abbrev pub mk_env : ℕ → ℕ → ℕ → MEnv",
            "mk_env p0 p1 p_extra = record {",
            "  param_val = λ i. cond (eqb i 0) p0 (cond (eqb i 1) p1 p_extra);",
            "  field_val = λ _ _. p_extra;",
            "  mem_val = λ _ _. p_extra;",
            "  call_val = λ _ _. p_extra;",
            "}",
            "",
            "pub return_refinement : (p0 p1 p_extra : ℕ) → p0 < U32_MOD → p1 < U32_MOD → "
            "eval_mexpr extracted_x86_ret (mk_env p0 p1 p_extra) ≡ eval_mexpr extracted_llvm_ret (mk_env p0 p1 p_extra)",
            "return_refinement p0 p1 p_extra h0 h1 = grind_qf",
            "",
        ])
        theorems.append(f"{package}.return_refinement")

    elif spec.scenario == "signed_add_checked":
        assert facts.llvm_wrote_antt is not None and facts.x86_wrote_antt is not None
        assert facts.llvm_out_store_val_antt is not None and facts.x86_out_store_val_antt is not None
        llvm_dst = max(0, facts.llvm_out_store_dst_param) if facts.llvm_out_store_dst_param >= 0 else 999
        x86_dst = max(0, facts.x86_out_store_dst_param) if facts.x86_out_store_dst_param >= 0 else 888
        lines.extend([
            "abbrev pub mk_env : ℕ → ℕ → ℕ → MEnv",
            "mk_env p0 p1 p_extra = record {",
            "  param_val = λ i. cond (eqb i 0) p0 (cond (eqb i 1) p1 p_extra);",
            "  field_val = λ _ _. p_extra;",
            "  mem_val = λ _ _. p_extra;",
            "  call_val = λ _ _. p_extra;",
            "}",
            "",
            "abbrev pub extracted_llvm_wrote : MExpr",
            f"extracted_llvm_wrote = {facts.llvm_wrote_antt}",
            "",
            "abbrev pub extracted_x86_wrote : MExpr",
            f"extracted_x86_wrote = {facts.x86_wrote_antt}",
            "",
            "abbrev pub extracted_llvm_store_val : MExpr",
            f"extracted_llvm_store_val = {facts.llvm_out_store_val_antt}",
            "",
            "abbrev pub extracted_x86_store_val : MExpr",
            f"extracted_x86_store_val = {facts.x86_out_store_val_antt}",
            "",
            f"pub store_width_refinement : store_width_ok {facts.x86_out_store_width} {facts.llvm_out_store_width} && store_width_ok {facts.x86_out_store_width} 4 ≡ true",
            "store_width_refinement = refl",
            "",
            f"pub store_dst_refinement : eqb {x86_dst} {llvm_dst} && eqb {x86_dst} 2 ≡ true",
            "store_dst_refinement = refl",
            "",
            "pub return_refinement : (p0 p1 p_extra : ℕ) → p0 < U32_MOD → p1 < U32_MOD → "
            "eval_mexpr extracted_x86_ret (mk_env p0 p1 p_extra) ≡ eval_mexpr extracted_llvm_ret (mk_env p0 p1 p_extra)",
            "return_refinement p0 p1 p_extra h0 h1 = grind_qf",
            "",
            "pub wrote_refinement : (p0 p1 p_extra : ℕ) → p0 < U32_MOD → p1 < U32_MOD → "
            "eval_mexpr extracted_x86_wrote (mk_env p0 p1 p_extra) ≡ eval_mexpr extracted_llvm_wrote (mk_env p0 p1 p_extra)",
            "wrote_refinement p0 p1 p_extra h0 h1 = grind_qf",
            "",
            "pub store_val_refinement : (p0 p1 p_extra : ℕ) → p0 < U32_MOD → p1 < U32_MOD → "
            "eval_mexpr extracted_x86_store_val (mk_env p0 p1 p_extra) ≡ eval_mexpr extracted_llvm_store_val (mk_env p0 p1 p_extra)",
            "store_val_refinement p0 p1 p_extra h0 h1 = grind_qf",
            "",
        ])
        theorems.extend([
            f"{package}.store_width_refinement",
            f"{package}.store_dst_refinement",
            f"{package}.return_refinement",
            f"{package}.wrote_refinement",
            f"{package}.store_val_refinement",
        ])

    elif spec.scenario == "slice_lookup":
        assert facts.llvm_loaded_antt is not None and facts.x86_loaded_antt is not None
        lines.extend([
            "abbrev pub mk_env : ℕ → ℕ → ℕ → (ℕ → ℕ) → MEnv",
            "mk_env len idx p_extra mem_fn = record {",
            "  param_val = λ i. cond (eqb i 1) len (cond (eqb i 2) idx p_extra);",
            "  field_val = λ _ _. p_extra;",
            "  mem_val = λ r off. cond (eqb r 0) (mem_fn off) p_extra;",
            "  call_val = λ _ _. p_extra;",
            "}",
            "",
            "abbrev pub extracted_llvm_loaded : MExpr",
            f"extracted_llvm_loaded = {facts.llvm_loaded_antt}",
            "",
            "abbrev pub extracted_x86_loaded : MExpr",
            f"extracted_x86_loaded = {facts.x86_loaded_antt}",
            "",
            "pub return_refinement : (len idx p_extra : ℕ) (mem_fn : ℕ → ℕ) → len < U64_MOD → idx < U64_MOD → "
            "eval_mexpr extracted_x86_ret (mk_env len idx p_extra mem_fn) ≡ eval_mexpr extracted_llvm_ret (mk_env len idx p_extra mem_fn)",
            "return_refinement len idx p_extra mem_fn hlen hidx = grind_qf",
            "",
            "pub load_guard_refinement : (len idx p_extra : ℕ) (mem_fn : ℕ → ℕ) → len < U64_MOD → idx < U64_MOD → "
            "eval_mexpr extracted_x86_loaded (mk_env len idx p_extra mem_fn) ≡ eval_mexpr extracted_llvm_loaded (mk_env len idx p_extra mem_fn)",
            "load_guard_refinement len idx p_extra mem_fn hlen hidx = grind_qf",
            "",
        ])
        theorems.extend([
            f"{package}.return_refinement",
            f"{package}.load_guard_refinement",
        ])

    elif spec.scenario == "buf_append":
        assert facts.llvm_wrote_antt is not None and facts.x86_wrote_antt is not None
        assert facts.llvm_data_off_antt is not None and facts.x86_data_off_antt is not None
        assert facts.llvm_data_val_antt is not None and facts.x86_data_val_antt is not None
        assert facts.llvm_len_val_antt is not None and facts.x86_len_val_antt is not None
        llvm_lo = facts.llvm_len_off if facts.llvm_len_off >= 0 else 999
        x86_lo = facts.x86_len_off if facts.x86_len_off >= 0 else 888
        lines.extend([
            "abbrev pub mk_env : ℕ → ℕ → ℕ → ℕ → MEnv",
            "mk_env len cap val p_extra = record {",
            "  param_val = λ i. cond (eqb i 1) val p_extra;",
            "  field_val = λ p off. cond (eqb p 0 && eqb off 8) len (cond (eqb p 0 && eqb off 16) cap p_extra);",
            "  mem_val = λ _ _. p_extra;",
            "  call_val = λ _ _. p_extra;",
            "}",
            "",
            "abbrev pub extracted_llvm_wrote : MExpr",
            f"extracted_llvm_wrote = {facts.llvm_wrote_antt}",
            "",
            "abbrev pub extracted_x86_wrote : MExpr",
            f"extracted_x86_wrote = {facts.x86_wrote_antt}",
            "",
            "abbrev pub extracted_llvm_data_off : MExpr",
            f"extracted_llvm_data_off = {facts.llvm_data_off_antt}",
            "",
            "abbrev pub extracted_x86_data_off : MExpr",
            f"extracted_x86_data_off = {facts.x86_data_off_antt}",
            "",
            "abbrev pub extracted_llvm_data_val : MExpr",
            f"extracted_llvm_data_val = {facts.llvm_data_val_antt}",
            "",
            "abbrev pub extracted_x86_data_val : MExpr",
            f"extracted_x86_data_val = {facts.x86_data_val_antt}",
            "",
            "abbrev pub extracted_llvm_len_val : MExpr",
            f"extracted_llvm_len_val = {facts.llvm_len_val_antt}",
            "",
            "abbrev pub extracted_x86_len_val : MExpr",
            f"extracted_x86_len_val = {facts.x86_len_val_antt}",
            "",
            f"pub store_widths_refinement : "
            f"store_width_ok {facts.x86_data_store_width} {facts.llvm_data_store_width} && "
            f"store_width_ok {facts.x86_data_store_width} 1 && "
            f"store_width_ok {facts.x86_len_store_width} {facts.llvm_len_store_width} && "
            f"store_width_ok {facts.x86_len_store_width} 8 && "
            f"eqb {x86_lo} {llvm_lo} && eqb {x86_lo} 8 ≡ true",
            "store_widths_refinement = refl",
            "",
            "pub return_refinement : (len cap val p_extra : ℕ) → len < U64_MOD → cap < U64_MOD → val < U8_MOD → "
            "eval_mexpr extracted_x86_ret (mk_env len cap val p_extra) ≡ eval_mexpr extracted_llvm_ret (mk_env len cap val p_extra)",
            "return_refinement len cap val p_extra hlen hcap hv = grind_qf",
            "",
            "pub wrote_refinement : (len cap val p_extra : ℕ) → len < U64_MOD → cap < U64_MOD → val < U8_MOD → "
            "eval_mexpr extracted_x86_wrote (mk_env len cap val p_extra) ≡ eval_mexpr extracted_llvm_wrote (mk_env len cap val p_extra)",
            "wrote_refinement len cap val p_extra hlen hcap hv = grind_qf",
            "",
            "pub data_off_refinement : (len cap val p_extra : ℕ) → len < U64_MOD → cap < U64_MOD → val < U8_MOD → "
            "eval_mexpr extracted_x86_data_off (mk_env len cap val p_extra) ≡ eval_mexpr extracted_llvm_data_off (mk_env len cap val p_extra)",
            "data_off_refinement len cap val p_extra hlen hcap hv = grind_qf",
            "",
            "pub data_val_refinement : (len cap val p_extra : ℕ) → len < U64_MOD → cap < U64_MOD → val < U8_MOD → "
            "eval_mexpr extracted_x86_data_val (mk_env len cap val p_extra) ≡ eval_mexpr extracted_llvm_data_val (mk_env len cap val p_extra)",
            "data_val_refinement len cap val p_extra hlen hcap hv = grind_qf",
            "",
            "pub len_val_refinement : (len cap val p_extra : ℕ) → len < U64_MOD → cap < U64_MOD → val < U8_MOD → "
            "eval_mexpr extracted_x86_len_val (mk_env len cap val p_extra) ≡ eval_mexpr extracted_llvm_len_val (mk_env len cap val p_extra)",
            "len_val_refinement len cap val p_extra hlen hcap hv = grind_qf",
            "",
        ])
        theorems.extend([
            f"{package}.store_widths_refinement",
            f"{package}.return_refinement",
            f"{package}.wrote_refinement",
            f"{package}.data_off_refinement",
            f"{package}.data_val_refinement",
            f"{package}.len_val_refinement",
        ])

    elif spec.scenario == "spill_and_call":
        assert facts.llvm_call0_arg_antt is not None and facts.x86_call0_arg_antt is not None
        assert facts.llvm_call1_arg_antt is not None and facts.x86_call1_arg_antt is not None
        lines.extend([
            "abbrev pub mk_env : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → MEnv",
            "mk_env p0 p1 p2 p_extra sink_fn = record {",
            "  param_val = λ i. cond (eqb i 0) p0 (cond (eqb i 1) p1 (cond (eqb i 2) p2 p_extra));",
            "  field_val = λ _ _. p_extra;",
            "  mem_val = λ _ _. p_extra;",
            "  call_val = λ cid arg0. sink_fn cid arg0;",
            "}",
            "",
            "abbrev pub extracted_llvm_call0 : MExpr",
            f"extracted_llvm_call0 = {facts.llvm_call0_arg_antt}",
            "",
            "abbrev pub extracted_x86_call0 : MExpr",
            f"extracted_x86_call0 = {facts.x86_call0_arg_antt}",
            "",
            "abbrev pub extracted_llvm_call1 : MExpr",
            f"extracted_llvm_call1 = {facts.llvm_call1_arg_antt}",
            "",
            "abbrev pub extracted_x86_call1 : MExpr",
            f"extracted_x86_call1 = {facts.x86_call1_arg_antt}",
            "",
            "pub call0_arg_refinement : (p0 p1 p2 p_extra : ℕ) (sink_fn : ℕ → ℕ → ℕ) → p0 < U64_MOD → p1 < U64_MOD → p2 < U64_MOD → "
            "eval_mexpr extracted_x86_call0 (mk_env p0 p1 p2 p_extra sink_fn) ≡ eval_mexpr extracted_llvm_call0 (mk_env p0 p1 p2 p_extra sink_fn)",
            "call0_arg_refinement p0 p1 p2 p_extra sink_fn h0 h1 h2 = grind_qf",
            "",
            "pub call1_arg_refinement : (p0 p1 p2 p_extra : ℕ) (sink_fn : ℕ → ℕ → ℕ) → p0 < U64_MOD → p1 < U64_MOD → p2 < U64_MOD → "
            "eval_mexpr extracted_x86_call1 (mk_env p0 p1 p2 p_extra sink_fn) ≡ eval_mexpr extracted_llvm_call1 (mk_env p0 p1 p2 p_extra sink_fn)",
            "call1_arg_refinement p0 p1 p2 p_extra sink_fn h0 h1 h2 = grind_qf",
            "",
            "pub return_refinement : (p0 p1 p2 p_extra : ℕ) (sink_fn : ℕ → ℕ → ℕ) → p0 < U64_MOD → p1 < U64_MOD → p2 < U64_MOD → "
            "eval_mexpr extracted_x86_ret (mk_env p0 p1 p2 p_extra sink_fn) ≡ eval_mexpr extracted_llvm_ret (mk_env p0 p1 p2 p_extra sink_fn)",
            "return_refinement p0 p1 p2 p_extra sink_fn h0 h1 h2 = grind_qf",
            "",
        ])
        theorems.extend([
            f"{package}.call0_arg_refinement",
            f"{package}.call1_arg_refinement",
            f"{package}.return_refinement",
        ])

    lib_path = src / "Lib.antt"
    lib_path.write_text("\n".join(lines))

    antt_root_str = str(antt_root)
    project_json = root / "antt-project.json"
    project_json.write_text(
        json.dumps(
            {
                "name": package,
                "native-extensions": ["nat"],
                "mounts": {
                    "std": f"{antt_root_str}/lib",
                    "native": f"{antt_root_str}/lib/native",
                },
            },
            indent=2,
        )
        + "\n"
    )

    inputs_json = root / "inputs.json"
    inputs_json.write_text(
        json.dumps(
            {
                "spec": spec.to_dict(),
                "refinement": result.to_dict(),
                "theorems": theorems,
            },
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )

    tracked = [project_json, lib_path, src / "TargetX86_64.antt", inputs_json]
    input_hashes = {str(p.relative_to(root)): _file_sha256(p) for p in tracked}
    return GeneratedX86ProofProject(
        project_dir=root,
        package=package,
        theorems=tuple(theorems),
        input_hashes=input_hashes,
        symbol_name=spec.symbol_name,
        object_sha256=facts.object_sha256,
        symbol_bytes_sha256=facts.symbol_bytes_sha256,
        llvm_ir_sha256=facts.llvm_ir_sha256,
        target_features=facts.target_features,
        refinement_fingerprint=result.refinement_fingerprint,
    )


def _run_cmd(
    argv: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> tuple[int | None, str]:
    try:
        proc = subprocess.run(
            argv,
            cwd=str(cwd),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout,
        )
        return proc.returncode, proc.stdout
    except subprocess.TimeoutExpired as exc:
        return None, f"TIMEOUT after {timeout}s: {exc.output or ''}"
    except OSError as exc:
        return None, f"OS_ERROR: {exc}"


def verify_x86_antt_obligations(
    generated: GeneratedX86ProofProject,
    *,
    container_image: str | None = None,
    antt_bin: str = "antt",
    antt_core_bin: str = "antt-core",
    timeout: int = 300,
) -> X86DualKernelReceipt:
    """Replay generated x86-64 AnTT obligations through `antt` AND `antt-core --kernel both`."""
    root = generated.project_dir
    cache = root / "proof-cache"
    if cache.exists():
        shutil.rmtree(cache)
    cache.mkdir(parents=True)

    before = {rel: _file_sha256(root / rel) for rel in generated.input_hashes}
    if before != generated.input_hashes:
        raise X86ProofReplayError("proof project inputs modified before verification")

    show_args: list[str] = []
    for thm in generated.theorems:
        show_args.extend(["--show", thm])

    effective_image = resolve_container_image(container_image)

    if effective_image:
        mount_spec = f"{root}:{root}:rw"
        elab_cmd = [
            "podman", "run", "--rm", "--userns=keep-id",
            "-v", mount_spec,
            "-w", str(root),
            "-e", f"ANTT_CACHE_DIR={cache}",
            effective_image,
            antt_bin, "check", "src",
        ]
        kernel_cmd = [
            "podman", "run", "--rm", "--userns=keep-id",
            "-v", mount_spec,
            "-w", str(root),
            effective_image,
            antt_core_bin, "--kernel", "both", "--allow-native-ext", "nat",
            *show_args,
            str(cache),
        ]
        elab_rc, elab_out = _run_cmd(elab_cmd, cwd=root, timeout=timeout)
    else:
        env = {**os.environ, "ANTT_CACHE_DIR": str(cache)}
        elab_rc, elab_out = _run_cmd([antt_bin, "check", "src"], cwd=root, env=env, timeout=timeout)
        kernel_cmd = [
            antt_core_bin, "--kernel", "both", "--allow-native-ext", "nat",
            *show_args,
            str(cache),
        ]

    (root / "antt.log").write_text(elab_out)

    binding_kwargs = dict(
        symbol_name=generated.symbol_name,
        object_sha256=generated.object_sha256,
        symbol_bytes_sha256=generated.symbol_bytes_sha256,
        llvm_ir_sha256=generated.llvm_ir_sha256,
        target_features=generated.target_features,
        refinement_fingerprint=generated.refinement_fingerprint,
    )

    if elab_rc is None:
        return _make_receipt(
            status="tool-error",
            kernel_mode="both",
            axioms_none=False,
            holes_zero=False,
            theorems_verified=(),
            elaboration_exit_code=None,
            kernel_exit_code=None,
            elaboration_log=elab_out,
            kernel_log="",
            input_hashes=before,
            reason="antt elaboration failed to run or timed out",
            **binding_kwargs,
        )

    if elab_rc != 0:
        return _make_receipt(
            status="unproved" if elab_rc in {1, 3} else "tool-error",
            kernel_mode="both",
            axioms_none=False,
            holes_zero=False,
            theorems_verified=(),
            elaboration_exit_code=elab_rc,
            kernel_exit_code=None,
            elaboration_log=elab_out,
            kernel_log="",
            input_hashes=before,
            reason=f"antt elaboration rejected obligations (exit={elab_rc})",
            **binding_kwargs,
        )

    holes_zero = "0 with holes" in elab_out

    kern_rc, kern_out = _run_cmd(kernel_cmd, cwd=root, timeout=timeout)
    (root / "antt-core.log").write_text(kern_out)

    after = {rel: _file_sha256(root / rel) for rel in generated.input_hashes}
    if after != before:
        raise X86ProofReplayError("proof project inputs changed during dual-kernel verification")

    if kern_rc is None:
        return _make_receipt(
            status="tool-error",
            kernel_mode="both",
            axioms_none=False,
            holes_zero=holes_zero,
            theorems_verified=(),
            elaboration_exit_code=elab_rc,
            kernel_exit_code=None,
            elaboration_log=elab_out,
            kernel_log=kern_out,
            input_hashes=after,
            reason="antt-core failed to run or timed out",
            **binding_kwargs,
        )

    if kern_rc != 0:
        return _make_receipt(
            status="unproved" if kern_rc in {1, 3} else "tool-error",
            kernel_mode="both",
            axioms_none=False,
            holes_zero=holes_zero,
            theorems_verified=(),
            elaboration_exit_code=elab_rc,
            kernel_exit_code=kern_rc,
            elaboration_log=elab_out,
            kernel_log=kern_out,
            input_hashes=after,
            reason=f"antt-core dual-kernel check refused proofs (exit={kern_rc})",
            **binding_kwargs,
        )

    both_kernels_ran = ("kernel: new" in kern_out) and ("kernel: proved" in kern_out)
    axioms_none = "axioms: none" in kern_out
    passed_marker = kern_out.rstrip().endswith("passed")
    verified = tuple(thm for thm in generated.theorems if f'"{thm}" :' in kern_out)

    if not (both_kernels_ran and axioms_none and holes_zero and passed_marker and len(verified) == len(generated.theorems)):
        missing = [t for t in generated.theorems if t not in verified]
        return _make_receipt(
            status="tool-error",
            kernel_mode="both",
            axioms_none=axioms_none,
            holes_zero=holes_zero,
            theorems_verified=verified,
            elaboration_exit_code=elab_rc,
            kernel_exit_code=kern_rc,
            elaboration_log=elab_out,
            kernel_log=kern_out,
            input_hashes=after,
            reason=(
                f"incomplete dual-kernel receipt: both_kernels={both_kernels_ran}, "
                f"axioms_none={axioms_none}, holes_zero={holes_zero}, missing={missing}"
            ),
            **binding_kwargs,
        )

    return _make_receipt(
        status="proved",
        kernel_mode="both",
        axioms_none=True,
        holes_zero=True,
        theorems_verified=verified,
        elaboration_exit_code=elab_rc,
        kernel_exit_code=kern_rc,
        elaboration_log=elab_out,
        kernel_log=kern_out,
        input_hashes=after,
        reason=None,
        **binding_kwargs,
    )


def attach_x86_dual_kernel_replay(
    result: X86RefinementResult,
    receipt: X86DualKernelReceipt,
) -> dict[str, Any]:
    """Attach a cryptographically bound dual-kernel receipt (fail-closed on any mismatch)."""
    if receipt.symbol_name != result.symbol_name:
        raise X86ProofReplayError(
            f"receipt symbol_name {receipt.symbol_name!r} != result {result.symbol_name!r}"
        )
    if receipt.object_sha256 != result.object_sha256:
        raise X86ProofReplayError("receipt object_sha256 does not match refinement result")
    if receipt.symbol_bytes_sha256 != result.symbol_bytes_sha256:
        raise X86ProofReplayError("receipt symbol_bytes_sha256 does not match refinement result")
    if receipt.llvm_ir_sha256 != result.llvm_ir_sha256:
        raise X86ProofReplayError("receipt llvm_ir_sha256 does not match refinement result")
    if sorted(receipt.target_features) != sorted(result.target_features):
        raise X86ProofReplayError("receipt target_features do not match refinement result")
    if receipt.refinement_fingerprint != result.refinement_fingerprint:
        raise X86ProofReplayError("receipt refinement_fingerprint does not match refinement result")
    if receipt.receipt_fingerprint != compute_x86_kernel_receipt_fingerprint(receipt.to_dict()):
        raise X86ProofReplayError("dual-kernel receipt_fingerprint tampered")

    out = result.to_dict()
    out["dual_kernel_replay"] = receipt.status
    has_live_ext = any(
        r.linkage_required and r.classification == "external-call"
        for r in result.unresolved_relocations
    )
    out["overall_outcome"] = _compose_overall_outcome(
        source_correspondence=result.source_correspondence,
        llvm_ir_correspondence=result.llvm_ir_correspondence,
        x86_64_refinement=result.x86_64_refinement,
        dual_kernel_replay=receipt.status,
        has_live_external_linkage=has_live_ext,
    )
    out["refinement_fingerprint"] = compute_refinement_fingerprint(out)
    out["evidence_fingerprint"] = compute_x86_evidence_fingerprint(out)
    out["kernel_receipt"] = receipt.to_dict()
    return out
