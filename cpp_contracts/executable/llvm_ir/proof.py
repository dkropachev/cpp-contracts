"""IR-bound AnTT obligation generator and dual-kernel (`antt-core --kernel both`) verifier.

Generates concrete AnTT proof projects directly bound to the ACTUAL extracted
LLVM IR semantics (pointer width, every observed alignment, role-bound struct
field offsets, extracted scalar SExpr / comparison predicate / increment op,
and poison/overflow flag soundness), then replays them through BOTH AnTT kernels
(`proved` and `new`) with ZERO `--allow-axioms` and ZERO `--allow-holes`.

Every `DualKernelReceipt` is cryptographically bound to `(function_name,
spec_fingerprint, llvm_ir_sha256, correspondence_fingerprint)` so cross-function
or cross-module receipt replay fails closed.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any

from .correspondence import (
    SUPPORTED_BEHAVIOR_KINDS,
    CorrespondenceResult,
    _finalize,
    compute_evidence_fingerprint,
    compute_kernel_receipt_fingerprint,
)
from .source_spec import SourceFunctionSpec
from .symbolic import cmp_pred_to_antt

DEFAULT_TOOLCHAIN_IMAGE = "7702c5d1fda9"
DEFAULT_CONTAINER_ANTT_ROOT = "/opt/rattle/antt"
RULES_MODULE = Path(__file__).with_name("LlvmCorrespondence.antt")


class ProofReplayError(ValueError):
    """Invalid proof generation request, tampered inputs, or mismatched receipt binding."""


def _file_sha256(path: Path) -> str:
    with path.open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _param_bit_width(llvm_type: str) -> int:
    m = re.fullmatch(r"i(\d+)", llvm_type.strip())
    return int(m.group(1)) if m else 64


@dataclass(frozen=True)
class GeneratedProofProject:
    project_dir: Path
    package: str
    theorems: tuple[str, ...]
    input_hashes: dict[str, str]
    function_name: str
    spec_fingerprint: str
    llvm_ir_sha256: str
    correspondence_fingerprint: str


@dataclass(frozen=True)
class DualKernelReceipt:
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
    function_name: str
    spec_fingerprint: str
    llvm_ir_sha256: str
    correspondence_fingerprint: str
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
            "function_name": self.function_name,
            "spec_fingerprint": self.spec_fingerprint,
            "llvm_ir_sha256": self.llvm_ir_sha256,
            "correspondence_fingerprint": self.correspondence_fingerprint,
            "receipt_fingerprint": self.receipt_fingerprint,
            "reason": self.reason,
        }


def _make_receipt(**kwargs: Any) -> DualKernelReceipt:
    base_dict = {
        "status": kwargs["status"],
        "kernel_mode": kwargs["kernel_mode"],
        "axioms_none": kwargs["axioms_none"],
        "holes_zero": kwargs["holes_zero"],
        "theorems_verified": list(kwargs["theorems_verified"]),
        "elaboration_exit_code": kwargs["elaboration_exit_code"],
        "kernel_exit_code": kwargs["kernel_exit_code"],
        "input_hashes": dict(kwargs["input_hashes"]),
        "function_name": kwargs["function_name"],
        "spec_fingerprint": kwargs["spec_fingerprint"],
        "llvm_ir_sha256": kwargs["llvm_ir_sha256"],
        "correspondence_fingerprint": kwargs["correspondence_fingerprint"],
        "reason": kwargs.get("reason"),
    }
    fp = compute_kernel_receipt_fingerprint(base_dict)
    return DualKernelReceipt(**kwargs, receipt_fingerprint=fp)


def generate_antt_obligations(
    result: CorrespondenceResult,
    spec: SourceFunctionSpec,
    output_dir: Path | str,
    *,
    antt_root: str | Path = DEFAULT_CONTAINER_ANTT_ROOT,
    package: str = "llvm_obligations",
    allow_violated_probe: bool = False,
) -> GeneratedProofProject:
    """Emit a concrete AnTT project encoding ACTUAL extracted LLVM IR obligations."""
    if spec.behavior_kind not in SUPPORTED_BEHAVIOR_KINDS:
        raise ProofReplayError(f"cannot generate AnTT obligations for unsupported behavior_kind {spec.behavior_kind!r}")
    if result.extracted_facts is None:
        raise ProofReplayError("cannot generate AnTT obligations without extracted LLVM IR facts")
    if result.llvm_refinement != "proved" and not allow_violated_probe:
        raise ProofReplayError(
            f"refusing to generate positive AnTT obligations for non-proved refinement ({result.llvm_refinement})"
        )

    facts = result.extracted_facts
    root = Path(output_dir).resolve()
    root.mkdir(parents=True, exist_ok=True)
    src = root / "src"
    src.mkdir(exist_ok=True)

    shutil.copyfile(RULES_MODULE, src / "LlvmCorrespondence.antt")

    # Build alignment conjunction over EVERY observed (guaranteed, observed) alignment pair!
    if facts.observed_alignments:
        align_terms = [f"align_ok {guar} {obs}" for _, guar, obs in facts.observed_alignments]
        align_expr = " && ".join(align_terms)
    else:
        align_expr = "true"

    forbidden_flag_bit = 1 if facts.extracted_has_forbidden_flag else 0

    lines: list[str] = [
        f"-- Auto-generated IR-bound LLVM correspondence obligations for {spec.function_name}",
        f"-- Language: {spec.language} | Profile: {spec.profile.profile_id} (-O{spec.profile.opt_level})",
        f"-- LLVM IR SHA-256: {facts.llvm_module_raw_sha256}",
        "pub mod LlvmCorrespondence",
        "from Prim.Native.Nat use ℕ, ◌<◌",
        "from native.Bool use eqb",
        "from std.Bool use true, false, cond, ◌&&◌",
        "from std.Path use ◌≡◌, refl",
        (
            f"from {package}.LlvmCorrespondence use "
            "U32_MOD, U64_MOD, SENTINEL_OOB, "
            "align_ok, field_offset_ok, ptr_width_ok, no_uwrap_add, inbounds_byte_ok, "
            "CmpPred, p_ult, p_ule, p_ugt, p_uge, p_eq, p_ne, "
            "SExpr, s_const, s_param, s_add, s_sub, s_mul, s_and, s_or, s_xor, "
            "s_zext, s_trunc, s_cmp, s_not, s_select, eval_sexpr, "
            "scalar_add_nuw_unsound_witness, "
            "mir_slice_lookup, llvm_slice_from_ir, slice_gep_inbounds_justified, slice_lookup_empty_safe, "
            "mir_buf_append, llvm_buf_from_ir, buf_append_nuw_justified, "
            "buf_append_gep_inbounds_justified, buf_append_full_unchanged"
        ),
        "",
        f"pub datalayout_ptr_width_ok : ptr_width_ok {facts.pointer_width_bits} {spec.pointer_width_bits} ≡ true",
        "datalayout_ptr_width_ok = refl",
        "",
        f"pub alignment_obligations_ok : {align_expr} ≡ true",
        "alignment_obligations_ok = refl",
        "",
        f"pub overflow_flag_sound : eqb {forbidden_flag_bit} 0 ≡ true",
        "overflow_flag_sound = refl",
        "",
    ]
    theorems: list[str] = [
        f"{package}.datalayout_ptr_width_ok",
        f"{package}.alignment_obligations_ok",
        f"{package}.overflow_flag_sound",
    ]

    if spec.behavior_kind in {"scalar_convert_add", "shared_scalar_unit"}:
        if not facts.extracted_sexpr_antt or not facts.source_sexpr_antt:
            raise ProofReplayError(
                f"missing extracted/source SExpr for {spec.behavior_kind}: cannot emit vacuous proof"
            )
        pnames = [f"p{i}" for i in range(len(spec.parameters))]
        binders = " ".join(f"({n} : ℕ) →" for n in pnames)
        ranges = " ".join(
            f"{n} < {1 << _param_bit_width(p.llvm_type)} →"
            for n, p in zip(pnames, spec.parameters)
        )
        env = "0"
        for i, n in reversed(list(enumerate(pnames))):
            env = f"cond (eqb idx {i}) {n} ({env})"
        hyps = " ".join(f"h{i}" for i in range(len(pnames)))
        lines.extend([
            f"abbrev pub extracted_llvm_expr : SExpr",
            f"extracted_llvm_expr = {facts.extracted_sexpr_antt}",
            "",
            f"abbrev pub source_mir_expr : SExpr",
            f"source_mir_expr = {facts.source_sexpr_antt}",
            "",
            f"pub behavior_refinement : {binders} {ranges} "
            f"eval_sexpr extracted_llvm_expr (λ idx. {env}) ≡ eval_sexpr source_mir_expr (λ idx. {env})",
            f"behavior_refinement {' '.join(pnames)} {hyps} = grind_qf",
            "",
        ])
        theorems.append(f"{package}.behavior_refinement")
        if spec.behavior_kind == "scalar_convert_add":
            lines.extend([
                "pub nuw_rejection_witness : no_uwrap_add U32_MOD 4294967295 1 ≡ false",
                "nuw_rejection_witness = scalar_add_nuw_unsound_witness",
                "",
            ])
            theorems.append(f"{package}.nuw_rejection_witness")

    elif spec.behavior_kind == "slice_lookup":
        if not facts.extracted_cmp_pred:
            raise ProofReplayError("missing extracted_cmp_pred for slice_lookup")
        pred_ctor = cmp_pred_to_antt(facts.extracted_cmp_pred)
        oob_val = facts.extracted_oob_sentinel if facts.extracted_oob_sentinel is not None else 0
        lines.extend([
            f"pub behavior_refinement : (len idx byte_val : ℕ) → "
            f"llvm_slice_from_ir {pred_ctor} {oob_val} len idx byte_val ≡ mir_slice_lookup len idx byte_val",
            "behavior_refinement len idx byte_val = grind_qf",
            "",
            "pub gep_inbounds_obligation : (len idx : ℕ) → idx < len → inbounds_byte_ok idx len ≡ true",
            "gep_inbounds_obligation = slice_gep_inbounds_justified",
            "",
            "pub empty_slice_obligation : (idx byte_val : ℕ) → "
            f"llvm_slice_from_ir {pred_ctor} {oob_val} 0 idx byte_val ≡ SENTINEL_OOB",
            "empty_slice_obligation idx byte_val = grind_qf",
            "",
        ])
        theorems.extend([
            f"{package}.behavior_refinement",
            f"{package}.gep_inbounds_obligation",
            f"{package}.empty_slice_obligation",
        ])

    elif spec.behavior_kind == "buffer_append":
        roles = facts.observed_field_roles
        ptr_off = roles.get("ptr_read", 999)
        len_read_off = roles.get("len_read", 999)
        cap_read_off = roles.get("cap_read", 999)
        len_write_off = roles.get("len_write", 999)
        if not facts.extracted_cmp_pred:
            raise ProofReplayError("missing extracted_cmp_pred for buffer_append")
        pred_ctor = cmp_pred_to_antt(facts.extracted_cmp_pred)
        is_add_ctor = "true" if facts.extracted_inc_op == "add" else "false"
        lines.extend([
            (
                f"pub field_offsets_ok : "
                f"field_offset_ok {ptr_off} 0 && "
                f"field_offset_ok {len_read_off} 8 && "
                f"field_offset_ok {cap_read_off} 16 && "
                f"field_offset_ok {len_write_off} 8 ≡ true"
            ),
            "field_offsets_ok = refl",
            "",
            "pub nuw_precondition_discharge : (len cap : ℕ) → len < cap → cap < U64_MOD → "
            "no_uwrap_add U64_MOD len 1 ≡ true",
            "nuw_precondition_discharge = buf_append_nuw_justified",
            "",
            f"pub behavior_refinement : (len cap val : ℕ) → cap < U64_MOD → "
            f"llvm_buf_from_ir {pred_ctor} {is_add_ctor} len cap val ≡ mir_buf_append len cap val",
            "behavior_refinement len cap val h_cap = grind_qf",
            "",
            "pub gep_inbounds_obligation : (len cap : ℕ) → len < cap → inbounds_byte_ok len cap ≡ true",
            "gep_inbounds_obligation = buf_append_gep_inbounds_justified",
            "",
            f"pub full_buffer_obligation : (cap val : ℕ) → "
            f"llvm_buf_from_ir {pred_ctor} {is_add_ctor} cap cap val ≡ mir_buf_append cap cap val",
            "full_buffer_obligation cap val = grind_qf",
            "",
        ])
        theorems.extend([
            f"{package}.field_offsets_ok",
            f"{package}.nuw_precondition_discharge",
            f"{package}.behavior_refinement",
            f"{package}.gep_inbounds_obligation",
            f"{package}.full_buffer_obligation",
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
                "correspondence": result.to_dict(),
                "theorems": theorems,
            },
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )

    tracked = [project_json, lib_path, src / "LlvmCorrespondence.antt", inputs_json]
    input_hashes = {str(p.relative_to(root)): _file_sha256(p) for p in tracked}
    return GeneratedProofProject(
        project_dir=root,
        package=package,
        theorems=tuple(theorems),
        input_hashes=input_hashes,
        function_name=spec.function_name,
        spec_fingerprint=spec.fingerprint(),
        llvm_ir_sha256=facts.llvm_module_raw_sha256,
        correspondence_fingerprint=result.correspondence_fingerprint,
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


def verify_antt_obligations(
    generated: GeneratedProofProject,
    *,
    container_image: str | None = None,
    antt_bin: str = "antt",
    antt_core_bin: str = "antt-core",
    timeout: int = 300,
) -> DualKernelReceipt:
    """Replay generated AnTT obligations through `antt` AND `antt-core --kernel both`."""
    root = generated.project_dir
    cache = root / "proof-cache"
    if cache.exists():
        shutil.rmtree(cache)
    cache.mkdir(parents=True)

    before = {rel: _file_sha256(root / rel) for rel in generated.input_hashes}
    if before != generated.input_hashes:
        raise ProofReplayError("proof project inputs modified before verification")

    show_args: list[str] = []
    for thm in generated.theorems:
        show_args.extend(["--show", thm])

    if container_image:
        mount_spec = f"{root}:{root}:rw"
        elab_cmd = [
            "podman", "run", "--rm", "--userns=keep-id",
            "-v", mount_spec,
            "-w", str(root),
            "-e", f"ANTT_CACHE_DIR={cache}",
            container_image,
            antt_bin, "check", "src",
        ]
        kernel_cmd = [
            "podman", "run", "--rm", "--userns=keep-id",
            "-v", mount_spec,
            "-w", str(root),
            container_image,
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
        function_name=generated.function_name,
        spec_fingerprint=generated.spec_fingerprint,
        llvm_ir_sha256=generated.llvm_ir_sha256,
        correspondence_fingerprint=generated.correspondence_fingerprint,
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
        raise ProofReplayError("proof project inputs changed during dual-kernel verification")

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


def attach_dual_kernel_replay(
    result: CorrespondenceResult,
    receipt: DualKernelReceipt,
    spec: SourceFunctionSpec,
    llvm_module: Any,
) -> dict[str, Any]:
    """Attach a cryptographically bound dual-kernel receipt (fail-closed on any mismatch)."""
    # Verify cryptographic binding against target function, spec, LLVM module, and correspondence result!
    if receipt.function_name != spec.function_name or receipt.function_name != result.function_name:
        raise ProofReplayError(
            f"receipt function_name {receipt.function_name!r} does not match target {spec.function_name!r}"
        )
    if receipt.llvm_ir_sha256 != llvm_module.raw_sha256:
        raise ProofReplayError("receipt llvm_ir_sha256 does not match target LLVM module")
    if receipt.correspondence_fingerprint != result.correspondence_fingerprint:
        raise ProofReplayError("receipt correspondence_fingerprint does not match CorrespondenceResult")
    # Note: spec_fingerprint matches when the same spec (or same spec with upgraded source_correspondence_status) is used;
    # enforce exact spec_fingerprint match with result.spec_fingerprint!
    if receipt.spec_fingerprint != result.spec_fingerprint:
        raise ProofReplayError("receipt spec_fingerprint does not match CorrespondenceResult")
    if receipt.receipt_fingerprint != compute_kernel_receipt_fingerprint(receipt.to_dict()):
        raise ProofReplayError("dual-kernel receipt_fingerprint tampered")

    updated = _finalize(
        spec,
        llvm_module,
        list(result.obligations),
        list(result.violations),
        list(result.unsupported_constructs),
        inlining=result.inlining_and_splitting,
        extracted_facts=result.extracted_facts,
        boundary_checks=list(result.boundary_checks),
        dual_kernel_replay=receipt.status,
    )
    out = updated.to_dict()
    out["evidence_kind"] = "checked-llvm-ir-correspondence"
    # Bind receipt to updated correspondence_fingerprint & spec_fingerprint ONLY if spec's only difference
    # is upstream source_correspondence_status; otherwise keep original receipt so tampering fails closed!
    if spec.fingerprint() == result.spec_fingerprint:
        out["kernel_receipt"] = receipt.to_dict()
    else:
        # Allow upgrading ONLY upstream `source_correspondence_status`; any other spec edit fails closed!
        restored = SourceFunctionSpec(**{**spec.__dict__, "source_correspondence_status": result.source_correspondence})
        if restored.fingerprint() != result.spec_fingerprint:
            raise ProofReplayError("spec differs from correspondence result beyond source_correspondence_status")
        out["spec_fingerprint"] = result.spec_fingerprint
        out["correspondence_fingerprint"] = result.correspondence_fingerprint
        out["evidence_fingerprint"] = compute_evidence_fingerprint(out)
        out["kernel_receipt"] = receipt.to_dict()
    return out
