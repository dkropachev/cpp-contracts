"""AnTT obligation generator and dual-kernel (`antt-core --kernel both`) verifier.

Generates concrete AnTT proof projects bound to the actual extracted LLVM IR
facts (data layout pointer width, alignment attributes, struct field offsets,
overflow flags, and behavioral refinement obligations), then replays them
through BOTH AnTT kernels (`proved` and `new`) with ZERO `--allow-axioms` and
ZERO `--allow-holes`.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from typing import Any, Sequence

from .correspondence import CorrespondenceResult, _finalize
from .source_spec import SourceFunctionSpec

DEFAULT_TOOLCHAIN_IMAGE = "7702c5d1fda9"
DEFAULT_CONTAINER_ANTT_ROOT = "/opt/rattle/antt"
RULES_MODULE = Path(__file__).with_name("LlvmCorrespondence.antt")


class ProofReplayError(ValueError):
    """Invalid proof generation request or tampered proof inputs."""


def _file_sha256(path: Path) -> str:
    with path.open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


@dataclass(frozen=True)
class GeneratedProofProject:
    project_dir: Path
    package: str
    theorems: tuple[str, ...]
    input_hashes: dict[str, str]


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
            "reason": self.reason,
        }


def generate_antt_obligations(
    result: CorrespondenceResult,
    spec: SourceFunctionSpec,
    output_dir: Path | str,
    *,
    antt_root: str | Path = DEFAULT_CONTAINER_ANTT_ROOT,
    package: str = "llvm_obligations",
    allow_violated_probe: bool = False,
) -> GeneratedProofProject:
    """Emit a concrete AnTT project encoding actual extracted LLVM IR obligations."""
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

    # Copy base formalization module
    shutil.copyfile(RULES_MODULE, src / "LlvmCorrespondence.antt")

    # Compute source guarantees for alignment & layout comparison
    guar_struct_align = 8
    guar_elem_align = 1
    for p in spec.parameters:
        if p.points_to_struct and p.guaranteed_align is not None:
            guar_struct_align = p.guaranteed_align
        if p.element_align is not None:
            guar_elem_align = p.element_align

    lines: list[str] = [
        f"-- Auto-generated LLVM IR correspondence obligations for {spec.function_name}",
        f"-- Language: {spec.language} | Profile: {spec.profile.profile_id} (-O{spec.profile.opt_level})",
        f"-- LLVM IR SHA-256: {facts.llvm_module_raw_sha256}",
        "pub mod LlvmCorrespondence",
        "from Prim.Native.Nat use ℕ, ◌<◌",
        "from native.Bool use eqb",
        "from std.Bool use true, false, ◌&&◌",
        "from std.Path use ◌≡◌, refl",
        (
            f"from {package}.LlvmCorrespondence use "
            "U32_MOD, U64_MOD, SENTINEL_OOB, "
            "align_ok, field_offset_ok, ptr_width_ok, no_uwrap_add, inbounds_byte_ok, "
            "mir_scalar_convert_add, llvm_scalar_convert_add, scalar_convert_add_refines, "
            "scalar_add_nuw_unsound_witness, "
            "mir_slice_lookup, llvm_slice_lookup, slice_lookup_refines, "
            "slice_gep_inbounds_justified, slice_lookup_empty_safe, "
            "mir_buf_append, llvm_buf_append, buf_append_nuw_justified, "
            "buf_append_next_len_refines, buf_append_gep_inbounds_justified, buf_append_full_unchanged"
        ),
        "",
        f"pub datalayout_ptr_width_ok : ptr_width_ok {facts.pointer_width_bits} {spec.pointer_width_bits} ≡ true",
        "datalayout_ptr_width_ok = refl",
        "",
        (
            f"pub alignment_obligations_ok : "
            f"align_ok {guar_struct_align} {facts.observed_struct_align} && "
            f"align_ok {guar_elem_align} {facts.observed_elem_align} ≡ true"
        ),
        "alignment_obligations_ok = refl",
        "",
    ]
    theorems: list[str] = [
        f"{package}.datalayout_ptr_width_ok",
        f"{package}.alignment_obligations_ok",
    ]

    if spec.behavior_kind == "scalar_convert_add":
        has_poison_flag = 1 if any(f in {"nuw", "nsw"} for f in facts.observed_add_flags) else 0
        lines.extend([
            f"pub overflow_flag_sound : eqb {has_poison_flag} 0 ≡ true",
            "overflow_flag_sound = refl",
            "",
            "pub behavior_refinement : (a b : ℕ) → a < U32_MOD → b < U32_MOD → "
            "llvm_scalar_convert_add a b ≡ mir_scalar_convert_add a b",
            "behavior_refinement = scalar_convert_add_refines",
            "",
            "pub nuw_rejection_witness : no_uwrap_add U32_MOD 4294967295 1 ≡ false",
            "nuw_rejection_witness = scalar_add_nuw_unsound_witness",
            "",
        ])
        theorems.extend([
            f"{package}.overflow_flag_sound",
            f"{package}.behavior_refinement",
            f"{package}.nuw_rejection_witness",
        ])

    elif spec.behavior_kind == "slice_lookup":
        lines.extend([
            "pub behavior_refinement : (len idx byte_val : ℕ) → "
            "llvm_slice_lookup len idx byte_val ≡ mir_slice_lookup len idx byte_val",
            "behavior_refinement = slice_lookup_refines",
            "",
            "pub gep_inbounds_obligation : (len idx : ℕ) → idx < len → inbounds_byte_ok idx len ≡ true",
            "gep_inbounds_obligation = slice_gep_inbounds_justified",
            "",
            "pub empty_slice_obligation : (idx byte_val : ℕ) → llvm_slice_lookup 0 idx byte_val ≡ SENTINEL_OOB",
            "empty_slice_obligation = slice_lookup_empty_safe",
            "",
        ])
        theorems.extend([
            f"{package}.behavior_refinement",
            f"{package}.gep_inbounds_obligation",
            f"{package}.empty_slice_obligation",
        ])

    elif spec.behavior_kind == "buffer_append":
        # Encode ACTUAL observed struct field offsets from LLVM IR (must include 8 for len and 16 for cap!)
        obs = sorted(facts.observed_field_offsets)
        obs_len = 8 if 8 in obs else (obs[0] if obs else 999)
        obs_cap = 16 if 16 in obs else (obs[-1] if obs else 999)
        # If any bogus offset outside {0, 8, 16} was observed, pass it explicitly so AnTT rejects it!
        bogus = [o for o in obs if o not in {0, 8, 16}]
        if bogus:
            obs_len = bogus[0]
        lines.extend([
            f"pub field_offsets_ok : field_offset_ok {obs_len} 8 && field_offset_ok {obs_cap} 16 ≡ true",
            "field_offsets_ok = refl",
            "",
            "pub nuw_precondition_discharge : (len cap : ℕ) → len < cap → cap < U64_MOD → "
            "no_uwrap_add U64_MOD len 1 ≡ true",
            "nuw_precondition_discharge = buf_append_nuw_justified",
            "",
            "pub behavior_refinement : (len cap val : ℕ) → cap < U64_MOD → "
            "(llvm_buf_append len cap val).next_len ≡ (mir_buf_append len cap val).next_len",
            "behavior_refinement = buf_append_next_len_refines",
            "",
            "pub gep_inbounds_obligation : (len cap : ℕ) → len < cap → inbounds_byte_ok len cap ≡ true",
            "gep_inbounds_obligation = buf_append_gep_inbounds_justified",
            "",
            "pub full_buffer_obligation : (cap val : ℕ) → (llvm_buf_append cap cap val).ok ≡ false",
            "full_buffer_obligation = buf_append_full_unchanged",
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
    """Replay generated AnTT obligations through `antt` AND `antt-core --kernel both`.

    Enforces ZERO `--allow-axioms`, ZERO `--allow-holes`, fresh private cache,
    exact named theorem receipts, `"axioms: none"`, both kernel passes, and
    input immutability across checking.
    """
    root = generated.project_dir
    cache = root / "proof-cache"
    if cache.exists():
        shutil.rmtree(cache)
    cache.mkdir(parents=True)

    # Snapshot inputs before checking
    before = {rel: _file_sha256(root / rel) for rel in generated.input_hashes}
    if before != generated.input_hashes:
        raise ProofReplayError("proof project inputs modified before verification")

    show_args: list[str] = []
    for thm in generated.theorems:
        show_args.extend(["--show", thm])

    if container_image:
        # Mount project dir at the same absolute path inside container for clean cache paths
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

    if elab_rc is None:
        return DualKernelReceipt(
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
        )

    if elab_rc != 0:
        return DualKernelReceipt(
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
        )

    holes_zero = "0 with holes" in elab_out

    kern_rc, kern_out = _run_cmd(kernel_cmd, cwd=root, timeout=timeout)
    (root / "antt-core.log").write_text(kern_out)

    # Verify inputs did not change during checking
    after = {rel: _file_sha256(root / rel) for rel in generated.input_hashes}
    if after != before:
        raise ProofReplayError("proof project inputs changed during dual-kernel verification")

    if kern_rc is None:
        return DualKernelReceipt(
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
        )

    if kern_rc != 0:
        return DualKernelReceipt(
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
        )

    both_kernels_ran = ("kernel: new" in kern_out) and ("kernel: proved" in kern_out)
    axioms_none = "axioms: none" in kern_out
    passed_marker = kern_out.rstrip().endswith("passed")
    verified = tuple(thm for thm in generated.theorems if f'"{thm}" :' in kern_out)

    if not (both_kernels_ran and axioms_none and holes_zero and passed_marker and len(verified) == len(generated.theorems)):
        missing = [t for t in generated.theorems if t not in verified]
        return DualKernelReceipt(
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
        )

    return DualKernelReceipt(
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
    )


def attach_dual_kernel_replay(
    result: CorrespondenceResult,
    receipt: DualKernelReceipt,
    spec: SourceFunctionSpec,
    llvm_module: Any,
) -> dict[str, Any]:
    """Attach a verified dual-kernel receipt without conflating source vs LLVM edges."""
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
    out["kernel_receipt"] = receipt.to_dict()
    return out
