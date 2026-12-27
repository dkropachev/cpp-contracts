"""Matrix-bound dual-kernel AnTT obligation generator, replay runner, and fail-closed evidence validator (#210).

Generates concrete AnTT proof projects directly bound to the ACTUAL evaluated
matrix facts (per-cell 5-stage artifact handoff digests, per-stage root/config/
profile/feature commitments, declared vs linked dependency digests, required vs
present symbols & relocations, #219 boundary flags, progress separation flags,
equivalence-class member-vs-representative digests, and clean-vs-incremental
semantic digests), then replays them through BOTH AnTT kernels:

  1. `antt check src` (requiring exit 0 and `0 with holes`)
  2. `antt-core --kernel both --allow-native-ext nat --show ...`
     (requiring exit 0, `kernel: new`, `kernel: proved`, `axioms: none`,
      terminal `passed`, and every theorem verified — ZERO `--allow-axioms`,
      ZERO `--allow-holes`).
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

from cpp_contracts.shared.schema import canonical_digest

from .evaluator import (
    CellEvaluationResult,
    EquivalenceEvaluationResult,
    MatrixEvaluationReport,
    validate_stage_evidence,
)
from .schema import (
    ALLOWED_EXCLUDED_STATUSES,
    EXCLUDED_EXTENSION_CATEGORIES,
    MATRIX_RECEIPT_KIND,
    MATRIX_SCHEMA_VERSION,
    MATRIX_VERDICTS,
    REPO_KINDS,
    ExecutableMatrixSpec,
    MatrixCell,
    StageEvidence,
    is_hex64,
)

DEFAULT_TOOLCHAIN_IMAGE = "7702c5d1fda9"
DEFAULT_CONTAINER_ANTT_ROOT = "/opt/rattle/antt"
RULES_MODULE = Path(__file__).with_name("ExecutableMatrix.antt")

REQUIRED_MATRIX_THEOREM_SUFFIXES = (
    "handoff_chain_ok",
    "config_binding_ok",
    "dep_digests_ok",
    "all_roots_covered",
    "stages_sound_ok",
    "equiv_classes_justified",
    "incremental_equiv_clean",
    "no_boundary_promoted_to_unconditional_proved",
    "progress_not_discharged_by_safety",
)

UNIVERSAL_META_THEOREMS = (
    "ExecutableMatrix.boundary_blocks_unconditional_proved",
    "ExecutableMatrix.matrix_boundary_blocks_complete_proved",
    "ExecutableMatrix.weakened_boundary_blocks_verdict",
    "ExecutableMatrix.broken_handoff_fails",
    "ExecutableMatrix.dep_drift_fails",
    "ExecutableMatrix.progress_conflation_fails",
)

_PACKAGE_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")

_OUTCOME_TO_ANTT = {
    "proved": "o_proved",
    "conditional": "o_conditional",
    "violated": "o_violated",
    "unproved": "o_unproved",
    "unsupported": "o_unsupported",
    "tool-error": "o_tool_error",
}

_VERDICT_TO_ANTT = {
    "complete-proved": "v_complete_proved",
    "complete-conditional": "v_complete_conditional",
    "incomplete": "v_incomplete",
    "violated": "v_violated",
    "unsupported": "v_unsupported",
    "tool-error": "v_tool_error",
}


class MatrixProofError(ValueError):
    """Invalid proof generation request, tampered inputs, or receipt mismatch."""


def _file_sha256(path: Path) -> str:
    with path.open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _hex64_to_nat(digest_hex: str) -> int:
    """Convert a 64-hex SHA-256 into a 64-bit native Nat commitment (0 iff all-zero)."""
    if not digest_hex or digest_hex == "0" * 64:
        return 0
    val = int(digest_hex[:16], 16)
    return val if val != 0 else 1


def _label_to_nat(value: str) -> int:
    """Deterministic non-zero 64-bit Nat commitment for an identifier string (0 iff empty)."""
    if not value:
        return 0
    return _hex64_to_nat(canonical_digest(value))


def _bool_antt(flag: bool) -> str:
    return "true" if flag else "false"


def compute_matrix_receipt_fingerprint(receipt_dict: dict[str, Any]) -> str:
    stripped = {k: v for k, v in receipt_dict.items() if k != "receipt_fingerprint"}
    return canonical_digest(stripped)


@dataclass(frozen=True)
class GeneratedMatrixProofProject:
    project_dir: Path
    package: str
    theorems: tuple[str, ...]
    input_hashes: dict[str, str]
    matrix_id: str
    repo_kind: str
    matrix_fingerprint: str
    evaluation_fingerprint: str
    clean_semantic_fingerprint: str
    incremental_semantic_fingerprint: str
    overall_verdict: str
    m1_coverage_gate_digest: str
    cell_digest_table: dict[str, str]
    dependency_digest_table: dict[str, dict[str, str]]
    boundary_count: int
    active_boundary_ids: tuple[str, ...]
    assumptions: tuple[str, ...]
    progress_premises: tuple[str, ...]
    excluded_extensions: tuple[dict[str, Any], ...]


@dataclass(frozen=True)
class ExecutableMatrixReceipt:
    """Cryptographically bound dual-kernel replay receipt for an M2 executable coverage matrix."""

    evidence_kind: str
    schema_version: int
    status: str  # "proved" | "unproved" | "tool-error"
    overall_verdict: str
    matrix_id: str
    repo_kind: str
    matrix_fingerprint: str
    evaluation_fingerprint: str
    clean_semantic_fingerprint: str
    incremental_semantic_fingerprint: str
    m1_coverage_gate_digest: str
    cell_digest_table: dict[str, str]
    dependency_digest_table: dict[str, dict[str, str]]
    boundary_count: int
    active_boundary_ids: tuple[str, ...]
    assumptions: tuple[str, ...]
    progress_premises: tuple[str, ...]
    excluded_extensions: tuple[dict[str, Any], ...]
    kernel_mode: str
    axioms_none: bool
    holes_zero: bool
    theorems_verified: tuple[str, ...]
    elaboration_exit_code: int | None
    kernel_exit_code: int | None
    elaboration_log: str
    kernel_log: str
    input_hashes: dict[str, str]
    receipt_fingerprint: str
    reason: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "evidence_kind": self.evidence_kind,
            "schema_version": self.schema_version,
            "status": self.status,
            "overall_verdict": self.overall_verdict,
            "matrix_id": self.matrix_id,
            "repo_kind": self.repo_kind,
            "matrix_fingerprint": self.matrix_fingerprint,
            "evaluation_fingerprint": self.evaluation_fingerprint,
            "clean_semantic_fingerprint": self.clean_semantic_fingerprint,
            "incremental_semantic_fingerprint": self.incremental_semantic_fingerprint,
            "m1_coverage_gate_digest": self.m1_coverage_gate_digest,
            "cell_digest_table": dict(sorted(self.cell_digest_table.items())),
            "dependency_digest_table": {
                cid: dict(sorted(deps.items()))
                for cid, deps in sorted(self.dependency_digest_table.items())
            },
            "boundary_count": self.boundary_count,
            "active_boundary_ids": list(self.active_boundary_ids),
            "assumptions": list(self.assumptions),
            "progress_premises": list(self.progress_premises),
            "excluded_extensions": list(self.excluded_extensions),
            "kernel_mode": self.kernel_mode,
            "axioms_none": self.axioms_none,
            "holes_zero": self.holes_zero,
            "theorems_verified": list(self.theorems_verified),
            "elaboration_exit_code": self.elaboration_exit_code,
            "kernel_exit_code": self.kernel_exit_code,
            "input_hashes": dict(sorted(self.input_hashes.items())),
            "receipt_fingerprint": self.receipt_fingerprint,
            "reason": self.reason,
        }


def _make_receipt(**kwargs: Any) -> ExecutableMatrixReceipt:
    base = {
        "evidence_kind": MATRIX_RECEIPT_KIND,
        "schema_version": MATRIX_SCHEMA_VERSION,
        "status": kwargs["status"],
        "overall_verdict": kwargs["overall_verdict"],
        "matrix_id": kwargs["matrix_id"],
        "repo_kind": kwargs["repo_kind"],
        "matrix_fingerprint": kwargs["matrix_fingerprint"],
        "evaluation_fingerprint": kwargs["evaluation_fingerprint"],
        "clean_semantic_fingerprint": kwargs["clean_semantic_fingerprint"],
        "incremental_semantic_fingerprint": kwargs["incremental_semantic_fingerprint"],
        "m1_coverage_gate_digest": kwargs["m1_coverage_gate_digest"],
        "cell_digest_table": dict(sorted(kwargs["cell_digest_table"].items())),
        "dependency_digest_table": {
            cid: dict(sorted(deps.items()))
            for cid, deps in sorted(kwargs["dependency_digest_table"].items())
        },
        "boundary_count": kwargs["boundary_count"],
        "active_boundary_ids": list(kwargs["active_boundary_ids"]),
        "assumptions": list(kwargs["assumptions"]),
        "progress_premises": list(kwargs["progress_premises"]),
        "excluded_extensions": list(kwargs["excluded_extensions"]),
        "kernel_mode": kwargs["kernel_mode"],
        "axioms_none": kwargs["axioms_none"],
        "holes_zero": kwargs["holes_zero"],
        "theorems_verified": list(kwargs["theorems_verified"]),
        "elaboration_exit_code": kwargs["elaboration_exit_code"],
        "kernel_exit_code": kwargs["kernel_exit_code"],
        "input_hashes": dict(sorted(kwargs["input_hashes"].items())),
        "reason": kwargs.get("reason"),
    }
    fp = compute_matrix_receipt_fingerprint(base)
    return ExecutableMatrixReceipt(
        evidence_kind=MATRIX_RECEIPT_KIND,
        schema_version=MATRIX_SCHEMA_VERSION,
        receipt_fingerprint=fp,
        **kwargs,
    )


def _stage_to_antt_record(
    st: StageEvidence,
    cell: MatrixCell,
    *,
    m1_coverage_gate_digest: str,
) -> str:
    st_ok, st_failures = validate_stage_evidence(
        st,
        cell,
        m1_coverage_gate_digest=m1_coverage_gate_digest,
    )
    # Extract axioms_none and holes_zero from stage payload (either #201 kernel_receipt or stage payload).
    payload = st.payload
    if st.stage == "llvm_ir":
        kr = payload.get("kernel_receipt") if isinstance(payload.get("kernel_receipt"), dict) else {}
        axioms_none = bool(kr.get("axioms_none") is True)
        holes_zero = bool(kr.get("holes_zero") is True)
    else:
        axioms_none = bool(payload.get("axioms_none") is True)
        holes_zero = bool(payload.get("holes_zero") is True)

    prog_discharged = False
    if st.progress is not None and st.progress.discharged_by_safety is True:
        prog_discharged = True
    p_payload = payload.get("progress")
    if isinstance(p_payload, dict) and p_payload.get("discharged_by_safety") is True:
        prog_discharged = True
    if any(f.code == "progress-safety-conflation" for f in st_failures):
        prog_discharged = True

    receipt_valid = st_ok and not any(
        f.code in {"stage-evidence-invalid", "excluded-extension-promoted"} for f in st_failures
    )
    feature_hash = _hex64_to_nat(canonical_digest(sorted(st.feature_set)))
    return (
        "record { "
        f"outcome = {_OUTCOME_TO_ANTT[st.outcome]}; "
        f"root_id = {_label_to_nat(st.public_root)}; "
        f"config_id = {_label_to_nat(st.configuration_id)}; "
        f"profile_id = {_label_to_nat(st.profile_id)}; "
        f"feature_hash = {feature_hash}; "
        f"in_digest = {_hex64_to_nat(st.input_artifact_sha256)}; "
        f"out_digest = {_hex64_to_nat(st.output_artifact_sha256)}; "
        f"receipt_valid = {_bool_antt(receipt_valid)}; "
        f"axioms_none = {_bool_antt(axioms_none)}; "
        f"holes_zero = {_bool_antt(holes_zero)}; "
        f"progress_discharged_by_safety = {_bool_antt(prog_discharged)} "
        "}"
    )


def _cell_to_antt_record(
    cell: MatrixCell,
    res: CellEvaluationResult,
    *,
    m1_coverage_gate_digest: str,
) -> str:
    chain = cell.stage_evidence
    declared_deps = cell.dependency_digest_map()
    linked_deps = dict(sorted(chain.linkage_and_loading.dependency_digests.items()))
    declared_deps_nat = _hex64_to_nat(canonical_digest(declared_deps)) if declared_deps else 0
    linked_deps_nat = _hex64_to_nat(canonical_digest(linked_deps)) if linked_deps else 0

    feature_hash = _hex64_to_nat(canonical_digest(sorted(cell.feature_set)))
    claimed = cell.claimed_outcome if cell.claimed_outcome is not None else res.cell_outcome
    has_assumptions = bool(res.assumptions) or bool(res.progress_premises)

    s_src = _stage_to_antt_record(chain.source, cell, m1_coverage_gate_digest=m1_coverage_gate_digest)
    s_llvm = _stage_to_antt_record(chain.llvm_ir, cell, m1_coverage_gate_digest=m1_coverage_gate_digest)
    s_x86 = _stage_to_antt_record(chain.target_x86_64, cell, m1_coverage_gate_digest=m1_coverage_gate_digest)
    s_conc = _stage_to_antt_record(chain.concurrency_lowering, cell, m1_coverage_gate_digest=m1_coverage_gate_digest)
    s_link = _stage_to_antt_record(chain.linkage_and_loading, cell, m1_coverage_gate_digest=m1_coverage_gate_digest)

    return (
        "record {\n"
        f"  cell_key = {_label_to_nat(cell.cell_id)};\n"
        f"  root_id = {_label_to_nat(cell.public_root)};\n"
        f"  config_id = {_label_to_nat(cell.configuration_id)};\n"
        f"  profile_id = {_label_to_nat(cell.profile_axis.profile_id)};\n"
        f"  feature_hash = {feature_hash};\n"
        f"  artifact_digest = {_hex64_to_nat(cell.artifact_digest_sha256)};\n"
        f"  declared_deps_digest = {declared_deps_nat};\n"
        f"  linked_deps_digest = {linked_deps_nat};\n"
        f"  required_symbols_count = {res.required_symbols_count};\n"
        f"  present_symbols_count = {res.present_symbols_count};\n"
        f"  unresolved_reloc_count = {res.unresolved_reloc_count};\n"
        f"  resolved_reloc_count = {res.resolved_reloc_count};\n"
        f"  has_boundary = {_bool_antt(res.has_boundary)};\n"
        f"  has_assumptions = {_bool_antt(has_assumptions)};\n"
        f"  annotation_ready = {_bool_antt(res.annotation_ready_ok)};\n"
        f"  claimed_outcome = {_OUTCOME_TO_ANTT[claimed]};\n"
        f"  computed_outcome = {_OUTCOME_TO_ANTT[res.cell_outcome]};\n"
        f"  s_source = {s_src};\n"
        f"  s_llvm = {s_llvm};\n"
        f"  s_x86 = {s_x86};\n"
        f"  s_conc = {s_conc};\n"
        f"  s_link = {s_link}\n"
        "}"
    )


def _equiv_to_antt_record(eq: EquivalenceEvaluationResult) -> str:
    return (
        "record { "
        f"rep_artifact_digest = {_hex64_to_nat(eq.rep_artifact_digest_sha256)}; "
        f"mem_artifact_digest = {_hex64_to_nat(eq.mem_artifact_digest_sha256)}; "
        f"rep_deps_digest = {_hex64_to_nat(eq.rep_deps_digest)}; "
        f"mem_deps_digest = {_hex64_to_nat(eq.mem_deps_digest)}; "
        f"rep_compiler_id = {_label_to_nat(eq.rep_compiler_id)}; "
        f"mem_compiler_id = {_label_to_nat(eq.mem_compiler_id)}; "
        f"rep_profile_id = {_label_to_nat(eq.rep_profile_id)}; "
        f"mem_profile_id = {_label_to_nat(eq.mem_profile_id)}; "
        f"required_symbols_count = {eq.required_symbols_count}; "
        f"covered_symbols_count = {eq.covered_symbols_count}; "
        f"partition_receipt_nonzero = {_bool_antt(eq.partition_receipt_present)}; "
        f"justification_valid = {_bool_antt(eq.justified)} "
        "}"
    )


def generate_executable_matrix_obligations(
    spec: ExecutableMatrixSpec,
    clean_report: MatrixEvaluationReport,
    output_dir: Path | str,
    *,
    incremental_report: MatrixEvaluationReport | None = None,
    antt_root: str | Path = DEFAULT_CONTAINER_ANTT_ROOT,
    package: str = "matrix_obligations",
    allow_violated_probe: bool = False,
    claimed_verdict_override: str | None = None,
) -> GeneratedMatrixProofProject:
    """Emit a concrete AnTT proof project bound to the ACTUAL evaluated coverage matrix."""
    if clean_report.matrix_fingerprint != spec.matrix_fingerprint():
        raise MatrixProofError("clean_report.matrix_fingerprint does not match spec")
    if clean_report.overall_verdict not in {"complete-proved", "complete-conditional"} and not allow_violated_probe:
        raise MatrixProofError(
            f"refusing to generate positive AnTT obligations for non-complete matrix verdict ({clean_report.overall_verdict})"
        )

    incr = incremental_report if incremental_report is not None else clean_report
    clean_sem = clean_report.semantic_fingerprint()
    incr_sem = incr.semantic_fingerprint()
    if clean_sem != incr_sem and not allow_violated_probe:
        raise MatrixProofError("refusing to generate positive AnTT obligations when incremental diverges from clean")

    verdict_to_check = claimed_verdict_override if claimed_verdict_override is not None else clean_report.overall_verdict
    if verdict_to_check not in _VERDICT_TO_ANTT:
        raise MatrixProofError(f"invalid verdict {verdict_to_check!r}")

    root = Path(output_dir).resolve()
    root.mkdir(parents=True, exist_ok=True)
    src = root / "src"
    src.mkdir(exist_ok=True)
    shutil.copyfile(RULES_MODULE, src / "ExecutableMatrix.antt")

    cell_by_id = {c.cell_id: c for c in spec.cells}

    lines: list[str] = [
        f"-- Auto-generated M2 executable matrix obligations for {spec.matrix_id} ({spec.repo_kind})",
        f"-- Matrix fingerprint: {clean_report.matrix_fingerprint}",
        f"-- Clean semantic fingerprint: {clean_sem}",
        f"-- Incremental semantic fingerprint: {incr_sem}",
        "pub mod ExecutableMatrix",
        "from Prim.Native.Nat use ℕ",
        "from std.Bool use true, false, ◌&&◌",
        "from std.Path use ◌≡◌, refl",
        (
            f"from {package}.ExecutableMatrix use "
            "Outcome, o_proved, o_conditional, o_violated, o_unproved, o_unsupported, o_tool_error, "
            "MatrixVerdict, v_complete_proved, v_complete_conditional, v_incomplete, v_violated, v_unsupported, v_tool_error, "
            "StageFact, CellFact, EquivFact, CellList, c_nil, c_cons, EquivList, e_nil, e_cons, "
            "all_cells_handoff_ok, all_cells_config_bound_ok, all_cells_deps_ok, "
            "all_cells_symbols_relocs_ok, all_cells_stages_sound, all_cells_boundary_honest, "
            "all_cells_progress_separated, all_equivs_justified, "
            "all_roots_covered_ok, incremental_equiv_clean_ok, verdict_honest_ok, excluded_extensions_honest"
        ),
        "",
    ]

    cell_names: list[str] = []
    for idx, res in enumerate(clean_report.cell_results):
        cell = cell_by_id[res.cell_id]
        cname = f"cell_{idx}"
        cell_names.append(cname)
        lines.append(f"abbrev pub {cname} : CellFact")
        lines.append(
            f"{cname} = {_cell_to_antt_record(cell, res, m1_coverage_gate_digest=spec.m1_coverage_gate_digest)}"
        )
        lines.append("")

    cell_list_expr = "c_nil"
    for cname in reversed(cell_names):
        cell_list_expr = f"(c_cons {cname} {cell_list_expr})"
    lines.extend([
        "abbrev pub matrix_cells : CellList",
        f"matrix_cells = {cell_list_expr}",
        "",
    ])

    equiv_names: list[str] = []
    for idx, eq in enumerate(clean_report.equivalence_results):
        ename = f"equiv_{idx}"
        equiv_names.append(ename)
        lines.append(f"abbrev pub {ename} : EquivFact")
        lines.append(f"{ename} = {_equiv_to_antt_record(eq)}")
        lines.append("")

    equiv_list_expr = "e_nil"
    for ename in reversed(equiv_names):
        equiv_list_expr = f"(e_cons {ename} {equiv_list_expr})"
    lines.extend([
        "abbrev pub matrix_equivs : EquivList",
        f"matrix_equivs = {equiv_list_expr}",
        "",
        "pub handoff_chain_ok : all_cells_handoff_ok matrix_cells ≡ true",
        "handoff_chain_ok = refl",
        "",
        "pub config_binding_ok : all_cells_config_bound_ok matrix_cells ≡ true",
        "config_binding_ok = refl",
        "",
        "pub dep_digests_ok : all_cells_deps_ok matrix_cells ≡ true",
        "dep_digests_ok = refl",
        "",
        (
            f"pub all_roots_covered : "
            f"all_roots_covered_ok {clean_report.required_pairs_count} "
            f"{clean_report.covered_cells_count} {clean_report.covered_equivs_count} "
            f"{clean_report.missing_pairs_count} "
            "&& all_cells_symbols_relocs_ok matrix_cells ≡ true"
        ),
        "all_roots_covered = refl",
        "",
        "pub stages_sound_ok : all_cells_stages_sound matrix_cells ≡ true",
        "stages_sound_ok = refl",
        "",
        "pub equiv_classes_justified : all_equivs_justified matrix_equivs ≡ true",
        "equiv_classes_justified = refl",
        "",
        (
            f"pub incremental_equiv_clean : "
            f"incremental_equiv_clean_ok {_hex64_to_nat(clean_sem)} {_hex64_to_nat(incr_sem)} ≡ true"
        ),
        "incremental_equiv_clean = refl",
        "",
        (
            f"pub no_boundary_promoted_to_unconditional_proved : "
            f"all_cells_boundary_honest matrix_cells "
            f"&& verdict_honest_ok {_VERDICT_TO_ANTT[verdict_to_check]} matrix_cells "
            f"{clean_report.boundary_count} {clean_report.weakened_boundaries_count} "
            f"&& excluded_extensions_honest {clean_report.promoted_extensions_count} ≡ true"
        ),
        "no_boundary_promoted_to_unconditional_proved = refl",
        "",
        "pub progress_not_discharged_by_safety : all_cells_progress_separated matrix_cells ≡ true",
        "progress_not_discharged_by_safety = refl",
        "",
    ])

    lib_path = src / "Lib.antt"
    lib_path.write_text("\n".join(lines), encoding="utf-8")

    theorems = tuple(
        [f"{package}.{suffix}" for suffix in REQUIRED_MATRIX_THEOREM_SUFFIXES]
        + [f"{package}.{meta}" for meta in UNIVERSAL_META_THEOREMS]
    )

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
        + "\n",
        encoding="utf-8",
    )

    inputs_json = root / "inputs.json"
    inputs_json.write_text(
        json.dumps(
            {
                "matrix_id": spec.matrix_id,
                "repo_kind": spec.repo_kind,
                "matrix_fingerprint": clean_report.matrix_fingerprint,
                "evaluation_fingerprint": clean_report.evaluation_fingerprint(),
                "clean_semantic_fingerprint": clean_sem,
                "incremental_semantic_fingerprint": incr_sem,
                "m1_coverage_gate_digest": spec.m1_coverage_gate_digest,
                "overall_verdict": verdict_to_check,
                "cell_digest_table": clean_report.cell_digest_table,
                "dependency_digest_table": clean_report.dependency_digest_table,
                "theorems": list(theorems),
            },
            indent=2,
            sort_keys=True,
        )
        + "\n",
        encoding="utf-8",
    )

    tracked = [project_json, lib_path, src / "ExecutableMatrix.antt", inputs_json]
    input_hashes = {str(p.relative_to(root)): _file_sha256(p) for p in tracked}

    return GeneratedMatrixProofProject(
        project_dir=root,
        package=package,
        theorems=theorems,
        input_hashes=input_hashes,
        matrix_id=spec.matrix_id,
        repo_kind=spec.repo_kind,
        matrix_fingerprint=clean_report.matrix_fingerprint,
        evaluation_fingerprint=clean_report.evaluation_fingerprint(),
        clean_semantic_fingerprint=clean_sem,
        incremental_semantic_fingerprint=incr_sem,
        overall_verdict=verdict_to_check,
        m1_coverage_gate_digest=spec.m1_coverage_gate_digest,
        cell_digest_table=dict(clean_report.cell_digest_table),
        dependency_digest_table={k: dict(v) for k, v in clean_report.dependency_digest_table.items()},
        boundary_count=clean_report.boundary_count,
        active_boundary_ids=clean_report.active_boundary_ids,
        assumptions=clean_report.assumptions,
        progress_premises=clean_report.progress_premises,
        excluded_extensions=clean_report.excluded_extensions,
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


def verify_executable_matrix_proof(
    generated: GeneratedMatrixProofProject,
    *,
    container_image: str | None = None,
    antt_bin: str = "antt",
    antt_core_bin: str = "antt-core",
    timeout: int = 300,
) -> ExecutableMatrixReceipt:
    """Replay generated matrix obligations through `antt` AND `antt-core --kernel both` (ZERO axioms, ZERO holes)."""
    root = generated.project_dir
    cache = root / "proof-cache"
    if cache.exists():
        shutil.rmtree(cache)
    cache.mkdir(parents=True)

    before = {rel: _file_sha256(root / rel) for rel in generated.input_hashes}
    if before != generated.input_hashes:
        raise MatrixProofError("matrix proof project inputs modified before verification")

    show_args: list[str] = []
    for thm in generated.theorems:
        show_args.extend(["--show", thm])

    if container_image:
        mount_spec = f"{root}:{root}:rw"
        elab_cmd = [
            "podman",
            "run",
            "--rm",
            "--network",
            "none",
            "--userns=keep-id",
            "-v",
            mount_spec,
            "-w",
            str(root),
            "-e",
            f"ANTT_CACHE_DIR={cache}",
            container_image,
            antt_bin,
            "check",
            "src",
        ]
        kernel_cmd = [
            "podman",
            "run",
            "--rm",
            "--network",
            "none",
            "--userns=keep-id",
            "-v",
            mount_spec,
            "-w",
            str(root),
            container_image,
            antt_core_bin,
            "--kernel",
            "both",
            "--allow-native-ext",
            "nat",
            *show_args,
            str(cache),
        ]
        elab_rc, elab_out = _run_cmd(elab_cmd, cwd=root, timeout=timeout)
    else:
        env = {**os.environ, "ANTT_CACHE_DIR": str(cache)}
        elab_rc, elab_out = _run_cmd([antt_bin, "check", "src"], cwd=root, env=env, timeout=timeout)
        kernel_cmd = [
            antt_core_bin,
            "--kernel",
            "both",
            "--allow-native-ext",
            "nat",
            *show_args,
            str(cache),
        ]

    (root / "antt.log").write_text(elab_out, encoding="utf-8")

    binding_kwargs = dict(
        overall_verdict=generated.overall_verdict,
        matrix_id=generated.matrix_id,
        repo_kind=generated.repo_kind,
        matrix_fingerprint=generated.matrix_fingerprint,
        evaluation_fingerprint=generated.evaluation_fingerprint,
        clean_semantic_fingerprint=generated.clean_semantic_fingerprint,
        incremental_semantic_fingerprint=generated.incremental_semantic_fingerprint,
        m1_coverage_gate_digest=generated.m1_coverage_gate_digest,
        cell_digest_table=generated.cell_digest_table,
        dependency_digest_table=generated.dependency_digest_table,
        boundary_count=generated.boundary_count,
        active_boundary_ids=generated.active_boundary_ids,
        assumptions=generated.assumptions,
        progress_premises=generated.progress_premises,
        excluded_extensions=generated.excluded_extensions,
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
            reason=f"antt elaboration rejected matrix obligations (exit={elab_rc})",
            **binding_kwargs,
        )

    hole_counts = re.findall(r"(\d+)\s+with holes", elab_out)
    rejected_counts = re.findall(r"(\d+)\s+rejected", elab_out)
    holes_zero = (
        len(hole_counts) >= 2
        and all(c == "0" for c in hole_counts)
        and len(rejected_counts) >= 2
        and all(c == "0" for c in rejected_counts)
    )

    kern_rc, kern_out = _run_cmd(kernel_cmd, cwd=root, timeout=timeout)
    (root / "antt-core.log").write_text(kern_out, encoding="utf-8")

    after = {rel: _file_sha256(root / rel) for rel in generated.input_hashes}
    if after != before:
        raise MatrixProofError("matrix proof project inputs changed during dual-kernel verification")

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
    axiom_values = re.findall(r"\baxioms:\s*([^\n;]+)", kern_out)
    axioms_none = (
        len(axiom_values) == len(generated.theorems)
        and all(v.strip() == "none" for v in axiom_values)
    )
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
                f"axioms_none={axioms_none}, holes_zero={holes_zero}, passed={passed_marker}, missing={missing}"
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


def _is_unique_nonempty_str_list(value: Any) -> bool:
    if not isinstance(value, list):
        return False
    seen: set[str] = set()
    for item in value:
        if type(item) is not str or not item.strip() or item in seen:
            return False
        seen.add(item)
    return True


def validate_executable_matrix_evidence(
    evidence: dict[str, Any],
    *,
    expected_matrix_fingerprint: str | None = None,
    expected_report: MatrixEvaluationReport | None = None,
    project_dir: Path | str | None = None,
) -> tuple[bool, str]:
    """Strict fail-closed validator for ExecutableMatrixReceipt evidence payloads."""
    if not isinstance(evidence, dict):
        return False, "matrix evidence must be a dictionary"
    if evidence.get("evidence_kind") != MATRIX_RECEIPT_KIND:
        return False, f"invalid evidence_kind={evidence.get('evidence_kind')!r}, expected {MATRIX_RECEIPT_KIND!r}"
    schema_version = evidence.get("schema_version")
    if type(schema_version) is not int or schema_version != MATRIX_SCHEMA_VERSION:
        return False, f"unsupported schema_version={schema_version!r}"
    if evidence.get("repo_kind") not in REPO_KINDS:
        return False, f"invalid repo_kind={evidence.get('repo_kind')!r}"
    matrix_id = evidence.get("matrix_id")
    if type(matrix_id) is not str or not matrix_id.strip():
        return False, "matrix_id must be a non-empty string"

    # 1. Cryptographic receipt fingerprint integrity check (rejects ANY field tampering!).
    stored_fp = evidence.get("receipt_fingerprint")
    if not is_hex64(stored_fp) or stored_fp != compute_matrix_receipt_fingerprint(evidence):
        return False, "receipt_fingerprint mismatch (matrix evidence tampered or forged)"

    # 2. Dual-kernel proof status & zero-axiom/zero-hole checks (strictly guarding bool-is-int!).
    if evidence.get("status") != "proved":
        return False, f"dual-kernel replay status={evidence.get('status')!r} != 'proved'"
    if evidence.get("reason") is not None:
        return False, f"proved receipt must have reason=None, got {evidence.get('reason')!r}"
    if evidence.get("kernel_mode") != "both":
        return False, f"kernel_mode={evidence.get('kernel_mode')!r} != 'both'"
    if evidence.get("axioms_none") is not True:
        return False, "missing verified axioms_none=True receipt"
    if evidence.get("holes_zero") is not True:
        return False, "missing verified holes_zero=True receipt"
    elab_rc = evidence.get("elaboration_exit_code")
    kern_rc = evidence.get("kernel_exit_code")
    if type(elab_rc) is not int or elab_rc != 0 or type(kern_rc) is not int or kern_rc != 0:
        return False, "elaboration_exit_code and kernel_exit_code must both be integer 0"

    # 3. Overall verdict & #219 boundary honesty check.
    verdict = evidence.get("overall_verdict")
    if verdict not in {"complete-proved", "complete-conditional"}:
        return False, f"overall_verdict={verdict!r} is not a complete executable verdict"
    bcount = evidence.get("boundary_count")
    if type(bcount) is not int or bcount < 0:
        return False, "boundary_count must be a non-negative integer"
    active_bids = evidence.get("active_boundary_ids")
    assumptions = evidence.get("assumptions")
    premises = evidence.get("progress_premises")
    if (
        not _is_unique_nonempty_str_list(active_bids)
        or not _is_unique_nonempty_str_list(assumptions)
        or not _is_unique_nonempty_str_list(premises)
    ):
        return False, "active_boundary_ids, assumptions, and progress_premises must be lists of unique non-empty strings"
    if len(active_bids) != bcount:
        return False, "boundary_count disagrees with len(active_boundary_ids)"
    if (bcount > 0 or assumptions or premises) and verdict == "complete-proved":
        return False, "illegal boundary/assumption promotion: complete-proved forbidden when boundaries/assumptions/premises exist"

    # 4. Digest & clean-vs-incremental semantic binding checks.
    for field_name in (
        "matrix_fingerprint",
        "evaluation_fingerprint",
        "clean_semantic_fingerprint",
        "incremental_semantic_fingerprint",
        "m1_coverage_gate_digest",
    ):
        if not is_hex64(evidence.get(field_name)):
            return False, f"invalid or missing {field_name}"
    if evidence["clean_semantic_fingerprint"] != evidence["incremental_semantic_fingerprint"]:
        return False, "clean_semantic_fingerprint != incremental_semantic_fingerprint"

    # 5. Cell & dependency digest table integrity.
    cell_table = evidence.get("cell_digest_table")
    dep_table = evidence.get("dependency_digest_table")
    if not isinstance(cell_table, dict) or not cell_table:
        return False, "cell_digest_table must be a non-empty mapping"
    if not isinstance(dep_table, dict) or set(dep_table.keys()) != set(cell_table.keys()):
        return False, "dependency_digest_table keys must match cell_digest_table keys"
    for cid, cdig in cell_table.items():
        if type(cid) is not str or not cid.strip() or not is_hex64(cdig):
            return False, f"invalid artifact digest for cell {cid!r}"
        deps = dep_table[cid]
        if (
            not isinstance(deps, dict)
            or not deps
            or not all(type(dn) is str and dn.strip() and is_hex64(d) for dn, d in deps.items())
        ):
            return False, f"invalid dependency digest table for cell {cid!r}"

    # 6. Excluded extensions schema & honesty check.
    excluded = evidence.get("excluded_extensions")
    if not isinstance(excluded, list):
        return False, "excluded_extensions must be a list"
    required_ext_keys = {"extension_id", "category", "dimension", "status", "reason"}
    seen_ext_ids: set[str] = set()
    for item in excluded:
        if not isinstance(item, dict) or set(item.keys()) != required_ext_keys:
            return False, f"malformed excluded extension entry: {item!r}"
        eid = item["extension_id"]
        if type(eid) is not str or not eid.strip() or eid in seen_ext_ids:
            return False, f"invalid or duplicate excluded extension_id: {eid!r}"
        seen_ext_ids.add(eid)
        if item["category"] not in EXCLUDED_EXTENSION_CATEGORIES:
            return False, f"invalid excluded extension category: {item['category']!r}"
        if type(item["dimension"]) is not str or not item["dimension"].strip():
            return False, f"invalid excluded extension dimension: {item['dimension']!r}"
        if item["status"] not in ALLOWED_EXCLUDED_STATUSES:
            return False, f"excluded extension entry illegally promoted: {item!r}"
        if type(item["reason"]) is not str:
            return False, f"excluded extension reason must be a string: {item!r}"

    # 7. Exact single-package theorem set verification (9 matrix theorems + 6 universal meta-theorems).
    thms = evidence.get("theorems_verified")
    if not isinstance(thms, list) or not thms or not all(type(t) is str and t for t in thms):
        return False, "theorems_verified must be a non-empty list of theorem names"
    handoff_matches = [t for t in thms if t.endswith(".handoff_chain_ok")]
    if len(handoff_matches) != 1:
        return False, "theorems_verified must contain exactly one '<pkg>.handoff_chain_ok' theorem"
    pkg = handoff_matches[0][: -len(".handoff_chain_ok")]
    if not _PACKAGE_IDENT_RE.fullmatch(pkg):
        return False, f"invalid theorem package prefix {pkg!r}"
    expected_theorems = {f"{pkg}.{s}" for s in REQUIRED_MATRIX_THEOREM_SUFFIXES} | {
        f"{pkg}.{m}" for m in UNIVERSAL_META_THEOREMS
    }
    if len(thms) != len(expected_theorems) or set(thms) != expected_theorems:
        return False, "theorems_verified does not match the exact expected single-package theorem set"

    # 8. Proof input_hashes exact file set + pinned ExecutableMatrix.antt rule module hash.
    ihashes = evidence.get("input_hashes")
    required_files = {"antt-project.json", "src/Lib.antt", "src/ExecutableMatrix.antt", "inputs.json"}
    if not isinstance(ihashes, dict) or set(ihashes.keys()) != required_files:
        return False, f"input_hashes keys must equal {sorted(required_files)}"
    if not all(is_hex64(h) for h in ihashes.values()):
        return False, "input_hashes contains invalid SHA-256 digest"
    expected_rules_sha = _file_sha256(RULES_MODULE)
    if ihashes["src/ExecutableMatrix.antt"] != expected_rules_sha:
        return False, "src/ExecutableMatrix.antt hash does not match trusted ExecutableMatrix.antt rule module"
    if project_dir is not None:
        root = Path(project_dir).resolve()
        for rel, expected_sha in ihashes.items():
            target = root / rel
            if not target.is_file() or _file_sha256(target) != expected_sha:
                return False, f"on-disk proof project file {rel!r} missing or modified"

    # 9. Cross-matrix / report binding checks.
    if expected_matrix_fingerprint is not None and evidence["matrix_fingerprint"] != expected_matrix_fingerprint:
        return False, "cross-matrix replay rejected: matrix_fingerprint mismatch"

    if expected_report is not None:
        if (
            evidence.get("matrix_id") != expected_report.matrix_id
            or evidence.get("repo_kind") != expected_report.repo_kind
            or evidence.get("matrix_fingerprint") != expected_report.matrix_fingerprint
            or evidence.get("evaluation_fingerprint") != expected_report.evaluation_fingerprint()
            or evidence.get("m1_coverage_gate_digest") != expected_report.m1_coverage_gate_digest
            or evidence.get("overall_verdict") != expected_report.overall_verdict
            or evidence.get("cell_digest_table") != expected_report.cell_digest_table
            or evidence.get("dependency_digest_table") != expected_report.dependency_digest_table
            or evidence.get("boundary_count") != expected_report.boundary_count
            or evidence.get("active_boundary_ids") != list(expected_report.active_boundary_ids)
            or evidence.get("assumptions") != list(expected_report.assumptions)
            or evidence.get("progress_premises") != list(expected_report.progress_premises)
            or evidence.get("excluded_extensions") != list(expected_report.excluded_extensions)
        ):
            return False, "matrix receipt does not match expected_report"

    return True, "checked executable matrix evidence, cryptographic bindings, and dual-kernel replay verified"
