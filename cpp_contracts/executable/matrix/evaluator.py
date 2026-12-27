"""Clean & incremental M2 executable coverage matrix evaluator, cache, attribution, and telemetry (#210).

Evaluates every matrix cell fail-closed across the continuous 5-stage proof chain:
  source -> llvm_ir -> target_x86_64 -> concurrency_lowering -> linkage_and_loading

Enforces:
  - Complete reachability coverage across all declared (public_root, configuration_id) pairs
  - Feature-gated reachable symbol completeness (catching omitted feature-only symbols)
  - Continuous cryptographic artifact digest handoff across all 5 stages
  - Per-stage (public_root, configuration_id, profile_id, feature_set) binding (catching profile swaps)
  - Linked dependency digest pinning (catching dependency drift and invalidating incremental cache)
  - Strict stage evidence allowlisting (calling #201 validate_preservation_evidence on llvm_ir;
    rejecting compilation-only / hash-only / differential-run-only / disassembly-only claims)
  - #219 trust boundary honesty (never promoting boundary or conditional cells to unconditional proved)
  - Strict separation of safety and progress (progress.discharged_by_safety == False always)
  - Justified equivalence classes (identical artifact digest, identical dependency digests, matching
    compiler/profile, valid partition receipt, and full member symbol coverage)
  - Exact clean-vs-incremental semantic equivalence with real measured time & memory telemetry.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import resource
import time
import tracemalloc
from typing import Any

from cpp_contracts.coverage_gate import ALLOWED_BOUNDARY_VERDICTS
from cpp_contracts.executable.llvm_ir import validate_preservation_evidence
from cpp_contracts.shared.schema import canonical_digest

from .schema import (
    ALLOWED_EXCLUDED_STATUSES,
    COVERED_LOADER_ABI,
    COVERED_MEMORY_MODEL,
    COVERED_TARGET_TRIPLE,
    FORBIDDEN_NON_PROOF_EVIDENCE_KINDS,
    MATRIX_EVALUATION_KIND,
    MATRIX_SCHEMA_VERSION,
    STAGE_EVIDENCE_KINDS,
    STAGE_ORDER,
    BoundaryEntry,
    DeclaredConfiguration,
    EquivalenceJustification,
    ExecutableMatrixSpec,
    MatrixCell,
    PublicRootRequirement,
    StageEvidence,
    compute_equivalence_justification_fingerprint,
    compute_stage_payload_fingerprint,
    is_hex64,
    make_cell_id,
)

_OUTCOME_PRECEDENCE = {
    "proved": 0,
    "conditional": 1,
    "unproved": 2,
    "unsupported": 3,
    "violated": 4,
    "tool-error": 5,
}

_VIOLATION_FAILURE_CODES = frozenset({
    "stage-handoff-broken",
    "profile-swap",
    "dependency-drift",
    "stage-evidence-invalid",
    "boundary-promotion",
    "progress-safety-conflation",
    "unresolved-relocation",
    "equivalence-unjustified",
    "excluded-extension-promoted",
    "missing-feature-symbol",
    "incremental-divergence",
})


def _combine_outcome(a: str, b: str) -> str:
    return a if _OUTCOME_PRECEDENCE[a] >= _OUTCOME_PRECEDENCE[b] else b


@dataclass(frozen=True)
class FailureAttribution:
    """Exact fail-closed attribution for any matrix verification failure."""

    code: str
    public_root: str
    configuration_id: str
    stage: str
    message: str
    cell_id: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "code": self.code,
            "public_root": self.public_root,
            "configuration_id": self.configuration_id,
            "stage": self.stage,
            "message": self.message,
            "cell_id": self.cell_id,
        }


@dataclass(frozen=True)
class CellEvaluationResult:
    """Evaluated per-cell outcome, stage breakdown, assumptions, boundaries, and failures."""

    cell_id: str
    repo_kind: str
    public_root: str
    configuration_id: str
    profile_id: str
    feature_set: tuple[str, ...]
    equivalence_class_id: str
    artifact_digest_sha256: str
    cell_input_digest: str
    dependency_table_digest: str
    stage_outcomes: dict[str, str]
    cell_outcome: str
    handoff_chain_ok: bool
    config_binding_ok: bool
    dep_digests_ok: bool
    symbols_complete_ok: bool
    relocations_resolved_ok: bool
    annotation_ready_ok: bool
    boundary_honest_ok: bool
    progress_separated_ok: bool
    stage_evidence_ok: bool
    has_boundary: bool
    boundary_ids: tuple[str, ...]
    assumptions: tuple[str, ...]
    progress_premises: tuple[str, ...]
    required_symbols_count: int
    present_symbols_count: int
    unresolved_reloc_count: int
    resolved_reloc_count: int
    failures: tuple[FailureAttribution, ...]
    from_cache: bool = False
    eval_time_ms: float = 0.0

    def semantic_dict(self) -> dict[str, Any]:
        """Deterministic representation excluding timing & cache hit metadata."""
        return {
            "cell_id": self.cell_id,
            "repo_kind": self.repo_kind,
            "public_root": self.public_root,
            "configuration_id": self.configuration_id,
            "profile_id": self.profile_id,
            "feature_set": list(self.feature_set),
            "equivalence_class_id": self.equivalence_class_id,
            "artifact_digest_sha256": self.artifact_digest_sha256,
            "cell_input_digest": self.cell_input_digest,
            "dependency_table_digest": self.dependency_table_digest,
            "stage_outcomes": dict(self.stage_outcomes),
            "cell_outcome": self.cell_outcome,
            "handoff_chain_ok": self.handoff_chain_ok,
            "config_binding_ok": self.config_binding_ok,
            "dep_digests_ok": self.dep_digests_ok,
            "symbols_complete_ok": self.symbols_complete_ok,
            "relocations_resolved_ok": self.relocations_resolved_ok,
            "annotation_ready_ok": self.annotation_ready_ok,
            "boundary_honest_ok": self.boundary_honest_ok,
            "progress_separated_ok": self.progress_separated_ok,
            "stage_evidence_ok": self.stage_evidence_ok,
            "has_boundary": self.has_boundary,
            "boundary_ids": list(self.boundary_ids),
            "assumptions": list(self.assumptions),
            "progress_premises": list(self.progress_premises),
            "required_symbols_count": self.required_symbols_count,
            "present_symbols_count": self.present_symbols_count,
            "unresolved_reloc_count": self.unresolved_reloc_count,
            "resolved_reloc_count": self.resolved_reloc_count,
            "failures": [f.to_dict() for f in self.failures],
        }

    def to_dict(self) -> dict[str, Any]:
        out = self.semantic_dict()
        out["from_cache"] = self.from_cache
        out["eval_time_ms"] = round(self.eval_time_ms, 6)
        return out

    def result_digest(self) -> str:
        return canonical_digest(self.semantic_dict())

    @classmethod
    def from_semantic_dict(
        cls,
        data: dict[str, Any],
        *,
        from_cache: bool = True,
        eval_time_ms: float = 0.0,
    ) -> CellEvaluationResult:
        return cls(
            cell_id=data["cell_id"],
            repo_kind=data["repo_kind"],
            public_root=data["public_root"],
            configuration_id=data["configuration_id"],
            profile_id=data["profile_id"],
            feature_set=tuple(data["feature_set"]),
            equivalence_class_id=data["equivalence_class_id"],
            artifact_digest_sha256=data["artifact_digest_sha256"],
            cell_input_digest=data["cell_input_digest"],
            dependency_table_digest=data["dependency_table_digest"],
            stage_outcomes=dict(data["stage_outcomes"]),
            cell_outcome=data["cell_outcome"],
            handoff_chain_ok=bool(data["handoff_chain_ok"]),
            config_binding_ok=bool(data["config_binding_ok"]),
            dep_digests_ok=bool(data["dep_digests_ok"]),
            symbols_complete_ok=bool(data["symbols_complete_ok"]),
            relocations_resolved_ok=bool(data["relocations_resolved_ok"]),
            annotation_ready_ok=bool(data["annotation_ready_ok"]),
            boundary_honest_ok=bool(data["boundary_honest_ok"]),
            progress_separated_ok=bool(data["progress_separated_ok"]),
            stage_evidence_ok=bool(data["stage_evidence_ok"]),
            has_boundary=bool(data["has_boundary"]),
            boundary_ids=tuple(data["boundary_ids"]),
            assumptions=tuple(data["assumptions"]),
            progress_premises=tuple(data["progress_premises"]),
            required_symbols_count=int(data["required_symbols_count"]),
            present_symbols_count=int(data["present_symbols_count"]),
            unresolved_reloc_count=int(data["unresolved_reloc_count"]),
            resolved_reloc_count=int(data["resolved_reloc_count"]),
            failures=tuple(FailureAttribution(**f) for f in data["failures"]),
            from_cache=from_cache,
            eval_time_ms=eval_time_ms,
        )


@dataclass(frozen=True)
class EquivalenceEvaluationResult:
    """Evaluated justification outcome for a non-representative equivalent configuration."""

    equivalence_class_id: str
    representative_cell_id: str
    member_configuration_id: str
    public_root: str
    justified: bool
    effective_outcome: str
    rep_artifact_digest_sha256: str
    mem_artifact_digest_sha256: str
    rep_deps_digest: str
    mem_deps_digest: str
    rep_compiler_id: str
    mem_compiler_id: str
    rep_profile_id: str
    mem_profile_id: str
    required_symbols_count: int
    covered_symbols_count: int
    partition_receipt_present: bool
    failures: tuple[FailureAttribution, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "equivalence_class_id": self.equivalence_class_id,
            "representative_cell_id": self.representative_cell_id,
            "member_configuration_id": self.member_configuration_id,
            "public_root": self.public_root,
            "justified": self.justified,
            "effective_outcome": self.effective_outcome,
            "rep_artifact_digest_sha256": self.rep_artifact_digest_sha256,
            "mem_artifact_digest_sha256": self.mem_artifact_digest_sha256,
            "rep_deps_digest": self.rep_deps_digest,
            "mem_deps_digest": self.mem_deps_digest,
            "rep_compiler_id": self.rep_compiler_id,
            "mem_compiler_id": self.mem_compiler_id,
            "rep_profile_id": self.rep_profile_id,
            "mem_profile_id": self.mem_profile_id,
            "required_symbols_count": self.required_symbols_count,
            "covered_symbols_count": self.covered_symbols_count,
            "partition_receipt_present": self.partition_receipt_present,
            "failures": [f.to_dict() for f in self.failures],
        }


@dataclass(frozen=True)
class MatrixTelemetry:
    """Real measured verification time, memory, cache behavior, and runtime overhead telemetry."""

    mode: str  # "clean" | "incremental"
    verification_time_ms: float
    peak_memory_kib: int
    traced_peak_memory_kib: int
    total_cells: int
    cache_hits: int
    cache_misses: int
    reverified_cells: int
    runtime_overhead_ns: int
    runtime_overhead_budget_ns: int | None = None
    within_overhead_budget: bool | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "mode": self.mode,
            "verification_time_ms": round(self.verification_time_ms, 6),
            "peak_memory_kib": self.peak_memory_kib,
            "traced_peak_memory_kib": self.traced_peak_memory_kib,
            "total_cells": self.total_cells,
            "cache_hits": self.cache_hits,
            "cache_misses": self.cache_misses,
            "reverified_cells": self.reverified_cells,
            "runtime_overhead_ns": self.runtime_overhead_ns,
            "runtime_overhead_budget_ns": self.runtime_overhead_budget_ns,
            "within_overhead_budget": self.within_overhead_budget,
        }


class MatrixCellCache:
    """Content-addressed cell cache for incremental matrix replay with integrity digests."""

    def __init__(self, entries: dict[str, dict[str, Any]] | None = None) -> None:
        self._entries: dict[str, dict[str, Any]] = dict(entries) if entries else {}

    def __len__(self) -> int:
        return len(self._entries)

    def keys(self) -> list[str]:
        return sorted(self._entries.keys())

    def put(self, cell_input_digest: str, result: CellEvaluationResult) -> None:
        semantic = result.semantic_dict()
        entry_sha256 = canonical_digest({
            "cell_input_digest": cell_input_digest,
            "semantic": semantic,
        })
        self._entries[cell_input_digest] = {
            "cell_input_digest": cell_input_digest,
            "semantic": semantic,
            "entry_sha256": entry_sha256,
        }

    def lookup(self, cell_input_digest: str, expected_cell_id: str) -> tuple[str, CellEvaluationResult | None, str]:
        """Return (status, result_or_None, reason) where status in {'miss', 'hit', 'corrupt'}."""
        raw = self._entries.get(cell_input_digest)
        if raw is None:
            return "miss", None, "not in cache"
        if not isinstance(raw, dict):
            return "corrupt", None, "cache entry is not a dict"
        semantic = raw.get("semantic")
        stored_key = raw.get("cell_input_digest")
        stored_sha = raw.get("entry_sha256")
        if not isinstance(semantic, dict) or stored_key != cell_input_digest or not is_hex64(stored_sha):
            return "corrupt", None, "cache entry schema or key mismatch"
        expected_sha = canonical_digest({
            "cell_input_digest": cell_input_digest,
            "semantic": semantic,
        })
        if stored_sha != expected_sha:
            return "corrupt", None, "cache entry_sha256 integrity mismatch (tampered)"
        if semantic.get("cell_id") != expected_cell_id or semantic.get("cell_input_digest") != cell_input_digest:
            return "corrupt", None, "cache entry cell_id/cell_input_digest binding mismatch"
        try:
            res = CellEvaluationResult.from_semantic_dict(semantic, from_cache=True, eval_time_ms=0.0)
        except (KeyError, TypeError, ValueError) as exc:
            return "corrupt", None, f"cache entry deserialization failed: {exc}"
        return "hit", res, "ok"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "executable-matrix-cell-cache",
            "schema_version": MATRIX_SCHEMA_VERSION,
            "entries": dict(sorted(self._entries.items())),
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> MatrixCellCache:
        return cls(entries=dict(data.get("entries", {})))

    def save(self, path: Path | str) -> Path:
        target = Path(path)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(self.to_dict(), indent=2, sort_keys=True) + "\n", encoding="utf-8")
        return target

    @classmethod
    def load(cls, path: Path | str) -> MatrixCellCache:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
        return cls.from_dict(data)


@dataclass(frozen=True)
class MatrixEvaluationReport:
    """Consolidated M2 executable coverage matrix evaluation report."""

    matrix_id: str
    repo_kind: str
    matrix_fingerprint: str
    m1_coverage_gate_digest: str
    mode: str
    overall_verdict: str
    required_pairs_count: int
    covered_cells_count: int
    covered_equivs_count: int
    missing_pairs_count: int
    promoted_extensions_count: int
    weakened_boundaries_count: int
    cell_results: tuple[CellEvaluationResult, ...]
    equivalence_results: tuple[EquivalenceEvaluationResult, ...]
    failures: tuple[FailureAttribution, ...]
    outcome_counts: dict[str, int]
    stage_outcome_counts: dict[str, dict[str, int]]
    assumptions: tuple[str, ...]
    progress_premises: tuple[str, ...]
    boundary_count: int
    active_boundary_ids: tuple[str, ...]
    excluded_extensions: tuple[dict[str, Any], ...]
    all_roots_covered: bool
    equiv_classes_justified: bool
    all_handoffs_ok: bool
    all_configs_bound_ok: bool
    all_deps_pinned_ok: bool
    all_symbols_complete_ok: bool
    all_boundaries_honest_ok: bool
    all_progress_separated_ok: bool
    all_stage_evidence_ok: bool
    incremental_matches_clean: bool | None
    cell_digest_table: dict[str, str]
    dependency_digest_table: dict[str, dict[str, str]]
    telemetry: MatrixTelemetry

    def semantic_dict(self) -> dict[str, Any]:
        """Deterministic semantic payload (invariant between clean and incremental replay)."""
        return {
            "kind": MATRIX_EVALUATION_KIND,
            "schema_version": MATRIX_SCHEMA_VERSION,
            "matrix_id": self.matrix_id,
            "repo_kind": self.repo_kind,
            "matrix_fingerprint": self.matrix_fingerprint,
            "m1_coverage_gate_digest": self.m1_coverage_gate_digest,
            "overall_verdict": self.overall_verdict,
            "required_pairs_count": self.required_pairs_count,
            "covered_cells_count": self.covered_cells_count,
            "covered_equivs_count": self.covered_equivs_count,
            "missing_pairs_count": self.missing_pairs_count,
            "promoted_extensions_count": self.promoted_extensions_count,
            "weakened_boundaries_count": self.weakened_boundaries_count,
            "cell_results": [c.semantic_dict() for c in self.cell_results],
            "equivalence_results": [e.to_dict() for e in self.equivalence_results],
            "failures": [f.to_dict() for f in self.failures],
            "outcome_counts": dict(sorted(self.outcome_counts.items())),
            "stage_outcome_counts": {
                st: dict(sorted(counts.items()))
                for st, counts in sorted(self.stage_outcome_counts.items())
            },
            "assumptions": list(self.assumptions),
            "progress_premises": list(self.progress_premises),
            "boundary_count": self.boundary_count,
            "active_boundary_ids": list(self.active_boundary_ids),
            "excluded_extensions": list(self.excluded_extensions),
            "all_roots_covered": self.all_roots_covered,
            "equiv_classes_justified": self.equiv_classes_justified,
            "all_handoffs_ok": self.all_handoffs_ok,
            "all_configs_bound_ok": self.all_configs_bound_ok,
            "all_deps_pinned_ok": self.all_deps_pinned_ok,
            "all_symbols_complete_ok": self.all_symbols_complete_ok,
            "all_boundaries_honest_ok": self.all_boundaries_honest_ok,
            "all_progress_separated_ok": self.all_progress_separated_ok,
            "all_stage_evidence_ok": self.all_stage_evidence_ok,
            "cell_digest_table": dict(sorted(self.cell_digest_table.items())),
            "dependency_digest_table": {
                cid: dict(sorted(deps.items()))
                for cid, deps in sorted(self.dependency_digest_table.items())
            },
        }

    def semantic_fingerprint(self) -> str:
        return canonical_digest(self.semantic_dict())

    def evaluation_fingerprint(self) -> str:
        return canonical_digest({
            "semantic": self.semantic_dict(),
            "mode": self.mode,
            "incremental_matches_clean": self.incremental_matches_clean,
        })

    def to_dict(self) -> dict[str, Any]:
        out = self.semantic_dict()
        out["mode"] = self.mode
        out["incremental_matches_clean"] = self.incremental_matches_clean
        out["semantic_fingerprint"] = self.semantic_fingerprint()
        out["evaluation_fingerprint"] = self.evaluation_fingerprint()
        out["telemetry"] = self.telemetry.to_dict()
        return out


# ---------------------------------------------------------------------------
# Strict per-stage cryptographic validation
# ---------------------------------------------------------------------------


def _check_dual_kernel_fields(payload: dict[str, Any], stage_name: str) -> tuple[bool, str]:
    if payload.get("dual_kernel_replay") != "proved":
        return False, f"{stage_name} payload dual_kernel_replay={payload.get('dual_kernel_replay')!r} != 'proved'"
    if payload.get("kernel_mode") != "both":
        return False, f"{stage_name} payload kernel_mode={payload.get('kernel_mode')!r} != 'both'"
    if payload.get("axioms_none") is not True:
        return False, f"{stage_name} payload requires axioms_none=True"
    if payload.get("holes_zero") is not True:
        return False, f"{stage_name} payload requires holes_zero=True"
    thms = payload.get("theorems_verified")
    if not isinstance(thms, list) or not thms or not all(isinstance(t, str) and t.strip() for t in thms):
        return False, f"{stage_name} payload requires non-empty theorems_verified list"
    return True, "ok"


def validate_stage_evidence(
    stage: StageEvidence,
    cell: MatrixCell,
    *,
    m1_coverage_gate_digest: str,
) -> tuple[bool, list[FailureAttribution]]:
    """Fail-closed cryptographic & semantic validation of a single stage receipt."""
    failures: list[FailureAttribution] = []
    cid = cell.cell_id
    root = cell.public_root
    cfg = cell.configuration_id
    sname = stage.stage
    payload = stage.payload

    # 1. Explicitly reject compilation-only, hash-only, differential-run-only, disassembly-only claims.
    if stage.evidence_kind in FORBIDDEN_NON_PROOF_EVIDENCE_KINDS:
        failures.append(
            FailureAttribution(
                code="stage-evidence-invalid",
                public_root=root,
                configuration_id=cfg,
                stage=sname,
                message=(
                    f"forbidden non-proof evidence_kind={stage.evidence_kind!r}: "
                    "compilation, hashes, differential runs, and disassembly alone cannot establish preservation"
                ),
                cell_id=cid,
            )
        )
        return False, failures

    expected_kind = STAGE_EVIDENCE_KINDS[sname]
    if stage.evidence_kind != expected_kind:
        failures.append(
            FailureAttribution(
                code="stage-evidence-invalid",
                public_root=root,
                configuration_id=cfg,
                stage=sname,
                message=f"stage {sname} requires evidence_kind={expected_kind!r}, got {stage.evidence_kind!r}",
                cell_id=cid,
            )
        )
        return False, failures

    # 2. Check stage outcome & annotation_status on ALL stages (never conflate readiness with proof outcomes).
    if stage.outcome not in {"proved", "conditional"}:
        failures.append(
            FailureAttribution(
                code="stage-non-passing",
                public_root=root,
                configuration_id=cfg,
                stage=sname,
                message=f"stage {sname} has non-passing outcome {stage.outcome!r}",
                cell_id=cid,
            )
        )
    if stage.annotation_status != "ready":
        failures.append(
            FailureAttribution(
                code="annotation-pending",
                public_root=root,
                configuration_id=cfg,
                stage=sname,
                message=f"stage {sname} annotation_status={stage.annotation_status!r} blocks complete verdict",
                cell_id=cid,
            )
        )

    # 3. Check progress separation & progress outcome validity if progress metadata is present on ANY stage.
    if stage.progress is not None:
        if stage.progress.discharged_by_safety is not False:
            failures.append(
                FailureAttribution(
                    code="progress-safety-conflation",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"stage {sname} illegally sets progress.discharged_by_safety=True",
                    cell_id=cid,
                )
            )
        if stage.progress.outcome in {"violated", "unsupported", "tool-error"}:
            failures.append(
                FailureAttribution(
                    code="stage-non-passing",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"stage {sname} has non-passing progress.outcome={stage.progress.outcome!r}",
                    cell_id=cid,
                )
            )
        if stage.progress.outcome == "conditional" and not stage.progress.premises:
            failures.append(
                FailureAttribution(
                    code="progress-safety-conflation",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"stage {sname} conditional progress lacks explicit premises",
                    cell_id=cid,
                )
            )

    # 4. Stage-specific cryptographic payload validation.
    if sname == "llvm_ir":
        expected_lang = "cpp" if cell.repo_kind == "seastar" else "rust"
        ok_201, msg_201 = validate_preservation_evidence(payload)
        if not ok_201:
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"#201 validate_preservation_evidence failed: {msg_201}",
                    cell_id=cid,
                )
            )
        else:
            if payload.get("language") != expected_lang:
                failures.append(
                    FailureAttribution(
                        code="profile-swap",
                        public_root=root,
                        configuration_id=cfg,
                        stage=sname,
                        message=(
                            f"#201 llvm_ir payload language={payload.get('language')!r} "
                            f"!= expected {expected_lang!r} for repo_kind={cell.repo_kind!r}"
                        ),
                        cell_id=cid,
                    )
                )
            if payload.get("evidence_fingerprint") != stage.evidence_fingerprint:
                failures.append(
                    FailureAttribution(
                        code="stage-evidence-invalid",
                        public_root=root,
                        configuration_id=cfg,
                        stage=sname,
                        message="llvm_ir stage evidence_fingerprint does not match #201 payload fingerprint",
                        cell_id=cid,
                    )
                )
            extracted = payload.get("extracted_facts") or {}
            if extracted.get("llvm_module_raw_sha256") != stage.output_artifact_sha256:
                failures.append(
                    FailureAttribution(
                        code="stage-handoff-broken",
                        public_root=root,
                        configuration_id=cfg,
                        stage=sname,
                        message="llvm_ir output_artifact_sha256 does not match #201 llvm_module_raw_sha256",
                        cell_id=cid,
                    )
                )
            if payload.get("profile_id") != cell.profile_axis.profile_id:
                failures.append(
                    FailureAttribution(
                        code="profile-swap",
                        public_root=root,
                        configuration_id=cfg,
                        stage=sname,
                        message=(
                            f"#201 llvm_ir payload profile_id {payload.get('profile_id')!r} "
                            f"!= cell profile_id {cell.profile_axis.profile_id!r}"
                        ),
                        cell_id=cid,
                    )
                )
            if payload.get("overall_outcome") != stage.outcome:
                failures.append(
                    FailureAttribution(
                        code="stage-evidence-invalid",
                        public_root=root,
                        configuration_id=cfg,
                        stage=sname,
                        message=(
                            f"llvm_ir stage outcome {stage.outcome!r} disagrees with "
                            f"#201 overall_outcome {payload.get('overall_outcome')!r}"
                        ),
                        cell_id=cid,
                    )
                )
            if "assumptions" in payload and sorted(payload.get("assumptions") or []) != sorted(stage.assumptions):
                failures.append(
                    FailureAttribution(
                        code="stage-evidence-invalid",
                        public_root=root,
                        configuration_id=cfg,
                        stage=sname,
                        message="llvm_ir payload assumptions disagree with stage wrapper assumptions",
                        cell_id=cid,
                    )
                )
            if "progress" in payload and (stage.progress is None or payload.get("progress") != stage.progress.to_dict()):
                failures.append(
                    FailureAttribution(
                        code="progress-safety-conflation",
                        public_root=root,
                        configuration_id=cfg,
                        stage=sname,
                        message="llvm_ir payload progress disagrees with stage wrapper progress",
                        cell_id=cid,
                    )
                )
        return len(failures) == 0, failures

    # For source, target_x86_64, concurrency_lowering, linkage_and_loading: verify receipt_fingerprint & bindings.
    expected_fp = compute_stage_payload_fingerprint(payload)
    if payload.get("receipt_fingerprint") != expected_fp or stage.evidence_fingerprint != expected_fp:
        failures.append(
            FailureAttribution(
                code="stage-evidence-invalid",
                public_root=root,
                configuration_id=cfg,
                stage=sname,
                message=f"{sname} receipt_fingerprint mismatch (payload tampered or forged)",
                cell_id=cid,
            )
        )
    if payload.get("evidence_kind") != expected_kind:
        failures.append(
            FailureAttribution(
                code="stage-evidence-invalid",
                public_root=root,
                configuration_id=cfg,
                stage=sname,
                message=f"{sname} payload evidence_kind mismatch",
                cell_id=cid,
            )
        )
    if (
        payload.get("public_root") != stage.public_root
        or payload.get("configuration_id") != stage.configuration_id
        or payload.get("profile_id") != stage.profile_id
        or sorted(payload.get("feature_set") or []) != sorted(stage.feature_set)
    ):
        failures.append(
            FailureAttribution(
                code="profile-swap",
                public_root=root,
                configuration_id=cfg,
                stage=sname,
                message=f"{sname} payload (root/config/profile/features) disagrees with stage header",
                cell_id=cid,
            )
        )

    # Bind wrapper assumptions against signed payload assumptions (prevent stripping assumptions).
    if sorted(payload.get("assumptions") or []) != sorted(stage.assumptions):
        failures.append(
            FailureAttribution(
                code="stage-evidence-invalid",
                public_root=root,
                configuration_id=cfg,
                stage=sname,
                message=f"{sname} payload assumptions disagree with stage wrapper assumptions",
                cell_id=cid,
            )
        )

    # Bind wrapper outcome against signed payload outcome (prevent re-wrapping conditional/violated as proved).
    signed_outcome_key = "source_correspondence" if sname == "source" else "outcome"
    if payload.get(signed_outcome_key) != stage.outcome:
        failures.append(
            FailureAttribution(
                code="stage-evidence-invalid",
                public_root=root,
                configuration_id=cfg,
                stage=sname,
                message=(
                    f"{sname} wrapper outcome {stage.outcome!r} disagrees with signed "
                    f"payload {signed_outcome_key}={payload.get(signed_outcome_key)!r}"
                ),
                cell_id=cid,
            )
        )

    # If any stage carries progress in payload or wrapper, require exact equality.
    if "progress" in payload or stage.progress is not None:
        p_payload = payload.get("progress")
        if stage.progress is None or not isinstance(p_payload, dict) or p_payload != stage.progress.to_dict():
            failures.append(
                FailureAttribution(
                    code="progress-safety-conflation",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"{sname} payload progress disagrees with stage wrapper progress",
                    cell_id=cid,
                )
            )

    if stage.outcome in {"proved", "conditional"}:
        dk_ok, dk_reason = _check_dual_kernel_fields(payload, sname)
        if not dk_ok:
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=dk_reason,
                    cell_id=cid,
                )
            )

    if sname == "source":
        if payload.get("source_input_sha256") != stage.input_artifact_sha256:
            failures.append(
                FailureAttribution(
                    code="stage-handoff-broken",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="source payload source_input_sha256 mismatch",
                    cell_id=cid,
                )
            )
        if payload.get("verified_mir_sha256") != stage.output_artifact_sha256:
            failures.append(
                FailureAttribution(
                    code="stage-handoff-broken",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="source payload verified_mir_sha256 mismatch",
                    cell_id=cid,
                )
            )
        if payload.get("m1_coverage_gate_digest") != m1_coverage_gate_digest:
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="source payload m1_coverage_gate_digest does not match matrix M1 gate digest",
                    cell_id=cid,
                )
            )
        if payload.get("annotation_status") != "ready" or payload.get("annotation_status") != stage.annotation_status:
            failures.append(
                FailureAttribution(
                    code="annotation-pending",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"source payload annotation_status={payload.get('annotation_status')!r} blocks complete verdict",
                    cell_id=cid,
                )
            )

    elif sname == "target_x86_64":
        if payload.get("target_triple") != COVERED_TARGET_TRIPLE:
            failures.append(
                FailureAttribution(
                    code="excluded-extension-promoted",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"target_x86_64 payload target_triple={payload.get('target_triple')!r} != {COVERED_TARGET_TRIPLE!r}",
                    cell_id=cid,
                )
            )
        if payload.get("llvm_ir_input_sha256") != stage.input_artifact_sha256:
            failures.append(
                FailureAttribution(
                    code="stage-handoff-broken",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="target_x86_64 payload llvm_ir_input_sha256 mismatch",
                    cell_id=cid,
                )
            )
        if payload.get("object_elf_sha256") != stage.output_artifact_sha256:
            failures.append(
                FailureAttribution(
                    code="stage-handoff-broken",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="target_x86_64 payload object_elf_sha256 mismatch",
                    cell_id=cid,
                )
            )
        if sorted(payload.get("relocation_inventory") or []) != sorted(stage.unresolved_relocations):
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="target_x86_64 payload relocation_inventory disagrees with stage wrapper unresolved_relocations",
                    cell_id=cid,
                )
            )

    elif sname == "concurrency_lowering":
        if payload.get("memory_model") != COVERED_MEMORY_MODEL:
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"concurrency_lowering requires memory_model={COVERED_MEMORY_MODEL!r}",
                    cell_id=cid,
                )
            )
        if payload.get("coroutine_lowering_checked") is not True or payload.get("single_destruction_checked") is not True:
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="concurrency_lowering requires coroutine_lowering_checked=True and single_destruction_checked=True",
                    cell_id=cid,
                )
            )
        if payload.get("object_input_sha256") != stage.input_artifact_sha256:
            failures.append(
                FailureAttribution(
                    code="stage-handoff-broken",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="concurrency_lowering payload object_input_sha256 mismatch",
                    cell_id=cid,
                )
            )
        if payload.get("lowered_object_sha256") != stage.output_artifact_sha256:
            failures.append(
                FailureAttribution(
                    code="stage-handoff-broken",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="concurrency_lowering payload lowered_object_sha256 mismatch",
                    cell_id=cid,
                )
            )
        p_payload = payload.get("progress")
        if stage.progress is None or not isinstance(p_payload, dict):
            failures.append(
                FailureAttribution(
                    code="progress-safety-conflation",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="concurrency_lowering must carry explicit progress metadata",
                    cell_id=cid,
                )
            )
        elif p_payload.get("discharged_by_safety") is not False:
            failures.append(
                FailureAttribution(
                    code="progress-safety-conflation",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="concurrency_lowering payload illegally sets progress.discharged_by_safety=True",
                    cell_id=cid,
                )
            )

    elif sname == "linkage_and_loading":
        if stage.unresolved_relocations:
            failures.append(
                FailureAttribution(
                    code="unresolved-relocation",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"linkage_and_loading must not have unresolved_relocations: {list(stage.unresolved_relocations)}",
                    cell_id=cid,
                )
            )
        if payload.get("loader_abi") != COVERED_LOADER_ABI:
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message=f"linkage_and_loading requires loader_abi={COVERED_LOADER_ABI!r}",
                    cell_id=cid,
                )
            )
        if payload.get("input_object_sha256") != stage.input_artifact_sha256:
            failures.append(
                FailureAttribution(
                    code="stage-handoff-broken",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="linkage_and_loading payload input_object_sha256 mismatch",
                    cell_id=cid,
                )
            )
        if payload.get("elf_artifact_sha256") != stage.output_artifact_sha256:
            failures.append(
                FailureAttribution(
                    code="stage-handoff-broken",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="linkage_and_loading payload elf_artifact_sha256 mismatch",
                    cell_id=cid,
                )
            )
        if payload.get("linked_dependency_digests") != dict(sorted(stage.dependency_digests.items())):
            failures.append(
                FailureAttribution(
                    code="dependency-drift",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="linkage_and_loading payload linked_dependency_digests disagrees with stage header",
                    cell_id=cid,
                )
            )
        if sorted(payload.get("reachable_symbols") or []) != sorted(stage.resolved_symbols):
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=root,
                    configuration_id=cfg,
                    stage=sname,
                    message="linkage_and_loading payload reachable_symbols disagrees with stage header",
                    cell_id=cid,
                )
            )

    return len(failures) == 0, failures


# ---------------------------------------------------------------------------
# Per-cell evaluation
# ---------------------------------------------------------------------------


def evaluate_cell(
    cell: MatrixCell,
    *,
    root_requirement: PublicRootRequirement | None,
    declared_config: DeclaredConfiguration | None,
    boundary_registry_map: dict[str, BoundaryEntry],
    m1_coverage_gate_digest: str,
    registry_digest: str,
    spec_repo_kind: str | None = None,
) -> CellEvaluationResult:
    """Evaluate a single MatrixCell fail-closed across all 5 stages and invariants."""
    t0 = time.perf_counter()
    failures: list[FailureAttribution] = []
    cid = cell.cell_id
    root = cell.public_root
    cfg = cell.configuration_id
    chain = cell.stage_evidence
    ordered_stages = chain.ordered()
    effective_repo_kind = spec_repo_kind if spec_repo_kind is not None else cell.repo_kind

    cell_input_digest = cell.cell_input_digest(
        root_requirement=root_requirement,
        declared_config=declared_config,
        spec_repo_kind=effective_repo_kind,
        registry_digest=registry_digest,
        m1_gate_digest=m1_coverage_gate_digest,
    )
    declared_dep_map = cell.dependency_digest_map()
    dep_table_digest = canonical_digest(declared_dep_map)

    # 1. Architecture / target triple & repo_kind guard (non-x86-64/non-Linux belongs in excluded_extensions).
    if cell.profile_axis.target_triple != COVERED_TARGET_TRIPLE:
        failures.append(
            FailureAttribution(
                code="excluded-extension-promoted",
                public_root=root,
                configuration_id=cfg,
                stage="cell",
                message=(
                    f"cell target_triple={cell.profile_axis.target_triple!r} is outside covered "
                    f"{COVERED_TARGET_TRIPLE!r} scope and must be tracked in excluded_extensions"
                ),
                cell_id=cid,
            )
        )

    # 2. Check cell matches spec.repo_kind, DeclaredConfiguration & PublicRootRequirement (fail closed).
    config_binding_ok = True
    if cell.repo_kind != effective_repo_kind:
        config_binding_ok = False
        failures.append(
            FailureAttribution(
                code="profile-swap",
                public_root=root,
                configuration_id=cfg,
                stage="cell",
                message=f"cell repo_kind={cell.repo_kind!r} disagrees with matrix repo_kind={effective_repo_kind!r}",
                cell_id=cid,
            )
        )
    if declared_config is None:
        config_binding_ok = False
        failures.append(
            FailureAttribution(
                code="profile-swap",
                public_root=root,
                configuration_id=cfg,
                stage="cell",
                message=f"cell references undeclared configuration_id {cfg!r}",
                cell_id=cid,
            )
        )
    elif (
        cell.profile_axis != declared_config.profile_axis
        or tuple(sorted(cell.feature_set)) != tuple(sorted(declared_config.feature_set))
        or cell.equivalence_class_id != declared_config.equivalence_class_id
    ):
        config_binding_ok = False
        failures.append(
            FailureAttribution(
                code="profile-swap",
                public_root=root,
                configuration_id=cfg,
                stage="cell",
                message=(
                    f"cell profile/features/equivalence_class disagrees with declared configuration {cfg!r}"
                ),
                cell_id=cid,
            )
        )
    if root_requirement is None:
        failures.append(
            FailureAttribution(
                code="stage-evidence-invalid",
                public_root=root,
                configuration_id=cfg,
                stage="cell",
                message=f"cell references undeclared public_root {root!r}",
                cell_id=cid,
            )
        )

    # 3. Validate each stage's cryptographic receipt & per-stage config/profile/feature binding.
    stage_outcomes: dict[str, str] = {}
    stage_evidence_ok = True
    progress_separated_ok = True
    annotation_ready_ok = True
    assumptions_set: set[str] = set()
    progress_premises_set: set[str] = set()
    has_conditional_progress = False

    cell_features_sorted = tuple(sorted(cell.feature_set))
    for st in ordered_stages:
        stage_outcomes[st.stage] = st.outcome
        assumptions_set.update(st.assumptions)
        if st.progress is not None:
            progress_premises_set.update(st.progress.premises)
            if st.progress.discharged_by_safety is not False:
                progress_separated_ok = False
            if st.progress.outcome == "conditional":
                has_conditional_progress = True
        if st.annotation_status != "ready":
            annotation_ready_ok = False

        # Config/profile/feature/root binding per stage (catches dev<->release or openssl<->gnutls swaps).
        if (
            st.public_root != cell.public_root
            or st.configuration_id != cell.configuration_id
            or st.profile_id != cell.profile_axis.profile_id
            or tuple(sorted(st.feature_set)) != cell_features_sorted
        ):
            config_binding_ok = False
            failures.append(
                FailureAttribution(
                    code="profile-swap",
                    public_root=root,
                    configuration_id=cfg,
                    stage=st.stage,
                    message=(
                        f"stage {st.stage} bound to (root={st.public_root!r}, config={st.configuration_id!r}, "
                        f"profile={st.profile_id!r}, features={list(st.feature_set)}) != cell "
                        f"(root={cell.public_root!r}, config={cell.configuration_id!r}, "
                        f"profile={cell.profile_axis.profile_id!r}, features={list(cell_features_sorted)})"
                    ),
                    cell_id=cid,
                )
            )

        st_ok, st_failures = validate_stage_evidence(
            st,
            cell,
            m1_coverage_gate_digest=m1_coverage_gate_digest,
        )
        if not st_ok:
            stage_evidence_ok = False
            for f in st_failures:
                if f.code == "progress-safety-conflation":
                    progress_separated_ok = False
                if f.code == "profile-swap":
                    config_binding_ok = False
                if f.code == "annotation-pending":
                    annotation_ready_ok = False
            failures.extend(st_failures)

    # 4. Continuous cryptographic artifact handoff across stages 0..4 and final artifact digest.
    handoff_chain_ok = True
    for i in range(len(ordered_stages) - 1):
        prev_st = ordered_stages[i]
        next_st = ordered_stages[i + 1]
        if prev_st.output_artifact_sha256 != next_st.input_artifact_sha256:
            handoff_chain_ok = False
            failures.append(
                FailureAttribution(
                    code="stage-handoff-broken",
                    public_root=root,
                    configuration_id=cfg,
                    stage=next_st.stage,
                    message=(
                        f"broken handoff {prev_st.stage}.output ({prev_st.output_artifact_sha256[:12]}...) "
                        f"!= {next_st.stage}.input ({next_st.input_artifact_sha256[:12]}...)"
                    ),
                    cell_id=cid,
                )
            )
    if chain.linkage_and_loading.output_artifact_sha256 != cell.artifact_digest_sha256:
        handoff_chain_ok = False
        failures.append(
            FailureAttribution(
                code="stage-handoff-broken",
                public_root=root,
                configuration_id=cfg,
                stage="linkage_and_loading",
                message=(
                    f"linkage_and_loading output ({chain.linkage_and_loading.output_artifact_sha256[:12]}...) "
                    f"!= cell artifact_digest_sha256 ({cell.artifact_digest_sha256[:12]}...)"
                ),
                cell_id=cid,
            )
        )

    # 5. Linked dependency digest pinning & duplicate dependency rejection.
    dep_digests_ok = True
    dup_deps = cell.duplicate_dependency_names()
    if dup_deps:
        dep_digests_ok = False
        failures.append(
            FailureAttribution(
                code="dependency-drift",
                public_root=root,
                configuration_id=cfg,
                stage="linkage_and_loading",
                message=f"duplicate linked_dependencies names in cell: {list(dup_deps)}",
                cell_id=cid,
            )
        )
    link_deps = dict(sorted(chain.linkage_and_loading.dependency_digests.items()))
    if not declared_dep_map or link_deps != declared_dep_map:
        dep_digests_ok = False
        added = sorted(set(link_deps) - set(declared_dep_map))
        removed = sorted(set(declared_dep_map) - set(link_deps))
        changed = sorted(
            k for k in set(declared_dep_map) & set(link_deps) if declared_dep_map[k] != link_deps[k]
        )
        failures.append(
            FailureAttribution(
                code="dependency-drift",
                public_root=root,
                configuration_id=cfg,
                stage="linkage_and_loading",
                message=(
                    f"linked dependency digest drift: changed={changed}, added={added}, removed={removed}"
                ),
                cell_id=cid,
            )
        )

    # 6. Relocation continuity (every unresolved relocation in target_x86_64 must be resolved in linkage_and_loading).
    unresolved = set(chain.target_x86_64.unresolved_relocations)
    resolved_relocs = set(chain.linkage_and_loading.payload.get("resolved_relocations") or ())
    missing_relocs = sorted(unresolved - resolved_relocs)
    relocations_resolved_ok = len(missing_relocs) == 0 and len(chain.linkage_and_loading.unresolved_relocations) == 0
    if missing_relocs:
        failures.append(
            FailureAttribution(
                code="unresolved-relocation",
                public_root=root,
                configuration_id=cfg,
                stage="linkage_and_loading",
                message=f"unresolved target_x86_64 relocations not resolved at link/load: {missing_relocs}",
                cell_id=cid,
            )
        )

    # 7. Reachable base & feature-only symbols completeness.
    required_syms: tuple[str, ...] = ()
    if root_requirement is not None:
        required_syms = root_requirement.required_symbols_for_features(cell_features_sorted)
    resolved_sym_set = set(chain.linkage_and_loading.resolved_symbols)
    missing_syms = sorted(set(required_syms) - resolved_sym_set)
    symbols_complete_ok = len(missing_syms) == 0
    present_required_count = len(set(required_syms) & resolved_sym_set)
    if not symbols_complete_ok:
        failures.append(
            FailureAttribution(
                code="missing-feature-symbol",
                public_root=root,
                configuration_id=cfg,
                stage="linkage_and_loading",
                message=f"missing required/feature-only reachable symbols: {missing_syms}",
                cell_id=cid,
            )
        )

    # 8. #219 boundary honesty, duplicate boundary rejection, & external-FFI dependency boundary linkage.
    boundary_honest_ok = True
    cell_boundary_map: dict[str, BoundaryEntry] = {}
    for b in cell.boundary_entries:
        if b.boundary_id in cell_boundary_map:
            boundary_honest_ok = False
            failures.append(
                FailureAttribution(
                    code="boundary-promotion",
                    public_root=root,
                    configuration_id=cfg,
                    stage="boundary",
                    message=f"duplicate boundary_id {b.boundary_id!r} in cell.boundary_entries",
                    cell_id=cid,
                )
            )
        else:
            cell_boundary_map[b.boundary_id] = b

    # Check required boundary IDs from root_requirement and external FFI linked dependencies!
    expected_boundary_ids: set[str] = set()
    if root_requirement is not None:
        expected_boundary_ids.update(root_requirement.requires_boundary_ids)
    for dep in cell.linked_dependencies:
        if dep.is_external_ffi:
            if not dep.boundary_id:
                boundary_honest_ok = False
                failures.append(
                    FailureAttribution(
                        code="boundary-promotion",
                        public_root=root,
                        configuration_id=cfg,
                        stage="boundary",
                        message=f"external FFI dependency {dep.name!r} lacks explicit #219 boundary_id",
                        cell_id=cid,
                    )
                )
            else:
                expected_boundary_ids.add(dep.boundary_id)

    for bid in sorted(expected_boundary_ids):
        if bid not in cell_boundary_map:
            boundary_honest_ok = False
            failures.append(
                FailureAttribution(
                    code="boundary-promotion",
                    public_root=root,
                    configuration_id=cfg,
                    stage="boundary",
                    message=f"required #219 boundary {bid!r} silently dropped from cell",
                    cell_id=cid,
                )
            )

    for b in cell.boundary_entries:
        if not b.enforced:
            boundary_honest_ok = False
            failures.append(
                FailureAttribution(
                    code="boundary-promotion",
                    public_root=root,
                    configuration_id=cfg,
                    stage="boundary",
                    message=f"#219 boundary {b.boundary_id!r} was weakened (enforced=False)",
                    cell_id=cid,
                )
            )
        if b.verdict not in ALLOWED_BOUNDARY_VERDICTS:
            boundary_honest_ok = False
            failures.append(
                FailureAttribution(
                    code="boundary-promotion",
                    public_root=root,
                    configuration_id=cfg,
                    stage="boundary",
                    message=(
                        f"#219 boundary {b.boundary_id!r} illegally sets verdict={b.verdict!r} "
                        f"(allowed: {sorted(ALLOWED_BOUNDARY_VERDICTS)})"
                    ),
                    cell_id=cid,
                )
            )
        if b.verdict == "conditional" and not b.assumptions:
            boundary_honest_ok = False
            failures.append(
                FailureAttribution(
                    code="boundary-promotion",
                    public_root=root,
                    configuration_id=cfg,
                    stage="boundary",
                    message=f"#219 conditional boundary {b.boundary_id!r} lacks explicit assumptions",
                    cell_id=cid,
                )
            )
        assumptions_set.update(b.assumptions)
        if b.boundary_id in boundary_registry_map:
            reg_b = boundary_registry_map[b.boundary_id]
            if reg_b.verdict != b.verdict or not set(reg_b.assumptions).issubset(set(b.assumptions)):
                boundary_honest_ok = False
                failures.append(
                    FailureAttribution(
                        code="boundary-promotion",
                        public_root=root,
                        configuration_id=cfg,
                        stage="boundary",
                        message=f"#219 boundary {b.boundary_id!r} weakened relative to matrix boundary_registry",
                        cell_id=cid,
                    )
                )

    # Check cell-level excluded_extensions are never promoted to proved.
    for ext in cell.unexamined_extensions:
        if ext.status not in ALLOWED_EXCLUDED_STATUSES:
            failures.append(
                FailureAttribution(
                    code="excluded-extension-promoted",
                    public_root=root,
                    configuration_id=cfg,
                    stage="cell",
                    message=f"excluded extension {ext.extension_id!r} illegally claims status={ext.status!r}",
                    cell_id=cid,
                )
            )

    has_boundary = len(cell.boundary_entries) > 0 or len(expected_boundary_ids) > 0
    has_assumptions = bool(assumptions_set) or bool(progress_premises_set) or has_conditional_progress

    # Derive mathematically honest cell outcome from stages + progress outcomes + boundaries + assumptions.
    combined = "proved"
    for st in ordered_stages:
        combined = _combine_outcome(combined, st.outcome)
        if st.progress is not None and st.progress.outcome in {"violated", "unsupported", "tool-error", "conditional"}:
            combined = _combine_outcome(combined, st.progress.outcome)
    if (has_boundary or has_assumptions) and combined == "proved":
        combined = "conditional"

    # Reject illegal claimed_outcome promotion (e.g. claiming 'proved' on a #219 boundary or conditional cell).
    if cell.claimed_outcome is not None:
        if cell.claimed_outcome == "proved" and (has_boundary or has_assumptions or combined != "proved"):
            boundary_honest_ok = False
            failures.append(
                FailureAttribution(
                    code="boundary-promotion",
                    public_root=root,
                    configuration_id=cfg,
                    stage="boundary",
                    message=(
                        f"cell illegally claims outcome='proved' despite "
                        f"has_boundary={has_boundary}, has_assumptions={has_assumptions}, derived={combined!r}"
                    ),
                    cell_id=cid,
                )
            )

    # Apply fail-closed failure precedence to final cell_outcome.
    if any(
        st.outcome == "tool-error" or (st.progress is not None and st.progress.outcome == "tool-error")
        for st in ordered_stages
    ):
        cell_outcome = "tool-error"
    elif any(f.code in _VIOLATION_FAILURE_CODES for f in failures) or combined == "violated":
        cell_outcome = "violated"
    elif combined == "unsupported":
        cell_outcome = "unsupported"
    elif any(f.code == "annotation-pending" for f in failures) or combined == "unproved":
        cell_outcome = "unproved"
    else:
        cell_outcome = combined

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return CellEvaluationResult(
        cell_id=cid,
        repo_kind=cell.repo_kind,
        public_root=root,
        configuration_id=cfg,
        profile_id=cell.profile_axis.profile_id,
        feature_set=cell_features_sorted,
        equivalence_class_id=cell.equivalence_class_id,
        artifact_digest_sha256=cell.artifact_digest_sha256,
        cell_input_digest=cell_input_digest,
        dependency_table_digest=dep_table_digest,
        stage_outcomes=stage_outcomes,
        cell_outcome=cell_outcome,
        handoff_chain_ok=handoff_chain_ok,
        config_binding_ok=config_binding_ok,
        dep_digests_ok=dep_digests_ok,
        symbols_complete_ok=symbols_complete_ok,
        relocations_resolved_ok=relocations_resolved_ok,
        annotation_ready_ok=annotation_ready_ok,
        boundary_honest_ok=boundary_honest_ok,
        progress_separated_ok=progress_separated_ok,
        stage_evidence_ok=stage_evidence_ok,
        has_boundary=has_boundary,
        boundary_ids=tuple(sorted(cell_boundary_map.keys())),
        assumptions=tuple(sorted(assumptions_set)),
        progress_premises=tuple(sorted(progress_premises_set)),
        required_symbols_count=len(required_syms),
        present_symbols_count=present_required_count,
        unresolved_reloc_count=len(unresolved),
        resolved_reloc_count=len(unresolved & resolved_relocs),
        failures=tuple(failures),
        from_cache=False,
        eval_time_ms=elapsed_ms,
    )


# ---------------------------------------------------------------------------
# Equivalence-class justification validation
# ---------------------------------------------------------------------------


def _evaluate_equivalence_member(
    *,
    root_req: PublicRootRequirement,
    member_cfg: DeclaredConfiguration,
    rep_cfg: DeclaredConfiguration | None,
    rep_cell: MatrixCell | None,
    rep_result: CellEvaluationResult | None,
    justification: EquivalenceJustification | None,
    feature_partition_digest: str | None,
) -> EquivalenceEvaluationResult:
    failures: list[FailureAttribution] = []
    root = root_req.public_root
    mcfg = member_cfg.configuration_id
    rep_cid = rep_cell.cell_id if rep_cell is not None else (
        f"missing-rep::{root}::{member_cfg.representative_configuration_id}"
    )
    req_syms = root_req.required_symbols_for_features(tuple(sorted(member_cfg.feature_set)))

    if member_cfg.profile_axis.target_triple != COVERED_TARGET_TRIPLE:
        failures.append(
            FailureAttribution(
                code="excluded-extension-promoted",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message=(
                    f"equivalent configuration {mcfg!r} target_triple={member_cfg.profile_axis.target_triple!r} "
                    f"is outside covered {COVERED_TARGET_TRIPLE!r} scope"
                ),
                cell_id=rep_cid,
            )
        )

    if rep_cfg is None or not rep_cfg.is_representative:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message=(
                    f"representative_configuration_id {member_cfg.representative_configuration_id!r} "
                    "does not reference a declared representative configuration (is_representative=True)"
                ),
                cell_id=rep_cid,
            )
        )

    if rep_cell is None or rep_result is None:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message=f"representative cell {rep_cid!r} missing for equivalent configuration {mcfg!r}",
                cell_id=rep_cid,
            )
        )
        return EquivalenceEvaluationResult(
            equivalence_class_id=member_cfg.equivalence_class_id,
            representative_cell_id=rep_cid,
            member_configuration_id=mcfg,
            public_root=root,
            justified=False,
            effective_outcome="violated",
            rep_artifact_digest_sha256="0" * 64,
            mem_artifact_digest_sha256="0" * 64,
            rep_deps_digest="0" * 64,
            mem_deps_digest="0" * 64,
            rep_compiler_id="",
            mem_compiler_id=member_cfg.profile_axis.compiler_id,
            rep_profile_id="",
            mem_profile_id=member_cfg.profile_axis.profile_id,
            required_symbols_count=len(req_syms),
            covered_symbols_count=0,
            partition_receipt_present=False,
            failures=tuple(failures),
        )

    rep_deps_map = rep_cell.dependency_digest_map()
    rep_deps_digest = canonical_digest(rep_deps_map)
    rep_syms = set(rep_cell.stage_evidence.linkage_and_loading.resolved_symbols)
    covered_syms = len(set(req_syms) & rep_syms)

    if justification is None:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message=f"missing EquivalenceJustification for equivalent configuration {mcfg!r}",
                cell_id=rep_cell.cell_id,
            )
        )
        return EquivalenceEvaluationResult(
            equivalence_class_id=member_cfg.equivalence_class_id,
            representative_cell_id=rep_cell.cell_id,
            member_configuration_id=mcfg,
            public_root=root,
            justified=False,
            effective_outcome="violated",
            rep_artifact_digest_sha256=rep_cell.artifact_digest_sha256,
            mem_artifact_digest_sha256="0" * 64,
            rep_deps_digest=rep_deps_digest,
            mem_deps_digest="0" * 64,
            rep_compiler_id=rep_cell.profile_axis.compiler_id,
            mem_compiler_id=member_cfg.profile_axis.compiler_id,
            rep_profile_id=rep_cell.profile_axis.profile_id,
            mem_profile_id=member_cfg.profile_axis.profile_id,
            required_symbols_count=len(req_syms),
            covered_symbols_count=covered_syms,
            partition_receipt_present=False,
            failures=tuple(failures),
        )

    mem_deps_digest = canonical_digest(dict(sorted(justification.member_dependency_digests.items())))

    # Cryptographic fingerprint of justification itself.
    expected_jfp = compute_equivalence_justification_fingerprint(justification.to_dict())
    if justification.justification_fingerprint != expected_jfp:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message="EquivalenceJustification fingerprint mismatch (tampered)",
                cell_id=rep_cell.cell_id,
            )
        )

    if justification.equivalence_class_id != member_cfg.equivalence_class_id or justification.equivalence_class_id != rep_cell.equivalence_class_id:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message="equivalence_class_id mismatch between justification, member, and representative",
                cell_id=rep_cell.cell_id,
            )
        )

    if justification.representative_cell_id != rep_cell.cell_id:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message=f"justification representative_cell_id {justification.representative_cell_id!r} != {rep_cell.cell_id!r}",
                cell_id=rep_cell.cell_id,
            )
        )

    if justification.member_artifact_digest_sha256 != rep_cell.artifact_digest_sha256:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message="equivalent member artifact_digest_sha256 differs from representative cell",
                cell_id=rep_cell.cell_id,
            )
        )

    if dict(sorted(justification.member_dependency_digests.items())) != rep_deps_map:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message="equivalent member linked dependency digests differ from representative cell",
                cell_id=rep_cell.cell_id,
            )
        )

    if justification.compiler_id != rep_cell.profile_axis.compiler_id or justification.member_profile_id != rep_cell.profile_axis.profile_id:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message="equivalent member compiler_id or profile_id differs from representative cell",
                cell_id=rep_cell.cell_id,
            )
        )

    if member_cfg.profile_axis != rep_cell.profile_axis:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message="declared equivalent configuration profile_axis differs from representative cell",
                cell_id=rep_cell.cell_id,
            )
        )

    if rep_cfg is not None and member_cfg.tls_provider != rep_cfg.tls_provider:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message=(
                    f"declared equivalent configuration tls_provider={member_cfg.tls_provider!r} "
                    f"!= representative tls_provider={rep_cfg.tls_provider!r}"
                ),
                cell_id=rep_cell.cell_id,
            )
        )

    if sorted(justification.member_feature_set) != sorted(member_cfg.feature_set):
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message=(
                    f"justification member_feature_set {sorted(justification.member_feature_set)} "
                    f"!= declared configuration feature_set {sorted(member_cfg.feature_set)}"
                ),
                cell_id=rep_cell.cell_id,
            )
        )

    missing_member_syms = sorted((set(req_syms) | set(justification.member_required_symbols)) - rep_syms)
    if missing_member_syms:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message=f"representative cell missing member feature-only symbols: {missing_member_syms}",
                cell_id=rep_cell.cell_id,
            )
        )

    partition_ok = (
        is_hex64(feature_partition_digest)
        and is_hex64(justification.partition_receipt_sha256)
        and is_hex64(justification.partition_projection_digest)
        and justification.partition_receipt_sha256 == feature_partition_digest
    )
    if not partition_ok:
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root=root,
                configuration_id=mcfg,
                stage="equivalence",
                message=(
                    "missing or mismatched feature-partition receipt digest "
                    f"(spec={feature_partition_digest!r}, justification={justification.partition_receipt_sha256!r})"
                ),
                cell_id=rep_cell.cell_id,
            )
        )

    justified = len(failures) == 0 and rep_result.cell_outcome in {"proved", "conditional"}
    effective_outcome = rep_result.cell_outcome if justified else "violated"
    return EquivalenceEvaluationResult(
        equivalence_class_id=member_cfg.equivalence_class_id,
        representative_cell_id=rep_cell.cell_id,
        member_configuration_id=mcfg,
        public_root=root,
        justified=justified,
        effective_outcome=effective_outcome,
        rep_artifact_digest_sha256=rep_cell.artifact_digest_sha256,
        mem_artifact_digest_sha256=justification.member_artifact_digest_sha256,
        rep_deps_digest=rep_deps_digest,
        mem_deps_digest=mem_deps_digest,
        rep_compiler_id=rep_cell.profile_axis.compiler_id,
        mem_compiler_id=justification.compiler_id,
        rep_profile_id=rep_cell.profile_axis.profile_id,
        mem_profile_id=justification.member_profile_id,
        required_symbols_count=len(req_syms),
        covered_symbols_count=covered_syms,
        partition_receipt_present=partition_ok,
        failures=tuple(failures),
    )


# ---------------------------------------------------------------------------
# Clean & incremental matrix evaluation
# ---------------------------------------------------------------------------


def _evaluate_matrix(
    spec: ExecutableMatrixSpec,
    *,
    mode: str,
    cache: MatrixCellCache | None = None,
    strict_cache_integrity: bool = True,
) -> MatrixEvaluationReport:
    was_tracing = tracemalloc.is_tracing()
    if not was_tracing:
        tracemalloc.start()
    tracemalloc.reset_peak()
    t0_ns = time.perf_counter_ns()

    failures: list[FailureAttribution] = []

    # Fail closed on duplicate IDs across declared_configurations, public_roots, boundary_registry,
    # equivalence_justifications, and required_in_configs (never silently overwrite earlier entries).
    config_map: dict[str, DeclaredConfiguration] = {}
    for cfg in spec.declared_configurations:
        if cfg.configuration_id in config_map:
            failures.append(
                FailureAttribution(
                    code="profile-swap",
                    public_root="*",
                    configuration_id=cfg.configuration_id,
                    stage="matrix",
                    message=f"duplicate configuration_id {cfg.configuration_id!r} in declared_configurations",
                )
            )
        else:
            config_map[cfg.configuration_id] = cfg

    root_map: dict[str, PublicRootRequirement] = {}
    for r in spec.public_roots:
        if r.public_root in root_map:
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=r.public_root,
                    configuration_id="*",
                    stage="matrix",
                    message=f"duplicate public_root {r.public_root!r} in public_roots",
                )
            )
        else:
            root_map[r.public_root] = r
        seen_req_cfgs: set[str] = set()
        for req_cid in r.required_in_configs:
            if req_cid in seen_req_cfgs:
                failures.append(
                    FailureAttribution(
                        code="stage-evidence-invalid",
                        public_root=r.public_root,
                        configuration_id=req_cid,
                        stage="matrix",
                        message=f"duplicate configuration_id {req_cid!r} in required_in_configs for {r.public_root!r}",
                    )
                )
            seen_req_cfgs.add(req_cid)

    boundary_registry_map: dict[str, BoundaryEntry] = {}
    for b in spec.boundary_registry:
        if b.boundary_id in boundary_registry_map:
            failures.append(
                FailureAttribution(
                    code="boundary-promotion",
                    public_root="*",
                    configuration_id="*",
                    stage="boundary",
                    message=f"duplicate boundary_id {b.boundary_id!r} in matrix boundary_registry",
                )
            )
        else:
            boundary_registry_map[b.boundary_id] = b
    registry_digest = spec.boundary_registry_digest()

    # Validate matrix-level boundary registry entries (never weakened or promoted to proved).
    for b in spec.boundary_registry:
        if not b.enforced or b.verdict not in ALLOWED_BOUNDARY_VERDICTS:
            failures.append(
                FailureAttribution(
                    code="boundary-promotion",
                    public_root="*",
                    configuration_id="*",
                    stage="boundary",
                    message=f"matrix boundary_registry entry {b.boundary_id!r} weakened or promoted (verdict={b.verdict!r}, enforced={b.enforced})",
                )
            )
        if b.verdict == "conditional" and not b.assumptions:
            failures.append(
                FailureAttribution(
                    code="boundary-promotion",
                    public_root="*",
                    configuration_id="*",
                    stage="boundary",
                    message=f"matrix conditional boundary {b.boundary_id!r} lacks explicit assumptions",
                )
            )

    # Validate matrix-level excluded_extensions ledger (never promoted to proved).
    promoted_extensions_count = 0
    excluded_rows: list[dict[str, Any]] = []
    for ext in spec.excluded_extensions:
        excluded_rows.append(ext.to_dict())
        if ext.status not in ALLOWED_EXCLUDED_STATUSES:
            promoted_extensions_count += 1
            failures.append(
                FailureAttribution(
                    code="excluded-extension-promoted",
                    public_root="*",
                    configuration_id="*",
                    stage="matrix",
                    message=f"excluded extension {ext.extension_id!r} illegally claims status={ext.status!r}",
                )
            )

    # Index cells by (public_root, configuration_id) and reject duplicates.
    cell_by_pair: dict[tuple[str, str], MatrixCell] = {}
    for cell in spec.cells:
        pair = (cell.public_root, cell.configuration_id)
        if pair in cell_by_pair:
            failures.append(
                FailureAttribution(
                    code="stage-evidence-invalid",
                    public_root=cell.public_root,
                    configuration_id=cell.configuration_id,
                    stage="cell",
                    message=f"duplicate MatrixCell for {pair}",
                    cell_id=cell.cell_id,
                )
            )
            continue
        cell_by_pair[pair] = cell
        for ext in cell.unexamined_extensions:
            if ext.status not in ALLOWED_EXCLUDED_STATUSES:
                promoted_extensions_count += 1

    # Evaluate every provided cell (either fresh or via content-addressed cache in incremental mode).
    cell_results_list: list[CellEvaluationResult] = []
    cell_result_by_pair: dict[tuple[str, str], CellEvaluationResult] = {}
    cache_hits = 0
    cache_misses = 0
    reverified_cells = 0

    for pair in sorted(cell_by_pair.keys()):
        cell = cell_by_pair[pair]
        root_req = root_map.get(cell.public_root)
        declared_cfg = config_map.get(cell.configuration_id)
        key = cell.cell_input_digest(
            root_requirement=root_req,
            declared_config=declared_cfg,
            spec_repo_kind=spec.repo_kind,
            registry_digest=registry_digest,
            m1_gate_digest=spec.m1_coverage_gate_digest,
        )
        res: CellEvaluationResult | None = None
        if mode == "incremental" and cache is not None:
            status, cached_res, reason = cache.lookup(key, cell.cell_id)
            if status == "hit" and cached_res is not None:
                cache_hits += 1
                res = cached_res
            elif status == "corrupt":
                cache_misses += 1
                reverified_cells += 1
                if strict_cache_integrity:
                    failures.append(
                        FailureAttribution(
                            code="incremental-divergence",
                            public_root=cell.public_root,
                            configuration_id=cell.configuration_id,
                            stage="cache",
                            message=f"incremental cache entry corrupted/tampered: {reason}",
                            cell_id=cell.cell_id,
                        )
                    )
                res = evaluate_cell(
                    cell,
                    root_requirement=root_req,
                    declared_config=declared_cfg,
                    boundary_registry_map=boundary_registry_map,
                    m1_coverage_gate_digest=spec.m1_coverage_gate_digest,
                    registry_digest=registry_digest,
                    spec_repo_kind=spec.repo_kind,
                )
            else:
                cache_misses += 1
                reverified_cells += 1
                res = evaluate_cell(
                    cell,
                    root_requirement=root_req,
                    declared_config=declared_cfg,
                    boundary_registry_map=boundary_registry_map,
                    m1_coverage_gate_digest=spec.m1_coverage_gate_digest,
                    registry_digest=registry_digest,
                    spec_repo_kind=spec.repo_kind,
                )
                cache.put(key, res)
        else:
            cache_misses += 1
            reverified_cells += 1
            res = evaluate_cell(
                cell,
                root_requirement=root_req,
                declared_config=declared_cfg,
                boundary_registry_map=boundary_registry_map,
                m1_coverage_gate_digest=spec.m1_coverage_gate_digest,
                registry_digest=registry_digest,
                spec_repo_kind=spec.repo_kind,
            )
            if cache is not None:
                cache.put(key, res)

        cell_results_list.append(res)
        cell_result_by_pair[pair] = res
        failures.extend(res.failures)

    # Index equivalence justifications by (public_root, member_configuration_id) and reject duplicates.
    just_map: dict[tuple[str, str], EquivalenceJustification] = {}
    for j in spec.equivalence_justifications:
        jkey = (j.public_root, j.member_configuration_id)
        if jkey in just_map:
            failures.append(
                FailureAttribution(
                    code="equivalence-unjustified",
                    public_root=j.public_root,
                    configuration_id=j.member_configuration_id,
                    stage="equivalence",
                    message=f"duplicate EquivalenceJustification for {jkey}",
                    cell_id=j.representative_cell_id,
                )
            )
        else:
            just_map[jkey] = j

    # Require spec.feature_partition_digest whenever equivalence justifications or non-representative configs exist.
    has_non_rep_cfg = any(not c.is_representative for c in spec.declared_configurations)
    if (spec.equivalence_justifications or has_non_rep_cfg) and not is_hex64(spec.feature_partition_digest):
        failures.append(
            FailureAttribution(
                code="equivalence-unjustified",
                public_root="*",
                configuration_id="*",
                stage="equivalence",
                message="spec.feature_partition_digest is required when equivalence justifications or non-representative configs exist",
            )
        )

    # Verify complete reachability across ALL required (public_root, configuration_id) pairs.
    required_pairs_count = 0
    covered_cells_count = 0
    covered_equivs_count = 0
    missing_pairs_count = 0
    equiv_results: list[EquivalenceEvaluationResult] = []

    for root_req in sorted(root_map.values(), key=lambda r: r.public_root):
        unique_req_cfgs = tuple(dict.fromkeys(root_req.required_in_configs))
        target_cfgs = (
            [config_map[cid] for cid in unique_req_cfgs if cid in config_map]
            if unique_req_cfgs
            else list(config_map.values())
        )
        # Fail closed if root_req references an undeclared configuration_id.
        for cid in unique_req_cfgs:
            if cid not in config_map:
                required_pairs_count += 1
                missing_pairs_count += 1
                failures.append(
                    FailureAttribution(
                        code="missing-reachable-path",
                        public_root=root_req.public_root,
                        configuration_id=cid,
                        stage="matrix",
                        message=f"public_root {root_req.public_root!r} requires undeclared configuration {cid!r}",
                    )
                )

        for cfg in sorted(target_cfgs, key=lambda c: c.configuration_id):
            required_pairs_count += 1
            pair = (root_req.public_root, cfg.configuration_id)
            if cfg.is_representative:
                if pair in cell_result_by_pair:
                    covered_cells_count += 1
                else:
                    missing_pairs_count += 1
                    failures.append(
                        FailureAttribution(
                            code="missing-reachable-path",
                            public_root=root_req.public_root,
                            configuration_id=cfg.configuration_id,
                            stage="matrix",
                            message=(
                                f"missing MatrixCell for required (public_root={root_req.public_root!r}, "
                                f"configuration_id={cfg.configuration_id!r})"
                            ),
                            cell_id=make_cell_id(spec.repo_kind, root_req.public_root, cfg.configuration_id),
                        )
                    )
            else:
                rep_cfg_id = cfg.representative_configuration_id or ""
                rep_pair = (root_req.public_root, rep_cfg_id)
                eq_res = _evaluate_equivalence_member(
                    root_req=root_req,
                    member_cfg=cfg,
                    rep_cfg=config_map.get(rep_cfg_id),
                    rep_cell=cell_by_pair.get(rep_pair),
                    rep_result=cell_result_by_pair.get(rep_pair),
                    justification=just_map.get(pair),
                    feature_partition_digest=spec.feature_partition_digest,
                )
                equiv_results.append(eq_res)
                failures.extend(eq_res.failures)
                if eq_res.justified:
                    covered_equivs_count += 1
                else:
                    missing_pairs_count += 1

    # Count all promoted-extension and weakened-boundary violations across cells, equivalence classes, and registry.
    promoted_extensions_count = max(
        promoted_extensions_count,
        sum(1 for f in failures if f.code == "excluded-extension-promoted"),
    )
    weakened_boundaries_count = sum(1 for f in failures if f.code == "boundary-promotion")

    # Aggregate outcomes, assumptions, boundaries, and digests.
    outcome_counts = dict(Counter(r.cell_outcome for r in cell_results_list))
    stage_outcome_counts: dict[str, dict[str, int]] = {
        st: dict(Counter(r.stage_outcomes[st] for r in cell_results_list))
        for st in STAGE_ORDER
    }

    assumptions_all: set[str] = set()
    premises_all: set[str] = set()
    active_boundary_ids: set[str] = {b.boundary_id for b in spec.boundary_registry}
    for b in spec.boundary_registry:
        assumptions_all.update(b.assumptions)
    for r in cell_results_list:
        assumptions_all.update(r.assumptions)
        premises_all.update(r.progress_premises)
        active_boundary_ids.update(r.boundary_ids)

    all_roots_covered = missing_pairs_count == 0 and required_pairs_count > 0
    equiv_classes_justified = all(e.justified for e in equiv_results)
    all_handoffs_ok = all(r.handoff_chain_ok for r in cell_results_list)
    all_configs_bound_ok = all(r.config_binding_ok for r in cell_results_list)
    all_deps_pinned_ok = all(r.dep_digests_ok for r in cell_results_list)
    all_symbols_complete_ok = all(r.symbols_complete_ok and r.relocations_resolved_ok for r in cell_results_list)
    all_boundaries_honest_ok = all(r.boundary_honest_ok for r in cell_results_list) and not any(
        f.code == "boundary-promotion" for f in failures
    )
    all_progress_separated_ok = all(r.progress_separated_ok for r in cell_results_list)
    all_stage_evidence_ok = all(r.stage_evidence_ok for r in cell_results_list)

    # Compute fail-closed overall_verdict.
    if any(r.cell_outcome == "tool-error" for r in cell_results_list):
        overall_verdict = "tool-error"
    elif (
        any(f.code in _VIOLATION_FAILURE_CODES for f in failures)
        or any(r.cell_outcome == "violated" for r in cell_results_list)
        or any(e.effective_outcome == "violated" for e in equiv_results)
    ):
        overall_verdict = "violated"
    elif any(r.cell_outcome == "unsupported" for r in cell_results_list):
        overall_verdict = "unsupported"
    elif (
        not all_roots_covered
        or not equiv_classes_justified
        or any(r.cell_outcome == "unproved" for r in cell_results_list)
        or any(f.code in {"missing-reachable-path", "annotation-pending"} for f in failures)
    ):
        overall_verdict = "incomplete"
    else:
        any_cond_or_boundary = (
            any(r.cell_outcome == "conditional" or r.has_boundary for r in cell_results_list)
            or len(active_boundary_ids) > 0
            or len(assumptions_all) > 0
            or len(premises_all) > 0
        )
        overall_verdict = "complete-conditional" if any_cond_or_boundary else "complete-proved"

    cell_digest_table = {r.cell_id: r.artifact_digest_sha256 for r in cell_results_list}
    dependency_digest_table = {
        cell_by_pair[(r.public_root, r.configuration_id)].cell_id: cell_by_pair[(r.public_root, r.configuration_id)].dependency_digest_map()
        for r in cell_results_list
    }

    elapsed_ns = max(1, time.perf_counter_ns() - t0_ns)
    _, traced_peak_bytes = tracemalloc.get_traced_memory()
    if not was_tracing:
        tracemalloc.stop()
    ru_maxrss_kib = int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    traced_peak_kib = max(1, (traced_peak_bytes + 1023) // 1024)
    per_cell_overhead_ns = elapsed_ns // max(1, len(cell_results_list))
    within_budget = (
        per_cell_overhead_ns <= spec.runtime_overhead_budget_ns
        if spec.runtime_overhead_budget_ns is not None
        else None
    )

    telemetry = MatrixTelemetry(
        mode=mode,
        verification_time_ms=elapsed_ns / 1_000_000.0,
        peak_memory_kib=max(ru_maxrss_kib, traced_peak_kib),
        traced_peak_memory_kib=traced_peak_kib,
        total_cells=len(cell_results_list),
        cache_hits=cache_hits,
        cache_misses=cache_misses,
        reverified_cells=reverified_cells,
        runtime_overhead_ns=per_cell_overhead_ns,
        runtime_overhead_budget_ns=spec.runtime_overhead_budget_ns,
        within_overhead_budget=within_budget,
    )

    return MatrixEvaluationReport(
        matrix_id=spec.matrix_id,
        repo_kind=spec.repo_kind,
        matrix_fingerprint=spec.matrix_fingerprint(),
        m1_coverage_gate_digest=spec.m1_coverage_gate_digest,
        mode=mode,
        overall_verdict=overall_verdict,
        required_pairs_count=required_pairs_count,
        covered_cells_count=covered_cells_count,
        covered_equivs_count=covered_equivs_count,
        missing_pairs_count=missing_pairs_count,
        promoted_extensions_count=promoted_extensions_count,
        weakened_boundaries_count=weakened_boundaries_count,
        cell_results=tuple(cell_results_list),
        equivalence_results=tuple(equiv_results),
        failures=tuple(failures),
        outcome_counts=outcome_counts,
        stage_outcome_counts=stage_outcome_counts,
        assumptions=tuple(sorted(assumptions_all)),
        progress_premises=tuple(sorted(premises_all)),
        boundary_count=len(active_boundary_ids),
        active_boundary_ids=tuple(sorted(active_boundary_ids)),
        excluded_extensions=tuple(excluded_rows),
        all_roots_covered=all_roots_covered,
        equiv_classes_justified=equiv_classes_justified,
        all_handoffs_ok=all_handoffs_ok,
        all_configs_bound_ok=all_configs_bound_ok,
        all_deps_pinned_ok=all_deps_pinned_ok,
        all_symbols_complete_ok=all_symbols_complete_ok,
        all_boundaries_honest_ok=all_boundaries_honest_ok,
        all_progress_separated_ok=all_progress_separated_ok,
        all_stage_evidence_ok=all_stage_evidence_ok,
        incremental_matches_clean=None,
        cell_digest_table=cell_digest_table,
        dependency_digest_table=dependency_digest_table,
        telemetry=telemetry,
    )


def evaluate_matrix_clean(
    spec: ExecutableMatrixSpec,
    *,
    populate_cache: MatrixCellCache | None = None,
) -> MatrixEvaluationReport:
    """Run a clean (cache-bypassing) evaluation across the complete coverage matrix."""
    return _evaluate_matrix(spec, mode="clean", cache=populate_cache, strict_cache_integrity=True)


def evaluate_matrix_incremental(
    spec: ExecutableMatrixSpec,
    cache: MatrixCellCache,
    *,
    strict_cache_integrity: bool = True,
    clean_reference: MatrixEvaluationReport | None = None,
) -> MatrixEvaluationReport:
    """Run an incremental content-addressed cached evaluation across the coverage matrix.

    If `clean_reference` is supplied, also checks exact semantic equivalence against clean
    replay and fails closed (`overall_verdict="violated"`, `incremental_matches_clean=False`)
    if any divergence is detected.
    """
    incr = _evaluate_matrix(spec, mode="incremental", cache=cache, strict_cache_integrity=strict_cache_integrity)
    if clean_reference is None:
        return incr
    matches, div_failures = compare_clean_and_incremental(clean_reference, incr)
    if matches:
        return MatrixEvaluationReport(**{**incr.__dict__, "incremental_matches_clean": True})
    return MatrixEvaluationReport(
        **{
            **incr.__dict__,
            "overall_verdict": "violated",
            "failures": incr.failures + tuple(div_failures),
            "incremental_matches_clean": False,
        }
    )


def compare_clean_and_incremental(
    clean_report: MatrixEvaluationReport,
    incremental_report: MatrixEvaluationReport,
) -> tuple[bool, list[FailureAttribution]]:
    """Fail-closed semantic equivalence check between clean and incremental matrix replay."""
    divergences: list[FailureAttribution] = []
    if clean_report.matrix_fingerprint != incremental_report.matrix_fingerprint:
        divergences.append(
            FailureAttribution(
                code="incremental-divergence",
                public_root="*",
                configuration_id="*",
                stage="cache",
                message="clean and incremental reports evaluated different matrix_fingerprint values",
            )
        )
        return False, divergences

    if clean_report.overall_verdict != incremental_report.overall_verdict:
        divergences.append(
            FailureAttribution(
                code="incremental-divergence",
                public_root="*",
                configuration_id="*",
                stage="cache",
                message=(
                    f"incremental verdict {incremental_report.overall_verdict!r} != "
                    f"clean verdict {clean_report.overall_verdict!r}"
                ),
            )
        )

    clean_cells = {c.cell_id: c for c in clean_report.cell_results}
    incr_cells = {c.cell_id: c for c in incremental_report.cell_results}
    for cid in sorted(set(clean_cells) | set(incr_cells)):
        c_res = clean_cells.get(cid)
        i_res = incr_cells.get(cid)
        if c_res is None or i_res is None:
            divergences.append(
                FailureAttribution(
                    code="incremental-divergence",
                    public_root=(c_res or i_res).public_root if (c_res or i_res) else "*",
                    configuration_id=(c_res or i_res).configuration_id if (c_res or i_res) else "*",
                    stage="cache",
                    message=f"cell {cid!r} missing in clean or incremental report",
                    cell_id=cid,
                )
            )
        elif c_res.result_digest() != i_res.result_digest():
            divergences.append(
                FailureAttribution(
                    code="incremental-divergence",
                    public_root=c_res.public_root,
                    configuration_id=c_res.configuration_id,
                    stage="cache",
                    message=(
                        f"incremental cached cell outcome/facts diverged from clean replay "
                        f"(clean={c_res.cell_outcome!r}, incremental={i_res.cell_outcome!r})"
                    ),
                    cell_id=cid,
                )
            )

    if not divergences and clean_report.semantic_fingerprint() != incremental_report.semantic_fingerprint():
        divergences.append(
            FailureAttribution(
                code="incremental-divergence",
                public_root="*",
                configuration_id="*",
                stage="cache",
                message="incremental semantic_fingerprint differs from clean semantic_fingerprint",
            )
        )

    return len(divergences) == 0, divergences
