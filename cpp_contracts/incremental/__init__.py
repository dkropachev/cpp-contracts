"""Conservative affected-contract selection, immutable checked evidence reuse, and independent replay (#49, #186)."""

from .keys import (
    PROOF_INPUT_KEY_VERSION,
    VALID_STRATEGIES,
    build_dependency_graph,
    can_reuse_caller_across_callee_body_change,
    compute_proof_input_key,
    normalize_progress_premises,
    normalize_strategy_inputs,
    select_affected_contracts,
)
from .replay import (
    EQUIVALENCE_REPORT_KIND,
    REPLAY_BUNDLE_KIND,
    REPLAY_REPORT_KIND,
    REPLAY_SCHEMA_VERSION,
    ReplayError,
    build_replay_bundle,
    build_target_replay_record,
    compare_clean_and_incremental,
    load_replay_bundle,
    render_replay_text,
    verify_replay_bundle,
)
from .runner import verify_incremental, verify_strategy_incremental
from .store import (
    EVIDENCE_STORE_VERSION,
    EvidenceStoreError,
    lookup_checked_evidence,
    store_checked_evidence,
)

__all__ = [
    "EQUIVALENCE_REPORT_KIND",
    "EVIDENCE_STORE_VERSION",
    "EvidenceStoreError",
    "PROOF_INPUT_KEY_VERSION",
    "REPLAY_BUNDLE_KIND",
    "REPLAY_REPORT_KIND",
    "REPLAY_SCHEMA_VERSION",
    "ReplayError",
    "VALID_STRATEGIES",
    "build_dependency_graph",
    "build_replay_bundle",
    "build_target_replay_record",
    "can_reuse_caller_across_callee_body_change",
    "compare_clean_and_incremental",
    "compute_proof_input_key",
    "load_replay_bundle",
    "lookup_checked_evidence",
    "normalize_progress_premises",
    "normalize_strategy_inputs",
    "render_replay_text",
    "select_affected_contracts",
    "store_checked_evidence",
    "verify_incremental",
    "verify_replay_bundle",
    "verify_strategy_incremental",
]
