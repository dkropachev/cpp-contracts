"""Conservative affected-contract selection and immutable checked evidence reuse (#49)."""

from .keys import (
    PROOF_INPUT_KEY_VERSION,
    build_dependency_graph,
    can_reuse_caller_across_callee_body_change,
    compute_proof_input_key,
    select_affected_contracts,
)
from .store import (
    EVIDENCE_STORE_VERSION,
    EvidenceStoreError,
    lookup_checked_evidence,
    store_checked_evidence,
)
from .runner import verify_incremental

__all__ = [
    "EVIDENCE_STORE_VERSION",
    "EvidenceStoreError",
    "PROOF_INPUT_KEY_VERSION",
    "build_dependency_graph",
    "can_reuse_caller_across_callee_body_change",
    "compute_proof_input_key",
    "lookup_checked_evidence",
    "select_affected_contracts",
    "store_checked_evidence",
    "verify_incremental",
]
