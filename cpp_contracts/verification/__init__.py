"""Generate and check source-linked scalar Rattle/AnTT obligations."""

from .check import ProofTools, VerificationError, assess_source_contracts, verify
from .backend import BackendConfig, backend_identity, rattle_build_file
from .strategy import GeneratedProject, ScalarStrategy, verification_input_fingerprint
from .resources import BuildResources
from .evidence import EvidenceError, evidence_identity

__all__ = ["ProofTools", "VerificationError", "verify", "assess_source_contracts", "GeneratedProject", "ScalarStrategy",
           "verification_input_fingerprint", "BackendConfig", "backend_identity", "rattle_build_file", "BuildResources",
           "EvidenceError", "evidence_identity"]
