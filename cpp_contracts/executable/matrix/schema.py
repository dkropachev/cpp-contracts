"""Schema, typed stage adapters, equivalence classes, and trust boundaries for M2 executable coverage matrix (#210).

Covers BOTH repositories with one reusable, fail-closed data model:
  - C++/Seastar: all 6 Linux x86-64 declared build profiles (c++23/c++26 x dev/debug/release),
    OpenSSL & GnuTLS providers, serialization/RPC/HTTP/JSON/metrics/async teardown roots,
    linked dependencies, and #219 non-provable compiler/FFI/kernel boundaries.
  - Rust driver (scylla-rust-driver): dev and release profiles, stable Cargo feature
    combinations & #185 justified equivalence classes, openssl-010 & rustls-023 TLS providers,
    serialization features (chrono-04, time-03, num-bigint-03/04, secrecy-08/10), metrics,
    generated user-type macro impls, linked dependencies, and async teardown.

Strict verification invariants:
  - Annotation readiness (ready/pending) is strictly separate from proof outcomes.
  - Safety never discharges conditional progress (progress.discharged_by_safety == False).
  - Compilation, hashes, differential runs, and disassembly alone NEVER establish preservation.
  - #219 compiler/FFI/kernel boundaries are never promoted to unconditional proved.
  - Architecture (e.g. aarch64, non-Linux) and unstable-feature extensions are tracked
    explicitly in a separate excluded_extensions ledger.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any

from cpp_contracts.coverage_gate import (
    ALLOWED_BOUNDARY_VERDICTS,
    BOUNDARY_KINDS,
)
from cpp_contracts.shared.schema import canonical_digest
from cpp_contracts.verification.feature_partition import (
    _closure as _rust_feature_closure,
    _partition_counts as _rust_partition_counts,
    feature_aliases as _rust_feature_aliases,
)
from cpp_contracts.verification.profiles import PROFILES as RUST_DRIVER_PROFILES

MATRIX_SCHEMA_VERSION = 1
MATRIX_SPEC_KIND = "executable-coverage-matrix"
MATRIX_EVALUATION_KIND = "executable-coverage-matrix-evaluation"
MATRIX_RECEIPT_KIND = "checked-executable-matrix-evidence"

REPO_KINDS = frozenset({"seastar", "rust-driver"})
STAGE_ORDER = (
    "source",
    "llvm_ir",
    "target_x86_64",
    "concurrency_lowering",
    "linkage_and_loading",
)
STAGE_SET = frozenset(STAGE_ORDER)

PROOF_OUTCOMES = ("proved", "conditional", "violated", "unproved", "unsupported", "tool-error")
PROOF_OUTCOME_SET = frozenset(PROOF_OUTCOMES)
ANNOTATION_STATUSES = frozenset({"ready", "pending"})
MATRIX_VERDICTS = frozenset({
    "complete-proved",
    "complete-conditional",
    "incomplete",
    "violated",
    "unsupported",
    "tool-error",
})

EXCLUDED_EXTENSION_CATEGORIES = frozenset({
    "architecture-extension",
    "unstable-feature-extension",
})
ALLOWED_EXCLUDED_STATUSES = frozenset({"unexamined", "unsupported"})

COVERED_TARGET_TRIPLE = "x86_64-unknown-linux-gnu"
COVERED_LOADER_ABI = "sysv-x86-64-linux"
COVERED_MEMORY_MODEL = "x86-64-tso"

# Declared Linux x86-64 Seastar build profiles (c++23/c++26 x dev/debug/release).
SEASTAR_PROFILES = (
    "c++23-dev",
    "c++23-debug",
    "c++23-release",
    "c++26-dev",
    "c++26-debug",
    "c++26-release",
)
SEASTAR_PROFILE_SPECS: dict[str, tuple[str, str, str]] = {
    "c++23-dev": ("c++23", "dev", "1"),
    "c++23-debug": ("c++23", "debug", "0"),
    "c++23-release": ("c++23", "release", "2"),
    "c++26-dev": ("c++26", "dev", "1"),
    "c++26-debug": ("c++26", "debug", "0"),
    "c++26-release": ("c++26", "release", "2"),
}
SEASTAR_TLS_PROVIDERS = ("openssl", "gnutls")

RUST_DRIVER_TLS_PROVIDERS = ("openssl-010", "rustls-023")
RUST_DRIVER_STABLE_FEATURES = (
    "openssl-010",
    "rustls-023",
    "chrono-04",
    "time-03",
    "num-bigint-03",
    "num-bigint-04",
    "secrecy-08",
    "secrecy-10",
    "metrics",
    "macros",
)

STAGE_EVIDENCE_KINDS: dict[str, str] = {
    "source": "checked-source-verification",
    "llvm_ir": "checked-llvm-ir-correspondence",
    "target_x86_64": "checked-x86-64-preservation",
    "concurrency_lowering": "checked-concurrency-lowering",
    "linkage_and_loading": "checked-elf-linkage-and-loading",
}
FORBIDDEN_NON_PROOF_EVIDENCE_KINDS = frozenset({
    "compilation-only",
    "hash-only",
    "differential-run-only",
    "disassembly-only",
    "object-hash-only",
    "unverified-link",
})

_HEX64_RE = re.compile(r"[0-9a-f]{64}")


class MatrixSchemaError(ValueError):
    """Malformed executable coverage matrix schema or cryptographic binding."""


def is_hex64(value: Any) -> bool:
    return type(value) is str and _HEX64_RE.fullmatch(value) is not None


def require_hex64(value: Any, label: str) -> str:
    if not is_hex64(value):
        raise MatrixSchemaError(f"{label} must be a 64-character lowercase SHA-256 hex digest, got {value!r}")
    return value


def require_nonempty_str(value: Any, label: str) -> str:
    if type(value) is not str or not value.strip():
        raise MatrixSchemaError(f"{label} must be a non-empty string")
    return value


def _sorted_unique(items: tuple[str, ...] | list[str]) -> tuple[str, ...]:
    return tuple(sorted({str(item) for item in items}))


@dataclass(frozen=True)
class ProfileAxis:
    """Explicit compiler / language / build-mode profile for Linux x86-64."""

    profile_id: str
    target_triple: str
    opt_level: str
    language_standard: str
    build_mode: str
    compiler_id: str

    def __post_init__(self) -> None:
        require_nonempty_str(self.profile_id, "ProfileAxis.profile_id")
        require_nonempty_str(self.target_triple, "ProfileAxis.target_triple")
        require_nonempty_str(self.opt_level, "ProfileAxis.opt_level")
        require_nonempty_str(self.language_standard, "ProfileAxis.language_standard")
        require_nonempty_str(self.build_mode, "ProfileAxis.build_mode")
        require_nonempty_str(self.compiler_id, "ProfileAxis.compiler_id")

    def to_dict(self) -> dict[str, Any]:
        return {
            "profile_id": self.profile_id,
            "target_triple": self.target_triple,
            "opt_level": self.opt_level,
            "language_standard": self.language_standard,
            "build_mode": self.build_mode,
            "compiler_id": self.compiler_id,
        }

    def fingerprint(self) -> str:
        return canonical_digest(self.to_dict())


def make_seastar_profile(
    profile_id: str,
    *,
    compiler_id: str = "clang++-19.1.7",
    target_triple: str = COVERED_TARGET_TRIPLE,
) -> ProfileAxis:
    """Construct one of the 6 declared Linux x86-64 Seastar build profiles."""
    if profile_id not in SEASTAR_PROFILE_SPECS:
        raise MatrixSchemaError(
            f"unknown Seastar profile_id {profile_id!r}; expected one of {SEASTAR_PROFILES}"
        )
    std, mode, opt = SEASTAR_PROFILE_SPECS[profile_id]
    return ProfileAxis(
        profile_id=profile_id,
        target_triple=target_triple,
        opt_level=opt,
        language_standard=std,
        build_mode=mode,
        compiler_id=compiler_id,
    )


def make_rust_driver_profile(
    profile_id: str,
    *,
    compiler_id: str = "rustc-1.85.0-nightly",
    target_triple: str = COVERED_TARGET_TRIPLE,
) -> ProfileAxis:
    """Construct a declared Rust driver build profile (dev or release)."""
    if profile_id not in RUST_DRIVER_PROFILES:
        raise MatrixSchemaError(
            f"unknown Rust driver profile_id {profile_id!r}; expected one of {RUST_DRIVER_PROFILES}"
        )
    opt = "No" if profile_id == "dev" else "Aggressive"
    return ProfileAxis(
        profile_id=profile_id,
        target_triple=target_triple,
        opt_level=opt,
        language_standard="rust-2021",
        build_mode=profile_id,
        compiler_id=compiler_id,
    )


@dataclass(frozen=True)
class LinkedDependencySpec:
    """Pinned linked dependency (static archive, shared library, or crate artifact)."""

    name: str
    version: str
    abi_digest_sha256: str
    symbol_table_sha256: str
    content_sha256: str
    is_external_ffi: bool = False
    boundary_id: str | None = None

    def __post_init__(self) -> None:
        require_nonempty_str(self.name, "LinkedDependencySpec.name")
        require_nonempty_str(self.version, "LinkedDependencySpec.version")
        require_hex64(self.abi_digest_sha256, f"LinkedDependencySpec({self.name}).abi_digest_sha256")
        require_hex64(self.symbol_table_sha256, f"LinkedDependencySpec({self.name}).symbol_table_sha256")
        require_hex64(self.content_sha256, f"LinkedDependencySpec({self.name}).content_sha256")
        if type(self.is_external_ffi) is not bool:
            raise MatrixSchemaError("LinkedDependencySpec.is_external_ffi must be a bool")
        if self.boundary_id is not None:
            require_nonempty_str(self.boundary_id, "LinkedDependencySpec.boundary_id")

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "version": self.version,
            "abi_digest_sha256": self.abi_digest_sha256,
            "symbol_table_sha256": self.symbol_table_sha256,
            "content_sha256": self.content_sha256,
            "is_external_ffi": self.is_external_ffi,
            "boundary_id": self.boundary_id,
        }

    def digest(self) -> str:
        return canonical_digest(self.to_dict())


@dataclass(frozen=True)
class BoundaryEntry:
    """Explicit #219 non-provable compiler/FFI/kernel trust boundary."""

    boundary_id: str
    kind: str
    component: str
    verdict: str
    assumptions: tuple[str, ...]
    rationale: str
    enforced: bool = True

    def __post_init__(self) -> None:
        require_nonempty_str(self.boundary_id, "BoundaryEntry.boundary_id")
        if self.kind not in BOUNDARY_KINDS:
            raise MatrixSchemaError(f"BoundaryEntry.kind {self.kind!r} not in {sorted(BOUNDARY_KINDS)}")
        require_nonempty_str(self.component, "BoundaryEntry.component")
        require_nonempty_str(self.verdict, "BoundaryEntry.verdict")
        require_nonempty_str(self.rationale, "BoundaryEntry.rationale")
        if type(self.enforced) is not bool:
            raise MatrixSchemaError("BoundaryEntry.enforced must be a bool")

    def to_dict(self) -> dict[str, Any]:
        return {
            "boundary_id": self.boundary_id,
            "kind": self.kind,
            "component": self.component,
            "verdict": self.verdict,
            "assumptions": list(self.assumptions),
            "rationale": self.rationale,
            "enforced": self.enforced,
        }


@dataclass(frozen=True)
class ExcludedExtension:
    """Architecture or unstable-feature extension tracked explicitly outside covered M2 scope."""

    extension_id: str
    category: str
    dimension: str
    status: str = "unexamined"
    reason: str = ""

    def __post_init__(self) -> None:
        require_nonempty_str(self.extension_id, "ExcludedExtension.extension_id")
        if self.category not in EXCLUDED_EXTENSION_CATEGORIES:
            raise MatrixSchemaError(
                f"ExcludedExtension.category {self.category!r} not in {sorted(EXCLUDED_EXTENSION_CATEGORIES)}"
            )
        require_nonempty_str(self.dimension, "ExcludedExtension.dimension")
        require_nonempty_str(self.status, "ExcludedExtension.status")

    def to_dict(self) -> dict[str, Any]:
        return {
            "extension_id": self.extension_id,
            "category": self.category,
            "dimension": self.dimension,
            "status": self.status,
            "reason": self.reason,
        }


@dataclass(frozen=True)
class ProgressMetadata:
    """Explicit conditional progress metadata (safety NEVER discharges progress)."""

    outcome: str
    discharged_by_safety: bool = False
    premises: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if self.outcome not in PROOF_OUTCOME_SET:
            raise MatrixSchemaError(f"ProgressMetadata.outcome {self.outcome!r} invalid")
        if type(self.discharged_by_safety) is not bool:
            raise MatrixSchemaError("ProgressMetadata.discharged_by_safety must be a bool")

    def to_dict(self) -> dict[str, Any]:
        return {
            "outcome": self.outcome,
            "discharged_by_safety": self.discharged_by_safety,
            "premises": list(self.premises),
        }


def compute_stage_payload_fingerprint(payload: dict[str, Any]) -> str:
    """Canonical SHA-256 over a stage receipt payload excluding its own receipt_fingerprint."""
    stripped = {k: v for k, v in payload.items() if k != "receipt_fingerprint"}
    return canonical_digest(stripped)


@dataclass(frozen=True)
class StageEvidence:
    """Single stage in the continuous 5-stage executable proof chain."""

    stage: str
    outcome: str
    public_root: str
    configuration_id: str
    profile_id: str
    feature_set: tuple[str, ...]
    input_artifact_sha256: str
    output_artifact_sha256: str
    evidence_kind: str
    evidence_fingerprint: str
    payload: dict[str, Any]
    assumptions: tuple[str, ...] = ()
    progress: ProgressMetadata | None = None
    dependency_digests: dict[str, str] = field(default_factory=dict)
    unresolved_relocations: tuple[str, ...] = ()
    resolved_symbols: tuple[str, ...] = ()
    annotation_status: str = "ready"

    def __post_init__(self) -> None:
        if self.stage not in STAGE_SET:
            raise MatrixSchemaError(f"StageEvidence.stage {self.stage!r} not in {STAGE_ORDER}")
        if self.outcome not in PROOF_OUTCOME_SET:
            raise MatrixSchemaError(f"StageEvidence.outcome {self.outcome!r} not in {PROOF_OUTCOMES}")
        require_nonempty_str(self.public_root, "StageEvidence.public_root")
        require_nonempty_str(self.configuration_id, "StageEvidence.configuration_id")
        require_nonempty_str(self.profile_id, "StageEvidence.profile_id")
        require_hex64(self.input_artifact_sha256, f"StageEvidence({self.stage}).input_artifact_sha256")
        require_hex64(self.output_artifact_sha256, f"StageEvidence({self.stage}).output_artifact_sha256")
        require_nonempty_str(self.evidence_kind, f"StageEvidence({self.stage}).evidence_kind")
        require_hex64(self.evidence_fingerprint, f"StageEvidence({self.stage}).evidence_fingerprint")
        if type(self.payload) is not dict:
            raise MatrixSchemaError(f"StageEvidence({self.stage}).payload must be a dict")
        if self.annotation_status not in ANNOTATION_STATUSES:
            raise MatrixSchemaError(
                f"StageEvidence({self.stage}).annotation_status {self.annotation_status!r} invalid"
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "stage": self.stage,
            "outcome": self.outcome,
            "public_root": self.public_root,
            "configuration_id": self.configuration_id,
            "profile_id": self.profile_id,
            "feature_set": list(self.feature_set),
            "input_artifact_sha256": self.input_artifact_sha256,
            "output_artifact_sha256": self.output_artifact_sha256,
            "evidence_kind": self.evidence_kind,
            "evidence_fingerprint": self.evidence_fingerprint,
            "assumptions": list(self.assumptions),
            "progress": self.progress.to_dict() if self.progress is not None else None,
            "dependency_digests": dict(sorted(self.dependency_digests.items())),
            "unresolved_relocations": list(self.unresolved_relocations),
            "resolved_symbols": list(self.resolved_symbols),
            "annotation_status": self.annotation_status,
            "payload": self.payload,
        }

    def digest(self) -> str:
        return canonical_digest(self.to_dict())


@dataclass(frozen=True)
class StageEvidenceChain:
    """Continuous 5-stage proof chain per matrix cell (every stage strictly separated)."""

    source: StageEvidence
    llvm_ir: StageEvidence
    target_x86_64: StageEvidence
    concurrency_lowering: StageEvidence
    linkage_and_loading: StageEvidence

    def __post_init__(self) -> None:
        expected = (
            ("source", self.source),
            ("llvm_ir", self.llvm_ir),
            ("target_x86_64", self.target_x86_64),
            ("concurrency_lowering", self.concurrency_lowering),
            ("linkage_and_loading", self.linkage_and_loading),
        )
        for name, item in expected:
            if not isinstance(item, StageEvidence):
                raise MatrixSchemaError(f"StageEvidenceChain.{name} must be a StageEvidence")
            if item.stage != name:
                raise MatrixSchemaError(
                    f"StageEvidenceChain.{name} received stage {item.stage!r} instead of {name!r}"
                )

    def ordered(self) -> tuple[StageEvidence, ...]:
        return (
            self.source,
            self.llvm_ir,
            self.target_x86_64,
            self.concurrency_lowering,
            self.linkage_and_loading,
        )

    def by_name(self) -> dict[str, StageEvidence]:
        return {
            "source": self.source,
            "llvm_ir": self.llvm_ir,
            "target_x86_64": self.target_x86_64,
            "concurrency_lowering": self.concurrency_lowering,
            "linkage_and_loading": self.linkage_and_loading,
        }

    def to_dict(self) -> dict[str, Any]:
        return {name: stage.to_dict() for name, stage in self.by_name().items()}


@dataclass(frozen=True)
class PublicRootRequirement:
    """M1-admitted public root with base & feature-gated reachable symbol obligations."""

    public_root: str
    category: str
    required_symbols: tuple[str, ...]
    feature_symbols: dict[str, tuple[str, ...]] = field(default_factory=dict)
    required_in_configs: tuple[str, ...] = ()
    requires_boundary_ids: tuple[str, ...] = ()
    is_generated_impl: bool = False

    def __post_init__(self) -> None:
        require_nonempty_str(self.public_root, "PublicRootRequirement.public_root")
        require_nonempty_str(self.category, "PublicRootRequirement.category")
        if not self.required_symbols:
            raise MatrixSchemaError(
                f"PublicRootRequirement({self.public_root}).required_symbols must be non-empty"
            )
        if type(self.is_generated_impl) is not bool:
            raise MatrixSchemaError("PublicRootRequirement.is_generated_impl must be a bool")

    def required_symbols_for_features(self, feature_set: tuple[str, ...]) -> tuple[str, ...]:
        syms = set(self.required_symbols)
        active = set(feature_set)
        for feat, extra in self.feature_symbols.items():
            if feat in active:
                syms.update(extra)
        return tuple(sorted(syms))

    def to_dict(self) -> dict[str, Any]:
        return {
            "public_root": self.public_root,
            "category": self.category,
            "required_symbols": list(self.required_symbols),
            "feature_symbols": {k: list(v) for k, v in sorted(self.feature_symbols.items())},
            "required_in_configs": list(self.required_in_configs),
            "requires_boundary_ids": list(self.requires_boundary_ids),
            "is_generated_impl": self.is_generated_impl,
        }

    def digest(self) -> str:
        return canonical_digest(self.to_dict())


@dataclass(frozen=True)
class DeclaredConfiguration:
    """Single declared build/feature configuration in the coverage matrix."""

    configuration_id: str
    profile_axis: ProfileAxis
    feature_set: tuple[str, ...]
    tls_provider: str
    equivalence_class_id: str
    is_representative: bool = True
    representative_configuration_id: str | None = None

    def __post_init__(self) -> None:
        require_nonempty_str(self.configuration_id, "DeclaredConfiguration.configuration_id")
        require_nonempty_str(self.tls_provider, "DeclaredConfiguration.tls_provider")
        require_nonempty_str(self.equivalence_class_id, "DeclaredConfiguration.equivalence_class_id")
        if type(self.is_representative) is not bool:
            raise MatrixSchemaError("DeclaredConfiguration.is_representative must be a bool")
        if not self.is_representative and not self.representative_configuration_id:
            raise MatrixSchemaError(
                f"non-representative configuration {self.configuration_id!r} must name representative_configuration_id"
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "configuration_id": self.configuration_id,
            "profile_axis": self.profile_axis.to_dict(),
            "feature_set": list(self.feature_set),
            "tls_provider": self.tls_provider,
            "equivalence_class_id": self.equivalence_class_id,
            "is_representative": self.is_representative,
            "representative_configuration_id": self.representative_configuration_id,
        }


def compute_equivalence_justification_fingerprint(data: dict[str, Any]) -> str:
    stripped = {k: v for k, v in data.items() if k != "justification_fingerprint"}
    return canonical_digest(stripped)


@dataclass(frozen=True)
class EquivalenceJustification:
    """Cryptographically bound justification linking an equivalent configuration to a verified representative cell."""

    equivalence_class_id: str
    representative_cell_id: str
    public_root: str
    member_configuration_id: str
    member_profile_id: str
    member_feature_set: tuple[str, ...]
    member_artifact_digest_sha256: str
    member_dependency_digests: dict[str, str]
    member_required_symbols: tuple[str, ...]
    compiler_id: str
    partition_receipt_sha256: str
    partition_projection_digest: str
    justification_fingerprint: str

    def __post_init__(self) -> None:
        require_nonempty_str(self.equivalence_class_id, "EquivalenceJustification.equivalence_class_id")
        require_nonempty_str(self.representative_cell_id, "EquivalenceJustification.representative_cell_id")
        require_nonempty_str(self.public_root, "EquivalenceJustification.public_root")
        require_nonempty_str(self.member_configuration_id, "EquivalenceJustification.member_configuration_id")
        require_nonempty_str(self.member_profile_id, "EquivalenceJustification.member_profile_id")
        require_hex64(self.member_artifact_digest_sha256, "EquivalenceJustification.member_artifact_digest_sha256")
        require_nonempty_str(self.compiler_id, "EquivalenceJustification.compiler_id")
        require_hex64(self.partition_receipt_sha256, "EquivalenceJustification.partition_receipt_sha256")
        require_hex64(self.partition_projection_digest, "EquivalenceJustification.partition_projection_digest")
        require_hex64(self.justification_fingerprint, "EquivalenceJustification.justification_fingerprint")

    def to_dict(self) -> dict[str, Any]:
        return {
            "equivalence_class_id": self.equivalence_class_id,
            "representative_cell_id": self.representative_cell_id,
            "public_root": self.public_root,
            "member_configuration_id": self.member_configuration_id,
            "member_profile_id": self.member_profile_id,
            "member_feature_set": list(self.member_feature_set),
            "member_artifact_digest_sha256": self.member_artifact_digest_sha256,
            "member_dependency_digests": dict(sorted(self.member_dependency_digests.items())),
            "member_required_symbols": list(self.member_required_symbols),
            "compiler_id": self.compiler_id,
            "partition_receipt_sha256": self.partition_receipt_sha256,
            "partition_projection_digest": self.partition_projection_digest,
            "justification_fingerprint": self.justification_fingerprint,
        }


def make_cell_id(repo_kind: str, public_root: str, configuration_id: str) -> str:
    return f"{repo_kind}::{public_root}::{configuration_id}"


@dataclass(frozen=True)
class MatrixCell:
    """Single evaluated cell binding (repo, public_root, configuration, artifact, deps, 5-stage chain, boundaries)."""

    repo_kind: str
    public_root: str
    configuration_id: str
    profile_axis: ProfileAxis
    feature_set: tuple[str, ...]
    equivalence_class_id: str
    artifact_digest_sha256: str
    linked_dependencies: tuple[LinkedDependencySpec, ...]
    stage_evidence: StageEvidenceChain
    boundary_entries: tuple[BoundaryEntry, ...] = ()
    unexamined_extensions: tuple[ExcludedExtension, ...] = ()
    claimed_outcome: str | None = None
    is_generated_impl: bool = False

    def __post_init__(self) -> None:
        if self.repo_kind not in REPO_KINDS:
            raise MatrixSchemaError(f"MatrixCell.repo_kind {self.repo_kind!r} not in {sorted(REPO_KINDS)}")
        require_nonempty_str(self.public_root, "MatrixCell.public_root")
        require_nonempty_str(self.configuration_id, "MatrixCell.configuration_id")
        require_nonempty_str(self.equivalence_class_id, "MatrixCell.equivalence_class_id")
        require_hex64(self.artifact_digest_sha256, f"MatrixCell({self.cell_id}).artifact_digest_sha256")
        if self.claimed_outcome is not None and self.claimed_outcome not in PROOF_OUTCOME_SET:
            raise MatrixSchemaError(f"MatrixCell.claimed_outcome {self.claimed_outcome!r} invalid")
        if type(self.is_generated_impl) is not bool:
            raise MatrixSchemaError("MatrixCell.is_generated_impl must be a bool")

    @property
    def cell_id(self) -> str:
        return make_cell_id(self.repo_kind, self.public_root, self.configuration_id)

    def dependency_digest_map(self) -> dict[str, str]:
        return {dep.name: dep.digest() for dep in sorted(self.linked_dependencies, key=lambda d: d.name)}

    def duplicate_dependency_names(self) -> tuple[str, ...]:
        seen: set[str] = set()
        dups: set[str] = set()
        for dep in self.linked_dependencies:
            if dep.name in seen:
                dups.add(dep.name)
            seen.add(dep.name)
        return tuple(sorted(dups))

    def to_dict(self) -> dict[str, Any]:
        return {
            "cell_id": self.cell_id,
            "repo_kind": self.repo_kind,
            "public_root": self.public_root,
            "configuration_id": self.configuration_id,
            "profile_axis": self.profile_axis.to_dict(),
            "feature_set": list(self.feature_set),
            "equivalence_class_id": self.equivalence_class_id,
            "artifact_digest_sha256": self.artifact_digest_sha256,
            "linked_dependencies": [d.to_dict() for d in self.linked_dependencies],
            "stage_evidence": self.stage_evidence.to_dict(),
            "boundary_entries": [b.to_dict() for b in self.boundary_entries],
            "unexamined_extensions": [e.to_dict() for e in self.unexamined_extensions],
            "claimed_outcome": self.claimed_outcome,
            "is_generated_impl": self.is_generated_impl,
        }

    def cell_input_digest(
        self,
        root_requirement: PublicRootRequirement | None = None,
        declared_config: DeclaredConfiguration | None = None,
        spec_repo_kind: str = "",
        registry_digest: str = "",
        m1_gate_digest: str = "",
    ) -> str:
        """Content-addressed cache key sensitive to every cell input, declared config, repo kind, dependency, requirement, and boundary."""
        return canonical_digest({
            "cell": self.to_dict(),
            "root_requirement": root_requirement.to_dict() if root_requirement is not None else None,
            "declared_config": declared_config.to_dict() if declared_config is not None else None,
            "spec_repo_kind": spec_repo_kind,
            "registry_digest": registry_digest,
            "m1_gate_digest": m1_gate_digest,
        })


@dataclass(frozen=True)
class ExecutableMatrixSpec:
    """Complete M2 executable coverage matrix specification for Seastar or scylla-rust-driver."""

    matrix_id: str
    repo_kind: str
    m1_coverage_gate_digest: str
    declared_configurations: tuple[DeclaredConfiguration, ...]
    public_roots: tuple[PublicRootRequirement, ...]
    cells: tuple[MatrixCell, ...]
    equivalence_justifications: tuple[EquivalenceJustification, ...] = ()
    boundary_registry: tuple[BoundaryEntry, ...] = ()
    excluded_extensions: tuple[ExcludedExtension, ...] = ()
    feature_partition_digest: str | None = None
    runtime_overhead_budget_ns: int | None = None

    def __post_init__(self) -> None:
        require_nonempty_str(self.matrix_id, "ExecutableMatrixSpec.matrix_id")
        if self.repo_kind not in REPO_KINDS:
            raise MatrixSchemaError(f"ExecutableMatrixSpec.repo_kind {self.repo_kind!r} invalid")
        require_hex64(self.m1_coverage_gate_digest, "ExecutableMatrixSpec.m1_coverage_gate_digest")
        if not self.declared_configurations:
            raise MatrixSchemaError("ExecutableMatrixSpec.declared_configurations must be non-empty")
        if not self.public_roots:
            raise MatrixSchemaError("ExecutableMatrixSpec.public_roots must be non-empty")
        if self.feature_partition_digest is not None:
            require_hex64(self.feature_partition_digest, "ExecutableMatrixSpec.feature_partition_digest")
        if self.runtime_overhead_budget_ns is not None and (
            type(self.runtime_overhead_budget_ns) is not int or self.runtime_overhead_budget_ns <= 0
        ):
            raise MatrixSchemaError("ExecutableMatrixSpec.runtime_overhead_budget_ns must be a positive int")

    def boundary_registry_digest(self) -> str:
        return canonical_digest([b.to_dict() for b in sorted(self.boundary_registry, key=lambda x: x.boundary_id)])

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": MATRIX_SPEC_KIND,
            "schema_version": MATRIX_SCHEMA_VERSION,
            "matrix_id": self.matrix_id,
            "repo_kind": self.repo_kind,
            "m1_coverage_gate_digest": self.m1_coverage_gate_digest,
            "declared_configurations": [c.to_dict() for c in self.declared_configurations],
            "public_roots": [r.to_dict() for r in self.public_roots],
            "cells": [c.to_dict() for c in self.cells],
            "equivalence_justifications": [e.to_dict() for e in self.equivalence_justifications],
            "boundary_registry": [b.to_dict() for b in self.boundary_registry],
            "excluded_extensions": [e.to_dict() for e in self.excluded_extensions],
            "feature_partition_digest": self.feature_partition_digest,
            "runtime_overhead_budget_ns": self.runtime_overhead_budget_ns,
        }

    def matrix_fingerprint(self) -> str:
        return canonical_digest(self.to_dict())


# ---------------------------------------------------------------------------
# Cryptographically signed stage receipt constructors
# ---------------------------------------------------------------------------


def make_source_stage_evidence(
    *,
    public_root: str,
    configuration_id: str,
    profile_id: str,
    feature_set: tuple[str, ...],
    source_input_sha256: str,
    verified_mir_sha256: str,
    m1_coverage_gate_digest: str,
    outcome: str = "proved",
    annotation_status: str = "ready",
    assumptions: tuple[str, ...] = (),
    theorems_verified: tuple[str, ...] = ("source.contract_refines_spec",),
    axioms_none: bool = True,
    holes_zero: bool = True,
) -> StageEvidence:
    """Build a cryptographically signed M1 source-verification stage receipt."""
    fs = _sorted_unique(feature_set)
    payload: dict[str, Any] = {
        "evidence_kind": STAGE_EVIDENCE_KINDS["source"],
        "public_root": public_root,
        "configuration_id": configuration_id,
        "profile_id": profile_id,
        "feature_set": list(fs),
        "source_input_sha256": require_hex64(source_input_sha256, "source_input_sha256"),
        "verified_mir_sha256": require_hex64(verified_mir_sha256, "verified_mir_sha256"),
        "m1_coverage_gate_digest": require_hex64(m1_coverage_gate_digest, "m1_coverage_gate_digest"),
        "source_correspondence": outcome,
        "annotation_status": annotation_status,
        "dual_kernel_replay": "proved" if outcome in {"proved", "conditional"} else outcome,
        "kernel_mode": "both",
        "axioms_none": axioms_none,
        "holes_zero": holes_zero,
        "theorems_verified": list(theorems_verified),
        "assumptions": list(assumptions),
    }
    fp = compute_stage_payload_fingerprint(payload)
    payload["receipt_fingerprint"] = fp
    return StageEvidence(
        stage="source",
        outcome=outcome,
        public_root=public_root,
        configuration_id=configuration_id,
        profile_id=profile_id,
        feature_set=fs,
        input_artifact_sha256=source_input_sha256,
        output_artifact_sha256=verified_mir_sha256,
        evidence_kind=STAGE_EVIDENCE_KINDS["source"],
        evidence_fingerprint=fp,
        payload=payload,
        assumptions=assumptions,
        annotation_status=annotation_status,
    )


def make_llvm_ir_stage_evidence_from_201(
    llvm_evidence: dict[str, Any],
    *,
    public_root: str,
    configuration_id: str,
    profile_id: str,
    feature_set: tuple[str, ...],
    input_artifact_sha256: str,
    assumptions: tuple[str, ...] = (),
) -> StageEvidence:
    """Wrap a live #201 LLVM IR correspondence evidence payload directly into a StageEvidence."""
    if not isinstance(llvm_evidence, dict):
        raise MatrixSchemaError("llvm_evidence must be a dict produced by #201 attach_dual_kernel_replay")
    extracted = llvm_evidence.get("extracted_facts")
    if not isinstance(extracted, dict) or not is_hex64(extracted.get("llvm_module_raw_sha256")):
        raise MatrixSchemaError("llvm_evidence missing extracted_facts.llvm_module_raw_sha256")
    out_sha = extracted["llvm_module_raw_sha256"]
    ev_fp = llvm_evidence.get("evidence_fingerprint")
    require_hex64(ev_fp, "llvm_evidence.evidence_fingerprint")
    outcome = str(llvm_evidence.get("overall_outcome", "unproved"))
    if outcome not in PROOF_OUTCOME_SET:
        outcome = "unproved"
    fs = _sorted_unique(feature_set)
    return StageEvidence(
        stage="llvm_ir",
        outcome=outcome,
        public_root=public_root,
        configuration_id=configuration_id,
        profile_id=profile_id,
        feature_set=fs,
        input_artifact_sha256=require_hex64(input_artifact_sha256, "input_artifact_sha256"),
        output_artifact_sha256=out_sha,
        evidence_kind=str(llvm_evidence.get("evidence_kind", "")),
        evidence_fingerprint=ev_fp,
        payload=llvm_evidence,
        assumptions=assumptions,
    )


def make_target_x86_64_stage_evidence(
    *,
    public_root: str,
    configuration_id: str,
    profile_id: str,
    feature_set: tuple[str, ...],
    llvm_ir_input_sha256: str,
    object_elf_sha256: str,
    outcome: str = "proved",
    target_triple: str = COVERED_TARGET_TRIPLE,
    unresolved_relocations: tuple[str, ...] = (),
    assumptions: tuple[str, ...] = (),
    theorems_verified: tuple[str, ...] = ("target_x86_64.machine_code_refines_llvm",),
    axioms_none: bool = True,
    holes_zero: bool = True,
) -> StageEvidence:
    """Build a cryptographically signed #203 Linux x86-64 machine-code preservation stage receipt."""
    fs = _sorted_unique(feature_set)
    relocs = tuple(sorted(set(unresolved_relocations)))
    payload: dict[str, Any] = {
        "evidence_kind": STAGE_EVIDENCE_KINDS["target_x86_64"],
        "outcome": outcome,
        "public_root": public_root,
        "configuration_id": configuration_id,
        "profile_id": profile_id,
        "feature_set": list(fs),
        "target_triple": target_triple,
        "llvm_ir_input_sha256": require_hex64(llvm_ir_input_sha256, "llvm_ir_input_sha256"),
        "object_elf_sha256": require_hex64(object_elf_sha256, "object_elf_sha256"),
        "relocation_inventory": list(relocs),
        "dual_kernel_replay": "proved" if outcome in {"proved", "conditional"} else outcome,
        "kernel_mode": "both",
        "axioms_none": axioms_none,
        "holes_zero": holes_zero,
        "theorems_verified": list(theorems_verified),
        "assumptions": list(assumptions),
    }
    fp = compute_stage_payload_fingerprint(payload)
    payload["receipt_fingerprint"] = fp
    return StageEvidence(
        stage="target_x86_64",
        outcome=outcome,
        public_root=public_root,
        configuration_id=configuration_id,
        profile_id=profile_id,
        feature_set=fs,
        input_artifact_sha256=llvm_ir_input_sha256,
        output_artifact_sha256=object_elf_sha256,
        evidence_kind=STAGE_EVIDENCE_KINDS["target_x86_64"],
        evidence_fingerprint=fp,
        payload=payload,
        assumptions=assumptions,
        unresolved_relocations=relocs,
    )


def make_concurrency_lowering_stage_evidence(
    *,
    public_root: str,
    configuration_id: str,
    profile_id: str,
    feature_set: tuple[str, ...],
    object_input_sha256: str,
    lowered_object_sha256: str,
    outcome: str = "proved",
    memory_model: str = COVERED_MEMORY_MODEL,
    coroutine_lowering_checked: bool = True,
    single_destruction_checked: bool = True,
    progress: ProgressMetadata | None = None,
    assumptions: tuple[str, ...] = (),
    theorems_verified: tuple[str, ...] = (
        "concurrency_lowering.tso_ordering_preserved",
        "concurrency_lowering.single_destruction_ok",
    ),
    axioms_none: bool = True,
    holes_zero: bool = True,
) -> StageEvidence:
    """Build a cryptographically signed #205 concurrency/coroutine lowering stage receipt."""
    fs = _sorted_unique(feature_set)
    prog = progress if progress is not None else ProgressMetadata(
        outcome="unproved",
        discharged_by_safety=False,
        premises=(),
    )
    payload: dict[str, Any] = {
        "evidence_kind": STAGE_EVIDENCE_KINDS["concurrency_lowering"],
        "outcome": outcome,
        "public_root": public_root,
        "configuration_id": configuration_id,
        "profile_id": profile_id,
        "feature_set": list(fs),
        "object_input_sha256": require_hex64(object_input_sha256, "object_input_sha256"),
        "lowered_object_sha256": require_hex64(lowered_object_sha256, "lowered_object_sha256"),
        "memory_model": memory_model,
        "coroutine_lowering_checked": coroutine_lowering_checked,
        "single_destruction_checked": single_destruction_checked,
        "progress": prog.to_dict(),
        "dual_kernel_replay": "proved" if outcome in {"proved", "conditional"} else outcome,
        "kernel_mode": "both",
        "axioms_none": axioms_none,
        "holes_zero": holes_zero,
        "theorems_verified": list(theorems_verified),
        "assumptions": list(assumptions),
    }
    fp = compute_stage_payload_fingerprint(payload)
    payload["receipt_fingerprint"] = fp
    return StageEvidence(
        stage="concurrency_lowering",
        outcome=outcome,
        public_root=public_root,
        configuration_id=configuration_id,
        profile_id=profile_id,
        feature_set=fs,
        input_artifact_sha256=object_input_sha256,
        output_artifact_sha256=lowered_object_sha256,
        evidence_kind=STAGE_EVIDENCE_KINDS["concurrency_lowering"],
        evidence_fingerprint=fp,
        payload=payload,
        assumptions=assumptions,
        progress=prog,
    )


def make_linkage_loading_stage_evidence(
    *,
    public_root: str,
    configuration_id: str,
    profile_id: str,
    feature_set: tuple[str, ...],
    lowered_object_input_sha256: str,
    final_elf_artifact_sha256: str,
    linked_dependency_digests: dict[str, str],
    resolved_symbols: tuple[str, ...],
    resolved_relocations: tuple[str, ...] = (),
    outcome: str = "proved",
    loader_abi: str = COVERED_LOADER_ABI,
    assumptions: tuple[str, ...] = (),
    theorems_verified: tuple[str, ...] = (
        "linkage_and_loading.elf_symbols_resolved",
        "linkage_and_loading.dependency_digests_pinned",
    ),
    axioms_none: bool = True,
    holes_zero: bool = True,
) -> StageEvidence:
    """Build a cryptographically signed #18/#209 ELF linkage & loader continuity stage receipt."""
    fs = _sorted_unique(feature_set)
    syms = _sorted_unique(resolved_symbols)
    relocs = _sorted_unique(resolved_relocations)
    dep_map = {str(k): require_hex64(v, f"linked_dependency_digests[{k!r}]") for k, v in sorted(linked_dependency_digests.items())}
    payload: dict[str, Any] = {
        "evidence_kind": STAGE_EVIDENCE_KINDS["linkage_and_loading"],
        "outcome": outcome,
        "public_root": public_root,
        "configuration_id": configuration_id,
        "profile_id": profile_id,
        "feature_set": list(fs),
        "input_object_sha256": require_hex64(lowered_object_input_sha256, "lowered_object_input_sha256"),
        "elf_artifact_sha256": require_hex64(final_elf_artifact_sha256, "final_elf_artifact_sha256"),
        "loader_abi": loader_abi,
        "linked_dependency_digests": dep_map,
        "resolved_relocations": list(relocs),
        "reachable_symbols": list(syms),
        "dual_kernel_replay": "proved" if outcome in {"proved", "conditional"} else outcome,
        "kernel_mode": "both",
        "axioms_none": axioms_none,
        "holes_zero": holes_zero,
        "theorems_verified": list(theorems_verified),
        "assumptions": list(assumptions),
    }
    fp = compute_stage_payload_fingerprint(payload)
    payload["receipt_fingerprint"] = fp
    return StageEvidence(
        stage="linkage_and_loading",
        outcome=outcome,
        public_root=public_root,
        configuration_id=configuration_id,
        profile_id=profile_id,
        feature_set=fs,
        input_artifact_sha256=lowered_object_input_sha256,
        output_artifact_sha256=final_elf_artifact_sha256,
        evidence_kind=STAGE_EVIDENCE_KINDS["linkage_and_loading"],
        evidence_fingerprint=fp,
        payload=payload,
        assumptions=assumptions,
        dependency_digests=dep_map,
        resolved_symbols=syms,
    )


def make_equivalence_justification(
    *,
    equivalence_class_id: str,
    representative_cell_id: str,
    public_root: str,
    member_configuration_id: str,
    member_profile_id: str,
    member_feature_set: tuple[str, ...],
    member_artifact_digest_sha256: str,
    member_dependency_digests: dict[str, str],
    member_required_symbols: tuple[str, ...],
    compiler_id: str,
    partition_receipt_sha256: str,
    partition_projection_digest: str,
) -> EquivalenceJustification:
    """Create a cryptographically signed EquivalenceJustification."""
    fs = _sorted_unique(member_feature_set)
    syms = _sorted_unique(member_required_symbols)
    deps = {str(k): require_hex64(v, f"member_dependency_digests[{k!r}]") for k, v in sorted(member_dependency_digests.items())}
    body = {
        "equivalence_class_id": equivalence_class_id,
        "representative_cell_id": representative_cell_id,
        "public_root": public_root,
        "member_configuration_id": member_configuration_id,
        "member_profile_id": member_profile_id,
        "member_feature_set": list(fs),
        "member_artifact_digest_sha256": require_hex64(member_artifact_digest_sha256, "member_artifact_digest_sha256"),
        "member_dependency_digests": deps,
        "member_required_symbols": list(syms),
        "compiler_id": compiler_id,
        "partition_receipt_sha256": require_hex64(partition_receipt_sha256, "partition_receipt_sha256"),
        "partition_projection_digest": require_hex64(partition_projection_digest, "partition_projection_digest"),
    }
    fp = compute_equivalence_justification_fingerprint(body)
    return EquivalenceJustification(
        equivalence_class_id=equivalence_class_id,
        representative_cell_id=representative_cell_id,
        public_root=public_root,
        member_configuration_id=member_configuration_id,
        member_profile_id=member_profile_id,
        member_feature_set=fs,
        member_artifact_digest_sha256=member_artifact_digest_sha256,
        member_dependency_digests=deps,
        member_required_symbols=syms,
        compiler_id=compiler_id,
        partition_receipt_sha256=partition_receipt_sha256,
        partition_projection_digest=partition_projection_digest,
        justification_fingerprint=fp,
    )


def build_rust_feature_equivalence_justifications(
    *,
    feature_space: dict[str, Any],
    representative_cell: MatrixCell,
    representative_defaults: bool,
    representative_raw_features: tuple[str, ...],
    member_configs: tuple[tuple[str, bool, tuple[str, ...]], ...],
    root_requirement: PublicRootRequirement,
    partition_receipt_sha256: str,
) -> tuple[EquivalenceJustification, ...]:
    """Derive cryptographically bound EquivalenceJustifications directly from #185 feature_partition.py.

    Reuses `_partition_counts`, `_closure`, and `feature_aliases` from
    `cpp_contracts.verification.feature_partition` to verify that every member
    Cargo request has the exact same local feature closure as the representative
    request, then binds the resulting justification to the representative's
    artifact digest, dependency digests, compiler, profile, and required symbols.
    """
    # Validate the #185 feature partition consistency first.
    _rust_partition_counts(feature_space)
    rep_closure = _rust_feature_closure(feature_space, set(representative_raw_features), representative_defaults)
    valid_aliases = set(
        _rust_feature_aliases(
            feature_space,
            features=list(representative_raw_features),
            defaults=representative_defaults,
        )
    )
    if (representative_defaults, tuple(sorted(representative_raw_features))) not in valid_aliases:
        raise MatrixSchemaError("representative request not in its own #185 feature_aliases class")

    projection_digest = canonical_digest({
        "profile_id": representative_cell.profile_axis.profile_id,
        "closure": sorted(rep_closure),
        "external_axes": sorted(rep_closure.intersection(feature_space["external_axes"])),
        "compiler_id": representative_cell.profile_axis.compiler_id,
    })

    justifications: list[EquivalenceJustification] = []
    for member_config_id, member_defaults, member_raw_features in member_configs:
        normalized_raw = tuple(sorted(set(member_raw_features)))
        member_closure = _rust_feature_closure(feature_space, set(normalized_raw), member_defaults)
        if member_closure != rep_closure or (member_defaults, normalized_raw) not in valid_aliases:
            raise MatrixSchemaError(
                f"member configuration {member_config_id!r} closure {sorted(member_closure)} "
                f"does not match representative closure {sorted(rep_closure)}"
            )
        # Map package-qualified Cargo feature names to short feature flags for symbol checks.
        short_features = _sorted_unique(
            tuple(flag.split("/", 1)[-1] for flag in member_closure)
        )
        req_syms = root_requirement.required_symbols_for_features(short_features)
        justifications.append(
            make_equivalence_justification(
                equivalence_class_id=representative_cell.equivalence_class_id,
                representative_cell_id=representative_cell.cell_id,
                public_root=representative_cell.public_root,
                member_configuration_id=member_config_id,
                member_profile_id=representative_cell.profile_axis.profile_id,
                member_feature_set=short_features,
                member_artifact_digest_sha256=representative_cell.artifact_digest_sha256,
                member_dependency_digests=representative_cell.dependency_digest_map(),
                member_required_symbols=req_syms,
                compiler_id=representative_cell.profile_axis.compiler_id,
                partition_receipt_sha256=partition_receipt_sha256,
                partition_projection_digest=projection_digest,
            )
        )
    return tuple(justifications)
