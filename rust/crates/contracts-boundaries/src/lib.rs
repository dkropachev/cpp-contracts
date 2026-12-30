//! Native Rust `#211`–`#219` boundary policy engine.
//!
//! Validates canonical `boundaries.toml` registries, evaluates verification
//! reports against cataloged trust/impossibility boundaries, and diffs
//! registries to reject weakening/hollowing regressions.

pub mod attestation;
pub mod audit;
pub mod deployment;
pub mod diff;
pub mod error;
pub mod kernel_abi;
pub mod matcher;
pub mod model;
pub mod tcb_manifest;
pub mod validate;

pub use attestation::{
    external_attestation_digest, load_external_attestation, parse_external_attestation_json,
    parse_external_attestation_toml, validate_external_attestation, verify_attestation_against_elf,
    AttestedAbiSymbol, ElfAttestationVerification, ExternalAttestationValidationSummary,
    ExternalProofAttestation, ProverSystem, EXTERNAL_ATTESTATION_KIND,
    EXTERNAL_ATTESTATION_SCHEMA_VERSION, SUPPORTED_PROVER_SYSTEMS,
};
pub use audit::{build_compliant_template, evaluate_report, EvaluationReport};
pub use diff::{diff_registries, DiffReport};
pub use error::{BoundaryError, PolicyViolation};
pub use matcher::{
    fnmatchcase, match_target_boundaries, normalize_target_source_path, strip_template_args,
    BoundaryMatcher,
};
pub use model::{
    BoundaryClass, BoundaryEntry, BoundaryRegistry, CategoryDef, ProgressPolicy, RegistryScope,
    RequiredAssumption, SourceDescriptor, VerdictVocabulary, ALLOWED_BOUNDARY_VERDICTS,
    ALL_VERDICTS, ANNOTATION_READINESS_STATUSES, ASSUMPTION_CATEGORIES, BOUNDARY_CLASSES,
    BOUNDARY_KINDS, NATIVE_CATEGORIES, NATIVE_REGISTRY_KIND, REGISTRY_SCHEMA_VERSION,
    REQUIRED_SEASTAR_ISSUES, SEASTAR_CANONICAL_CATEGORIES, SEASTAR_REGISTRY_KIND, SOURCE_SCOPES,
};
pub use tcb_manifest::{
    generate_tcb_manifest, validate_tcb_manifest, verify_tcb_manifest_fingerprint,
    AuditedTcbManifest, BinaryArtifactKind, ComposedVerifiedTcbEntry, ExternalAttestedTcbEntry,
    PinnedTcbEntry, TcbAuditOptions, TcbManifestCounts, TCB_MANIFEST_KIND,
    TCB_MANIFEST_SCHEMA_VERSION,
};
pub use validate::{
    load_registry, parse_registry_toml, registry_digest, registry_to_toml_string,
    validate_registry, ValidationSummary,
};
