//! Foundational fail-closed schemas, safe filesystem primitives, canonical JSON,
//! `contracts.toml` configuration, stage-separated status types, and run sealing
//! for the native Rust `contracts` CLI.

pub mod canonical;
pub mod compositional;
pub mod config;
pub mod error;
pub mod exit_code;
pub mod fs_safe;
pub mod reports;
pub mod runs;
pub mod status;

pub use canonical::{
    canonical_json_sha256, canonicalize_json_value, is_valid_sha256_hex, to_canonical_json_string,
    to_pretty_canonical_json_string,
};
pub use compositional::{
    abi_signatures_compatible, canonicalize_abi_signature, inspect_library_artifact_bytes,
    DependencyImportReceipt, ExportedAbiSymbol, ImportedAbiSymbol, PinnedLibraryArtifact,
    VerifiedDependencySpec, VerifiedLibraryReceipt, DEPENDENCY_IMPORT_RECEIPT_KIND,
    DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION,
};
pub use config::{
    discover_config, is_safe_container_image, load_config, parse_config_str, BoundariesConfig,
    BudgetsConfig, ContractsConfig, DeriveProbeConfig, ExecConfig, ExecPilotConfig,
    FeatureEquivalenceMode, FeatureStrategy, FeaturesConfig, LintsConfig, ProcMacrosConfig,
    ProfileConfig, ProgressConfig, ProgressDefaultsConfig, ProjectConfig, ProjectLanguage, ToolchainConfig,
    UsageConfig, ALL_PROGRESS_PREMISES, CONFIG_FILENAME, CONFIG_SCHEMA_VERSION,
    TIER1_ASYNC_DEFAULT_PREMISES,
};
pub use error::SchemaError;
pub use exit_code::ExitCode;
pub use fs_safe::{
    atomic_write_bytes, atomic_write_json, atomic_write_text, is_normalized_relpath,
    open_regular_no_symlink, read_regular_bytes, read_regular_to_string, reject_symlink_ancestors,
    sha256_bytes, sha256_file, strict_contained_path,
};
pub use reports::{
    combine_reports, downgrade_outcome, outcome_rank, validate_report_value, CombinedReport,
    ReportEnvelope, ReportKind, ReportProvenance, COMBINED_REPORT_KIND, REPORT_LIMITS,
    REPORT_SCHEMA_VERSION,
};
pub use runs::{
    compute_terminal_seal, load_run_manifest, validate_run_seal, validate_run_seal_with_bytes,
    RunArtifactBytes, RunManager, RunManifest, RunState, ValidatedRun, RUN_KIND,
    RUN_MANIFEST_FILENAME, RUN_SCHEMA_VERSION,
};
pub use status::{
    AnnotationStatus, BoundaryVerdict, ProgressRecord, ProofStatus, TheoremStrength,
};
pub mod expectations;
