//! Generic, repository-agnostic native Rust C++ formal verification crate (`contracts-cpp`).
//!
//! All target-repository-specific `.antt` models, C++ pilot harnesses, fixtures,
//! Tier 2 protocol models (`contracts/protocols.toml`), profile flags, header
//! probe rules, subsystem mappings, core semantic areas, and executable pilot
//! specs are loaded dynamically from the target repository's `contracts.toml`
//! and `contracts/cpp-project.toml`.

const CLANG_SHA256: &str = "66ccf02b3e12df8800fde29bdc7990b898ac8279b29ad8c4b4da0d4477fd58a3";
const ANTT_SHA256: &str = "bf77df32ea4973bac416973b07b16747d2165f6d7b38dcd8ae92cf143e071a2e";
const ANTT_CORE_SHA256: &str = "6db1113308bc074a14faa4c76b09117190e138f28c86223f8a1f6a72a5c7c891";

pub mod align;
mod callbacks;
pub mod cli;
pub mod coverage;
mod decisions;
mod deleted;
pub mod dependencies;
mod dispatch;
pub mod error;
mod exits;
pub mod gate;
pub mod generated;
pub mod harnesses;
pub mod library;
pub mod matrix;
mod members;
mod obligations;
pub mod pilot;
mod probes;
mod production;
pub mod project;
pub mod protocol_progress;
mod scoped;
mod sources;
mod subsystems;
pub mod suite;
pub mod verify;

pub use coverage::{
    audit_cpp_coverage_policy, audit_cpp_coverage_policy_with_overlay,
    check_cpp_coverage_against_baseline, combine_cpp_profile_matrix,
    cpp_known_unlisted_header_set, cpp_scope_filter, cpp_scope_filter_with_overlay,
    CppCoveragePolicyReport, UnlistedHeaderSidecarStatus,
};
pub use dependencies::{ComposedDependencySet, ComposedExternResolution};
pub use contracts_schema::VerifiedDependencySpec;
pub use error::CppError;
pub use harnesses::{
    read_core_fixture, stage_all_harnesses, stage_core_suite_fixtures, stage_harness,
    verify_project_harnesses_and_fixtures, ProjectAssetCategory, StagedCppAssets,
};
pub use library::{
    load_project_manifest, load_project_model, project_manifest_sha256, stage_project_models,
    verify_project_manifest, LoadedProjectModel, ProjectModelKind, ProjectModelManifest,
    ProjectModelManifestEntry, StagedProjectModels, VerifiedProjectManifest,
    CPP_ANTT_MANIFEST_KIND, CPP_ANTT_MANIFEST_SCHEMA_VERSION,
};
pub use matrix::{
    run_cpp_executable_matrix, CppExecutableMatrixResult, CppMatrixPilotSummary,
};
pub use pilot::{
    assert_pilot_receipt_honesty, build_cpp_pilot_config, prepare_cpp_pilot_workspace,
    run_cpp_pilot, verify_cpp_pilot_receipt, verify_pilot_source_anchors, PilotAnchorReport,
    PreparedPilotWorkspace, CppPilotRunResult, VerifiedPilotAnchor,
};
pub use project::{
    AreaSidecarSpec, CoreAreaSpec, CppProjectConfig, GeneratedSourceSpec, PilotMethodAnchor,
    PilotSpec, RetainedAnchorSpec, CPP_PROJECT_MANIFEST_RELPATH, DEFAULT_CODEGEN_REPRESENTATION,
    DEFAULT_COMPILER_BOUNDARY_ID,
};
pub use generated::{
    build_generated_cache_key, load_and_lint_generated_sidecars, replay_profile_report,
    resolve_generated_sources, run_generated_verification, GeneratedVerificationReport,
    ResolvedGeneratedSource,
};
pub use subsystems::{CoverageBySubsystem, SubsystemCoverage};
pub use suite::{
    assess_cpp_async_target, build_cpp_core_suite_spec, check_cpp_suite_reusability,
    inspect_cpp_core_suite, resolve_cpp_core_area, run_cpp_core_suite, CoreAnchorRecord,
    CoreAreaAlignmentRecord, CoreSidecarRecord, CppCoreSuiteAlignmentReport,
};
pub use verify::{
    classify_cpp_source_domain, run_cpp_full_verification, CppFullVerificationReport,
    CppVerifyOptions, VerifiedDomainReceiptSummary, CPP_VERIFIED_DOMAINS,
};
