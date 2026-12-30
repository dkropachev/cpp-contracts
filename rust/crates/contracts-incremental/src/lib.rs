//! Native Rust content-addressed incremental cache, conservative cross-header
//! and intra-header widening, two-phase replay bundles, and telemetry budgets (`#296`).

pub mod budgets;
pub mod bundle;
pub mod cache;
pub mod error;
pub mod obligations;
mod projection;
pub mod runner;
pub mod snapshot;
pub mod widening;

pub use contracts_verify;

pub use budgets::{
    evaluate_budgets, evaluate_incremental_only_budget, peak_rss_kib, BudgetCheckItem,
    BudgetEvaluation, BudgetSummary, BudgetThresholds, PhaseTelemetry, BUDGET_REPORT_KIND,
    BUDGET_SCHEMA_VERSION,
};
pub use bundle::{
    compare_clean_and_incremental, export_replay_bundle, export_replay_bundle_from_run,
    export_replay_bundle_from_run_with_options, inspect_replay_bundle, load_replay_bundle,
    replay_bundle, replay_bundle_with_manifest, validate_compositional_bundle,
    verify_incremental_equivalence, BundleInspection, BundleManifest, BundledFileRecord,
    BundledFileRole, BundledProfileConfig, BundledTargetVerdict, CompositionalExportOptions,
    CompositionalImportOptions, EquivalenceMismatch, EquivalenceReport,
    IncrementalEquivalenceReport, ReplayOptions, ReplayReport, ToolchainIdentity,
    BUNDLE_MANIFEST_FILENAME, INCREMENTAL_EQUIVALENCE_REPORT_KIND, REPLAY_BUNDLE_KIND,
    REPLAY_BUNDLE_SCHEMA_VERSION,
};
pub use contracts_schema::{
    abi_signatures_compatible, canonicalize_abi_signature, inspect_library_artifact_bytes,
    DependencyImportReceipt, ExportedAbiSymbol, ImportedAbiSymbol, PinnedLibraryArtifact,
    VerifiedDependencySpec, VerifiedLibraryReceipt, DEPENDENCY_IMPORT_RECEIPT_KIND,
    DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION,
};
pub use cache::{
    parse_proof_input_key_hex, validate_required_check_receipts, validate_strategy, CacheEntry,
    CacheKeyInputs, CacheStore, CheckReceipt, PreparedCacheKey, ProofScope, CACHE_SCHEMA_VERSION,
    PROOF_INPUT_KEY_PREFIX, VALID_STRATEGIES,
};
pub use error::IncrementalError;
pub use runner::{
    build_verification_target_from_closure, contracts_verify_source_check,
    default_source_contract_check, run_and_verify_incremental_equivalence, run_incremental_pass,
    run_incremental_pass_parallel, run_incremental_pass_parallel_with_preflight,
    run_source_contracts_ci, run_targets_incremental_parallel,
    target_check_output_from_verdict, verify_equivalence_with_contracts_verify,
    verify_targets_with_contracts_verify, verify_with_contracts_verify,
    verify_with_contracts_verify_custom, DirectTargetPassConfig, IncrementalPassConfig,
    IncrementalPassResult, TargetCheckOutput, TargetLanguage, DEFAULT_PROGRESS_PREMISES,
};
pub use widening::{
    compute_profile_dependencies, compute_profile_dependencies_from_pinned,
    parse_and_pin_selected_sources, parse_and_pin_selected_sources_with_overlay,
    select_affected_by_changed_files, select_affected_targets, DependencyEdge, ParsedSourceUnit,
    ProfileDependencyGraph, TargetDependencyClosure,
};
