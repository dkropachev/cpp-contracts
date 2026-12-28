//! Native Rust content-addressed incremental cache, conservative cross-header
//! and intra-header widening, two-phase replay bundles, and telemetry budgets (`#296`).

pub mod budgets;
pub mod bundle;
pub mod cache;
pub mod error;
pub mod runner;
pub mod widening;

pub use budgets::{
    evaluate_budgets, evaluate_incremental_only_budget, peak_rss_kib, BudgetCheckItem,
    BudgetEvaluation, BudgetSummary, BudgetThresholds, PhaseTelemetry, BUDGET_REPORT_KIND,
    BUDGET_SCHEMA_VERSION,
};
pub use bundle::{
    compare_clean_and_incremental, export_replay_bundle, export_replay_bundle_from_run,
    inspect_replay_bundle, load_replay_bundle, replay_bundle, BundleInspection, BundleManifest,
    BundledFileRecord, BundledFileRole, BundledProfileConfig, BundledTargetVerdict,
    EquivalenceMismatch, EquivalenceReport, ReplayOptions, ReplayReport, ToolchainIdentity,
    BUNDLE_MANIFEST_FILENAME, REPLAY_BUNDLE_KIND, REPLAY_BUNDLE_SCHEMA_VERSION,
};
pub use cache::{
    parse_proof_input_key_hex, validate_required_check_receipts, validate_strategy, CacheEntry,
    CacheKeyInputs, CacheStore, CheckReceipt, ProofScope, CACHE_SCHEMA_VERSION,
    PROOF_INPUT_KEY_PREFIX, VALID_STRATEGIES,
};
pub use error::IncrementalError;
pub use runner::{
    default_source_contract_check, run_incremental_pass, IncrementalPassConfig,
    IncrementalPassResult, TargetCheckOutput, DEFAULT_PROGRESS_PREMISES,
};
pub use widening::{
    compute_profile_dependencies, compute_profile_dependencies_from_pinned,
    parse_and_pin_selected_sources, select_affected_by_changed_files, select_affected_targets,
    DependencyEdge, ParsedSourceUnit, ProfileDependencyGraph, TargetDependencyClosure,
};
