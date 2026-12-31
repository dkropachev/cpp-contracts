//! Native Rust frontend (`contracts-frontend-rust`):
//! - `driver`: pinned `cpp-contracts-rustc-driver` orchestrator, sysroot verification, directory coverage receipts, native identity & strict MIR/contract parser
//! - `contracts_expr`: full Rust contract expression parser & compiler-type checker (`fits`, casts, arithmetic/bitwise/shift, `old`, `result`, struct/tuple/field projections)
//! - `coverage`: locked dev+release workspace coverage inventory, `DependencyGraph` (MIR defs + mono instances + `.rlib` linkage), `internal_call_sites`, scalar inventory projection & `validate_coverage`
//! - `composition`: pure local helper call expansion (`expand_local_calls`) with cycle/depth limits & `cursor_split` lowering
//! - `features`: `#185` Cargo feature combination enumerator, live `--unit-graph` probing (`probe_features`, `resolve_units`), `check_artifacts`, axis partitioner, and `EquivalenceJustification`
//! - `shared_ir`: unified cross-language verification IR schema v1 (`SharedVerificationUnit`)

pub mod composition;
pub mod contracts_expr;
pub mod coverage;
pub mod driver;
pub mod error;
pub mod features;
pub mod interference;
pub mod shared_ir;

pub use composition::{
    expand_local_calls, expand_single_caller, lower_cursor_raw_function, lower_cursor_split,
    CompositionConfig, CompositionDependency, CompositionUnit, CursorBranchSpec, CursorSplitSpec,
    ExpandedCallRecord, LoweredCursorSplit, DEFAULT_EXPANSION_NODE_BUDGET,
    DEFAULT_MAX_INLINE_DEPTH,
};
pub use contracts_expr::{
    decode_contract_metadata, parse_rust_contract_expr, typecheck_rust_contract, ContractBinaryOp,
    ContractCastKind, ContractDomain, ContractExpr, ContractPhase, ContractType, ContractTypeEnv,
    ContractUnaryOp, DecodedContractMetadata, IntLiteralValue, TypedRustContract,
};
pub use coverage::{
    internal_call_sites, inventory_workspace_coverage, parse_rlib_members,
    project_scalar_inventory, summarize_profile, validate_coverage, workspace_archive_digest,
    BodySupport, CoverageDefinition, CoverageExpansion, CoverageInstance, CoverageInvocation,
    CoveragePackageTarget, CoverageReexport, CoverageUseEdge, DependencyGraph, InternalCallSite,
    ProfileCoverage, ProfileCoverageSummary, RlibArchiveIndex, ScalarInventory,
    ScalarInventoryCounts, ScalarInventoryRow, UnitCoverageCounts, WorkspaceCoverageConfig,
    WorkspaceCoverageReport, COVERAGE_KIND, COVERAGE_SCHEMA_VERSION,
};
pub use driver::{
    build_driver_plan, encode_cargo_rustflags, ensure_driver_built, execute_coverage_plan,
    execute_driver_plan, generate_random_nonce, native_frontend_identity, parse_driver_output, rust_definition_id,
    read_coverage_directory, verify_driver_toolchain_match, verify_toolchain, ContractMetadata,
    CoveragePlanExecution, CoverageReceiptFile, Dependency, DriverConfig, DriverInvocationPlan, DriverMode,
    ExcludedDeriveSpec, FrontendIdentity, Parameter, PinnedDriver, ProgressClauseSpec,
    CompilerItem, RawDriverExtraction, RawRustFunction, RustDefinition, RustExtractionReport, RustInventoryArtifact,
    RustTargetKind, ToolchainInfo, Translation, UnsafeBoundarySpec, PINNED_NIGHTLY,
    RUST_FRONTEND_VERSION,
};
pub use error::RustFrontendError;
pub use features::{
    build_equivalence_justification, check_artifacts, enumerate_feature_aliases,
    enumerate_requests, feature_probe, library_command, normalize_package_id, normalize_path,
    partition_feature_space, probe_features, project_unit_graph, resolve_units,
    validate_equivalence_justification, validate_unit_graph_indices, CargoArtifactRecord,
    CargoUnit, CargoUnitDependency, CargoUnitGraph, CargoUnitProfile, CargoUnitTarget,
    EquivalenceClass, EquivalenceJustification, FeatureMemberEvidence, FeaturePartition,
    FeatureRequest, FeatureSpace, PackageFeatureSpec, PartitionBucket, EQUIVALENCE_KIND,
    EQUIVALENCE_SCHEMA_VERSION,
};
pub use interference::{
    analyze_crate_cfg_support, build_feature_interference_matrix, compare_profile_mir_invariance,
    extract_consumer_features_from_manifest, normalize_rustc_svh_tokens, plan_feature_builds,
    scan_rust_file_cfgs, shrink_verification_for_usage, BaselineDependencyMutation, CfgGuardSite,
    CfgPredicate, CrateCfgSupport, CrateMirInvariance, FeatureBuildPlan,
    FeatureInterferenceMatrix, InterferenceComponent, InterferenceEdge, InterferenceReason,
    PlannedFeatureBuild, ProfileMirInvarianceReport, UsageVerificationSlice, BUILD_PLAN_KIND,
    FIM_KIND, FIM_SCHEMA_VERSION, USAGE_SLICE_KIND,
};
pub use shared_ir::{
    ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, SharedContract, SharedExpr,
    SharedLanguage, SharedParameter, SharedType, SharedVerificationUnit, SourceLocation,
    SourceSpan, SHARED_IR_SCHEMA_VERSION, SHARED_IR_SEMANTICS,
};
