//! Native Rust source verification engines (`verification/*`, `lifetime/*`,
//! `asynchronous/*`, `preservation/*`), real C++/Rust shared scalar dual-kernel
//! bridge, finite/temporal/trace model checking, Rust MIR passes, C++ lifetime/
//! async/preservation engines, declarative suites with 6-axis invalidation,
//! boundary-aware `ProofStatus` classification (`#219`), strict safety/progress
//! separation, deterministic evidence receipts, and negative-control mutation runner.

pub mod classify;
pub mod closure;
pub mod cpp_engines;
pub mod cpp_exits;
pub mod cpp_fsm;
pub mod cpp_functional;
pub mod cpp_progress;
pub mod cpp_stdlib;
pub mod callback;
pub mod decision;
pub mod emitter;
pub mod engine;
pub mod error;
pub mod evidence;
pub mod getter_backend;
pub mod kernel_abi;
pub mod projection;
pub mod members;
pub mod model;
pub mod mutate;
pub mod ownership;
pub mod protocol;
pub mod rust_mir;
pub mod shared_scalar;
pub mod stateful;
pub mod suite;
pub mod temporal;
pub mod vc;

pub use classify::{
    aggregate_proof_status, attach_registry_boundaries, build_async_progress_report,
    build_progress_record, classify_with_boundaries, validate_async_progress_report,
    validate_target_preflight, validate_target_verdict,
};
pub use emitter::emit_antt_project;
pub use engine::{
    builtin_suite_targets, canonical_async_premises, canonical_domain_target, AnTTExecutor,
    VerificationEngine,
};
pub use error::VerifyError;
pub use evidence::{
    VerificationReceipt, VERIFICATION_RECEIPT_KIND, VERIFICATION_RECEIPT_SCHEMA_VERSION,
};
pub use model::{
    ActiveBoundary, AsyncProgressReport, AsyncProgressSpec, DomainFamily, InternalDependency,
    ObligationSpec, PremiseCategory, ProgressObligationKind, ScalarExpr, SchedulingPremise,
    TargetVerdict, UnwindHop, UnwindPath, UnwindReason, VerificationDomain, VerificationTarget,
};
pub use mutate::{
    MutationCaseResult, MutationKind, MutationOutcome, MutationReport, MutationSuite, Mutator,
    ALLOWED_MUTATION_SUITES,
};
pub use rust_mir::{
    verify_rust_extraction_report, verify_rust_extraction_report_with_cache, RustMirCacheStats,
    RustMirProofCache,
};
pub use stateful::{
    try_verify_builder_field_postcondition, try_verify_stateful_rust_function,
    verify_cpp_member_opaque_frame, verify_opaque_sibling_field_frame, OpaqueFieldFrameResult,
    OpaqueSiblingFieldSpec,
};
pub use shared_scalar::{
    emit_rattle_module, emit_shared_expr_to_rattle, evaluate_contract_clause, evaluate_shared_expr,
    extract_cpp_ir_counterexample, find_scalar_counterexample, generate_shared_scalar_artifacts,
    serialize_shared_expr_to_antt, target_from_shared_unit, translate_contract_clause_to_antt,
    validate_shared_scalar_unit, verify_shared_unit_fresh, ScalarCounterexample,
    SharedScalarArtifacts, SharedVerificationVerdict,
};
pub use suite::{
    assert_no_stale_reuse, compute_invalidated_cases, validate_core_seastar_suite, AreaCoverage,
    Case, CaseExpectedOutcome, CaseProvenance, InvalidationAxis, InvalidationDiff,
    RustWorkspaceSuitePlan, Suite, SuiteCaseResult, SuiteLanguage, SuiteRunReport, SuiteRunner,
    CORE_SEASTAR_AREAS,
};
pub use temporal::{
    check_fair_leads_to, check_fair_leads_to_with_omissions, check_invariant,
    enforce_non_promotion_guard, premise_temporal_formula, verify_trace_certificate,
    FairLeadsToReport, FairnessPremise, FiniteModel, InvariantOutcome, LassoWitness,
    MultiProfileOrchestrator, MultiProfileReport, OmissionWitnessReport, ProfileVerificationSpec,
    StateId, TraceCertificate, Transition,
};
pub use vc::{
    build_batched_vc_antt_project, build_contract_env_from_cfg, build_vc_antt_project,
    classify_safety_vc, generate_vcs, parse_sidecar_contract_for_cfg, solve_vc,
    verify_cfg_function, verify_cfg_function_with_antt, AnTTDischargeTier, ConcreteCounterexample,
    ConcreteModel, ConcreteValue, FunctionVcReport, ImplicitSafetyCategory, ImplicitSafetyOptions,
    ProofCertificate, ProofStrategy, SolverOptions, UnsupportedVcDiagnostic, VcAnTTProject, VcExpr,
    VcGenOptions, VcGenerationResult, VcKind, VcOutcome, VcResult, VcType, VcVerifyOptions,
    VerificationCondition,
};
pub mod expectations;
