//! Cohesive C++ source-level verification engines:
//! - `lifetime`: C++ lifetime lowerer/reifier, borrowed/projected/automatic/heap
//!   ownership, `Cpp191Bundle` audit, and constructive `Lifetime.antt`/`Loops.antt`
//! - `asynchronous`: C++ coroutine frame lowering, 9-kind `ShardModel`, transitive
//!   dependency propagation, non-certifying trace supplements, and async entry assessment
//! - `preservation`: Independent Clang `-ast-dump=json` capture, `AstScalar`/`AstState`/
//!   `AstLoops` preservation checks, and sealed `PreservationSummary` receipts.

pub mod asynchronous;
pub mod lifetime;
pub mod preservation;

pub use asynchronous::{
    assess_async_entry, inspect_async_sidecar, lower_cpp_coroutine_frame,
    propagate_async_dependencies, AsyncDependencyNode, AsyncEntryAssessment, AsyncSidecarBinding,
    AsyncSidecarTarget, AsyncTraceSupplement, AwaitPhase, CppCoroutineAwait, CppCoroutineFramePlan,
    DependencyPropagationReport, MessageSlot, ResourceOwnership, ResourceState, ShardModel,
    ShardViolation, ShardViolationKind, SlotStatus, TraceObservation,
};
pub use lifetime::{
    analyze_cpp_lifetime, audit_cpp191_lifetime_bundle, check_cpp_ir_lifetime_execution,
    emit_lifetime_antt_project, emit_loop_antt_project, CppLifetimeReport, LifetimeEvent,
    LifetimeViolation, LifetimeViolationKind, OwnershipState, StorageKind, TrackedObject,
};
pub use preservation::{
    build_preservation_summary, capture_and_inspect_clang_ast, construct_coverage_matrix,
    emit_preservation_target, inspect_clang_ast_json, CategoryCoverage, ConstructCoverageMatrix,
    ObservedAstFunction, PreservationDomain, PreservationFunctionResult, PreservationSummary,
};
