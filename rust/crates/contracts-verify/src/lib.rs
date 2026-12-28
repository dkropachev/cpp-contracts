//! Native Rust source verification engines (`verification/*`, `lifetime/*`,
//! `asynchronous/*`, `preservation/*`), boundary-aware `ProofStatus`
//! classification (`#219`), strict safety/progress separation, deterministic
//! evidence receipts, and systematic negative-control mutation runner.

pub mod classify;
pub mod emitter;
pub mod engine;
pub mod error;
pub mod evidence;
pub mod model;
pub mod mutate;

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
    TargetVerdict, VerificationDomain, VerificationTarget,
};
pub use mutate::{
    MutationCaseResult, MutationKind, MutationOutcome, MutationReport, MutationSuite, Mutator,
    ALLOWED_MUTATION_SUITES,
};
