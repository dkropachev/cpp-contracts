//! Error types for `contracts-verify`.

use thiserror::Error;

/// Fail-closed error vocabulary for source verification and mutation suites.
#[derive(Debug, Error)]
pub enum VerifyError {
    #[error("verification integrity violation: {0}")]
    IntegrityViolation(String),

    #[error("internal dependency `{dependency}` cannot be treated as an unchecked axiom")]
    InternalAxiomForbidden { dependency: String },

    #[error("safety proofs NEVER discharge progress (`progress.discharged_by_safety` must be false)")]
    SafetyCannotDischargeProgress,

    #[error("#219 boundary promotion forbidden: target `{target}` has {count} active external/opaque boundary(ies) and cannot be unconditionally `proved` (max `conditional`)")]
    BoundaryPromotionForbidden { target: String, count: usize },

    #[error("annotation readiness conflation forbidden: target `{target}` has annotation_status=pending and cannot be `{status}`")]
    PendingAnnotationPromotion { target: String, status: String },

    #[error("async progress separation error: {0}")]
    ProgressSeparation(String),

    #[error("unsupported verification construct in target `{target}`: {reason}")]
    Unsupported { target: String, reason: String },

    #[error("unknown verification suite or domain `{0}`")]
    UnknownSuite(String),

    #[error("shared scalar verification error: {0}")]
    SharedScalar(String),

    #[error("temporal / finite verification error: {0}")]
    Temporal(String),

    #[error("suite validation or provenance error: {0}")]
    Suite(String),

    #[error("C++ engine verification error: {0}")]
    CppEngine(String),

    #[error("Rust MIR verification error: {0}")]
    RustMir(String),

    #[error("AnTT error: {0}")]
    AnTT(#[from] contracts_antt::AnTTError),

    #[error("boundary registry error: {0}")]
    Boundary(#[from] contracts_boundaries::BoundaryError),

    #[error("C++ frontend error: {0}")]
    FrontendCpp(#[from] contracts_frontend_cpp::CppFrontendError),

    #[error("shared IR error: {0}")]
    Ir(#[from] contracts_ir::IrError),

    #[error("Rust frontend error: {0}")]
    FrontendRust(#[from] contracts_frontend_rust::RustFrontendError),

    #[error("sidecar error: {0}")]
    Sidecar(#[from] contracts_sidecar::SidecarError),

    #[error("schema/filesystem error: {0}")]
    Schema(#[from] contracts_schema::SchemaError),

    #[error("JSON error: {0}")]
    Json(#[from] serde_json::Error),

    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
}
