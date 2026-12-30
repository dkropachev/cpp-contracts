//! Error types for the native Rust frontend (`contracts-frontend-rust`).

use contracts_ir::IrError;
use contracts_schema::SchemaError;
use std::path::PathBuf;
use thiserror::Error;

/// Fail-closed error variants for Rust frontend extraction, feature partitioning,
/// and shared verification IR validation.
#[derive(Debug, Error)]
pub enum RustFrontendError {
    #[error(transparent)]
    Schema(#[from] SchemaError),

    #[error(transparent)]
    Ir(#[from] IrError),

    #[error("shared IR validation error: {0}")]
    SharedIr(String),

    #[error("pinned rustc_driver error: {0}")]
    Driver(String),

    #[error("rustc_driver binary `{path}` SHA-256 mismatch: expected {expected}, actual {actual}")]
    DriverDigestMismatch {
        path: PathBuf,
        expected: String,
        actual: String,
    },

    #[error("feature space or partition error: {0}")]
    Feature(String),

    #[error("equivalence justification failed closed: {0}")]
    EquivalenceViolation(String),

    #[error("Rust contract expression error: {0}")]
    Contract(String),

    #[error("workspace coverage inventory error: {0}")]
    Coverage(String),

    #[error("local call composition / cursor lowering error: {0}")]
    Composition(String),

    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("JSON parse/serialize error: {0}")]
    Json(#[from] serde_json::Error),
}
