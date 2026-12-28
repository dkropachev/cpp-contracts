//! Fail-closed error types for `contracts-incremental`.

use contracts_boundaries::BoundaryError;
use contracts_schema::SchemaError;
use contracts_sidecar::SidecarError;
use contracts_verify::VerifyError;
use std::path::PathBuf;
use thiserror::Error;

/// Fail-closed error returned by incremental cache, widening, replay, and budget engines.
#[derive(Debug, Error)]
pub enum IncrementalError {
    #[error(transparent)]
    Schema(#[from] SchemaError),

    #[error(transparent)]
    Sidecar(#[from] SidecarError),

    #[error(transparent)]
    Boundary(#[from] BoundaryError),

    #[error(transparent)]
    Verify(#[from] VerifyError),

    #[error("integrity error: {0}")]
    Integrity(String),

    #[error("validation error: {0}")]
    Validation(String),

    #[error("replay error: {0}")]
    Replay(String),

    #[error("budget violation: {0}")]
    BudgetViolation(String),

    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("JSON serialization/deserialization error: {0}")]
    Json(#[from] serde_json::Error),
}
