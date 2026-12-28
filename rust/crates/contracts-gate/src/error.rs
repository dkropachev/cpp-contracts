//! Fail-closed error types for `contracts-gate` (mapped to ExitCode::ToolOrIntegrityError = 2).

use contracts_boundaries::BoundaryError;
use contracts_incremental::IncrementalError;
use contracts_schema::SchemaError;
use contracts_sidecar::SidecarError;
use std::path::PathBuf;
use thiserror::Error;

/// Tool, integrity, symlink, tamper, or configuration error (CLI exit 2).
#[derive(Debug, Error)]
pub enum GateError {
    #[error(transparent)]
    Schema(#[from] SchemaError),

    #[error(transparent)]
    Sidecar(#[from] SidecarError),

    #[error(transparent)]
    Boundary(#[from] BoundaryError),

    #[error(transparent)]
    Incremental(#[from] IncrementalError),

    #[error("integrity error: {0}")]
    Integrity(String),

    #[error("invalid input: {0}")]
    InvalidInput(String),

    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("JSON error: {0}")]
    Json(#[from] serde_json::Error),
}
