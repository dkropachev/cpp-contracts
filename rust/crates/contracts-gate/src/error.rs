//! Fail-closed error types for `contracts-gate`.

use contracts_boundaries::BoundaryError;
use contracts_incremental::IncrementalError;
use contracts_schema::SchemaError;
use contracts_sidecar::SidecarError;
use std::path::PathBuf;
use thiserror::Error;

/// Invalid inputs and tool errors use CLI exit 2. Failed proof obligations use exit 1.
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

    #[error("Rust dependency proofs failed for receipts {0:?}")]
    FailedRustDependencyProofs(Vec<String>),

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
