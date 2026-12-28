//! Fail-closed error types for `contracts-sidecar`.

use contracts_boundaries::BoundaryError;
use contracts_schema::SchemaError;
use thiserror::Error;

/// Unified error type for sidecar parsing, scanning, hygiene linting,
/// scaffolding, and transitive `#include` closure resolution.
#[derive(Debug, Error)]
pub enum SidecarError {
    #[error(transparent)]
    Schema(#[from] SchemaError),

    #[error(transparent)]
    Boundary(#[from] BoundaryError),

    #[error("{file}:{line}: {message}")]
    Parse {
        file: String,
        line: usize,
        message: String,
    },

    #[error("integrity error for `{path}`: {message}")]
    Integrity { path: String, message: String },

    #[error("structural preservation violated: {message}")]
    Preservation { message: String },

    #[error("invalid inventory: {message}")]
    Inventory { message: String },

    #[error("scaffold error for `{path}`: {message}")]
    Scaffold { path: String, message: String },

    #[error("expression error{}: {message}", column.map(|c| format!(" at column {c}")).unwrap_or_default())]
    Expression {
        message: String,
        column: Option<usize>,
    },

    #[error("source type error: {message}")]
    Source { message: String },
}

impl SidecarError {
    /// Returns `true` when the error represents a filesystem/symlink/I/O/integrity
    /// failure (exit code 2) rather than a sidecar syntax/policy failure (exit code 1).
    pub fn is_integrity_error(&self) -> bool {
        matches!(
            self,
            Self::Schema(_) | Self::Integrity { .. } | Self::Inventory { .. } | Self::Scaffold { .. }
        )
    }
}
