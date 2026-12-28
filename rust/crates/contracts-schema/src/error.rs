//! Error types for `contracts-schema`.

use std::path::PathBuf;
use thiserror::Error;

/// Fail-closed error returned by `contracts-schema` operations.
#[derive(Debug, Error)]
pub enum SchemaError {
    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("symlink rejected at `{path}`")]
    SymlinkRejected { path: PathBuf },

    #[error("path traversal or escape rejected (`{path}`): {reason}")]
    PathTraversal { path: String, reason: String },

    #[error("path `{path}` is not a regular file")]
    NotRegularFile { path: PathBuf },

    #[error("contracts.toml not found searching upward from `{start_dir}`")]
    ConfigNotFound { start_dir: PathBuf },

    #[error("failed to parse contracts.toml: {0}")]
    ConfigParse(#[from] toml::de::Error),

    #[error("invalid contracts.toml configuration: {0}")]
    ConfigValidation(String),

    #[error("JSON serialization or parsing error: {0}")]
    Json(#[from] serde_json::Error),

    #[error("invalid run directory or manifest: {0}")]
    InvalidRun(String),

    #[error("run integrity/seal verification failed: {0}")]
    RunSealMismatch(String),

    #[error("validation error: {0}")]
    Validation(String),
}
