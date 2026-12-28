//! Error types for `contracts-antt`.

use std::path::PathBuf;
use thiserror::Error;

use crate::auditor::AuditDiagnostic;

/// Fail-closed error vocabulary for AnTT constructive auditing, `.oantt` inspection,
/// library staging, and dual-kernel execution.
#[derive(Debug, Error)]
pub enum AnTTError {
    #[error("constructive subset audit failed with {} violation(s): {summary}", diagnostics.len())]
    ConstructiveAuditFailed {
        diagnostics: Vec<AuditDiagnostic>,
        summary: String,
    },

    #[error("constructive seplogic isolation error: {0}")]
    ConstructiveIsolation(String),

    #[error("invalid .oantt artifact `{path}`: {reason}")]
    InvalidOantt { path: PathBuf, reason: String },

    #[error(".oantt artifact `{path}` contains {count} axiom(s) (zero allowed)")]
    OanttHasAxioms { path: PathBuf, count: usize },

    #[error(".oantt artifact `{path}` contains {count} hole(s) (zero allowed)")]
    OanttHasHoles { path: PathBuf, count: usize },

    #[error(".oantt artifact `{path}` contains {count} refused declaration(s)")]
    OanttHasRefused { path: PathBuf, count: usize },

    #[error("forbidden AnTT CLI flag rejected: `{flag}`")]
    ForbiddenFlag { flag: String },

    #[error("packaged .antt library error: {0}")]
    LibraryError(String),

    #[error("antt check failed (exit {exit_code:?}): {reason}")]
    ElaborationFailed {
        exit_code: Option<i32>,
        reason: String,
        stdout: String,
        stderr: String,
    },

    #[error("antt-core dual-kernel check failed (exit {exit_code:?}): {reason}")]
    DualKernelFailed {
        exit_code: Option<i32>,
        reason: String,
        stdout: String,
        stderr: String,
    },

    #[error("AnTT receipt integrity check failed: {0}")]
    ReceiptIntegrity(String),

    #[error("AnTT toolchain error: {0}")]
    Toolchain(String),

    #[error("schema/filesystem error: {0}")]
    Schema(#[from] contracts_schema::SchemaError),

    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("JSON error: {0}")]
    Json(#[from] serde_json::Error),
}
