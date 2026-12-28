//! Error types for the native Rust C++ frontend (`contracts-frontend-cpp`).

use contracts_frontend_rust::RustFrontendError;
use contracts_schema::SchemaError;
use std::path::PathBuf;
use thiserror::Error;

/// Fail-closed errors for C++ compile database loading, dynamic `libclang` FFI,
/// durable multi-profile storage, sealed `AnnotationSession`, and `#191` IR models.
#[derive(Debug, Error)]
pub enum CppFrontendError {
    #[error(transparent)]
    Schema(#[from] SchemaError),

    #[error(transparent)]
    SharedIr(#[from] RustFrontendError),

    #[error("compile_commands.json error: {0}")]
    CompileDatabase(String),

    #[error("libclang unavailable: {0}")]
    LibClangUnavailable(String),

    #[error("libclang symbol `{symbol}` missing: {reason}")]
    LibClangSymbol { symbol: String, reason: String },

    #[error("libclang parse error for `{file}` (code {code}): {message}")]
    LibClangParse {
        file: PathBuf,
        code: i32,
        message: String,
    },

    #[error("extraction error: {0}")]
    Extraction(String),

    #[error("durable inventory integrity error: {0}")]
    Durable(String),

    #[error("annotation session error: {0}")]
    Session(String),

    #[error("C++ #191 lifetime/IR validation error: {0}")]
    Cpp191(String),

    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("JSON parse/serialize error: {0}")]
    Json(#[from] serde_json::Error),
}
