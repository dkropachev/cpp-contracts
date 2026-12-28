//! Structured fail-closed errors for `contracts-exec`.

use std::path::PathBuf;
use thiserror::Error;

/// Unified error type across all M2 executable assurance subsystems.
#[derive(Debug, Error)]
pub enum ExecError {
    #[error("schema error: {0}")]
    Schema(#[from] contracts_schema::SchemaError),

    #[error("AnTT dual-kernel error: {0}")]
    AnTT(#[from] contracts_antt::AnTTError),

    #[error("boundary policy error: {0}")]
    Boundaries(#[from] contracts_boundaries::BoundaryError),

    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("JSON serialization/deserialization error: {0}")]
    Json(#[from] serde_json::Error),

    #[error("library manifest integrity error: {0}")]
    Library(String),

    #[error("compiler/artifact extraction error: {0}")]
    Extraction(String),

    #[error("LLVM DataLayout error: {0}")]
    DataLayout(String),

    #[error("LLVM IR parse error: {0}")]
    LlvmParse(String),

    #[error("unsupported LLVM IR construct: {0}")]
    SymbolicUnsupported(String),

    #[error("LLVM IR semantic/UB violation: {0}")]
    SymbolicViolation(String),

    #[error("ELF64 object/executable error: {0}")]
    Elf(String),

    #[error("x86-64 machine-code decode error at offset 0x{offset:x}: {message}")]
    Decode {
        offset: usize,
        message: String,
        required_feature: Option<String>,
    },

    #[error("unsupported x86-64 construct: {0}")]
    X86Unsupported(String),

    #[error("x86-64 ABI/refinement violation: {0}")]
    X86Violation(String),

    #[error("concurrency lowering error: {0}")]
    Concurrency(String),

    #[error("pilot execution/invalidation error: {0}")]
    Pilot(String),

    #[error("executable coverage matrix error: {0}")]
    Matrix(String),

    #[error("Rust M2 LLVM/machine verification error: {0}")]
    RustM2(String),

    #[error("Rust archive/linkage/ABI boundary error: {0}")]
    Linkage(String),

    #[error("Rust event machine/memory/path verification error: {0}")]
    Events(String),

    #[error("codegen certificate validation error: {0}")]
    Certificate(String),

    #[error("receipt integrity/tampering error: {0}")]
    ReceiptIntegrity(String),
}
