//! Error types for the language-neutral verification IR (`contracts-ir`).

use contracts_schema::SchemaError;
use thiserror::Error;

/// Fail-closed validation errors for the shared cross-language verification IR.
#[derive(Debug, Error)]
pub enum IrError {
    #[error(transparent)]
    Schema(#[from] SchemaError),

    #[error("shared IR validation error: {0}")]
    InvalidIr(String),
}
