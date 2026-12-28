//! Error and structured policy violation types for `contracts-boundaries`.

use contracts_schema::SchemaError;
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// A single structured boundary policy violation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PolicyViolation {
    pub code: String,
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
}

impl PolicyViolation {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            boundary_id: None,
            target: None,
        }
    }

    pub fn with_boundary(mut self, boundary_id: impl Into<String>) -> Self {
        self.boundary_id = Some(boundary_id.into());
        self
    }

    pub fn with_target(mut self, target: impl Into<String>) -> Self {
        self.target = Some(target.into());
        self
    }
}

/// Fail-closed error type returned by `contracts-boundaries`.
#[derive(Debug, Error)]
pub enum BoundaryError {
    #[error(transparent)]
    Schema(#[from] SchemaError),

    #[error("unsupported registry file extension for `{0}` (expected `.toml` or `.json`)")]
    UnsupportedExtension(String),

    #[error("failed to parse TOML boundary registry: {0}")]
    TomlParse(#[from] toml::de::Error),

    #[error("failed to serialize TOML boundary registry: {0}")]
    TomlSerialize(#[from] toml::ser::Error),

    #[error("failed to parse JSON boundary registry or report: {0}")]
    JsonParse(#[from] serde_json::Error),

    #[error("boundary policy failed with {} violation(s): {summary}", violations.len())]
    PolicyFailed {
        summary: String,
        violations: Vec<PolicyViolation>,
    },
}

impl BoundaryError {
    pub fn policy_failed(violations: Vec<PolicyViolation>) -> Self {
        let summary = violations
            .iter()
            .take(5)
            .map(|v| v.message.as_str())
            .collect::<Vec<_>>()
            .join("; ");
        Self::PolicyFailed {
            summary,
            violations,
        }
    }

    pub fn violations(&self) -> &[PolicyViolation] {
        match self {
            Self::PolicyFailed { violations, .. } => violations,
            _ => &[],
        }
    }
}
