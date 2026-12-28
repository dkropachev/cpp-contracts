//! Stage-separated domain status types.
//!
//! Annotation readiness (`AnnotationStatus`) and proof outcomes (`ProofStatus`)
//! are intentionally distinct Rust enums so readiness can never be conflated
//! with proof verdicts at compile time or during serde deserialization.

use serde::{Deserialize, Serialize};
use std::fmt;

use crate::error::SchemaError;

/// Annotation readiness status — NEVER a proof outcome!
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AnnotationStatus {
    Pending,
    Ready,
}

impl fmt::Display for AnnotationStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pending => f.write_str("pending"),
            Self::Ready => f.write_str("ready"),
        }
    }
}

/// Proof outcome vocabulary — strictly disjoint from `AnnotationStatus`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProofStatus {
    Unproved,
    Proved,
    Conditional,
    Violated,
    Unsupported,
    ToolError,
}

impl fmt::Display for ProofStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unproved => f.write_str("unproved"),
            Self::Proved => f.write_str("proved"),
            Self::Conditional => f.write_str("conditional"),
            Self::Violated => f.write_str("violated"),
            Self::Unsupported => f.write_str("unsupported"),
            Self::ToolError => f.write_str("tool-error"),
        }
    }
}

/// Full boundary/report verdict vocabulary (proof outcomes plus `unexamined`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum BoundaryVerdict {
    Proved,
    Conditional,
    Violated,
    Unproved,
    Unsupported,
    ToolError,
    Unexamined,
}

impl BoundaryVerdict {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Proved => "proved",
            Self::Conditional => "conditional",
            Self::Violated => "violated",
            Self::Unproved => "unproved",
            Self::Unsupported => "unsupported",
            Self::ToolError => "tool-error",
            Self::Unexamined => "unexamined",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "proved" => Some(Self::Proved),
            "conditional" => Some(Self::Conditional),
            "violated" => Some(Self::Violated),
            "unproved" => Some(Self::Unproved),
            "unsupported" => Some(Self::Unsupported),
            "tool-error" => Some(Self::ToolError),
            "unexamined" => Some(Self::Unexamined),
            _ => None,
        }
    }
}

impl fmt::Display for BoundaryVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Conditional progress record enforcing safety/progress separation.
///
/// Safety proofs NEVER discharge progress/liveness (`discharged_by_safety`
/// must ALWAYS be `false`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProgressRecord {
    pub outcome: ProofStatus,
    pub discharged_by_safety: bool,
    #[serde(default)]
    pub premises: Vec<String>,
}

impl ProgressRecord {
    /// Validate invariants fail-closed.
    pub fn validate(&self) -> Result<(), SchemaError> {
        if self.discharged_by_safety {
            return Err(SchemaError::Validation(
                "progress.discharged_by_safety must strictly be false; safety proofs never discharge progress".to_string(),
            ));
        }
        if self.premises.iter().any(|p| p.trim().is_empty()) {
            return Err(SchemaError::Validation(
                "progress.premises must not contain empty or whitespace-only entries".to_string(),
            ));
        }
        if self.outcome == ProofStatus::Conditional && self.premises.is_empty() {
            return Err(SchemaError::Validation(
                "conditional progress requires at least one explicit progress premise".to_string(),
            ));
        }
        Ok(())
    }
}
