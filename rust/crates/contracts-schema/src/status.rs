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
///
/// Single-meaning verdict taxonomy:
/// - `Proved` / `Conditional`: verified implemented definitions with a real body.
/// - `NonCallable`: explicitly deleted C++ declaration (`= delete`), statically
///   verified uncallable by Clang AST (`explicitlyDeleted == true`); zero runtime code.
/// - `InterfaceContract`: pure-virtual / abstract interface declaration (`= 0` or
///   bodyless trait method), verified by Clang AST (`pure == true`) + well-formed
///   contract (concrete overrides refine it separately).
/// - `AssumedBoundary`: bodyless `extern` / foreign ABI declaration registered in
///   `#219` `boundaries.toml` (caps `unconditional_proved = false`; an unregistered
///   bodyless `extern` MUST stay `Unproved`).
/// - `Unsupported`: actual verifier gap on code that needs a proof (always blocks
///   `whole_project_complete`, never cached).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProofStatus {
    Unproved,
    Proved,
    Conditional,
    NonCallable,
    InterfaceContract,
    AssumedBoundary,
    Violated,
    Unsupported,
    ToolError,
}

impl ProofStatus {
    /// Returns `true` for the three single-meaning non-body declaration verdicts.
    pub const fn is_declaration_discharged(self) -> bool {
        matches!(
            self,
            Self::NonCallable | Self::InterfaceContract | Self::AssumedBoundary
        )
    }

    /// Returns `true` for any discharged verdict that passes coverage gating and
    /// may be cached under `ProofScope::Full` (`Proved`, `Conditional`,
    /// `NonCallable`, `InterfaceContract`, `AssumedBoundary`).
    ///
    /// `Unproved`, `Violated`, `Unsupported`, and `ToolError` are NEVER discharged.
    pub const fn is_discharged(self) -> bool {
        matches!(
            self,
            Self::Proved
                | Self::Conditional
                | Self::NonCallable
                | Self::InterfaceContract
                | Self::AssumedBoundary
        )
    }
}

impl fmt::Display for ProofStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unproved => f.write_str("unproved"),
            Self::Proved => f.write_str("proved"),
            Self::Conditional => f.write_str("conditional"),
            Self::NonCallable => f.write_str("non-callable"),
            Self::InterfaceContract => f.write_str("interface-contract"),
            Self::AssumedBoundary => f.write_str("assumed-boundary"),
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
    NonCallable,
    InterfaceContract,
    AssumedBoundary,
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
            Self::NonCallable => "non-callable",
            Self::InterfaceContract => "interface-contract",
            Self::AssumedBoundary => "assumed-boundary",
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
            "non-callable" => Some(Self::NonCallable),
            "interface-contract" => Some(Self::InterfaceContract),
            "assumed-boundary" => Some(Self::AssumedBoundary),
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

/// Honest theorem-strength classification for functional contract verification.
///
/// Explicitly separates structural AST audits (metadata-bound `refl` certificates
/// without full symbolic `requires && Body => ensures` VC discharge) from true
/// semantic verification condition proofs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TheoremStrength {
    /// Structural AST audit + metadata-bound certificate (NOT full symbolic
    /// `requires && Body => ensures` VC proof).
    StructuralAstAudit,
    /// Full semantic verification condition proof (`requires && Body => ensures`)
    /// discharged over symbolic program semantics.
    SemanticVcProved,
}

impl TheoremStrength {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StructuralAstAudit => "structural-ast-audit",
            Self::SemanticVcProved => "semantic-vc-proved",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "structural-ast-audit" => Some(Self::StructuralAstAudit),
            "semantic-vc-proved" => Some(Self::SemanticVcProved),
            _ => None,
        }
    }
}

impl fmt::Display for TheoremStrength {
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
