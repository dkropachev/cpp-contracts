//! Shared cross-language verification IR schema v1 (`cpp-contracts.shared-scalar.v1`).
//!
//! Unifies C++ (`contracts-frontend-cpp`) and Rust (`contracts-frontend-rust`)
//! extraction outputs with `#[serde(deny_unknown_fields)]`, strict separation
//! of `AnnotationStatus` vs `ProofStatus`, explicit overflow/abnormal outcome
//! modeling, and `progress.discharged_by_safety == false` enforcement.

use contracts_schema::{
    canonical_json_sha256, is_normalized_relpath, is_valid_sha256_hex, AnnotationStatus,
    ProgressRecord, ProofStatus,
};
use serde::{de, Deserialize, Deserializer, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

use crate::error::RustFrontendError;

/// Shared verification IR schema version.
pub const SHARED_IR_SCHEMA_VERSION: u32 = 1;

/// Shared verification IR semantics identifier.
pub const SHARED_IR_SEMANTICS: &str = "cpp-contracts.shared-scalar.v1";

/// Source language tag in the shared verification IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SharedLanguage {
    Cpp,
    Rust,
}

impl SharedLanguage {
    pub const fn id_prefix(self) -> &'static str {
        match self {
            Self::Cpp => "clang:",
            Self::Rust => "rustc:",
        }
    }
}

/// Source file position (`file`, `line`, `column`, `offset`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceLocation {
    pub file: String,
    pub line: u32,
    pub column: u32,
    pub offset: u32,
}

impl SourceLocation {
    pub fn validate(&self, label: &str) -> Result<(), RustFrontendError> {
        if self.file.trim().is_empty() || !is_normalized_relpath(&self.file) {
            return Err(RustFrontendError::SharedIr(format!(
                "{label}.file `{}` must be a normalized repository-relative POSIX path",
                self.file
            )));
        }
        Ok(())
    }
}

/// Source span (`begin`..`end`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceSpan {
    pub begin: SourceLocation,
    pub end: SourceLocation,
}

impl SourceSpan {
    pub fn validate(&self, label: &str) -> Result<(), RustFrontendError> {
        self.begin.validate(&format!("{label}.begin"))?;
        self.end.validate(&format!("{label}.end"))?;
        if self.begin.file == self.end.file && self.end.offset < self.begin.offset {
            return Err(RustFrontendError::SharedIr(format!(
                "{label}.end.offset ({}) precedes begin.offset ({})",
                self.end.offset, self.begin.offset
            )));
        }
        Ok(())
    }
}

/// Arithmetic domain tag for binary expressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ArithmeticDomain {
    Machine,
    NonArithmetic,
}

/// Explicit overflow semantics for machine operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum OverflowMode {
    #[serde(rename = "modulo-2^bits")]
    Modulo2Bits,
    #[serde(rename = "panic-on-overflow")]
    PanicOnOverflow,
    #[serde(rename = "trap")]
    Trap,
    #[serde(rename = "undefined")]
    Undefined,
    #[serde(rename = "masked-shift")]
    MaskedShift,
    #[serde(rename = "not-applicable")]
    NotApplicable,
}

/// Explicit execution outcomes (normal + abnormal).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum OutcomeKind {
    Normal,
    Panic,
    OverflowTrap,
    Exception,
    Abort,
    Unwind,
    Ub,
}

impl OutcomeKind {
    pub const fn is_abnormal(self) -> bool {
        !matches!(self, Self::Normal)
    }
}

/// Shared cross-language type descriptor (`#[serde(deny_unknown_fields)]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum SharedType {
    Bool {
        bits: u8,
        signed: bool,
    },
    Integer {
        bits: u16,
        signed: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    MathematicalInteger,
    Void {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    Unit {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    Pointer {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pointee: Option<Box<SharedType>>,
        #[serde(default)]
        is_const: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    Reference {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        referent: Option<Box<SharedType>>,
        #[serde(default)]
        is_mut: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    Record {
        id: String,
        name: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    Opaque {
        source_type: String,
    },
}

impl SharedType {
    pub fn bool_type() -> Self {
        Self::Bool {
            bits: 1,
            signed: false,
        }
    }

    pub fn integer(bits: u16, signed: bool, source_type: Option<String>) -> Self {
        Self::Integer {
            bits,
            signed,
            source_type,
        }
    }

    pub fn validate(&self, allow_math: bool, label: &str) -> Result<(), RustFrontendError> {
        match self {
            Self::Bool { bits, signed } => {
                if *bits != 1 || *signed {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: bool must have bits=1 and signed=false"
                    )));
                }
            }
            Self::Integer {
                bits, source_type, ..
            } => {
                if !matches!(*bits, 8 | 16 | 32 | 64 | 128) {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: unsupported integer bit width {bits}"
                    )));
                }
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::MathematicalInteger => {
                if !allow_math {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: mathematical-integer is forbidden in source machine IR"
                    )));
                }
            }
            Self::Void { source_type } | Self::Unit { source_type } => {
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::Pointer {
                pointee,
                source_type,
                ..
            } => {
                if let Some(inner) = pointee {
                    inner.validate(allow_math, &format!("{label}.pointee"))?;
                }
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::Reference {
                referent,
                source_type,
                ..
            } => {
                if let Some(inner) = referent {
                    inner.validate(allow_math, &format!("{label}.referent"))?;
                }
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::Record {
                id,
                name,
                source_type,
            } => {
                if id.trim().is_empty() || name.trim().is_empty() {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: record requires non-empty id and name"
                    )));
                }
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::Opaque { source_type } => {
                if source_type.trim().is_empty() {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: opaque type requires non-empty source_type"
                    )));
                }
            }
        }
        Ok(())
    }
}

/// Explicit arithmetic/overflow domain descriptor on binary expressions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExprDomain {
    pub arithmetic: ArithmeticDomain,
    #[serde(rename = "type")]
    pub ty: SharedType,
    pub overflow: OverflowMode,
}

/// Shared cross-language expression AST (`#[serde(deny_unknown_fields)]`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case", deny_unknown_fields)]
pub enum SharedExpr {
    Literal {
        value: Value,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    Parameter {
        name: String,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    Unary {
        operator: String,
        operand: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    Binary {
        operator: String,
        left: Box<SharedExpr>,
        right: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
        domain: ExprDomain,
        #[serde(default)]
        requires: Vec<String>,
        #[serde(default)]
        outcomes: Vec<OutcomeKind>,
    },
    Convert {
        rule: String,
        operand: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    Conditional {
        condition: Box<SharedExpr>,
        then_expr: Box<SharedExpr>,
        else_expr: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    Fits {
        value: Box<SharedExpr>,
        target_type: SharedType,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    BinaryFits {
        operator: String,
        left: Box<SharedExpr>,
        right: Box<SharedExpr>,
        machine_type: SharedType,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    Guard {
        condition: Box<SharedExpr>,
        body: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    Call {
        target_id: String,
        #[serde(default)]
        args: Vec<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
        #[serde(default)]
        may_throw: bool,
    },
}

const ARITHMETIC_OPS: &[&str] = &["+", "-", "*", "/", "%"];
const SHIFT_OPS: &[&str] = &["<<", ">>"];
const BITWISE_OPS: &[&str] = &["&", "|", "^"];
const COMPARISON_OPS: &[&str] = &["==", "!=", "<", "<=", ">", ">="];
const LOGICAL_OPS: &[&str] = &["&&", "||"];
const UNARY_OPS: &[&str] = &["!", "-", "+", "~"];
const CONVERT_RULES: &[&str] = &[
    "nonzero",
    "congruent-modulo-destination-width",
    "checked-cast",
    "saturating-cast",
];

impl SharedExpr {
    pub fn validate(&self, label: &str) -> Result<(), RustFrontendError> {
        match self {
            Self::Literal { ty, .. } => ty.validate(false, &format!("{label}.type")),
            Self::Parameter { name, ty } => {
                if name.trim().is_empty() {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}.name must be non-empty"
                    )));
                }
                ty.validate(false, &format!("{label}.type"))
            }
            Self::Unary {
                operator,
                operand,
                ty,
            } => {
                if !UNARY_OPS.contains(&operator.as_str()) {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: unsupported unary operator {operator:?}"
                    )));
                }
                ty.validate(false, &format!("{label}.type"))?;
                operand.validate(&format!("{label}.operand"))
            }
            Self::Binary {
                operator,
                left,
                right,
                ty,
                domain,
                requires,
                outcomes,
            } => {
                ty.validate(false, &format!("{label}.type"))?;
                domain.ty.validate(false, &format!("{label}.domain.type"))?;
                left.validate(&format!("{label}.left"))?;
                right.validate(&format!("{label}.right"))?;
                if outcomes.is_empty() {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: binary expression must declare at least one outcome"
                    )));
                }
                if ARITHMETIC_OPS.contains(&operator.as_str()) {
                    if domain.arithmetic != ArithmeticDomain::Machine {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}: arithmetic operator {operator:?} requires machine arithmetic domain"
                        )));
                    }
                    if matches!(operator.as_str(), "+" | "-" | "*")
                        && domain.overflow == OverflowMode::NotApplicable
                    {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}: arithmetic operator {operator:?} cannot omit overflow semantics"
                        )));
                    }
                    if matches!(operator.as_str(), "/" | "%")
                        && !outcomes.iter().any(|o| o.is_abnormal())
                        && requires.is_empty()
                    {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}: division/remainder operator {operator:?} must declare an abnormal outcome or non-empty guard (e.g. nonzero-divisor)"
                        )));
                    }
                    if matches!(
                        domain.overflow,
                        OverflowMode::PanicOnOverflow | OverflowMode::Trap | OverflowMode::Undefined
                    ) && !outcomes.iter().any(|o| o.is_abnormal())
                        && requires.is_empty()
                    {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}: non-wrapping arithmetic ({:?}) must declare an abnormal outcome or guard",
                            domain.overflow
                        )));
                    }
                } else if SHIFT_OPS.contains(&operator.as_str()) {
                    if domain.arithmetic != ArithmeticDomain::Machine
                        || domain.overflow != OverflowMode::MaskedShift
                    {
                        return Err(RustFrontendError::SharedIr(format!(
                            "{label}: shift operator {operator:?} requires machine masked-shift domain"
                        )));
                    }
                } else if !BITWISE_OPS.contains(&operator.as_str())
                    && !COMPARISON_OPS.contains(&operator.as_str())
                    && !LOGICAL_OPS.contains(&operator.as_str())
                {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: unsupported binary operator {operator:?}"
                    )));
                }
                Ok(())
            }
            Self::Convert { rule, operand, ty } => {
                if !CONVERT_RULES.contains(&rule.as_str()) {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: unsupported convert rule {rule:?}"
                    )));
                }
                ty.validate(false, &format!("{label}.type"))?;
                operand.validate(&format!("{label}.operand"))
            }
            Self::Conditional {
                condition,
                then_expr,
                else_expr,
                ty,
            } => {
                ty.validate(false, &format!("{label}.type"))?;
                condition.validate(&format!("{label}.condition"))?;
                then_expr.validate(&format!("{label}.then_expr"))?;
                else_expr.validate(&format!("{label}.else_expr"))
            }
            Self::Fits {
                value,
                target_type,
                ty,
            } => {
                ty.validate(false, &format!("{label}.type"))?;
                target_type.validate(false, &format!("{label}.target_type"))?;
                value.validate(&format!("{label}.value"))
            }
            Self::BinaryFits {
                operator,
                left,
                right,
                machine_type,
                ty,
            } => {
                if !matches!(operator.as_str(), "+" | "-" | "*") {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}: unsupported binary-fits operator {operator:?}"
                    )));
                }
                ty.validate(false, &format!("{label}.type"))?;
                machine_type.validate(false, &format!("{label}.machine_type"))?;
                left.validate(&format!("{label}.left"))?;
                right.validate(&format!("{label}.right"))
            }
            Self::Guard {
                condition,
                body,
                ty,
            } => {
                ty.validate(false, &format!("{label}.type"))?;
                condition.validate(&format!("{label}.condition"))?;
                body.validate(&format!("{label}.body"))
            }
            Self::Call {
                target_id,
                args,
                ty,
                ..
            } => {
                if target_id.trim().is_empty() {
                    return Err(RustFrontendError::SharedIr(format!(
                        "{label}.target_id must be non-empty"
                    )));
                }
                ty.validate(false, &format!("{label}.type"))?;
                for (i, arg) in args.iter().enumerate() {
                    arg.validate(&format!("{label}.args[{i}]"))?;
                }
                Ok(())
            }
        }
    }
}

/// Function parameter descriptor in shared IR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SharedParameter {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: SharedType,
    pub source_type: String,
}

/// Shared behavioral contract attached to a verification unit.
///
/// Strictly separates `annotation_status` (`pending`/`ready`) from
/// `proof_status` (`unproved`/`proved`/`conditional`/`violated`/`unsupported`/`tool-error`),
/// and enforces `progress.discharged_by_safety == false` during deserialization.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SharedContract {
    pub annotation_status: AnnotationStatus,
    pub proof_status: ProofStatus,
    #[serde(default)]
    pub requires: Vec<String>,
    #[serde(default)]
    pub ensures: Vec<String>,
    #[serde(default)]
    pub modifies: Vec<String>,
    #[serde(default)]
    pub invariants: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub progress: Option<ProgressRecord>,
    #[serde(default)]
    pub assumptions: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSharedContract {
    annotation_status: AnnotationStatus,
    proof_status: ProofStatus,
    #[serde(default)]
    requires: Vec<String>,
    #[serde(default)]
    ensures: Vec<String>,
    #[serde(default)]
    modifies: Vec<String>,
    #[serde(default)]
    invariants: Vec<String>,
    #[serde(default)]
    progress: Option<ProgressRecord>,
    #[serde(default)]
    assumptions: Vec<String>,
}

impl<'de> Deserialize<'de> for SharedContract {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = RawSharedContract::deserialize(deserializer)?;
        let contract = Self {
            annotation_status: raw.annotation_status,
            proof_status: raw.proof_status,
            requires: raw.requires,
            ensures: raw.ensures,
            modifies: raw.modifies,
            invariants: raw.invariants,
            progress: raw.progress,
            assumptions: raw.assumptions,
        };
        contract.validate("contract").map_err(de::Error::custom)?;
        Ok(contract)
    }
}

impl SharedContract {
    pub fn pending_unproved() -> Self {
        Self {
            annotation_status: AnnotationStatus::Pending,
            proof_status: ProofStatus::Unproved,
            requires: Vec::new(),
            ensures: Vec::new(),
            modifies: Vec::new(),
            invariants: Vec::new(),
            progress: None,
            assumptions: Vec::new(),
        }
    }

    pub fn validate(&self, label: &str) -> Result<(), RustFrontendError> {
        if let Some(ref progress) = self.progress {
            progress.validate().map_err(|e| {
                RustFrontendError::SharedIr(format!("{label}.progress invalid: {e}"))
            })?;
        }
        for (field, items) in [
            ("requires", &self.requires),
            ("ensures", &self.ensures),
            ("modifies", &self.modifies),
            ("invariants", &self.invariants),
            ("assumptions", &self.assumptions),
        ] {
            if items.iter().any(|s| s.trim().is_empty()) {
                return Err(RustFrontendError::SharedIr(format!(
                    "{label}.{field} must not contain empty clauses"
                )));
            }
        }
        Ok(())
    }
}

/// Unified cross-language verification unit (`#[serde(deny_unknown_fields)]`).
///
/// Deserialization validates all structural, type, domain, status-separation,
/// progress, and cryptographic `fingerprint` invariants fail-closed.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct SharedVerificationUnit {
    pub schema_version: u32,
    pub semantics: String,
    pub language: SharedLanguage,
    pub id: String,
    pub qualified_name: String,
    pub profile: String,
    pub source: SourceSpan,
    pub source_sha256: String,
    #[serde(default)]
    pub parameters: Vec<SharedParameter>,
    pub return_type: SharedType,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub body: Option<SharedExpr>,
    pub contract: SharedContract,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub lifetime_extensions: BTreeMap<String, Value>,
    pub fingerprint: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSharedVerificationUnit {
    schema_version: u32,
    semantics: String,
    language: SharedLanguage,
    id: String,
    qualified_name: String,
    profile: String,
    source: SourceSpan,
    source_sha256: String,
    #[serde(default)]
    parameters: Vec<SharedParameter>,
    return_type: SharedType,
    #[serde(default)]
    body: Option<SharedExpr>,
    contract: SharedContract,
    #[serde(default)]
    lifetime_extensions: BTreeMap<String, Value>,
    fingerprint: String,
}

impl<'de> Deserialize<'de> for SharedVerificationUnit {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = RawSharedVerificationUnit::deserialize(deserializer)?;
        let unit = Self {
            schema_version: raw.schema_version,
            semantics: raw.semantics,
            language: raw.language,
            id: raw.id,
            qualified_name: raw.qualified_name,
            profile: raw.profile,
            source: raw.source,
            source_sha256: raw.source_sha256,
            parameters: raw.parameters,
            return_type: raw.return_type,
            body: raw.body,
            contract: raw.contract,
            lifetime_extensions: raw.lifetime_extensions,
            fingerprint: raw.fingerprint,
        };
        unit.validate().map_err(de::Error::custom)?;
        Ok(unit)
    }
}

#[derive(Serialize)]
struct UnitFingerprintPayload<'a> {
    schema_version: u32,
    semantics: &'a str,
    language: SharedLanguage,
    id: &'a str,
    qualified_name: &'a str,
    profile: &'a str,
    source: &'a SourceSpan,
    source_sha256: &'a str,
    parameters: &'a [SharedParameter],
    return_type: &'a SharedType,
    body: &'a Option<SharedExpr>,
    contract: &'a SharedContract,
    lifetime_extensions: &'a BTreeMap<String, Value>,
}

impl SharedVerificationUnit {
    /// Compute the deterministic canonical SHA-256 fingerprint over all unit fields
    /// except `fingerprint` itself.
    pub fn compute_fingerprint(&self) -> Result<String, RustFrontendError> {
        let payload = UnitFingerprintPayload {
            schema_version: self.schema_version,
            semantics: &self.semantics,
            language: self.language,
            id: &self.id,
            qualified_name: &self.qualified_name,
            profile: &self.profile,
            source: &self.source,
            source_sha256: &self.source_sha256,
            parameters: &self.parameters,
            return_type: &self.return_type,
            body: &self.body,
            contract: &self.contract,
            lifetime_extensions: &self.lifetime_extensions,
        };
        Ok(canonical_json_sha256(&payload)?)
    }

    /// Seal `self.fingerprint` and validate every invariant fail-closed.
    pub fn seal(mut self) -> Result<Self, RustFrontendError> {
        self.fingerprint = self.compute_fingerprint()?;
        self.validate()?;
        Ok(self)
    }

    /// Validate all structural, type, domain, status-separation, and seal invariants.
    pub fn validate(&self) -> Result<(), RustFrontendError> {
        if self.schema_version != SHARED_IR_SCHEMA_VERSION {
            return Err(RustFrontendError::SharedIr(format!(
                "unsupported schema_version {} (expected {SHARED_IR_SCHEMA_VERSION})",
                self.schema_version
            )));
        }
        if self.semantics != SHARED_IR_SEMANTICS {
            return Err(RustFrontendError::SharedIr(format!(
                "unsupported semantics {:?} (expected {SHARED_IR_SEMANTICS:?})",
                self.semantics
            )));
        }
        let prefix = self.language.id_prefix();
        match self.id.strip_prefix(prefix) {
            Some(hex_part) if is_valid_sha256_hex(hex_part) => {}
            _ => {
                return Err(RustFrontendError::SharedIr(format!(
                    "unit id {:?} must match `{prefix}<64-hex>` for language {:?}",
                    self.id, self.language
                )));
            }
        }
        if self.qualified_name.trim().is_empty() {
            return Err(RustFrontendError::SharedIr(
                "qualified_name must be non-empty".to_string(),
            ));
        }
        if self.profile.trim().is_empty() {
            return Err(RustFrontendError::SharedIr(
                "profile must be non-empty".to_string(),
            ));
        }
        self.source.validate("source")?;
        if !is_valid_sha256_hex(&self.source_sha256) {
            return Err(RustFrontendError::SharedIr(format!(
                "source_sha256 {:?} must be a 64-character lowercase SHA-256 hex digest",
                self.source_sha256
            )));
        }
        for (i, param) in self.parameters.iter().enumerate() {
            if param.name.trim().is_empty() || param.source_type.trim().is_empty() {
                return Err(RustFrontendError::SharedIr(format!(
                    "parameters[{i}] requires non-empty name and source_type"
                )));
            }
            param
                .ty
                .validate(false, &format!("parameters[{i}].type"))?;
        }
        self.return_type.validate(false, "return_type")?;
        if let Some(ref body) = self.body {
            body.validate("body")?;
        }
        self.contract.validate("contract")?;
        if !is_valid_sha256_hex(&self.fingerprint) {
            return Err(RustFrontendError::SharedIr(
                "fingerprint must be a 64-character lowercase SHA-256 hex digest".to_string(),
            ));
        }
        let expected = self.compute_fingerprint()?;
        if self.fingerprint != expected {
            return Err(RustFrontendError::SharedIr(format!(
                "unit fingerprint mismatch: expected {expected}, found {}",
                self.fingerprint
            )));
        }
        Ok(())
    }
}
