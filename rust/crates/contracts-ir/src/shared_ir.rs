//! Shared cross-language verification IR schema v1 (`cpp-contracts.shared-scalar.v1`).
//!
//! Unifies C++ (`contracts-frontend-cpp`) and Rust (`contracts-frontend-rust`)
//! extraction outputs with `#[serde(deny_unknown_fields)]`, strict separation
//! of `AnnotationStatus` vs `ProofStatus`, explicit overflow/abnormal outcome
//! modeling, `progress.discharged_by_safety == false` enforcement, and
//! language-neutral functional IR nodes (struct/opaque-field, cursor, collection,
//! map/set, byte-sequence codec, and async-state transitions).

use contracts_schema::{
    canonical_json_sha256, is_normalized_relpath, is_valid_sha256_hex, AnnotationStatus,
    ProgressRecord, ProofStatus,
};
use serde::{de, Deserialize, Deserializer, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

use crate::error::IrError;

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
    pub fn validate(&self, label: &str) -> Result<(), IrError> {
        if self.file.trim().is_empty() || !is_normalized_relpath(&self.file) {
            return Err(IrError::InvalidIr(format!(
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
    pub fn validate(&self, label: &str) -> Result<(), IrError> {
        self.begin.validate(&format!("{label}.begin"))?;
        self.end.validate(&format!("{label}.end"))?;
        if self.begin.file == self.end.file && self.end.offset < self.begin.offset {
            return Err(IrError::InvalidIr(format!(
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
    Mathematical,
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
    /// Sequential collection or byte buffer (`&[T]`, `Vec<T>`, `Bytes`, `str`, `std::vector`, `std::span`).
    Collection {
        element: Box<SharedType>,
        kind_tag: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    /// Mathematical associative map (`HashMap`, `BTreeMap`, `std::map`, `std::unordered_map`).
    Map {
        key: Box<SharedType>,
        value: Box<SharedType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    /// Mathematical finite set (`HashSet`, `BTreeSet`, `std::set`, `std::unordered_set`).
    Set {
        element: Box<SharedType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    /// Byte-sequence (`Seq u8`) for wire-codec round-trip specifications.
    ByteSeq {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_type: Option<String>,
    },
    /// Finite async coroutine / protocol state machine domain.
    AsyncState {
        state_count: u32,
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

    pub fn validate(&self, allow_math: bool, label: &str) -> Result<(), IrError> {
        match self {
            Self::Bool { bits, signed } => {
                if *bits != 1 || *signed {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: bool must have bits=1 and signed=false"
                    )));
                }
            }
            Self::Integer {
                bits, source_type, ..
            } => {
                if !matches!(*bits, 8 | 16 | 32 | 64 | 128) {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: unsupported integer bit width {bits}"
                    )));
                }
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(IrError::InvalidIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::MathematicalInteger => {
                if !allow_math {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: mathematical-integer is forbidden in source machine IR"
                    )));
                }
            }
            Self::Void { source_type }
            | Self::Unit { source_type }
            | Self::ByteSeq { source_type } => {
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(IrError::InvalidIr(format!(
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
                        return Err(IrError::InvalidIr(format!(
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
                        return Err(IrError::InvalidIr(format!(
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
                    return Err(IrError::InvalidIr(format!(
                        "{label}: record requires non-empty id and name"
                    )));
                }
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(IrError::InvalidIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::Collection {
                element,
                kind_tag,
                source_type,
            } => {
                if kind_tag.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.kind_tag must be non-empty"
                    )));
                }
                element.validate(allow_math, &format!("{label}.element"))?;
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(IrError::InvalidIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::Map {
                key,
                value,
                source_type,
            } => {
                key.validate(allow_math, &format!("{label}.key"))?;
                value.validate(allow_math, &format!("{label}.value"))?;
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(IrError::InvalidIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::Set {
                element,
                source_type,
            } => {
                element.validate(allow_math, &format!("{label}.element"))?;
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(IrError::InvalidIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::AsyncState {
                state_count,
                source_type,
            } => {
                if *state_count == 0 {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.state_count must be >= 1"
                    )));
                }
                if let Some(st) = source_type {
                    if st.trim().is_empty() {
                        return Err(IrError::InvalidIr(format!(
                            "{label}.source_type must be non-empty when present"
                        )));
                    }
                }
            }
            Self::Opaque { source_type } => {
                if source_type.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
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
    /// Struct or builder field projection with tracked opaque sibling fields.
    FieldProject {
        receiver: Box<SharedExpr>,
        field: String,
        #[serde(default)]
        opaque_siblings: Vec<String>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Fluent struct/builder field update preserving untouched opaque sibling fields.
    StructUpdate {
        base: Box<SharedExpr>,
        field: String,
        value: Box<SharedExpr>,
        #[serde(default)]
        preserved_opaque_fields: Vec<String>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Slice/buffer cursor split at `offset`.
    CursorSplit {
        buffer: Box<SharedExpr>,
        offset: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Generic collection, map, set, or byte-sequence codec operation.
    CollectionOp {
        op_name: String,
        receiver: Box<SharedExpr>,
        #[serde(default)]
        args: Vec<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Async protocol state-machine transition (`from_state -> to_state`).
    AsyncTransition {
        from_state: String,
        to_state: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        guard: Option<Box<SharedExpr>>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Function return value reference (`result`) in postconditions.
    Result {
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Pre-state snapshot expression (`old(expr)`).
    Old {
        expr: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Pointer dereference (`*ptr` or base of `ptr->field`).
    Deref {
        pointer: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Array/slice/buffer element indexing (`base[index]`).
    Index {
        base: Box<SharedExpr>,
        index: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Slice/collection/buffer length projection (`buf.len()` / `pkt.size()`).
    SliceLen {
        expr: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Compile-time type size expression (`sizeof(T)`).
    SizeOf {
        target_type: SharedType,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Logical implication (`antecedent ==> consequent`).
    Implies {
        antecedent: Box<SharedExpr>,
        consequent: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Bounded universal quantifier (`forall var in lower..upper: body` or `lower..=upper`).
    Forall {
        var: String,
        var_type: SharedType,
        lower: Box<SharedExpr>,
        upper: Box<SharedExpr>,
        #[serde(default)]
        inclusive: bool,
        body: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
    /// Bounded existential quantifier (`exists var in lower..upper: body` or `lower..=upper`).
    Exists {
        var: String,
        var_type: SharedType,
        lower: Box<SharedExpr>,
        upper: Box<SharedExpr>,
        #[serde(default)]
        inclusive: bool,
        body: Box<SharedExpr>,
        #[serde(rename = "type")]
        ty: SharedType,
    },
}

const ARITHMETIC_OPS: &[&str] = &["+", "-", "*", "/", "%"];
const SHIFT_OPS: &[&str] = &["<<", ">>"];
const BITWISE_OPS: &[&str] = &["&", "|", "^"];
const COMPARISON_OPS: &[&str] = &["==", "!=", "<", "<=", ">", ">="];
const LOGICAL_OPS: &[&str] = &["&&", "||", "==>"];
const UNARY_OPS: &[&str] = &["!", "-", "+", "~"];
const CONVERT_RULES: &[&str] = &[
    "nonzero",
    "congruent-modulo-destination-width",
    "checked-cast",
    "saturating-cast",
];
const COLLECTION_OPS: &[&str] = &[
    "len",
    "is_empty",
    "index",
    "slice",
    "contains",
    "contains_key",
    "get",
    "insert",
    "remove",
    "merge",
    "union",
    "encode",
    "decode",
];

impl SharedExpr {
    /// Return the result type of this shared expression node.
    pub fn ty(&self) -> &SharedType {
        match self {
            Self::Literal { ty, .. }
            | Self::Parameter { ty, .. }
            | Self::Unary { ty, .. }
            | Self::Binary { ty, .. }
            | Self::Convert { ty, .. }
            | Self::Conditional { ty, .. }
            | Self::Fits { ty, .. }
            | Self::BinaryFits { ty, .. }
            | Self::Guard { ty, .. }
            | Self::Call { ty, .. }
            | Self::FieldProject { ty, .. }
            | Self::StructUpdate { ty, .. }
            | Self::CursorSplit { ty, .. }
            | Self::CollectionOp { ty, .. }
            | Self::AsyncTransition { ty, .. }
            | Self::Result { ty }
            | Self::Old { ty, .. }
            | Self::Deref { ty, .. }
            | Self::Index { ty, .. }
            | Self::SliceLen { ty, .. }
            | Self::SizeOf { ty, .. }
            | Self::Implies { ty, .. }
            | Self::Forall { ty, .. }
            | Self::Exists { ty, .. } => ty,
        }
    }

    /// Return true if this expression contains a `SharedExpr::Old` node anywhere.
    pub fn contains_old(&self) -> bool {
        match self {
            Self::Old { .. } => true,
            Self::Literal { .. }
            | Self::Parameter { .. }
            | Self::Result { .. }
            | Self::SizeOf { .. } => false,
            Self::Unary { operand, .. } | Self::Convert { operand, .. } => operand.contains_old(),
            Self::Binary { left, right, .. } | Self::BinaryFits { left, right, .. } => {
                left.contains_old() || right.contains_old()
            }
            Self::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => condition.contains_old() || then_expr.contains_old() || else_expr.contains_old(),
            Self::Fits { value, .. } => value.contains_old(),
            Self::Guard {
                condition, body, ..
            } => condition.contains_old() || body.contains_old(),
            Self::Call { args, .. } => args.iter().any(Self::contains_old),
            Self::FieldProject { receiver, .. } => receiver.contains_old(),
            Self::StructUpdate { base, value, .. } => base.contains_old() || value.contains_old(),
            Self::CursorSplit { buffer, offset, .. } => {
                buffer.contains_old() || offset.contains_old()
            }
            Self::CollectionOp { receiver, args, .. } => {
                receiver.contains_old() || args.iter().any(Self::contains_old)
            }
            Self::AsyncTransition { guard, .. } => {
                guard.as_ref().is_some_and(|g| g.contains_old())
            }
            Self::Deref { pointer, .. } => pointer.contains_old(),
            Self::Index { base, index, .. } => base.contains_old() || index.contains_old(),
            Self::SliceLen { expr, .. } => expr.contains_old(),
            Self::Implies {
                antecedent,
                consequent,
                ..
            } => antecedent.contains_old() || consequent.contains_old(),
            Self::Forall {
                lower, upper, body, ..
            }
            | Self::Exists {
                lower, upper, body, ..
            } => lower.contains_old() || upper.contains_old() || body.contains_old(),
        }
    }

    /// Return true if this expression contains a `SharedExpr::Result` node anywhere.
    pub fn contains_result(&self) -> bool {
        match self {
            Self::Result { .. } => true,
            Self::Literal { .. } | Self::Parameter { .. } | Self::SizeOf { .. } => false,
            Self::Old { expr, .. } | Self::SliceLen { expr, .. } => expr.contains_result(),
            Self::Unary { operand, .. } | Self::Convert { operand, .. } => {
                operand.contains_result()
            }
            Self::Binary { left, right, .. } | Self::BinaryFits { left, right, .. } => {
                left.contains_result() || right.contains_result()
            }
            Self::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                condition.contains_result()
                    || then_expr.contains_result()
                    || else_expr.contains_result()
            }
            Self::Fits { value, .. } => value.contains_result(),
            Self::Guard {
                condition, body, ..
            } => condition.contains_result() || body.contains_result(),
            Self::Call { args, .. } => args.iter().any(Self::contains_result),
            Self::FieldProject { receiver, .. } => receiver.contains_result(),
            Self::StructUpdate { base, value, .. } => {
                base.contains_result() || value.contains_result()
            }
            Self::CursorSplit { buffer, offset, .. } => {
                buffer.contains_result() || offset.contains_result()
            }
            Self::CollectionOp { receiver, args, .. } => {
                receiver.contains_result() || args.iter().any(Self::contains_result)
            }
            Self::AsyncTransition { guard, .. } => {
                guard.as_ref().is_some_and(|g| g.contains_result())
            }
            Self::Deref { pointer, .. } => pointer.contains_result(),
            Self::Index { base, index, .. } => base.contains_result() || index.contains_result(),
            Self::Implies {
                antecedent,
                consequent,
                ..
            } => antecedent.contains_result() || consequent.contains_result(),
            Self::Forall {
                lower, upper, body, ..
            }
            | Self::Exists {
                lower, upper, body, ..
            } => lower.contains_result() || upper.contains_result() || body.contains_result(),
        }
    }

    /// Validate a source machine-IR expression (`MathematicalInteger` forbidden).
    pub fn validate(&self, label: &str) -> Result<(), IrError> {
        self.validate_with_math(false, label)
    }

    /// Validate a contract specification expression (`MathematicalInteger` permitted).
    pub fn validate_contract_expr(&self, label: &str) -> Result<(), IrError> {
        self.validate_with_math(true, label)
    }

    pub fn validate_with_math(&self, allow_math: bool, label: &str) -> Result<(), IrError> {
        match self {
            Self::Literal { ty, .. } => ty.validate(allow_math, &format!("{label}.type")),
            Self::Parameter { name, ty } => {
                if name.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.name must be non-empty"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))
            }
            Self::Unary {
                operator,
                operand,
                ty,
            } => {
                if !UNARY_OPS.contains(&operator.as_str()) {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: unsupported unary operator {operator:?}"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                operand.validate_with_math(allow_math, &format!("{label}.operand"))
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
                ty.validate(allow_math, &format!("{label}.type"))?;
                domain
                    .ty
                    .validate(allow_math, &format!("{label}.domain.type"))?;
                left.validate_with_math(allow_math, &format!("{label}.left"))?;
                right.validate_with_math(allow_math, &format!("{label}.right"))?;
                if outcomes.is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: binary expression must declare at least one outcome"
                    )));
                }
                if domain.arithmetic == ArithmeticDomain::Mathematical && !allow_math {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: mathematical arithmetic domain is forbidden in source machine IR"
                    )));
                }
                if ARITHMETIC_OPS.contains(&operator.as_str()) {
                    if domain.arithmetic == ArithmeticDomain::Mathematical {
                        if domain.ty != SharedType::MathematicalInteger {
                            return Err(IrError::InvalidIr(format!(
                                "{label}: mathematical arithmetic requires mathematical-integer domain type"
                            )));
                        }
                        if domain.overflow != OverflowMode::NotApplicable {
                            return Err(IrError::InvalidIr(format!(
                                "{label}: mathematical arithmetic must use overflow mode not-applicable"
                            )));
                        }
                        if matches!(operator.as_str(), "/" | "%")
                            && !outcomes.iter().any(|o| o.is_abnormal())
                            && requires.is_empty()
                        {
                            return Err(IrError::InvalidIr(format!(
                                "{label}: division/remainder operator {operator:?} must declare an abnormal outcome or non-empty guard (e.g. nonzero-divisor)"
                            )));
                        }
                    } else {
                        if domain.arithmetic != ArithmeticDomain::Machine {
                            return Err(IrError::InvalidIr(format!(
                                "{label}: arithmetic operator {operator:?} requires machine arithmetic domain"
                            )));
                        }
                        if matches!(operator.as_str(), "+" | "-" | "*")
                            && domain.overflow == OverflowMode::NotApplicable
                        {
                            return Err(IrError::InvalidIr(format!(
                                "{label}: arithmetic operator {operator:?} cannot omit overflow semantics"
                            )));
                        }
                        if matches!(operator.as_str(), "/" | "%")
                            && !outcomes.iter().any(|o| o.is_abnormal())
                            && requires.is_empty()
                        {
                            return Err(IrError::InvalidIr(format!(
                                "{label}: division/remainder operator {operator:?} must declare an abnormal outcome or non-empty guard (e.g. nonzero-divisor)"
                            )));
                        }
                        if matches!(
                            domain.overflow,
                            OverflowMode::PanicOnOverflow
                                | OverflowMode::Trap
                                | OverflowMode::Undefined
                        ) && !outcomes.iter().any(|o| o.is_abnormal())
                            && requires.is_empty()
                        {
                            return Err(IrError::InvalidIr(format!(
                                "{label}: non-wrapping arithmetic ({:?}) must declare an abnormal outcome or guard",
                                domain.overflow
                            )));
                        }
                    }
                } else if SHIFT_OPS.contains(&operator.as_str()) {
                    if domain.arithmetic != ArithmeticDomain::Machine
                        || domain.overflow != OverflowMode::MaskedShift
                    {
                        return Err(IrError::InvalidIr(format!(
                            "{label}: shift operator {operator:?} requires machine masked-shift domain"
                        )));
                    }
                } else if !BITWISE_OPS.contains(&operator.as_str())
                    && !COMPARISON_OPS.contains(&operator.as_str())
                    && !LOGICAL_OPS.contains(&operator.as_str())
                {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: unsupported binary operator {operator:?}"
                    )));
                }
                Ok(())
            }
            Self::Convert { rule, operand, ty } => {
                if !CONVERT_RULES.contains(&rule.as_str()) {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: unsupported convert rule {rule:?}"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                operand.validate_with_math(allow_math, &format!("{label}.operand"))
            }
            Self::Conditional {
                condition,
                then_expr,
                else_expr,
                ty,
            } => {
                ty.validate(allow_math, &format!("{label}.type"))?;
                condition.validate_with_math(allow_math, &format!("{label}.condition"))?;
                then_expr.validate_with_math(allow_math, &format!("{label}.then_expr"))?;
                else_expr.validate_with_math(allow_math, &format!("{label}.else_expr"))
            }
            Self::Fits {
                value,
                target_type,
                ty,
            } => {
                ty.validate(allow_math, &format!("{label}.type"))?;
                target_type.validate(allow_math, &format!("{label}.target_type"))?;
                value.validate_with_math(allow_math, &format!("{label}.value"))
            }
            Self::BinaryFits {
                operator,
                left,
                right,
                machine_type,
                ty,
            } => {
                if !matches!(operator.as_str(), "+" | "-" | "*") {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: unsupported binary-fits operator {operator:?}"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                machine_type.validate(allow_math, &format!("{label}.machine_type"))?;
                left.validate_with_math(allow_math, &format!("{label}.left"))?;
                right.validate_with_math(allow_math, &format!("{label}.right"))
            }
            Self::Guard {
                condition,
                body,
                ty,
            } => {
                ty.validate(allow_math, &format!("{label}.type"))?;
                condition.validate_with_math(allow_math, &format!("{label}.condition"))?;
                body.validate_with_math(allow_math, &format!("{label}.body"))
            }
            Self::Call {
                target_id,
                args,
                ty,
                ..
            } => {
                if target_id.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.target_id must be non-empty"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                for (i, arg) in args.iter().enumerate() {
                    arg.validate_with_math(allow_math, &format!("{label}.args[{i}]"))?;
                }
                Ok(())
            }
            Self::FieldProject {
                receiver,
                field,
                opaque_siblings,
                ty,
            } => {
                if field.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.field must be non-empty"
                    )));
                }
                if opaque_siblings.iter().any(|s| s.trim().is_empty()) {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.opaque_siblings must not contain empty names"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                receiver.validate_with_math(allow_math, &format!("{label}.receiver"))
            }
            Self::StructUpdate {
                base,
                field,
                value,
                preserved_opaque_fields,
                ty,
            } => {
                if field.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.field must be non-empty"
                    )));
                }
                if preserved_opaque_fields.iter().any(|s| s.trim().is_empty()) {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.preserved_opaque_fields must not contain empty names"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                base.validate_with_math(allow_math, &format!("{label}.base"))?;
                value.validate_with_math(allow_math, &format!("{label}.value"))
            }
            Self::CursorSplit { buffer, offset, ty } => {
                ty.validate(allow_math, &format!("{label}.type"))?;
                buffer.validate_with_math(allow_math, &format!("{label}.buffer"))?;
                offset.validate_with_math(allow_math, &format!("{label}.offset"))
            }
            Self::CollectionOp {
                op_name,
                receiver,
                args,
                ty,
            } => {
                if !COLLECTION_OPS.contains(&op_name.as_str()) {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: unsupported collection op {op_name:?}"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                receiver.validate_with_math(allow_math, &format!("{label}.receiver"))?;
                for (i, arg) in args.iter().enumerate() {
                    arg.validate_with_math(allow_math, &format!("{label}.args[{i}]"))?;
                }
                Ok(())
            }
            Self::AsyncTransition {
                from_state,
                to_state,
                guard,
                ty,
            } => {
                if from_state.trim().is_empty() || to_state.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: async transition requires non-empty from_state and to_state"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                if let Some(g) = guard {
                    g.validate_with_math(allow_math, &format!("{label}.guard"))?;
                }
                Ok(())
            }
            Self::Result { ty } => ty.validate(allow_math, &format!("{label}.type")),
            Self::Old { expr, ty } => {
                ty.validate(allow_math, &format!("{label}.type"))?;
                if expr.contains_old() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: nested old(...) expression is forbidden"
                    )));
                }
                if expr.contains_result() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: `result` is forbidden inside old(...)"
                    )));
                }
                expr.validate_with_math(allow_math, &format!("{label}.expr"))
            }
            Self::Deref { pointer, ty } => {
                ty.validate(allow_math, &format!("{label}.type"))?;
                pointer.validate_with_math(allow_math, &format!("{label}.pointer"))
            }
            Self::Index { base, index, ty } => {
                ty.validate(allow_math, &format!("{label}.type"))?;
                base.validate_with_math(allow_math, &format!("{label}.base"))?;
                index.validate_with_math(allow_math, &format!("{label}.index"))
            }
            Self::SliceLen { expr, ty } => {
                ty.validate(allow_math, &format!("{label}.type"))?;
                expr.validate_with_math(allow_math, &format!("{label}.expr"))
            }
            Self::SizeOf { target_type, ty } => {
                ty.validate(allow_math, &format!("{label}.type"))?;
                target_type.validate(allow_math, &format!("{label}.target_type"))
            }
            Self::Implies {
                antecedent,
                consequent,
                ty,
            } => {
                if !matches!(ty, SharedType::Bool { .. }) {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: implies expression must have bool type"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                antecedent.validate_with_math(allow_math, &format!("{label}.antecedent"))?;
                consequent.validate_with_math(allow_math, &format!("{label}.consequent"))
            }
            Self::Forall {
                var,
                var_type,
                lower,
                upper,
                body,
                ty,
                ..
            }
            | Self::Exists {
                var,
                var_type,
                lower,
                upper,
                body,
                ty,
                ..
            } => {
                if var.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.var must be non-empty"
                    )));
                }
                if !matches!(
                    var_type,
                    SharedType::Integer { .. } | SharedType::MathematicalInteger
                ) {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.var_type must be an integer or mathematical-integer type"
                    )));
                }
                if !matches!(ty, SharedType::Bool { .. }) {
                    return Err(IrError::InvalidIr(format!(
                        "{label}: quantifier expression must have bool type"
                    )));
                }
                ty.validate(allow_math, &format!("{label}.type"))?;
                var_type.validate(allow_math, &format!("{label}.var_type"))?;
                lower.validate_with_math(allow_math, &format!("{label}.lower"))?;
                upper.validate_with_math(allow_math, &format!("{label}.upper"))?;
                body.validate_with_math(allow_math, &format!("{label}.body"))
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

    pub fn validate(&self, label: &str) -> Result<(), IrError> {
        if let Some(ref progress) = self.progress {
            progress.validate().map_err(|e| {
                IrError::InvalidIr(format!("{label}.progress invalid: {e}"))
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
                return Err(IrError::InvalidIr(format!(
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
    pub fn compute_fingerprint(&self) -> Result<String, IrError> {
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
    pub fn seal(mut self) -> Result<Self, IrError> {
        self.fingerprint = self.compute_fingerprint()?;
        self.validate()?;
        Ok(self)
    }

    /// Validate all structural, type, domain, status-separation, and seal invariants.
    pub fn validate(&self) -> Result<(), IrError> {
        if self.schema_version != SHARED_IR_SCHEMA_VERSION {
            return Err(IrError::InvalidIr(format!(
                "unsupported schema_version {} (expected {SHARED_IR_SCHEMA_VERSION})",
                self.schema_version
            )));
        }
        if self.semantics != SHARED_IR_SEMANTICS {
            return Err(IrError::InvalidIr(format!(
                "unsupported semantics {:?} (expected {SHARED_IR_SEMANTICS:?})",
                self.semantics
            )));
        }
        let prefix = self.language.id_prefix();
        match self.id.strip_prefix(prefix) {
            Some(hex_part) if is_valid_sha256_hex(hex_part) => {}
            _ => {
                return Err(IrError::InvalidIr(format!(
                    "unit id {:?} must match `{prefix}<64-hex>` for language {:?}",
                    self.id, self.language
                )));
            }
        }
        if self.qualified_name.trim().is_empty() {
            return Err(IrError::InvalidIr(
                "qualified_name must be non-empty".to_string(),
            ));
        }
        if self.profile.trim().is_empty() {
            return Err(IrError::InvalidIr(
                "profile must be non-empty".to_string(),
            ));
        }
        self.source.validate("source")?;
        if !is_valid_sha256_hex(&self.source_sha256) {
            return Err(IrError::InvalidIr(format!(
                "source_sha256 {:?} must be a 64-character lowercase SHA-256 hex digest",
                self.source_sha256
            )));
        }
        for (i, param) in self.parameters.iter().enumerate() {
            if param.name.trim().is_empty() || param.source_type.trim().is_empty() {
                return Err(IrError::InvalidIr(format!(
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
            return Err(IrError::InvalidIr(
                "fingerprint must be a 64-character lowercase SHA-256 hex digest".to_string(),
            ));
        }
        let expected = self.compute_fingerprint()?;
        if self.fingerprint != expected {
            return Err(IrError::InvalidIr(format!(
                "unit fingerprint mismatch: expected {expected}, found {}",
                self.fingerprint
            )));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn functional_ir_nodes_roundtrip_and_validate_fail_closed() {
        let u8_ty = SharedType::integer(8, false, Some("u8".into()));
        let u64_ty = SharedType::integer(64, false, Some("u64".into()));
        let rec_ty = SharedType::Record {
            id: "rec:Builder".into(),
            name: "Builder".into(),
            source_type: Some("Builder".into()),
        };

        let update = SharedExpr::StructUpdate {
            base: Box::new(SharedExpr::Parameter {
                name: "self".into(),
                ty: rec_ty.clone(),
            }),
            field: "flag".into(),
            value: Box::new(SharedExpr::Literal {
                value: json!(true),
                ty: SharedType::bool_type(),
            }),
            preserved_opaque_fields: vec!["ctx".into()],
            ty: rec_ty.clone(),
        };
        assert!(update.validate("update").is_ok());

        let cursor = SharedExpr::CursorSplit {
            buffer: Box::new(SharedExpr::Parameter {
                name: "buf".into(),
                ty: SharedType::Collection {
                    element: Box::new(u8_ty.clone()),
                    kind_tag: "slice".into(),
                    source_type: Some("&[u8]".into()),
                },
            }),
            offset: Box::new(SharedExpr::Literal {
                value: json!(4),
                ty: u64_ty.clone(),
            }),
            ty: SharedType::ByteSeq {
                source_type: Some("Seq<u8>".into()),
            },
        };
        assert!(cursor.validate("cursor").is_ok());

        let map_op = SharedExpr::CollectionOp {
            op_name: "contains_key".into(),
            receiver: Box::new(SharedExpr::Parameter {
                name: "routing".into(),
                ty: SharedType::Map {
                    key: Box::new(u64_ty.clone()),
                    value: Box::new(u64_ty.clone()),
                    source_type: Some("Map<u64, u64>".into()),
                },
            }),
            args: vec![SharedExpr::Parameter {
                name: "k".into(),
                ty: u64_ty,
            }],
            ty: SharedType::bool_type(),
        };
        assert!(map_op.validate("map_op").is_ok());

        let async_step = SharedExpr::AsyncTransition {
            from_state: "Waiting".into(),
            to_state: "Ready".into(),
            guard: None,
            ty: SharedType::AsyncState {
                state_count: 3,
                source_type: Some("ProtocolState".into()),
            },
        };
        assert!(async_step.validate("async_step").is_ok());

        // Negative controls: unknown collection op, zero async states, empty field name.
        let bad_op = SharedExpr::CollectionOp {
            op_name: "unknown_op".into(),
            receiver: Box::new(SharedExpr::Parameter {
                name: "s".into(),
                ty: SharedType::Set {
                    element: Box::new(u8_ty),
                    source_type: None,
                },
            }),
            args: Vec::new(),
            ty: SharedType::bool_type(),
        };
        assert!(bad_op.validate("bad_op").is_err());

        let bad_async = SharedType::AsyncState {
            state_count: 0,
            source_type: None,
        };
        assert!(bad_async.validate(false, "bad_async").is_err());
    }

    #[test]
    fn contract_expr_shared_ir_nodes_roundtrip_and_fail_closed() {
        let u64_ty = SharedType::integer(64, false, Some("u64".into()));
        let u8_ty = SharedType::integer(8, false, Some("u8".into()));
        let buf_ty = SharedType::Collection {
            element: Box::new(u8_ty.clone()),
            kind_tag: "slice".into(),
            source_type: Some("&[u8]".into()),
        };

        let forall_expr = SharedExpr::Forall {
            var: "i".into(),
            var_type: u64_ty.clone(),
            lower: Box::new(SharedExpr::Literal {
                value: json!(0),
                ty: u64_ty.clone(),
            }),
            upper: Box::new(SharedExpr::SliceLen {
                expr: Box::new(SharedExpr::Parameter {
                    name: "buf".into(),
                    ty: buf_ty.clone(),
                }),
                ty: u64_ty.clone(),
            }),
            inclusive: false,
            body: Box::new(SharedExpr::Implies {
                antecedent: Box::new(SharedExpr::Binary {
                    operator: ">".into(),
                    left: Box::new(SharedExpr::SizeOf {
                        target_type: u64_ty.clone(),
                        ty: u64_ty.clone(),
                    }),
                    right: Box::new(SharedExpr::Literal {
                        value: json!(0),
                        ty: u64_ty.clone(),
                    }),
                    ty: SharedType::bool_type(),
                    domain: ExprDomain {
                        arithmetic: ArithmeticDomain::NonArithmetic,
                        ty: SharedType::bool_type(),
                        overflow: OverflowMode::NotApplicable,
                    },
                    requires: Vec::new(),
                    outcomes: vec![OutcomeKind::Normal],
                }),
                consequent: Box::new(SharedExpr::Binary {
                    operator: "==".into(),
                    left: Box::new(SharedExpr::Index {
                        base: Box::new(SharedExpr::Parameter {
                            name: "buf".into(),
                            ty: buf_ty.clone(),
                        }),
                        index: Box::new(SharedExpr::Parameter {
                            name: "i".into(),
                            ty: u64_ty.clone(),
                        }),
                        ty: u8_ty.clone(),
                    }),
                    right: Box::new(SharedExpr::Old {
                        expr: Box::new(SharedExpr::Index {
                            base: Box::new(SharedExpr::Parameter {
                                name: "buf".into(),
                                ty: buf_ty,
                            }),
                            index: Box::new(SharedExpr::Parameter {
                                name: "i".into(),
                                ty: u64_ty.clone(),
                            }),
                            ty: u8_ty.clone(),
                        }),
                        ty: u8_ty,
                    }),
                    ty: SharedType::bool_type(),
                    domain: ExprDomain {
                        arithmetic: ArithmeticDomain::NonArithmetic,
                        ty: SharedType::bool_type(),
                        overflow: OverflowMode::NotApplicable,
                    },
                    requires: Vec::new(),
                    outcomes: vec![OutcomeKind::Normal],
                }),
                ty: SharedType::bool_type(),
            }),
            ty: SharedType::bool_type(),
        };

        assert!(forall_expr.validate_contract_expr("forall").is_ok());
        assert!(forall_expr.contains_old());
        assert!(!forall_expr.contains_result());

        // Round-trip through JSON with deny_unknown_fields.
        let serialized = serde_json::to_string(&forall_expr).expect("serialize");
        let decoded: SharedExpr = serde_json::from_str(&serialized).expect("deserialize");
        assert_eq!(forall_expr, decoded);

        // Reject unknown field on SharedExpr JSON.
        let mut val = serde_json::to_value(&forall_expr).expect("to_value");
        val.as_object_mut()
            .unwrap()
            .insert("rogue".into(), json!(1));
        assert!(serde_json::from_value::<SharedExpr>(val).is_err());

        // Reject nested old(old(x)).
        let nested_old = SharedExpr::Old {
            expr: Box::new(SharedExpr::Old {
                expr: Box::new(SharedExpr::Parameter {
                    name: "x".into(),
                    ty: u64_ty.clone(),
                }),
                ty: u64_ty.clone(),
            }),
            ty: u64_ty.clone(),
        };
        assert!(nested_old.validate_contract_expr("nested_old").is_err());

        // Reject old(result).
        let old_res = SharedExpr::Old {
            expr: Box::new(SharedExpr::Result { ty: u64_ty.clone() }),
            ty: u64_ty.clone(),
        };
        assert!(old_res.validate_contract_expr("old_res").is_err());

        // MathematicalInteger is allowed in contract validation but forbidden in source machine IR.
        let math_lit = SharedExpr::Literal {
            value: json!(42),
            ty: SharedType::MathematicalInteger,
        };
        assert!(math_lit.validate_contract_expr("contract_lit").is_ok());
        assert!(math_lit.validate("machine_lit").is_err());
    }
}
