//! Native C++ scalar verification IR v1 schema (`cpp-contracts.scalar-cpp23.v1`)
//! and fail-closed structural validator.

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

use crate::error::CppFrontendError;
use crate::ir::identity::current_identity;

/// Scalar IR schema version.
pub const IR_SCHEMA_VERSION: u32 = 1;

/// Scalar IR semantics identifier.
pub const IR_SEMANTICS: &str = "cpp-contracts.scalar-cpp23.v1";

/// Extraction or closure status of an IR function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ExtractionStatus {
    Extracted,
    Incomplete,
    Unsupported,
}

/// Scalar IR type descriptor.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum IrType {
    Integer {
        bits: u16,
        signed: bool,
        cpp: String,
    },
    Bool {
        bits: u8,
        signed: bool,
    },
    Pointer {
        bits: u16,
        pointee: Box<IrType>,
    },
    Void,
    Null,
}

impl IrType {
    pub fn bool_type() -> Self {
        Self::Bool {
            bits: 1,
            signed: false,
        }
    }

    pub fn integer(bits: u16, signed: bool, cpp: impl Into<String>) -> Self {
        Self::Integer {
            bits,
            signed,
            cpp: cpp.into(),
        }
    }

    pub fn is_signed_int(&self) -> bool {
        matches!(self, Self::Integer { signed: true, .. })
    }

    pub fn is_integral(&self) -> bool {
        matches!(self, Self::Integer { .. } | Self::Bool { .. })
    }

    /// Type compatibility for runtime object access (ignores leading `const ` on integers).
    pub fn compatible_with(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Self::Integer {
                    bits: lb,
                    signed: ls,
                    cpp: lc,
                },
                Self::Integer {
                    bits: rb,
                    signed: rs,
                    cpp: rc,
                },
            ) => {
                lb == rb
                    && ls == rs
                    && lc.strip_prefix("const ").unwrap_or(lc)
                        == rc.strip_prefix("const ").unwrap_or(rc)
            }
            _ => self == other,
        }
    }
}

/// Source coordinate in IR nodes.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrSourceLoc {
    pub file: String,
    pub line: u32,
    pub column: u32,
    pub offset: u32,
}

/// Source extent (`begin`..`end`) in IR nodes.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrSourceSpan {
    pub begin: IrSourceLoc,
    pub end: IrSourceLoc,
}

impl IrSourceSpan {
    pub fn point(file: impl Into<String>, line: u32, column: u32, offset: u32) -> Self {
        let loc = IrSourceLoc {
            file: file.into(),
            line,
            column,
            offset,
        };
        Self {
            begin: loc.clone(),
            end: loc,
        }
    }
}

/// Variable / parameter / catch-object descriptor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrVariable {
    pub id: String,
    pub name: String,
    #[serde(rename = "type")]
    pub ty: IrType,
    pub source: IrSourceSpan,
}

/// Arithmetic & overflow domain descriptor on unary/binary/assign IR nodes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrDomain {
    pub arithmetic: String,
    #[serde(rename = "type")]
    pub ty: IrType,
    pub overflow: String,
}

impl IrDomain {
    pub fn for_type(ty: &IrType) -> Self {
        match ty {
            IrType::Integer { signed, .. } => Self {
                arithmetic: "machine".to_string(),
                ty: ty.clone(),
                overflow: if *signed {
                    "undefined"
                } else {
                    "modulo-2^bits"
                }
                .to_string(),
            },
            IrType::Bool { .. } => Self {
                arithmetic: "machine".to_string(),
                ty: ty.clone(),
                overflow: "modulo-2^bits".to_string(),
            },
            _ => Self {
                arithmetic: "non-arithmetic".to_string(),
                ty: ty.clone(),
                overflow: "not-applicable".to_string(),
            },
        }
    }
}

/// Fixed scalar scope cleanup policy.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrCleanupPolicy {
    pub order: String,
    pub on: Vec<String>,
    pub transition: String,
    pub nontrivial_destructors: String,
}

impl IrCleanupPolicy {
    pub fn scalar_default() -> Self {
        Self {
            order: "reverse-completed-declarations".to_string(),
            on: vec![
                "fallthrough".to_string(),
                "return".to_string(),
                "break".to_string(),
                "continue".to_string(),
                "exception".to_string(),
            ],
            transition: "end-scalar-lifetime".to_string(),
            nontrivial_destructors: "unsupported".to_string(),
        }
    }
}

/// Fixed scalar exception payload lifetime policy.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrExceptionLifetime {
    pub begin: String,
    pub end: String,
    pub representation: String,
}

impl IrExceptionLifetime {
    pub fn scalar_default() -> Self {
        Self {
            begin: "after-payload-evaluation".to_string(),
            end: "after-last-handler".to_string(),
            representation: "scalar-payload".to_string(),
        }
    }
}

/// Addressable place (lvalue) node in scalar IR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case", deny_unknown_fields)]
pub enum IrPlace {
    Variable {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        variable: String,
    },
    Deref {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        pointer: Box<IrExpr>,
        requires: Vec<String>,
    },
}

impl IrPlace {
    pub fn id(&self) -> &str {
        match self {
            Self::Variable { id, .. } | Self::Deref { id, .. } => id,
        }
    }

    pub fn ty(&self) -> &IrType {
        match self {
            Self::Variable { ty, .. } | Self::Deref { ty, .. } => ty,
        }
    }

    pub fn source(&self) -> &IrSourceSpan {
        match self {
            Self::Variable { source, .. } | Self::Deref { source, .. } => source,
        }
    }
}

/// Expression node in scalar IR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case", deny_unknown_fields)]
pub enum IrExpr {
    Literal {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        /// `Some(n)` for integer/bool literals (bool: 0/1); `None` for `nullptr`.
        value: Option<i128>,
    },
    Load {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        place: Box<IrPlace>,
        requires: Vec<String>,
    },
    Address {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        place: Box<IrPlace>,
    },
    Discard {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        place: Option<Box<IrPlace>>,
        expression: Option<Box<IrExpr>>,
    },
    Convert {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        value: Box<IrExpr>,
        rule: String,
    },
    Binary {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        operator: String,
        left: Box<IrExpr>,
        right: Box<IrExpr>,
        domain: IrDomain,
        requires: Vec<String>,
        evaluation: String,
    },
    Unary {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        operator: String,
        operand: Box<IrExpr>,
        domain: IrDomain,
        requires: Vec<String>,
    },
    Assign {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        place: Box<IrPlace>,
        value: Box<IrExpr>,
        operator: String,
        domain: IrDomain,
        requires: Vec<String>,
        evaluation: String,
    },
    Conditional {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        condition: Box<IrExpr>,
        then_expr: Box<IrExpr>,
        else_expr: Box<IrExpr>,
    },
    Call {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        target: String,
        arguments: Vec<IrExpr>,
        outcomes: Vec<String>,
        evaluation: String,
    },
    Allocate {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        initializer: Option<Box<IrExpr>>,
        allocated_type: IrType,
        outcomes: Vec<String>,
        allocation_kind: String,
    },
    Deallocate {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        pointer: Box<IrExpr>,
        requires: Vec<String>,
        allocation_kind: String,
    },
    Throw {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        value: Box<IrExpr>,
        exception_type: IrType,
        outcomes: Vec<String>,
        lifetime: IrExceptionLifetime,
    },
}

impl IrExpr {
    pub fn id(&self) -> &str {
        match self {
            Self::Literal { id, .. }
            | Self::Load { id, .. }
            | Self::Address { id, .. }
            | Self::Discard { id, .. }
            | Self::Convert { id, .. }
            | Self::Binary { id, .. }
            | Self::Unary { id, .. }
            | Self::Assign { id, .. }
            | Self::Conditional { id, .. }
            | Self::Call { id, .. }
            | Self::Allocate { id, .. }
            | Self::Deallocate { id, .. }
            | Self::Throw { id, .. } => id,
        }
    }

    pub fn ty(&self) -> &IrType {
        match self {
            Self::Literal { ty, .. }
            | Self::Load { ty, .. }
            | Self::Address { ty, .. }
            | Self::Discard { ty, .. }
            | Self::Convert { ty, .. }
            | Self::Binary { ty, .. }
            | Self::Unary { ty, .. }
            | Self::Assign { ty, .. }
            | Self::Conditional { ty, .. }
            | Self::Call { ty, .. }
            | Self::Allocate { ty, .. }
            | Self::Deallocate { ty, .. }
            | Self::Throw { ty, .. } => ty,
        }
    }

    pub fn source(&self) -> &IrSourceSpan {
        match self {
            Self::Literal { source, .. }
            | Self::Load { source, .. }
            | Self::Address { source, .. }
            | Self::Discard { source, .. }
            | Self::Convert { source, .. }
            | Self::Binary { source, .. }
            | Self::Unary { source, .. }
            | Self::Assign { source, .. }
            | Self::Conditional { source, .. }
            | Self::Call { source, .. }
            | Self::Allocate { source, .. }
            | Self::Deallocate { source, .. }
            | Self::Throw { source, .. } => source,
        }
    }

    /// True iff this expression contains any side-effecting subexpression.
    pub fn is_effectful(&self) -> bool {
        match self {
            Self::Assign { .. }
            | Self::Call { .. }
            | Self::Allocate { .. }
            | Self::Deallocate { .. }
            | Self::Throw { .. } => true,
            Self::Literal { .. } => false,
            Self::Load { place, .. } | Self::Address { place, .. } => place_effectful(place),
            Self::Discard {
                place, expression, ..
            } => {
                place.as_deref().is_some_and(place_effectful)
                    || expression.as_deref().is_some_and(Self::is_effectful)
            }
            Self::Convert { value, .. } => value.is_effectful(),
            Self::Unary { operand, .. } => operand.is_effectful(),
            Self::Binary { left, right, .. } => left.is_effectful() || right.is_effectful(),
            Self::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => condition.is_effectful() || then_expr.is_effectful() || else_expr.is_effectful(),
        }
    }
}

fn place_effectful(place: &IrPlace) -> bool {
    match place {
        IrPlace::Variable { .. } => false,
        IrPlace::Deref { pointer, .. } => pointer.is_effectful(),
    }
}

/// Catch handler clause inside an `IrStmt::Try`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrCatchHandler {
    pub id: String,
    pub source: IrSourceSpan,
    #[serde(rename = "type")]
    pub ty: IrType,
    pub variable: Option<IrVariable>,
    pub exception_type: Option<IrType>,
    pub body: Box<IrStmt>,
}

/// Statement node in scalar IR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case", deny_unknown_fields)]
pub enum IrStmt {
    Scope {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        statements: Vec<IrStmt>,
        cleanup: IrCleanupPolicy,
    },
    Declare {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        variable: IrVariable,
        initializer: Option<IrExpr>,
    },
    DeclGroup {
        declarations: Vec<IrStmt>,
    },
    Evaluate {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        expression: IrExpr,
    },
    If {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        condition: IrExpr,
        then_branch: Box<IrStmt>,
        else_branch: Option<Box<IrStmt>>,
    },
    While {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        condition: IrExpr,
        body: Box<IrStmt>,
    },
    Return {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        value: Option<IrExpr>,
    },
    Break {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
    },
    Continue {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
    },
    Try {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
        body: Box<IrStmt>,
        handlers: Vec<IrCatchHandler>,
    },
    Nop {
        id: String,
        source: IrSourceSpan,
        #[serde(rename = "type")]
        ty: IrType,
    },
}

/// Complete lowered IR function entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrFunction {
    pub id: String,
    pub usr: String,
    pub qualified_name: String,
    pub canonical_signature: String,
    pub noexcept: bool,
    pub extraction_status: ExtractionStatus,
    pub closure_status: ExtractionStatus,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unsupported_reason: Option<String>,
    pub parameters: Vec<IrVariable>,
    pub result_type: IrType,
    pub body: Option<IrStmt>,
    #[serde(default)]
    pub dependencies: Vec<String>,
    pub ir_fingerprint: String,
}

/// Profile-level IR extraction bucket.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrProfile {
    pub id: String,
    pub status: String,
    pub functions: Vec<IrFunction>,
}

/// Top-level verification IR report (`schema_version: 1`, `semantics: cpp-contracts.scalar-cpp23.v1`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrReport {
    pub schema_version: u32,
    pub kind: String,
    pub semantics: String,
    pub implementation_fingerprint: String,
    pub source_revision: Option<String>,
    pub profiles: Vec<IrProfile>,
}

// ============================================================================
// Fail-Closed Structural Validators
// ============================================================================

/// Validate an `IrType` descriptor fail-closed.
pub fn validate_ir_type(ty: &IrType) -> Result<(), CppFrontendError> {
    match ty {
        IrType::Integer { bits, cpp, .. } => {
            if !matches!(*bits, 8 | 16 | 32 | 64) {
                return Err(CppFrontendError::Ir(format!(
                    "invalid machine integer width {bits}"
                )));
            }
            if cpp.trim().is_empty() {
                return Err(CppFrontendError::Ir(
                    "integer IR type requires non-empty cpp spelling".to_string(),
                ));
            }
        }
        IrType::Bool { bits, signed } => {
            if *bits != 1 || *signed {
                return Err(CppFrontendError::Ir(
                    "invalid bool domain (must have bits=1, signed=false)".to_string(),
                ));
            }
        }
        IrType::Pointer { bits, pointee } => {
            if !matches!(*bits, 8 | 16 | 32 | 64) {
                return Err(CppFrontendError::Ir(format!(
                    "invalid pointer width {bits}"
                )));
            }
            validate_ir_type(pointee)?;
        }
        IrType::Void | IrType::Null => {}
    }
    Ok(())
}

fn validate_span(span: &IrSourceSpan) -> Result<(), CppFrontendError> {
    if span.begin.file.trim().is_empty() || span.end.file.trim().is_empty() {
        return Err(CppFrontendError::Ir(
            "IR node missing source file location".to_string(),
        ));
    }
    Ok(())
}

fn validate_variable(var: &IrVariable) -> Result<(), CppFrontendError> {
    if var.id.trim().is_empty() {
        return Err(CppFrontendError::Ir(
            "IR variable requires non-empty id".to_string(),
        ));
    }
    validate_ir_type(&var.ty)?;
    validate_span(&var.source)
}

fn validate_domain(dom: &IrDomain) -> Result<(), CppFrontendError> {
    validate_ir_type(&dom.ty)?;
    if !matches!(dom.arithmetic.as_str(), "machine" | "non-arithmetic")
        || !matches!(
            dom.overflow.as_str(),
            "undefined" | "modulo-2^bits" | "not-applicable"
        )
    {
        return Err(CppFrontendError::Ir(format!(
            "invalid arithmetic domain ({}, {})",
            dom.arithmetic, dom.overflow
        )));
    }
    Ok(())
}

fn register_node_id(id: &str, seen: &mut BTreeSet<String>) -> Result<(), CppFrontendError> {
    if id.trim().is_empty() || !seen.insert(id.to_string()) {
        return Err(CppFrontendError::Ir(format!(
            "invalid or duplicate IR node identity `{id}`"
        )));
    }
    Ok(())
}

fn validate_place(place: &IrPlace, seen: &mut BTreeSet<String>) -> Result<(), CppFrontendError> {
    register_node_id(place.id(), seen)?;
    validate_ir_type(place.ty())?;
    validate_span(place.source())?;
    match place {
        IrPlace::Variable { variable, .. } => {
            if variable.trim().is_empty() {
                return Err(CppFrontendError::Ir(
                    "variable place requires non-empty variable reference".to_string(),
                ));
            }
        }
        IrPlace::Deref { pointer, .. } => {
            validate_expr(pointer, seen)?;
        }
    }
    Ok(())
}

const VALID_UNARY_OPS: &[&str] = &["+", "-", "~", "!"];
const VALID_BINARY_OPS: &[&str] = &[
    "+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=", "&&",
    "||", ",",
];
const VALID_ASSIGN_OPS: &[&str] = &[
    "=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "|=", "^=",
];
const VALID_CONVERT_RULES: &[&str] = &[
    "nonzero",
    "nonnull",
    "null-pointer",
    "congruent-modulo-destination-width",
];

fn validate_expr(expr: &IrExpr, seen: &mut BTreeSet<String>) -> Result<(), CppFrontendError> {
    register_node_id(expr.id(), seen)?;
    validate_ir_type(expr.ty())?;
    validate_span(expr.source())?;
    match expr {
        IrExpr::Literal { ty, value, .. } => match ty {
            IrType::Null => {
                if value.is_some() {
                    return Err(CppFrontendError::Ir(
                        "null literal must have value None".to_string(),
                    ));
                }
            }
            IrType::Integer { .. } | IrType::Bool { .. } => {
                if value.is_none() {
                    return Err(CppFrontendError::Ir(
                        "integer/bool literal must carry a numeric value".to_string(),
                    ));
                }
            }
            _ => {
                return Err(CppFrontendError::Ir(
                    "invalid scalar literal type".to_string(),
                ));
            }
        },
        IrExpr::Load { place, .. } | IrExpr::Address { place, .. } => {
            validate_place(place, seen)?;
        }
        IrExpr::Discard {
            ty,
            place,
            expression,
            ..
        } => {
            if *ty != IrType::Void || (place.is_none() == expression.is_none()) {
                return Err(CppFrontendError::Ir(
                    "discard requires exactly one place or expression and a void result"
                        .to_string(),
                ));
            }
            if let Some(p) = place {
                validate_place(p, seen)?;
            }
            if let Some(e) = expression {
                validate_expr(e, seen)?;
            }
        }
        IrExpr::Convert { value, rule, .. } => {
            if !VALID_CONVERT_RULES.contains(&rule.as_str()) {
                return Err(CppFrontendError::Ir(format!(
                    "invalid conversion rule `{rule}`"
                )));
            }
            validate_expr(value, seen)?;
        }
        IrExpr::Unary {
            operator,
            operand,
            domain,
            ..
        } => {
            if !VALID_UNARY_OPS.contains(&operator.as_str()) {
                return Err(CppFrontendError::Ir(format!(
                    "invalid IR unary operator `{operator}`"
                )));
            }
            validate_domain(domain)?;
            validate_expr(operand, seen)?;
        }
        IrExpr::Binary {
            operator,
            left,
            right,
            domain,
            evaluation,
            ..
        } => {
            if !VALID_BINARY_OPS.contains(&operator.as_str()) {
                return Err(CppFrontendError::Ir(format!(
                    "invalid IR binary operator `{operator}`"
                )));
            }
            if !matches!(
                evaluation.as_str(),
                "short-circuit" | "left-before-right" | "pure-operands"
            ) {
                return Err(CppFrontendError::Ir(format!(
                    "invalid binary evaluation order `{evaluation}`"
                )));
            }
            validate_domain(domain)?;
            validate_expr(left, seen)?;
            validate_expr(right, seen)?;
        }
        IrExpr::Assign {
            place,
            value,
            operator,
            domain,
            evaluation,
            ..
        } => {
            if !VALID_ASSIGN_OPS.contains(&operator.as_str()) {
                return Err(CppFrontendError::Ir(format!(
                    "invalid IR assign operator `{operator}`"
                )));
            }
            if evaluation != "right-before-left" {
                return Err(CppFrontendError::Ir(format!(
                    "invalid assign evaluation order `{evaluation}`"
                )));
            }
            validate_domain(domain)?;
            validate_place(place, seen)?;
            validate_expr(value, seen)?;
        }
        IrExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => {
            validate_expr(condition, seen)?;
            validate_expr(then_expr, seen)?;
            validate_expr(else_expr, seen)?;
        }
        IrExpr::Call {
            target,
            arguments,
            outcomes,
            evaluation,
            ..
        } => {
            if target.trim().is_empty()
                || outcomes.is_empty()
                || evaluation != "pure-arguments"
            {
                return Err(CppFrontendError::Ir(
                    "invalid IR call descriptor".to_string(),
                ));
            }
            for arg in arguments {
                validate_expr(arg, seen)?;
            }
        }
        IrExpr::Allocate {
            initializer,
            allocated_type,
            outcomes,
            allocation_kind,
            ..
        } => {
            validate_ir_type(allocated_type)?;
            if outcomes.is_empty() || allocation_kind != "scalar-new" {
                return Err(CppFrontendError::Ir(
                    "invalid scalar allocation descriptor".to_string(),
                ));
            }
            if let Some(init) = initializer {
                validate_expr(init, seen)?;
            }
        }
        IrExpr::Deallocate {
            pointer,
            allocation_kind,
            ..
        } => {
            if allocation_kind != "scalar-new" {
                return Err(CppFrontendError::Ir(
                    "invalid scalar deallocation kind".to_string(),
                ));
            }
            validate_expr(pointer, seen)?;
        }
        IrExpr::Throw {
            value,
            exception_type,
            outcomes,
            lifetime,
            ..
        } => {
            validate_ir_type(exception_type)?;
            if outcomes.is_empty() || *lifetime != IrExceptionLifetime::scalar_default() {
                return Err(CppFrontendError::Ir(
                    "invalid scalar throw descriptor".to_string(),
                ));
            }
            validate_expr(value, seen)?;
        }
    }
    Ok(())
}

fn validate_stmt(
    stmt: &IrStmt,
    seen_nodes: &mut BTreeSet<String>,
    seen_vars: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    match stmt {
        IrStmt::DeclGroup { declarations } => {
            for d in declarations {
                validate_stmt(d, seen_nodes, seen_vars)?;
            }
        }
        IrStmt::Scope {
            id,
            source,
            ty,
            statements,
            cleanup,
        } => {
            register_node_id(id, seen_nodes)?;
            validate_ir_type(ty)?;
            validate_span(source)?;
            if *cleanup != IrCleanupPolicy::scalar_default() {
                return Err(CppFrontendError::Ir(
                    "invalid scalar cleanup descriptor".to_string(),
                ));
            }
            for s in statements {
                validate_stmt(s, seen_nodes, seen_vars)?;
            }
        }
        IrStmt::Declare {
            id,
            source,
            ty,
            variable,
            initializer,
        } => {
            register_node_id(id, seen_nodes)?;
            validate_ir_type(ty)?;
            validate_span(source)?;
            validate_variable(variable)?;
            if !seen_vars.insert(variable.id.clone()) {
                return Err(CppFrontendError::Ir(format!(
                    "duplicate variable declaration identity `{}`",
                    variable.id
                )));
            }
            if let Some(init) = initializer {
                validate_expr(init, seen_nodes)?;
            }
        }
        IrStmt::Evaluate {
            id,
            source,
            ty,
            expression,
        } => {
            register_node_id(id, seen_nodes)?;
            validate_ir_type(ty)?;
            validate_span(source)?;
            validate_expr(expression, seen_nodes)?;
        }
        IrStmt::If {
            id,
            source,
            ty,
            condition,
            then_branch,
            else_branch,
        } => {
            register_node_id(id, seen_nodes)?;
            validate_ir_type(ty)?;
            validate_span(source)?;
            validate_expr(condition, seen_nodes)?;
            validate_stmt(then_branch, seen_nodes, seen_vars)?;
            if let Some(el) = else_branch {
                validate_stmt(el, seen_nodes, seen_vars)?;
            }
        }
        IrStmt::While {
            id,
            source,
            ty,
            condition,
            body,
        } => {
            register_node_id(id, seen_nodes)?;
            validate_ir_type(ty)?;
            validate_span(source)?;
            validate_expr(condition, seen_nodes)?;
            validate_stmt(body, seen_nodes, seen_vars)?;
        }
        IrStmt::Return {
            id,
            source,
            ty,
            value,
        } => {
            register_node_id(id, seen_nodes)?;
            validate_ir_type(ty)?;
            validate_span(source)?;
            if let Some(v) = value {
                validate_expr(v, seen_nodes)?;
            }
        }
        IrStmt::Break { id, source, ty }
        | IrStmt::Continue { id, source, ty }
        | IrStmt::Nop { id, source, ty } => {
            register_node_id(id, seen_nodes)?;
            validate_ir_type(ty)?;
            validate_span(source)?;
        }
        IrStmt::Try {
            id,
            source,
            ty,
            body,
            handlers,
        } => {
            register_node_id(id, seen_nodes)?;
            validate_ir_type(ty)?;
            validate_span(source)?;
            validate_stmt(body, seen_nodes, seen_vars)?;
            for h in handlers {
                register_node_id(&h.id, seen_nodes)?;
                validate_ir_type(&h.ty)?;
                validate_span(&h.source)?;
                if let Some(ref ety) = h.exception_type {
                    validate_ir_type(ety)?;
                }
                if let Some(ref var) = h.variable {
                    validate_variable(var)?;
                    if !seen_vars.insert(var.id.clone()) {
                        return Err(CppFrontendError::Ir(format!(
                            "duplicate catch variable declaration identity `{}`",
                            var.id
                        )));
                    }
                }
                validate_stmt(&h.body, seen_nodes, seen_vars)?;
            }
        }
    }
    Ok(())
}

/// Validate a single `IrFunction` fail-closed.
pub fn validate_ir_function(func: &IrFunction) -> Result<(), CppFrontendError> {
    if func.id.trim().is_empty() {
        return Err(CppFrontendError::Ir(
            "IR function requires non-empty id".to_string(),
        ));
    }
    if func.extraction_status != ExtractionStatus::Extracted && func.body.is_some() {
        return Err(CppFrontendError::Ir(
            "partial unsupported bodies must not escape extraction".to_string(),
        ));
    }
    if func.closure_status == ExtractionStatus::Extracted
        && func.extraction_status != ExtractionStatus::Extracted
    {
        return Err(CppFrontendError::Ir(
            "extracted dependency closure requires an extracted function body".to_string(),
        ));
    }
    if func.extraction_status == ExtractionStatus::Extracted {
        validate_ir_type(&func.result_type)?;
        let mut seen_nodes = BTreeSet::new();
        let mut seen_vars = BTreeSet::new();
        for p in &func.parameters {
            validate_variable(p)?;
            if !seen_vars.insert(p.id.clone()) {
                return Err(CppFrontendError::Ir(format!(
                    "duplicate parameter identity `{}`",
                    p.id
                )));
            }
        }
        let body = func.body.as_ref().ok_or_else(|| {
            CppFrontendError::Ir("extracted IR function is missing body".to_string())
        })?;
        validate_stmt(body, &mut seen_nodes, &mut seen_vars)?;
    }
    Ok(())
}

/// Validate a complete `IrReport` fail-closed.
pub fn validate_ir_report(report: &IrReport) -> Result<(), CppFrontendError> {
    if report.schema_version != IR_SCHEMA_VERSION || report.semantics != IR_SEMANTICS {
        return Err(CppFrontendError::Ir(
            "unsupported IR schema or semantics version".to_string(),
        ));
    }
    if report.kind != "verification-ir" {
        return Err(CppFrontendError::Ir(
            "expected verification-ir kind".to_string(),
        ));
    }
    if report.implementation_fingerprint.trim().is_empty() {
        return Err(CppFrontendError::Ir(
            "missing extractor/semantics implementation identity".to_string(),
        ));
    }
    if report.implementation_fingerprint != current_identity()?.fingerprint {
        return Err(CppFrontendError::Ir(
            "IR report was produced by a different extractor/semantics implementation".to_string(),
        ));
    }
    for profile in &report.profiles {
        if !matches!(
            profile.status.as_str(),
            "extracted" | "unexamined" | "unsupported" | "tool-error"
        ) {
            return Err(CppFrontendError::Ir(format!(
                "invalid IR profile status `{}`",
                profile.status
            )));
        }
        let mut seen_fns = BTreeSet::new();
        for func in &profile.functions {
            if !seen_fns.insert(func.id.as_str()) {
                return Err(CppFrontendError::Ir(format!(
                    "duplicate canonical function identity `{}`",
                    func.id
                )));
            }
            validate_ir_function(func)?;
        }
    }
    Ok(())
}
