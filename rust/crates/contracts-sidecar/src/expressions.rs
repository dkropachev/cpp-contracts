//! Typed C++ contract specification expression parser and type/binding checker.
//!
//! Strictly parses restricted specification expressions without ever executing
//! annotation text. Enforces:
//! - Domain separation (`mathematical` vs `machine`) with explicit `math(...)` / `machine(...)` conversions.
//! - Phase rules (`result` only in normal `ensures` outside `old(...)`; `old(...)` only in `ensures`/`throws` and never nested; `exception` forbidden inside `old(...)`).
//! - Static type checking for literals, identifiers, unary/binary arithmetic, bitwise, shift, comparison, logical (`==>`, `&&`, `||`), conditional (`?:`), indexing (`[]`), pointer dereference (`->`), field access (`.`), ownership resources (`owns`, `borrowed`), pure free/AnTT calls, and pure member calls with `const`/ref-qualifier overload resolution.
//! - Explicit unproved obligations (`nonzero-divisor`, `machine-defined-behavior`, `shift-count-in-range`, `valid-index-and-lifetime`, `valid-pointer-and-lifetime`, `snapshot-value-and-reachable-heap`, `ownership-resource`, `model-correspondence`).
//! - Nesting depth limit preventing stack exhaustion on adversarial inputs.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::SidecarError;

/// Default maximum expression nesting depth to guard against recursive DoS.
pub const DEFAULT_MAX_EXPR_DEPTH: usize = 128;

/// Evaluation phase of a contract clause.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ContractPhase {
    Requires,
    Ensures,
    Throws,
    Invariant,
    Modifies,
}

/// Arithmetic evaluation domain for contract expressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ExprDomainMode {
    Mathematical,
    Machine,
}

/// Value category for result/expression lvalue tracking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ValueCategory {
    RValue,
    LValue,
}

/// Optional source anchor attached to typed expression AST nodes.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExprLocation {
    pub file: String,
    pub line: u32,
    pub column: u32,
}

/// Type descriptor for specification expressions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum ExprType {
    Bool {
        bits: u8,
        signed: bool,
    },
    Integer {
        bits: u16,
        signed: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cpp: Option<String>,
    },
    MathematicalInteger,
    Void,
    Pointer {
        bits: u16,
        pointee: Box<ExprType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cpp: Option<String>,
    },
    Array {
        pointee: Box<ExprType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        size: Option<i64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cpp: Option<String>,
    },
    Record {
        id: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cpp: Option<String>,
    },
    OwnershipResource,
    Symbolic {
        cpp: String,
        reason: String,
    },
}

impl ExprType {
    pub fn bool_type() -> Self {
        Self::Bool {
            bits: 1,
            signed: false,
        }
    }

    pub fn integer(bits: u16, signed: bool, cpp: Option<String>) -> Self {
        Self::Integer { bits, signed, cpp }
    }

    pub fn math_int() -> Self {
        Self::MathematicalInteger
    }

    pub fn is_bool(&self) -> bool {
        matches!(self, Self::Bool { .. })
    }

    pub fn is_integral_or_math(&self) -> bool {
        matches!(self, Self::Integer { .. } | Self::MathematicalInteger)
    }

    pub fn is_machine_integer(&self) -> bool {
        matches!(self, Self::Integer { .. })
    }

    pub fn cpp_spelling(&self) -> Option<&str> {
        match self {
            Self::Integer { cpp, .. }
            | Self::Pointer { cpp, .. }
            | Self::Array { cpp, .. }
            | Self::Record { cpp, .. } => cpp.as_deref(),
            Self::Symbolic { cpp, .. } => Some(cpp.as_str()),
            _ => None,
        }
    }

    pub fn kind_name(&self) -> &'static str {
        match self {
            Self::Bool { .. } => "bool",
            Self::Integer { .. } => "integer",
            Self::MathematicalInteger => "mathematical-integer",
            Self::Void => "void",
            Self::Pointer { .. } => "pointer",
            Self::Array { .. } => "array",
            Self::Record { .. } => "record",
            Self::OwnershipResource => "ownership-resource",
            Self::Symbolic { .. } => "symbolic",
        }
    }

    /// Structural type equality matching `expressions.py::same`:
    /// symbolic types preserve exact identity; concrete types compare canonical
    /// structure (record IDs, bit widths, signedness, pointee) ignoring `cpp` spelling.
    pub fn same_domain(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Symbolic { .. }, _) | (_, Self::Symbolic { .. }) => self == other,
            (
                Self::Bool {
                    bits: lb,
                    signed: ls,
                },
                Self::Bool {
                    bits: rb,
                    signed: rs,
                },
            ) => lb == rb && ls == rs,
            (
                Self::Integer {
                    bits: lb,
                    signed: ls,
                    ..
                },
                Self::Integer {
                    bits: rb,
                    signed: rs,
                    ..
                },
            ) => lb == rb && ls == rs,
            (Self::MathematicalInteger, Self::MathematicalInteger) => true,
            (Self::Void, Self::Void) => true,
            (Self::OwnershipResource, Self::OwnershipResource) => true,
            (
                Self::Pointer {
                    bits: lb,
                    pointee: lp,
                    ..
                },
                Self::Pointer {
                    bits: rb,
                    pointee: rp,
                    ..
                },
            ) => lb == rb && lp.same_domain(rp),
            (
                Self::Array {
                    pointee: lp,
                    size: ls,
                    ..
                },
                Self::Array {
                    pointee: rp,
                    size: rs,
                    ..
                },
            ) => ls == rs && lp.same_domain(rp),
            (Self::Record { id: lid, .. }, Self::Record { id: rid, .. }) => lid == rid,
            _ => false,
        }
    }
}

/// Method signature on a known C++ record for pure member call resolution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordMethodSig {
    pub target_id: String,
    pub parameters: Vec<ExprType>,
    pub result: ExprType,
    pub result_category: ValueCategory,
    pub is_const: bool,
    /// `"none"`, `"&"`, or `"&&"`.
    pub ref_qualifier: String,
    pub pure: bool,
}

/// Record layout schema exposing fields and methods to contract expressions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordSchema {
    pub id: String,
    pub usr: String,
    pub cpp: String,
    #[serde(default)]
    pub fields: BTreeMap<String, ExprType>,
    #[serde(default)]
    pub methods: BTreeMap<String, Vec<RecordMethodSig>>,
}

/// Free pure model or AnTT predicate signature.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PureModelSig {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_id: Option<String>,
    pub parameters: Vec<ExprType>,
    pub result: ExprType,
    pub result_category: ValueCategory,
    pub is_antt: bool,
}

/// Typing and binding environment for parsing a contract expression.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExprContext {
    pub symbols: BTreeMap<String, ExprType>,
    #[serde(default)]
    pub records: BTreeMap<String, RecordSchema>,
    #[serde(default)]
    pub models: BTreeMap<String, PureModelSig>,
    #[serde(default)]
    pub readonly_types: BTreeSet<String>,
    pub phase: ContractPhase,
    pub domain: ExprDomainMode,
    pub result_category: ValueCategory,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub location: Option<ExprLocation>,
    pub max_depth: usize,
}

impl Default for ExprContext {
    fn default() -> Self {
        Self {
            symbols: BTreeMap::new(),
            records: BTreeMap::new(),
            models: BTreeMap::new(),
            readonly_types: BTreeSet::new(),
            phase: ContractPhase::Ensures,
            domain: ExprDomainMode::Mathematical,
            result_category: ValueCategory::RValue,
            location: None,
            max_depth: DEFAULT_MAX_EXPR_DEPTH,
        }
    }
}

/// Unary expression operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum UnaryOp {
    #[serde(rename = "!")]
    Not,
    #[serde(rename = "-")]
    Neg,
    #[serde(rename = "+")]
    Plus,
    #[serde(rename = "~")]
    BitNot,
}

impl UnaryOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Not => "!",
            Self::Neg => "-",
            Self::Plus => "+",
            Self::BitNot => "~",
        }
    }
}

/// Binary expression operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BinaryOp {
    #[serde(rename = "==>")]
    Implies,
    #[serde(rename = "||")]
    Or,
    #[serde(rename = "&&")]
    And,
    #[serde(rename = "|")]
    BitOr,
    #[serde(rename = "^")]
    BitXor,
    #[serde(rename = "&")]
    BitAnd,
    #[serde(rename = "==")]
    Eq,
    #[serde(rename = "!=")]
    Ne,
    #[serde(rename = "<")]
    Lt,
    #[serde(rename = "<=")]
    Le,
    #[serde(rename = ">")]
    Gt,
    #[serde(rename = ">=")]
    Ge,
    #[serde(rename = "<<")]
    Shl,
    #[serde(rename = ">>")]
    Shr,
    #[serde(rename = "+")]
    Add,
    #[serde(rename = "-")]
    Sub,
    #[serde(rename = "*")]
    Mul,
    #[serde(rename = "/")]
    Div,
    #[serde(rename = "%")]
    Rem,
}

impl BinaryOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Implies => "==>",
            Self::Or => "||",
            Self::And => "&&",
            Self::BitOr => "|",
            Self::BitXor => "^",
            Self::BitAnd => "&",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::Shl => "<<",
            Self::Shr => ">>",
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
        }
    }

    const fn precedence(self) -> u8 {
        match self {
            Self::Implies => 1,
            Self::Or => 2,
            Self::And => 3,
            Self::BitOr => 4,
            Self::BitXor => 5,
            Self::BitAnd => 6,
            Self::Eq | Self::Ne => 7,
            Self::Lt | Self::Le | Self::Gt | Self::Ge => 8,
            Self::Shl | Self::Shr => 9,
            Self::Add | Self::Sub => 10,
            Self::Mul | Self::Div | Self::Rem => 11,
        }
    }

    const fn is_right_associative(self) -> bool {
        matches!(self, Self::Implies)
    }

    fn from_token(tok: &str) -> Option<Self> {
        match tok {
            "==>" => Some(Self::Implies),
            "||" => Some(Self::Or),
            "&&" => Some(Self::And),
            "|" => Some(Self::BitOr),
            "^" => Some(Self::BitXor),
            "&" => Some(Self::BitAnd),
            "==" => Some(Self::Eq),
            "!=" => Some(Self::Ne),
            "<" => Some(Self::Lt),
            "<=" => Some(Self::Le),
            ">" => Some(Self::Gt),
            ">=" => Some(Self::Ge),
            "<<" => Some(Self::Shl),
            ">>" => Some(Self::Shr),
            "+" => Some(Self::Add),
            "-" => Some(Self::Sub),
            "*" => Some(Self::Mul),
            "/" => Some(Self::Div),
            "%" => Some(Self::Rem),
            _ => None,
        }
    }
}

/// Ownership resource predicate kind (`owns` vs `borrowed`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum OwnershipOp {
    Owns,
    Borrowed,
}

/// Proof obligation attached to a typed expression node (always `status: "unproved"`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExprObligation {
    pub kind: String,
    pub status: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub operator: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub overflow: Option<String>,
}

impl ExprObligation {
    pub fn unproved(kind: impl Into<String>) -> Self {
        Self {
            kind: kind.into(),
            status: "unproved".to_string(),
            operator: None,
            overflow: None,
        }
    }
}

/// Discriminated AST payload of a `TypedExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case", deny_unknown_fields)]
pub enum TypedExprKind {
    LiteralBool {
        value: bool,
    },
    LiteralInt {
        value: i128,
    },
    Symbol {
        name: String,
    },
    ToMath {
        value: Box<TypedExpr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        obligation: Option<String>,
    },
    Old {
        value: Box<TypedExpr>,
        snapshot: String,
    },
    Unary {
        operator: UnaryOp,
        value: Box<TypedExpr>,
    },
    Binary {
        operator: BinaryOp,
        left: Box<TypedExpr>,
        right: Box<TypedExpr>,
        domain: ExprDomainMode,
    },
    Conditional {
        condition: Box<TypedExpr>,
        then_branch: Box<TypedExpr>,
        else_branch: Box<TypedExpr>,
    },
    Index {
        base: Box<TypedExpr>,
        index: Box<TypedExpr>,
    },
    Dereference {
        value: Box<TypedExpr>,
    },
    Field {
        base: Box<TypedExpr>,
        name: String,
    },
    Ownership {
        kind: OwnershipOp,
        arguments: Vec<TypedExpr>,
    },
    ModelCall {
        name: String,
        is_antt: bool,
        arguments: Vec<TypedExpr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        dependency: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        receiver: Option<Box<TypedExpr>>,
        trust: String,
    },
}

/// Fully type-checked contract expression AST node.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TypedExpr {
    pub kind: TypedExprKind,
    #[serde(rename = "type")]
    pub ty: ExprType,
    pub lvalue: bool,
    pub readonly: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub obligations: Vec<ExprObligation>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<ExprLocation>,
}

#[derive(Debug, Clone)]
struct Token {
    text: String,
    column: usize,
    is_int: bool,
}

fn tokenize(input: &str) -> Result<Vec<Token>, SidecarError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut tokens = Vec::new();

    while i < len {
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            break;
        }
        let col = i + 1;
        let b = bytes[i];

        // Multi-character operators (longest match first).
        if i + 2 < len && &bytes[i..i + 3] == b"==>" {
            tokens.push(Token {
                text: "==>".to_string(),
                column: col,
                is_int: false,
            });
            i += 3;
            continue;
        }
        if i + 1 < len {
            let two = &bytes[i..i + 2];
            if matches!(
                two,
                b"&&" | b"||" | b"==" | b"!=" | b"<=" | b">=" | b"->" | b"<<" | b">>"
            ) {
                tokens.push(Token {
                    text: std::str::from_utf8(two).unwrap().to_string(),
                    column: col,
                    is_int: false,
                });
                i += 2;
                continue;
            }
        }

        // Single-character punctuation/operators.
        if matches!(
            b,
            b'(' | b')'
                | b'.'
                | b','
                | b'['
                | b']'
                | b'?'
                | b':'
                | b'+'
                | b'-'
                | b'*'
                | b'/'
                | b'%'
                | b'<'
                | b'>'
                | b'!'
                | b'~'
                | b'&'
                | b'|'
                | b'^'
        ) {
            tokens.push(Token {
                text: (b as char).to_string(),
                column: col,
                is_int: false,
            });
            i += 1;
            continue;
        }

        // Integer literal (decimal or 0x hex).
        if b.is_ascii_digit() {
            let start = i;
            if b == b'0' && i + 1 < len && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
                i += 2;
                let hex_start = i;
                while i < len && bytes[i].is_ascii_hexdigit() {
                    i += 1;
                }
                if i == hex_start {
                    return Err(SidecarError::Expression {
                        message: "malformed hexadecimal integer literal".to_string(),
                        column: Some(col),
                    });
                }
            } else {
                while i < len && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            // Reject trailing identifier characters glued to numeric literal (e.g. `12abc`).
            if i < len && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                return Err(SidecarError::Expression {
                    message: format!("invalid integer literal suffix at column {col}"),
                    column: Some(col),
                });
            }
            tokens.push(Token {
                text: input[start..i].to_string(),
                column: col,
                is_int: true,
            });
            continue;
        }

        // Identifier or C++ qualified identifier (`a::b::c`).
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            while i + 2 < len
                && bytes[i] == b':'
                && bytes[i + 1] == b':'
                && (bytes[i + 2].is_ascii_alphabetic() || bytes[i + 2] == b'_')
            {
                i += 2;
                while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            }
            tokens.push(Token {
                text: input[start..i].to_string(),
                column: col,
                is_int: false,
            });
            continue;
        }

        return Err(SidecarError::Expression {
            message: format!("invalid expression token at column {col}"),
            column: Some(col),
        });
    }

    tokens.push(Token {
        text: "<end>".to_string(),
        column: len + 1,
        is_int: false,
    });
    Ok(tokens)
}

struct ExprParser<'a> {
    ctx: &'a ExprContext,
    tokens: Vec<Token>,
    index: usize,
    domain: ExprDomainMode,
    in_snapshot: bool,
    depth: usize,
}

impl<'a> ExprParser<'a> {
    fn new(text: &str, ctx: &'a ExprContext) -> Result<Self, SidecarError> {
        let tokens = tokenize(text)?;
        Ok(Self {
            ctx,
            tokens,
            index: 0,
            domain: ctx.domain,
            in_snapshot: false,
            depth: 0,
        })
    }

    fn err(&self, message: impl Into<String>) -> SidecarError {
        SidecarError::Expression {
            message: message.into(),
            column: self.tokens.get(self.index).map(|t| t.column),
        }
    }

    fn peek(&self) -> &str {
        &self.tokens[self.index].text
    }

    fn peek_token(&self) -> &Token {
        &self.tokens[self.index]
    }

    fn take(&mut self, expected: Option<&str>) -> Result<Token, SidecarError> {
        let tok = self.tokens[self.index].clone();
        if let Some(exp) = expected {
            if tok.text != exp {
                return Err(SidecarError::Expression {
                    message: format!("expected {exp:?}, got {:?}", tok.text),
                    column: Some(tok.column),
                });
            }
        }
        if tok.text == "<end>" {
            return Err(SidecarError::Expression {
                message: "incomplete expression".to_string(),
                column: Some(tok.column),
            });
        }
        self.index += 1;
        Ok(tok)
    }

    fn is_readonly(&self, ty: &ExprType) -> bool {
        ty.cpp_spelling()
            .is_some_and(|cpp| self.ctx.readonly_types.contains(cpp))
    }

    fn node(
        &self,
        kind: TypedExprKind,
        ty: ExprType,
        lvalue: bool,
        readonly: bool,
        obligations: Vec<ExprObligation>,
    ) -> TypedExpr {
        TypedExpr {
            kind,
            ty,
            lvalue,
            readonly,
            obligations,
            source: self.ctx.location.clone(),
        }
    }

    fn require_bool(&self, expr: &TypedExpr) -> Result<(), SidecarError> {
        if !expr.ty.is_bool() {
            return Err(self.err(format!("expected bool, got {}", expr.ty.kind_name())));
        }
        Ok(())
    }

    fn to_number(&self, expr: TypedExpr) -> Result<TypedExpr, SidecarError> {
        if !expr.ty.is_integral_or_math() {
            return Err(self.err("arithmetic requires integers"));
        }
        if self.domain == ExprDomainMode::Mathematical && expr.ty.is_machine_integer() {
            return Ok(self.node(
                TypedExprKind::ToMath {
                    value: Box::new(expr),
                    obligation: Some(
                        "exact machine value embedded in mathematical integers".to_string(),
                    ),
                },
                ExprType::MathematicalInteger,
                false,
                false,
                Vec::new(),
            ));
        }
        Ok(expr)
    }

    fn machine_pair(&self, mut left: TypedExpr, mut right: TypedExpr) -> Result<(TypedExpr, TypedExpr), SidecarError> {
        let promote_lit = |lit: &mut TypedExpr, other: &TypedExpr| -> Result<(), SidecarError> {
            if let (
                TypedExprKind::LiteralInt { value },
                ExprType::MathematicalInteger,
                ExprType::Integer { bits, signed, .. },
            ) = (&lit.kind, &lit.ty, &other.ty)
            {
                let eff_bits = (*bits as u32).saturating_sub(if *signed { 1 } else { 0 });
                let limit = if eff_bits >= 127 {
                    i128::MAX
                } else {
                    1i128 << eff_bits
                };
                if *value < 0 || *value >= limit {
                    return Err(self.err("literal is outside machine type range"));
                }
                lit.ty = other.ty.clone();
            }
            Ok(())
        };
        promote_lit(&mut left, &right)?;
        promote_lit(&mut right, &left)?;

        if !left.ty.is_machine_integer() || !right.ty.is_machine_integer() {
            return Err(self.err("machine arithmetic needs an original machine integer"));
        }
        Ok((left, right))
    }

    fn parse(mut self) -> Result<TypedExpr, SidecarError> {
        let expr = self.expression(0)?;
        if self.peek() != "<end>" {
            return Err(self.err(format!("unexpected {:?}", self.peek())));
        }
        Ok(expr)
    }

    fn enter_depth(&mut self) -> Result<(), SidecarError> {
        self.depth += 1;
        if self.depth > self.ctx.max_depth {
            return Err(self.err("expression nesting exceeds supported limit"));
        }
        Ok(())
    }

    fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn expression(&mut self, minimum: u8) -> Result<TypedExpr, SidecarError> {
        self.enter_depth()?;
        let res = self.expression_inner(minimum);
        self.leave_depth();
        res
    }

    fn expression_inner(&mut self, minimum: u8) -> Result<TypedExpr, SidecarError> {
        let mut left = self.prefix()?;
        while let Some(op) = BinaryOp::from_token(self.peek()) {
            let prec = op.precedence();
            if prec < minimum {
                break;
            }
            self.take(None)?;
            let next_min = if op.is_right_associative() {
                prec
            } else {
                prec + 1
            };
            let right = self.expression(next_min)?;

            left = match op {
                BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => {
                    self.require_bool(&left)?;
                    self.require_bool(&right)?;
                    self.node(
                        TypedExprKind::Binary {
                            operator: op,
                            left: Box::new(left),
                            right: Box::new(right),
                            domain: self.domain,
                        },
                        ExprType::bool_type(),
                        false,
                        false,
                        Vec::new(),
                    )
                }
                BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge => {
                    let (l, r) = if left.ty.is_integral_or_math() {
                        (self.to_number(left)?, self.to_number(right)?)
                    } else {
                        (left, right)
                    };
                    if !l.ty.same_domain(&r.ty) {
                        return Err(self.err("comparison has incompatible types"));
                    }
                    if !matches!(op, BinaryOp::Eq | BinaryOp::Ne) && !l.ty.is_integral_or_math() {
                        return Err(self.err("ordering requires integers"));
                    }
                    self.node(
                        TypedExprKind::Binary {
                            operator: op,
                            left: Box::new(l),
                            right: Box::new(r),
                            domain: self.domain,
                        },
                        ExprType::bool_type(),
                        false,
                        false,
                        Vec::new(),
                    )
                }
                BinaryOp::BitAnd
                | BinaryOp::BitOr
                | BinaryOp::BitXor
                | BinaryOp::Shl
                | BinaryOp::Shr => {
                    if !left.ty.is_integral_or_math() || !right.ty.is_integral_or_math() {
                        return Err(self.err("bitwise operations require integers"));
                    }
                    let (l, r) = self.machine_pair(left, right)?;
                    if !l.ty.same_domain(&r.ty) {
                        return Err(self.err("bitwise operands must share the same machine integer type"));
                    }
                    let signed = matches!(l.ty, ExprType::Integer { signed: true, .. });
                    let mut obligations = Vec::new();
                    if matches!(op, BinaryOp::Shl | BinaryOp::Shr) {
                        obligations.push(ExprObligation::unproved("shift-count-in-range"));
                    }
                    obligations.push(ExprObligation {
                        kind: "machine-defined-behavior".to_string(),
                        status: "unproved".to_string(),
                        operator: Some(op.as_str().to_string()),
                        overflow: Some(if signed {
                            "undefined".to_string()
                        } else {
                            "modulo-2^bits".to_string()
                        }),
                    });
                    let ty = l.ty.clone();
                    self.node(
                        TypedExprKind::Binary {
                            operator: op,
                            left: Box::new(l),
                            right: Box::new(r),
                            domain: ExprDomainMode::Machine,
                        },
                        ty,
                        false,
                        false,
                        obligations,
                    )
                }
                BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Rem => {
                    let mut l = self.to_number(left)?;
                    let mut r = self.to_number(right)?;
                    if self.domain == ExprDomainMode::Machine {
                        (l, r) = self.machine_pair(l, r)?;
                    }
                    if !l.ty.same_domain(&r.ty) {
                        return Err(self.err("mixed arithmetic domains require math() conversion"));
                    }
                    let mut obligations = Vec::new();
                    if matches!(op, BinaryOp::Div | BinaryOp::Rem) {
                        obligations.push(ExprObligation::unproved("nonzero-divisor"));
                    }
                    if self.domain == ExprDomainMode::Machine {
                        let signed = matches!(l.ty, ExprType::Integer { signed: true, .. });
                        obligations.push(ExprObligation {
                            kind: "machine-defined-behavior".to_string(),
                            status: "unproved".to_string(),
                            operator: Some(op.as_str().to_string()),
                            overflow: Some(if signed {
                                "undefined".to_string()
                            } else {
                                "modulo-2^bits".to_string()
                            }),
                        });
                    }
                    let ty = l.ty.clone();
                    self.node(
                        TypedExprKind::Binary {
                            operator: op,
                            left: Box::new(l),
                            right: Box::new(r),
                            domain: self.domain,
                        },
                        ty,
                        false,
                        false,
                        obligations,
                    )
                }
            };
        }

        if minimum == 0 && self.peek() == "?" {
            self.require_bool(&left)?;
            self.take(Some("?"))?;
            let mut yes = self.expression(0)?;
            self.take(Some(":"))?;
            let mut no = self.expression(0)?;
            if yes.ty.is_integral_or_math() {
                yes = self.to_number(yes)?;
                no = self.to_number(no)?;
                if self.domain == ExprDomainMode::Machine {
                    (yes, no) = self.machine_pair(yes, no)?;
                }
            }
            if !yes.ty.same_domain(&no.ty) {
                return Err(self.err("conditional branches have incompatible types"));
            }
            let ty = yes.ty.clone();
            let lvalue = yes.lvalue && no.lvalue;
            let readonly = yes.readonly || no.readonly;
            left = self.node(
                TypedExprKind::Conditional {
                    condition: Box::new(left),
                    then_branch: Box::new(yes),
                    else_branch: Box::new(no),
                },
                ty,
                lvalue,
                readonly,
                Vec::new(),
            );
        }
        Ok(left)
    }

    fn prefix(&mut self) -> Result<TypedExpr, SidecarError> {
        self.enter_depth()?;
        let res = self.prefix_inner();
        self.leave_depth();
        res
    }

    fn prefix_inner(&mut self) -> Result<TypedExpr, SidecarError> {
        let tok = self.take(None)?;
        let mut node = match tok.text.as_str() {
            "!" | "-" | "+" | "~" => {
                let op = match tok.text.as_str() {
                    "!" => UnaryOp::Not,
                    "-" => UnaryOp::Neg,
                    "+" => UnaryOp::Plus,
                    _ => UnaryOp::BitNot,
                };
                let mut val = self.prefix()?;
                let mut obligations = Vec::new();
                let ty = match op {
                    UnaryOp::Not => {
                        self.require_bool(&val)?;
                        ExprType::bool_type()
                    }
                    UnaryOp::BitNot => {
                        if !val.ty.is_machine_integer() {
                            return Err(self.err("bitwise negation requires a machine integer"));
                        }
                        val.ty.clone()
                    }
                    UnaryOp::Neg | UnaryOp::Plus => {
                        val = self.to_number(val)?;
                        if op == UnaryOp::Neg && self.domain == ExprDomainMode::Machine {
                            obligations.push(ExprObligation::unproved("machine-negation-defined"));
                        }
                        val.ty.clone()
                    }
                };
                self.node(
                    TypedExprKind::Unary {
                        operator: op,
                        value: Box::new(val),
                    },
                    ty,
                    false,
                    false,
                    obligations,
                )
            }
            "(" => {
                let inner = self.expression(0)?;
                self.take(Some(")"))?;
                inner
            }
            "true" => self.node(
                TypedExprKind::LiteralBool { value: true },
                ExprType::bool_type(),
                false,
                false,
                Vec::new(),
            ),
            "false" => self.node(
                TypedExprKind::LiteralBool { value: false },
                ExprType::bool_type(),
                false,
                false,
                Vec::new(),
            ),
            _ if tok.is_int => {
                let parsed = if let Some(hex) = tok
                    .text
                    .strip_prefix("0x")
                    .or_else(|| tok.text.strip_prefix("0X"))
                {
                    i128::from_str_radix(hex, 16)
                } else {
                    tok.text.parse::<i128>()
                }
                .map_err(|_| SidecarError::Expression {
                    message: format!("integer literal out of range: {}", tok.text),
                    column: Some(tok.column),
                })?;
                self.node(
                    TypedExprKind::LiteralInt { value: parsed },
                    ExprType::MathematicalInteger,
                    false,
                    false,
                    Vec::new(),
                )
            }
            _ if self.peek() == "(" => self.call(&tok.text)?,
            ident => {
                let Some(sym_ty) = self.ctx.symbols.get(ident) else {
                    return Err(SidecarError::Expression {
                        message: format!("unknown symbol {ident:?}"),
                        column: Some(tok.column),
                    });
                };
                if ident == "result"
                    && (self.ctx.phase != ContractPhase::Ensures || self.in_snapshot)
                {
                    return Err(SidecarError::Expression {
                        message: "result exists only in a normal postcondition outside old()"
                            .to_string(),
                        column: Some(tok.column),
                    });
                }
                if ident == "exception" && self.in_snapshot {
                    return Err(SidecarError::Expression {
                        message: "exception does not exist in the entry snapshot".to_string(),
                        column: Some(tok.column),
                    });
                }
                let lvalue = ident != "result" || self.ctx.result_category == ValueCategory::LValue;
                let readonly = self.is_readonly(sym_ty);
                self.node(
                    TypedExprKind::Symbol {
                        name: ident.to_string(),
                    },
                    sym_ty.clone(),
                    lvalue,
                    readonly,
                    Vec::new(),
                )
            }
        };

        // Postfix chain: `.`, `->`, `[...]`
        while matches!(self.peek(), "." | "->" | "[") {
            let op = self.take(None)?;
            match op.text.as_str() {
                "[" => {
                    let idx = self.expression(0)?;
                    let idx = self.to_number(idx)?;
                    self.take(Some("]"))?;
                    let (pointee, array_readonly) = match &node.ty {
                        ExprType::Pointer { pointee, .. } => ((**pointee).clone(), false),
                        ExprType::Array { pointee, .. } => ((**pointee).clone(), node.readonly),
                        _ => return Err(self.err("indexing requires an array or pointer")),
                    };
                    let readonly = self.is_readonly(&pointee) || array_readonly;
                    node = self.node(
                        TypedExprKind::Index {
                            base: Box::new(node),
                            index: Box::new(idx),
                        },
                        pointee,
                        true,
                        readonly,
                        vec![ExprObligation::unproved("valid-index-and-lifetime")],
                    );
                }
                "->" | "." => {
                    if op.text == "->" {
                        let pointee = match &node.ty {
                            ExprType::Pointer { pointee, .. } => (**pointee).clone(),
                            _ => return Err(self.err("-> requires pointer")),
                        };
                        let readonly = self.is_readonly(&pointee);
                        node = self.node(
                            TypedExprKind::Dereference {
                                value: Box::new(node),
                            },
                            pointee,
                            true,
                            readonly,
                            vec![ExprObligation::unproved("valid-pointer-and-lifetime")],
                        );
                    }
                    let record_id = match &node.ty {
                        ExprType::Record { id, .. } => id.clone(),
                        _ => {
                            return Err(self.err("field access requires a known original record type"))
                        }
                    };
                    let Some(record) = self.ctx.records.get(&record_id) else {
                        return Err(self.err("field access requires a known original record type"));
                    };
                    let member_tok = self.take(None)?;
                    if self.peek() == "(" {
                        node = self.member_call(node, record, &member_tok.text)?;
                    } else {
                        let Some(field_ty) = record.fields.get(&member_tok.text) else {
                            return Err(SidecarError::Expression {
                                message: format!("unknown field {:?}", member_tok.text),
                                column: Some(member_tok.column),
                            });
                        };
                        let lvalue = node.lvalue;
                        let readonly = node.readonly || self.is_readonly(field_ty);
                        node = self.node(
                            TypedExprKind::Field {
                                base: Box::new(node),
                                name: member_tok.text,
                            },
                            field_ty.clone(),
                            lvalue,
                            readonly,
                            Vec::new(),
                        );
                    }
                }
                _ => unreachable!(),
            }
        }

        Ok(node)
    }

    fn arguments(&mut self) -> Result<Vec<TypedExpr>, SidecarError> {
        self.take(Some("("))?;
        let mut args = Vec::new();
        if self.peek() != ")" {
            args.push(self.expression(0)?);
            while self.peek() == "," {
                self.take(Some(","))?;
                args.push(self.expression(0)?);
            }
        }
        self.take(Some(")"))?;
        Ok(args)
    }

    fn call(&mut self, name: &str) -> Result<TypedExpr, SidecarError> {
        match name {
            "old" | "math" | "machine" => {
                let col = self.peek_token().column;
                self.take(Some("("))?;
                let prev_domain = self.domain;
                let prev_snapshot = self.in_snapshot;
                if name == "old" {
                    if !matches!(self.ctx.phase, ContractPhase::Ensures | ContractPhase::Throws)
                        || self.in_snapshot
                    {
                        return Err(SidecarError::Expression {
                            message: "old() is a single entry snapshot in postconditions"
                                .to_string(),
                            column: Some(col),
                        });
                    }
                    self.in_snapshot = true;
                } else if name == "machine" {
                    self.domain = ExprDomainMode::Machine;
                }
                let val_res = self.expression(0);
                self.domain = prev_domain;
                self.in_snapshot = prev_snapshot;
                let value = val_res?;
                self.take(Some(")"))?;
                match name {
                    "old" => {
                        let ty = value.ty.clone();
                        let lvalue = value.lvalue;
                        let readonly = value.readonly;
                        Ok(self.node(
                            TypedExprKind::Old {
                                value: Box::new(value),
                                snapshot: "function-entry".to_string(),
                            },
                            ty,
                            lvalue,
                            readonly,
                            vec![ExprObligation::unproved("snapshot-value-and-reachable-heap")],
                        ))
                    }
                    "math" => {
                        if !value.ty.is_integral_or_math() {
                            return Err(self.err("math() requires an integer"));
                        }
                        Ok(self.node(
                            TypedExprKind::ToMath {
                                value: Box::new(value),
                                obligation: None,
                            },
                            ExprType::MathematicalInteger,
                            false,
                            false,
                            Vec::new(),
                        ))
                    }
                    _ => {
                        if !value.ty.is_machine_integer() {
                            return Err(self.err("machine() requires an original machine integer"));
                        }
                        Ok(value)
                    }
                }
            }
            "owns" | "borrowed" => {
                let args = self.arguments()?;
                if args.len() != 1 || !args[0].lvalue {
                    return Err(self.err("ownership resource requires an addressable object"));
                }
                let kind = if name == "owns" {
                    OwnershipOp::Owns
                } else {
                    OwnershipOp::Borrowed
                };
                Ok(self.node(
                    TypedExprKind::Ownership {
                        kind,
                        arguments: args,
                    },
                    ExprType::OwnershipResource,
                    false,
                    false,
                    vec![ExprObligation::unproved("ownership-resource")],
                ))
            }
            _ => {
                let args = self.arguments()?;
                let Some(model) = self.ctx.models.get(name) else {
                    return Err(self.err(format!(
                        "unknown pure model or AnTT predicate {name:?}"
                    )));
                };
                self.check_model_call(name, model, args, None)
            }
        }
    }

    fn check_model_call(
        &self,
        name: &str,
        model: &PureModelSig,
        args: Vec<TypedExpr>,
        receiver: Option<TypedExpr>,
    ) -> Result<TypedExpr, SidecarError> {
        if args.len() != model.parameters.len()
            || args
                .iter()
                .zip(&model.parameters)
                .any(|(a, expected)| !a.ty.same_domain(expected))
        {
            return Err(self.err(format!("model {name:?} argument types do not match")));
        }
        let lvalue = model.result_category == ValueCategory::LValue;
        let readonly = self.is_readonly(&model.result);
        Ok(self.node(
            TypedExprKind::ModelCall {
                name: name.to_string(),
                is_antt: model.is_antt,
                arguments: args,
                dependency: model.target_id.clone(),
                receiver: receiver.map(Box::new),
                trust: "unproved".to_string(),
            },
            model.result.clone(),
            lvalue,
            readonly,
            vec![ExprObligation::unproved("model-correspondence")],
        ))
    }

    fn member_call(
        &mut self,
        base: TypedExpr,
        record: &RecordSchema,
        name: &str,
    ) -> Result<TypedExpr, SidecarError> {
        let args = self.arguments()?;
        let readonly = base.readonly;
        let lvalue = base.lvalue;

        let mut candidates: Vec<&RecordMethodSig> = record
            .methods
            .get(name)
            .map(Vec::as_slice)
            .unwrap_or(&[])
            .iter()
            .filter(|m| {
                (!readonly || m.is_const)
                    && (m.ref_qualifier != "&&" || !lvalue)
                    && (m.ref_qualifier != "&" || lvalue || m.is_const)
                    && args.len() == m.parameters.len()
                    && args
                        .iter()
                        .zip(&m.parameters)
                        .all(|(a, expected)| a.ty.same_domain(expected))
            })
            .collect();

        if !readonly && candidates.iter().any(|m| !m.is_const) {
            candidates.retain(|m| !m.is_const);
        }
        if !lvalue && candidates.iter().any(|m| m.ref_qualifier == "&&") {
            candidates.retain(|m| m.ref_qualifier == "&&");
        }
        if candidates.len() != 1 || !candidates[0].pure {
            return Err(self.err(format!(
                "member {name:?} needs one explicitly declared pure source model"
            )));
        }
        let chosen = candidates[0];
        let sig = PureModelSig {
            target_id: Some(chosen.target_id.clone()),
            parameters: chosen.parameters.clone(),
            result: chosen.result.clone(),
            result_category: chosen.result_category,
            is_antt: false,
        };
        self.check_model_call(name, &sig, args, Some(base))
    }
}

/// Parse and type-check a single C++ contract specification expression.
pub fn parse_contract_expression(text: &str, ctx: &ExprContext) -> Result<TypedExpr, SidecarError> {
    if text.trim().is_empty() {
        return Err(SidecarError::Expression {
            message: "empty contract expression".to_string(),
            column: Some(1),
        });
    }
    ExprParser::new(text, ctx)?.parse()
}
