//! General recursive-descent contract expression parser (`contracts-sidecar` -> `contracts-ir::SharedExpr`).
//!
//! Parses general specification expressions into validated, language-agnostic
//! [`contracts_ir::SharedExpr`] ASTs and [`contracts_ir::ModifiesTarget`] frame
//! clauses with strict fail-closed syntax, binding, phase, and type checking
//! reporting exact 1-based source `(line, column)` diagnostics.
//!
//! Supported syntax:
//! - Boolean logic: `&&`, `||`, `!`, `==>` (right-associative implication)
//! - Conditional ternary: `cond ? then_expr : else_expr`
//! - Integer & bitvector arithmetic: `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `<<`, `>>`, unary `-`, `+`, `~`
//! - Comparisons: `==`, `!=`, `<`, `<=`, `>`, `>=`
//! - Pre-state snapshots & return values: `old(...)`, `result`
//! - Compile-time type/value sizing: `sizeof(T)` / `sizeof(expr)`
//! - Field, pointer, method, index, and slice projections: `self.x`, `ptr->field`, `*ptr`, `pkt.len()`, `buf[i]`, `buf[lo..hi]`
//! - Bounded quantifiers: `forall i in lo..hi: expr`, `forall i in lo..=hi: expr`, `exists i in lo..hi: expr`
//! - Frame specifications (`//@ modifies`): `nothing`, `x`, `self.size`, `ptr->field`, `buf[i]`, `buf[lo..hi]`, `buf[lo..=hi]`, `*ptr`

use contracts_ir::{
    ArithmeticDomain, CfgContract, ExprDomain, ModifiesTarget, OutcomeKind, OverflowMode,
    SharedExpr, SharedType,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fmt;
use thiserror::Error;

use crate::expressions::DEFAULT_MAX_EXPR_DEPTH;
use crate::parser::TargetBlock;

/// Clause evaluation phase governing legal constructs (`old`, `result`, expected result type).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ClausePhase {
    Requires,
    Ensures,
    EnsuresOnThrow,
    Invariant,
    Decreases,
    Modifies,
}

/// Arithmetic evaluation domain for parsed contract expressions.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields)]
pub enum ContractExprDomain {
    /// Unbounded mathematical integers for arithmetic (`+`, `-`, `*`, `/`, `%`);
    /// bitwise/shift operations still require machine integer bitvectors.
    #[default]
    Mathematical,
    /// Fixed-width machine arithmetic with explicit signed/unsigned overflow modes.
    Machine {
        signed_overflow: OverflowMode,
        unsigned_overflow: OverflowMode,
    },
}

/// Pure method signature registered on a [`RecordInfo`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordMethodInfo {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_id: Option<String>,
    #[serde(default)]
    pub params: Vec<SharedType>,
    pub return_type: SharedType,
}

/// Record layout metadata for resolving field and pure method projections.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordInfo {
    pub id: String,
    pub name: String,
    #[serde(default)]
    pub fields: BTreeMap<String, SharedType>,
    #[serde(default)]
    pub methods: BTreeMap<String, RecordMethodInfo>,
}

/// Pure free function / `@antt` / `@model` signature.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PureFunctionInfo {
    pub target_id: String,
    #[serde(default)]
    pub params: Vec<SharedType>,
    pub return_type: SharedType,
}

/// Binding and typing environment for parsing contract expressions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContractEnv {
    /// Declared parameters, receiver (`self`), and visible constants.
    #[serde(default)]
    pub variables: BTreeMap<String, SharedType>,
    /// Function return type for resolving `result` in `ensures` clauses.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub return_type: Option<SharedType>,
    /// Known record definitions keyed by record `id` or `name`.
    #[serde(default)]
    pub records: BTreeMap<String, RecordInfo>,
    /// Pure functions / `@antt` / `@model` symbols callable in contracts.
    #[serde(default)]
    pub functions: BTreeMap<String, PureFunctionInfo>,
    /// Named types resolvable inside `sizeof(T)` and quantifier type annotations.
    #[serde(default)]
    pub named_types: BTreeMap<String, SharedType>,
    /// Arithmetic domain mode (`Mathematical` by default).
    #[serde(default)]
    pub domain: ContractExprDomain,
    /// Optional source file name for diagnostics.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    /// 1-based starting line of the clause in its source file.
    pub base_line: usize,
    /// 1-based starting column of the clause on its first line.
    pub base_column: usize,
    /// Maximum AST recursion depth to guard against adversarial nesting.
    pub max_depth: usize,
}

impl Default for ContractEnv {
    fn default() -> Self {
        Self {
            variables: BTreeMap::new(),
            return_type: None,
            records: BTreeMap::new(),
            functions: BTreeMap::new(),
            named_types: BTreeMap::new(),
            domain: ContractExprDomain::Mathematical,
            file: None,
            base_line: 1,
            base_column: 1,
            max_depth: DEFAULT_MAX_EXPR_DEPTH,
        }
    }
}

impl ContractEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_var(mut self, name: impl Into<String>, ty: SharedType) -> Self {
        self.variables.insert(name.into(), ty);
        self
    }

    pub fn with_return_type(mut self, ty: SharedType) -> Self {
        self.return_type = Some(ty);
        self
    }

    pub fn with_record(mut self, record: RecordInfo) -> Self {
        let name = record.name.clone();
        let id = record.id.clone();
        self.named_types.entry(name.clone()).or_insert_with(|| {
            SharedType::Record {
                id: id.clone(),
                name: name.clone(),
                source_type: Some(name),
            }
        });
        self.records.insert(id, record);
        self
    }

    pub fn with_function(mut self, name: impl Into<String>, info: PureFunctionInfo) -> Self {
        self.functions.insert(name.into(), info);
        self
    }

    pub fn with_type(mut self, name: impl Into<String>, ty: SharedType) -> Self {
        self.named_types.insert(name.into(), ty);
        self
    }

    pub fn with_domain(mut self, domain: ContractExprDomain) -> Self {
        self.domain = domain;
        self
    }

    pub fn with_location(
        mut self,
        file: Option<String>,
        base_line: usize,
        base_column: usize,
    ) -> Self {
        self.file = file;
        self.base_line = base_line.max(1);
        self.base_column = base_column.max(1);
        self
    }

    fn lookup_record(&self, id: &str, name: &str) -> Option<&RecordInfo> {
        self.records
            .get(id)
            .or_else(|| self.records.get(name))
            .or_else(|| self.records.values().find(|r| r.id == id || r.name == name))
    }
}

/// Fail-closed diagnostic error with exact 1-based `(line, column)` location.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum ContractExprError {
    #[error("{loc}: syntax error: {message}")]
    Syntax { loc: SourcePos, message: String },

    #[error("{loc}: unbound identifier `{name}`")]
    UnboundIdentifier { loc: SourcePos, name: String },

    #[error("{loc}: unbound function `{name}`")]
    UnboundFunction { loc: SourcePos, name: String },

    #[error("{loc}: unknown field `{field}` on record `{record}`")]
    UnknownField {
        loc: SourcePos,
        record: String,
        field: String,
    },

    #[error("{loc}: unknown method `{method}` on record `{record}`")]
    UnknownMethod {
        loc: SourcePos,
        record: String,
        method: String,
    },

    #[error("{loc}: type mismatch: {message}")]
    TypeMismatch { loc: SourcePos, message: String },

    #[error("{loc}: phase violation: {message}")]
    PhaseViolation { loc: SourcePos, message: String },

    #[error("{loc}: expression nesting depth limit ({max_depth}) exceeded")]
    DepthLimitExceeded { loc: SourcePos, max_depth: usize },

    #[error("{loc}: IR validation failed: {message}")]
    IrValidation { loc: SourcePos, message: String },
}

impl ContractExprError {
    pub fn pos(&self) -> &SourcePos {
        match self {
            Self::Syntax { loc, .. }
            | Self::UnboundIdentifier { loc, .. }
            | Self::UnboundFunction { loc, .. }
            | Self::UnknownField { loc, .. }
            | Self::UnknownMethod { loc, .. }
            | Self::TypeMismatch { loc, .. }
            | Self::PhaseViolation { loc, .. }
            | Self::DepthLimitExceeded { loc, .. }
            | Self::IrValidation { loc, .. } => loc,
        }
    }

    pub fn line(&self) -> usize {
        self.pos().line
    }

    pub fn column(&self) -> usize {
        self.pos().column
    }
}

/// 1-based source position carried by every token and diagnostic.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourcePos {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    pub line: usize,
    pub column: usize,
}

impl fmt::Display for SourcePos {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(ref file) = self.file {
            write!(f, "{file}:{}:{}", self.line, self.column)
        } else {
            write!(f, "{}:{}", self.line, self.column)
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokenKind {
    Ident(String),
    Int(i128),
    Bool(bool),
    // Keywords
    KwOld,
    KwResult,
    KwSizeOf,
    KwForall,
    KwExists,
    KwIn,
    // Operators & punctuation
    Implies, // ==>
    Or,      // ||
    And,     // &&
    Eq,      // ==
    Ne,      // !=
    Le,      // <=
    Ge,      // >=
    Lt,      // <
    Gt,      // >
    Shl,     // <<
    Shr,     // >>
    Arrow,   // ->
    DotDotEq, // ..=
    DotDot,  // ..
    Plus,    // +
    Minus,   // -
    Star,    // *
    Slash,   // /
    Percent, // %
    Bang,    // !
    Tilde,   // ~
    Amp,     // &
    Pipe,    // |
    Caret,   // ^
    Question, // ?
    Colon,   // :
    Dot,     // .
    Comma,   // ,
    LParen,  // (
    RParen,  // )
    LBracket, // [
    RBracket, // ]
    Eof,
}

#[derive(Debug, Clone)]
struct Token {
    kind: TokenKind,
    raw: String,
    pos: SourcePos,
}

fn make_pos(file: &Option<String>, base_line: usize, base_col: usize, local_line: usize, local_col: usize) -> SourcePos {
    let line = base_line + (local_line - 1);
    let column = if local_line == 1 {
        base_col + (local_col - 1)
    } else {
        local_col
    };
    SourcePos {
        file: file.clone(),
        line,
        column,
    }
}

fn tokenize(input: &str, env: &ContractEnv) -> Result<Vec<Token>, ContractExprError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut local_line = 1usize;
    let mut local_col = 1usize;
    let mut tokens = Vec::new();

    while i < len {
        let b = bytes[i];
        if b == b'\n' {
            i += 1;
            local_line += 1;
            local_col = 1;
            continue;
        }
        if b == b'\r' {
            i += 1;
            if i < len && bytes[i] == b'\n' {
                i += 1;
            }
            local_line += 1;
            local_col = 1;
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            local_col += 1;
            continue;
        }

        let pos = make_pos(&env.file, env.base_line, env.base_column, local_line, local_col);

        // 3-char tokens.
        if i + 2 < len {
            let three = &bytes[i..i + 3];
            if three == b"==>" {
                tokens.push(Token {
                    kind: TokenKind::Implies,
                    raw: "==>".into(),
                    pos,
                });
                i += 3;
                local_col += 3;
                continue;
            }
            if three == b"..=" {
                tokens.push(Token {
                    kind: TokenKind::DotDotEq,
                    raw: "..=".into(),
                    pos,
                });
                i += 3;
                local_col += 3;
                continue;
            }
        }

        // 2-char tokens.
        if i + 1 < len {
            let two = &bytes[i..i + 2];
            let two_tok = match two {
                b"||" => Some((TokenKind::Or, "||")),
                b"&&" => Some((TokenKind::And, "&&")),
                b"==" => Some((TokenKind::Eq, "==")),
                b"!=" => Some((TokenKind::Ne, "!=")),
                b"<=" => Some((TokenKind::Le, "<=")),
                b">=" => Some((TokenKind::Ge, ">=")),
                b"<<" => Some((TokenKind::Shl, "<<")),
                b">>" => Some((TokenKind::Shr, ">>")),
                b"->" => Some((TokenKind::Arrow, "->")),
                b".." => Some((TokenKind::DotDot, "..")),
                _ => None,
            };
            if let Some((kind, raw)) = two_tok {
                tokens.push(Token {
                    kind,
                    raw: raw.into(),
                    pos,
                });
                i += 2;
                local_col += 2;
                continue;
            }
        }

        // 1-char tokens.
        let one_tok = match b {
            b'+' => Some(TokenKind::Plus),
            b'-' => Some(TokenKind::Minus),
            b'*' => Some(TokenKind::Star),
            b'/' => Some(TokenKind::Slash),
            b'%' => Some(TokenKind::Percent),
            b'<' => Some(TokenKind::Lt),
            b'>' => Some(TokenKind::Gt),
            b'!' => Some(TokenKind::Bang),
            b'~' => Some(TokenKind::Tilde),
            b'&' => Some(TokenKind::Amp),
            b'|' => Some(TokenKind::Pipe),
            b'^' => Some(TokenKind::Caret),
            b'?' => Some(TokenKind::Question),
            b':' => Some(TokenKind::Colon),
            b'.' => Some(TokenKind::Dot),
            b',' => Some(TokenKind::Comma),
            b'(' => Some(TokenKind::LParen),
            b')' => Some(TokenKind::RParen),
            b'[' => Some(TokenKind::LBracket),
            b']' => Some(TokenKind::RBracket),
            _ => None,
        };
        if let Some(kind) = one_tok {
            tokens.push(Token {
                kind,
                raw: (b as char).to_string(),
                pos,
            });
            i += 1;
            local_col += 1;
            continue;
        }

        // Integer literal (decimal, 0x hex, 0b binary; `_` digit separators permitted).
        if b.is_ascii_digit() {
            let start = i;
            let (radix, digit_start) = if b == b'0' && i + 1 < len && matches!(bytes[i + 1], b'x' | b'X') {
                i += 2;
                local_col += 2;
                let ds = i;
                while i < len && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                    local_col += 1;
                }
                (16u32, ds)
            } else if b == b'0' && i + 1 < len && matches!(bytes[i + 1], b'b' | b'B') {
                i += 2;
                local_col += 2;
                let ds = i;
                while i < len && (matches!(bytes[i], b'0' | b'1' | b'_')) {
                    i += 1;
                    local_col += 1;
                }
                (2u32, ds)
            } else {
                let ds = i;
                while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                    local_col += 1;
                }
                (10u32, ds)
            };

            if i < len && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                return Err(ContractExprError::Syntax {
                    loc: pos,
                    message: format!("invalid integer literal suffix near `{}`", &input[start..=i]),
                });
            }

            let digits: String = input[digit_start..i]
                .chars()
                .filter(|c| *c != '_')
                .collect();
            if digits.is_empty() {
                return Err(ContractExprError::Syntax {
                    loc: pos,
                    message: format!("malformed integer literal `{}`", &input[start..i]),
                });
            }
            let val = i128::from_str_radix(&digits, radix).map_err(|_| ContractExprError::Syntax {
                loc: pos.clone(),
                message: format!("integer literal `{}` out of i128 range", &input[start..i]),
            })?;
            tokens.push(Token {
                kind: TokenKind::Int(val),
                raw: input[start..i].to_string(),
                pos,
            });
            continue;
        }

        // Identifier or C++/Rust `::`-qualified identifier.
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
                local_col += 1;
            }
            while i + 2 < len
                && bytes[i] == b':'
                && bytes[i + 1] == b':'
                && (bytes[i + 2].is_ascii_alphabetic() || bytes[i + 2] == b'_')
            {
                i += 2;
                local_col += 2;
                while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                    local_col += 1;
                }
            }
            let text = &input[start..i];
            let kind = match text {
                "true" => TokenKind::Bool(true),
                "false" => TokenKind::Bool(false),
                "old" => TokenKind::KwOld,
                "result" => TokenKind::KwResult,
                "sizeof" => TokenKind::KwSizeOf,
                "forall" => TokenKind::KwForall,
                "exists" => TokenKind::KwExists,
                "in" => TokenKind::KwIn,
                _ => TokenKind::Ident(text.to_string()),
            };
            tokens.push(Token {
                kind,
                raw: text.to_string(),
                pos,
            });
            continue;
        }

        let bad_char = input[i..].chars().next().unwrap_or('?');
        return Err(ContractExprError::Syntax {
            loc: pos,
            message: format!("unexpected character `{bad_char}`"),
        });
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        raw: "<end>".into(),
        pos: make_pos(&env.file, env.base_line, env.base_column, local_line, local_col),
    });
    Ok(tokens)
}

fn usize_type() -> SharedType {
    SharedType::integer(64, false, Some("usize".into()))
}

fn int_value_json(v: i128) -> Result<Value, ContractExprError> {
    serde_json::from_str::<Value>(&v.to_string()).map_err(|e| ContractExprError::Syntax {
        loc: SourcePos {
            file: None,
            line: 1,
            column: 1,
        },
        message: format!("failed to encode integer literal {v}: {e}"),
    })
}

fn int_fits_machine(value: i128, bits: u16, signed: bool) -> bool {
    if signed {
        if bits >= 128 {
            return true;
        }
        let min = -(1i128 << (bits - 1));
        let max = (1i128 << (bits - 1)) - 1;
        value >= min && value <= max
    } else {
        if value < 0 {
            return false;
        }
        if bits >= 128 {
            return true;
        }
        let max = (1i128 << bits) - 1;
        value <= max
    }
}

fn extract_int_literal(expr: &SharedExpr) -> Option<i128> {
    if let SharedExpr::Literal { value, ty } = expr {
        if matches!(ty, SharedType::MathematicalInteger | SharedType::Integer { .. }) {
            if let Some(i) = value.as_i64() {
                return Some(i128::from(i));
            }
            if let Some(u) = value.as_u64() {
                return Some(i128::from(u));
            }
            return value.to_string().parse::<i128>().ok();
        }
    }
    None
}

fn is_integral_type(ty: &SharedType) -> bool {
    matches!(
        ty,
        SharedType::Integer { .. } | SharedType::MathematicalInteger
    )
}

fn is_bool_type(ty: &SharedType) -> bool {
    matches!(ty, SharedType::Bool { .. })
}

fn types_structurally_equal(a: &SharedType, b: &SharedType) -> bool {
    match (a, b) {
        (SharedType::Bool { .. }, SharedType::Bool { .. }) => true,
        (
            SharedType::Integer {
                bits: ab,
                signed: asg,
                ..
            },
            SharedType::Integer {
                bits: bb,
                signed: bsg,
                ..
            },
        ) => ab == bb && asg == bsg,
        (SharedType::MathematicalInteger, SharedType::MathematicalInteger) => true,
        (SharedType::Void { .. }, SharedType::Void { .. }) => true,
        (SharedType::Unit { .. }, SharedType::Unit { .. }) => true,
        (
            SharedType::Pointer {
                pointee: ap,
                is_const: ac,
                ..
            },
            SharedType::Pointer {
                pointee: bp,
                is_const: bc,
                ..
            },
        ) => {
            ac == bc
                && match (ap, bp) {
                    (Some(x), Some(y)) => types_structurally_equal(x, y),
                    (None, None) => true,
                    _ => false,
                }
        }
        (
            SharedType::Reference {
                referent: ar,
                is_mut: am,
                ..
            },
            SharedType::Reference {
                referent: br,
                is_mut: bm,
                ..
            },
        ) => {
            am == bm
                && match (ar, br) {
                    (Some(x), Some(y)) => types_structurally_equal(x, y),
                    (None, None) => true,
                    _ => false,
                }
        }
        (SharedType::Record { id: aid, name: an, .. }, SharedType::Record { id: bid, name: bn, .. }) => {
            aid == bid || an == bn
        }
        (
            SharedType::Collection {
                element: ae,
                kind_tag: ak,
                ..
            },
            SharedType::Collection {
                element: be,
                kind_tag: bk,
                ..
            },
        ) => ak == bk && types_structurally_equal(ae, be),
        (
            SharedType::Map {
                key: ak, value: av, ..
            },
            SharedType::Map {
                key: bk, value: bv, ..
            },
        ) => types_structurally_equal(ak, bk) && types_structurally_equal(av, bv),
        (SharedType::Set { element: ae, .. }, SharedType::Set { element: be, .. }) => {
            types_structurally_equal(ae, be)
        }
        (SharedType::ByteSeq { .. }, SharedType::ByteSeq { .. }) => true,
        (
            SharedType::AsyncState {
                state_count: ac, ..
            },
            SharedType::AsyncState {
                state_count: bc, ..
            },
        ) => ac == bc,
        (SharedType::Opaque { source_type: a }, SharedType::Opaque { source_type: b }) => a == b,
        _ => false,
    }
}

fn promote_literal_if_needed(
    expr: SharedExpr,
    target_ty: &SharedType,
    pos: &SourcePos,
) -> Result<SharedExpr, ContractExprError> {
    if let (
        Some(v),
        SharedType::MathematicalInteger,
        SharedType::Integer {
            bits,
            signed,
            source_type,
        },
    ) = (extract_int_literal(&expr), expr.ty(), target_ty)
    {
        if !int_fits_machine(v, *bits, *signed) {
            return Err(ContractExprError::TypeMismatch {
                loc: pos.clone(),
                message: format!(
                    "integer literal {v} does not fit in {}{bits}",
                    if *signed { "i" } else { "u" }
                ),
            });
        }
        return Ok(SharedExpr::Literal {
            value: int_value_json(v)?,
            ty: SharedType::Integer {
                bits: *bits,
                signed: *signed,
                source_type: source_type.clone(),
            },
        });
    }
    Ok(expr)
}

fn resolve_builtin_type_name(name: &str) -> Option<SharedType> {
    match name {
        "bool" => Some(SharedType::bool_type()),
        "u8" | "uint8_t" | "unsigned char" => Some(SharedType::integer(8, false, Some(name.into()))),
        "u16" | "uint16_t" | "unsigned short" => {
            Some(SharedType::integer(16, false, Some(name.into())))
        }
        "u32" | "uint32_t" | "unsigned int" | "unsigned" => {
            Some(SharedType::integer(32, false, Some(name.into())))
        }
        "u64" | "uint64_t" | "usize" | "size_t" | "unsigned long" => {
            Some(SharedType::integer(64, false, Some(name.into())))
        }
        "u128" | "__uint128_t" => Some(SharedType::integer(128, false, Some(name.into()))),
        "i8" | "int8_t" | "char" | "signed char" => {
            Some(SharedType::integer(8, true, Some(name.into())))
        }
        "i16" | "int16_t" | "short" => Some(SharedType::integer(16, true, Some(name.into()))),
        "i32" | "int32_t" | "int" => Some(SharedType::integer(32, true, Some(name.into()))),
        "i64" | "int64_t" | "isize" | "ssize_t" | "ptrdiff_t" | "long" => {
            Some(SharedType::integer(64, true, Some(name.into())))
        }
        "i128" | "__int128_t" => Some(SharedType::integer(128, true, Some(name.into()))),
        "int_math" | "integer" => Some(SharedType::MathematicalInteger),
        "void" => Some(SharedType::Void {
            source_type: Some("void".into()),
        }),
        _ => None,
    }
}

struct Parser<'a> {
    env: &'a ContractEnv,
    phase: ClausePhase,
    tokens: Vec<Token>,
    index: usize,
    locals: Vec<(String, SharedType)>,
    in_old: bool,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(input: &str, phase: ClausePhase, env: &'a ContractEnv) -> Result<Self, ContractExprError> {
        let tokens = tokenize(input, env)?;
        Ok(Self {
            env,
            phase,
            tokens,
            index: 0,
            locals: Vec::new(),
            in_old: false,
            depth: 0,
        })
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.index]
    }

    fn peek_next(&self) -> Option<&Token> {
        self.tokens.get(self.index + 1)
    }

    fn pos(&self) -> SourcePos {
        self.peek().pos.clone()
    }

    fn advance(&mut self) -> Token {
        let tok = self.tokens[self.index].clone();
        if tok.kind != TokenKind::Eof {
            self.index += 1;
        }
        tok
    }

    fn expect(&mut self, expected: TokenKind, label: &str) -> Result<Token, ContractExprError> {
        let tok = self.peek().clone();
        if tok.kind == expected {
            self.index += 1;
            Ok(tok)
        } else {
            Err(ContractExprError::Syntax {
                loc: tok.pos,
                message: format!("expected {label}, found `{}`", tok.raw),
            })
        }
    }

    fn enter_depth(&mut self) -> Result<(), ContractExprError> {
        self.depth += 1;
        if self.depth > self.env.max_depth {
            return Err(ContractExprError::DepthLimitExceeded {
                loc: self.pos(),
                max_depth: self.env.max_depth,
            });
        }
        Ok(())
    }

    fn exit_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn lookup_var(&self, name: &str) -> Option<&SharedType> {
        for (k, ty) in self.locals.iter().rev() {
            if k == name {
                return Some(ty);
            }
        }
        self.env.variables.get(name)
    }

    fn parse_expr(&mut self) -> Result<SharedExpr, ContractExprError> {
        self.enter_depth()?;
        let res = self.parse_implies();
        self.exit_depth();
        res
    }

    /// `implies := ternary ( '==>' implies )?` (right-associative)
    fn parse_implies(&mut self) -> Result<SharedExpr, ContractExprError> {
        let left = self.parse_ternary()?;
        if self.peek().kind == TokenKind::Implies {
            let op_pos = self.advance().pos;
            if !is_bool_type(left.ty()) {
                return Err(ContractExprError::TypeMismatch {
                    loc: op_pos,
                    message: "antecedent of `==>` must have bool type".into(),
                });
            }
            let right = self.parse_implies()?;
            if !is_bool_type(right.ty()) {
                return Err(ContractExprError::TypeMismatch {
                    loc: op_pos,
                    message: "consequent of `==>` must have bool type".into(),
                });
            }
            return Ok(SharedExpr::Implies {
                antecedent: Box::new(left),
                consequent: Box::new(right),
                ty: SharedType::bool_type(),
            });
        }
        Ok(left)
    }

    /// `ternary := logical_or ( '?' expr ':' ternary )?` (right-associative)
    fn parse_ternary(&mut self) -> Result<SharedExpr, ContractExprError> {
        let cond = self.parse_logical_or()?;
        if self.peek().kind == TokenKind::Question {
            let q_pos = self.advance().pos;
            if !is_bool_type(cond.ty()) {
                return Err(ContractExprError::TypeMismatch {
                    loc: q_pos,
                    message: "ternary condition must have bool type".into(),
                });
            }
            let then_expr = self.parse_expr()?;
            self.expect(TokenKind::Colon, "`:` in ternary conditional")?;
            let else_expr = self.parse_ternary()?;
            let (then_e, else_e, ty) = self.unify_branches(then_expr, else_expr, &q_pos)?;
            return Ok(SharedExpr::Conditional {
                condition: Box::new(cond),
                then_expr: Box::new(then_e),
                else_expr: Box::new(else_e),
                ty,
            });
        }
        Ok(cond)
    }

    fn unify_branches(
        &self,
        then_expr: SharedExpr,
        else_expr: SharedExpr,
        pos: &SourcePos,
    ) -> Result<(SharedExpr, SharedExpr, SharedType), ContractExprError> {
        if types_structurally_equal(then_expr.ty(), else_expr.ty()) {
            let ty = then_expr.ty().clone();
            return Ok((then_expr, else_expr, ty));
        }
        let then_e = promote_literal_if_needed(then_expr, else_expr.ty(), pos)?;
        let else_e = promote_literal_if_needed(else_expr, then_e.ty(), pos)?;
        if types_structurally_equal(then_e.ty(), else_e.ty()) {
            let ty = then_e.ty().clone();
            return Ok((then_e, else_e, ty));
        }
        if self.env.domain == ContractExprDomain::Mathematical
            && is_integral_type(then_e.ty())
            && is_integral_type(else_e.ty())
        {
            return Ok((then_e, else_e, SharedType::MathematicalInteger));
        }
        Err(ContractExprError::TypeMismatch {
            loc: pos.clone(),
            message: format!(
                "incompatible ternary branch types: {:?} vs {:?}",
                then_e.ty(),
                else_e.ty()
            ),
        })
    }

    fn parse_logical_or(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_logical_and()?;
        while self.peek().kind == TokenKind::Or {
            let op_pos = self.advance().pos;
            let right = self.parse_logical_and()?;
            left = self.build_logical("||", left, right, &op_pos)?;
        }
        Ok(left)
    }

    fn parse_logical_and(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_bit_or()?;
        while self.peek().kind == TokenKind::And {
            let op_pos = self.advance().pos;
            let right = self.parse_bit_or()?;
            left = self.build_logical("&&", left, right, &op_pos)?;
        }
        Ok(left)
    }

    fn build_logical(
        &self,
        op: &str,
        left: SharedExpr,
        right: SharedExpr,
        pos: &SourcePos,
    ) -> Result<SharedExpr, ContractExprError> {
        if !is_bool_type(left.ty()) || !is_bool_type(right.ty()) {
            return Err(ContractExprError::TypeMismatch {
                loc: pos.clone(),
                message: format!("logical operator `{op}` requires bool operands"),
            });
        }
        Ok(SharedExpr::Binary {
            operator: op.into(),
            left: Box::new(left),
            right: Box::new(right),
            ty: SharedType::bool_type(),
            domain: ExprDomain {
                arithmetic: ArithmeticDomain::NonArithmetic,
                ty: SharedType::bool_type(),
                overflow: OverflowMode::NotApplicable,
            },
            requires: Vec::new(),
            outcomes: vec![OutcomeKind::Normal],
        })
    }

    fn parse_bit_or(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_bit_xor()?;
        while self.peek().kind == TokenKind::Pipe {
            let op_pos = self.advance().pos;
            let right = self.parse_bit_xor()?;
            left = self.build_bitwise("|", left, right, &op_pos)?;
        }
        Ok(left)
    }

    fn parse_bit_xor(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_bit_and()?;
        while self.peek().kind == TokenKind::Caret {
            let op_pos = self.advance().pos;
            let right = self.parse_bit_and()?;
            left = self.build_bitwise("^", left, right, &op_pos)?;
        }
        Ok(left)
    }

    fn parse_bit_and(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_equality()?;
        while self.peek().kind == TokenKind::Amp {
            let op_pos = self.advance().pos;
            let right = self.parse_equality()?;
            left = self.build_bitwise("&", left, right, &op_pos)?;
        }
        Ok(left)
    }

    fn build_bitwise(
        &self,
        op: &str,
        left: SharedExpr,
        right: SharedExpr,
        pos: &SourcePos,
    ) -> Result<SharedExpr, ContractExprError> {
        let left = promote_literal_if_needed(left, right.ty(), pos)?;
        let right = promote_literal_if_needed(right, left.ty(), pos)?;
        let ty = match (left.ty(), right.ty()) {
            (
                SharedType::Integer {
                    bits: lb,
                    signed: ls,
                    ..
                },
                SharedType::Integer {
                    bits: rb,
                    signed: rs,
                    ..
                },
            ) if lb == rb && ls == rs => left.ty().clone(),
            _ => {
                return Err(ContractExprError::TypeMismatch {
                    loc: pos.clone(),
                    message: format!(
                        "bitwise operator `{op}` requires matching fixed-width integer operands"
                    ),
                });
            }
        };
        Ok(SharedExpr::Binary {
            operator: op.into(),
            left: Box::new(left),
            right: Box::new(right),
            ty: ty.clone(),
            domain: ExprDomain {
                arithmetic: ArithmeticDomain::NonArithmetic,
                ty,
                overflow: OverflowMode::NotApplicable,
            },
            requires: Vec::new(),
            outcomes: vec![OutcomeKind::Normal],
        })
    }

    fn parse_equality(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_relational()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Eq => "==",
                TokenKind::Ne => "!=",
                _ => break,
            };
            let op_pos = self.advance().pos;
            let right = self.parse_relational()?;
            left = self.build_comparison(op, left, right, &op_pos, true)?;
        }
        Ok(left)
    }

    fn parse_relational(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_shift()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Lt => "<",
                TokenKind::Le => "<=",
                TokenKind::Gt => ">",
                TokenKind::Ge => ">=",
                _ => break,
            };
            let op_pos = self.advance().pos;
            let right = self.parse_shift()?;
            left = self.build_comparison(op, left, right, &op_pos, false)?;
        }
        Ok(left)
    }

    fn build_comparison(
        &self,
        op: &str,
        left: SharedExpr,
        right: SharedExpr,
        pos: &SourcePos,
        allow_non_integral: bool,
    ) -> Result<SharedExpr, ContractExprError> {
        let left = promote_literal_if_needed(left, right.ty(), pos)?;
        let right = promote_literal_if_needed(right, left.ty(), pos)?;
        let valid = if allow_non_integral {
            types_structurally_equal(left.ty(), right.ty())
                || (self.env.domain == ContractExprDomain::Mathematical
                    && is_integral_type(left.ty())
                    && is_integral_type(right.ty()))
        } else {
            is_integral_type(left.ty())
                && is_integral_type(right.ty())
                && (types_structurally_equal(left.ty(), right.ty())
                    || self.env.domain == ContractExprDomain::Mathematical)
        };
        if !valid {
            return Err(ContractExprError::TypeMismatch {
                loc: pos.clone(),
                message: format!(
                    "incompatible operand types for comparison `{op}`: {:?} vs {:?}",
                    left.ty(),
                    right.ty()
                ),
            });
        }
        Ok(SharedExpr::Binary {
            operator: op.into(),
            left: Box::new(left),
            right: Box::new(right),
            ty: SharedType::bool_type(),
            domain: ExprDomain {
                arithmetic: ArithmeticDomain::NonArithmetic,
                ty: SharedType::bool_type(),
                overflow: OverflowMode::NotApplicable,
            },
            requires: Vec::new(),
            outcomes: vec![OutcomeKind::Normal],
        })
    }

    fn parse_shift(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_additive()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Shl => "<<",
                TokenKind::Shr => ">>",
                _ => break,
            };
            let op_pos = self.advance().pos;
            let right = self.parse_additive()?;
            left = self.build_shift(op, left, right, &op_pos)?;
        }
        Ok(left)
    }

    fn build_shift(
        &self,
        op: &str,
        left: SharedExpr,
        right: SharedExpr,
        pos: &SourcePos,
    ) -> Result<SharedExpr, ContractExprError> {
        let right = promote_literal_if_needed(right, left.ty(), pos)?;
        let ty = match left.ty() {
            SharedType::Integer { .. } => left.ty().clone(),
            _ => {
                return Err(ContractExprError::TypeMismatch {
                    loc: pos.clone(),
                    message: format!(
                        "shift operator `{op}` requires fixed-width integer LHS, got {:?}",
                        left.ty()
                    ),
                });
            }
        };
        if !is_integral_type(right.ty()) {
            return Err(ContractExprError::TypeMismatch {
                loc: pos.clone(),
                message: format!("shift amount for `{op}` must be an integer"),
            });
        }
        Ok(SharedExpr::Binary {
            operator: op.into(),
            left: Box::new(left),
            right: Box::new(right),
            ty: ty.clone(),
            domain: ExprDomain {
                arithmetic: ArithmeticDomain::Machine,
                ty,
                overflow: OverflowMode::MaskedShift,
            },
            requires: vec!["shift-count-in-range".into()],
            outcomes: vec![OutcomeKind::Normal],
        })
    }

    fn parse_additive(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_multiplicative()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => "+",
                TokenKind::Minus => "-",
                _ => break,
            };
            let op_pos = self.advance().pos;
            let right = self.parse_multiplicative()?;
            left = self.build_arithmetic(op, left, right, &op_pos)?;
        }
        Ok(left)
    }

    fn parse_multiplicative(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Star => "*",
                TokenKind::Slash => "/",
                TokenKind::Percent => "%",
                _ => break,
            };
            let op_pos = self.advance().pos;
            let right = self.parse_unary()?;
            left = self.build_arithmetic(op, left, right, &op_pos)?;
        }
        Ok(left)
    }

    fn build_arithmetic(
        &self,
        op: &str,
        left: SharedExpr,
        right: SharedExpr,
        pos: &SourcePos,
    ) -> Result<SharedExpr, ContractExprError> {
        if !is_integral_type(left.ty()) || !is_integral_type(right.ty()) {
            return Err(ContractExprError::TypeMismatch {
                loc: pos.clone(),
                message: format!(
                    "arithmetic operator `{op}` requires integer operands, got {:?} and {:?}",
                    left.ty(),
                    right.ty()
                ),
            });
        }
        match self.env.domain {
            ContractExprDomain::Mathematical => {
                let (requires, outcomes) = if matches!(op, "/" | "%") {
                    (
                        vec!["nonzero-divisor".into()],
                        vec![OutcomeKind::Normal, OutcomeKind::Panic],
                    )
                } else {
                    (Vec::new(), vec![OutcomeKind::Normal])
                };
                Ok(SharedExpr::Binary {
                    operator: op.into(),
                    left: Box::new(left),
                    right: Box::new(right),
                    ty: SharedType::MathematicalInteger,
                    domain: ExprDomain {
                        arithmetic: ArithmeticDomain::Mathematical,
                        ty: SharedType::MathematicalInteger,
                        overflow: OverflowMode::NotApplicable,
                    },
                    requires,
                    outcomes,
                })
            }
            ContractExprDomain::Machine {
                signed_overflow,
                unsigned_overflow,
            } => {
                let left = promote_literal_if_needed(left, right.ty(), pos)?;
                let right = promote_literal_if_needed(right, left.ty(), pos)?;
                let (ty, signed) = match (left.ty(), right.ty()) {
                    (
                        SharedType::Integer {
                            bits: lb,
                            signed: ls,
                            ..
                        },
                        SharedType::Integer {
                            bits: rb,
                            signed: rs,
                            ..
                        },
                    ) if lb == rb && ls == rs => (left.ty().clone(), *ls),
                    _ => {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!(
                                "machine arithmetic `{op}` requires matching fixed-width integer types, got {:?} and {:?}",
                                left.ty(),
                                right.ty()
                            ),
                        });
                    }
                };
                let overflow = if signed {
                    signed_overflow
                } else {
                    unsigned_overflow
                };
                let mut requires = Vec::new();
                let mut outcomes = vec![OutcomeKind::Normal];
                if matches!(op, "/" | "%") {
                    requires.push("nonzero-divisor".into());
                    outcomes.push(OutcomeKind::Panic);
                }
                match overflow {
                    OverflowMode::PanicOnOverflow => outcomes.push(OutcomeKind::Panic),
                    OverflowMode::Trap => outcomes.push(OutcomeKind::OverflowTrap),
                    OverflowMode::Undefined => outcomes.push(OutcomeKind::Ub),
                    OverflowMode::Modulo2Bits
                    | OverflowMode::MaskedShift
                    | OverflowMode::NotApplicable => {}
                }
                Ok(SharedExpr::Binary {
                    operator: op.into(),
                    left: Box::new(left),
                    right: Box::new(right),
                    ty: ty.clone(),
                    domain: ExprDomain {
                        arithmetic: ArithmeticDomain::Machine,
                        ty,
                        overflow,
                    },
                    requires,
                    outcomes,
                })
            }
        }
    }

    fn parse_unary(&mut self) -> Result<SharedExpr, ContractExprError> {
        self.enter_depth()?;
        let res = match self.peek().kind {
            TokenKind::Bang => {
                let op_pos = self.advance().pos;
                let operand = self.parse_unary()?;
                if !is_bool_type(operand.ty()) {
                    Err(ContractExprError::TypeMismatch {
                        loc: op_pos,
                        message: "logical negation `!` requires a bool operand".into(),
                    })
                } else {
                    Ok(SharedExpr::Unary {
                        operator: "!".into(),
                        operand: Box::new(operand),
                        ty: SharedType::bool_type(),
                    })
                }
            }
            TokenKind::Minus => {
                let op_pos = self.advance().pos;
                let operand = self.parse_unary()?;
                if !is_integral_type(operand.ty()) {
                    Err(ContractExprError::TypeMismatch {
                        loc: op_pos,
                        message: "unary `-` requires an integer operand".into(),
                    })
                } else if let (Some(v), SharedType::MathematicalInteger) =
                    (extract_int_literal(&operand), operand.ty())
                {
                    let neg = v.checked_neg().ok_or_else(|| ContractExprError::Syntax {
                        loc: op_pos,
                        message: "negated integer literal overflows i128".into(),
                    })?;
                    Ok(SharedExpr::Literal {
                        value: int_value_json(neg)?,
                        ty: SharedType::MathematicalInteger,
                    })
                } else {
                    let ty = match self.env.domain {
                        ContractExprDomain::Mathematical => SharedType::MathematicalInteger,
                        ContractExprDomain::Machine { .. } => {
                            if let SharedType::Integer { signed: false, .. } = operand.ty() {
                                return Err(ContractExprError::TypeMismatch {
                                    loc: op_pos,
                                    message: "unary `-` is forbidden on unsigned machine integers"
                                        .into(),
                                });
                            }
                            operand.ty().clone()
                        }
                    };
                    Ok(SharedExpr::Unary {
                        operator: "-".into(),
                        operand: Box::new(operand),
                        ty,
                    })
                }
            }
            TokenKind::Plus => {
                let op_pos = self.advance().pos;
                let operand = self.parse_unary()?;
                if !is_integral_type(operand.ty()) {
                    Err(ContractExprError::TypeMismatch {
                        loc: op_pos,
                        message: "unary `+` requires an integer operand".into(),
                    })
                } else {
                    let ty = operand.ty().clone();
                    Ok(SharedExpr::Unary {
                        operator: "+".into(),
                        operand: Box::new(operand),
                        ty,
                    })
                }
            }
            TokenKind::Tilde => {
                let op_pos = self.advance().pos;
                let operand = self.parse_unary()?;
                if !matches!(operand.ty(), SharedType::Integer { .. }) {
                    Err(ContractExprError::TypeMismatch {
                        loc: op_pos,
                        message: "bitwise complement `~` requires a fixed-width integer operand"
                            .into(),
                    })
                } else {
                    let ty = operand.ty().clone();
                    Ok(SharedExpr::Unary {
                        operator: "~".into(),
                        operand: Box::new(operand),
                        ty,
                    })
                }
            }
            TokenKind::Star => {
                let op_pos = self.advance().pos;
                let operand = self.parse_unary()?;
                match operand.ty().clone() {
                    SharedType::Pointer {
                        pointee: Some(inner),
                        ..
                    }
                    | SharedType::Reference {
                        referent: Some(inner),
                        ..
                    } => Ok(SharedExpr::Deref {
                        pointer: Box::new(operand),
                        ty: *inner,
                    }),
                    other => Err(ContractExprError::TypeMismatch {
                        loc: op_pos,
                        message: format!("cannot dereference non-pointer type {other:?}"),
                    }),
                }
            }
            _ => self.parse_postfix(),
        };
        self.exit_depth();
        res
    }

    fn parse_postfix(&mut self) -> Result<SharedExpr, ContractExprError> {
        let mut base = self.parse_primary()?;
        loop {
            match self.peek().kind {
                TokenKind::Dot => {
                    let dot_pos = self.advance().pos;
                    let member_tok = self.expect_ident_name("field or method name after `.`")?;
                    if self.peek().kind == TokenKind::LParen {
                        base = self.parse_method_call(base, &member_tok.raw, &dot_pos)?;
                    } else {
                        base = self.build_field_project(base, &member_tok.raw, &member_tok.pos)?;
                    }
                }
                TokenKind::Arrow => {
                    let arrow_pos = self.advance().pos;
                    let member_tok = self.expect_ident_name("field or method name after `->`")?;
                    let deref_ty = match base.ty().clone() {
                        SharedType::Pointer {
                            pointee: Some(inner),
                            ..
                        } => *inner,
                        other => {
                            return Err(ContractExprError::TypeMismatch {
                                loc: arrow_pos,
                                message: format!(
                                    "`->` requires a typed pointer receiver, got {other:?}"
                                ),
                            });
                        }
                    };
                    let deref_base = SharedExpr::Deref {
                        pointer: Box::new(base),
                        ty: deref_ty,
                    };
                    if self.peek().kind == TokenKind::LParen {
                        base = self.parse_method_call(deref_base, &member_tok.raw, &arrow_pos)?;
                    } else {
                        base =
                            self.build_field_project(deref_base, &member_tok.raw, &member_tok.pos)?;
                    }
                }
                TokenKind::LBracket => {
                    let lb_pos = self.advance().pos;
                    let idx_or_lo = self.parse_expr()?;
                    if !is_integral_type(idx_or_lo.ty()) {
                        return Err(ContractExprError::TypeMismatch {
                            loc: lb_pos,
                            message: "index expression must have integer type".into(),
                        });
                    }
                    if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                        let inclusive = self.advance().kind == TokenKind::DotDotEq;
                        let hi = self.parse_expr()?;
                        if !is_integral_type(hi.ty()) {
                            return Err(ContractExprError::TypeMismatch {
                                loc: lb_pos,
                                message: "slice upper bound must have integer type".into(),
                            });
                        }
                        self.expect(TokenKind::RBracket, "`]` after slice range")?;
                        let base_unwrapped = unwrap_ref_type(base.ty());
                        let slice_ty = match base_unwrapped {
                            SharedType::Collection { .. } | SharedType::ByteSeq { .. } => {
                                base_unwrapped.clone()
                            }
                            other => {
                                return Err(ContractExprError::TypeMismatch {
                                    loc: lb_pos,
                                    message: format!(
                                        "slice range `[lo..hi]` requires collection or byte-seq receiver, got {other:?}"
                                    ),
                                });
                            }
                        };
                        let upper_arg = if inclusive {
                            SharedExpr::Binary {
                                operator: "+".into(),
                                left: Box::new(hi),
                                right: Box::new(SharedExpr::Literal {
                                    value: int_value_json(1)?,
                                    ty: SharedType::MathematicalInteger,
                                }),
                                ty: SharedType::MathematicalInteger,
                                domain: ExprDomain {
                                    arithmetic: ArithmeticDomain::Mathematical,
                                    ty: SharedType::MathematicalInteger,
                                    overflow: OverflowMode::NotApplicable,
                                },
                                requires: Vec::new(),
                                outcomes: vec![OutcomeKind::Normal],
                            }
                        } else {
                            hi
                        };
                        base = SharedExpr::CollectionOp {
                            op_name: "slice".into(),
                            receiver: Box::new(base),
                            args: vec![idx_or_lo, upper_arg],
                            ty: slice_ty,
                        };
                    } else {
                        self.expect(TokenKind::RBracket, "`]` after index expression")?;
                        let elem_ty = match unwrap_ref_type(base.ty()) {
                            SharedType::Collection { element, .. } => (**element).clone(),
                            SharedType::ByteSeq { .. } => {
                                SharedType::integer(8, false, Some("u8".into()))
                            }
                            SharedType::Pointer {
                                pointee: Some(inner),
                                ..
                            } => (**inner).clone(),
                            other => {
                                return Err(ContractExprError::TypeMismatch {
                                    loc: lb_pos,
                                    message: format!(
                                        "indexing `[...]` requires collection, byte-seq, or pointer receiver, got {other:?}"
                                    ),
                                });
                            }
                        };
                        base = SharedExpr::Index {
                            base: Box::new(base),
                            index: Box::new(idx_or_lo),
                            ty: elem_ty,
                        };
                    }
                }
                _ => break,
            }
        }
        Ok(base)
    }

    fn expect_ident_name(&mut self, label: &str) -> Result<Token, ContractExprError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Ident(_) => {
                self.index += 1;
                Ok(tok)
            }
            _ => Err(ContractExprError::Syntax {
                loc: tok.pos,
                message: format!("expected {label}, found `{}`", tok.raw),
            }),
        }
    }

    fn build_field_project(
        &self,
        base: SharedExpr,
        field: &str,
        pos: &SourcePos,
    ) -> Result<SharedExpr, ContractExprError> {
        let rec_ty = unwrap_ref_type(base.ty());
        let (rec_id, rec_name) = match rec_ty {
            SharedType::Record { id, name, .. } => (id.as_str(), name.as_str()),
            other => {
                return Err(ContractExprError::TypeMismatch {
                    loc: pos.clone(),
                    message: format!("field access `.{field}` requires a record receiver, got {other:?}"),
                });
            }
        };
        let rec = self
            .env
            .lookup_record(rec_id, rec_name)
            .ok_or_else(|| ContractExprError::UnknownField {
                loc: pos.clone(),
                record: rec_name.to_string(),
                field: field.to_string(),
            })?;
        let field_ty = rec
            .fields
            .get(field)
            .ok_or_else(|| ContractExprError::UnknownField {
                loc: pos.clone(),
                record: rec.name.clone(),
                field: field.to_string(),
            })?
            .clone();
        Ok(SharedExpr::FieldProject {
            receiver: Box::new(base),
            field: field.to_string(),
            opaque_siblings: Vec::new(),
            ty: field_ty,
        })
    }

    fn parse_arg_list(&mut self) -> Result<Vec<SharedExpr>, ContractExprError> {
        self.expect(TokenKind::LParen, "`(`")?;
        let mut args = Vec::new();
        if self.peek().kind != TokenKind::RParen {
            loop {
                args.push(self.parse_expr()?);
                if self.peek().kind == TokenKind::Comma {
                    self.advance();
                } else {
                    break;
                }
            }
        }
        self.expect(TokenKind::RParen, "`)`")?;
        Ok(args)
    }

    fn parse_method_call(
        &mut self,
        base: SharedExpr,
        method: &str,
        pos: &SourcePos,
    ) -> Result<SharedExpr, ContractExprError> {
        let args = self.parse_arg_list()?;
        let base_ty = unwrap_ref_type(base.ty()).clone();

        // Built-in collection / slice / map / set / byte-seq methods.
        match &base_ty {
            SharedType::Collection { element, .. } => match method {
                "len" | "size" => {
                    if !args.is_empty() {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.{method}()` takes 0 arguments, got {}", args.len()),
                        });
                    }
                    Ok(SharedExpr::SliceLen {
                        expr: Box::new(base),
                        ty: usize_type(),
                    })
                }
                "is_empty" | "empty" => {
                    if !args.is_empty() {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.{method}()` takes 0 arguments, got {}", args.len()),
                        });
                    }
                    Ok(SharedExpr::CollectionOp {
                        op_name: "is_empty".into(),
                        receiver: Box::new(base),
                        args: Vec::new(),
                        ty: SharedType::bool_type(),
                    })
                }
                "contains" => {
                    if args.len() != 1 {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.contains(...)` takes 1 argument, got {}", args.len()),
                        });
                    }
                    let arg = self.check_arg_type(args.into_iter().next().unwrap(), element, pos)?;
                    Ok(SharedExpr::CollectionOp {
                        op_name: "contains".into(),
                        receiver: Box::new(base),
                        args: vec![arg],
                        ty: SharedType::bool_type(),
                    })
                }
                _ => Err(ContractExprError::UnknownMethod {
                    loc: pos.clone(),
                    record: "Collection".into(),
                    method: method.into(),
                }),
            },
            SharedType::ByteSeq { .. } => match method {
                "len" | "size" => {
                    if !args.is_empty() {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.{method}()` takes 0 arguments, got {}", args.len()),
                        });
                    }
                    Ok(SharedExpr::SliceLen {
                        expr: Box::new(base),
                        ty: usize_type(),
                    })
                }
                "is_empty" | "empty" => {
                    if !args.is_empty() {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.{method}()` takes 0 arguments, got {}", args.len()),
                        });
                    }
                    Ok(SharedExpr::CollectionOp {
                        op_name: "is_empty".into(),
                        receiver: Box::new(base),
                        args: Vec::new(),
                        ty: SharedType::bool_type(),
                    })
                }
                _ => Err(ContractExprError::UnknownMethod {
                    loc: pos.clone(),
                    record: "ByteSeq".into(),
                    method: method.into(),
                }),
            },
            SharedType::Map { key, value, .. } => match method {
                "len" | "size" => {
                    if !args.is_empty() {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.{method}()` takes 0 arguments, got {}", args.len()),
                        });
                    }
                    Ok(SharedExpr::SliceLen {
                        expr: Box::new(base),
                        ty: usize_type(),
                    })
                }
                "is_empty" | "empty" => {
                    if !args.is_empty() {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.{method}()` takes 0 arguments, got {}", args.len()),
                        });
                    }
                    Ok(SharedExpr::CollectionOp {
                        op_name: "is_empty".into(),
                        receiver: Box::new(base),
                        args: Vec::new(),
                        ty: SharedType::bool_type(),
                    })
                }
                "contains_key" | "contains" => {
                    if args.len() != 1 {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.{method}(...)` takes 1 argument, got {}", args.len()),
                        });
                    }
                    let arg = self.check_arg_type(args.into_iter().next().unwrap(), key, pos)?;
                    Ok(SharedExpr::CollectionOp {
                        op_name: "contains_key".into(),
                        receiver: Box::new(base),
                        args: vec![arg],
                        ty: SharedType::bool_type(),
                    })
                }
                "get" => {
                    if args.len() != 1 {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.get(...)` takes 1 argument, got {}", args.len()),
                        });
                    }
                    let arg = self.check_arg_type(args.into_iter().next().unwrap(), key, pos)?;
                    Ok(SharedExpr::CollectionOp {
                        op_name: "get".into(),
                        receiver: Box::new(base),
                        args: vec![arg],
                        ty: (**value).clone(),
                    })
                }
                _ => Err(ContractExprError::UnknownMethod {
                    loc: pos.clone(),
                    record: "Map".into(),
                    method: method.into(),
                }),
            },
            SharedType::Set { element, .. } => match method {
                "len" | "size" => {
                    if !args.is_empty() {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.{method}()` takes 0 arguments, got {}", args.len()),
                        });
                    }
                    Ok(SharedExpr::SliceLen {
                        expr: Box::new(base),
                        ty: usize_type(),
                    })
                }
                "is_empty" | "empty" => {
                    if !args.is_empty() {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.{method}()` takes 0 arguments, got {}", args.len()),
                        });
                    }
                    Ok(SharedExpr::CollectionOp {
                        op_name: "is_empty".into(),
                        receiver: Box::new(base),
                        args: Vec::new(),
                        ty: SharedType::bool_type(),
                    })
                }
                "contains" => {
                    if args.len() != 1 {
                        return Err(ContractExprError::TypeMismatch {
                            loc: pos.clone(),
                            message: format!("`.contains(...)` takes 1 argument, got {}", args.len()),
                        });
                    }
                    let arg = self.check_arg_type(args.into_iter().next().unwrap(), element, pos)?;
                    Ok(SharedExpr::CollectionOp {
                        op_name: "contains".into(),
                        receiver: Box::new(base),
                        args: vec![arg],
                        ty: SharedType::bool_type(),
                    })
                }
                _ => Err(ContractExprError::UnknownMethod {
                    loc: pos.clone(),
                    record: "Set".into(),
                    method: method.into(),
                }),
            },
            SharedType::Record { id, name, .. } => {
                let rec = self
                    .env
                    .lookup_record(id, name)
                    .ok_or_else(|| ContractExprError::UnknownMethod {
                        loc: pos.clone(),
                        record: name.clone(),
                        method: method.into(),
                    })?;
                let sig = rec
                    .methods
                    .get(method)
                    .ok_or_else(|| ContractExprError::UnknownMethod {
                        loc: pos.clone(),
                        record: rec.name.clone(),
                        method: method.into(),
                    })?;
                if args.len() != sig.params.len() {
                    return Err(ContractExprError::TypeMismatch {
                        loc: pos.clone(),
                        message: format!(
                            "method `{}::{method}` expects {} argument(s), got {}",
                            rec.name,
                            sig.params.len(),
                            args.len()
                        ),
                    });
                }
                let mut checked_args = Vec::with_capacity(args.len() + 1);
                checked_args.push(base);
                for (arg, expected_ty) in args.into_iter().zip(&sig.params) {
                    checked_args.push(self.check_arg_type(arg, expected_ty, pos)?);
                }
                let target_id = sig
                    .target_id
                    .clone()
                    .unwrap_or_else(|| format!("{}::{method}", rec.name));
                Ok(SharedExpr::Call {
                    target_id,
                    args: checked_args,
                    ty: sig.return_type.clone(),
                    may_throw: false,
                })
            }
            other => Err(ContractExprError::TypeMismatch {
                loc: pos.clone(),
                message: format!("cannot call method `.{method}(...)` on type {other:?}"),
            }),
        }
    }

    fn check_arg_type(
        &self,
        arg: SharedExpr,
        expected: &SharedType,
        pos: &SourcePos,
    ) -> Result<SharedExpr, ContractExprError> {
        let arg = promote_literal_if_needed(arg, expected, pos)?;
        if types_structurally_equal(arg.ty(), expected)
            || (self.env.domain == ContractExprDomain::Mathematical
                && is_integral_type(arg.ty())
                && is_integral_type(expected))
        {
            Ok(arg)
        } else {
            Err(ContractExprError::TypeMismatch {
                loc: pos.clone(),
                message: format!("expected argument type {expected:?}, got {:?}", arg.ty()),
            })
        }
    }

    fn parse_primary(&mut self) -> Result<SharedExpr, ContractExprError> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Bool(b) => {
                self.advance();
                Ok(SharedExpr::Literal {
                    value: Value::Bool(b),
                    ty: SharedType::bool_type(),
                })
            }
            TokenKind::Int(n) => {
                self.advance();
                Ok(SharedExpr::Literal {
                    value: int_value_json(n)?,
                    ty: SharedType::MathematicalInteger,
                })
            }
            TokenKind::KwResult => {
                self.advance();
                if self.phase != ClausePhase::Ensures {
                    return Err(ContractExprError::PhaseViolation {
                        loc: tok.pos,
                        message: format!(
                            "`result` is only allowed in `ensures` clauses, not `{:?}`",
                            self.phase
                        ),
                    });
                }
                if self.in_old {
                    return Err(ContractExprError::PhaseViolation {
                        loc: tok.pos,
                        message: "`result` is forbidden inside `old(...)`".into(),
                    });
                }
                let ret_ty = self
                    .env
                    .return_type
                    .clone()
                    .ok_or_else(|| ContractExprError::PhaseViolation {
                        loc: tok.pos.clone(),
                        message: "`result` used in a function with no declared return type".into(),
                    })?;
                if matches!(ret_ty, SharedType::Void { .. } | SharedType::Unit { .. }) {
                    return Err(ContractExprError::PhaseViolation {
                        loc: tok.pos,
                        message: "`result` cannot be referenced on a void/unit function".into(),
                    });
                }
                Ok(SharedExpr::Result { ty: ret_ty })
            }
            TokenKind::KwOld => {
                self.advance();
                if !matches!(self.phase, ClausePhase::Ensures | ClausePhase::EnsuresOnThrow) {
                    return Err(ContractExprError::PhaseViolation {
                        loc: tok.pos,
                        message: format!(
                            "`old(...)` is only allowed in `ensures` or `ensures_on_throw`, not `{:?}`",
                            self.phase
                        ),
                    });
                }
                if self.in_old {
                    return Err(ContractExprError::PhaseViolation {
                        loc: tok.pos,
                        message: "nested `old(...)` is forbidden".into(),
                    });
                }
                self.expect(TokenKind::LParen, "`(` after `old`")?;
                self.in_old = true;
                let inner = self.parse_expr();
                self.in_old = false;
                let inner = inner?;
                self.expect(TokenKind::RParen, "`)` after `old(...)`")?;
                let ty = inner.ty().clone();
                Ok(SharedExpr::Old {
                    expr: Box::new(inner),
                    ty,
                })
            }
            TokenKind::KwSizeOf => {
                self.advance();
                self.expect(TokenKind::LParen, "`(` after `sizeof`")?;
                let target_type = self.parse_sizeof_operand()?;
                self.expect(TokenKind::RParen, "`)` after `sizeof(...)`")?;
                Ok(SharedExpr::SizeOf {
                    target_type,
                    ty: usize_type(),
                })
            }
            TokenKind::KwForall | TokenKind::KwExists => {
                let is_forall = tok.kind == TokenKind::KwForall;
                self.advance();
                self.parse_quantifier(is_forall, &tok.pos)
            }
            TokenKind::LParen => {
                self.advance();
                let inner = self.parse_expr()?;
                self.expect(TokenKind::RParen, "`)`")?;
                Ok(inner)
            }
            TokenKind::Ident(name) => {
                self.advance();
                if self.peek().kind == TokenKind::LParen {
                    // Pure free function / @antt / @model call.
                    let args = self.parse_arg_list()?;
                    let sig = self
                        .env
                        .functions
                        .get(&name)
                        .ok_or_else(|| ContractExprError::UnboundFunction {
                            loc: tok.pos.clone(),
                            name: name.clone(),
                        })?;
                    if args.len() != sig.params.len() {
                        return Err(ContractExprError::TypeMismatch {
                            loc: tok.pos,
                            message: format!(
                                "function `{name}` expects {} argument(s), got {}",
                                sig.params.len(),
                                args.len()
                            ),
                        });
                    }
                    let mut checked_args = Vec::with_capacity(args.len());
                    for (arg, expected_ty) in args.into_iter().zip(&sig.params) {
                        checked_args.push(self.check_arg_type(arg, expected_ty, &tok.pos)?);
                    }
                    Ok(SharedExpr::Call {
                        target_id: sig.target_id.clone(),
                        args: checked_args,
                        ty: sig.return_type.clone(),
                        may_throw: false,
                    })
                } else {
                    let ty = self
                        .lookup_var(&name)
                        .ok_or_else(|| ContractExprError::UnboundIdentifier {
                            loc: tok.pos,
                            name: name.clone(),
                        })?
                        .clone();
                    Ok(SharedExpr::Parameter { name, ty })
                }
            }
            _ => Err(ContractExprError::Syntax {
                loc: tok.pos,
                message: format!("unexpected token `{}` in expression", tok.raw),
            }),
        }
    }

    fn parse_sizeof_operand(&mut self) -> Result<SharedType, ContractExprError> {
        let saved = self.index;
        if let Some(ty) = self.try_parse_type_spec() {
            if self.peek().kind == TokenKind::RParen {
                return Ok(ty);
            }
        }
        self.index = saved;
        let expr = self.parse_expr()?;
        Ok(expr.ty().clone())
    }

    fn try_parse_type_spec(&mut self) -> Option<SharedType> {
        let mut is_const = false;
        if let TokenKind::Ident(ref s) = self.peek().kind {
            if s == "const" {
                is_const = true;
                self.advance();
            }
        }
        let base_name = match &self.peek().kind {
            TokenKind::Ident(s) => {
                let first = s.clone();
                self.advance();
                // Support two-word C++ integer type names (`unsigned int`, `unsigned long`, etc.).
                if matches!(first.as_str(), "unsigned" | "signed") {
                    if let TokenKind::Ident(next) = &self.peek().kind {
                        if matches!(next.as_str(), "char" | "short" | "int" | "long") {
                            let combined = format!("{first} {next}");
                            self.advance();
                            combined
                        } else {
                            first
                        }
                    } else {
                        first
                    }
                } else {
                    first
                }
            }
            _ => return None,
        };

        let mut ty = self
            .env
            .named_types
            .get(&base_name)
            .cloned()
            .or_else(|| resolve_builtin_type_name(&base_name))
            .or_else(|| {
                self.env.lookup_record(&base_name, &base_name).map(|r| {
                    SharedType::Record {
                        id: r.id.clone(),
                        name: r.name.clone(),
                        source_type: Some(r.name.clone()),
                    }
                })
            })?;

        loop {
            match self.peek().kind {
                TokenKind::Star => {
                    self.advance();
                    ty = SharedType::Pointer {
                        pointee: Some(Box::new(ty)),
                        is_const,
                        source_type: None,
                    };
                    is_const = false;
                }
                TokenKind::Amp => {
                    self.advance();
                    ty = SharedType::Reference {
                        referent: Some(Box::new(ty)),
                        is_mut: !is_const,
                        source_type: None,
                    };
                    is_const = false;
                }
                _ => break,
            }
        }

        Some(ty)
    }

    fn parse_quantifier(
        &mut self,
        is_forall: bool,
        kw_pos: &SourcePos,
    ) -> Result<SharedExpr, ContractExprError> {
        let var_tok = self.expect_ident_name("quantifier variable name")?;
        let var_name = var_tok.raw;

        // Optional `: Type` annotation before `in`.
        let annotated_ty = if self.peek().kind == TokenKind::Colon {
            self.advance();
            let ty_pos = self.pos();
            let ty = self.try_parse_type_spec().ok_or_else(|| {
                ContractExprError::Syntax {
                    loc: ty_pos.clone(),
                    message: "expected integer type name after `:` in quantifier".into(),
                }
            })?;
            if !is_integral_type(&ty) {
                return Err(ContractExprError::TypeMismatch {
                    loc: ty_pos,
                    message: "quantifier variable must have integer or mathematical-integer type"
                        .into(),
                });
            }
            Some(ty)
        } else {
            None
        };

        self.expect(TokenKind::KwIn, "`in` in bounded quantifier")?;
        let lower_pos = self.pos();
        let lower = self.parse_expr()?;
        if !is_integral_type(lower.ty()) {
            return Err(ContractExprError::TypeMismatch {
                loc: lower_pos,
                message: "quantifier lower bound must have integer type".into(),
            });
        }
        let inclusive = match self.peek().kind {
            TokenKind::DotDot => {
                self.advance();
                false
            }
            TokenKind::DotDotEq => {
                self.advance();
                true
            }
            _ => {
                return Err(ContractExprError::Syntax {
                    loc: self.pos(),
                    message: format!(
                        "expected `..` or `..=` in quantifier range, found `{}`",
                        self.peek().raw
                    ),
                });
            }
        };
        let upper_pos = self.pos();
        let upper = self.parse_expr()?;
        if !is_integral_type(upper.ty()) {
            return Err(ContractExprError::TypeMismatch {
                loc: upper_pos,
                message: "quantifier upper bound must have integer type".into(),
            });
        }
        self.expect(TokenKind::Colon, "`:` before quantifier body")?;

        let (lower, upper, var_type) = if let Some(ann) = annotated_ty {
            let l = promote_literal_if_needed(lower, &ann, kw_pos)?;
            let u = promote_literal_if_needed(upper, &ann, kw_pos)?;
            (l, u, ann)
        } else {
            let l = promote_literal_if_needed(lower, upper.ty(), kw_pos)?;
            let u = promote_literal_if_needed(upper, l.ty(), kw_pos)?;
            let vt = if types_structurally_equal(l.ty(), u.ty()) {
                l.ty().clone()
            } else {
                SharedType::MathematicalInteger
            };
            (l, u, vt)
        };

        self.locals.push((var_name.clone(), var_type.clone()));
        let body_res = self.parse_expr();
        self.locals.pop();
        let body = body_res?;

        if !is_bool_type(body.ty()) {
            return Err(ContractExprError::TypeMismatch {
                loc: kw_pos.clone(),
                message: "quantifier body must have bool type".into(),
            });
        }

        let ty = SharedType::bool_type();
        if is_forall {
            Ok(SharedExpr::Forall {
                var: var_name,
                var_type,
                lower: Box::new(lower),
                upper: Box::new(upper),
                inclusive,
                body: Box::new(body),
                ty,
            })
        } else {
            Ok(SharedExpr::Exists {
                var: var_name,
                var_type,
                lower: Box::new(lower),
                upper: Box::new(upper),
                inclusive,
                body: Box::new(body),
                ty,
            })
        }
    }

    fn parse_modifies_list(&mut self) -> Result<Vec<ModifiesTarget>, ContractExprError> {
        if self.peek().kind == TokenKind::Eof {
            return Err(ContractExprError::Syntax {
                loc: self.pos(),
                message: "empty `modifies` clause (use `nothing` or list modified locations)".into(),
            });
        }
        let mut items = Vec::new();
        loop {
            items.push(self.parse_modifies_item()?);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
                if self.peek().kind == TokenKind::Eof {
                    return Err(ContractExprError::Syntax {
                        loc: self.pos(),
                        message: "trailing comma in `modifies` clause".into(),
                    });
                }
            } else {
                break;
            }
        }
        if self.peek().kind != TokenKind::Eof {
            return Err(ContractExprError::Syntax {
                loc: self.pos(),
                message: format!(
                    "unexpected trailing token `{}` in `modifies` clause",
                    self.peek().raw
                ),
            });
        }
        let has_nothing = items.iter().any(|m| matches!(m, ModifiesTarget::Nothing));
        if has_nothing && items.len() > 1 {
            return Err(ContractExprError::Syntax {
                loc: self.pos(),
                message: "`modifies nothing` cannot be combined with other targets".into(),
            });
        }
        Ok(items)
    }

    fn parse_modifies_item(&mut self) -> Result<ModifiesTarget, ContractExprError> {
        let start_pos = self.pos();
        if let TokenKind::Ident(ref s) = self.peek().kind {
            if s == "nothing"
                && self
                    .peek_next()
                    .is_some_and(|t| matches!(t.kind, TokenKind::Comma | TokenKind::Eof))
            {
                self.advance();
                return Ok(ModifiesTarget::Nothing);
            }
        }

        // Handle `*ptr` pointer dereference target.
        if self.peek().kind == TokenKind::Star {
            self.advance();
            let ptr_expr = self.parse_postfix()?;
            if !matches!(
                ptr_expr.ty(),
                SharedType::Pointer { .. } | SharedType::Reference { .. }
            ) {
                return Err(ContractExprError::TypeMismatch {
                    loc: start_pos,
                    message: format!(
                        "`modifies *expr` requires a pointer or reference, got {:?}",
                        ptr_expr.ty()
                    ),
                });
            }
            return Ok(ModifiesTarget::Deref {
                pointer: Box::new(ptr_expr),
            });
        }

        // Parse base identifier and walk postfix path (`.field`, `->field`, `[i]`, `[lo..hi]`).
        let ident_tok = self.expect_ident_name("modifiable location")?;
        let name = ident_tok.raw;
        let var_ty = self
            .lookup_var(&name)
            .ok_or_else(|| ContractExprError::UnboundIdentifier {
                loc: ident_tok.pos.clone(),
                name: name.clone(),
            })?
            .clone();

        let mut cur_expr = SharedExpr::Parameter {
            name: name.clone(),
            ty: var_ty,
        };
        let mut target = ModifiesTarget::Variable { name };

        loop {
            match self.peek().kind {
                TokenKind::Dot => {
                    let dot_pos = self.advance().pos;
                    let field_tok = self.expect_ident_name("field name after `.`")?;
                    let projected =
                        self.build_field_project(cur_expr.clone(), &field_tok.raw, &dot_pos)?;
                    target = ModifiesTarget::Field {
                        base: Box::new(cur_expr),
                        field: field_tok.raw,
                    };
                    cur_expr = projected;
                }
                TokenKind::Arrow => {
                    let arrow_pos = self.advance().pos;
                    let field_tok = self.expect_ident_name("field name after `->`")?;
                    let deref_ty = match cur_expr.ty().clone() {
                        SharedType::Pointer {
                            pointee: Some(inner),
                            ..
                        } => *inner,
                        other => {
                            return Err(ContractExprError::TypeMismatch {
                                loc: arrow_pos,
                                message: format!(
                                    "`->` in `modifies` requires a typed pointer, got {other:?}"
                                ),
                            });
                        }
                    };
                    let deref_expr = SharedExpr::Deref {
                        pointer: Box::new(cur_expr),
                        ty: deref_ty,
                    };
                    let projected =
                        self.build_field_project(deref_expr.clone(), &field_tok.raw, &arrow_pos)?;
                    target = ModifiesTarget::Field {
                        base: Box::new(deref_expr),
                        field: field_tok.raw,
                    };
                    cur_expr = projected;
                }
                TokenKind::LBracket => {
                    let lb_pos = self.advance().pos;
                    let elem_ty = match unwrap_ref_type(cur_expr.ty()) {
                        SharedType::Collection { element, .. } => (**element).clone(),
                        SharedType::ByteSeq { .. } => {
                            SharedType::integer(8, false, Some("u8".into()))
                        }
                        SharedType::Pointer {
                            pointee: Some(inner),
                            ..
                        } => (**inner).clone(),
                        other => {
                            return Err(ContractExprError::TypeMismatch {
                                loc: lb_pos,
                                message: format!(
                                    "indexing in `modifies` requires collection, byte-seq, or pointer, got {other:?}"
                                ),
                            });
                        }
                    };
                    let lo = self.parse_expr()?;
                    if !is_integral_type(lo.ty()) {
                        return Err(ContractExprError::TypeMismatch {
                            loc: lb_pos,
                            message: "index in `modifies` must have integer type".into(),
                        });
                    }
                    if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                        let inclusive = self.advance().kind == TokenKind::DotDotEq;
                        let hi = self.parse_expr()?;
                        if !is_integral_type(hi.ty()) {
                            return Err(ContractExprError::TypeMismatch {
                                loc: lb_pos,
                                message: "slice upper bound in `modifies` must have integer type"
                                    .into(),
                            });
                        }
                        self.expect(TokenKind::RBracket, "`]` after modifies slice range")?;
                        return Ok(ModifiesTarget::SliceRange {
                            base: Box::new(cur_expr),
                            lower: Box::new(lo),
                            upper: Box::new(hi),
                            inclusive,
                        });
                    } else {
                        self.expect(TokenKind::RBracket, "`]` after modifies index")?;
                        let indexed = SharedExpr::Index {
                            base: Box::new(cur_expr.clone()),
                            index: Box::new(lo.clone()),
                            ty: elem_ty,
                        };
                        target = ModifiesTarget::Index {
                            base: Box::new(cur_expr),
                            index: Box::new(lo),
                        };
                        cur_expr = indexed;
                    }
                }
                _ => break,
            }
        }

        Ok(target)
    }
}

fn unwrap_ref_type(ty: &SharedType) -> &SharedType {
    match ty {
        SharedType::Reference {
            referent: Some(inner),
            ..
        } => inner,
        other => other,
    }
}

/// Parse and type-check a general contract expression into a validated [`SharedExpr`].
///
/// Fails closed on syntax errors, unbound identifiers/functions, unknown fields/methods,
/// phase violations (`old` in `requires`, `result` in `ensures_on_throw`), type mismatches,
/// or IR validation failures, reporting exact 1-based `(line, column)` diagnostics.
pub fn parse_contract_expr(
    input: &str,
    phase: ClausePhase,
    env: &ContractEnv,
) -> Result<SharedExpr, ContractExprError> {
    if phase == ClausePhase::Modifies {
        return Err(ContractExprError::PhaseViolation {
            loc: SourcePos {
                file: env.file.clone(),
                line: env.base_line,
                column: env.base_column,
            },
            message: "use `parse_modifies_clause` for `modifies` clauses".into(),
        });
    }
    let mut parser = Parser::new(input, phase, env)?;
    if parser.peek().kind == TokenKind::Eof {
        return Err(ContractExprError::Syntax {
            loc: parser.pos(),
            message: "empty contract expression".into(),
        });
    }
    let expr = parser.parse_expr()?;
    if parser.peek().kind != TokenKind::Eof {
        return Err(ContractExprError::Syntax {
            loc: parser.pos(),
            message: format!("unexpected trailing token `{}`", parser.peek().raw),
        });
    }

    // Enforce phase result type expectations.
    match phase {
        ClausePhase::Requires
        | ClausePhase::Ensures
        | ClausePhase::EnsuresOnThrow
        | ClausePhase::Invariant => {
            if !is_bool_type(expr.ty()) {
                return Err(ContractExprError::TypeMismatch {
                    loc: SourcePos {
                        file: env.file.clone(),
                        line: env.base_line,
                        column: env.base_column,
                    },
                    message: format!(
                        "{phase:?} clause must evaluate to bool, got {:?}",
                        expr.ty()
                    ),
                });
            }
        }
        ClausePhase::Decreases => {
            if !is_integral_type(expr.ty()) {
                return Err(ContractExprError::TypeMismatch {
                    loc: SourcePos {
                        file: env.file.clone(),
                        line: env.base_line,
                        column: env.base_column,
                    },
                    message: format!(
                        "`decreases` ranking expression must have integer type, got {:?}",
                        expr.ty()
                    ),
                });
            }
        }
        ClausePhase::Modifies => unreachable!(),
    }

    // Validate the resulting SharedExpr fail-closed.
    expr.validate_contract_expr("contract")
        .map_err(|e| ContractExprError::IrValidation {
            loc: SourcePos {
                file: env.file.clone(),
                line: env.base_line,
                column: env.base_column,
            },
            message: e.to_string(),
        })?;

    Ok(expr)
}

/// Parse and validate a `//@ modifies` clause into structured [`ModifiesTarget`] entries.
pub fn parse_modifies_clause(
    input: &str,
    env: &ContractEnv,
) -> Result<Vec<ModifiesTarget>, ContractExprError> {
    let mut parser = Parser::new(input, ClausePhase::Modifies, env)?;
    let targets = parser.parse_modifies_list()?;
    for (i, target) in targets.iter().enumerate() {
        target
            .validate(&format!("modifies[{i}]"))
            .map_err(|e| ContractExprError::IrValidation {
                loc: SourcePos {
                    file: env.file.clone(),
                    line: env.base_line,
                    column: env.base_column,
                },
                message: e.to_string(),
            })?;
    }
    Ok(targets)
}

/// Parse all behavioral clauses of a [`TargetBlock`] (`requires`, `ensures`,
/// `ensures_on_throw`, `modifies`, `invariant`, `decreases`) into a validated [`CfgContract`].
pub fn parse_target_contract(
    target: &TargetBlock,
    env: &ContractEnv,
) -> Result<CfgContract, ContractExprError> {
    let mut out = CfgContract::default();
    let clause_env = |line: usize| {
        let mut e = env.clone();
        e.base_line = line.max(1);
        e.base_column = 1;
        e
    };

    for c in target.requires() {
        out.requires
            .push(parse_contract_expr(&c.text, ClausePhase::Requires, &clause_env(c.line))?);
    }
    for c in target.ensures() {
        out.ensures
            .push(parse_contract_expr(&c.text, ClausePhase::Ensures, &clause_env(c.line))?);
    }
    for c in target.ensures_on_throw() {
        out.ensures_on_throw.push(parse_contract_expr(
            &c.text,
            ClausePhase::EnsuresOnThrow,
            &clause_env(c.line),
        )?);
    }
    for c in target.modifies() {
        let mut targets = parse_modifies_clause(&c.text, &clause_env(c.line))?;
        out.modifies.append(&mut targets);
    }
    for c in target.clauses_of(crate::parser::ClauseKind::Invariant) {
        out.invariants.push(parse_contract_expr(
            &c.text,
            ClausePhase::Invariant,
            &clause_env(c.line),
        )?);
    }
    let decs = target.decreases();
    if let Some(first) = decs.first() {
        out.decreases = Some(parse_contract_expr(
            &first.text,
            ClausePhase::Decreases,
            &clause_env(first.line),
        )?);
    }
    out.allows_wrap = target.allows_wrap;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_sidecar_str;

    fn u8_ty() -> SharedType {
        SharedType::integer(8, false, Some("uint8_t".into()))
    }

    fn u32_ty() -> SharedType {
        SharedType::integer(32, false, Some("uint32_t".into()))
    }

    fn u64_ty() -> SharedType {
        SharedType::integer(64, false, Some("uint64_t".into()))
    }

    fn i32_ty() -> SharedType {
        SharedType::integer(32, true, Some("int32_t".into()))
    }

    fn rich_env() -> ContractEnv {
        let mut fields = BTreeMap::new();
        fields.insert("size".into(), u64_ty());
        fields.insert("cap".into(), u64_ty());
        fields.insert("flags".into(), u32_ty());
        fields.insert(
            "buf".into(),
            SharedType::Collection {
                element: Box::new(u8_ty()),
                kind_tag: "slice".into(),
                source_type: Some("std::span<uint8_t>".into()),
            },
        );
        let mut methods = BTreeMap::new();
        methods.insert(
            "capacity".into(),
            RecordMethodInfo {
                target_id: Some("RingBuf::capacity".into()),
                params: Vec::new(),
                return_type: u64_ty(),
            },
        );
        let rec = RecordInfo {
            id: "rec:RingBuf".into(),
            name: "RingBuf".into(),
            fields,
            methods,
        };
        let rec_ty = SharedType::Record {
            id: "rec:RingBuf".into(),
            name: "RingBuf".into(),
            source_type: Some("RingBuf".into()),
        };

        ContractEnv::new()
            .with_record(rec)
            .with_var("self", rec_ty.clone())
            .with_var(
                "ptr",
                SharedType::Pointer {
                    pointee: Some(Box::new(rec_ty)),
                    is_const: false,
                    source_type: Some("RingBuf*".into()),
                },
            )
            .with_var(
                "pkt",
                SharedType::ByteSeq {
                    source_type: Some("Bytes".into()),
                },
            )
            .with_var(
                "buf",
                SharedType::Collection {
                    element: Box::new(u8_ty()),
                    kind_tag: "slice".into(),
                    source_type: Some("&[u8]".into()),
                },
            )
            .with_var("x", i32_ty())
            .with_var("y", i32_ty())
            .with_var("n", u64_ty())
            .with_var("mask", u32_ty())
            .with_var("a", SharedType::bool_type())
            .with_var("b", SharedType::bool_type())
            .with_var("c", SharedType::bool_type())
            .with_function(
                "is_aligned",
                PureFunctionInfo {
                    target_id: "pure::is_aligned".into(),
                    params: vec![u64_ty(), u64_ty()],
                    return_type: SharedType::bool_type(),
                },
            )
            .with_return_type(u64_ty())
    }

    #[test]
    fn parses_boolean_precedence_and_right_associative_implication() {
        let env = rich_env();
        // `a ==> b ==> c` must parse right-associatively as `a ==> (b ==> c)`.
        let expr = parse_contract_expr("a ==> b ==> c", ClausePhase::Requires, &env).unwrap();
        match expr {
            SharedExpr::Implies {
                antecedent,
                consequent,
                ..
            } => {
                assert!(matches!(*antecedent, SharedExpr::Parameter { ref name, .. } if name == "a"));
                assert!(matches!(*consequent, SharedExpr::Implies { .. }));
            }
            other => panic!("expected Implies, got {other:?}"),
        }

        // `!a || b && c ==> a` binds as `((!a) || (b && c)) ==> a`.
        let expr2 = parse_contract_expr("!a || b && c ==> a", ClausePhase::Requires, &env).unwrap();
        match expr2 {
            SharedExpr::Implies { antecedent, .. } => match *antecedent {
                SharedExpr::Binary {
                    ref operator,
                    ref left,
                    ref right,
                    ..
                } => {
                    assert_eq!(operator, "||");
                    assert!(matches!(**left, SharedExpr::Unary { ref operator, .. } if operator == "!"));
                    assert!(matches!(**right, SharedExpr::Binary { ref operator, .. } if operator == "&&"));
                }
                other => panic!("expected ||, got {other:?}"),
            },
            other => panic!("expected Implies, got {other:?}"),
        }
    }

    #[test]
    fn parses_arithmetic_bitvector_ternary_and_comparisons() {
        let env = rich_env();
        let expr = parse_contract_expr(
            "((mask & 0xff) | (mask ^ 0x0f)) == (~mask >> 1) && (x + y * 2 - 1) / 3 >= (a ? x : y)",
            ClausePhase::Requires,
            &env,
        )
        .unwrap();
        assert!(expr.validate_contract_expr("arith_bv").is_ok());

        // Machine domain arithmetic produces valid machine SharedExpr (passes `validate()` with allow_math=false).
        let mach_env = rich_env().with_domain(ContractExprDomain::Machine {
            signed_overflow: OverflowMode::Trap,
            unsigned_overflow: OverflowMode::Modulo2Bits,
        });
        let mach_expr = parse_contract_expr(
            "(x + y) >= 0 && ((mask << 2) & 0xff) != 0 && (x % 4) == 0",
            ClausePhase::Requires,
            &mach_env,
        )
        .unwrap();
        assert!(mach_expr.validate("machine_arith").is_ok());
    }

    #[test]
    fn parses_old_result_field_pointer_slice_len_index_and_sizeof() {
        let env = rich_env();
        let expr = parse_contract_expr(
            "result == old(self.size) + 1 && ptr->cap == self.capacity() && pkt.len() >= sizeof(uint64_t) && buf[0] == old(self.buf[0]) && sizeof(RingBuf) > 0",
            ClausePhase::Ensures,
            &env,
        )
        .unwrap();
        assert!(expr.contains_old());
        assert!(expr.contains_result());
        assert!(expr.validate_contract_expr("post").is_ok());

        // `ensures_on_throw` allows `old(...)` and forbids `result`.
        let throw_ok = parse_contract_expr(
            "self.size == old(self.size) && is_aligned(self.cap, sizeof(uint64_t))",
            ClausePhase::EnsuresOnThrow,
            &env,
        )
        .unwrap();
        assert!(throw_ok.contains_old());
        assert!(!throw_ok.contains_result());

        let throw_bad = parse_contract_expr(
            "result == 0",
            ClausePhase::EnsuresOnThrow,
            &env,
        )
        .unwrap_err();
        assert!(matches!(throw_bad, ContractExprError::PhaseViolation { .. }));
    }

    #[test]
    fn parses_bounded_quantifiers_exclusive_and_inclusive() {
        let env = rich_env();
        let q1 = parse_contract_expr(
            "forall i in 0..n: buf[i] == old(buf[i])",
            ClausePhase::Ensures,
            &env,
        )
        .unwrap();
        match q1 {
            SharedExpr::Forall {
                ref var, inclusive, ..
            } => {
                assert_eq!(var, "i");
                assert!(!inclusive);
            }
            other => panic!("expected Forall, got {other:?}"),
        }

        let q2 = parse_contract_expr(
            "n > 0 ==> exists i in 0..=n - 1: buf[i] != 0",
            ClausePhase::Requires,
            &env,
        )
        .unwrap();
        match q2 {
            SharedExpr::Implies { consequent, .. } => match *consequent {
                SharedExpr::Exists {
                    ref var, inclusive, ..
                } => {
                    assert_eq!(var, "i");
                    assert!(inclusive);
                }
                other => panic!("expected Exists, got {other:?}"),
            },
            other => panic!("expected Implies, got {other:?}"),
        }
    }

    #[test]
    fn parses_modifies_clauses_and_rejects_invalid_combinations() {
        let env = rich_env();
        let m1 = parse_modifies_clause("nothing", &env).unwrap();
        assert_eq!(m1, vec![ModifiesTarget::Nothing]);

        let m2 =
            parse_modifies_clause("self.size, buf[0..n], self.buf[0..=3], ptr->flags, *ptr", &env)
                .unwrap();
        assert_eq!(m2.len(), 5);
        assert!(matches!(m2[0], ModifiesTarget::Field { ref field, .. } if field == "size"));
        assert!(matches!(
            m2[1],
            ModifiesTarget::SliceRange {
                inclusive: false,
                ..
            }
        ));
        assert!(matches!(
            m2[2],
            ModifiesTarget::SliceRange {
                inclusive: true,
                ..
            }
        ));
        assert!(matches!(m2[3], ModifiesTarget::Field { ref field, .. } if field == "flags"));
        assert!(matches!(m2[4], ModifiesTarget::Deref { .. }));

        // `nothing` combined with another target fails closed.
        assert!(parse_modifies_clause("nothing, self.size", &env).is_err());
        // Unbound identifier in modifies fails closed.
        let err = parse_modifies_clause("ghost_var.x", &env).unwrap_err();
        assert!(matches!(err, ContractExprError::UnboundIdentifier { .. }));
    }

    #[test]
    fn fails_closed_with_exact_line_and_column_diagnostics() {
        let env = rich_env().with_location(Some("src/ring.contracts.hpp".into()), 42, 1);

        // 1. Unbound identifier with exact line/col on second line.
        let err = parse_contract_expr("x >= 0 &&\n  unknown_var == 1", ClausePhase::Requires, &env)
            .unwrap_err();
        assert!(matches!(
            err,
            ContractExprError::UnboundIdentifier { ref name, .. } if name == "unknown_var"
        ));
        assert_eq!(err.line(), 43);
        assert_eq!(err.column(), 3);

        // 2. Invalid syntax token with exact line/col.
        let syn_err = parse_contract_expr("x + @ 1 == 2", ClausePhase::Requires, &env).unwrap_err();
        assert!(matches!(syn_err, ContractExprError::Syntax { .. }));
        assert_eq!(syn_err.line(), 42);
        assert_eq!(syn_err.column(), 5);

        // 3. Nested `old(old(...))` fails closed.
        let old_err =
            parse_contract_expr("old(old(x)) == x", ClausePhase::Ensures, &env).unwrap_err();
        assert!(matches!(old_err, ContractExprError::PhaseViolation { .. }));

        // 4. `old(...)` in `requires` fails closed.
        let req_old =
            parse_contract_expr("old(x) == x", ClausePhase::Requires, &env).unwrap_err();
        assert!(matches!(req_old, ContractExprError::PhaseViolation { .. }));

        // 5. Type mismatch (`bool + int`).
        let ty_err = parse_contract_expr("a + x == 1", ClausePhase::Requires, &env).unwrap_err();
        assert!(matches!(ty_err, ContractExprError::TypeMismatch { .. }));

        // 6. Unknown field on registered record.
        let fld_err =
            parse_contract_expr("self.nonexistent == 0", ClausePhase::Requires, &env).unwrap_err();
        assert!(matches!(fld_err, ContractExprError::UnknownField { .. }));

        // 7. Non-boolean top-level expression for `requires`.
        let non_bool = parse_contract_expr("x + 1", ClausePhase::Requires, &env).unwrap_err();
        assert!(matches!(non_bool, ContractExprError::TypeMismatch { .. }));
    }

    #[test]
    fn parses_ensures_on_throw_and_full_target_contract_from_sidecar() {
        let sidecar_src = r#"// Adjacent source contract declarations.
#pragma once
namespace cpp_contract_sidecars {

//@ target RingBuf::push(uint64_t)
//@ status ready
//@ bind {"id":"clang:0000000000000000000000000000000000000000000000000000000000000001","owner":{"file":"src/ring.hpp","line":12},"profiles":{"default":{}}}
//@ requires n <= self.cap
//@ ensures result == old(self.size) + 1
//@ ensures_on_throw self.size == old(self.size)
//@ modifies self.size, buf[0..n]
//@ invariant self.size <= self.cap
//@ decreases self.cap - self.size
uint64_t contract_push(RingBuf& self, uint64_t n);

}
"#;
        let parsed = parse_sidecar_str(
            "src/ring.contracts.hpp",
            sidecar_src,
            Some("src/ring.hpp"),
        )
        .expect("parse sidecar with ensures_on_throw");
        assert_eq!(parsed.target_blocks.len(), 1);
        let tgt = &parsed.target_blocks[0];
        assert_eq!(tgt.ensures_on_throw().len(), 1);
        assert_eq!(tgt.modifies().len(), 1);
        assert_eq!(tgt.decreases().len(), 1);

        let env = rich_env();
        let cfg_contract = parse_target_contract(tgt, &env).expect("parse target contract");
        assert_eq!(cfg_contract.requires.len(), 1);
        assert_eq!(cfg_contract.ensures.len(), 1);
        assert_eq!(cfg_contract.ensures_on_throw.len(), 1);
        assert_eq!(cfg_contract.modifies.len(), 2);
        assert_eq!(cfg_contract.invariants.len(), 1);
        assert!(cfg_contract.decreases.is_some());

        // `//@ ensures_on_throw` is forbidden on `//@ type` blocks.
        let bad_type_sidecar = r#"// Adjacent source contract declarations.
#pragma once
namespace cpp_contract_sidecars {

//@ type {"id":"rec:RingBuf","cpp":"RingBuf","location":{"file":"src/ring.hpp","line":5}}
//@ ensures_on_throw true
struct record_ringbuf;

}
"#;
        assert!(parse_sidecar_str(
            "src/ring.contracts.hpp",
            bad_type_sidecar,
            Some("src/ring.hpp")
        )
        .is_err());
    }

    #[test]
    fn handles_nested_quantifiers_scoping_slices_ternary_and_depth_limit() {
        let env = rich_env();

        // Nested quantifiers and slice range projection.
        let nested = parse_contract_expr(
            "forall i in 0..n: exists j in i..n: buf[i] <= buf[j] && buf[0..n].len() == n",
            ClausePhase::Requires,
            &env,
        )
        .unwrap();
        assert!(nested.validate_contract_expr("nested_q").is_ok());

        // Quantifier variable does NOT leak outside its body.
        let leak = parse_contract_expr(
            "(forall i in 0..n: buf[i] == 0) && i == 0",
            ClausePhase::Requires,
            &env,
        )
        .unwrap_err();
        assert!(matches!(
            leak,
            ContractExprError::UnboundIdentifier { ref name, .. } if name == "i"
        ));

        // Right-associative ternary conditional.
        let tern = parse_contract_expr(
            "(a ? x : b ? y : 0) >= 0",
            ClausePhase::Requires,
            &env,
        )
        .unwrap();
        assert!(tern.validate_contract_expr("ternary").is_ok());

        // Unbound function and unknown method fail closed.
        assert!(matches!(
            parse_contract_expr("no_such_fn(x)", ClausePhase::Requires, &env).unwrap_err(),
            ContractExprError::UnboundFunction { .. }
        ));
        assert!(matches!(
            parse_contract_expr("self.no_such_method() == 0", ClausePhase::Requires, &env)
                .unwrap_err(),
            ContractExprError::UnknownMethod { .. }
        ));

        // Nesting depth limit fails closed on deeply nested parentheses.
        let mut shallow_env = rich_env();
        shallow_env.max_depth = 8;
        let deep = format!("{}a{}", "(".repeat(20), ")".repeat(20));
        assert!(matches!(
            parse_contract_expr(&deep, ClausePhase::Requires, &shallow_env).unwrap_err(),
            ContractExprError::DepthLimitExceeded { .. }
        ));
    }
}
