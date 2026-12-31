//! Full Rust contract expression parser and compiler-type checker.
//!
//! Extends beyond the minimal subset in `driver/clauses.rs` to support:
//! - `fits(type, expr)` machine range predicates
//! - integer/bool/signed/unsigned casts (`expr as T`, `.cast_unsigned()`, `.cast_signed()`, `math(...)`, `machine(...)`)
//! - arithmetic (`+`, `-`, `*`, `/`, `%`) and explicit methods (`.wrapping_{add,sub,mul}`, `.checked_{add,sub,mul}`, `.saturating_{add,sub,mul}`)
//! - bitwise (`&`, `|`, `^`, `~`) and shift (`<<`, `>>`) operations
//! - comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) and logical ops (`&&`, `||`, `==>`, `!`)
//! - `if cond { then } else { else }` expressions
//! - `old(...)` and `result` with strict phase/nesting validation
//! - struct, tuple, and array/slice field projections (`s.field`, `t.0`, `buf[0]`, chained `a.b.0`)
//! - strict compiler-type validation against MIR parameter and return types.

use base64::{engine::general_purpose::STANDARD, Engine};
use contracts_schema::{canonical_json_sha256, AnnotationStatus, ProofStatus};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::driver::ContractMetadata;
use crate::error::RustFrontendError;
use crate::shared_ir::{OverflowMode, SharedParameter, SharedType};

const METADATA_PREFIX: &str = "cpp-contracts:v1:";
const GENERIC_PREFIX: &str = "cpp-contracts:";
const SUPPORTED_METADATA_SCHEMA: u32 = 1;
const MAX_PARSE_DEPTH: usize = 48;

/// Evaluation domain for contract expressions.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ContractDomain {
    #[default]
    Mathematical,
    Machine,
}

/// Clause phase controlling availability of `result` and `old(...)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ContractPhase {
    Requires,
    Ensures,
}

/// Exact integer literal value supporting full signed `i128` and unsigned `u128` ranges.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "repr", content = "value", rename_all = "kebab-case")]
pub enum IntLiteralValue {
    Signed(i128),
    Unsigned(u128),
}

impl IntLiteralValue {
    pub fn is_zero(self) -> bool {
        match self {
            Self::Signed(v) => v == 0,
            Self::Unsigned(v) => v == 0,
        }
    }

    pub fn is_negative(self) -> bool {
        match self {
            Self::Signed(v) => v < 0,
            Self::Unsigned(_) => false,
        }
    }

    pub fn fits_integer(self, bits: u16, signed: bool) -> bool {
        if !matches!(bits, 8 | 16 | 32 | 64 | 128) {
            return false;
        }
        if signed {
            let min = if bits == 128 {
                i128::MIN
            } else {
                -(1i128 << (bits - 1))
            };
            let max = if bits == 128 {
                i128::MAX
            } else {
                (1i128 << (bits - 1)) - 1
            };
            match self {
                Self::Signed(v) => v >= min && v <= max,
                Self::Unsigned(v) => v <= max as u128,
            }
        } else {
            let max = if bits == 128 {
                u128::MAX
            } else {
                (1u128 << bits) - 1
            };
            match self {
                Self::Signed(v) => v >= 0 && (v as u128) <= max,
                Self::Unsigned(v) => v <= max,
            }
        }
    }

    pub fn negated(self) -> Result<Self, RustFrontendError> {
        match self {
            Self::Signed(v) => v.checked_neg().map(Self::Signed).ok_or_else(|| {
                RustFrontendError::Contract("integer literal negation overflowed i128".into())
            }),
            Self::Unsigned(v) => {
                if v == 0 {
                    Ok(Self::Signed(0))
                } else if v == (1u128 << 127) {
                    Ok(Self::Signed(i128::MIN))
                } else if v <= i128::MAX as u128 {
                    Ok(Self::Signed(-(v as i128)))
                } else {
                    Err(RustFrontendError::Contract(
                        "negated integer literal exceeds i128 range".into(),
                    ))
                }
            }
        }
    }
}

/// Compiler-resolved type inside a Rust contract expression.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum ContractType {
    Bool,
    Integer {
        bits: u16,
        signed: bool,
        source_type: String,
    },
    Float {
        bits: u16,
        source_type: String,
    },
    Duration,
    MathematicalInteger,
    Unit,
    Tuple {
        elements: Vec<ContractType>,
    },
    Struct {
        name: String,
        fields: BTreeMap<String, ContractType>,
    },
    Array {
        element: Box<ContractType>,
        len: Option<u64>,
    },
}

impl ContractType {
    pub fn integer(bits: u16, signed: bool, source_type: impl Into<String>) -> Self {
        Self::Integer {
            bits,
            signed,
            source_type: source_type.into(),
        }
    }

    pub fn float(bits: u16, source_type: impl Into<String>) -> Self {
        Self::Float {
            bits,
            source_type: source_type.into(),
        }
    }

    /// Resolve a Rust primitive type name (`bool`, `u8..u128`, `usize`, `i8..i128`, `isize`, `f32`, `f64`).
    pub fn from_rust_type_name(
        name: &str,
        pointer_width: Option<u16>,
    ) -> Result<Self, RustFrontendError> {
        match name {
            "bool" => Ok(Self::Bool),
            "f32" => Ok(Self::float(32, "f32")),
            "f64" => Ok(Self::float(64, "f64")),
            "Duration" => Ok(Self::Duration),
            "u8" => Ok(Self::integer(8, false, "u8")),
            "u16" => Ok(Self::integer(16, false, "u16")),
            "u32" => Ok(Self::integer(32, false, "u32")),
            "u64" => Ok(Self::integer(64, false, "u64")),
            "u128" => Ok(Self::integer(128, false, "u128")),
            "i8" => Ok(Self::integer(8, true, "i8")),
            "i16" => Ok(Self::integer(16, true, "i16")),
            "i32" => Ok(Self::integer(32, true, "i32")),
            "i64" => Ok(Self::integer(64, true, "i64")),
            "i128" => Ok(Self::integer(128, true, "i128")),
            "usize" | "isize" => {
                let width = pointer_width.filter(|w| matches!(*w, 16 | 32 | 64)).ok_or_else(
                    || {
                        RustFrontendError::Contract(format!(
                            "`{name}` requires a compiler-selected target pointer width (16/32/64)"
                        ))
                    },
                )?;
                Ok(Self::integer(width, name == "isize", name))
            }
            _ => Err(RustFrontendError::Contract(format!(
                "unsupported Rust contract type name `{name}`"
            ))),
        }
    }

    /// Convert from `SharedType`.
    pub fn from_shared_type(ty: &SharedType) -> Result<Self, RustFrontendError> {
        match ty {
            SharedType::Bool { bits: 1, signed: false } => Ok(Self::Bool),
            SharedType::Integer {
                bits,
                signed,
                source_type,
            } => {
                if !matches!(*bits, 8 | 16 | 32 | 64 | 128) {
                    return Err(RustFrontendError::Contract(format!(
                        "unsupported integer bit width {bits}"
                    )));
                }
                let st = source_type
                    .clone()
                    .unwrap_or_else(|| format!("{}{bits}", if *signed { "i" } else { "u" }));
                Ok(Self::Integer {
                    bits: *bits,
                    signed: *signed,
                    source_type: st,
                })
            }
            SharedType::MathematicalInteger => Ok(Self::MathematicalInteger),
            SharedType::Unit { .. } | SharedType::Void { .. } => Ok(Self::Unit),
            other => Err(RustFrontendError::Contract(format!(
                "unsupported MIR type in scalar contract: {other:?}"
            ))),
        }
    }

    /// Convert from raw rustc MIR JSON type descriptor.
    pub fn from_mir_type(raw: &Value, pointer_width: Option<u16>) -> Result<Self, RustFrontendError> {
        let kind = raw
            .get("kind")
            .and_then(Value::as_str)
            .ok_or_else(|| RustFrontendError::Contract("MIR type missing `kind`".into()))?;
        match kind {
            "bool" => Ok(Self::Bool),
            "integer" => {
                let bits = raw
                    .get("bits")
                    .and_then(Value::as_u64)
                    .and_then(|b| u16::try_from(b).ok())
                    .ok_or_else(|| {
                        RustFrontendError::Contract("MIR integer type missing valid `bits`".into())
                    })?;
                let signed = raw.get("signed").and_then(Value::as_bool).ok_or_else(|| {
                    RustFrontendError::Contract("MIR integer type missing `signed`".into())
                })?;
                if !matches!(bits, 8 | 16 | 32 | 64 | 128) {
                    return Err(RustFrontendError::Contract(format!(
                        "unsupported MIR integer bit width {bits}"
                    )));
                }
                let source_type = raw
                    .get("source_type")
                    .and_then(Value::as_str)
                    .map(ToString::to_string)
                    .unwrap_or_else(|| format!("{}{bits}", if signed { "i" } else { "u" }));
                if matches!(source_type.as_str(), "usize" | "isize") {
                    if let Some(pw) = pointer_width {
                        if bits != pw {
                            return Err(RustFrontendError::Contract(format!(
                                "MIR type `{source_type}` bits ({bits}) disagrees with target pointer width ({pw})"
                            )));
                        }
                    }
                }
                Ok(Self::Integer {
                    bits,
                    signed,
                    source_type,
                })
            }
            "unit" => Ok(Self::Unit),
            "mathematical-integer" => Ok(Self::MathematicalInteger),
            _ => Err(RustFrontendError::Contract(format!(
                "unsupported MIR type kind `{kind}` in contract environment"
            ))),
        }
    }

    pub fn is_numeric(&self) -> bool {
        matches!(self, Self::Integer { .. } | Self::MathematicalInteger)
    }

    pub fn is_float(&self) -> bool {
        matches!(self, Self::Float { .. })
    }

    pub fn is_machine_integer(&self) -> bool {
        matches!(self, Self::Integer { .. })
    }

    pub fn same_type(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bool, Self::Bool) => true,
            (Self::Duration, Self::Duration) => true,
            (Self::MathematicalInteger, Self::MathematicalInteger) => true,
            (Self::Unit, Self::Unit) => true,
            (
                Self::Float { bits: b1, .. },
                Self::Float { bits: b2, .. },
            ) => b1 == b2,
            (
                Self::Integer {
                    bits: b1,
                    signed: s1,
                    ..
                },
                Self::Integer {
                    bits: b2,
                    signed: s2,
                    ..
                },
            ) => b1 == b2 && s1 == s2,
            (Self::Tuple { elements: e1 }, Self::Tuple { elements: e2 }) => {
                e1.len() == e2.len() && e1.iter().zip(e2).all(|(a, b)| a.same_type(b))
            }
            (
                Self::Struct {
                    name: n1,
                    fields: f1,
                },
                Self::Struct {
                    name: n2,
                    fields: f2,
                },
            ) => {
                n1 == n2
                    && f1.len() == f2.len()
                    && f1
                        .iter()
                        .zip(f2)
                        .all(|((k1, v1), (k2, v2))| k1 == k2 && v1.same_type(v2))
            }
            (
                Self::Array {
                    element: e1,
                    len: l1,
                },
                Self::Array {
                    element: e2,
                    len: l2,
                },
            ) => l1 == l2 && e1.same_type(e2),
            _ => false,
        }
    }
}

/// Compiler-resolved symbol environment for contract type checking.
#[derive(Debug, Clone, Default)]
pub struct ContractTypeEnv {
    pub symbols: BTreeMap<String, ContractType>,
    pub result_type: Option<ContractType>,
    pub pointer_width: Option<u16>,
    pub default_domain: ContractDomain,
}

impl ContractTypeEnv {
    pub fn new(pointer_width: Option<u16>) -> Self {
        Self {
            symbols: BTreeMap::new(),
            result_type: None,
            pointer_width,
            default_domain: ContractDomain::Mathematical,
        }
    }

    pub fn with_domain(mut self, domain: ContractDomain) -> Self {
        self.default_domain = domain;
        self
    }

    pub fn insert_symbol(&mut self, name: impl Into<String>, ty: ContractType) {
        self.symbols.insert(name.into(), ty);
    }

    pub fn set_result_type(&mut self, ty: ContractType) {
        if ty != ContractType::Unit {
            self.result_type = Some(ty);
        }
    }

    /// Build a strict type environment from `SharedParameter`s and return `SharedType`.
    pub fn from_shared_signature(
        params: &[SharedParameter],
        return_type: &SharedType,
        pointer_width: Option<u16>,
    ) -> Result<Self, RustFrontendError> {
        let mut env = Self::new(pointer_width);
        for p in params {
            if !p.name.is_empty() {
                let ty = ContractType::from_shared_type(&p.ty)?;
                env.insert_symbol(p.name.clone(), ty);
            }
        }
        let ret = ContractType::from_shared_type(return_type)?;
        env.set_result_type(ret);
        Ok(env)
    }

    /// Build a strict type environment from MIR JSON parameters and return type.
    pub fn from_mir_signature(
        params: &[(String, Value)],
        return_type: &Value,
        pointer_width: Option<u16>,
    ) -> Result<Self, RustFrontendError> {
        let mut env = Self::new(pointer_width);
        for (name, raw_ty) in params {
            if !name.is_empty() {
                let ty = ContractType::from_mir_type(raw_ty, pointer_width)?;
                env.insert_symbol(name.clone(), ty);
            }
        }
        let ret = ContractType::from_mir_type(return_type, pointer_width)?;
        env.set_result_type(ret);
        Ok(env)
    }
}

/// Unary operators in typed contract expressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ContractUnaryOp {
    Not,
    Neg,
    BitNot,
    Plus,
}

/// Binary operators in typed contract expressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ContractBinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    CheckedAdd,
    CheckedSub,
    CheckedMul,
    SaturatingAdd,
    SaturatingSub,
    SaturatingMul,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

/// Kind of explicit type conversion inside a contract expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ContractCastKind {
    As,
    CastUnsigned,
    CastSigned,
    ToMath,
    ToMachine,
}

/// Fully typed Rust contract expression AST.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum ContractExpr {
    BoolLit {
        value: bool,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    IntLit {
        value: IntLiteralValue,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    FloatLit {
        raw: String,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    MethodCall {
        receiver: Box<ContractExpr>,
        method: String,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    Symbol {
        name: String,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    FieldAccess {
        base: Box<ContractExpr>,
        field: String,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    IndexAccess {
        base: Box<ContractExpr>,
        index: u64,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    Unary {
        operator: ContractUnaryOp,
        operand: Box<ContractExpr>,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    Binary {
        operator: ContractBinaryOp,
        left: Box<ContractExpr>,
        right: Box<ContractExpr>,
        domain: ContractDomain,
        overflow: OverflowMode,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    Cast {
        kind: ContractCastKind,
        expr: Box<ContractExpr>,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    Fits {
        target_type: ContractType,
        expr: Box<ContractExpr>,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    Old {
        expr: Box<ContractExpr>,
        #[serde(rename = "type")]
        ty: ContractType,
    },
    Conditional {
        condition: Box<ContractExpr>,
        then_branch: Box<ContractExpr>,
        else_branch: Box<ContractExpr>,
        #[serde(rename = "type")]
        ty: ContractType,
    },
}

impl ContractExpr {
    pub fn ty(&self) -> &ContractType {
        match self {
            Self::BoolLit { ty, .. }
            | Self::IntLit { ty, .. }
            | Self::FloatLit { ty, .. }
            | Self::MethodCall { ty, .. }
            | Self::Symbol { ty, .. }
            | Self::FieldAccess { ty, .. }
            | Self::IndexAccess { ty, .. }
            | Self::Unary { ty, .. }
            | Self::Binary { ty, .. }
            | Self::Cast { ty, .. }
            | Self::Fits { ty, .. }
            | Self::Old { ty, .. }
            | Self::Conditional { ty, .. } => ty,
        }
    }
}

/// Decoded raw `cpp-contracts:v1:...` metadata with its canonical SHA-256 digest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DecodedContractMetadata {
    pub metadata: ContractMetadata,
    pub raw_metadata: String,
    pub metadata_sha256: String,
}

/// Fully type-checked Rust behavioral contract bound to compiler types.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedRustContract {
    pub annotation_status: AnnotationStatus,
    pub proof_status: ProofStatus,
    pub requires: Vec<ContractExpr>,
    pub ensures: Vec<ContractExpr>,
    pub modifies: Vec<String>,
    pub ordering: Option<String>,
    pub contract_fingerprint: String,
    pub metadata_version: u32,
}

/// Decode and validate versioned `cpp-contracts:v1:...` doc attributes on a Rust function.
pub fn decode_contract_metadata(
    doc_strings: &[String],
) -> Result<Option<DecodedContractMetadata>, RustFrontendError> {
    let contract_docs: Vec<&String> = doc_strings
        .iter()
        .filter(|s| s.starts_with(GENERIC_PREFIX))
        .collect();
    if contract_docs.is_empty() {
        return Ok(None);
    }
    if contract_docs.len() > 1 {
        return Err(RustFrontendError::Contract(
            "duplicate cpp-contracts metadata attributes on the same function".into(),
        ));
    }
    let raw = contract_docs[0];
    let Some(encoded) = raw.strip_prefix(METADATA_PREFIX) else {
        let version_part = raw
            .strip_prefix(GENERIC_PREFIX)
            .unwrap_or("")
            .split(':')
            .next()
            .unwrap_or("");
        return Err(RustFrontendError::Contract(format!(
            "unsupported Rust contract metadata version {version_part:?}; expected \"v1\""
        )));
    };
    let bytes = STANDARD.decode(encoded.as_bytes()).map_err(|e| {
        RustFrontendError::Contract(format!("malformed base64 in Rust contract metadata: {e}"))
    })?;
    let text = String::from_utf8(bytes).map_err(|e| {
        RustFrontendError::Contract(format!("non-UTF-8 Rust contract metadata payload: {e}"))
    })?;
    let metadata: ContractMetadata = serde_json::from_str(&text).map_err(|e| {
        RustFrontendError::Contract(format!("malformed JSON in Rust contract metadata: {e}"))
    })?;

    if metadata.schema_version != SUPPORTED_METADATA_SCHEMA {
        return Err(RustFrontendError::Contract(format!(
            "unsupported contract metadata schema_version {}; expected {SUPPORTED_METADATA_SCHEMA}",
            metadata.schema_version
        )));
    }
    if metadata.macro_version.trim().is_empty() {
        return Err(RustFrontendError::Contract(
            "Rust contract metadata missing macro_version".into(),
        ));
    }
    if metadata.requires.is_empty() && metadata.ensures.is_empty() && metadata.exits.is_none() {
        return Err(RustFrontendError::Contract(
            "Rust contract metadata must include at least one requires, ensures, or exits clause"
                .into(),
        ));
    }
    if let Some(ref exits_mode) = metadata.exits {
        if exits_mode != "unwind" {
            return Err(RustFrontendError::Contract(format!(
                "invalid exits mode {exits_mode:?}; expected \"unwind\""
            )));
        }
    }
    if metadata
        .requires
        .iter()
        .chain(&metadata.ensures)
        .any(|c| c.trim().is_empty())
    {
        return Err(RustFrontendError::Contract(
            "requires/ensures clauses must be non-empty strings".into(),
        ));
    }
    if let Some(ref ordering) = metadata.ordering {
        if !matches!(
            ordering.as_str(),
            "Relaxed" | "Release" | "Acquire" | "AcqRel" | "SeqCst"
        ) {
            return Err(RustFrontendError::Contract(format!(
                "invalid atomic ordering {ordering:?}"
            )));
        }
    }
    if let Some(ref ub) = metadata.unsafe_boundary {
        if ub.id.trim().is_empty() || ub.safety.trim().is_empty() {
            return Err(RustFrontendError::Contract(
                "unsafe_boundary requires non-empty id and safety justification".into(),
            ));
        }
    }
    for ex in &metadata.excluded_derives {
        if ex.trait_name.trim().is_empty()
            || ex.reason.trim().is_empty()
            || ex.fix.trim().is_empty()
        {
            return Err(RustFrontendError::Contract(
                "excluded_derives requires non-empty trait_name, reason, and fix".into(),
            ));
        }
    }
    let mut mod_set = BTreeSet::new();
    for m in &metadata.modifies {
        if m.trim().is_empty() || !mod_set.insert(m.as_str()) {
            return Err(RustFrontendError::Contract(
                "modifies requires distinct non-empty parameter names".into(),
            ));
        }
    }
    let metadata_sha256 = canonical_json_sha256(raw)?;
    Ok(Some(DecodedContractMetadata {
        metadata,
        raw_metadata: raw.clone(),
        metadata_sha256,
    }))
}

// ============================================================================
// Lexer
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Num(String),
    Float(String),
    Ident(String),
    Op(String),
    Eof,
}

fn tokenize(input: &str) -> Result<Vec<Token>, RustFrontendError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut tokens = Vec::new();

    while i < len {
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            break;
        }

        let b = bytes[i];
        // Number literal (decimal, 0x..., 0b..., 0o..., with optional suffix)
        if b.is_ascii_digit() {
            let start = i;
            if b == b'0' && i + 1 < len && matches!(bytes[i + 1], b'x' | b'X' | b'b' | b'B' | b'o' | b'O') {
                let prefix = bytes[i + 1];
                i += 2;
                let digits_start = i;
                while i < len {
                    let c = bytes[i];
                    let valid = match prefix {
                        b'x' | b'X' => c.is_ascii_hexdigit() || c == b'_',
                        b'b' | b'B' => matches!(c, b'0' | b'1' | b'_'),
                        b'o' | b'O' => (b'0'..=b'7').contains(&c) || c == b'_',
                        _ => false,
                    };
                    if valid {
                        i += 1;
                    } else {
                        break;
                    }
                }
                if i == digits_start {
                    return Err(RustFrontendError::Contract(format!(
                        "empty radix integer literal at column {}",
                        start + 1
                    )));
                }
            } else {
                while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
                // Check for floating-point literal (e.g. `0.0`, `1.5f64`, `1e-3`)
                let is_float_dot = i + 1 < len && bytes[i] == b'.' && bytes[i + 1].is_ascii_digit();
                let is_float_exp = i < len && matches!(bytes[i], b'e' | b'E');
                let is_float_suf =
                    i + 3 <= len && (&input[i..i + 3] == "f32" || &input[i..i + 3] == "f64");
                if is_float_dot || is_float_exp || is_float_suf {
                    if is_float_dot {
                        i += 1;
                        while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                            i += 1;
                        }
                    }
                    if i < len && matches!(bytes[i], b'e' | b'E') {
                        i += 1;
                        if i < len && matches!(bytes[i], b'+' | b'-') {
                            i += 1;
                        }
                        while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                            i += 1;
                        }
                    }
                    if i < len && bytes[i] == b'f' {
                        while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                            i += 1;
                        }
                    }
                    tokens.push(Token::Float(input[start..i].to_string()));
                    continue;
                }
            }
            // Optional integer type suffix (starts with 'u' or 'i')
            if i < len && matches!(bytes[i], b'u' | b'i') {
                while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            }
            tokens.push(Token::Num(input[start..i].to_string()));
            continue;
        }

        // Identifier
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push(Token::Ident(input[start..i].to_string()));
            continue;
        }

        // Multi-char operators
        let rem = &input[i..];
        let matched = if rem.starts_with("==>") {
            Some("==>")
        } else if let Some(two) = rem.get(..2) {
            match two {
                "&&" | "||" | "==" | "!=" | "<=" | ">=" | "<<" | ">>" => Some(two),
                _ => None,
            }
        } else {
            None
        };
        if let Some(op) = matched {
            tokens.push(Token::Op(op.to_string()));
            i += op.len();
            continue;
        }

        // Single-char operators & punctuation
        let ch = input[i..].chars().next().unwrap();
        if matches!(
            ch,
            '(' | ')' | '[' | ']' | '{' | '}' | '.' | ',' | '+' | '-' | '*' | '/' | '%' | '&'
                | '|' | '^' | '!' | '~' | '<' | '>'
        ) {
            tokens.push(Token::Op(ch.to_string()));
            i += ch.len_utf8();
            continue;
        }

        return Err(RustFrontendError::Contract(format!(
            "invalid contract expression token at column {}: {:?}",
            i + 1,
            &input[i..]
        )));
    }

    tokens.push(Token::Eof);
    Ok(tokens)
}

fn parse_int_literal(
    token: &str,
    pointer_width: Option<u16>,
) -> Result<(IntLiteralValue, ContractType), RustFrontendError> {
    const SUFFIXES: &[&str] = &[
        "u128", "i128", "usize", "isize", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8",
    ];
    let mut matched_suffix: Option<&str> = None;
    for &suf in SUFFIXES {
        if token.ends_with(suf) && token.len() > suf.len() {
            // Ensure suffix does not eat hex digits when token is 0x... and suffix starts with hex?
            // 'u' and 'i' are NOT hex digits, so splitting on them is always unambiguous!
            matched_suffix = Some(suf);
            break;
        }
    }

    let body_raw = match matched_suffix {
        Some(suf) => &token[..token.len() - suf.len()],
        None => token,
    };
    let body: String = body_raw.chars().filter(|&c| c != '_').collect();
    let (radix, digits) = if let Some(d) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X"))
    {
        (16, d)
    } else if let Some(d) = body.strip_prefix("0b").or_else(|| body.strip_prefix("0B")) {
        (2, d)
    } else if let Some(d) = body.strip_prefix("0o").or_else(|| body.strip_prefix("0O")) {
        (8, d)
    } else {
        (10, body.as_str())
    };
    if digits.is_empty() {
        return Err(RustFrontendError::Contract(format!(
            "invalid integer literal `{token}`"
        )));
    }
    let val = u128::from_str_radix(digits, radix).map_err(|_| {
        RustFrontendError::Contract(format!("integer literal `{token}` exceeds u128 range"))
    })?;
    let lit = IntLiteralValue::Unsigned(val);

    if let Some(suf) = matched_suffix {
        let ty = ContractType::from_rust_type_name(suf, pointer_width)?;
        // Note: signed literals like `128i8` are allowed momentarily ONLY if immediately negated
        // (`-128i8`); final validation rejects positive out-of-range literals.
        if let ContractType::Integer { bits, .. } = &ty {
            if *bits < 128 && val >= (1u128 << *bits) {
                return Err(RustFrontendError::Contract(format!(
                    "literal `{token}` exceeds its machine integer width"
                )));
            }
        }
        Ok((lit, ty))
    } else {
        Ok((lit, ContractType::MathematicalInteger))
    }
}

fn infix_precedence(op: &str) -> Option<(u8, bool)> {
    match op {
        "==>" => Some((1, true)),
        "||" => Some((2, false)),
        "&&" => Some((3, false)),
        "==" | "!=" => Some((4, false)),
        "<" | "<=" | ">" | ">=" => Some((5, false)),
        "|" => Some((6, false)),
        "^" => Some((7, false)),
        "&" => Some((8, false)),
        "<<" | ">>" => Some((9, false)),
        "+" | "-" => Some((10, false)),
        "*" | "/" | "%" => Some((11, false)),
        _ => None,
    }
}

struct Parser<'a> {
    tokens: Vec<Token>,
    pos: usize,
    env: &'a ContractTypeEnv,
    phase: ContractPhase,
    domain: ContractDomain,
    in_old: bool,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(tokens: Vec<Token>, env: &'a ContractTypeEnv, phase: ContractPhase) -> Self {
        Self {
            tokens,
            pos: 0,
            env,
            phase,
            domain: env.default_domain,
            in_old: false,
            depth: 0,
        }
    }

    fn peek(&self) -> &Token {
        self.tokens.get(self.pos).unwrap_or(&Token::Eof)
    }

    fn peek_at(&self, offset: usize) -> &Token {
        self.tokens.get(self.pos + offset).unwrap_or(&Token::Eof)
    }

    fn take(&mut self) -> Result<Token, RustFrontendError> {
        let tok = self.peek().clone();
        if tok == Token::Eof {
            return Err(RustFrontendError::Contract(
                "unexpected end of contract expression".into(),
            ));
        }
        self.pos += 1;
        Ok(tok)
    }

    fn expect_op(&mut self, expected: &str) -> Result<(), RustFrontendError> {
        match self.take()? {
            Token::Op(ref s) if s == expected => Ok(()),
            other => Err(RustFrontendError::Contract(format!(
                "expected `{expected}`, got {other:?}"
            ))),
        }
    }

    fn expect_ident(&mut self, expected: Option<&str>) -> Result<String, RustFrontendError> {
        match self.take()? {
            Token::Ident(s) => {
                if let Some(exp) = expected {
                    if s != exp {
                        return Err(RustFrontendError::Contract(format!(
                            "expected `{exp}`, got `{s}`"
                        )));
                    }
                }
                Ok(s)
            }
            other => Err(RustFrontendError::Contract(format!(
                "expected identifier, got {other:?}"
            ))),
        }
    }

    fn enter_recursion(&mut self) -> Result<(), RustFrontendError> {
        self.depth += 1;
        if self.depth > MAX_PARSE_DEPTH {
            return Err(RustFrontendError::Contract(
                "contract expression exceeds maximum nesting depth".into(),
            ));
        }
        Ok(())
    }

    fn leave_recursion(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn to_number(&self, expr: ContractExpr) -> Result<ContractExpr, RustFrontendError> {
        if !expr.ty().is_numeric() {
            return Err(RustFrontendError::Contract(
                "arithmetic/ordering requires integer operands".into(),
            ));
        }
        if self.domain == ContractDomain::Mathematical && expr.ty().is_machine_integer() {
            Ok(ContractExpr::Cast {
                kind: ContractCastKind::ToMath,
                expr: Box::new(expr),
                ty: ContractType::MathematicalInteger,
            })
        } else {
            Ok(expr)
        }
    }

    fn coerce_unsuffixed_literal(
        expr: &mut ContractExpr,
        target: &ContractType,
    ) -> Result<(), RustFrontendError> {
        if let ContractExpr::IntLit { value, ty } = expr {
            if *ty == ContractType::MathematicalInteger {
                if let ContractType::Integer { bits, signed, .. } = target {
                    if !value.fits_integer(*bits, *signed) {
                        return Err(RustFrontendError::Contract(
                            "literal is outside machine integer range".into(),
                        ));
                    }
                    *ty = target.clone();
                }
            }
        }
        Ok(())
    }

    fn machine_pair(
        &self,
        mut left: ContractExpr,
        mut right: ContractExpr,
    ) -> Result<(ContractExpr, ContractExpr), RustFrontendError> {
        if left.ty() == &ContractType::MathematicalInteger && right.ty().is_machine_integer() {
            let tgt = right.ty().clone();
            Self::coerce_unsuffixed_literal(&mut left, &tgt)?;
        } else if right.ty() == &ContractType::MathematicalInteger && left.ty().is_machine_integer()
        {
            let tgt = left.ty().clone();
            Self::coerce_unsuffixed_literal(&mut right, &tgt)?;
        }
        if !left.ty().is_machine_integer() || !right.ty().is_machine_integer() {
            return Err(RustFrontendError::Contract(
                "machine arithmetic/bitwise operation requires machine integer operands".into(),
            ));
        }
        if !left.ty().same_type(right.ty()) {
            return Err(RustFrontendError::Contract(format!(
                "mixed machine integer widths ({:?} vs {:?}) require explicit conversion",
                left.ty(),
                right.ty()
            )));
        }
        Ok((left, right))
    }

    fn validate_literals(expr: &ContractExpr) -> Result<(), RustFrontendError> {
        match expr {
            ContractExpr::IntLit { value, ty } => {
                if let ContractType::Integer { bits, signed, .. } = ty {
                    if !value.fits_integer(*bits, *signed) {
                        return Err(RustFrontendError::Contract(
                            "literal is outside machine integer range".into(),
                        ));
                    }
                }
            }
            ContractExpr::FieldAccess { base, .. } | ContractExpr::IndexAccess { base, .. } => {
                Self::validate_literals(base)?;
            }
            ContractExpr::MethodCall { receiver, .. } => Self::validate_literals(receiver)?,
            ContractExpr::Unary { operand, .. } => Self::validate_literals(operand)?,
            ContractExpr::Binary { left, right, .. } => {
                Self::validate_literals(left)?;
                Self::validate_literals(right)?;
            }
            ContractExpr::Cast { expr, .. }
            | ContractExpr::Fits { expr, .. }
            | ContractExpr::Old { expr, .. } => Self::validate_literals(expr)?,
            ContractExpr::Conditional {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                Self::validate_literals(condition)?;
                Self::validate_literals(then_branch)?;
                Self::validate_literals(else_branch)?;
            }
            ContractExpr::BoolLit { .. }
            | ContractExpr::FloatLit { .. }
            | ContractExpr::Symbol { .. } => {}
        }
        Ok(())
    }

    fn parse(mut self) -> Result<ContractExpr, RustFrontendError> {
        let node = self.parse_expr(0)?;
        if *self.peek() != Token::Eof {
            return Err(RustFrontendError::Contract(format!(
                "unexpected trailing token {:?}",
                self.peek()
            )));
        }
        Self::validate_literals(&node)?;
        Ok(node)
    }

    fn parse_expr(&mut self, min_prec: u8) -> Result<ContractExpr, RustFrontendError> {
        self.enter_recursion()?;
        let res = self.parse_expr_inner(min_prec);
        self.leave_recursion();
        res
    }

    fn parse_expr_inner(&mut self, min_prec: u8) -> Result<ContractExpr, RustFrontendError> {
        let mut left = self.parse_prefix()?;
        loop {
            // `as <type>` has higher precedence (12) than binary arithmetic operators.
            if min_prec <= 12 && matches!(self.peek(), Token::Ident(s) if s == "as") {
                self.take()?;
                let target_name = self.expect_ident(None)?;
                let target_ty =
                    ContractType::from_rust_type_name(&target_name, self.env.pointer_width)?;
                left = self.build_as_cast(left, target_ty)?;
                continue;
            }

            let op = match self.peek() {
                Token::Op(s) => s.clone(),
                _ => break,
            };
            let Some((prec, right_assoc)) = infix_precedence(&op) else {
                break;
            };
            if prec < min_prec {
                break;
            }
            self.take()?;
            let next_min = if right_assoc { prec } else { prec + 1 };
            let right = self.parse_expr(next_min)?;
            left = self.build_binary(&op, left, right)?;
        }
        Ok(left)
    }

    fn build_as_cast(
        &self,
        mut expr: ContractExpr,
        target: ContractType,
    ) -> Result<ContractExpr, RustFrontendError> {
        if target == ContractType::Bool {
            return Err(RustFrontendError::Contract(
                "cannot cast to `bool` using `as`; use explicit comparison".into(),
            ));
        }
        if !target.is_machine_integer() {
            return Err(RustFrontendError::Contract(
                "`as` cast requires a machine integer target type".into(),
            ));
        }
        if expr.ty() == &ContractType::MathematicalInteger {
            Self::coerce_unsuffixed_literal(&mut expr, &target)?;
        }
        if !matches!(
            expr.ty(),
            ContractType::Bool | ContractType::Integer { .. } | ContractType::MathematicalInteger
        ) {
            return Err(RustFrontendError::Contract(format!(
                "cannot cast `{:?}` to `{:?}`",
                expr.ty(),
                target
            )));
        }
        Ok(ContractExpr::Cast {
            kind: ContractCastKind::As,
            expr: Box::new(expr),
            ty: target,
        })
    }

    fn build_binary(
        &self,
        op: &str,
        left: ContractExpr,
        right: ContractExpr,
    ) -> Result<ContractExpr, RustFrontendError> {
        match op {
            "&&" | "||" | "==>" => {
                if left.ty() != &ContractType::Bool || right.ty() != &ContractType::Bool {
                    return Err(RustFrontendError::Contract(format!(
                        "logical operator `{op}` requires boolean operands"
                    )));
                }
                let bin_op = match op {
                    "&&" => ContractBinaryOp::And,
                    "||" => ContractBinaryOp::Or,
                    "==>" => ContractBinaryOp::Implies,
                    _ => unreachable!(),
                };
                Ok(ContractExpr::Binary {
                    operator: bin_op,
                    left: Box::new(left),
                    right: Box::new(right),
                    domain: ContractDomain::Mathematical,
                    overflow: OverflowMode::NotApplicable,
                    ty: ContractType::Bool,
                })
            }
            "<<" | ">>" => {
                let mut rhs = right;
                if let ContractExpr::IntLit { value, ty } = &mut rhs {
                    if *ty == ContractType::MathematicalInteger {
                        let u32_ty = ContractType::integer(32, false, "u32");
                        if !value.fits_integer(32, false) {
                            return Err(RustFrontendError::Contract(
                                "shift count literal must be an unsigned u32".into(),
                            ));
                        }
                        *ty = u32_ty;
                    }
                }
                if !left.ty().is_machine_integer() {
                    return Err(RustFrontendError::Contract(
                        "shift left operand must be a machine integer".into(),
                    ));
                }
                match rhs.ty() {
                    ContractType::Integer { signed: false, .. } => {}
                    _ => {
                        return Err(RustFrontendError::Contract(
                            "shift requires an integer and an unsigned count".into(),
                        ));
                    }
                }
                let ty = left.ty().clone();
                Ok(ContractExpr::Binary {
                    operator: if op == "<<" {
                        ContractBinaryOp::Shl
                    } else {
                        ContractBinaryOp::Shr
                    },
                    left: Box::new(left),
                    right: Box::new(rhs),
                    domain: ContractDomain::Machine,
                    overflow: OverflowMode::MaskedShift,
                    ty,
                })
            }
            "&" | "|" | "^" => {
                let (l, r) = self.machine_pair(left, right)?;
                let ty = l.ty().clone();
                let bin_op = match op {
                    "&" => ContractBinaryOp::BitAnd,
                    "|" => ContractBinaryOp::BitOr,
                    "^" => ContractBinaryOp::BitXor,
                    _ => unreachable!(),
                };
                Ok(ContractExpr::Binary {
                    operator: bin_op,
                    left: Box::new(l),
                    right: Box::new(r),
                    domain: ContractDomain::Machine,
                    overflow: OverflowMode::NotApplicable,
                    ty,
                })
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                if left.ty().is_float() || right.ty().is_float() {
                    let mut l = left;
                    let mut r = right;
                    if let ContractExpr::FloatLit { ty, .. } = &mut l {
                        if r.ty().is_float() {
                            *ty = r.ty().clone();
                        }
                    }
                    if let ContractExpr::FloatLit { ty, .. } = &mut r {
                        if l.ty().is_float() {
                            *ty = l.ty().clone();
                        }
                    }
                    if !l.ty().same_type(r.ty()) {
                        return Err(RustFrontendError::Contract(format!(
                            "float comparison `{op}` has incompatible types ({:?} vs {:?})",
                            l.ty(),
                            r.ty()
                        )));
                    }
                    let bin_op = match op {
                        "==" => ContractBinaryOp::Eq,
                        "!=" => ContractBinaryOp::Ne,
                        "<" => ContractBinaryOp::Lt,
                        "<=" => ContractBinaryOp::Le,
                        ">" => ContractBinaryOp::Gt,
                        ">=" => ContractBinaryOp::Ge,
                        _ => unreachable!(),
                    };
                    return Ok(ContractExpr::Binary {
                        operator: bin_op,
                        left: Box::new(l),
                        right: Box::new(r),
                        domain: self.domain,
                        overflow: OverflowMode::NotApplicable,
                        ty: ContractType::Bool,
                    });
                }
                let (l, r) = if left.ty().is_numeric() || right.ty().is_numeric() {
                    if self.domain == ContractDomain::Machine {
                        self.machine_pair(left, right)?
                    } else {
                        (self.to_number(left)?, self.to_number(right)?)
                    }
                } else {
                    (left, right)
                };
                if !l.ty().same_type(r.ty()) {
                    return Err(RustFrontendError::Contract(format!(
                        "comparison `{op}` has incompatible types ({:?} vs {:?})",
                        l.ty(),
                        r.ty()
                    )));
                }
                if !matches!(op, "==" | "!=") && !l.ty().is_numeric() {
                    return Err(RustFrontendError::Contract(format!(
                        "ordering `{op}` requires integer operands"
                    )));
                }
                let bin_op = match op {
                    "==" => ContractBinaryOp::Eq,
                    "!=" => ContractBinaryOp::Ne,
                    "<" => ContractBinaryOp::Lt,
                    "<=" => ContractBinaryOp::Le,
                    ">" => ContractBinaryOp::Gt,
                    ">=" => ContractBinaryOp::Ge,
                    _ => unreachable!(),
                };
                Ok(ContractExpr::Binary {
                    operator: bin_op,
                    left: Box::new(l),
                    right: Box::new(r),
                    domain: self.domain,
                    overflow: OverflowMode::NotApplicable,
                    ty: ContractType::Bool,
                })
            }
            "+" | "-" | "*" | "/" | "%" => {
                if matches!(op, "/" | "%") {
                    if let ContractExpr::IntLit { value, .. } = &right {
                        if value.is_zero() {
                            return Err(RustFrontendError::Contract(
                                "division or remainder by literal zero in contract expression"
                                    .into(),
                            ));
                        }
                    }
                }
                let bin_op = match op {
                    "+" => ContractBinaryOp::Add,
                    "-" => ContractBinaryOp::Sub,
                    "*" => ContractBinaryOp::Mul,
                    "/" => ContractBinaryOp::Div,
                    "%" => ContractBinaryOp::Rem,
                    _ => unreachable!(),
                };
                if self.domain == ContractDomain::Machine {
                    let (l, r) = self.machine_pair(left, right)?;
                    let ty = l.ty().clone();
                    let signed = matches!(ty, ContractType::Integer { signed: true, .. });
                    let overflow = if matches!(op, "/" | "%") {
                        OverflowMode::PanicOnOverflow
                    } else if signed {
                        OverflowMode::Undefined
                    } else {
                        OverflowMode::Modulo2Bits
                    };
                    Ok(ContractExpr::Binary {
                        operator: bin_op,
                        left: Box::new(l),
                        right: Box::new(r),
                        domain: ContractDomain::Machine,
                        overflow,
                        ty,
                    })
                } else {
                    let l = self.to_number(left)?;
                    let r = self.to_number(right)?;
                    if !l.ty().same_type(r.ty()) {
                        return Err(RustFrontendError::Contract(
                            "mixed arithmetic domains require math() or machine()".into(),
                        ));
                    }
                    Ok(ContractExpr::Binary {
                        operator: bin_op,
                        left: Box::new(l),
                        right: Box::new(r),
                        domain: ContractDomain::Mathematical,
                        overflow: OverflowMode::NotApplicable,
                        ty: ContractType::MathematicalInteger,
                    })
                }
            }
            _ => Err(RustFrontendError::Contract(format!(
                "unsupported binary operator `{op}`"
            ))),
        }
    }

    fn parse_prefix(&mut self) -> Result<ContractExpr, RustFrontendError> {
        let mut node = match self.peek().clone() {
            Token::Op(op) if matches!(op.as_str(), "!" | "-" | "+" | "~") => {
                self.take()?;
                let operand = self.parse_prefix()?;
                match op.as_str() {
                    "!" => {
                        if operand.ty() != &ContractType::Bool {
                            return Err(RustFrontendError::Contract(
                                "logical `!` requires a boolean operand".into(),
                            ));
                        }
                        ContractExpr::Unary {
                            operator: ContractUnaryOp::Not,
                            operand: Box::new(operand),
                            ty: ContractType::Bool,
                        }
                    }
                    "~" => {
                        if !operand.ty().is_machine_integer() {
                            return Err(RustFrontendError::Contract(
                                "bitwise `~` requires a machine integer operand".into(),
                            ));
                        }
                        let ty = operand.ty().clone();
                        ContractExpr::Unary {
                            operator: ContractUnaryOp::BitNot,
                            operand: Box::new(operand),
                            ty,
                        }
                    }
                    "+" => self.to_number(operand)?,
                    "-" => match operand {
                        ContractExpr::IntLit { value, ty } if ty.is_numeric() => {
                            let neg = value.negated()?;
                            if let ContractType::Integer { signed: false, .. } = ty {
                                return Err(RustFrontendError::Contract(
                                    "cannot negate unsigned integer literal".into(),
                                ));
                            }
                            ContractExpr::IntLit { value: neg, ty }
                        }
                        other => match other.ty() {
                            ContractType::MathematicalInteger => ContractExpr::Unary {
                                operator: ContractUnaryOp::Neg,
                                operand: Box::new(other),
                                ty: ContractType::MathematicalInteger,
                            },
                            ContractType::Integer { signed: true, .. } => {
                                let ty = if self.domain == ContractDomain::Mathematical {
                                    ContractType::MathematicalInteger
                                } else {
                                    other.ty().clone()
                                };
                                let inner = if self.domain == ContractDomain::Mathematical {
                                    self.to_number(other)?
                                } else {
                                    other
                                };
                                ContractExpr::Unary {
                                    operator: ContractUnaryOp::Neg,
                                    operand: Box::new(inner),
                                    ty,
                                }
                            }
                            _ => {
                                return Err(RustFrontendError::Contract(
                                    "unary negation requires a signed or mathematical integer"
                                        .into(),
                                ));
                            }
                        },
                    },
                    _ => unreachable!(),
                }
            }
            Token::Op(op) if op == "(" => {
                self.take()?;
                let inner = self.parse_expr(0)?;
                self.expect_op(")")?;
                inner
            }
            Token::Num(raw) => {
                self.take()?;
                let (value, ty) = parse_int_literal(&raw, self.env.pointer_width)?;
                ContractExpr::IntLit { value, ty }
            }
            Token::Float(raw) => {
                self.take()?;
                let ty = if raw.ends_with("f32") {
                    ContractType::float(32, "f32")
                } else {
                    ContractType::float(64, "f64")
                };
                let stripped = raw
                    .strip_suffix("f64")
                    .or_else(|| raw.strip_suffix("f32"))
                    .unwrap_or(&raw)
                    .replace('_', "");
                if !stripped.parse::<f64>().is_ok_and(|v| v.is_finite()) {
                    return Err(RustFrontendError::Contract(format!(
                        "invalid float literal `{raw}`"
                    )));
                }
                ContractExpr::FloatLit { raw, ty }
            }
            Token::Ident(ref s) if s == "true" || s == "false" => {
                let val = s == "true";
                self.take()?;
                ContractExpr::BoolLit {
                    value: val,
                    ty: ContractType::Bool,
                }
            }
            Token::Ident(ref s) if s == "if" => {
                self.take()?;
                let cond = self.parse_expr(0)?;
                if cond.ty() != &ContractType::Bool {
                    return Err(RustFrontendError::Contract(
                        "`if` condition in contract must have boolean type".into(),
                    ));
                }
                self.expect_op("{")?;
                let mut then_branch = self.parse_expr(0)?;
                self.expect_op("}")?;
                self.expect_ident(Some("else"))?;
                self.expect_op("{")?;
                let mut else_branch = self.parse_expr(0)?;
                self.expect_op("}")?;

                if then_branch.ty().is_numeric() || else_branch.ty().is_numeric() {
                    if self.domain == ContractDomain::Machine {
                        let pair = self.machine_pair(then_branch, else_branch)?;
                        then_branch = pair.0;
                        else_branch = pair.1;
                    } else {
                        then_branch = self.to_number(then_branch)?;
                        else_branch = self.to_number(else_branch)?;
                    }
                }
                if !then_branch.ty().same_type(else_branch.ty()) {
                    return Err(RustFrontendError::Contract(
                        "`if` branches in contract have incompatible types".into(),
                    ));
                }
                let ty = then_branch.ty().clone();
                ContractExpr::Conditional {
                    condition: Box::new(cond),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                    ty,
                }
            }
            Token::Ident(name) => {
                self.take()?;
                if matches!(self.peek(), Token::Op(op) if op == "(") {
                    self.parse_special_call(&name)?
                } else {
                    self.resolve_symbol_or_flattened_projection(name)?
                }
            }
            other => {
                return Err(RustFrontendError::Contract(format!(
                    "unexpected token {other:?} in contract expression"
                )));
            }
        };

        // Postfix chain: field/tuple projections, index projections, and method calls.
        loop {
            match self.peek() {
                Token::Op(op) if op == "[" => {
                    self.take()?;
                    let idx_tok = match self.take()? {
                        Token::Num(n) => n,
                        other => {
                            return Err(RustFrontendError::Contract(format!(
                                "expected integer index inside `[...]`, got {other:?}"
                            )));
                        }
                    };
                    self.expect_op("]")?;
                    let index: u64 = idx_tok.replace('_', "").parse().map_err(|_| {
                        RustFrontendError::Contract(format!(
                            "invalid array/slice projection index `{idx_tok}`"
                        ))
                    })?;
                    let elem_ty = match node.ty() {
                        ContractType::Array { element, len } => {
                            if let Some(bound) = *len {
                                if index >= bound {
                                    return Err(RustFrontendError::Contract(format!(
                                        "index {index} out of bounds for array of length {bound}"
                                    )));
                                }
                            }
                            (**element).clone()
                        }
                        other => {
                            return Err(RustFrontendError::Contract(format!(
                                "cannot index into non-array type `{other:?}`"
                            )));
                        }
                    };
                    node = ContractExpr::IndexAccess {
                        base: Box::new(node),
                        index,
                        ty: elem_ty,
                    };
                }
                Token::Op(op) if op == "." => {
                    self.take()?;
                    match self.peek().clone() {
                        Token::Num(tuple_idx) => {
                            self.take()?;
                            let idx: usize = tuple_idx.parse().map_err(|_| {
                                RustFrontendError::Contract(format!(
                                    "invalid tuple field index `.{tuple_idx}`"
                                ))
                            })?;
                            let field_ty = match node.ty() {
                                ContractType::Tuple { elements } => {
                                    elements.get(idx).cloned().ok_or_else(|| {
                                        RustFrontendError::Contract(format!(
                                            "tuple index `.{idx}` out of bounds (len = {})",
                                            elements.len()
                                        ))
                                    })?
                                }
                                other => {
                                    return Err(RustFrontendError::Contract(format!(
                                        "tuple index `.{idx}` requires tuple type, got `{other:?}`"
                                    )));
                                }
                            };
                            node = ContractExpr::FieldAccess {
                                base: Box::new(node),
                                field: tuple_idx,
                                ty: field_ty,
                            };
                        }
                        Token::Ident(member) => {
                            self.take()?;
                            if matches!(self.peek(), Token::Op(op) if op == "(") {
                                node = self.parse_method_call(node, &member)?;
                            } else {
                                let field_ty = match node.ty() {
                                    ContractType::Struct { name, fields } => {
                                        fields.get(&member).cloned().ok_or_else(|| {
                                            RustFrontendError::Contract(format!(
                                                "unknown field `{member}` on struct `{name}`"
                                            ))
                                        })?
                                    }
                                    other => {
                                        return Err(RustFrontendError::Contract(format!(
                                            "field projection `.{member}` requires struct type, got `{other:?}`"
                                        )));
                                    }
                                };
                                node = ContractExpr::FieldAccess {
                                    base: Box::new(node),
                                    field: member,
                                    ty: field_ty,
                                };
                            }
                        }
                        other => {
                            return Err(RustFrontendError::Contract(format!(
                                "expected field name, tuple index, or method after `.`, got {other:?}"
                            )));
                        }
                    }
                }
                _ => break,
            }
        }

        Ok(node)
    }

    fn resolve_symbol_or_flattened_projection(
        &mut self,
        base_name: String,
    ) -> Result<ContractExpr, RustFrontendError> {
        if base_name == "result" {
            if self.phase != ContractPhase::Ensures || self.in_old {
                return Err(RustFrontendError::Contract(
                    "`result` exists only in ensures outside old()".into(),
                ));
            }
            let is_field_projection = matches!(self.peek(), Token::Op(op) if op == ".")
                && !matches!(self.peek_at(2), Token::Op(op) if op == "(")
                && self.env.result_type.is_none();
            if !is_field_projection {
                let Some(ref ret_ty) = self.env.result_type else {
                    return Err(RustFrontendError::Contract(
                        "`result` is unavailable for unit-returning function".into(),
                    ));
                };
                return Ok(ContractExpr::Symbol {
                    name: base_name,
                    ty: ret_ty.clone(),
                });
            }
            // Fall through to flattened projection lookup for `result.tag`, `result.Some`, etc.
        }

        // First check if a flattened MIR projection symbol (like `s.len`, `buf[0]`, `p.0`)
        // exists directly in `env.symbols` before falling back to structured base lookup.
        let mut candidate = base_name.clone();
        let saved_pos = self.pos;
        let mut matched_flattened: Option<(String, usize, ContractType)> = None;
        if let Some(ty) = self.env.symbols.get(&candidate) {
            matched_flattened = Some((candidate.clone(), self.pos, ty.clone()));
        }
        loop {
            match self.peek().clone() {
                Token::Op(ref op) if op == "[" => {
                    if let (Token::Num(idx), Token::Op(close)) =
                        (self.peek_at(1).clone(), self.peek_at(2).clone())
                    {
                        if close == "]" {
                            self.pos += 3;
                            candidate.push('[');
                            candidate.push_str(&idx);
                            candidate.push(']');
                            if let Some(ty) = self.env.symbols.get(&candidate) {
                                matched_flattened = Some((candidate.clone(), self.pos, ty.clone()));
                            }
                            continue;
                        }
                    }
                    break;
                }
                Token::Op(ref op) if op == "." => {
                    match self.peek_at(1).clone() {
                        Token::Ident(field)
                            if !matches!(self.peek_at(2), Token::Op(o) if o == "(") =>
                        {
                            self.pos += 2;
                            candidate.push('.');
                            candidate.push_str(&field);
                            if let Some(ty) = self.env.symbols.get(&candidate) {
                                matched_flattened = Some((candidate.clone(), self.pos, ty.clone()));
                            }
                            continue;
                        }
                        Token::Num(idx) => {
                            self.pos += 2;
                            candidate.push('.');
                            candidate.push_str(&idx);
                            if let Some(ty) = self.env.symbols.get(&candidate) {
                                matched_flattened = Some((candidate.clone(), self.pos, ty.clone()));
                            }
                            continue;
                        }
                        _ => break,
                    }
                }
                _ => break,
            }
        }

        if let Some((sym_name, end_pos, ty)) = matched_flattened {
            self.pos = end_pos;
            return Ok(ContractExpr::Symbol { name: sym_name, ty });
        }

        self.pos = saved_pos;
        Err(RustFrontendError::Contract(format!(
            "unknown symbol `{base_name}` in Rust contract clause"
        )))
    }

    fn parse_method_call(
        &mut self,
        receiver: ContractExpr,
        method: &str,
    ) -> Result<ContractExpr, RustFrontendError> {
        self.expect_op("(")?;
        match method {
            "cast_unsigned" => {
                self.expect_op(")")?;
                let ContractType::Integer {
                    bits,
                    signed: true,
                    source_type,
                } = receiver.ty().clone()
                else {
                    return Err(RustFrontendError::Contract(
                        "`cast_unsigned()` requires a signed machine integer".into(),
                    ));
                };
                let unsigned_name = source_type
                    .strip_prefix('i')
                    .map(|rest| format!("u{rest}"))
                    .unwrap_or_else(|| format!("u{bits}"));
                Ok(ContractExpr::Cast {
                    kind: ContractCastKind::CastUnsigned,
                    expr: Box::new(receiver),
                    ty: ContractType::integer(bits, false, unsigned_name),
                })
            }
            "cast_signed" => {
                self.expect_op(")")?;
                let ContractType::Integer {
                    bits,
                    signed: false,
                    source_type,
                } = receiver.ty().clone()
                else {
                    return Err(RustFrontendError::Contract(
                        "`cast_signed()` requires an unsigned machine integer".into(),
                    ));
                };
                let signed_name = source_type
                    .strip_prefix('u')
                    .map(|rest| format!("i{rest}"))
                    .unwrap_or_else(|| format!("i{bits}"));
                Ok(ContractExpr::Cast {
                    kind: ContractCastKind::CastSigned,
                    expr: Box::new(receiver),
                    ty: ContractType::integer(bits, true, signed_name),
                })
            }
            "is_finite" | "is_nan" => {
                self.expect_op(")")?;
                if !receiver.ty().is_float() {
                    return Err(RustFrontendError::Contract(format!(
                        "`{method}()` requires a floating-point receiver (`f32`/`f64`)"
                    )));
                }
                Ok(ContractExpr::MethodCall {
                    receiver: Box::new(receiver),
                    method: method.to_string(),
                    ty: ContractType::Bool,
                })
            }
            "as_nanos" | "as_micros" | "as_millis" | "as_secs" => {
                self.expect_op(")")?;
                if receiver.ty() != &ContractType::Duration {
                    return Err(RustFrontendError::Contract(format!(
                        "`{method}()` requires a `Duration` receiver"
                    )));
                }
                let ret_ty = match method {
                    "as_secs" => ContractType::integer(64, false, "u64"),
                    _ => ContractType::integer(128, false, "u128"),
                };
                Ok(ContractExpr::MethodCall {
                    receiver: Box::new(receiver),
                    method: method.to_string(),
                    ty: ret_ty,
                })
            }
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "checked_add" | "checked_sub"
            | "checked_mul" | "saturating_add" | "saturating_sub" | "saturating_mul" => {
                let prev_domain = self.domain;
                self.domain = ContractDomain::Machine;
                let rhs = self.parse_expr(0);
                self.domain = prev_domain;
                let rhs = rhs?;
                self.expect_op(")")?;
                let (lhs, rhs) = self.machine_pair(receiver, rhs)?;
                let ty = lhs.ty().clone();
                let (op, overflow) = match method {
                    "wrapping_add" => (ContractBinaryOp::WrappingAdd, OverflowMode::Modulo2Bits),
                    "wrapping_sub" => (ContractBinaryOp::WrappingSub, OverflowMode::Modulo2Bits),
                    "wrapping_mul" => (ContractBinaryOp::WrappingMul, OverflowMode::Modulo2Bits),
                    "checked_add" => (ContractBinaryOp::CheckedAdd, OverflowMode::PanicOnOverflow),
                    "checked_sub" => (ContractBinaryOp::CheckedSub, OverflowMode::PanicOnOverflow),
                    "checked_mul" => (ContractBinaryOp::CheckedMul, OverflowMode::PanicOnOverflow),
                    "saturating_add" => {
                        (ContractBinaryOp::SaturatingAdd, OverflowMode::NotApplicable)
                    }
                    "saturating_sub" => {
                        (ContractBinaryOp::SaturatingSub, OverflowMode::NotApplicable)
                    }
                    "saturating_mul" => {
                        (ContractBinaryOp::SaturatingMul, OverflowMode::NotApplicable)
                    }
                    _ => unreachable!(),
                };
                Ok(ContractExpr::Binary {
                    operator: op,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                    domain: ContractDomain::Machine,
                    overflow,
                    ty,
                })
            }
            _ => Err(RustFrontendError::Contract(format!(
                "unsupported method `.{method}(...)` in Rust contract expression"
            ))),
        }
    }

    fn parse_special_call(&mut self, name: &str) -> Result<ContractExpr, RustFrontendError> {
        self.expect_op("(")?;
        match name {
            "old" => {
                if self.phase != ContractPhase::Ensures || self.in_old {
                    return Err(RustFrontendError::Contract(
                        "`old(...)` is only allowed once inside ensures".into(),
                    ));
                }
                self.in_old = true;
                let inner = self.parse_expr(0);
                self.in_old = false;
                let inner = inner?;
                self.expect_op(")")?;
                let ty = inner.ty().clone();
                Ok(ContractExpr::Old {
                    expr: Box::new(inner),
                    ty,
                })
            }
            "math" => {
                let prev = self.domain;
                self.domain = ContractDomain::Mathematical;
                let inner = self.parse_expr(0);
                self.domain = prev;
                let inner = inner?;
                self.expect_op(")")?;
                if !inner.ty().is_numeric() {
                    return Err(RustFrontendError::Contract(
                        "`math(...)` requires an integer expression".into(),
                    ));
                }
                Ok(ContractExpr::Cast {
                    kind: ContractCastKind::ToMath,
                    expr: Box::new(inner),
                    ty: ContractType::MathematicalInteger,
                })
            }
            "machine" => {
                let prev = self.domain;
                self.domain = ContractDomain::Machine;
                let inner = self.parse_expr(0);
                self.domain = prev;
                let inner = inner?;
                self.expect_op(")")?;
                if !inner.ty().is_machine_integer() {
                    return Err(RustFrontendError::Contract(
                        "`machine(...)` requires a machine integer expression".into(),
                    ));
                }
                let ty = inner.ty().clone();
                Ok(ContractExpr::Cast {
                    kind: ContractCastKind::ToMachine,
                    expr: Box::new(inner),
                    ty,
                })
            }
            "fits" => {
                let type_name = self.expect_ident(None)?;
                let target_type =
                    ContractType::from_rust_type_name(&type_name, self.env.pointer_width)?;
                if !target_type.is_machine_integer() {
                    return Err(RustFrontendError::Contract(format!(
                        "`fits({type_name}, ...)` requires a machine integer target type"
                    )));
                }
                self.expect_op(",")?;
                let prev = self.domain;
                self.domain = ContractDomain::Mathematical;
                let inner = self.parse_expr(0);
                self.domain = prev;
                let inner = inner?;
                self.expect_op(")")?;
                if !inner.ty().is_numeric() {
                    return Err(RustFrontendError::Contract(
                        "`fits(type, expr)` requires an integer expression".into(),
                    ));
                }
                Ok(ContractExpr::Fits {
                    target_type,
                    expr: Box::new(inner),
                    ty: ContractType::Bool,
                })
            }
            _ => Err(RustFrontendError::Contract(format!(
                "unsupported call `{name}(...)` in Rust contract expression"
            ))),
        }
    }
}

/// Parse and strictly type-check one Rust contract expression against `env`.
pub fn parse_rust_contract_expr(
    text: &str,
    env: &ContractTypeEnv,
    phase: ContractPhase,
) -> Result<ContractExpr, RustFrontendError> {
    if text.trim().is_empty() {
        return Err(RustFrontendError::Contract(
            "contract expression must be non-empty".into(),
        ));
    }
    let tokens = tokenize(text)?;
    Parser::new(tokens, env, phase).parse()
}

/// Type-check decoded inline Rust contract metadata against compiler-resolved MIR types.
pub fn typecheck_rust_contract(
    decoded: &DecodedContractMetadata,
    env: &ContractTypeEnv,
    projection_records: &BTreeMap<String, Vec<String>>,
    cursor_split: bool,
) -> Result<TypedRustContract, RustFrontendError> {
    let meta = &decoded.metadata;
    if meta.ensures.is_empty() {
        return Err(RustFrontendError::Contract(
            "ready Rust contract requires at least one ensures(...) clause".into(),
        ));
    }

    let req_clauses: Vec<String> = if meta.requires.is_empty() {
        vec!["true".to_string()]
    } else {
        meta.requires.clone()
    };

    let mut typed_requires = Vec::with_capacity(req_clauses.len());
    for clause in &req_clauses {
        let expr = parse_rust_contract_expr(clause, env, ContractPhase::Requires)?;
        if expr.ty() != &ContractType::Bool {
            return Err(RustFrontendError::Contract(format!(
                "requires clause must have boolean type: {clause:?}"
            )));
        }
        typed_requires.push(expr);
    }

    let mut typed_ensures = Vec::with_capacity(meta.ensures.len());
    for clause in &meta.ensures {
        let expr = parse_rust_contract_expr(clause, env, ContractPhase::Ensures)?;
        if expr.ty() != &ContractType::Bool {
            return Err(RustFrontendError::Contract(format!(
                "ensures clause must have boolean type: {clause:?}"
            )));
        }
        typed_ensures.push(expr);
    }

    let mut resolved_modifies = Vec::new();
    for name in &meta.modifies {
        if let Some(fields) = projection_records.get(name) {
            for field in fields {
                if !env.symbols.contains_key(field) {
                    return Err(RustFrontendError::Contract(format!(
                        "modifies projection field `{field}` is missing from compiler parameters"
                    )));
                }
                resolved_modifies.push(field.clone());
            }
        } else {
            let candidate = if cursor_split {
                format!("{name}.len")
            } else {
                name.clone()
            };
            if !env.symbols.contains_key(&candidate) {
                return Err(RustFrontendError::Contract(format!(
                    "modifies references unknown parameter `{candidate}`"
                )));
            }
            resolved_modifies.push(candidate);
        }
    }

    #[derive(Serialize)]
    struct ContractFpPayload<'a> {
        schema_version: u32,
        macro_version: &'a str,
        #[serde(skip_serializing_if = "Option::is_none")]
        atomic_ordering: Option<&'a str>,
        modifies: &'a [String],
        requires: &'a [String],
        ensures: &'a [String],
    }

    let contract_fingerprint = canonical_json_sha256(&ContractFpPayload {
        schema_version: meta.schema_version,
        macro_version: &meta.macro_version,
        atomic_ordering: meta.ordering.as_deref(),
        modifies: &meta.modifies,
        requires: &meta.requires,
        ensures: &meta.ensures,
    })?;

    Ok(TypedRustContract {
        annotation_status: AnnotationStatus::Ready,
        proof_status: ProofStatus::Unproved,
        requires: typed_requires,
        ensures: typed_ensures,
        modifies: resolved_modifies,
        ordering: meta.ordering.clone(),
        contract_fingerprint,
        metadata_version: meta.schema_version,
    })
}
