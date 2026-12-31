//! Restricted, side-effect-free member and pure function projections. Reject
//! calls, unrelated receivers, volatile reads, implicit narrowing and ambiguous
//! definitions.
mod constructor;
mod dispatch;
mod move_ctor;
mod primary;
pub use constructor::CompleteConstructor;
pub use dispatch::PureVirtual;
use contracts_sidecar::TargetBlock;
pub use primary::{PrimaryBoolean, PrimaryEmpty, PrimaryRead};
use serde::Serialize;
use serde_json::Value;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufRead;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, Serialize, serde::Deserialize, PartialEq, Eq)]
pub enum Predicate {
    Field(String),
    Null(String),
    NonNull(String),
    Zero(String),
    NonZero(String),
    GtZero(String),
    Not(Box<Predicate>),
    And(Box<Predicate>, Box<Predicate>),
    Or(Box<Predicate>, Box<Predicate>),
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Read {
    Field(String),
    Predicate(Predicate),
    Arithmetic {
        left: String,
        op: String,
        right: String,
        width: u32,
    },
    ArithmeticConst {
        field: String,
        op: String,
        value: u128,
        width: u32,
    },
    Constant {
        value: u128,
        is_bool: bool,
    },
    Parameter {
        name: String,
        index: usize,
    },
    CompareZero {
        field: String,
        op: String,
    },
    CompareConst {
        field: String,
        value: u128,
        op: String,
    },
    CompareFields {
        left: String,
        right: String,
        op: String,
    },
    ParamCompareConst {
        name: String,
        index: usize,
        value: u128,
        op: String,
    },
    ParamCompareAny {
        name: String,
        index: usize,
        values: Vec<u128>,
    },
    ParamShiftLeft {
        name: String,
        index: usize,
        shift: u32,
        width: u32,
    },
    ParamField {
        param: String,
        field: String,
    },
    CompareNullPtr {
        field: String,
        is_not_null: bool,
    },
    MaskPowerOfTwo {
        field: String,
        modulus: u128,
    },
    FieldCompareParam {
        param: String,
        pairs: Vec<(String, String)>,
        negated: bool,
    },
    ParamFieldCompare {
        left_param: String,
        right_param: String,
        fields: Vec<String>,
        negated: bool,
    },
    EnumField(String),
    RefField(String),
    CopyField(String),
    NonNullStringLiteral,
    NullPtr,
    SelfRef,
    AddrOfField(String),
    DerefField(String),
    DerefMemberField {
        ptr: String,
        member: String,
    },
    DerefMemberCompareConst {
        ptr: String,
        member: String,
        value: u128,
        op: String,
    },
    IfNonNullDerefMember {
        ptr: String,
        member: String,
        else_val: u128,
    },
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Initial {
    Parameter(usize),
    AddressOfParameter(usize),
    Zero,
    Bool(bool),
    Literal(u128),
    Field(String),
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct FieldUpdate {
    pub field: String,
    pub delta: Initial,
    pub subtract: bool,
    pub width: u32,
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Member {
    Getter(Read),
    Cleanup {
        callee: String,
        unless_minus_one: Option<String>,
    },
    Constructor {
        parameters: Vec<String>,
        fields: BTreeMap<String, Initial>,
    },
    MoveConstructor {
        param: String,
        transfers: BTreeMap<String, Initial>,
    },
    MoveAssign {
        param: String,
        transfers: BTreeMap<String, Initial>,
    },
    ExchangeField {
        field: String,
        parameters: Vec<String>,
        replacement: Initial,
    },
    SwapField {
        param: String,
        field: String,
    },
    Setter {
        parameters: Vec<String>,
        assignments: BTreeMap<String, Initial>,
    },
    UpdateFields {
        parameters: Vec<String>,
        updates: Vec<FieldUpdate>,
    },
    ConditionalSet {
        zero_field: String,
        bool_field: String,
    },
    EmptyDestructor,
    NoOp,
}

pub fn scalar(ty: &str) -> bool {
    matches!(
        ty,
        "bool"
            | "char"
            | "signed char"
            | "unsigned char"
            | "short"
            | "unsigned short"
            | "int"
            | "unsigned int"
            | "long"
            | "unsigned long"
            | "unsigned long long"
    )
}

pub fn unsigned_scalar(ty: &str) -> bool {
    matches!(
        ty,
        "unsigned char"
            | "unsigned short"
            | "unsigned int"
            | "unsigned long"
            | "unsigned long long"
    )
}

pub fn value_type(ty: &str) -> bool {
    scalar(ty)
        || (ty.ends_with(" *")
            && !ty.contains("volatile")
            && !ty.contains("(*)")
            && !ty.contains("::*"))
}

fn ty(n: &Value) -> Option<&str> {
    n["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| n["type"]["qualType"].as_str())
}
fn children(n: &Value) -> &[Value] {
    n["inner"].as_array().map(Vec::as_slice).unwrap_or_default()
}
fn one(n: &Value) -> Option<&Value> {
    let [x] = children(n) else { return None };
    Some(x)
}
fn strip_noop(mut n: &Value) -> &Value {
    loop {
        if matches!(
            n["kind"].as_str(),
            Some("ImplicitCastExpr" | "CXXFunctionalCastExpr")
        ) && n["castKind"] == "NoOp"
        {
            if let Some(inner) = one(n) {
                if let (Some(it), Some(ot)) = (ty(inner), ty(n)) {
                    let it_nc = it.trim_start_matches("const ");
                    let ot_nc = ot.trim_start_matches("const ");
                    let same = it_nc == ot_nc
                        || (!it.contains("volatile")
                            && !ot.contains("volatile")
                            && copyable_value_type(it_nc)
                            && copyable_value_type(ot_nc)
                            && (same_qualified_name(it_nc, ot_nc)
                                || same_qualified_name(ot_nc, it_nc)));
                    if same {
                        n = inner;
                        continue;
                    }
                }
            }
        }
        if n["kind"] == "ParenExpr" {
            if let Some(inner) = one(n) {
                n = inner;
                continue;
            }
        }
        return n;
    }
}

fn strip_top_const(t: &str) -> &str {
    if let Some(prefix) = t.strip_suffix("const") {
        let trimmed = prefix.trim_end();
        if trimmed.ends_with('*') {
            return trimmed;
        }
    }
    if t.ends_with('*') {
        return t;
    }
    t.trim_start_matches("const ")
}

fn same_value_type(ast_ty: &str, sig_ty: &str) -> bool {
    if ast_ty == sig_ty {
        return true;
    }
    if !(value_type(ast_ty) && value_type(sig_ty)) {
        return false;
    }
    let Some(a_base) = ast_ty.strip_suffix(" *") else {
        return false;
    };
    let Some(s_base) = sig_ty.strip_suffix(" *") else {
        return false;
    };
    let (a_const, a_name) = match a_base.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, a_base),
    };
    let (s_const, s_name) = match s_base.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, s_base),
    };
    a_const == s_const
        && (same_qualified_name(a_name, s_name) || same_qualified_name(s_name, a_name))
}

fn load_with(n: &Value, pred: fn(&str) -> bool) -> Option<&Value> {
    if n["kind"] != "ImplicitCastExpr" || n["castKind"] != "LValueToRValue" || !pred(ty(n)?) {
        return None;
    }
    let value = strip_noop(one(n)?);
    let inner_ty = ty(value)?;
    if inner_ty.contains("volatile") {
        return None;
    }
    (strip_top_const(inner_ty) == ty(n)?).then_some(value)
}

fn load(n: &Value) -> Option<&Value> {
    load_with(n, value_type)
}

fn field_with(n: &Value, pred: fn(&str) -> bool) -> Option<String> {
    member_path(load_with(n, pred)?)
}

fn field(n: &Value) -> Option<String> {
    field_with(n, value_type)
}

fn scalar_field(n: &Value) -> Option<String> {
    field_with(n, scalar)
}

fn unsigned_field(n: &Value) -> Option<String> {
    field_with(n, unsigned_scalar)
}

fn pointer_field(n: &Value) -> Option<String> {
    field_with(n, |t| value_type(t) && !scalar(t))
}

fn is_nullptr_literal(n: &Value) -> bool {
    let mut cur = strip_noop(n);
    while cur["kind"] == "ImplicitCastExpr" && cur["castKind"] == "NullToPointer" {
        let Some(inner) = one(cur) else { return false };
        cur = strip_noop(inner);
    }
    cur["kind"] == "CXXNullPtrLiteralExpr"
}

fn portable_scalar_max(ty: &str) -> Option<u128> {
    // Portable minimum widths until the selected ABI is bound.
    match ty {
        "char" | "signed char" => Some(i8::MAX as u128),
        "unsigned char" => Some(u8::MAX as u128),
        "short" | "int" => Some(i16::MAX as u128),
        "unsigned short" | "unsigned int" => Some(u16::MAX as u128),
        "long" => Some(i32::MAX as u128),
        "unsigned long" => Some(u32::MAX as u128),
        "unsigned long long" => Some(u64::MAX as u128),
        _ => None,
    }
}

fn integer_literal(n: &Value) -> Option<u128> {
    let n = strip_noop(n);
    match n["kind"].as_str()? {
        "IntegerLiteral" => n["value"].as_str()?.parse::<u128>().ok(),
        "ConstantExpr" => n["value"].as_str()?.parse::<u128>().ok(),
        "ImplicitCastExpr" if n["castKind"] == "IntegralCast" => {
            // Clang records the pre-conversion value on the child. A
            // narrow return or initializer may truncate it or change sign.
            let max = portable_scalar_max(ty(n)?)?;
            let inner = strip_noop(one(n)?);
            if !matches!(inner["kind"].as_str(), Some("IntegerLiteral" | "ConstantExpr")) {
                return None;
            }
            let value = inner["value"].as_str()?.parse::<u128>().ok()?;
            (value <= max).then_some(value)
        }
        _ => None,
    }
}

fn constant(n: &Value) -> Option<Read> {
    let n = strip_noop(n);
    if n["kind"] == "CXXBoolLiteralExpr" {
        return Some(Read::Constant {
            value: u128::from(n["value"].as_bool()?),
            is_bool: true,
        });
    }
    let v = integer_literal(n)?;
    if ty(n)? == "bool" {
        return None;
    }
    Some(Read::Constant {
        value: v,
        is_bool: false,
    })
}

// Restrict both operands to total reads of initialized booleans, pointers, or
// unsigned integers. This allows short-circuiting to be erased without hiding
// effects or traps.
fn predicate(n: &Value) -> Option<Predicate> {
    let n = strip_noop(n);
    if ty(n)? != "bool" {
        return None;
    }
    match n["kind"].as_str()? {
        "ImplicitCastExpr" | "CXXFunctionalCastExpr" | "CXXStaticCastExpr" => {
            match n["castKind"].as_str()? {
                "LValueToRValue" => Some(Predicate::Field(scalar_field(n)?)),
                "PointerToBoolean" => Some(Predicate::NonNull(pointer_field(one(n)?)?)),
                "IntegralToBoolean" => Some(Predicate::NonZero(unsigned_field(one(n)?)?)),
                _ => None,
            }
        }
        "UnaryOperator" if n["opcode"] == "!" => {
            let inner = strip_noop(one(n)?);
            if matches!(
                inner["kind"].as_str(),
                Some("ImplicitCastExpr" | "CXXFunctionalCastExpr" | "CXXStaticCastExpr")
            ) {
                match inner["castKind"].as_str()? {
                    "PointerToBoolean" => return Some(Predicate::Null(pointer_field(one(inner)?)?)),
                    "IntegralToBoolean" => {
                        return Some(Predicate::Zero(unsigned_field(one(inner)?)?));
                    }
                    _ => {}
                }
            }
            Some(Predicate::Not(Box::new(predicate(inner)?)))
        }
        "BinaryOperator" => {
            let [a, b] = children(n) else {
                return None;
            };
            match n["opcode"].as_str()? {
                "&&" => Some(Predicate::And(
                    Box::new(predicate(a)?),
                    Box::new(predicate(b)?),
                )),
                "||" => Some(Predicate::Or(
                    Box::new(predicate(a)?),
                    Box::new(predicate(b)?),
                )),
                "==" | "!=" | ">" | "<" => match compare_zero(n)? {
                    Read::CompareZero { field, op } => match op.as_str() {
                        "==" => Some(Predicate::Zero(field)),
                        "!=" => Some(Predicate::NonZero(field)),
                        ">" => Some(Predicate::GtZero(field)),
                        _ => None,
                    },
                    Read::CompareNullPtr { field, is_not_null } => Some(if is_not_null {
                        Predicate::NonNull(field)
                    } else {
                        Predicate::Null(field)
                    }),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

fn flip_cmp(op: &str) -> Option<&'static str> {
    match op {
        "==" => Some("=="),
        "!=" => Some("!="),
        "<" => Some(">"),
        "<=" => Some(">="),
        ">" => Some("<"),
        ">=" => Some("<="),
        _ => None,
    }
}

fn enum_const_direct(n: &Value, enums: &BTreeMap<String, u128>) -> Option<u128> {
    let n = strip_noop(n);
    if n["kind"] != "DeclRefExpr" {
        return None;
    }
    let decl = &n["referencedDecl"];
    if decl["kind"] != "EnumConstantDecl" {
        return None;
    }
    enums.get(decl["id"].as_str()?).copied()
}

fn enum_const_int(n: &Value, enums: &BTreeMap<String, u128>) -> Option<u128> {
    let mut cur = strip_noop(n);
    loop {
        if let Some(v) = integer_literal(cur) {
            return Some(v);
        }
        if let Some(v) = enum_const_direct(cur, enums) {
            return Some(v);
        }
        if matches!(
            cur["kind"].as_str(),
            Some("ImplicitCastExpr" | "CXXFunctionalCastExpr" | "CXXStaticCastExpr")
        ) && matches!(cur["castKind"].as_str(), Some("IntegralCast" | "NoOp"))
        {
            cur = strip_noop(one(cur)?);
            continue;
        }
        return None;
    }
}

fn index_enum_constants(
    node: &Value,
    scope: &mut Vec<String>,
    out: &mut BTreeMap<String, u128>,
    enum_types: &mut BTreeSet<String>,
) {
    let pushed = match node["kind"].as_str() {
        Some("NamespaceDecl") => {
            let name = node["name"]
                .as_str()
                .filter(|s| !s.is_empty())
                .unwrap_or("(anonymous)");
            scope.push(name.to_owned());
            true
        }
        Some("CXXRecordDecl" | "ClassTemplateSpecializationDecl") => {
            if let Some(name) = node["name"].as_str().filter(|s| !s.is_empty()) {
                scope.push(name.to_owned());
                true
            } else {
                false
            }
        }
        _ => false,
    };
    if node["kind"] == "VarDecl" && node["constexpr"] == true {
        if let (Some(id), Some(raw_ty)) = (node["id"].as_str(), ty(node)) {
            let base_ty = strip_top_const(raw_ty);
            if !raw_ty.contains("volatile") && unsigned_scalar(base_ty) {
                for child in children(node) {
                    let parsed = if child["kind"] == "ConstantExpr" {
                        child["value"]
                            .as_str()
                            .and_then(|s| s.parse::<u128>().ok())
                    } else if let Some(v) = integer_literal(child) {
                        Some(v)
                    } else {
                        let cur = strip_noop(child);
                        if matches!(
                            cur["kind"].as_str(),
                            Some("ImplicitCastExpr" | "CXXStaticCastExpr" | "CXXFunctionalCastExpr")
                        ) && cur["castKind"] == "IntegralCast"
                        {
                            let inner = strip_noop(one(cur).unwrap_or(cur));
                            if matches!(
                                inner["kind"].as_str(),
                                Some("IntegerLiteral" | "ConstantExpr")
                            ) {
                                let max = portable_scalar_max(base_ty);
                                inner["value"]
                                    .as_str()
                                    .and_then(|s| s.parse::<u128>().ok())
                                    .filter(|&v| max.is_some_and(|m| v <= m))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    };
                    if let Some(v) = parsed {
                        out.insert(id.to_owned(), v);
                        break;
                    }
                }
            }
        }
    }
    if node["kind"] == "EnumDecl" {
        if let Some(ename) = node["name"].as_str().filter(|s| !s.is_empty()) {
            let mut full = scope.clone();
            full.push(ename.to_owned());
            enum_types.insert(full.join("::"));
        }
        let mut next: u128 = 0;
        let mut entries = Vec::new();
        let mut ok = true;
        for child in children(node) {
            if child["kind"] != "EnumConstantDecl" {
                continue;
            }
            let Some(id) = child["id"].as_str() else {
                ok = false;
                break;
            };
            let val = if children(child).is_empty() {
                next
            } else {
                let Some(expr) = one(child) else {
                    ok = false;
                    break;
                };
                let parsed = if expr["kind"] == "ConstantExpr" {
                    expr["value"]
                        .as_str()
                        .and_then(|s| s.parse::<u128>().ok())
                        .or_else(|| one(expr).and_then(integer_literal))
                } else {
                    integer_literal(expr)
                };
                let Some(v) = parsed else {
                    ok = false;
                    break;
                };
                v
            };
            entries.push((id.to_owned(), val));
            let Some(n) = val.checked_add(1) else {
                ok = false;
                break;
            };
            next = n;
        }
        if ok {
            for (id, val) in entries {
                out.insert(id, val);
            }
        }
    }
    for child in children(node) {
        index_enum_constants(child, scope, out, enum_types);
    }
    if pushed {
        scope.pop();
    }
}

fn compare_zero(n: &Value) -> Option<Read> {
    compare_zero_with_enums(n, &BTreeMap::new())
}

fn constexpr_unsigned_val(n: &Value, enums: &BTreeMap<String, u128>) -> Option<u128> {
    if let Some(v) = integer_literal(n) {
        return Some(v);
    }
    let cur = strip_noop(n);
    let decl_ref = if cur["kind"] == "ImplicitCastExpr" && cur["castKind"] == "LValueToRValue" {
        strip_noop(one(cur)?)
    } else {
        cur
    };
    if decl_ref["kind"] != "DeclRefExpr" {
        return None;
    }
    let raw_ty = ty(decl_ref)?;
    if raw_ty.contains("volatile") || !unsigned_scalar(strip_top_const(raw_ty)) {
        return None;
    }
    let id = decl_ref["referencedDecl"]["id"].as_str()?;
    enums.get(id).copied()
}

fn compare_zero_with_enums(n: &Value, enums: &BTreeMap<String, u128>) -> Option<Read> {
    let n = strip_noop(n);
    if ty(n)? != "bool" {
        return None;
    }
    if matches!(
        n["kind"].as_str(),
        Some("ImplicitCastExpr" | "CXXFunctionalCastExpr" | "CXXStaticCastExpr")
    ) {
        if n["castKind"] == "IntegralToBoolean" {
            let f = unsigned_field(one(n)?)?;
            return Some(Read::CompareZero {
                field: f,
                op: ">".into(),
            });
        }
        if n["castKind"] == "PointerToBoolean" {
            let f = pointer_field(one(n)?)?;
            return Some(Read::CompareNullPtr {
                field: f,
                is_not_null: true,
            });
        }
    }
    if n["kind"] == "UnaryOperator" && n["opcode"] == "!" {
        let inner = strip_noop(one(n)?);
        if matches!(
            inner["kind"].as_str(),
            Some("ImplicitCastExpr" | "CXXFunctionalCastExpr" | "CXXStaticCastExpr")
        ) {
            if inner["castKind"] == "PointerToBoolean" {
                let f = pointer_field(one(inner)?)?;
                return Some(Read::CompareNullPtr {
                    field: f,
                    is_not_null: false,
                });
            }
            if inner["castKind"] == "IntegralToBoolean" {
                let f = unsigned_field(one(inner)?)?;
                return Some(Read::CompareZero {
                    field: f,
                    op: "==".into(),
                });
            }
        }
    }
    if n["kind"] == "BinaryOperator" {
        let [a, b] = children(n) else { return None };
        let op = n["opcode"].as_str()?;
        if matches!(op, "==" | "!=") {
            if let Some(f) = pointer_field(a).filter(|_| is_nullptr_literal(b)) {
                return Some(Read::CompareNullPtr {
                    field: f,
                    is_not_null: op == "!=",
                });
            }
            if let Some(f) = pointer_field(b).filter(|_| is_nullptr_literal(a)) {
                return Some(Read::CompareNullPtr {
                    field: f,
                    is_not_null: op == "!=",
                });
            }
        }
        if matches!(op, "==" | "!=") {
            let same_enum_ty = matches!(
                (ty(a), ty(b)),
                (Some(ta), Some(tb))
                    if same_qualified_name(ta, tb) || same_qualified_name(tb, ta)
            );
            if same_enum_ty {
                if let (Some(f), Some(v)) = (enum_field(a), enum_const_direct(b, enums)) {
                    return Some(if v == 0 {
                        Read::CompareZero {
                            field: f,
                            op: op.into(),
                        }
                    } else {
                        Read::CompareConst {
                            field: f,
                            value: v,
                            op: op.into(),
                        }
                    });
                }
                if let (Some(v), Some(f)) = (enum_const_direct(a, enums), enum_field(b)) {
                    return Some(if v == 0 {
                        Read::CompareZero {
                            field: f,
                            op: op.into(),
                        }
                    } else {
                        Read::CompareConst {
                            field: f,
                            value: v,
                            op: op.into(),
                        }
                    });
                }
            }
        }
        if let (Some(f), Some(v)) = (
            unsigned_field(strip_promo_scalar(a)),
            constexpr_unsigned_val(b, enums),
        ) {
            if v == 0 && matches!(op, "==" | "!=" | ">") {
                return Some(Read::CompareZero {
                    field: f,
                    op: op.into(),
                });
            }
            if v > 0 && matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
                return Some(Read::CompareConst {
                    field: f,
                    value: v,
                    op: op.into(),
                });
            }
        }
        if let (Some(v), Some(f)) = (
            constexpr_unsigned_val(a, enums),
            unsigned_field(strip_promo_scalar(b)),
        ) {
            let flipped = flip_cmp(op)?;
            if v == 0 && matches!(flipped, "==" | "!=" | ">") {
                return Some(Read::CompareZero {
                    field: f,
                    op: flipped.into(),
                });
            }
            if v > 0 {
                return Some(Read::CompareConst {
                    field: f,
                    value: v,
                    op: flipped.into(),
                });
            }
        }
        if matches!(op, "==" | "!=") {
            let la = strip_promo_scalar(a);
            let rb = strip_promo_scalar(b);
            if ty(la) == ty(rb) {
                if let (Some(left), Some(right)) = (field(la), field(rb)) {
                    if left != right {
                        return Some(Read::CompareFields {
                            left,
                            right,
                            op: op.into(),
                        });
                    }
                }
            }
        }
        if matches!(op, "<" | "<=" | ">" | ">=") {
            let la = strip_promo_scalar(a);
            let rb = strip_promo_scalar(b);
            if ty(la) == ty(rb) {
                if let (Some(left), Some(right)) = (unsigned_field(la), unsigned_field(rb)) {
                    if left != right {
                        return Some(Read::CompareFields {
                            left,
                            right,
                            op: op.into(),
                        });
                    }
                }
            }
        }
    }
    None
}

fn mask_pow2(n: &Value) -> Option<Read> {
    let n = strip_noop(n);
    let (op_node, cast_max) = if n["kind"] == "ImplicitCastExpr" && n["castKind"] == "IntegralCast" {
        (strip_noop(one(n)?), Some(portable_scalar_max(ty(n)?)?))
    } else {
        (n, None)
    };
    if op_node["kind"] != "BinaryOperator"
        || op_node["opcode"] != "&"
        || !unsigned_scalar(ty(op_node)?)
    {
        return None;
    }
    let [a, b] = children(op_node) else {
        return None;
    };
    let (f, mask) = match (unsigned_field(a), integer_literal(b)) {
        (Some(f), Some(m)) => (f, m),
        _ => match (integer_literal(a), unsigned_field(b)) {
            (Some(m), Some(f)) => (f, m),
            _ => return None,
        },
    };
    if let Some(max) = cast_max {
        if mask > max {
            return None;
        }
    }
    let modulus = mask.checked_add(1)?;
    if mask == 0 || !modulus.is_power_of_two() {
        return None;
    }
    Some(Read::MaskPowerOfTwo { field: f, modulus })
}

fn field_shift_left(n: &Value, enums: &BTreeMap<String, u128>) -> Option<Read> {
    let n = strip_noop(n);
    let ret_ty = ty(n)?;
    let (width, max_shift, op_node) = match ret_ty {
        "unsigned short" => {
            if n["kind"] != "ImplicitCastExpr" || n["castKind"] != "IntegralCast" {
                return None;
            }
            let inner = strip_noop(one(n)?);
            if ty(inner) != Some("int") {
                return None;
            }
            // uint16_t promoted to signed 32-bit int: 65535 << s < 2^31 iff s <= 14.
            (16u32, 15u32, inner)
        }
        "unsigned int" => (32u32, 32u32, n),
        "unsigned long" | "unsigned long long" => (64u32, 64u32, n),
        _ => return None,
    };
    if op_node["kind"] != "BinaryOperator" || op_node["opcode"] != "<<" {
        return None;
    }
    let [a, b] = children(op_node) else {
        return None;
    };
    let lhs = if width == 16 {
        let a = strip_noop(a);
        if a["kind"] != "ImplicitCastExpr" || a["castKind"] != "IntegralCast" {
            return None;
        }
        one(a)?
    } else {
        a
    };
    if ty(lhs) != Some(ret_ty) {
        return None;
    }
    let field = unsigned_field(lhs)?;
    let shift = u32::try_from(enum_const_int(b, enums)?).ok()?;
    if shift == 0 || shift >= max_shift {
        return None;
    }
    let factor = 1u128.checked_shl(shift)?;
    Some(Read::ArithmeticConst {
        field,
        op: "*".into(),
        value: factor,
        width,
    })
}

#[cfg(test)]
fn read(n: &Value) -> Option<Read> {
    read_with_enums(n, &BTreeMap::new())
}

fn read_with_enums(n: &Value, enums: &BTreeMap<String, u128>) -> Option<Read> {
    let stripped = strip_noop(n);
    if let Some(c) = constant(stripped) {
        return Some(c);
    }
    if let Some(cmp) = compare_zero_with_enums(stripped, enums) {
        return Some(cmp);
    }
    if let Some(m) = mask_pow2(stripped) {
        return Some(m);
    }
    if let Some(shl) = field_shift_left(stripped, enums) {
        return Some(shl);
    }
    match stripped["kind"].as_str()? {
        "ImplicitCastExpr" => Some(Read::Field(field(stripped)?)),
        _ if ty(stripped)? == "bool" => Some(Read::Predicate(predicate(stripped)?)),
        "BinaryOperator" => {
            let [a, b] = children(stripped) else {
                return None;
            };
            let op = stripped["opcode"].as_str()?;
            if !matches!(op, "+" | "-" | "*")
                || ty(a)? != ty(stripped)?
                || ty(b)? != ty(stripped)?
            {
                return None;
            }
            let width = match ty(stripped)? {
                "unsigned int" => 32,
                "unsigned long" | "unsigned long long" => 64,
                _ => return None,
            };
            if let (Some(left), Some(right)) = (scalar_field(a), scalar_field(b)) {
                return Some(Read::Arithmetic {
                    left,
                    op: op.into(),
                    right,
                    width,
                });
            }
            if let (Some(field), Some(value)) = (scalar_field(a), integer_literal(b)) {
                return Some(Read::ArithmeticConst {
                    field,
                    op: op.into(),
                    value,
                    width,
                });
            }
            None
        }
        _ => None,
    }
}

fn assignable_type(ty: &str) -> bool {
    value_type(ty) || copyable_value_type(ty)
}

fn direct_assignable_type(ty: &str) -> bool {
    value_type(ty) || enum_like_type(ty)
}

fn parse_initial(value: &Value, expected_ty: &str, param_ids: &[Option<&str>]) -> Option<Initial> {
    parse_initial_with_enums(value, expected_ty, param_ids, &BTreeMap::new())
}

fn parse_initial_with_enums(
    value: &Value,
    expected_ty: &str,
    param_ids: &[Option<&str>],
    enums: &BTreeMap<String, u128>,
) -> Option<Initial> {
    let value = if value["kind"] == "CXXDefaultInitExpr" {
        one(value)?
    } else {
        value
    };
    let value = if value["kind"] == "InitListExpr"
        && (ty(value) == Some(expected_ty)
            || (expected_ty.ends_with(" *")
                && value_type(expected_ty)
                && one(value).is_some_and(is_nullptr_literal)))
    {
        one(value)?
    } else {
        value
    };
    // Uninstantiated template constructors wrap dependent pointer initializers
    // like `: cb(b)` or `: _buffer(nullptr)` in a `ParenListExpr`.
    if value["kind"] == "ParenListExpr" && expected_ty.ends_with(" *") && value_type(expected_ty) {
        let inner = strip_noop(one(value)?);
        if is_nullptr_literal(inner) {
            return Some(Initial::Zero);
        }
        if inner["kind"] == "DeclRefExpr" && ty(inner) == Some(expected_ty) {
            let id = inner["referencedDecl"]["id"].as_str()?;
            return Some(Initial::Parameter(
                param_ids.iter().position(|x| *x == Some(id))?,
            ));
        }
        return None;
    }
    // Dependent pointer initializers like `T* _ptr = nullptr;` omit Clang's
    // `NullToPointer` cast and have type `std::nullptr_t` directly.
    if expected_ty.ends_with(" *") && value_type(expected_ty) && is_nullptr_literal(value) {
        return Some(Initial::Zero);
    }
    let val_raw = ty(value)?;
    if val_raw.contains("volatile") {
        return None;
    }
    let val_ty = strip_top_const(val_raw);
    if val_ty != expected_ty
        && !((copyable_value_type(expected_ty) || enum_like_type(expected_ty))
            && (same_qualified_name(val_ty, expected_ty)
                || same_qualified_name(expected_ty, val_ty)))
    {
        return None;
    }
    let inner = strip_noop(value);
    if enum_like_type(expected_ty) {
        if let Some(v) = enum_const_direct(inner, enums) {
            return Some(if v == 0 {
                Initial::Zero
            } else {
                Initial::Literal(v)
            });
        }
    }
    if value_type(expected_ty) {
        match inner["kind"].as_str()? {
            "CXXBoolLiteralExpr" => return Some(Initial::Bool(inner["value"].as_bool()?)),
            "CXXNullPtrLiteralExpr" if expected_ty.ends_with(" *") => return Some(Initial::Zero),
            "ImplicitCastExpr"
                if inner["castKind"] == "NullToPointer"
                    && expected_ty.ends_with(" *")
                    && one(inner).is_some_and(|c| c["kind"] == "CXXNullPtrLiteralExpr") =>
            {
                return Some(Initial::Zero);
            }
            // Uninstantiated template setters like `_container = container;`
            // omit the `LValueToRValue` cast on a dependent pointer parameter.
            "DeclRefExpr" if expected_ty.ends_with(" *") && ty(inner) == Some(expected_ty) => {
                let id = inner["referencedDecl"]["id"].as_str()?;
                return Some(Initial::Parameter(
                    param_ids.iter().position(|x| *x == Some(id))?,
                ));
            }
            _ if integer_literal(inner).is_some() && expected_ty != "bool" => {
                let v = integer_literal(inner)?;
                return Some(if v == 0 {
                    Initial::Zero
                } else {
                    Initial::Literal(v)
                });
            }
            _ => {}
        }
    }
    if copyable_value_type(expected_ty)
        && inner["kind"] == "CXXConstructExpr"
        && inner["constructionKind"] == "complete"
    {
        let ctor = inner["ctorType"]["qualType"].as_str()?;
        let (param, suffix) = ctor.strip_prefix("void (const ")?.split_once(" &)")?;
        if same_qualified_name(param, expected_ty)
            && matches!(suffix, " noexcept" | " noexcept(true)")
        {
            let arg = strip_noop(one(inner)?);
            if arg["kind"] == "DeclRefExpr"
                && ty(arg).is_some_and(|t| {
                    !t.contains("volatile") && same_qualified_name(strip_top_const(t), expected_ty)
                })
            {
                let id = arg["referencedDecl"]["id"].as_str()?;
                return Some(Initial::Parameter(
                    param_ids.iter().position(|x| *x == Some(id))?,
                ));
            }
        }
    }
    let reference = load_with(value, direct_assignable_type)?;
    if reference["kind"] != "DeclRefExpr" {
        return None;
    }
    let id = reference["referencedDecl"]["id"].as_str()?;
    Some(Initial::Parameter(
        param_ids.iter().position(|x| *x == Some(id))?,
    ))
}

fn same_ref_bind(param_ref_ty: &str, field_ref_ty: &str) -> bool {
    if !lvalue_ref_type(param_ref_ty) || !lvalue_ref_type(field_ref_ty) {
        return false;
    }
    let (Some(p_base), Some(f_base)) = (
        param_ref_ty.strip_suffix(" &"),
        field_ref_ty.strip_suffix(" &"),
    ) else {
        return false;
    };
    let (p_const, p_name) = match p_base.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, p_base),
    };
    let (f_const, f_name) = match f_base.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, f_base),
    };
    (!p_const || f_const)
        && (same_qualified_name(p_name, f_name) || same_qualified_name(f_name, p_name))
}

fn unwrap_noop_lvalue(mut n: &Value) -> &Value {
    loop {
        if n["kind"] == "ParenExpr" {
            if let Some(inner) = one(n) {
                n = inner;
                continue;
            }
        }
        if n["kind"] == "ImplicitCastExpr" && n["castKind"] == "NoOp" {
            if let Some(inner) = one(n) {
                if let (Some(it), Some(ot)) = (ty(inner), ty(n)) {
                    let it_nc = it.trim_start_matches("const ");
                    let ot_nc = ot.trim_start_matches("const ");
                    if !it.contains("volatile")
                        && !ot.contains("volatile")
                        && (it_nc == ot_nc
                            || same_qualified_name(it_nc, ot_nc)
                            || same_qualified_name(ot_nc, it_nc))
                    {
                        n = inner;
                        continue;
                    }
                }
            }
        }
        return n;
    }
}

fn parse_ref_initial(
    value: &Value,
    field_ref_ty: &str,
    ref_params: &[Option<(&str, &str)>],
) -> Option<Initial> {
    let value = if matches!(value["kind"].as_str(), Some("InitListExpr" | "ParenListExpr")) {
        one(value)?
    } else {
        value
    };
    let inner = unwrap_noop_lvalue(value);
    if inner["kind"] != "DeclRefExpr" {
        return None;
    }
    let id = inner["referencedDecl"]["id"].as_str()?;
    let (idx, param_ty) = ref_params.iter().enumerate().find_map(|(i, slot)| {
        let (pid, pty) = (*slot)?;
        (pid == id).then_some((i, pty))
    })?;
    same_ref_bind(param_ty, field_ref_ty).then_some(Initial::Parameter(idx))
}

fn same_ptr_from_ref(param_ref_ty: &str, field_ptr_ty: &str) -> bool {
    if !lvalue_ref_type(param_ref_ty) || !value_type(field_ptr_ty) || scalar(field_ptr_ty) {
        return false;
    }
    let (Some(p_base), Some(f_base)) = (
        param_ref_ty.strip_suffix(" &"),
        field_ptr_ty.strip_suffix(" *"),
    ) else {
        return false;
    };
    let (p_const, p_name) = match p_base.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, p_base),
    };
    let (f_const, f_name) = match f_base.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, f_base),
    };
    (!p_const || f_const)
        && (same_qualified_name(p_name, f_name) || same_qualified_name(f_name, p_name))
}

fn parse_addr_of_ref_initial(
    value: &Value,
    field_ptr_ty: &str,
    ref_params: &[Option<(&str, &str)>],
) -> Option<Initial> {
    let value = if value["kind"] == "InitListExpr" && ty(value) == Some(field_ptr_ty) {
        one(value)?
    } else {
        value
    };
    let mut cur = strip_noop(value);
    while cur["kind"] == "ImplicitCastExpr" && cur["castKind"] == "NoOp" {
        let inner = one(cur)?;
        if ty(inner).is_some_and(|t| t.contains("volatile"))
            || ty(cur).is_some_and(|t| t.contains("volatile"))
        {
            return None;
        }
        cur = strip_noop(inner);
    }
    // Overloaded operator& is CXXOperatorCallExpr; UnaryOperator "&" is built-in address-of.
    if cur["kind"] != "UnaryOperator" || cur["opcode"] != "&" {
        return None;
    }
    let arg = unwrap_noop_lvalue(one(cur)?);
    if arg["kind"] != "DeclRefExpr" {
        return None;
    }
    let id = arg["referencedDecl"]["id"].as_str()?;
    let (idx, param_ty) = ref_params.iter().enumerate().find_map(|(i, slot)| {
        let (pid, pty) = (*slot)?;
        (pid == id).then_some((i, pty))
    })?;
    same_ptr_from_ref(param_ty, field_ptr_ty).then_some(Initial::AddressOfParameter(idx))
}

#[cfg(test)]
fn constructor(nodes: &[Value]) -> Option<Member> {
    constructor_with_enums(nodes, "", false, &BTreeMap::new(), &BTreeMap::new())
}

fn record_default_inits(record: &Value, enums: &BTreeMap<String, u128>) -> BTreeMap<String, Initial> {
    if !matches!(
        record["kind"].as_str(),
        Some(
            "CXXRecordDecl"
                | "ClassTemplateSpecializationDecl"
                | "ClassTemplatePartialSpecializationDecl"
        )
    ) || record["completeDefinition"] != true
        || record["tagUsed"] == "union"
    {
        return BTreeMap::new();
    }
    let mut out = BTreeMap::new();
    for field in children(record) {
        if field["kind"] != "FieldDecl" || field["hasInClassInitializer"] != true {
            continue;
        }
        // Any sibling in-class initializer referencing `this` could observe or
        // mutate other members during construction; conservatively bail out.
        let init_nodes: Vec<&Value> = children(field)
            .iter()
            .filter(|c| {
                c["kind"]
                    .as_str()
                    .is_some_and(|k| k != "FullComment" && !k.ends_with("Attr"))
            })
            .collect();
        if init_nodes.iter().any(|n| has_this(n)) {
            return BTreeMap::new();
        }
        if field["isBitfield"] == true || field["isImplicit"] == true {
            continue;
        }
        let [init_expr] = init_nodes.as_slice() else {
            continue;
        };
        let Some(fname) = field["name"].as_str().filter(|s| !s.is_empty()) else {
            continue;
        };
        let Some(raw_ty) = ty(field) else {
            continue;
        };
        if raw_ty.contains("volatile") {
            continue;
        }
        let f_ty = strip_top_const(raw_ty);
        if !direct_assignable_type(f_ty) {
            continue;
        }
        if let Some(initial) = parse_initial_with_enums(init_expr, f_ty, &[], enums) {
            out.insert(fname.to_owned(), initial);
        }
    }
    out
}

fn constructor_with_enums(
    nodes: &[Value],
    record: &str,
    templated: bool,
    enums: &BTreeMap<String, u128>,
    record_defaults: &BTreeMap<String, Initial>,
) -> Option<Member> {
    let (body, initializers) = nodes.split_last()?;
    if body["kind"] != "CompoundStmt" {
        return None;
    }
    let mut parameters = Vec::new();
    let mut ids = Vec::new();
    let mut ref_ids: Vec<Option<(&str, &str)>> = Vec::new();
    let mut fields = BTreeMap::new();
    let mut seen_fields = BTreeSet::new();
    for n in initializers {
        match n["kind"].as_str()? {
            "ParmVarDecl" => {
                let param_ty = ty(n)?;
                parameters.push(n["name"].as_str().unwrap_or_default().to_owned());
                if assignable_type(param_ty) {
                    ids.push(n["id"].as_str());
                } else {
                    ids.push(None);
                }
                if lvalue_ref_type(param_ty) {
                    ref_ids.push(n["id"].as_str().map(|id| (id, param_ty)));
                } else {
                    ref_ids.push(None);
                }
            }
            "CXXCtorInitializer" => {
                if n["isDelegating"] == true {
                    return None;
                }
                if n["anyInit"]["kind"] == "FieldDecl" {
                    let f = &n["anyInit"];
                    let fname = f["name"].as_str()?.to_owned();
                    if !seen_fields.insert(fname.clone()) {
                        return None;
                    }
                    let raw_f_ty = ty(f)?;
                    if !raw_f_ty.contains("volatile") {
                        if lvalue_ref_type(raw_f_ty) {
                            if let Some(initial) = one(n)
                                .and_then(|value| parse_ref_initial(value, raw_f_ty, &ref_ids))
                            {
                                fields.insert(fname, initial);
                                continue;
                            }
                        } else {
                            let f_ty = strip_top_const(raw_f_ty);
                            if assignable_type(f_ty) {
                                if let Some(initial) = one(n).and_then(|value| {
                                    parse_initial_with_enums(value, f_ty, &ids, enums)
                                        .or_else(|| {
                                            // Older Clang versions (e.g. Clang 18) emit `CXXDefaultInitExpr`
                                            // without an inline child expression; resolve from the enclosing
                                            // record's literal in-class field initializers instead.
                                            (value["kind"] == "CXXDefaultInitExpr"
                                                && children(value).is_empty())
                                                .then(|| record_defaults.get(&fname).cloned())
                                                .flatten()
                                        })
                                        .or_else(|| {
                                            (value_type(f_ty) && !scalar(f_ty))
                                                .then(|| {
                                                    parse_addr_of_ref_initial(
                                                        value, f_ty, &ref_ids,
                                                    )
                                                })
                                                .flatten()
                                        })
                                }) {
                                    fields.insert(fname, initial);
                                    continue;
                                }
                            }
                        }
                    }
                }
                // Non-value-type sibling or base initializers are ignored only
                // if they do not reference `this`.
                if has_this(n) {
                    return None;
                }
            }
            _ => return None,
        }
    }
    if !children(body).is_empty() {
        if record.is_empty() {
            return None;
        }
        for stmt in children(body) {
            let cur = strip_noop(stmt);
            if cur["kind"] != "BinaryOperator" || cur["opcode"] != "=" {
                return None;
            }
            let [lhs, rhs] = children(cur) else {
                return None;
            };
            let lhs = strip_noop(lhs);
            let raw_ty = ty(lhs)?;
            if raw_ty.contains("volatile") || !value_type(raw_ty) {
                return None;
            }
            if !has_this(lhs) || !receiver_matches_mode(lhs, record, templated) {
                return None;
            }
            let fname = member_path(lhs)?;
            if !seen_fields.insert(fname.clone()) {
                return None;
            }
            let initial = parse_initial_with_enums(rhs, raw_ty, &ids, enums).or_else(|| {
                (!scalar(raw_ty))
                    .then(|| parse_addr_of_ref_initial(rhs, raw_ty, &ref_ids))
                    .flatten()
            })?;
            fields.insert(fname, initial);
        }
    }
    for (fname, initial) in record_defaults {
        if !seen_fields.contains(fname) {
            fields.insert(fname.clone(), initial.clone());
        }
    }
    (!fields.is_empty()).then_some(Member::Constructor { parameters, fields })
}

fn is_return_deref_this(stmt: &Value, record: &str, templated: bool) -> bool {
    if stmt["kind"] != "ReturnStmt" {
        return false;
    }
    let Some(expr) = one(stmt).map(strip_noop) else {
        return false;
    };
    expr["kind"] == "UnaryOperator"
        && expr["opcode"] == "*"
        && one(expr)
            .is_some_and(|c| c["kind"] == "CXXThisExpr" && receiver_matches_mode(c, record, templated))
}

// The type of operator= alone cannot establish a field copy. In particular,
// noexcept permits arbitrary writes. Use only the exact defaulted declaration
// of a trivial copy assignment from the same Clang invocation.
fn index_trivial_assignments(node: &Value, ids: &mut BTreeSet<String>) {
    if matches!(
        node["kind"].as_str(),
        Some("CXXRecordDecl" | "ClassTemplateSpecializationDecl")
    ) && node["completeDefinition"] == true
        && node["definitionData"]["copyAssign"]["trivial"] == true
        && node["definitionData"]["dtor"]["trivial"] == true
    {
        for method in children(node) {
            if method["kind"] == "CXXMethodDecl"
                && method["name"] == "operator="
                && method["explicitlyDefaulted"] == "default"
            {
                if let Some(id) = method["id"].as_str().filter(|id| !id.is_empty()) {
                    ids.insert(id.to_owned());
                }
            }
        }
    }
    for child in children(node) {
        index_trivial_assignments(child, ids);
    }
}

fn parse_copy_assign_stmt(
    trivial: &BTreeSet<String>,
    stmt: &Value,
    record: &str,
    templated: bool,
    param_ids: &[Option<&str>],
) -> Option<(String, Initial)> {
    if stmt["kind"] != "CXXOperatorCallExpr" {
        return None;
    }
    let [callee, lhs, rhs] = children(stmt) else {
        return None;
    };
    if callee["kind"] != "ImplicitCastExpr" || callee["castKind"] != "FunctionToPointerDecay" {
        return None;
    }
    let decl_ref = one(callee)?;
    let op_decl = &decl_ref["referencedDecl"];
    if decl_ref["kind"] != "DeclRefExpr"
        || op_decl["kind"] != "CXXMethodDecl"
        || op_decl["name"] != "operator="
        || !trivial.contains(op_decl["id"].as_str()?)
    {
        return None;
    }
    let lhs_ty = ty(lhs)?;
    if !copyable_value_type(lhs_ty) || lhs_ty.contains("volatile") {
        return None;
    }
    let op_ty = op_decl["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| op_decl["type"]["qualType"].as_str())?;
    let (ret_part, rest) = op_ty.split_once(" &(")?;
    let (param_part, suffix) = rest.strip_prefix("const ")?.split_once(" &)")?;
    if !(same_qualified_name(ret_part, lhs_ty) || same_qualified_name(lhs_ty, ret_part))
        || !(same_qualified_name(param_part, lhs_ty) || same_qualified_name(lhs_ty, param_part))
        || !matches!(suffix, " noexcept" | " noexcept(true)")
    {
        return None;
    }
    let lhs_name = member_path(lhs)?;
    if !has_this(lhs) || !receiver_matches_mode(lhs, record, templated) {
        return None;
    }
    let arg = strip_noop(rhs);
    if arg["kind"] != "DeclRefExpr"
        || ty(arg).is_none_or(|t| {
            let base = strip_top_const(t);
            t.contains("volatile")
                || !(same_qualified_name(base, lhs_ty) || same_qualified_name(lhs_ty, base))
        })
    {
        return None;
    }
    let id = arg["referencedDecl"]["id"].as_str()?;
    let idx = param_ids.iter().position(|x| *x == Some(id))?;
    Some((lhs_name, Initial::Parameter(idx)))
}

#[cfg(test)]
fn setter(
    nodes: &[Value],
    record: &str,
    fluent: bool,
    templated: bool,
    trivial: &BTreeSet<String>,
) -> Option<Member> {
    setter_with_enums(
        nodes,
        record,
        fluent,
        templated,
        trivial,
        &BTreeMap::new(),
        &BTreeMap::new(),
    )
}

fn setter_with_enums(
    nodes: &[Value],
    record: &str,
    fluent: bool,
    templated: bool,
    trivial: &BTreeSet<String>,
    enums: &BTreeMap<String, u128>,
    nested_fields: &BTreeMap<(String, String), String>,
) -> Option<Member> {
    let (body, params) = nodes.split_last()?;
    if body["kind"] != "CompoundStmt" || children(body).is_empty() {
        return None;
    }
    let mut parameters = Vec::new();
    let mut ids = Vec::new();
    let mut assign_ids = Vec::new();
    let mut ref_ids: Vec<Option<(&str, &str)>> = Vec::new();
    for p in params {
        if p["kind"] != "ParmVarDecl" {
            return None;
        }
        let p_ty = ty(p)?;
        if !assignable_type(p_ty) && !lvalue_ref_type(p_ty) {
            return None;
        }
        let pid = p["id"].as_str()?;
        parameters.push(p["name"].as_str()?.to_owned());
        ids.push(assignable_type(p_ty).then_some(pid));
        assign_ids.push(Some(pid));
        ref_ids.push(lvalue_ref_type(p_ty).then_some((pid, p_ty)));
    }
    let stmts = children(body);
    let assign_stmts = if fluent {
        let (last, rest) = stmts.split_last()?;
        if !is_return_deref_this(last, record, templated) {
            return None;
        }
        rest
    } else {
        stmts
    };
    let mut assignments = BTreeMap::new();
    for stmt in assign_stmts {
        if let Some((lhs_name, initial)) =
            parse_copy_assign_stmt(trivial, stmt, record, templated, &assign_ids)
        {
            if assignments.insert(lhs_name, initial).is_some() {
                return None;
            }
            continue;
        }
        if stmt["kind"] != "BinaryOperator" || stmt["opcode"] != "=" {
            return None;
        }
        let [lhs, rhs] = children(stmt) else {
            return None;
        };
        if templated && member_path(lhs).is_none() {
            let (lhs_name, field_ty) = dependent_nested_unsigned_field(lhs, nested_fields)?;
            if !has_this(lhs) || !receiver_matches_mode(lhs, record, true) {
                return None;
            }
            let max = portable_scalar_max(&field_ty)?;
            let val = integer_literal(rhs)?;
            if val > max {
                return None;
            }
            let initial = if val == 0 {
                Initial::Zero
            } else {
                Initial::Literal(val)
            };
            if assignments.insert(lhs_name, initial).is_some() {
                return None;
            }
            continue;
        }
        let lhs_name = member_path(lhs)?;
        if !has_this(lhs) || !receiver_matches_mode(lhs, record, templated) {
            return None;
        }
        let lhs_ty = ty(lhs)?;
        if !direct_assignable_type(lhs_ty) || lhs_ty.contains("volatile") {
            return None;
        }
        let initial = match parse_initial_with_enums(rhs, lhs_ty, &ids, enums).or_else(|| {
            (value_type(lhs_ty) && !scalar(lhs_ty))
                .then(|| parse_addr_of_ref_initial(rhs, lhs_ty, &ref_ids))
                .flatten()
        }) {
            Some(init) => init,
            None => {
                // Allow direct single-statement copy from another distinct same-typed field of self.
                if assign_stmts.len() != 1 || ty(rhs) != Some(lhs_ty) {
                    return None;
                }
                let src = load_with(rhs, direct_assignable_type)?;
                let src_name = member_path(src)?;
                if !has_this(src) || !receiver_matches_mode(src, record, templated) {
                    return None;
                }
                if src_name == lhs_name {
                    return None;
                }
                Initial::Field(src_name)
            }
        };
        if assignments.insert(lhs_name, initial).is_some() {
            return None;
        }
    }
    (!assignments.is_empty()).then_some(Member::Setter {
        parameters,
        assignments,
    })
}

fn unsigned_width(t: &str) -> Option<u32> {
    match t {
        "unsigned int" => Some(32),
        "unsigned long" | "unsigned long long" => Some(64),
        _ => None,
    }
}

fn update_fields(nodes: &[Value], record: &str, templated: bool) -> Option<Member> {
    let (body, params) = nodes.split_last()?;
    if body["kind"] != "CompoundStmt" || children(body).is_empty() {
        return None;
    }
    let mut parameters = Vec::new();
    let mut ids = Vec::new();
    for p in params {
        if !inert_parameter(p) {
            return None;
        }
        parameters.push(p["name"].as_str().unwrap_or_default().to_owned());
        if value_type(ty(p)?) {
            ids.push(p["id"].as_str());
        } else {
            ids.push(None);
        }
    }
    let check_lhs = |lhs: &Value| -> Option<(String, String, u32)> {
        let path = member_path(lhs)?;
        if !has_this(lhs) || !receiver_matches_mode(lhs, record, templated) {
            return None;
        }
        let lhs_ty = ty(lhs)?;
        if lhs_ty.contains("volatile") {
            return None;
        }
        let width = unsigned_width(lhs_ty)?;
        Some((path, lhs_ty.to_owned(), width))
    };
    let mut updates = Vec::new();
    let mut seen = BTreeSet::new();
    for stmt in children(body) {
        let upd = if stmt["kind"] == "UnaryOperator" {
            let subtract = match stmt["opcode"].as_str()? {
                "++" => false,
                "--" => true,
                _ => return None,
            };
            let lhs = one(stmt)?;
            let (field, _, width) = check_lhs(lhs)?;
            FieldUpdate {
                field,
                delta: Initial::Literal(1),
                subtract,
                width,
            }
        } else if stmt["kind"] == "CompoundAssignOperator" {
            let subtract = match stmt["opcode"].as_str()? {
                "+=" => false,
                "-=" => true,
                _ => return None,
            };
            let [lhs, rhs] = children(stmt) else {
                return None;
            };
            let (field, lhs_ty, width) = check_lhs(lhs)?;
            let delta = parse_initial(rhs, &lhs_ty, &ids)?;
            if matches!(
                delta,
                Initial::Bool(_) | Initial::Field(_) | Initial::AddressOfParameter(_)
            ) {
                return None;
            }
            FieldUpdate {
                field,
                delta,
                subtract,
                width,
            }
        } else {
            return None;
        };
        if !seen.insert(upd.field.clone()) {
            return None;
        }
        updates.push(upd);
    }
    (!updates.is_empty()).then_some(Member::UpdateFields {
        parameters,
        updates,
    })
}

fn has_empty_teardown(record: &Value) -> bool {
    matches!(
        record["kind"].as_str(),
        Some("CXXRecordDecl" | "ClassTemplateSpecializationDecl")
    )
        && record["completeDefinition"] == true
        && record["bases"].as_array().is_none_or(Vec::is_empty)
        && children(record).iter().all(|c| {
            c["kind"] != "FieldDecl"
                || ty(c).is_some_and(|t| {
                    let t = strip_top_const(t);
                    !t.contains("volatile") && (value_type(t) || lvalue_ref_type(t))
                })
        })
}

#[cfg(test)]
fn cleanup(n: &Value) -> Option<Member> {
    cleanup_with(n, false)
}

// Only the call event is checked, except for EmptyDestructor which requires
// Clang AST confirmation of zero bases and only scalar/pointer/reference fields.
fn cleanup_with(n: &Value, empty_teardown: bool) -> Option<Member> {
    let executable = strip_comments(children(n));
    if n["explicitlyDefaulted"] == "default"
        && n["explicitlyDeleted"] != true
        && executable.is_empty()
    {
        return empty_teardown.then_some(Member::EmptyDestructor);
    }
    let [body] = executable.as_ref() else {
        return None;
    };
    if body["kind"] != "CompoundStmt" {
        return None;
    }
    if children(body).is_empty() {
        return empty_teardown.then_some(Member::EmptyDestructor);
    }
    let statement = one(body)?;
    if statement["kind"] == "CXXMemberCallExpr" {
        let target = one(statement)?;
        if target["kind"] != "MemberExpr"
            || one(target)?["kind"] != "CXXThisExpr"
            || target["isArrow"] != true
        {
            return None;
        }
        return Some(Member::Cleanup {
            callee: target["name"].as_str()?.into(),
            unless_minus_one: None,
        });
    }
    let [test, then] = children(statement) else {
        return None;
    };
    if statement["kind"] != "IfStmt"
        || test["kind"] != "BinaryOperator"
        || test["opcode"] != "!="
        || then["kind"] != "CompoundStmt"
    {
        return None;
    }
    let [left, right] = children(test) else {
        return None;
    };
    if ty(left)? != "int"
        || right["kind"] != "UnaryOperator"
        || right["opcode"] != "-"
        || ty(right)? != "int"
        || one(right)?["kind"] != "IntegerLiteral"
        || one(right)?["value"] != "1"
    {
        return None;
    }
    let call = one(then)?;
    let [target, arg] = children(call) else {
        return None;
    };
    let reference = one(target)?;
    if call["kind"] != "CallExpr"
        || target["kind"] != "ImplicitCastExpr"
        || target["castKind"] != "FunctionToPointerDecay"
        || reference["kind"] != "DeclRefExpr"
        || reference["referencedDecl"]["kind"] != "FunctionDecl"
        || scalar_field(left)? != scalar_field(arg)?
        || load(left)?["referencedMemberDecl"] != load(arg)?["referencedMemberDecl"]
    {
        return None;
    }
    Some(Member::Cleanup {
        callee: reference["referencedDecl"]["name"].as_str()?.into(),
        unless_minus_one: Some(scalar_field(left)?),
    })
}

fn normalize_anon(s: &str) -> String {
    s.replace("(anonymous namespace)", "(anonymous)")
}

fn unnamed_record_matches(ast_rec: &str, sig_rec: &str) -> bool {
    let a_parts: Vec<&str> = ast_rec.split("::").collect();
    let s_parts: Vec<&str> = sig_rec.split("::").collect();
    if a_parts.len() != s_parts.len() {
        return false;
    }
    a_parts.into_iter().zip(s_parts).all(|(a, s)| {
        if a == s {
            return true;
        }
        let Some((a_head, a_loc)) = a.strip_suffix(')').and_then(|x| x.split_once(" at ")) else {
            return false;
        };
        let Some((s_head, s_loc)) = s.strip_suffix(')').and_then(|x| x.split_once(" at ")) else {
            return false;
        };
        a_head.starts_with("(unnamed ")
            && a_head == s_head
            && a_loc.starts_with('/')
            && a_loc.ends_with(&format!("/{s_loc}"))
    })
}

fn strip_template_args(s: &str) -> Option<String> {
    let mut out = String::with_capacity(s.len());
    let mut depth = 0usize;
    for ch in s.chars() {
        match ch {
            '<' => depth += 1,
            '>' => {
                depth = depth.checked_sub(1)?;
            }
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    (depth == 0).then_some(out)
}

fn receiver_matches_mode(n: &Value, record: &str, allow_template_args: bool) -> bool {
    if n["kind"] == "CXXThisExpr" {
        return ty(n).is_some_and(|t| {
            t.trim_start_matches("const ")
                .strip_suffix(" *")
                .is_some_and(|r| {
                    if r == record {
                        return true;
                    }
                    let nr = normalize_anon(r);
                    let ne = normalize_anon(record);
                    if nr == ne || unnamed_record_matches(&nr, &ne) {
                        return true;
                    }
                    // Function-local classes appear unqualified in Clang's `this` type
                    // (e.g. `const posix_network_interface_impl *`) while the sidecar
                    // qualifies them with the enclosing function name.
                    if !nr.contains("::") && !nr.contains('(') && ne.ends_with(&format!("::{nr}"))
                    {
                        return true;
                    }
                    allow_template_args
                        && strip_template_args(&nr).is_some_and(|stripped| {
                            stripped == ne
                                || unnamed_record_matches(&stripped, &ne)
                                || (!stripped.contains("::")
                                    && !stripped.contains('(')
                                    && ne.ends_with(&format!("::{stripped}")))
                        })
                })
        });
    }
    if matches!(
        n["kind"].as_str(),
        Some("IntegerLiteral" | "CXXBoolLiteralExpr" | "CXXNullPtrLiteralExpr" | "UnresolvedLookupExpr")
    ) || (n["kind"] == "DeclRefExpr"
        && matches!(
            n["referencedDecl"]["kind"].as_str(),
            Some("EnumConstantDecl" | "VarDecl")
        ))
    {
        return true;
    }
    !children(n).is_empty()
        && children(n)
            .iter()
            .all(|c| receiver_matches_mode(c, record, allow_template_args))
}

fn receiver_matches(n: &Value, record: &str) -> bool {
    receiver_matches_mode(n, record, false)
}

fn has_this(n: &Value) -> bool {
    if n["kind"] == "CXXThisExpr" {
        return true;
    }
    children(n).iter().any(has_this)
}

fn strip_promo_scalar(n: &Value) -> &Value {
    let n = strip_noop(n);
    if n["kind"] == "ImplicitCastExpr"
        && n["castKind"] == "IntegralCast"
        && ty(n) == Some("int")
    {
        if let Some(inner) = one(n) {
            if matches!(
                ty(inner),
                Some("bool" | "char" | "signed char" | "unsigned char" | "short" | "unsigned short")
            ) {
                return inner;
            }
        }
    }
    n
}

fn param_value_field(n: &Value, param_id: &str) -> Option<(String, String)> {
    let n = strip_promo_scalar(n);
    let member = load_with(n, value_type)?;
    if member["kind"] != "MemberExpr"
        || member["isArrow"] != false
        || member["referencedMemberDecl"].as_str()?.is_empty()
    {
        return None;
    }
    let base = strip_noop(one(member)?);
    if base["kind"] != "DeclRefExpr" || base["referencedDecl"]["id"].as_str()? != param_id {
        return None;
    }
    Some((member["name"].as_str()?.into(), ty(n)?.to_string()))
}

fn dependent_raw_ptr_pair(
    a: &Value,
    b: &Value,
    param_id: &str,
    record: &str,
) -> Option<(String, String)> {
    let a = strip_noop(a);
    let b = strip_noop(b);
    if a["kind"] != "MemberExpr" || b["isArrow"] != false {
        return None;
    }
    let a_ty = ty(a)?;
    if a_ty.contains("volatile") {
        return None;
    }
    let a_ptr = strip_top_const(a_ty);
    if !value_type(a_ptr) || scalar(a_ptr) {
        return None;
    }
    if !has_this(a) || !receiver_matches_mode(a, record, true) {
        return None;
    }
    let lhs_path = member_path(a)?;
    let base = strip_noop(one(b)?);
    if base["kind"] != "DeclRefExpr" || base["referencedDecl"]["id"].as_str()? != param_id {
        return None;
    }
    if b["kind"] == "MemberExpr" {
        let b_ty = ty(b)?;
        if b_ty.contains("volatile") || strip_top_const(b_ty) != a_ptr {
            return None;
        }
        if b["referencedMemberDecl"].as_str()?.is_empty() {
            return None;
        }
        return Some((lhs_path, b["name"].as_str()?.into()));
    }
    // Clang 18 represents `o._ptr` on a same-class template parameter as
    // `CXXDependentScopeMemberExpr` instead of `MemberExpr`. When `o` has the
    // exact same current-instantiation type as `*this` and names the same
    // direct field, `o.<f>` is guaranteed to be the same raw-pointer FieldDecl.
    if b["kind"] == "CXXDependentScopeMemberExpr" {
        let b_member = b["member"].as_str()?;
        let this_base = one(a)
            .map(strip_noop)
            .filter(|t| t["kind"] == "CXXThisExpr")
            .and_then(ty)
            .and_then(|t| t.trim_start_matches("const ").strip_suffix(" *"))?;
        let param_base = ty(base)?.trim_start_matches("const ");
        if b_member == lhs_path && param_base == this_base {
            return Some((lhs_path, b_member.into()));
        }
    }
    None
}

fn collect_member_eq_param(
    n: &Value,
    param_id: &str,
    record: &str,
    templated: bool,
    negated: bool,
    out: &mut Vec<(String, String)>,
) -> Option<()> {
    let n = strip_noop(n);
    let ty_ok = ty(n) == Some("bool") || (templated && ty(n) == Some("<dependent type>"));
    if !ty_ok {
        return None;
    }
    // In a class template, Clang can parse built-in raw-pointer `==` / `!=` as
    // `CXXOperatorCallExpr(UnresolvedLookupExpr, lhs, rhs)` when unrelated
    // `operator==` overloads are in scope. C++ [over.oper] forbids overloading
    // operators on raw pointers.
    if templated && n["kind"] == "CXXOperatorCallExpr" {
        let [callee, a, b] = children(n) else {
            return None;
        };
        if callee["kind"] != "UnresolvedLookupExpr" {
            return None;
        }
        let op_name = callee["name"].as_str()?;
        let matched = (!negated && op_name == "operator==") || (negated && op_name == "operator!=");
        if !matched {
            return None;
        }
        let (lhs_field, rhs_field) = dependent_raw_ptr_pair(a, b, param_id, record)?;
        if (negated && !out.is_empty()) || out.iter().any(|(l, _)| l == &lhs_field) {
            return None;
        }
        out.push((lhs_field, rhs_field));
        return Some(());
    }
    if n["kind"] != "BinaryOperator" {
        return None;
    }
    match n["opcode"].as_str()? {
        "&&" if !negated => {
            let [a, b] = children(n) else { return None };
            collect_member_eq_param(a, param_id, record, templated, false, out)?;
            collect_member_eq_param(b, param_id, record, templated, false, out)?;
            Some(())
        }
        "==" if !negated => {
            let [a, b] = children(n) else { return None };
            let (lhs_field, rhs_field) = if let Some(pair) = (|| {
                let a = strip_promo_scalar(a);
                let b = strip_promo_scalar(b);
                let lhs_field = field_with(a, value_type)?;
                if !receiver_matches_mode(a, record, templated) {
                    return None;
                }
                let (rhs_field, rhs_ty) = param_value_field(b, param_id)?;
                (ty(a)? == rhs_ty).then_some((lhs_field, rhs_field))
            })() {
                pair
            } else if templated {
                dependent_raw_ptr_pair(a, b, param_id, record)?
            } else {
                return None;
            };
            if out.iter().any(|(l, _)| l == &lhs_field) {
                return None;
            }
            out.push((lhs_field, rhs_field));
            Some(())
        }
        "!=" if negated => {
            let [a, b] = children(n) else { return None };
            let (lhs_field, rhs_field) = if let Some(pair) = (|| {
                let a = strip_promo_scalar(a);
                let b = strip_promo_scalar(b);
                let lhs_field = field_with(a, value_type)?;
                if !receiver_matches_mode(a, record, templated) {
                    return None;
                }
                let (rhs_field, rhs_ty) = param_value_field(b, param_id)?;
                (ty(a)? == rhs_ty).then_some((lhs_field, rhs_field))
            })() {
                pair
            } else if templated {
                dependent_raw_ptr_pair(a, b, param_id, record)?
            } else {
                return None;
            };
            if !out.is_empty() {
                return None;
            }
            out.push((lhs_field, rhs_field));
            Some(())
        }
        _ => None,
    }
}

fn param_compare_const(n: &Value, param: &Value) -> Option<Read> {
    let n = strip_noop(n);
    if n["kind"] != "BinaryOperator" || ty(n)? != "bool" || param["kind"] != "ParmVarDecl" {
        return None;
    }
    let param_ty = ty(param)?;
    if !scalar(param_ty) || param_ty == "bool" {
        return None;
    }
    let param_id = param["id"].as_str()?;
    let param_name = param["name"].as_str()?;
    let [a, b] = children(n) else { return None };
    let op = n["opcode"].as_str()?;
    let check_param_load = |node: &Value| -> bool {
        let node = strip_promo_scalar(node);
        let Some(reference) = load_with(node, scalar) else {
            return false;
        };
        reference["kind"] == "DeclRefExpr"
            && reference["referencedDecl"]["id"].as_str() == Some(param_id)
            && ty(node) == Some(param_ty)
    };
    let (value, norm_op) = if check_param_load(a) {
        (integer_literal(b)?, op)
    } else if check_param_load(b) {
        (integer_literal(a)?, flip_cmp(op)?)
    } else {
        return None;
    };
    let op_ok = match norm_op {
        "==" | "!=" => true,
        "<" | "<=" | ">" | ">=" => unsigned_scalar(param_ty),
        _ => false,
    };
    if !op_ok {
        return None;
    }
    Some(Read::ParamCompareConst {
        name: param_name.to_owned(),
        index: 0,
        value,
        op: norm_op.to_owned(),
    })
}

fn member_eq_param(n: &Value, param: &Value, record: &str, templated: bool) -> Option<Read> {
    let param_id = param["id"].as_str()?;
    let param_name = param["name"].as_str()?;
    for negated in [false, true] {
        let mut pairs = Vec::new();
        if collect_member_eq_param(n, param_id, record, templated, negated, &mut pairs).is_some()
            && !pairs.is_empty()
        {
            return Some(Read::FieldCompareParam {
                param: param_name.into(),
                pairs,
                negated,
            });
        }
    }
    None
}

fn collect_param_eq_fields(
    n: &Value,
    lhs_id: &str,
    rhs_id: &str,
    negated: bool,
    out: &mut Vec<String>,
) -> Option<()> {
    let n = strip_noop(n);
    if n["kind"] != "BinaryOperator" || ty(n)? != "bool" {
        return None;
    }
    match n["opcode"].as_str()? {
        "&&" if !negated => {
            let [a, b] = children(n) else { return None };
            collect_param_eq_fields(a, lhs_id, rhs_id, false, out)?;
            collect_param_eq_fields(b, lhs_id, rhs_id, false, out)?;
            Some(())
        }
        "==" if !negated => {
            let [a, b] = children(n) else { return None };
            let (lf, lt) = param_value_field(a, lhs_id)?;
            let (rf, rt) = param_value_field(b, rhs_id)?;
            if lf != rf || lt != rt || out.contains(&lf) {
                return None;
            }
            out.push(lf);
            Some(())
        }
        "!=" if negated => {
            let [a, b] = children(n) else { return None };
            let (lf, lt) = param_value_field(a, lhs_id)?;
            let (rf, rt) = param_value_field(b, rhs_id)?;
            if lf != rf || lt != rt || !out.is_empty() {
                return None;
            }
            out.push(lf);
            Some(())
        }
        _ => None,
    }
}

fn split_signature(sig: &str) -> Option<(&str, &str)> {
    let mut angle = 0usize;
    let bytes = sig.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => angle += 1,
            b'>' => angle = angle.saturating_sub(1),
            b'(' if angle == 0 => {
                let rest = &sig[i..];
                if rest.starts_with("(anonymous")
                    || rest.starts_with("(unnamed ")
                    || rest.starts_with("(lambda at ")
                {
                    if let Some(close) = rest.find(')') {
                        i += close + 1;
                        continue;
                    }
                }
                return Some((sig[..i].trim_end(), &sig[i + 1..]));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn is_static_assert_stmt(stmt: &Value) -> bool {
    stmt["kind"] == "DeclStmt"
        && !children(stmt).is_empty()
        && children(stmt)
            .iter()
            .all(|d| d["kind"] == "StaticAssertDecl")
}

fn single_return_stmt(body: &Value) -> Option<&Value> {
    if body["kind"] != "CompoundStmt" {
        return None;
    }
    let stmts: Vec<&Value> = children(body)
        .iter()
        .filter(|s| !is_static_assert_stmt(s))
        .collect();
    let [ret] = stmts.as_slice() else {
        return None;
    };
    (ret["kind"] == "ReturnStmt").then_some(*ret)
}

fn collect_param_eq_const_or(
    n: &Value,
    param_id: &str,
    param_ty: &str,
    out: &mut Vec<u128>,
) -> Option<()> {
    let n = strip_noop(n);
    if n["kind"] != "BinaryOperator" || ty(n)? != "bool" {
        return None;
    }
    let [a, b] = children(n) else { return None };
    match n["opcode"].as_str()? {
        "||" => {
            collect_param_eq_const_or(a, param_id, param_ty, out)?;
            collect_param_eq_const_or(b, param_id, param_ty, out)?;
            Some(())
        }
        "==" => {
            let check_param_load = |node: &Value| -> bool {
                let node = strip_promo_scalar(node);
                let Some(reference) = load_with(node, scalar) else {
                    return false;
                };
                reference["kind"] == "DeclRefExpr"
                    && reference["referencedDecl"]["id"].as_str() == Some(param_id)
                    && ty(node) == Some(param_ty)
            };
            let val = if check_param_load(a) {
                integer_literal(b)?
            } else if check_param_load(b) {
                integer_literal(a)?
            } else {
                return None;
            };
            if out.contains(&val) {
                return None;
            }
            out.push(val);
            Some(())
        }
        _ => None,
    }
}

fn param_compare_any(n: &Value, param: &Value) -> Option<Read> {
    if param["kind"] != "ParmVarDecl" {
        return None;
    }
    let param_ty = ty(param)?;
    if !scalar(param_ty) || param_ty == "bool" {
        return None;
    }
    let param_id = param["id"].as_str()?;
    let param_name = param["name"].as_str()?;
    let mut values = Vec::new();
    collect_param_eq_const_or(n, param_id, param_ty, &mut values)?;
    if values.len() < 2 {
        return None;
    }
    Some(Read::ParamCompareAny {
        name: param_name.to_owned(),
        index: 0,
        values,
    })
}

fn param_shift_left(n: &Value, param: &Value, result_ty: &str) -> Option<Read> {
    if param["kind"] != "ParmVarDecl" {
        return None;
    }
    let param_ty = ty(param)?;
    let width = unsigned_width(param_ty)?;
    if unsigned_width(result_ty) != Some(width) {
        return None;
    }
    let n = strip_noop(n);
    let op_node = if n["kind"] == "ImplicitCastExpr" && n["castKind"] == "IntegralCast" {
        if ty(n)? != result_ty {
            return None;
        }
        strip_noop(one(n)?)
    } else {
        n
    };
    if op_node["kind"] != "BinaryOperator"
        || op_node["opcode"] != "<<"
        || ty(op_node)? != param_ty
    {
        return None;
    }
    let [a, b] = children(op_node) else {
        return None;
    };
    let reference = load_with(a, unsigned_scalar)?;
    if reference["kind"] != "DeclRefExpr"
        || reference["referencedDecl"]["id"] != param["id"]
        || ty(a) != Some(param_ty)
    {
        return None;
    }
    let shift = u32::try_from(integer_literal(b)?).ok()?;
    if shift == 0 || shift >= width {
        return None;
    }
    Some(Read::ParamShiftLeft {
        name: param["name"].as_str()?.to_owned(),
        index: 0,
        shift,
        width,
    })
}

fn split_top_level_params(list: &str) -> Option<Vec<&str>> {
    if list.is_empty() {
        return Some(Vec::new());
    }
    let mut out = Vec::new();
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut start = 0usize;
    let bytes = list.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => angle += 1,
            b'>' => angle = angle.checked_sub(1)?,
            b'(' => paren += 1,
            b')' => paren = paren.checked_sub(1)?,
            b',' if angle == 0 && paren == 0 => {
                out.push(list[start..i].trim());
                i += 1;
                while i < bytes.len() && bytes[i] == b' ' {
                    i += 1;
                }
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if angle != 0 || paren != 0 {
        return None;
    }
    out.push(list[start..].trim());
    Some(out)
}

fn canonical_param_types(sig: &str) -> Option<Vec<&str>> {
    let (_, rest) = split_signature(sig)?;
    let mut angle = 0usize;
    let mut paren = 0usize;
    for (i, b) in rest.bytes().enumerate() {
        match b {
            b'<' => angle += 1,
            b'>' => angle = angle.saturating_sub(1),
            b'(' => paren += 1,
            b')' => {
                if angle == 0 && paren == 0 {
                    return split_top_level_params(&rest[..i]);
                }
                paren = paren.saturating_sub(1);
            }
            _ => {}
        }
    }
    None
}

fn empty_void_noop(
    block: &TargetBlock,
    nodes: &[Value],
    enum_types: &BTreeSet<String>,
) -> Option<Member> {
    let (result_ty, _) = split_signature(&block.bind.canonical_signature)?;
    if result_ty != "void" {
        return None;
    }
    let (body, params) = nodes.split_last()?;
    (body["kind"] == "CompoundStmt"
        && children(body).is_empty()
        && all_inert_params(params, &block.bind.canonical_signature, enum_types))
    .then_some(Member::NoOp)
}

fn param_ref_field(expression: &Value, param: &Value, result_ty: &str) -> Option<Read> {
    if !lvalue_ref_type(result_ty)
        || param["kind"] != "ParmVarDecl"
        || !lvalue_ref_type(ty(param)?)
        || !same_ref_target_type(ty(expression)?, result_ty)
    {
        return None;
    }
    let member = unwrap_noop_lvalue(expression);
    if member["kind"] != "MemberExpr"
        || member["isArrow"] != false
        || member["referencedMemberDecl"].as_str()?.is_empty()
        || ty(member)?.contains("volatile")
    {
        return None;
    }
    let base = unwrap_noop_lvalue(one(member)?);
    if base["kind"] != "DeclRefExpr" || base["referencedDecl"]["id"] != param["id"] {
        return None;
    }
    Some(Read::ParamField {
        param: param["name"].as_str()?.to_owned(),
        field: member["name"].as_str()?.to_owned(),
    })
}

fn void_ptr_static_cast(expression: &Value, param: &Value, result_ty: &str) -> Option<Read> {
    if !value_type(result_ty) || scalar(result_ty) || param["kind"] != "ParmVarDecl" {
        return None;
    }
    let param_ty = ty(param)?;
    if param_ty != "void *" && !(param_ty == "const void *" && result_ty.starts_with("const ")) {
        return None;
    }
    let expr = strip_noop(expression);
    if expr["kind"] != "CXXStaticCastExpr" || expr["castKind"] != "BitCast" {
        return None;
    }
    let expr_ty = ty(expr)?;
    if !(same_value_type(expr_ty, result_ty) || same_value_type(result_ty, expr_ty)) {
        return None;
    }
    let inner = one(expr)?;
    if ty(inner) != Some(param_ty) {
        return None;
    }
    let reference = load_with(inner, |t| t == "void *" || t == "const void *")?;
    if reference["kind"] != "DeclRefExpr" || reference["referencedDecl"]["id"] != param["id"] {
        return None;
    }
    Some(Read::Parameter {
        name: param["name"].as_str()?.to_owned(),
        index: 0,
    })
}

fn string_literal_ptr(n: &Value) -> bool {
    let n = strip_noop(n);
    n["kind"] == "ImplicitCastExpr"
        && n["castKind"] == "ArrayToPointerDecay"
        && ty(n) == Some("const char *")
        && one(n)
            .map(strip_noop)
            .is_some_and(|c| c["kind"] == "StringLiteral")
}

fn cond_string_literal_ptr(
    n: &Value,
    enums: &BTreeMap<String, u128>,
    record: &str,
    templated: bool,
) -> bool {
    if string_literal_ptr(n) {
        return !has_this(n);
    }
    let n = strip_noop(n);
    // Case 1: ArrayToPointerDecay(ConditionalOperator(cond, StringLiteral, StringLiteral))
    // (Clang lifts decay outside when both string literals have the same length, e.g. "Client"/"Server").
    if n["kind"] == "ImplicitCastExpr"
        && n["castKind"] == "ArrayToPointerDecay"
        && ty(n) == Some("const char *")
    {
        if let Some(inner) = one(n).map(strip_noop) {
            if inner["kind"] == "ConditionalOperator" {
                if let [cond, t_br, f_br] = children(inner) {
                    return strip_noop(t_br)["kind"] == "StringLiteral"
                        && strip_noop(f_br)["kind"] == "StringLiteral"
                        && read_with_enums(cond, enums).is_some()
                        && has_this(cond)
                        && receiver_matches_mode(cond, record, templated);
                }
            }
        }
    }
    // Case 2: ConditionalOperator(cond, ArrayToPointerDecay(StringLiteral), ArrayToPointerDecay(StringLiteral))
    // (when string literals have different lengths).
    if n["kind"] == "ConditionalOperator" && ty(n) == Some("const char *") {
        if let [cond, t_br, f_br] = children(n) {
            return string_literal_ptr(t_br)
                && string_literal_ptr(f_br)
                && read_with_enums(cond, enums).is_some()
                && has_this(cond)
                && receiver_matches_mode(cond, record, templated);
        }
    }
    false
}

fn addr_of_field(expression: &Value, result_ty: &str) -> Option<String> {
    if !value_type(result_ty) || scalar(result_ty) {
        return None;
    }
    let mut cur = strip_noop(expression);
    // Optional implicit BitCast to `const void *` / `void *` or NoOp adding pointee const.
    while cur["kind"] == "ImplicitCastExpr"
        && matches!(cur["castKind"].as_str(), Some("NoOp" | "BitCast"))
    {
        if cur["castKind"] == "BitCast" && !matches!(ty(cur), Some("const void *" | "void *")) {
            return None;
        }
        let inner = one(cur)?;
        if ty(inner).is_some_and(|t| t.contains("volatile"))
            || ty(cur).is_some_and(|t| t.contains("volatile"))
        {
            return None;
        }
        cur = strip_noop(inner);
    }
    // Overloaded operator& is CXXOperatorCallExpr; UnaryOperator "&" is built-in address-of.
    if cur["kind"] != "UnaryOperator" || cur["opcode"] != "&" {
        return None;
    }
    let member = unwrap_noop_lvalue(one(cur)?);
    let m_ty = ty(member)?;
    if m_ty.contains("volatile") {
        return None;
    }
    let (m_const, m_name) = match m_ty.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, m_ty),
    };
    let type_ok = match result_ty {
        "const void *" => true,
        "void *" => !m_const,
        _ => {
            let p_base = result_ty.strip_suffix(" *")?;
            let (p_const, p_name) = match p_base.strip_prefix("const ") {
                Some(rest) => (true, rest),
                None => (false, p_base),
            };
            (!m_const || p_const)
                && (same_qualified_name(m_name, p_name) || same_qualified_name(p_name, m_name))
        }
    };
    if !type_ok {
        return None;
    }
    member_path(member)
}

fn array_decay_field(expression: &Value, result_ty: &str) -> Option<String> {
    if !value_type(result_ty) || scalar(result_ty) {
        return None;
    }
    let expr = strip_noop(expression);
    if expr["kind"] != "ImplicitCastExpr" || expr["castKind"] != "ArrayToPointerDecay" {
        return None;
    }
    let expr_ty = ty(expr)?;
    if !(same_value_type(expr_ty, result_ty) || same_value_type(result_ty, expr_ty)) {
        return None;
    }
    let inner = unwrap_noop_lvalue(one(expr)?);
    if ty(inner)?.contains("volatile") {
        return None;
    }
    member_path(inner)
}

fn lower_stateless_return(
    block: &TargetBlock,
    nodes: &[Value],
    enums: &BTreeMap<String, u128>,
    enum_types: &BTreeSet<String>,
) -> Option<Member> {
    if let Some(noop) = empty_void_noop(block, nodes, enum_types) {
        return Some(noop);
    }
    let (body, params) = nodes.split_last()?;
    let ret = single_return_stmt(body)?;
    let expression = one(ret)?;
    let (result_ty, _) = split_signature(&block.bind.canonical_signature)?;
    if has_this(expression) {
        return None;
    }
    if lvalue_ref_type(result_ty) {
        if let [p] = params {
            if let Some(rf) = param_ref_field(expression, p, result_ty) {
                return Some(Member::Getter(rf));
            }
        }
        return None;
    }
    if enum_like_type(result_ty)
        && all_inert_params(params, &block.bind.canonical_signature, enum_types)
    {
        let expr_ty = ty(expression)?;
        if same_qualified_name(expr_ty, result_ty) || same_qualified_name(result_ty, expr_ty) {
            if let Some(v) = enum_const_direct(expression, enums) {
                return Some(Member::Getter(Read::Constant {
                    value: v,
                    is_bool: false,
                }));
            }
        }
        return None;
    }
    let expr_ty = ty(expression)?;
    if !value_type(result_ty)
        || !(same_value_type(expr_ty, result_ty) || same_value_type(result_ty, expr_ty))
    {
        return None;
    }
    if result_ty == "const char *"
        && all_inert_params(params, &block.bind.canonical_signature, enum_types)
        && string_literal_ptr(expression)
    {
        return Some(Member::Getter(Read::NonNullStringLiteral));
    }
    if !scalar(result_ty)
        && all_inert_params(params, &block.bind.canonical_signature, enum_types)
        && is_nullptr_literal(expression)
    {
        return Some(Member::Getter(Read::NullPtr));
    }
    if scalar(result_ty) && all_inert_params(params, &block.bind.canonical_signature, enum_types) {
        if let Some(c) = constant(expression) {
            return Some(Member::Getter(c));
        }
    }
    if params.is_empty() {
        return None;
    }
    if params.len() == 1 {
        let p = &params[0];
        if p["kind"] != "ParmVarDecl" {
            return None;
        }
        if result_ty == "bool" {
            if let Some(cmp) = param_compare_const(expression, p) {
                return Some(Member::Getter(cmp));
            }
            if let Some(any_cmp) = param_compare_any(expression, p) {
                return Some(Member::Getter(any_cmp));
            }
        }
        if let Some(shl) = param_shift_left(expression, p, result_ty) {
            return Some(Member::Getter(shl));
        }
        if let Some(cast) = void_ptr_static_cast(expression, p, result_ty) {
            return Some(Member::Getter(cast));
        }
        if inert_parameter(p) {
            if let Some((field, field_ty)) = param_value_field(expression, p["id"].as_str()?) {
                if same_value_type(&field_ty, result_ty) {
                    return Some(Member::Getter(Read::ParamField {
                        param: p["name"].as_str()?.to_owned(),
                        field,
                    }));
                }
            }
        }
    }
    if scalar(result_ty) && params.iter().all(inert_parameter) {
        if let Some(reference) = load_with(expression, scalar) {
            if reference["kind"] == "DeclRefExpr" {
                let ref_id = reference["referencedDecl"]["id"].as_str()?;
                if let Some((index, p)) = params
                    .iter()
                    .enumerate()
                    .find(|(_, p)| p["id"].as_str() == Some(ref_id) && ty(p) == Some(result_ty))
                {
                    return Some(Member::Getter(Read::Parameter {
                        name: p["name"].as_str()?.to_owned(),
                        index,
                    }));
                }
            }
        }
    }
    if params.len() == 2 && result_ty == "bool" {
        let (p0, p1) = (&params[0], &params[1]);
        if p0["kind"] != "ParmVarDecl" || p1["kind"] != "ParmVarDecl" {
            return None;
        }
        let (id0, id1) = (p0["id"].as_str()?, p1["id"].as_str()?);
        let (n0, n1) = (p0["name"].as_str()?, p1["name"].as_str()?);
        for negated in [false, true] {
            let mut fields = Vec::new();
            if collect_param_eq_fields(expression, id0, id1, negated, &mut fields).is_some()
                && !fields.is_empty()
            {
                return Some(Member::Getter(Read::ParamFieldCompare {
                    left_param: n0.into(),
                    right_param: n1.into(),
                    fields,
                    negated,
                }));
            }
        }
    }
    None
}

pub fn lvalue_ref_type(ty: &str) -> bool {
    ty.ends_with(" &") && !ty.ends_with("&&") && !ty.contains("volatile")
}

fn balanced_angles(s: &str) -> bool {
    let mut depth = 0usize;
    for ch in s.chars() {
        match ch {
            '<' => depth += 1,
            '>' => {
                let Some(next) = depth.checked_sub(1) else {
                    return false;
                };
                depth = next;
            }
            _ => {}
        }
    }
    depth == 0
}

pub fn enum_like_type(ty: &str) -> bool {
    !ty.is_empty()
        && !value_type(ty)
        && !ty.contains('*')
        && !ty.contains('&')
        && !ty.contains("volatile")
        && !ty.contains('(')
        && !ty.contains('<')
        && ty != "void"
}

pub fn copyable_value_type(ty: &str) -> bool {
    !ty.is_empty()
        && !value_type(ty)
        && !ty.contains('*')
        && !ty.contains('&')
        && !ty.contains("volatile")
        && !ty.contains('(')
        && !ty.contains("type-parameter-")
        && !ty.contains("<dependent")
        && ty != "void"
        && balanced_angles(ty)
}

fn strip_tag_prefix(s: &str) -> &str {
    let s = s.trim_start_matches("::");
    s.strip_prefix("struct ")
        .or_else(|| s.strip_prefix("class "))
        .or_else(|| s.strip_prefix("union "))
        .or_else(|| s.strip_prefix("enum "))
        .unwrap_or(s)
        .trim_start_matches("::")
}

fn split_template_outer(s: &str) -> Option<(&str, Vec<&str>)> {
    let open = s.find('<')?;
    let inner = s[open + 1..].strip_suffix('>')?;
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    let bytes = inner.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => depth += 1,
            b'>' => depth = depth.checked_sub(1)?,
            b',' if depth == 0 => {
                args.push(inner[start..i].trim());
                i += 1;
                while i < bytes.len() && bytes[i] == b' ' {
                    i += 1;
                }
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if depth != 0 {
        return None;
    }
    args.push(inner[start..].trim());
    Some((s[..open].trim(), args))
}

fn same_qualified_atom(a: &str, s: &str) -> bool {
    a == s || s.ends_with(&format!("::{a}"))
}

fn same_qualified_name(ast_name: &str, sig_name: &str) -> bool {
    let a_norm = normalize_anon(strip_tag_prefix(ast_name));
    let s_norm = normalize_anon(strip_tag_prefix(sig_name));
    let a = a_norm.as_str();
    let s = s_norm.as_str();
    if same_qualified_atom(a, s) {
        return true;
    }
    let (Some((a_head, a_args)), Some((s_head, s_args))) =
        (split_template_outer(a), split_template_outer(s))
    else {
        return false;
    };
    same_qualified_atom(a_head, s_head)
        && a_args.len() == s_args.len()
        && a_args
            .into_iter()
            .zip(s_args)
            .all(|(aa, sa)| same_qualified_name(aa, sa) || same_qualified_name(sa, aa))
}

// Compare the two Clang spellings directly. In a primary template, a
// conversion from T* to ns::T* can adjust the address at instantiation
// even though Clang has not inserted a DerivedToBase cast yet.
fn same_pointer_return(expr_ty: &str, ret_ty: &str) -> bool {
    // Drop const on the pointer itself. Keep const on the pointee.
    let pointer = expr_ty.strip_suffix("const").unwrap_or(expr_ty).trim_end();
    value_type(pointer)
        && pointer.ends_with(" *")
        && (ret_ty == pointer || ret_ty.strip_prefix("const ") == Some(pointer))
}

fn raw_ptr_member(n: &Value) -> Option<String> {
    let n = strip_noop(n);
    if n["kind"] == "MemberExpr" {
        let t = strip_top_const(ty(n)?);
        if value_type(t) && !scalar(t) {
            return member_path(n);
        }
        return None;
    }
    pointer_field(n)
}

fn raw_scalar_member(n: &Value) -> Option<(String, &str)> {
    let n = strip_noop(n);
    if n["kind"] == "MemberExpr" {
        let raw = ty(n)?;
        if raw.contains("volatile") {
            return None;
        }
        let t = strip_top_const(raw);
        if scalar(t) {
            return Some((member_path(n)?, t));
        }
    }
    None
}

fn dependent_pointer_compare(n: &Value, enums: &BTreeMap<String, u128>) -> Option<Read> {
    let n = strip_noop(n);
    if n["kind"] == "MemberExpr" {
        return raw_ptr_member(n).map(|field| Read::CompareNullPtr {
            field,
            is_not_null: true,
        });
    }
    if n["kind"] == "UnaryOperator" && n["opcode"] == "!" {
        return raw_ptr_member(one(n)?).map(|field| Read::CompareNullPtr {
            field,
            is_not_null: false,
        });
    }
    let (op, a, b) = if n["kind"] == "BinaryOperator" {
        let [a, b] = children(n) else { return None };
        (n["opcode"].as_str()?, a, b)
    } else if n["kind"] == "CXXOperatorCallExpr" {
        let [callee, a, b] = children(n) else {
            return None;
        };
        if callee["kind"] != "UnresolvedLookupExpr" {
            return None;
        }
        let op = match callee["name"].as_str()? {
            "operator==" => "==",
            "operator!=" => "!=",
            _ => return None,
        };
        (op, a, b)
    } else {
        return None;
    };
    if matches!(op, "==" | "!=") {
        if let Some(field) = raw_ptr_member(a).filter(|_| is_nullptr_literal(b)) {
            return Some(Read::CompareNullPtr {
                field,
                is_not_null: op == "!=",
            });
        }
        if let Some(field) = raw_ptr_member(b).filter(|_| is_nullptr_literal(a)) {
            return Some(Read::CompareNullPtr {
                field,
                is_not_null: op == "!=",
            });
        }
        if let Some((field, _t)) = raw_scalar_member(a).filter(|(_, t)| unsigned_scalar(t)) {
            if let Some(v) = constexpr_unsigned_val(b, enums) {
                return Some(if v == 0 {
                    Read::CompareZero {
                        field,
                        op: op.into(),
                    }
                } else {
                    Read::CompareConst {
                        field,
                        value: v,
                        op: op.into(),
                    }
                });
            }
        }
        if let Some((field, _t)) = raw_scalar_member(b).filter(|(_, t)| unsigned_scalar(t)) {
            if let Some(v) = constexpr_unsigned_val(a, enums) {
                return Some(if v == 0 {
                    Read::CompareZero {
                        field,
                        op: op.into(),
                    }
                } else {
                    Read::CompareConst {
                        field,
                        value: v,
                        op: op.into(),
                    }
                });
            }
        }
    }
    None
}

fn deref_member_lvalue(n: &Value) -> Option<(String, String, &str)> {
    let cur = unwrap_noop_lvalue(n);
    if cur["kind"] != "MemberExpr"
        || cur["isArrow"] != true
        || cur["referencedMemberDecl"].as_str()?.is_empty()
    {
        return None;
    }
    let m_ty = ty(cur)?;
    if m_ty.contains("volatile") {
        return None;
    }
    let member = cur["name"].as_str().filter(|s| !s.is_empty())?;
    let base = strip_noop(one(cur)?);
    let ptr_expr = load_with(base, |t| value_type(t) && !scalar(t))?;
    let ptr = member_path(ptr_expr)?;
    Some((ptr, member.to_owned(), m_ty))
}

fn deref_member_copy(n: &Value, result_ty: &str) -> Option<(String, String)> {
    let n = strip_noop(n);
    if n["kind"] != "CXXConstructExpr" || n["constructionKind"] != "complete" {
        return None;
    }
    let ctor = n["ctorType"]["qualType"].as_str()?;
    let (param, suffix) = ctor.strip_prefix("void (const ")?.split_once(" &)")?;
    if !same_qualified_name(param, result_ty)
        || !matches!(suffix, " noexcept" | " noexcept(true)")
    {
        return None;
    }
    let arg = strip_noop(one(n)?);
    let (ptr, member, m_ty) = deref_member_lvalue(arg)?;
    if !same_qualified_name(strip_top_const(m_ty), result_ty) {
        return None;
    }
    Some((ptr, member))
}

fn deref_member_scalar_load(n: &Value) -> Option<(String, String, &str)> {
    let cur = strip_promo_scalar(n);
    let lval = load_with(cur, scalar)?;
    let (ptr, member, _) = deref_member_lvalue(lval)?;
    Some((ptr, member, ty(cur)?))
}

fn deref_member_compare_const(n: &Value, enums: &BTreeMap<String, u128>) -> Option<Read> {
    let n = strip_noop(n);
    if n["kind"] != "BinaryOperator" || ty(n)? != "bool" {
        return None;
    }
    let op = n["opcode"].as_str()?;
    let [a, b] = children(n) else {
        return None;
    };
    let (ptr, member, m_ty, value, norm_op) =
        if let Some((ptr, member, m_ty)) = deref_member_scalar_load(a) {
            let v = integer_literal(b).or_else(|| constexpr_unsigned_val(b, enums))?;
            (ptr, member, m_ty, v, op)
        } else if let Some((ptr, member, m_ty)) = deref_member_scalar_load(b) {
            let v = integer_literal(a).or_else(|| constexpr_unsigned_val(a, enums))?;
            (ptr, member, m_ty, v, flip_cmp(op)?)
        } else {
            return None;
        };
    if m_ty == "bool" {
        return None;
    }
    let op_ok = match norm_op {
        "==" | "!=" => true,
        "<" | "<=" | ">" | ">=" => unsigned_scalar(m_ty),
        _ => false,
    };
    if !op_ok {
        return None;
    }
    Some(Read::DerefMemberCompareConst {
        ptr,
        member,
        value,
        op: norm_op.to_owned(),
    })
}

fn ptr_nonnull_cond(cond: &Value) -> Option<(String, bool)> {
    let cur = strip_noop(cond);
    if ty(cur) != Some("bool") {
        return None;
    }
    if matches!(
        cur["kind"].as_str(),
        Some("ImplicitCastExpr" | "CXXFunctionalCastExpr" | "CXXStaticCastExpr")
    ) && cur["castKind"] == "PointerToBoolean"
    {
        return Some((pointer_field(one(cur)?)?, true));
    }
    if cur["kind"] == "UnaryOperator" && cur["opcode"] == "!" {
        let inner = strip_noop(one(cur)?);
        if matches!(
            inner["kind"].as_str(),
            Some("ImplicitCastExpr" | "CXXFunctionalCastExpr" | "CXXStaticCastExpr")
        ) && inner["castKind"] == "PointerToBoolean"
        {
            return Some((pointer_field(one(inner)?)?, false));
        }
    }
    if cur["kind"] == "BinaryOperator" {
        let op = cur["opcode"].as_str()?;
        if matches!(op, "==" | "!=") {
            let [a, b] = children(cur) else {
                return None;
            };
            if let Some(p) = pointer_field(a).filter(|_| is_nullptr_literal(b)) {
                return Some((p, op == "!="));
            }
            if let Some(p) = pointer_field(b).filter(|_| is_nullptr_literal(a)) {
                return Some((p, op == "!="));
            }
        }
    }
    None
}

fn branch_return_expr(stmt: &Value) -> Option<&Value> {
    if stmt["kind"] == "ReturnStmt" {
        return one(stmt);
    }
    if stmt["kind"] == "CompoundStmt" {
        return one(single_return_stmt(stmt)?);
    }
    None
}

fn if_nonnull_deref_member(
    body: &Value,
    result_ty: &str,
    record: &str,
    templated: bool,
) -> Option<Read> {
    if body["kind"] != "CompoundStmt" || !value_type(result_ty) {
        return None;
    }
    let stmts: Vec<&Value> = children(body)
        .iter()
        .filter(|s| !is_static_assert_stmt(s))
        .collect();
    let (cond, then_expr, else_expr) = match stmts.as_slice() {
        [ret] if ret["kind"] == "ReturnStmt" => {
            let expr = strip_noop(one(ret)?);
            if expr["kind"] != "ConditionalOperator" {
                return None;
            }
            let [c, t, e] = children(expr) else {
                return None;
            };
            (c, t, e)
        }
        [if_stmt] if if_stmt["kind"] == "IfStmt" && if_stmt["hasElse"] == true => {
            let [c, t, e] = children(if_stmt) else {
                return None;
            };
            (c, branch_return_expr(t)?, branch_return_expr(e)?)
        }
        [if_stmt, fallthrough]
            if if_stmt["kind"] == "IfStmt"
                && if_stmt["hasElse"] != true
                && fallthrough["kind"] == "ReturnStmt" =>
        {
            let [c, t] = children(if_stmt) else {
                return None;
            };
            (c, branch_return_expr(t)?, one(fallthrough)?)
        }
        _ => return None,
    };
    let (ptr, is_nonnull) = ptr_nonnull_cond(cond)?;
    if !has_this(cond) || !receiver_matches_mode(cond, record, templated) {
        return None;
    }
    let (deref_expr, const_expr) = if is_nonnull {
        (then_expr, else_expr)
    } else {
        (else_expr, then_expr)
    };
    if !has_this(deref_expr)
        || !receiver_matches_mode(deref_expr, record, templated)
        || has_this(const_expr)
    {
        return None;
    }
    let d_ty = ty(deref_expr)?;
    if !(same_value_type(d_ty, result_ty) || same_value_type(result_ty, d_ty)) {
        return None;
    }
    let lval = load_with(deref_expr, value_type)?;
    let (d_ptr, member, _) = deref_member_lvalue(lval)?;
    if d_ptr != ptr {
        return None;
    }
    let else_val = if !scalar(result_ty) {
        is_nullptr_literal(const_expr).then_some(0)?
    } else if result_ty == "bool" {
        let c = strip_noop(const_expr);
        if c["kind"] != "CXXBoolLiteralExpr" {
            return None;
        }
        u128::from(c["value"].as_bool()?)
    } else {
        let v = integer_literal(const_expr)?;
        if let Some(max) = portable_scalar_max(result_ty) {
            if v > max {
                return None;
            }
        }
        v
    };
    Some(Read::IfNonNullDerefMember {
        ptr,
        member,
        else_val,
    })
}

fn deref_raw_ptr_field(
    expression: &Value,
    result_ty: &str,
    ast_result_ty: Option<&str>,
    templated: bool,
) -> Option<String> {
    if !lvalue_ref_type(result_ty) {
        return None;
    }
    let cur = unwrap_noop_lvalue(expression);
    // Overloaded smart-pointer operator* is CXXOperatorCallExpr; UnaryOperator "*" is built-in.
    if cur["kind"] != "UnaryOperator" || cur["opcode"] != "*" {
        return None;
    }
    let ptr = strip_noop(one(cur)?);
    let (member, raw_ptr_ty) = if let Some(m) = load_with(ptr, |t| value_type(t) && !scalar(t)) {
        (m, ty(ptr)?)
    } else if templated && ptr["kind"] == "MemberExpr" {
        let raw = ty(ptr)?;
        if raw.contains("volatile") {
            return None;
        }
        let stripped = strip_top_const(raw);
        if !value_type(stripped) || scalar(stripped) {
            return None;
        }
        (ptr, stripped)
    } else {
        return None;
    };
    let pointee = raw_ptr_ty.strip_suffix(" *")?;
    if pointee.contains("volatile") || pointee == "void" || pointee == "const void" {
        return None;
    }
    let (p_const, p_name) = match pointee.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, pointee),
    };
    let target_ref = if templated {
        ast_result_ty?.strip_suffix(" &")?
    } else {
        result_ty.strip_suffix(" &")?
    };
    if target_ref.contains("volatile") {
        return None;
    }
    let (r_const, r_name) = match target_ref.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, target_ref),
    };
    if p_const && !r_const {
        return None;
    }
    let name_ok = p_name == r_name
        || same_qualified_name(p_name, r_name)
        || same_qualified_name(r_name, p_name)
        || (!templated
            && ast_result_ty
                .and_then(|art| art.strip_suffix(" &"))
                .is_some_and(|ast_ref| {
                    !ast_ref.contains("volatile")
                        && match ast_ref.strip_prefix("const ") {
                            Some(ast_name) => r_const && p_name == ast_name,
                            None => !p_const && !r_const && p_name == ast_ref,
                        }
                }))
        || (!templated
            && ty(cur).is_some_and(|dt| {
                !dt.contains("volatile")
                    && (same_ref_target_type(dt, result_ty)
                        || (r_const
                            && dt.strip_prefix("const ").is_none()
                            && same_ref_target_type(&format!("const {dt}"), result_ty)))
            }));
    if !name_ok {
        return None;
    }
    member_path(member)
}

fn widening_unsigned_field(expression: &Value, result_ty: &str) -> Option<String> {
    let dst_w = unsigned_width(result_ty)?;
    let expr = strip_noop(expression);
    if expr["kind"] != "ImplicitCastExpr"
        || expr["castKind"] != "IntegralCast"
        || ty(expr) != Some(result_ty)
    {
        return None;
    }
    let inner = strip_noop(one(expr)?);
    let inner_ty = ty(inner)?;
    let src_w = unsigned_width(inner_ty)?;
    if src_w >= dst_w {
        return None;
    }
    let member = load_with(inner, unsigned_scalar)?;
    member_path(member)
}

fn same_ref_target_type(ast_ty: &str, sig_ref_ty: &str) -> bool {
    if ast_ty.contains("volatile") || sig_ref_ty.contains("volatile") {
        return false;
    }
    let Some(sig_base) = sig_ref_ty.strip_suffix(" &") else {
        return false;
    };
    let (a_const, a_name) = match ast_ty.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, ast_ty),
    };
    let (s_const, s_name) = match sig_base.strip_prefix("const ") {
        Some(rest) => (true, rest),
        None => (false, sig_base),
    };
    a_const == s_const
        && (same_qualified_name(a_name, s_name) || same_qualified_name(s_name, a_name))
}

fn is_this_receiver(n: &Value, member: &Value) -> bool {
    let mut cur = strip_noop(n);
    if cur["kind"] == "CXXThisExpr" {
        return true;
    }
    while cur["kind"] == "ImplicitCastExpr"
        && matches!(
            cur["castKind"].as_str(),
            Some("UncheckedDerivedToBase" | "DerivedToBase")
        )
    {
        let Some(path) = cur["path"].as_array() else {
            return false;
        };
        if path.is_empty()
            || path.iter().any(|e| {
                e["name"].as_str().is_none_or(str::is_empty)
                    || !matches!(e.get("isVirtual"), None | Some(Value::Bool(false)))
            })
        {
            return false;
        }
        let Some(inner) = one(cur) else { return false };
        cur = strip_noop(inner);
    }
    // A qualified Base::x may select a different member than self.x.
    // Only an unqualified name or the exact this->name token spacing
    // establishes lookup on this receiver. Macro ranges lack direct offsets.
    if cur["kind"] != "CXXThisExpr" {
        return false;
    }
    let begin = &member["range"]["begin"];
    let end = &member["range"]["end"];
    let (Some(start), Some(last)) = (begin["offset"].as_u64(), end["offset"].as_u64()) else {
        return false;
    };
    if cur["implicit"] == true {
        start == last
    } else {
        begin["tokLen"] == 4
            && start.checked_add(6) == Some(last)
            && cur["range"]["begin"]["offset"] == start
    }
}

fn member_path_inner(n: &Value) -> Option<String> {
    let n = strip_noop(n);
    if n["kind"] != "MemberExpr" || n["referencedMemberDecl"].as_str()?.is_empty() {
        return None;
    }
    if ty(n)?.contains("volatile") {
        return None;
    }
    let name = n["name"].as_str()?;
    let base = strip_noop(one(n)?);
    if n["isArrow"] == true {
        if is_this_receiver(base, n) {
            return Some(name.to_string());
        }
        return None;
    }
    let prefix = member_path_inner(base)?;
    if prefix.is_empty() {
        Some(name.to_string())
    } else if name.is_empty() {
        Some(prefix)
    } else {
        Some(format!("{prefix}.{name}"))
    }
}

fn member_path(n: &Value) -> Option<String> {
    let path = member_path_inner(n)?;
    (!path.is_empty()).then_some(path)
}

fn enum_field(n: &Value) -> Option<String> {
    if n["kind"] != "ImplicitCastExpr"
        || n["castKind"] != "LValueToRValue"
        || !enum_like_type(ty(n)?)
    {
        return None;
    }
    let value = strip_noop(one(n)?);
    let inner_ty = ty(value)?;
    if inner_ty.contains("volatile") || strip_top_const(inner_ty) != ty(n)? {
        return None;
    }
    member_path(value)
}

// A class parameter passed by value can modify the receiver or throw on
// destruction even if there is no statement in the body.
fn inert_parameter(p: &Value) -> bool {
    p["kind"] == "ParmVarDecl" && ty(p).is_some_and(|t| {
        value_type(t) || t.ends_with(" &") || t.ends_with(" &&")
    })
}

fn inert_parameter_with_enums(
    p: &Value,
    sig_param: Option<&str>,
    enum_types: &BTreeSet<String>,
) -> bool {
    if inert_parameter(p) {
        return true;
    }
    if p["kind"] != "ParmVarDecl" {
        return false;
    }
    let Some(t) = ty(p) else {
        return false;
    };
    if t.contains("volatile") {
        return false;
    }
    let matches_enum = |name: &str| {
        enum_types.contains(name)
            || name
                .split_once("::")
                .is_some_and(|(_, tail)| enum_types.contains(tail))
    };
    let base = normalize_anon(strip_tag_prefix(strip_top_const(t)));
    if let Some(sp) = sig_param {
        let sig_base = normalize_anon(strip_tag_prefix(strip_top_const(sp)));
        if matches_enum(&sig_base)
            && (same_qualified_name(&base, &sig_base) || same_qualified_name(&sig_base, &base))
        {
            return true;
        }
    } else if matches_enum(&base) {
        return true;
    }
    false
}

fn all_inert_params(params: &[Value], sig: &str, enum_types: &BTreeSet<String>) -> bool {
    let sig_params = canonical_param_types(sig).unwrap_or_default();
    params
        .iter()
        .enumerate()
        .all(|(i, p)| inert_parameter_with_enums(p, sig_params.get(i).copied(), enum_types))
}

fn copy_field(n: &Value, result_ty: &str) -> Option<String> {
    let n = strip_noop(n);
    if n["kind"] != "CXXConstructExpr" || n["constructionKind"] != "complete" {
        return None;
    }
    let ctor = n["ctorType"]["qualType"].as_str()?;
    let (param, suffix) = ctor.strip_prefix("void (const ")?.split_once(" &)")?;
    if !same_qualified_name(param, result_ty)
        || !matches!(suffix, " noexcept" | " noexcept(true)")
    {
        return None;
    }
    let arg = strip_noop(one(n)?);
    let arg_ty = ty(arg)?;
    if arg_ty.contains("volatile") || !same_qualified_name(strip_top_const(arg_ty), result_ty) {
        return None;
    }
    member_path(arg)
}

fn strip_comments(nodes: &[Value]) -> Cow<'_, [Value]> {
    let executable = |c: &&Value| {
        !matches!(
            c["kind"].as_str(),
            Some(
                "FullComment"
                    | "OverrideAttr"
                    | "FinalAttr"
                    | "AlwaysInlineAttr"
                    | "WarnUnusedResultAttr"
                    | "DeprecatedAttr"
            )
        )
    };
    // Borrow the common contiguous run, including bodies flanked by attributes.
    let mut span = 0..0;
    for (i, node) in nodes.iter().enumerate() {
        if executable(&node) {
            if span.is_empty() {
                span.start = i;
            } else if span.end != i {
                return Cow::Owned(nodes.iter().filter(executable).cloned().collect());
            }
            span.end = i + 1;
        }
    }
    Cow::Borrowed(&nodes[span])
}

fn negated_unsigned_field(n: &Value, record: &str) -> Option<(String, String)> {
    let n = strip_noop(n);
    if ty(n)? != "bool" {
        return None;
    }
    if n["kind"] == "UnaryOperator" && n["opcode"] == "!" {
        let cast = strip_noop(one(n)?);
        if cast["kind"] == "ImplicitCastExpr" && cast["castKind"] == "IntegralToBoolean" {
            let member = load_with(one(cast)?, unsigned_scalar)?;
            if member["kind"] == "MemberExpr"
                && member["isArrow"] == true
                && one(member)?["kind"] == "CXXThisExpr"
                && receiver_matches(member, record)
            {
                let decl_id = member["referencedMemberDecl"].as_str()?.to_owned();
                if !decl_id.is_empty() {
                    return Some((member["name"].as_str()?.to_owned(), decl_id));
                }
            }
        }
    }
    None
}

fn negated_bool_field(n: &Value, record: &str) -> Option<(String, String)> {
    let n = strip_noop(n);
    if ty(n)? != "bool" || n["kind"] != "UnaryOperator" || n["opcode"] != "!" {
        return None;
    }
    let member = load_with(one(n)?, |t| t == "bool")?;
    if member["kind"] == "MemberExpr"
        && member["isArrow"] == true
        && one(member)?["kind"] == "CXXThisExpr"
        && receiver_matches(member, record)
    {
        let decl_id = member["referencedMemberDecl"].as_str()?.to_owned();
        if !decl_id.is_empty() {
            return Some((member["name"].as_str()?.to_owned(), decl_id));
        }
    }
    None
}

fn conditional_set(body: &Value, record: &str) -> Option<Member> {
    if body["kind"] != "CompoundStmt" {
        return None;
    }
    let [if_stmt, else_ret] = children(body) else {
        return None;
    };
    if if_stmt["kind"] != "IfStmt" || else_ret["kind"] != "ReturnStmt" {
        return None;
    }
    let else_val = strip_noop(one(else_ret)?);
    if else_val["kind"] != "CXXBoolLiteralExpr" || else_val["value"] != false {
        return None;
    }
    let [cond, then_block] = children(if_stmt) else {
        return None;
    };
    let cond = strip_noop(cond);
    if cond["kind"] != "BinaryOperator" || cond["opcode"] != "&&" || ty(cond)? != "bool" {
        return None;
    }
    let [c1, c2] = children(cond) else {
        return None;
    };
    let ((zero_field, zero_id), (bool_field, bool_id)) =
        match (negated_unsigned_field(c1, record), negated_bool_field(c2, record)) {
            (Some(z), Some(b)) => (z, b),
            _ => match (negated_bool_field(c1, record), negated_unsigned_field(c2, record)) {
                (Some(b), Some(z)) => (z, b),
                _ => return None,
            },
        };
    if zero_field == bool_field || zero_id == bool_id || then_block["kind"] != "CompoundStmt" {
        return None;
    }
    let [assign, then_ret] = children(then_block) else {
        return None;
    };
    if assign["kind"] != "BinaryOperator" || assign["opcode"] != "=" {
        return None;
    }
    let [lhs, rhs] = children(assign) else {
        return None;
    };
    if lhs["kind"] != "MemberExpr"
        || lhs["isArrow"] != true
        || one(lhs)?["kind"] != "CXXThisExpr"
        || !receiver_matches(lhs, record)
        || lhs["name"].as_str()? != bool_field
        || lhs["referencedMemberDecl"].as_str()? != bool_id
        || ty(lhs)? != "bool"
    {
        return None;
    }
    let rhs = strip_noop(rhs);
    if rhs["kind"] != "CXXBoolLiteralExpr" || rhs["value"] != true {
        return None;
    }
    if then_ret["kind"] != "ReturnStmt" {
        return None;
    }
    let then_val = strip_noop(one(then_ret)?);
    if then_val["kind"] != "CXXBoolLiteralExpr" || then_val["value"] != true {
        return None;
    }
    Some(Member::ConditionalSet {
        zero_field,
        bool_field,
    })
}

pub fn lower(block: &TargetBlock, node: &Value) -> Option<Member> {
    lower_with_assignments(
        block,
        node,
        &BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        false,
        "",
    )
    .and_then(|cand| cand.sites.is_empty().then_some(cand.member))
}

fn split_qualified_member(q: &str) -> Option<(&str, &str)> {
    if let Some((record, _)) = q.rsplit_once("::operator ") {
        return Some((record, &q[record.len() + 2..]));
    }
    q.rsplit_once("::")
}

fn index_nested_record_fields(record: &Value, out: &mut BTreeMap<(String, String), String>) {
    let Some(owner) = record["name"].as_str() else {
        return;
    };
    // Clang 22 can omit desugaredQualType. An unqualified name
    // must already denote a nested type at the field declaration.
    let mut records = BTreeMap::new();
    for outer in children(record) {
        if outer["kind"] == "CXXRecordDecl"
            && outer["completeDefinition"] == true
            && outer["tagUsed"] != "union"
        {
            if let Some(name) = outer["name"].as_str().filter(|s| !s.is_empty()) {
                records.insert(name, outer);
                index_nested_record_fields(outer, out);
            }
        }
        if outer["kind"] != "FieldDecl" {
            continue;
        }
        let (Some(id), Some(spelling)) = (
            outer["id"].as_str(),
            outer["type"]["qualType"].as_str(),
        ) else {
            continue;
        };
        let name = strip_tag_prefix(strip_top_const(spelling));
        let Some(nested) = records.get(name) else {
            continue;
        };
        if let Some(canonical) = outer["type"]["desugaredQualType"].as_str() {
            if !same_qualified_atom(&format!("{owner}::{name}"), strip_top_const(canonical)) {
                continue;
            }
        }
        for field in children(nested).iter().filter(|f| f["kind"] == "FieldDecl") {
            let (Some(member), Some(raw)) = (field["name"].as_str(), ty(field)) else {
                continue;
            };
            let scalar = strip_top_const(raw);
            if !member.is_empty() && !raw.contains("volatile") && unsigned_scalar(scalar) {
                out.insert((id.to_owned(), member.to_owned()), scalar.to_owned());
            }
        }
    }
}

// Clang's filtered dump omits enclosing namespaces. Bind each nested
// record to an actual field of its enclosing primary template, keyed by
// the FieldDecl ID used by MemberExpr in this translation unit. Matching
// unqualified type names across declarations would also admit a template
// parameter that happens to have the same spelling.
fn index_nested_template_fields(node: &Value, out: &mut BTreeMap<(String, String), String>) {
    if matches!(
        node["kind"].as_str(),
        Some("ClassTemplateSpecializationDecl" | "ClassTemplatePartialSpecializationDecl")
    ) {
        return;
    }
    if node["kind"] == "ClassTemplateDecl" {
        for record in children(node)
            .iter()
            .filter(|r| r["kind"] == "CXXRecordDecl" && r["completeDefinition"] == true)
        {
            index_nested_record_fields(record, out);
        }
    }
    for child in children(node) {
        index_nested_template_fields(child, out);
    }
}

fn dependent_nested_unsigned_field(
    n: &Value,
    nested_fields: &BTreeMap<(String, String), String>,
) -> Option<(String, String)> {
    let cur = strip_noop(n);
    if cur["kind"] != "CXXDependentScopeMemberExpr" || cur["isArrow"] != false {
        return None;
    }
    let member = cur["member"].as_str().filter(|s| !s.is_empty())?;
    let base = one(cur)?;
    // Clang JSON omits the qualifier in obj.Base::field. Only accept a
    // single dot between the two names. Macro locations fail closed.
    let end = &base["range"]["end"];
    let dot = end["offset"]
        .as_u64()?
        .checked_add(end["tokLen"].as_u64()?)?;
    if dot.checked_add(1)? != cur["range"]["end"]["offset"].as_u64()?
        || base["kind"] != "MemberExpr"
        || base["isArrow"] != true
        || one(base)?["kind"] != "CXXThisExpr"
    {
        return None;
    }
    let outer_path = member_path(base)?;
    let id = base["referencedMemberDecl"].as_str()?;
    let field_ty = nested_fields.get(&(id.to_owned(), member.to_owned()))?;
    Some((format!("{outer_path}.{member}"), field_ty.clone()))
}

fn dependent_nested_compare(
    n: &Value,
    nested_fields: &BTreeMap<(String, String), String>,
) -> Option<Read> {
    let cur = strip_noop(n);
    let (op, a, b) = if cur["kind"] == "BinaryOperator" {
        let op = cur["opcode"].as_str()?;
        let [a, b] = children(cur) else {
            return None;
        };
        (op, a, b)
    } else if cur["kind"] == "CXXOperatorCallExpr" {
        let [callee, a, b] = children(cur) else {
            return None;
        };
        if callee["kind"] != "UnresolvedLookupExpr" {
            return None;
        }
        let op = match callee["name"].as_str()? {
            "operator==" => "==",
            "operator!=" => "!=",
            _ => return None,
        };
        (op, a, b)
    } else {
        return None;
    };
    if !matches!(op, "==" | "!=") {
        return None;
    }
    let (left, lt) = dependent_nested_unsigned_field(a, nested_fields)?;
    let (right, rt) = dependent_nested_unsigned_field(b, nested_fields)?;
    if lt != rt || left == right {
        return None;
    }
    Some(Read::CompareFields {
        left,
        right,
        op: op.into(),
    })
}

#[allow(clippy::too_many_arguments)]
fn lower_with_assignments(
    block: &TargetBlock,
    node: &Value,
    trivial: &BTreeSet<String>,
    enums: &BTreeMap<String, u128>,
    enum_types: &BTreeSet<String>,
    nested_fields: &BTreeMap<(String, String), String>,
    record_defaults: &BTreeMap<String, Initial>,
    empty_teardown: bool,
    owner_file: &str,
) -> Option<move_ctor::ExchangeCandidate> {
    let direct = |member: Member| move_ctor::ExchangeCandidate {
        member,
        sites: Vec::new(),
    };
    let kind = node["kind"].as_str()?;
    let node_name = node["name"].as_str()?;
    let block_name = split_qualified_member(&block.qualified_name)
        .map(|(_, name)| name)
        .unwrap_or(&block.qualified_name);
    let templated_ctor = kind == "CXXConstructorDecl" && !block.bind.template_context.is_empty();
    let templated_dtor = kind == "CXXDestructorDecl" && !block.bind.template_context.is_empty();
    let name_matches = if kind == "CXXConversionDecl" {
        node_name.starts_with("operator ") && block_name.starts_with("operator ")
    } else if templated_ctor || templated_dtor {
        node_name == block_name
            || strip_template_args(node_name) == strip_template_args(block_name)
    } else {
        node_name == block_name
    };
    if node["isImplicit"] == true
        || (!matches!(kind, "CXXMethodDecl" | "CXXConversionDecl" | "FunctionDecl")
            && !templated_ctor
            && !templated_dtor
            && node["mangledName"].as_str()?.is_empty())
        || !name_matches
    {
        return None;
    }
    match kind {
        "FunctionDecl" => {
            let executable = strip_comments(children(node));
            lower_stateless_return(block, &executable, enums, enum_types).map(direct)
        }
        "CXXMethodDecl" | "CXXConversionDecl" => {
            let executable = strip_comments(children(node));
            if block.bind.qualifiers.is_static {
                return lower_stateless_return(block, &executable, enums, enum_types).map(direct);
            }
            let (result_ty, signature) = split_signature(&block.bind.canonical_signature)?;
            let templated = !block.bind.template_context.is_empty();
            if kind == "CXXMethodDecl" && result_ty == "void" {
                let record = block.qualified_name.rsplit_once("::")?.0;
                if let Some((body, params)) = executable.split_last() {
                    if body["kind"] == "CompoundStmt"
                        && children(body).is_empty()
                        && all_inert_params(params, &block.bind.canonical_signature, enum_types)
                    {
                        return Some(direct(Member::NoOp));
                    }
                }
                return setter_with_enums(
                    &executable,
                    record,
                    false,
                    templated,
                    trivial,
                    enums,
                    nested_fields,
                )
                .or_else(|| update_fields(&executable, record, templated))
                .map(direct)
                .or_else(|| {
                    (!block.bind.qualifiers.is_const)
                        .then(|| {
                            move_ctor::extract_swap_field(
                                &executable,
                                record,
                                false,
                                templated,
                                owner_file,
                            )
                            .or_else(|| {
                                move_ctor::extract_move_assign(
                                    &executable,
                                    record,
                                    false,
                                    templated,
                                    owner_file,
                                )
                            })
                        })
                        .flatten()
                });
            }
            if kind == "CXXMethodDecl" && lvalue_ref_type(result_ty) {
                let record = block.qualified_name.rsplit_once("::")?.0;
                let self_ret_ok = same_ref_target_type(record, result_ty)
                    || (templated
                        && result_ty
                            .strip_suffix(" &")
                            .and_then(|r| strip_template_args(r.trim_start_matches("const ")))
                            .is_some_and(|stripped| {
                                same_qualified_name(record, &stripped)
                                    || same_qualified_name(&stripped, record)
                            }));
                if same_ref_target_type(record, result_ty) {
                    if let Some(fluent) = setter_with_enums(
                        &executable,
                        record,
                        true,
                        templated,
                        trivial,
                        enums,
                        nested_fields,
                    ) {
                        return Some(direct(fluent));
                    }
                }
                if self_ret_ok && !block.bind.qualifiers.is_const {
                    if let Some(cand) = move_ctor::extract_swap_field(
                        &executable,
                        record,
                        true,
                        templated,
                        owner_file,
                    )
                    .or_else(|| {
                        move_ctor::extract_move_assign(
                            &executable,
                            record,
                            true,
                            templated,
                            owner_file,
                        )
                    }) {
                        return Some(cand);
                    }
                }
                if executable.len() >= 2 {
                    if let Some((body, params)) = executable.split_last() {
                        if self_ret_ok
                            && all_inert_params(params, &block.bind.canonical_signature, enum_types)
                        {
                            if let Some(ret) = single_return_stmt(body) {
                                if is_return_deref_this(ret, record, templated) {
                                    return Some(direct(Member::Getter(Read::SelfRef)));
                                }
                            }
                        }
                    }
                }
            }
            if kind == "CXXMethodDecl" && !block.bind.qualifiers.is_const && value_type(result_ty) {
                let record = split_qualified_member(&block.qualified_name)?.0;
                if let Some(cand) = move_ctor::extract_exchange_field(
                    &executable,
                    record,
                    result_ty,
                    templated,
                    owner_file,
                ) {
                    return Some(cand);
                }
            }
            if kind == "CXXMethodDecl" && executable.len() >= 2 {
                if executable.len() == 2
                    && result_ty == "bool"
                    && executable[0]["kind"] == "ParmVarDecl"
                {
                    let body = &executable[1];
                    if let Some(ret) = single_return_stmt(body) {
                        if let Some(expression) = one(ret) {
                            let record = block.qualified_name.rsplit_once("::")?.0;
                            let templated = !block.bind.template_context.is_empty();
                            if let Some(cmp) =
                                member_eq_param(expression, &executable[0], record, templated)
                            {
                                return Some(direct(Member::Getter(cmp)));
                            }
                        }
                    }
                }
                return lower_stateless_return(block, &executable, enums, enum_types).map(direct);
            }
            if executable.len() != 1 || !signature.starts_with(')') {
                return None;
            }
            let body = &executable[0];
            let record = split_qualified_member(&block.qualified_name)?.0;
            let templated = !block.bind.template_context.is_empty();
            if kind == "CXXMethodDecl"
                && result_ty == "bool"
                && !templated
                && !block.bind.qualifiers.is_const
                && node["virtual"] != true
            {
                if let Some(cs) = conditional_set(body, record) {
                    return Some(direct(cs));
                }
            }
            if kind == "CXXMethodDecl" && value_type(result_ty) {
                if let Some(cond_deref) =
                    if_nonnull_deref_member(body, result_ty, record, templated)
                {
                    return Some(direct(Member::Getter(cond_deref)));
                }
            }
            let ret = single_return_stmt(body)?;
            let expression = one(ret)?;
            let ast_result_ty = ty(node).and_then(|t| split_signature(t).map(|(r, _)| r));
            if lvalue_ref_type(result_ty) {
                if let Some(path) =
                    deref_raw_ptr_field(expression, result_ty, ast_result_ty, templated)
                {
                    if has_this(expression) && receiver_matches_mode(expression, record, templated) {
                        return Some(direct(Member::Getter(Read::DerefField(path))));
                    }
                }
                let expr_ty = ty(expression)?;
                let type_ok = if templated {
                    // A typedef can be spelled on the method and expanded
                    // on its field. Compare both spellings at the same level,
                    // allowing zero-cost const qualification on reference members.
                    let referent = ast_result_ty?.strip_suffix(" &")?;
                    let ref_nc = referent.strip_prefix("const ");
                    let qual = expression["type"]["qualType"].as_str();
                    !expr_ty.contains("volatile")
                        && (referent == expr_ty
                            || qual == Some(referent)
                            || ref_nc.is_some_and(|r| expr_ty == r || qual == Some(r)))
                } else {
                    same_ref_target_type(expr_ty, result_ty)
                        || ast_result_ty
                            .and_then(|art| art.strip_suffix(" &"))
                            .is_some_and(|ast_ref| {
                                let qual = expression["type"]["qualType"].as_str();
                                !expr_ty.contains("volatile")
                                    && !ast_ref.contains("volatile")
                                    && match ast_ref.strip_prefix("const ") {
                                        Some(ast_name) => {
                                            result_ty.starts_with("const ")
                                                && (expr_ty == ast_ref
                                                    || qual == Some(ast_ref)
                                                    || expr_ty == ast_name
                                                    || qual == Some(ast_name))
                                        }
                                        None => {
                                            !result_ty.starts_with("const ")
                                                && (expr_ty == ast_ref || qual == Some(ast_ref))
                                        }
                                    }
                            })
                };
                if !type_ok {
                    return None;
                }
                if is_return_deref_this(ret, record, templated) {
                    return Some(direct(Member::Getter(Read::SelfRef)));
                }
                if !has_this(expression) || !receiver_matches_mode(expression, record, templated) {
                    return None;
                }
                if let Some((ptr, member, _)) = deref_member_lvalue(expression) {
                    return Some(direct(Member::Getter(Read::DerefMemberField {
                        ptr,
                        member,
                    })));
                }
                return Some(direct(Member::Getter(Read::RefField(member_path(
                    expression,
                )?))));
            }
            if templated && value_type(result_ty) && !scalar(result_ty) {
                if !has_this(expression) && is_nullptr_literal(expression) {
                    return Some(direct(Member::Getter(Read::NullPtr)));
                }
                // Concrete non-dependent `&self.field` in a class template (Clang has
                // already resolved built-in UnaryOperator "&" vs overloaded operator&).
                if !result_ty.contains("type-parameter-")
                    && !result_ty.contains("<dependent")
                    && has_this(expression)
                    && receiver_matches_mode(expression, record, true)
                {
                    if let Some(path) = addr_of_field(expression, result_ty) {
                        return Some(direct(Member::Getter(Read::AddrOfField(path))));
                    }
                }
                let mut expr = strip_noop(expression);
                if expr["kind"] == "ImplicitCastExpr" && expr["castKind"] == "NoOp" {
                    if let (Some(inner), Some(outer_ty)) = (one(expr), ty(expr)) {
                        if ty(inner).is_some_and(|it| same_pointer_return(it, outer_ty)) {
                            expr = strip_noop(inner);
                        }
                    }
                }
                let ptr_field = if expr["kind"] == "MemberExpr" {
                    ty(expr)
                        .filter(|t| ast_result_ty.is_some_and(|art| same_pointer_return(t, art)))
                        .and_then(|_| member_path(expr))
                } else {
                    load_with(expr, |t| value_type(t) && !scalar(t))
                        .filter(|_| {
                            ty(expr).is_some_and(|t| {
                                ast_result_ty.is_some_and(|art| {
                                    // Clang emitted an actual pointer load. One spelling
                                    // can omit the namespace if the other exactly matches
                                    // the canonical result. Never do this on a dependent
                                    // MemberExpr with a deferred conversion.
                                    same_pointer_return(t, art)
                                        || (t == result_ty && same_value_type(art, result_ty))
                                        || (art == result_ty && same_value_type(t, result_ty))
                                })
                            })
                        })
                        .and_then(member_path)
                };
                if let Some(field) = ptr_field {
                    if has_this(expression) && receiver_matches_mode(expression, record, true) {
                        return Some(direct(Member::Getter(Read::Field(field))));
                    }
                }
                return None;
            }
            if templated && result_ty == "bool" {
                if let Some(cmp) = dependent_pointer_compare(expression, enums) {
                    if has_this(expression) && receiver_matches_mode(expression, record, true) {
                        return Some(direct(Member::Getter(cmp)));
                    }
                }
            }
            if copyable_value_type(result_ty) {
                let expr_ty = ty(expression)?;
                if !(same_qualified_name(expr_ty, result_ty)
                    || same_qualified_name(result_ty, expr_ty))
                {
                    return None;
                }
                if enum_like_type(result_ty) && !has_this(expression) {
                    if let Some(v) = enum_const_direct(expression, enums) {
                        return Some(direct(Member::Getter(Read::Constant {
                            value: v,
                            is_bool: false,
                        })));
                    }
                }
                if !has_this(expression) || !receiver_matches_mode(expression, record, templated) {
                    return None;
                }
                if enum_like_type(result_ty) {
                    if let Some(field) = enum_field(expression) {
                        return Some(direct(Member::Getter(Read::EnumField(field))));
                    }
                }
                if let Some((ptr, member)) = deref_member_copy(expression, result_ty) {
                    return Some(direct(Member::Getter(Read::DerefMemberField {
                        ptr,
                        member,
                    })));
                }
                return Some(direct(Member::Getter(Read::CopyField(copy_field(
                    expression, result_ty,
                )?))));
            }
            if value_type(result_ty)
                && !scalar(result_ty)
                && has_this(expression)
                && receiver_matches_mode(expression, record, templated)
            {
                if let Some(path) = addr_of_field(expression, result_ty) {
                    return Some(direct(Member::Getter(Read::AddrOfField(path))));
                }
            }
            if templated && scalar(result_ty) {
                if let Some((path, field_ty)) = raw_scalar_member(expression) {
                    if field_ty == result_ty
                        && has_this(expression)
                        && receiver_matches_mode(expression, record, true)
                    {
                        return Some(direct(Member::Getter(Read::Field(path))));
                    }
                }
                if unsigned_scalar(result_ty) {
                    if let Some((path, field_ty)) =
                        dependent_nested_unsigned_field(expression, nested_fields)
                    {
                        if field_ty == result_ty
                            && has_this(expression)
                            && receiver_matches_mode(expression, record, true)
                        {
                            return Some(direct(Member::Getter(Read::Field(path))));
                        }
                    }
                }
                if result_ty == "bool" {
                    if let Some(cmp) = dependent_nested_compare(expression, nested_fields) {
                        if has_this(expression) && receiver_matches_mode(expression, record, true) {
                            return Some(direct(Member::Getter(cmp)));
                        }
                    }
                }
            }
            if unsigned_scalar(result_ty)
                && has_this(expression)
                && receiver_matches_mode(expression, record, templated)
            {
                if let Some(path) = widening_unsigned_field(expression, result_ty) {
                    return Some(direct(Member::Getter(Read::Field(path))));
                }
            }
            if result_ty == "bool"
                && has_this(expression)
                && receiver_matches_mode(expression, record, templated)
            {
                if let Some(cmp) = deref_member_compare_const(expression, enums) {
                    return Some(direct(Member::Getter(cmp)));
                }
            }
            let expr_ty = ty(expression)?;
            if !(same_value_type(expr_ty, result_ty) || same_value_type(result_ty, expr_ty)) {
                return None;
            }
            if result_ty == "const char *"
                && cond_string_literal_ptr(expression, enums, record, templated)
            {
                return Some(direct(Member::Getter(Read::NonNullStringLiteral)));
            }
            if value_type(result_ty)
                && !scalar(result_ty)
                && !has_this(expression)
                && is_nullptr_literal(expression)
            {
                return Some(direct(Member::Getter(Read::NullPtr)));
            }
            if value_type(result_ty)
                && !scalar(result_ty)
                && has_this(expression)
                && receiver_matches_mode(expression, record, templated)
            {
                if let Some(path) = array_decay_field(expression, result_ty) {
                    return Some(direct(Member::Getter(Read::Field(path))));
                }
            }
            if value_type(result_ty)
                && has_this(expression)
                && receiver_matches_mode(expression, record, templated)
            {
                if let Some(lval) = load_with(expression, value_type) {
                    if let Some((ptr, member, _)) = deref_member_lvalue(lval) {
                        return Some(direct(Member::Getter(Read::DerefMemberField {
                            ptr,
                            member,
                        })));
                    }
                }
            }
            let lowered = read_with_enums(expression, enums)?;
            if matches!(lowered, Read::Constant { .. }) {
                if has_this(expression) {
                    return None;
                }
                return Some(direct(Member::Getter(lowered)));
            }
            // Require the actual receiver even when a symbol is emitted.
            // This also binds non-dependent reads in template definitions.
            if !has_this(expression) || !receiver_matches_mode(expression, record, templated) {
                return None;
            }
            Some(direct(Member::Getter(lowered)))
        }
        "CXXConstructorDecl" => {
            if block.bind.qualifiers.is_static || node["explicitlyDeleted"] == true {
                return None;
            }
            let executable = strip_comments(children(node));
            let record = block
                .qualified_name
                .rsplit_once("::")
                .map(|(r, _)| r)
                .unwrap_or("");
            let templated = !block.bind.template_context.is_empty();
            if node["explicitlyDefaulted"] == "default" && executable.is_empty() {
                return (!record_defaults.is_empty()).then(|| {
                    direct(Member::Constructor {
                        parameters: Vec::new(),
                        fields: record_defaults.clone(),
                    })
                });
            }
            move_ctor::extract(&executable, owner_file).or_else(|| {
                constructor_with_enums(&executable, record, templated, enums, record_defaults)
                    .map(direct)
            })
        }
        "CXXDestructorDecl" => {
            if block.bind.qualifiers.is_static {
                return None;
            }
            cleanup_with(node, empty_teardown).map(direct)
        }
        _ => None,
    }
}

fn update_loc(loc: &Value, cur_file: &mut String, cur_line: &mut Option<u64>) {
    if let Some(f) = loc["file"].as_str() {
        cur_file.clear();
        cur_file.push_str(f);
    }
    if let Some(l) = loc["line"].as_u64() {
        *cur_line = Some(l);
    }
}

pub(super) struct PendingExchange {
    pub(super) member: Member,
    pub(super) owner_file: String,
    pub(super) sites: Vec<(String, u64)>,
}

#[derive(Default)]
struct Extraction {
    constructors: BTreeMap<String, CompleteConstructor>,
    forwards: primary::Forwards,
    dispatch: BTreeMap<String, Option<dispatch::Candidate>>,
    primary: BTreeMap<String, Option<primary::Operation>>,
    found: BTreeMap<String, Member>,
    pending_exchange: BTreeMap<String, PendingExchange>,
    seen: BTreeSet<String>,
    poisoned: BTreeSet<String>,
    trivial: BTreeSet<String>,
    enums: BTreeMap<String, u128>,
    enum_types: BTreeSet<String>,
    nested_fields: BTreeMap<(String, String), String>,
}

#[allow(clippy::too_many_arguments)]
fn walk_decl(
    n: &Value,
    parent: primary::Parent<'_>,
    root: &Path,
    in_specialization: bool,
    skip_decls: bool,
    record_defaults: &BTreeMap<String, Initial>,
    empty_teardown: bool,
    cur_file: &mut String,
    cur_line: &mut Option<u64>,
    wanted: &BTreeMap<(PathBuf, u64, u64, u64), Option<&TargetBlock>>,
    state: &mut Extraction,
) {
    let loc = &n["loc"];
    update_loc(loc, cur_file, cur_line);
    if !skip_decls
        && n["isImplicit"] != true
        && matches!(
            n["kind"].as_str(),
            Some(
                "CXXMethodDecl"
                    | "CXXConversionDecl"
                    | "CXXConstructorDecl"
                    | "CXXDestructorDecl"
                    | "FunctionDecl"
            )
        )
    {
        let path = Path::new(cur_file.as_str());
        if path.starts_with(root) {
            if let (Some(line), Some(col), Some(offset)) = (
                loc["line"].as_u64().or(*cur_line),
                loc["col"].as_u64(),
                loc["offset"].as_u64(),
            ) {
                if let Some(Some(block)) = wanted.get(&(path.to_owned(), line, col, offset)) {
                    let id = &block.bind.id;
                    if block.bind.ownership.as_deref() == Some("declaration") {
                        // Any duplicate at the same location invalidates
                        // declaration evidence, even if both look identical.
                        state.dispatch.entry(id.clone()).and_modify(|v| *v = None)
                            .or_insert_with(|| {
                                if in_specialization {
                                    None
                                } else {
                                    dispatch::Candidate::check(parent, block, n)
                                }
                            });
                    } else if !state.poisoned.contains(id) {
                        let has_body = children(n).iter().any(|c| c["kind"] == "CompoundStmt");
                        if !(in_specialization
                            && !block.bind.template_context.is_empty()
                            && !has_body)
                        {
                            let owner_rel = path
                                .strip_prefix(root)
                                .ok()
                                .map(|p| p.to_string_lossy().replace('\\', "/"))
                                .unwrap_or_default();
                            let cand = lower_with_assignments(
                                block,
                                n,
                                &state.trivial,
                                &state.enums,
                                &state.enum_types,
                                &state.nested_fields,
                                record_defaults,
                                empty_teardown,
                                &owner_rel,
                            );
                            let direct_member = cand
                                .as_ref()
                                .filter(|c| c.sites.is_empty())
                                .map(|c| &c.member);
                            if !in_specialization && !block.bind.template_context.is_empty() {
                                // Even agreeing duplicate primary declarations are
                                // ambiguous. Continue walking location deltas.
                                state
                                    .primary
                                    .entry(id.clone())
                                    .and_modify(|read| *read = None)
                                    .or_insert_with(|| {
                                        direct_member.and_then(|m| {
                                            primary::Operation::check(parent, block, n, m)
                                        })
                                    });
                            }
                            if state.seen.insert(id.clone()) {
                                match cand {
                                    Some(c) if c.sites.is_empty() => {
                                        if !in_specialization
                                            && matches!(c.member, Member::Constructor { .. })
                                        {
                                            if let Some(proof) = CompleteConstructor::check(
                                                parent, block, n, &c.member,
                                            ) {
                                                state.constructors.insert(id.clone(), proof);
                                            }
                                        }
                                        state.found.insert(id.clone(), c.member);
                                    }
                                    Some(c) => {
                                        state.pending_exchange.insert(
                                            id.clone(),
                                            PendingExchange {
                                                member: c.member,
                                                owner_file: owner_rel,
                                                sites: c.sites,
                                            },
                                        );
                                    }
                                    None => {
                                        state.poisoned.insert(id.clone());
                                    }
                                }
                            } else {
                                let matches_prev = match (&cand, state.found.get(id), state.pending_exchange.get(id)) {
                                    (Some(c), Some(prev), None) => c.sites.is_empty() && c.member == *prev,
                                    (Some(c), None, Some(prev)) => !c.sites.is_empty() && c.member == prev.member && c.sites == prev.sites,
                                    _ => false,
                                };
                                if block.bind.template_context.is_empty() || !matches_prev {
                                    state.poisoned.insert(id.clone());
                                    state.found.remove(id);
                                    state.pending_exchange.remove(id);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    update_loc(&n["range"]["begin"], cur_file, cur_line);
    update_loc(&n["range"]["end"], cur_file, cur_line);
    let child_spec = in_specialization
        || matches!(
            n["kind"].as_str(),
            Some("ClassTemplateSpecializationDecl" | "ClassTemplatePartialSpecializationDecl")
        );
    let owner = if !in_specialization && matches!(parent, primary::Parent::Other) {
        state.forwards.owner(n)
    } else {
        None
    };
    let child_parent = owner.as_deref().map_or(parent, primary::Parent::Outer).descend(n);
    let child_defaults = record_default_inits(n, &state.enums);
    let child_empty_teardown = has_empty_teardown(n);
    let is_lambda_expr = n["kind"] == "LambdaExpr";
    for child in children(n) {
        // Clang dumps a LambdaExpr's body both under its CXXRecordDecl's operator()
        // CXXMethodDecl and again as a direct CompoundStmt child. Still walk locations
        // so Clang's delta-encoded file/line cursor stays exact, without re-visiting
        // duplicate nested declarations.
        let child_skip = skip_decls || (is_lambda_expr && child["kind"] == "CompoundStmt");
        walk_decl(
            child,
            child_parent,
            root,
            child_spec,
            child_skip,
            &child_defaults,
            child_empty_teardown,
            cur_file,
            cur_line,
            wanted,
            state,
        );
    }
}

fn inspect_chunk(
    root: &Path,
    part: &str,
    files: &BTreeMap<PathBuf, crate::ast_json::OffsetIndex>,
    wanted: &BTreeMap<(PathBuf, u64, u64, u64), Option<&TargetBlock>>,
    state: &mut Extraction,
) -> Result<(), serde_json::Error> {
    let Some((_, rest)) = part.split_once("\"file\": \"") else {
        return Ok(());
    };
    let Some((f, _)) = rest.split_once('"') else {
        return Ok(());
    };
    let path = Path::new(f);
    let selected = files.get(path).is_some_and(|offsets| offsets.matches(part));
    // The copied record or enum may live in another header with no target of its own.
    // Ignore unsupported unrelated declarations and leave their IDs unknown.
    let has_default = path.starts_with(root)
        && part.contains(r#""copyAssign": {"#)
        && part.contains(r#""name": "operator=""#)
        && part.contains(r#""explicitlyDefaulted": "default""#);
    let has_enum = path.starts_with(root) && part.contains(r#""kind": "EnumDecl""#);
    let has_template =
        files.contains_key(path) && part.contains(r#""kind": "ClassTemplateDecl""#);
    if !selected && !has_default && !has_enum && !has_template {
        return Ok(());
    }
    let decl = match crate::ast_json::declaration(part) {
        Err(_) if !selected => return Ok(()),
        result => result?,
    };
    if has_default {
        index_trivial_assignments(&decl, &mut state.trivial);
    }
    if has_enum || selected {
        let mut scope = Vec::new();
        index_enum_constants(&decl, &mut scope, &mut state.enums, &mut state.enum_types);
    }
    if has_template || selected {
        index_nested_template_fields(&decl, &mut state.nested_fields);
        state.forwards.index(&decl);
    }
    if !selected {
        return Ok(());
    }
    let Some(file) = decl["loc"]["file"].as_str() else {
        return Ok(());
    };
    if !Path::new(file).starts_with(root) {
        return Ok(());
    }
    let mut cur_file = file.to_owned();
    let mut cur_line = decl["loc"]["line"].as_u64();
    let empty_defaults = BTreeMap::new();
    walk_decl(
        &decl,
        primary::Parent::Other,
        root,
        false,
        false,
        &empty_defaults,
        false,
        &mut cur_file,
        &mut cur_line,
        wanted,
        state,
    );
    Ok(())
}

/// Stream Clang `-ast-dump=json` output one top-level declaration at a time
/// without retaining the full dump in memory.
pub fn extract_from_reader<R: BufRead>(
    root: &Path,
    reader: R,
    targets: &[&TargetBlock],
) -> Result<BTreeMap<String, Member>, std::io::Error> {
    Ok(extract_with_primary_methods(root, reader, targets)?.members)
}

#[derive(Default)]
pub struct MemberBatch {
    aliases: BTreeMap<String, dispatch::Candidate>,
    canonical_reads: BTreeMap<String, primary::CanonicalReadCandidate>,
    pending_exchange: BTreeMap<String, PendingExchange>,
    pub constructors: BTreeMap<String, CompleteConstructor>,
    pub dispatch: BTreeMap<String, PureVirtual>,
    pub members: BTreeMap<String, Member>,
    pub primary: BTreeMap<String, PrimaryRead>,
    pub empty: BTreeMap<String, PrimaryEmpty>,
    pub boolean: BTreeMap<String, PrimaryBoolean>,
}

/// Incremental top-level AST chunk extractor for member projections, constructors,
/// and pure-virtual dispatch declarations. Allows callers to share a single Clang
/// `-ast-dump=json` stream across multiple extractors.
pub struct MemberExtractor<'a> {
    root: &'a Path,
    wanted: BTreeMap<(PathBuf, u64, u64, u64), Option<&'a TargetBlock>>,
    files: BTreeMap<PathBuf, crate::ast_json::OffsetIndex>,
    state: Extraction,
}

impl<'a> MemberExtractor<'a> {
    pub fn new(root: &'a Path, targets: &[&'a TargetBlock]) -> Self {
        let mut wanted = BTreeMap::new();
        for t in targets {
            let loc = &t.bind.owner;
            if let (Some(col), Some(offset)) = (loc.column, loc.offset) {
                wanted
                    .entry((root.join(&loc.file), loc.line as u64, col, offset))
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(*t));
            }
        }
        let files = crate::ast_json::OffsetIndex::by_file(wanted.iter().filter_map(
            |((path, _, _, offset), slot)| slot.as_ref().map(|_| (path.as_path(), *offset)),
        ))
        .into_iter()
        .map(|(path, offsets)| (path.to_path_buf(), offsets))
        .collect();
        Self {
            root,
            wanted,
            files,
            state: Extraction::default(),
        }
    }

    pub fn feed_chunk(&mut self, part: &str) -> std::io::Result<()> {
        inspect_chunk(self.root, part, &self.files, &self.wanted, &mut self.state)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
    }

    pub fn finish(mut self) -> MemberBatch {
        let mut primary = BTreeMap::new();
        let mut canonical_reads = BTreeMap::new();
        let mut empty = BTreeMap::new();
        let mut boolean = BTreeMap::new();
        for (id, op) in self.state.primary {
            if !self.state.found.contains_key(&id) {
                continue;
            }
            match op {
                Some(primary::Operation::Canonical(pending)) => {
                    canonical_reads.insert(id, *pending);
                }
                Some(primary::Operation::Read(read)) => {
                    primary.insert(id, read);
                }
                Some(primary::Operation::Boolean(method)) => {
                    boolean.insert(id, method);
                }
                Some(primary::Operation::Empty(method)) => {
                    empty.insert(id, method);
                }
                None => {}
            }
        }
        self.state
            .constructors
            .retain(|id, _| self.state.found.contains_key(id));
        let mut dispatch = BTreeMap::new();
        let mut aliases = BTreeMap::new();
        for (id, candidate) in self.state.dispatch {
            if let Some(candidate) = candidate {
                match candidate.split() {
                    Ok(declaration) => {
                        dispatch.insert(id, declaration);
                    }
                    Err(pending) => {
                        aliases.insert(id, *pending);
                    }
                }
            }
        }
        MemberBatch {
            constructors: self.state.constructors,
            dispatch,
            aliases,
            canonical_reads,
            pending_exchange: self.state.pending_exchange,
            members: self.state.found,
            primary,
            empty,
            boolean,
        }
    }
}

/// Retain template evidence only for declarations that survived the full
/// stream's ambiguity and specialization checks.
pub fn extract_with_primary_methods<R: BufRead>(
    root: &Path,
    mut reader: R,
    targets: &[&TargetBlock],
) -> std::io::Result<MemberBatch> {
    let mut extractor = MemberExtractor::new(root, targets);
    let mut chunk = String::new();
    loop {
        let start = chunk.len();
        if reader.read_line(&mut chunk)? == 0 {
            break;
        }
        let line = &chunk[start..];
        if line == "}\n" || line == "}" {
            extractor.feed_chunk(&chunk)?;
            chunk.clear();
        }
    }
    if !chunk.trim().is_empty() {
        extractor.feed_chunk(&chunk)?;
    }
    Ok(extractor.finish())
}

/// The namespace filter produces a stream of separate JSON objects. Decode
/// one declaration at a time and retain only selected source locations.
pub fn extract(
    root: &Path,
    ast: &str,
    targets: &[&TargetBlock],
) -> Result<BTreeMap<String, Member>, serde_json::Error> {
    let mut extractor = MemberExtractor::new(root, targets);
    for part in ast.split_inclusive("\n}\n") {
        inspect_chunk(
            extractor.root,
            part,
            &extractor.files,
            &extractor.wanted,
            &mut extractor.state,
        )?;
    }
    Ok(extractor.state.found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn strip_comments_borrows_contiguous_children_and_preserves_order_across_gaps() {
        let nodes = [
            json!({"kind": "FullComment"}),
            json!({"kind": "ParmVarDecl"}),
            json!({"kind": "CompoundStmt", "inner": [{"kind": "FullComment"}]}),
            json!({"kind": "FinalAttr"}),
            json!({"kind": "OverrideAttr"}),
            json!({}),
            json!({"kind": "UnknownAttr"}),
        ];
        assert!(matches!(strip_comments(&nodes[3..5]), Cow::Borrowed([])));
        let Cow::Borrowed(body) = strip_comments(&nodes[..5]) else {
            panic!("contiguous children should not be cloned");
        };
        assert!(std::ptr::eq(body, &nodes[1..3]));
        assert_eq!(
            strip_comments(&nodes).as_ref(),
            [
                nodes[1].clone(),
                nodes[2].clone(),
                nodes[5].clone(),
                nodes[6].clone()
            ]
        );
    }

    #[test]
    fn member_reader_rejects_invalid_utf8_even_in_unselected_chunks() {
        let reader = std::io::BufReader::with_capacity(1, &b"{\n}\n{\n\xff\n}"[..]);
        let err = extract_from_reader(Path::new("/"), reader, &[]).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    }

    #[test]
    fn booleans_reject_effectful_rhs_and_unrelated_receivers() {
        let value = json!({"kind":"ImplicitCastExpr","type":{"qualType":"bool"},"castKind":"LValueToRValue",
            "inner":[{"kind":"MemberExpr","type":{"qualType":"const bool"},"isArrow":true,
            "name":"valid","referencedMemberDecl":"id","inner":[{"kind":"CXXThisExpr","type":{"qualType":"const packet *"}}]}]});
        let mut test = json!({"kind":"BinaryOperator","type":{"qualType":"bool"},"opcode":"||","inner":[value,value]});
        assert!(matches!(predicate(&test), Some(Predicate::Or(..))));
        assert!(receiver_matches(&test, "packet"));
        assert!(!receiver_matches(&test, "other"));
        test["inner"][1]["kind"] = json!("CallExpr");
        assert!(predicate(&test).is_none());
    }
    #[test]
    fn cleanup_checks_the_receiver_and_rejects_extra_calls() {
        let mut body = json!({"inner":[{"kind":"CompoundStmt","inner":[
            {"kind":"CXXMemberCallExpr","inner":[{"kind":"MemberExpr","name":"release","isArrow":true,"inner":[{"kind":"CXXThisExpr"}]}]}
        ]}]});
        assert_eq!(
            cleanup(&body),
            Some(Member::Cleanup {
                callee: "release".into(),
                unless_minus_one: None
            })
        );
        let calls = body["inner"][0]["inner"].as_array_mut().unwrap();
        calls.push(calls[0].clone());
        assert!(cleanup(&body).is_none());
        body["inner"][0]["inner"].as_array_mut().unwrap().pop();
        body["inner"][0]["inner"][0]["inner"][0]["inner"][0]["kind"] = json!("DeclRefExpr");
        assert!(cleanup(&body).is_none());
    }

    #[test]
    fn reads_require_this_and_no_conversion_or_effects() {
        let mut x = json!({"kind":"ImplicitCastExpr","castKind":"LValueToRValue","type":{"qualType":"unsigned int"},"inner":[{"kind":"MemberExpr","name":"bits","referencedMemberDecl":"id","type":{"qualType":"const unsigned int"},"isArrow":true,"inner":[{"kind":"CXXThisExpr"}]}]});
        assert_eq!(read(&x), Some(Read::Field("bits".into())));
        for (path, value) in [
            ("/inner/0/type/qualType", "volatile unsigned int"),
            ("/inner/0/inner/0/kind", "CallExpr"),
            ("/castKind", "IntegralCast"),
        ] {
            let mut y = x.clone();
            *y.pointer_mut(path).unwrap() = json!(value);
            assert!(read(&y).is_none());
        }
        x["inner"]
            .as_array_mut()
            .unwrap()
            .push(json!({"kind":"ExprWithCleanups"}));
        assert!(read(&x).is_none());
    }

    #[test]
    fn converted_literals_require_a_value_preserving_cast() {
        for (ty, max) in [
            ("char", 127u128), ("signed char", 127), ("unsigned char", 255),
            ("short", 32767), ("unsigned short", 65535),
            ("unsigned int", 65535), ("unsigned long", 4294967295),
        ] {
            let mut cast = json!({"kind":"ImplicitCastExpr","castKind":"IntegralCast",
                "type":{"qualType":ty},"inner":[{"kind":"IntegerLiteral",
                "type":{"qualType":"unsigned long long"},"value":max.to_string()}]});
            assert_eq!(integer_literal(&cast), Some(max));
            assert_eq!(parse_initial(&cast, ty, &[]), Some(Initial::Literal(max)));
            cast["inner"][0]["value"] = json!((max + 1).to_string());
            assert!(read(&cast).is_none());
            assert!(parse_initial(&cast, ty, &[]).is_none());
            cast["inner"][0]["kind"] = json!("ConstantExpr");
            assert!(integer_literal(&cast).is_none());
        }
    }

    #[test]
    fn compares_masks_constants_and_setters_validate_types_and_receivers() {
        let u_field = json!({"kind":"ImplicitCastExpr","castKind":"LValueToRValue","type":{"desugaredQualType":"unsigned long"},
            "inner":[{"kind":"MemberExpr","name":"_id","referencedMemberDecl":"id","type":{"desugaredQualType":"const unsigned long"},"isArrow":true,
            "inner":[{"kind":"CXXThisExpr","type":{"qualType":"const conn *"}}]}]});
        let eq0 = json!({"kind":"BinaryOperator","opcode":"==","type":{"qualType":"bool"},
            "inner":[u_field, {"kind":"ImplicitCastExpr","castKind":"IntegralCast","type":{"desugaredQualType":"unsigned long"},
                "inner":[{"kind":"IntegerLiteral","value":"0","type":{"qualType":"int"}}]}]});
        assert_eq!(
            read(&eq0),
            Some(Read::CompareZero {
                field: "_id".into(),
                op: "==".into()
            })
        );
        // Non-zero constant equality and unsigned ordering lower to CompareConst.
        let mut eq1 = eq0.clone();
        eq1["inner"][1]["inner"][0]["value"] = json!("1");
        assert_eq!(
            read(&eq1),
            Some(Read::CompareConst {
                field: "_id".into(),
                value: 1,
                op: "==".into(),
            })
        );
        let mut gt1 = eq1.clone();
        gt1["opcode"] = json!(">");
        assert_eq!(
            read(&gt1),
            Some(Read::CompareConst {
                field: "_id".into(),
                value: 1,
                op: ">".into(),
            })
        );
        // Signed field comparison is rejected so ordering stays sound in Nat.
        let mut signed_eq0 = eq0.clone();
        signed_eq0["inner"][0]["type"]["desugaredQualType"] = json!("int");
        signed_eq0["inner"][0]["inner"][0]["type"]["desugaredQualType"] = json!("const int");
        assert!(read(&signed_eq0).is_none());
        let mut signed_gt1 = gt1.clone();
        signed_gt1["inner"][0]["type"]["desugaredQualType"] = json!("int");
        signed_gt1["inner"][0]["inner"][0]["type"]["desugaredQualType"] = json!("const int");
        assert!(read(&signed_gt1).is_none());

        let mask = json!({"kind":"BinaryOperator","opcode":"&","type":{"desugaredQualType":"unsigned long"},
            "inner":[u_field, {"kind":"ImplicitCastExpr","castKind":"IntegralCast","type":{"desugaredQualType":"unsigned long"},
                "inner":[{"kind":"IntegerLiteral","value":"65535","type":{"qualType":"int"}}]}]});
        assert_eq!(
            read(&mask),
            Some(Read::MaskPowerOfTwo {
                field: "_id".into(),
                modulus: 65536
            })
        );
        // Non-(2^k - 1) mask is rejected.
        let mut bad_mask = mask.clone();
        bad_mask["inner"][1]["inner"][0]["value"] = json!("65534");
        assert!(read(&bad_mask).is_none());

        let set_nodes = vec![
            json!({"kind":"ParmVarDecl","id":"p1","name":"v","type":{"qualType":"int *"}}),
            json!({"kind":"CompoundStmt","inner":[
                {"kind":"BinaryOperator","opcode":"=","type":{"qualType":"int *"},"inner":[
                    {"kind":"MemberExpr","name":"_p","referencedMemberDecl":"f1","isArrow":true,"type":{"qualType":"int *"},
                     "inner":[{"kind":"CXXThisExpr","type":{"qualType":"box *"}}]},
                    {"kind":"ImplicitCastExpr","castKind":"LValueToRValue","type":{"qualType":"int *"},
                     "inner":[{"kind":"DeclRefExpr","type":{"qualType":"int *"},"referencedDecl":{"id":"p1","name":"v"}}]}
                ]}
            ]}),
        ];
        assert!(matches!(setter(&set_nodes, "box", false, false, &BTreeSet::new()), Some(Member::Setter { .. })));
        assert!(setter(&set_nodes, "other", false, false, &BTreeSet::new()).is_none());

        let mut fluent_nodes = set_nodes.clone();
        fluent_nodes[1]["inner"].as_array_mut().unwrap().push(json!({
            "kind":"ReturnStmt",
            "inner":[{"kind":"UnaryOperator","opcode":"*","type":{"qualType":"box"},
                "inner":[{"kind":"CXXThisExpr","type":{"qualType":"box *"}}]}]
        }));
        assert!(matches!(setter(&fluent_nodes, "box", true, false, &BTreeSet::new()), Some(Member::Setter { .. })));
        assert!(setter(&fluent_nodes, "box", false, false, &BTreeSet::new()).is_none());
        assert!(setter(&fluent_nodes, "other", true, false, &BTreeSet::new()).is_none());
    }

    #[test]
    fn empty_body_requires_inert_argument_teardown() {
        let param = |name: &str| json!({"kind":"ParmVarDecl","type":{"qualType":name}});
        for t in ["int", "release_guard *", "release_guard &", "const release_guard &", "release_guard &&"] {
            assert!(inert_parameter(&param(t)), "{t}");
        }
        for t in ["release_guard", "std::unique_ptr<owner>", "token_t"] {
            assert!(!inert_parameter(&param(t)), "{t}");
        }
        assert!(!inert_parameter(&json!({"kind":"ParmVarDecl"})));
    }

    #[test]
    fn default_init_sibling_ctors_copy_fields_and_anonymous_receivers() {
        // Constructor with CXXDefaultInitExpr + non-interfering base initializer.
        let ctor_nodes = vec![
            json!({"kind":"ParmVarDecl","id":"p0","name":"s","type":{"qualType":"const std::string &"}}),
            json!({"kind":"ParmVarDecl","id":"p1","name":"n","type":{"qualType":"unsigned int"}}),
            json!({"kind":"CXXCtorInitializer","baseInit":{"qualType":"base"},"inner":[{"kind":"CXXConstructExpr"}]}),
            json!({"kind":"CXXCtorInitializer","anyInit":{"kind":"FieldDecl","name":"_n","type":{"qualType":"unsigned int"}},
                "inner":[{"kind":"ImplicitCastExpr","castKind":"LValueToRValue","type":{"qualType":"unsigned int"},
                    "inner":[{"kind":"DeclRefExpr","type":{"qualType":"unsigned int"},"referencedDecl":{"id":"p1","name":"n"}}]}]}),
            json!({"kind":"CXXCtorInitializer","anyInit":{"kind":"FieldDecl","name":"_flag","type":{"qualType":"bool"}},
                "inner":[{"kind":"CXXDefaultInitExpr","type":{"qualType":"bool"},"inner":[{"kind":"CXXBoolLiteralExpr","type":{"qualType":"bool"},"value":false}]}]}),
            json!({"kind":"CompoundStmt","inner":[]}),
        ];
        assert_eq!(
            constructor(&ctor_nodes),
            Some(Member::Constructor {
                parameters: vec!["s".into(), "n".into()],
                fields: BTreeMap::from([
                    ("_flag".into(), Initial::Bool(false)),
                    ("_n".into(), Initial::Parameter(1)),
                ]),
            })
        );
        // Delegating constructor must be rejected.
        let mut delegating = ctor_nodes.clone();
        delegating[2]["isDelegating"] = json!(true);
        assert!(constructor(&delegating).is_none());
        // Sibling initializer referencing `this` must be rejected.
        let mut self_ref = ctor_nodes.clone();
        self_ref[2]["inner"][0]["inner"] = json!([{"kind":"CXXThisExpr","type":{"qualType":"derived *"}}]);
        assert!(constructor(&self_ref).is_none());

        // Anonymous namespace normalization.
        let anon_this = json!({"kind":"CXXThisExpr","type":{"qualType":"const seastar::(anonymous namespace)::pipe *"}});
        assert!(receiver_matches(&anon_this, "seastar::(anonymous)::pipe"));
        assert!(!receiver_matches(&anon_this, "seastar::(anonymous)::other"));

        // By-value copy field getter.
        let copy_expr = json!({
            "kind":"CXXConstructExpr","constructionKind":"complete",
            "type":{"qualType":"connection_id"},
            "ctorType":{"qualType":"void (const connection_id &) noexcept"},
            "inner":[{"kind":"MemberExpr","name":"_id","isArrow":true,"referencedMemberDecl":"f1",
                "type":{"qualType":"const connection_id"},
                "inner":[{"kind":"CXXThisExpr","type":{"qualType":"const conn *"}}]}]
        });
        assert_eq!(
            copy_field(&copy_expr, "seastar::rpc::connection_id"),
            Some("_id".into())
        );
        let mut bad_copy = copy_expr.clone();
        for t in ["void (int)", "void (const connection_id &)", "void (const connection_id &) noexcept(false)", "void (const other &) noexcept"] {
            bad_copy["ctorType"]["qualType"] = json!(t);
            assert!(copy_field(&bad_copy, "seastar::rpc::connection_id").is_none(), "{t}");
        }
    }

    #[test]
    fn reference_and_enum_getters_check_constness_path_and_volatility() {
        assert!(lvalue_ref_type("const seastar::rpc::logger &"));
        assert!(!lvalue_ref_type("seastar::rpc::logger &&"));
        assert!(!lvalue_ref_type("volatile int &"));
        assert!(same_ref_target_type("const logger", "const seastar::rpc::logger &"));
        assert!(!same_ref_target_type("logger", "const seastar::rpc::logger &"));
        assert!(!same_ref_target_type("const other", "const seastar::rpc::logger &"));

        let subfield = json!({"kind":"MemberExpr","name":"server","isArrow":false,"referencedMemberDecl":"f2","type":{"qualType":"rpc::server"},
            "inner":[{"kind":"MemberExpr","name":"_info","isArrow":true,"referencedMemberDecl":"f1","type":{"qualType":"client_info"},
                "inner":[{"kind":"CXXThisExpr","type":{"qualType":"seastar::rpc::server::connection *"}}]}]});
        assert_eq!(member_path(&subfield), Some("_info.server".into()));
        let mut volatile_sub = subfield.clone();
        volatile_sub["type"]["qualType"] = json!("volatile rpc::server");
        assert!(member_path(&volatile_sub).is_none());

        let enum_read = json!({"kind":"ImplicitCastExpr","castKind":"LValueToRValue","type":{"qualType":"http::reply::status_type"},
            "inner":[{"kind":"MemberExpr","name":"_status","isArrow":true,"referencedMemberDecl":"f3","type":{"qualType":"const http::reply::status_type"},
                "inner":[{"kind":"CXXThisExpr","type":{"qualType":"const seastar::httpd::base_exception *"}}]}]});
        assert_eq!(enum_field(&enum_read), Some("_status".into()));

        // Template receiver stripping only applies when explicitly enabled and balanced.
        let tmpl_this = json!({"kind":"CXXThisExpr","type":{"qualType":"const seastar::queue<T, Alloc<T>> *"}});
        assert!(!receiver_matches_mode(&tmpl_this, "seastar::queue", false));
        assert!(receiver_matches_mode(&tmpl_this, "seastar::queue", true));
        assert!(!receiver_matches_mode(&tmpl_this, "seastar::other", true));
        assert_eq!(strip_template_args("a<b<c>>::d<e>"), Some("a::d".into()));
        assert_eq!(strip_template_args("a<b"), None);

        // Scalar subfield read.
        let bool_sub = json!({"kind":"ImplicitCastExpr","castKind":"LValueToRValue","type":{"qualType":"bool"},
            "inner":[{"kind":"MemberExpr","name":"enabled","isArrow":false,"referencedMemberDecl":"f4","type":{"qualType":"const bool"},
                "inner":[{"kind":"MemberExpr","name":"_info","isArrow":true,"referencedMemberDecl":"f1","type":{"qualType":"const info"},
                    "inner":[{"kind":"CXXThisExpr","type":{"qualType":"const metric *"}}]}]}]});
        assert_eq!(field(&bool_sub), Some("_info.enabled".into()));
    }

    #[test]
    fn template_specializations_require_agreement_and_ignore_uninstantiated_stubs() {
        let sidecar_src = r#"
//@ target seastar::box::size() const noexcept
//@ bind {"canonical_signature": "unsigned long () const noexcept", "id": "clang:box_size", "owner": {"column": 5, "file": "include/box.hh", "line": 10, "offset": 100}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [{"constraints": [], "display_name": "box<T>", "kind": "ClassTemplate", "name": "box", "usr": "c:@ST>1#T@box"}], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._size
//@ throws false
//@ modifies nothing
unsigned long c1(const void* self) noexcept;

//@ target seastar::plain::size() const noexcept
//@ bind {"canonical_signature": "unsigned long () const noexcept", "id": "clang:plain_size", "owner": {"column": 5, "file": "include/box.hh", "line": 20, "offset": 200}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._size
//@ throws false
//@ modifies nothing
unsigned long c2(const void* self) noexcept;
"#;
        let parsed = contracts_sidecar::parse_sidecar_str(
            "include/box.hh.contracts.hpp",
            sidecar_src,
            Some("include/box.hh"),
        )
        .unwrap();
        let tmpl_block = &parsed.target_blocks[0];
        let plain_block = &parsed.target_blocks[1];
        let mk_method = |line: u64, offset: u64, recv: &str, field_name: Option<&str>| {
            let inner = match field_name {
                Some(f) => json!([{
                    "kind": "CompoundStmt",
                    "inner": [{
                        "kind": "ReturnStmt",
                        "inner": [{
                            "kind": "ImplicitCastExpr",
                            "castKind": "LValueToRValue",
                            "type": {"qualType": "unsigned long"},
                            "inner": [{
                                "kind": "MemberExpr",
                                "name": f,
                                "isArrow": true,
                                "referencedMemberDecl": "f1",
                                "type": {"qualType": "const unsigned long"},
                                "inner": [{
                                    "kind": "CXXThisExpr",
                                    "type": {"qualType": recv}
                                }]
                            }]
                        }]
                    }]
                }]),
                None => json!([]),
            };
            json!({
                "kind": "CXXMethodDecl",
                "name": "size",
                "loc": {"line": line, "col": 5, "offset": offset},
                "inner": inner
            })
        };

        let root = Path::new("/repo");
        // Primary template + agreeing instantiated specialization + uninstantiated bodiless stub -> kept.
        let agreeing = json!({
            "kind": "ClassTemplateDecl",
            "loc": {"file": "/repo/include/box.hh", "line": 1, "col": 1, "offset": 1},
            "inner": [
                {"kind": "CXXRecordDecl", "inner": [mk_method(10, 100, "const seastar::box<T> *", Some("_size"))]},
                {"kind": "ClassTemplateSpecializationDecl", "inner": [mk_method(10, 100, "const seastar::box<int> *", Some("_size"))]},
                {"kind": "ClassTemplateSpecializationDecl", "inner": [mk_method(10, 100, "const seastar::box<long> *", None)]}
            ]
        });
        let found = extract(root, &serde_json::to_string_pretty(&agreeing).unwrap(), &[tmpl_block]).unwrap();
        assert_eq!(
            found.get("clang:box_size"),
            Some(&Member::Getter(Read::Field("_size".into())))
        );

        // Disagreeing instantiated specialization -> poisoned.
        let disagreeing = json!({
            "kind": "ClassTemplateDecl",
            "loc": {"file": "/repo/include/box.hh", "line": 1, "col": 1, "offset": 1},
            "inner": [
                {"kind": "CXXRecordDecl", "inner": [mk_method(10, 100, "const seastar::box<T> *", Some("_size"))]},
                {"kind": "ClassTemplateSpecializationDecl", "inner": [mk_method(10, 100, "const seastar::box<int> *", Some("_other"))]}
            ]
        });
        let found = extract(root, &serde_json::to_string_pretty(&disagreeing).unwrap(), &[tmpl_block]).unwrap();
        assert!(!found.contains_key("clang:box_size"));

        // Instantiated specialization whose body fails to lower (e.g. effectful call) -> poisoned.
        let failing_spec = json!({
            "kind": "ClassTemplateDecl",
            "loc": {"file": "/repo/include/box.hh", "line": 1, "col": 1, "offset": 1},
            "inner": [
                {"kind": "CXXRecordDecl", "inner": [mk_method(10, 100, "const seastar::box<T> *", Some("_size"))]},
                {"kind": "ClassTemplateSpecializationDecl", "inner": [{
                    "kind": "CXXMethodDecl",
                    "name": "size",
                    "loc": {"line": 10, "col": 5, "offset": 100},
                    "inner": [{"kind": "CompoundStmt", "inner": [{"kind": "CallExpr"}]}]
                }]}
            ]
        });
        let found = extract(root, &serde_json::to_string_pretty(&failing_spec).unwrap(), &[tmpl_block]).unwrap();
        assert!(!found.contains_key("clang:box_size"));

        // Duplicate non-template declaration at the same location is still poisoned.
        let dup_plain = json!({
            "kind": "NamespaceDecl",
            "loc": {"file": "/repo/include/box.hh", "line": 1, "col": 1, "offset": 1},
            "inner": [
                mk_method(20, 200, "const seastar::plain *", Some("_size")),
                mk_method(20, 200, "const seastar::plain *", Some("_size"))
            ]
        });
        let found = extract(root, &serde_json::to_string_pretty(&dup_plain).unwrap(), &[plain_block]).unwrap();
        assert!(!found.contains_key("clang:plain_size"));
    }

    #[test]
    fn conversion_ops_nullptr_checks_and_conditional_set_validate_ast() {
        let ptr_to_bool = json!({
            "kind": "CXXFunctionalCastExpr",
            "castKind": "PointerToBoolean",
            "type": {"qualType": "bool"},
            "inner": [{
                "kind": "ImplicitCastExpr",
                "castKind": "LValueToRValue",
                "type": {"qualType": "void *"},
                "inner": [{
                    "kind": "MemberExpr",
                    "name": "_impl",
                    "isArrow": true,
                    "referencedMemberDecl": "f_impl",
                    "type": {"qualType": "void *const"},
                    "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const seastar::deleter *"}}]
                }]
            }]
        });
        assert_eq!(
            compare_zero(&ptr_to_bool),
            Some(Read::CompareNullPtr {
                field: "_impl".into(),
                is_not_null: true
            })
        );
        let neg_ptr = json!({
            "kind": "UnaryOperator",
            "opcode": "!",
            "type": {"qualType": "bool"},
            "inner": [ptr_to_bool]
        });
        assert_eq!(
            compare_zero(&neg_ptr),
            Some(Read::CompareNullPtr {
                field: "_impl".into(),
                is_not_null: false
            })
        );

        let readers_zero = json!({
            "kind": "UnaryOperator",
            "opcode": "!",
            "type": {"qualType": "bool"},
            "inner": [{
                "kind": "ImplicitCastExpr",
                "castKind": "IntegralToBoolean",
                "type": {"qualType": "bool"},
                "inner": [{
                    "kind": "ImplicitCastExpr",
                    "castKind": "LValueToRValue",
                    "type": {"qualType": "unsigned int"},
                    "inner": [{
                        "kind": "MemberExpr",
                        "name": "_readers",
                        "isArrow": true,
                        "referencedMemberDecl": "f_readers",
                        "type": {"qualType": "unsigned int"},
                        "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "seastar::shared_mutex *"}}]
                    }]
                }]
            }]
        });
        let writer_false = json!({
            "kind": "UnaryOperator",
            "opcode": "!",
            "type": {"qualType": "bool"},
            "inner": [{
                "kind": "ImplicitCastExpr",
                "castKind": "LValueToRValue",
                "type": {"qualType": "bool"},
                "inner": [{
                    "kind": "MemberExpr",
                    "name": "_writer",
                    "isArrow": true,
                    "referencedMemberDecl": "f_writer",
                    "type": {"qualType": "bool"},
                    "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "seastar::shared_mutex *"}}]
                }]
            }]
        });
        let then_block = json!({
            "kind": "CompoundStmt",
            "inner": [
                {
                    "kind": "BinaryOperator",
                    "opcode": "=",
                    "type": {"qualType": "bool"},
                    "inner": [
                        {
                            "kind": "MemberExpr",
                            "name": "_writer",
                            "isArrow": true,
                            "referencedMemberDecl": "f_writer",
                            "type": {"qualType": "bool"},
                            "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "seastar::shared_mutex *"}}]
                        },
                        {"kind": "CXXBoolLiteralExpr", "type": {"qualType": "bool"}, "value": true}
                    ]
                },
                {
                    "kind": "ReturnStmt",
                    "inner": [{"kind": "CXXBoolLiteralExpr", "type": {"qualType": "bool"}, "value": true}]
                }
            ]
        });
        let try_lock_body = json!({
            "kind": "CompoundStmt",
            "inner": [
                {
                    "kind": "IfStmt",
                    "inner": [
                        {
                            "kind": "BinaryOperator",
                            "opcode": "&&",
                            "type": {"qualType": "bool"},
                            "inner": [readers_zero, writer_false]
                        },
                        then_block
                    ]
                },
                {
                    "kind": "ReturnStmt",
                    "inner": [{"kind": "CXXBoolLiteralExpr", "type": {"qualType": "bool"}, "value": false}]
                }
            ]
        });
        assert_eq!(
            conditional_set(&try_lock_body, "seastar::shared_mutex"),
            Some(Member::ConditionalSet {
                zero_field: "_readers".into(),
                bool_field: "_writer".into(),
            })
        );
        // Writing the wrong field (different decl id) must be rejected.
        let mut wrong_decl = try_lock_body.clone();
        wrong_decl["inner"][0]["inner"][1]["inner"][0]["inner"][0]["referencedMemberDecl"] =
            json!("f_other");
        assert!(conditional_set(&wrong_decl, "seastar::shared_mutex").is_none());
        // Returning true on failure must be rejected.
        let mut bad_ret = try_lock_body.clone();
        bad_ret["inner"][1]["inner"][0]["value"] = json!(true);
        assert!(conditional_set(&bad_ret, "seastar::shared_mutex").is_none());
    }

    #[test]
    fn compare_const_and_compare_fields_lower_and_reject_mismatches() {
        let field_node = |name: &str, ty_name: &str| {
            let member_ty = if ty_name.ends_with('*') {
                format!("{ty_name}const")
            } else {
                format!("const {ty_name}")
            };
            json!({
                "kind": "ImplicitCastExpr",
                "castKind": "LValueToRValue",
                "type": {"qualType": ty_name},
                "inner": [{
                    "kind": "MemberExpr",
                    "name": name,
                    "isArrow": true,
                    "referencedMemberDecl": format!("f_{name}"),
                    "type": {"qualType": member_ty},
                    "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const demo::S *"}}]
                }]
            })
        };
        let eq_one = json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "type": {"qualType": "bool"},
            "inner": [
                field_node("_id", "unsigned int"),
                {
                    "kind": "ImplicitCastExpr",
                    "castKind": "IntegralCast",
                    "type": {"qualType": "unsigned int"},
                    "inner": [{"kind": "IntegerLiteral", "type": {"qualType": "int"}, "value": "1"}]
                }
            ]
        });
        assert_eq!(
            read(&eq_one),
            Some(Read::CompareConst {
                field: "_id".into(),
                value: 1,
                op: "==".into(),
            })
        );
        let ne_seven = json!({
            "kind": "BinaryOperator",
            "opcode": "!=",
            "type": {"qualType": "bool"},
            "inner": [
                {"kind": "IntegerLiteral", "type": {"qualType": "unsigned int"}, "value": "7"},
                field_node("_state", "unsigned int")
            ]
        });
        assert_eq!(
            read(&ne_seven),
            Some(Read::CompareConst {
                field: "_state".into(),
                value: 7,
                op: "!=".into(),
            })
        );
        let cmp_fields = json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "type": {"qualType": "bool"},
            "inner": [
                field_node("_begin", "unsigned long"),
                field_node("_end", "unsigned long")
            ]
        });
        assert_eq!(
            read(&cmp_fields),
            Some(Read::CompareFields {
                left: "_begin".into(),
                right: "_end".into(),
                op: "==".into(),
            })
        );
        let cmp_ptrs_ne = json!({
            "kind": "BinaryOperator",
            "opcode": "!=",
            "type": {"qualType": "bool"},
            "inner": [
                field_node("_head", "char *"),
                field_node("_tail", "char *")
            ]
        });
        assert_eq!(
            read(&cmp_ptrs_ne),
            Some(Read::CompareFields {
                left: "_head".into(),
                right: "_tail".into(),
                op: "!=".into(),
            })
        );
        // Ordering on unsigned fields lowers; ordering on pointers or signed fields is rejected.
        let cmp_u_ge = json!({
            "kind": "BinaryOperator",
            "opcode": ">=",
            "type": {"qualType": "bool"},
            "inner": [
                field_node("_available", "unsigned long"),
                field_node("_burst_limit", "unsigned long")
            ]
        });
        assert_eq!(
            read(&cmp_u_ge),
            Some(Read::CompareFields {
                left: "_available".into(),
                right: "_burst_limit".into(),
                op: ">=".into(),
            })
        );
        let cmp_ptr_lt = json!({
            "kind": "BinaryOperator",
            "opcode": "<",
            "type": {"qualType": "bool"},
            "inner": [
                field_node("_head", "char *"),
                field_node("_tail", "char *")
            ]
        });
        assert!(read(&cmp_ptr_lt).is_none());
        let cmp_signed_lt = json!({
            "kind": "BinaryOperator",
            "opcode": "<",
            "type": {"qualType": "bool"},
            "inner": [
                field_node("_a", "int"),
                field_node("_b", "int")
            ]
        });
        assert!(read(&cmp_signed_lt).is_none());
        // Same field on both sides or mismatched types must be rejected.
        let same_field = json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "type": {"qualType": "bool"},
            "inner": [
                field_node("_begin", "unsigned long"),
                field_node("_begin", "unsigned long")
            ]
        });
        assert!(read(&same_field).is_none());
        let diff_type = json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "type": {"qualType": "bool"},
            "inner": [
                field_node("_a", "unsigned int"),
                field_node("_b", "unsigned long")
            ]
        });
        assert!(read(&diff_type).is_none());
    }

    #[test]
    fn update_field_copy_field_setter_and_multi_field_member_eq_lower() {
        let u64_member = |name: &str| {
            json!({
                "kind": "MemberExpr",
                "name": name,
                "isArrow": true,
                "referencedMemberDecl": format!("f_{name}"),
                "type": {"qualType": "unsigned long"},
                "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "demo::S *"}}]
            })
        };
        let inc_nodes = vec![json!({
            "kind": "CompoundStmt",
            "inner": [{
                "kind": "UnaryOperator",
                "opcode": "++",
                "type": {"qualType": "unsigned long"},
                "inner": [u64_member("_pending")]
            }]
        })];
        assert_eq!(
            update_fields(&inc_nodes, "demo::S", false),
            Some(Member::UpdateFields {
                parameters: vec![],
                updates: vec![FieldUpdate {
                    field: "_pending".into(),
                    delta: Initial::Literal(1),
                    subtract: false,
                    width: 64,
                }],
            })
        );
        let add_nodes = vec![
            json!({"kind": "ParmVarDecl", "id": "p0", "name": "data", "type": {"qualType": "const char *"}}),
            json!({"kind": "ParmVarDecl", "id": "p1", "name": "size", "type": {"qualType": "unsigned long"}}),
            json!({
                "kind": "CompoundStmt",
                "inner": [{
                    "kind": "CompoundAssignOperator",
                    "opcode": "+=",
                    "type": {"qualType": "unsigned long"},
                    "inner": [
                        u64_member("_size"),
                        {
                            "kind": "ImplicitCastExpr",
                            "castKind": "LValueToRValue",
                            "type": {"qualType": "unsigned long"},
                            "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "unsigned long"}, "referencedDecl": {"id": "p1", "name": "size"}}]
                        }
                    ]
                }]
            }),
        ];
        assert_eq!(
            update_fields(&add_nodes, "demo::S", false),
            Some(Member::UpdateFields {
                parameters: vec!["data".into(), "size".into()],
                updates: vec![FieldUpdate {
                    field: "_size".into(),
                    delta: Initial::Parameter(1),
                    subtract: false,
                    width: 64,
                }],
            })
        );
        // Multi-statement distinct unsigned field updates (`ops++; bytes += len;`).
        let multi_upd_nodes = vec![
            json!({"kind": "ParmVarDecl", "id": "plen", "name": "len", "type": {"qualType": "unsigned long"}}),
            json!({
                "kind": "CompoundStmt",
                "inner": [
                    {
                        "kind": "UnaryOperator",
                        "opcode": "++",
                        "type": {"qualType": "unsigned long"},
                        "inner": [u64_member("ops")]
                    },
                    {
                        "kind": "CompoundAssignOperator",
                        "opcode": "+=",
                        "type": {"qualType": "unsigned long"},
                        "inner": [
                            u64_member("bytes"),
                            {
                                "kind": "ImplicitCastExpr",
                                "castKind": "LValueToRValue",
                                "type": {"qualType": "unsigned long"},
                                "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "unsigned long"}, "referencedDecl": {"id": "plen", "name": "len"}}]
                            }
                        ]
                    }
                ]
            }),
        ];
        assert_eq!(
            update_fields(&multi_upd_nodes, "demo::S", false),
            Some(Member::UpdateFields {
                parameters: vec!["len".into()],
                updates: vec![
                    FieldUpdate {
                        field: "ops".into(),
                        delta: Initial::Literal(1),
                        subtract: false,
                        width: 64,
                    },
                    FieldUpdate {
                        field: "bytes".into(),
                        delta: Initial::Parameter(0),
                        subtract: false,
                        width: 64,
                    },
                ],
            })
        );
        // Enum setter and templated constructor (with dependent pointer ParenListExpr).
        let enum_setter = vec![
            json!({"kind": "ParmVarDecl", "id": "pv", "name": "v", "type": {"qualType": "demo::tls_version"}}),
            json!({
                "kind": "CompoundStmt",
                "inner": [{
                    "kind": "BinaryOperator",
                    "opcode": "=",
                    "type": {"qualType": "demo::tls_version"},
                    "inner": [
                        {
                            "kind": "MemberExpr",
                            "name": "_min_tls_version",
                            "isArrow": true,
                            "referencedMemberDecl": "f_ver",
                            "type": {"qualType": "demo::tls_version"},
                            "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "demo::S *"}}]
                        },
                        {
                            "kind": "ImplicitCastExpr",
                            "castKind": "LValueToRValue",
                            "type": {"qualType": "demo::tls_version"},
                            "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "demo::tls_version"}, "referencedDecl": {"id": "pv", "name": "v"}}]
                        }
                    ]
                }]
            }),
        ];
        assert_eq!(
            setter(&enum_setter, "demo::S", false, false, &BTreeSet::new()),
            Some(Member::Setter {
                parameters: vec!["v".into()],
                assignments: BTreeMap::from([("_min_tls_version".into(), Initial::Parameter(0))]),
            })
        );
        let tpl_ctor_nodes = vec![
            json!({"kind": "ParmVarDecl", "id": "pb", "name": "b", "type": {"qualType": "CB *"}}),
            json!({"kind": "ParmVarDecl", "id": "pi", "name": "i", "type": {"qualType": "unsigned long"}}),
            json!({
                "kind": "CXXCtorInitializer",
                "anyInit": {"kind": "FieldDecl", "name": "cb", "type": {"qualType": "CB *"}},
                "inner": [{
                    "kind": "ParenListExpr",
                    "type": {"qualType": "NULL TYPE"},
                    "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "CB *"}, "referencedDecl": {"id": "pb", "name": "b"}}]
                }]
            }),
            json!({
                "kind": "CXXCtorInitializer",
                "anyInit": {"kind": "FieldDecl", "name": "idx", "type": {"qualType": "unsigned long"}},
                "inner": [{
                    "kind": "ImplicitCastExpr",
                    "castKind": "LValueToRValue",
                    "type": {"qualType": "unsigned long"},
                    "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "unsigned long"}, "referencedDecl": {"id": "pi", "name": "i"}}]
                }]
            }),
            json!({"kind": "CompoundStmt"}),
        ];
        assert_eq!(
            constructor(&tpl_ctor_nodes),
            Some(Member::Constructor {
                parameters: vec!["b".into(), "i".into()],
                fields: BTreeMap::from([
                    ("cb".into(), Initial::Parameter(0)),
                    ("idx".into(), Initial::Parameter(1)),
                ]),
            })
        );
        let copy_setter_nodes = vec![json!({
            "kind": "CompoundStmt",
            "inner": [{
                "kind": "BinaryOperator",
                "opcode": "=",
                "type": {"qualType": "unsigned long"},
                "inner": [
                    u64_member("_tail"),
                    {
                        "kind": "ImplicitCastExpr",
                        "castKind": "LValueToRValue",
                        "type": {"qualType": "unsigned long"},
                        "inner": [u64_member("_head")]
                    }
                ]
            }]
        })];
        assert_eq!(
            setter(&copy_setter_nodes, "demo::S", false, false, &BTreeSet::new()),
            Some(Member::Setter {
                parameters: vec![],
                assignments: BTreeMap::from([("_tail".into(), Initial::Field("_head".into()))]),
            })
        );
        // Multi-field pointer + scalar equality on a templated receiver.
        let param = json!({"kind": "ParmVarDecl", "id": "po", "name": "o", "type": {"qualType": "const demo::Iter<true> &"}});
        let eq_chunk = json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "type": {"qualType": "bool"},
            "inner": [
                {
                    "kind": "ImplicitCastExpr",
                    "castKind": "LValueToRValue",
                    "type": {"qualType": "void *"},
                    "inner": [{
                        "kind": "MemberExpr",
                        "name": "_chunk",
                        "isArrow": true,
                        "referencedMemberDecl": "f_chunk",
                        "type": {"qualType": "void *const"},
                        "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const demo::Iter<true> *"}}]
                    }]
                },
                {
                    "kind": "ImplicitCastExpr",
                    "castKind": "LValueToRValue",
                    "type": {"qualType": "void *"},
                    "inner": [{
                        "kind": "MemberExpr",
                        "name": "_chunk",
                        "isArrow": false,
                        "referencedMemberDecl": "f_chunk",
                        "type": {"qualType": "void *const"},
                        "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "const demo::Iter<true>"}, "referencedDecl": {"id": "po", "name": "o"}}]
                    }]
                }
            ]
        });
        let eq_idx = json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "type": {"qualType": "bool"},
            "inner": [
                {
                    "kind": "ImplicitCastExpr",
                    "castKind": "LValueToRValue",
                    "type": {"qualType": "unsigned long"},
                    "inner": [{
                        "kind": "MemberExpr",
                        "name": "_item_index",
                        "isArrow": true,
                        "referencedMemberDecl": "f_idx",
                        "type": {"qualType": "const unsigned long"},
                        "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const demo::Iter<true> *"}}]
                    }]
                },
                {
                    "kind": "ImplicitCastExpr",
                    "castKind": "LValueToRValue",
                    "type": {"qualType": "unsigned long"},
                    "inner": [{
                        "kind": "MemberExpr",
                        "name": "_item_index",
                        "isArrow": false,
                        "referencedMemberDecl": "f_idx",
                        "type": {"qualType": "const unsigned long"},
                        "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "const demo::Iter<true>"}, "referencedDecl": {"id": "po", "name": "o"}}]
                    }]
                }
            ]
        });
        let both = json!({"kind": "BinaryOperator", "opcode": "&&", "type": {"qualType": "bool"}, "inner": [eq_chunk, eq_idx]});
        assert_eq!(
            member_eq_param(&both, &param, "demo::Iter", true),
            Some(Read::FieldCompareParam {
                param: "o".into(),
                pairs: vec![
                    ("_chunk".into(), "_chunk".into()),
                    ("_item_index".into(), "_item_index".into()),
                ],
                negated: false,
            })
        );
        assert!(member_eq_param(&both, &param, "demo::Iter", false).is_none());

        // Templated setter (`deferred_close<T>::cancel`) and dotted subfield setter (`_cfg.strict = v`).
        let tpl_cancel = vec![json!({
            "kind": "CompoundStmt",
            "inner": [{
                "kind": "BinaryOperator",
                "opcode": "=",
                "type": {"qualType": "bool"},
                "inner": [
                    {
                        "kind": "MemberExpr",
                        "name": "_closed",
                        "isArrow": true,
                        "referencedMemberDecl": "f_closed",
                        "type": {"qualType": "bool"},
                        "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "demo::deferred_close<T> *"}}]
                    },
                    {"kind": "CXXBoolLiteralExpr", "type": {"qualType": "bool"}, "value": true}
                ]
            }]
        })];
        assert_eq!(
            setter(&tpl_cancel, "demo::deferred_close", false, true, &BTreeSet::new()),
            Some(Member::Setter {
                parameters: vec![],
                assignments: BTreeMap::from([("_closed".into(), Initial::Bool(true))]),
            })
        );
        assert!(setter(&tpl_cancel, "demo::deferred_close", false, false, &BTreeSet::new()).is_none());

        let subfield_set = vec![
            json!({"kind": "ParmVarDecl", "id": "pv", "name": "v", "type": {"qualType": "bool"}}),
            json!({
                "kind": "CompoundStmt",
                "inner": [{
                    "kind": "BinaryOperator",
                    "opcode": "=",
                    "type": {"qualType": "bool"},
                    "inner": [
                        {
                            "kind": "MemberExpr",
                            "name": "strict",
                            "isArrow": false,
                            "referencedMemberDecl": "f_strict",
                            "type": {"qualType": "bool"},
                            "inner": [{
                                "kind": "MemberExpr",
                                "name": "_cfg",
                                "isArrow": true,
                                "referencedMemberDecl": "f_cfg",
                                "type": {"qualType": "demo::cfg"},
                                "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "demo::reactor *"}}]
                            }]
                        },
                        {
                            "kind": "ImplicitCastExpr",
                            "castKind": "LValueToRValue",
                            "type": {"qualType": "bool"},
                            "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "bool"}, "referencedDecl": {"id": "pv", "name": "v"}}]
                        }
                    ]
                }]
            }),
        ];
        assert_eq!(
            setter(&subfield_set, "demo::reactor", false, false, &BTreeSet::new()),
            Some(Member::Setter {
                parameters: vec!["v".into()],
                assignments: BTreeMap::from([("_cfg.strict".into(), Initial::Parameter(0))]),
            })
        );

        // Non-virtual inherited base field access lowers; virtual base is rejected.
        let derived_this = |is_virtual: bool| {
            json!({
                "kind": "ImplicitCastExpr",
                "castKind": "UncheckedDerivedToBase",
                "type": {"qualType": "demo::Base *"},
                "path": [if is_virtual { json!({"name": "Base", "isVirtual": true}) } else { json!({"name": "Base"}) }],
                "inner": [{"kind": "CXXThisExpr", "implicit": true, "type": {"qualType": "demo::Derived *"}}]
            })
        };
        let inherited_setter = |is_virtual: bool| {
            vec![json!({
                "kind": "CompoundStmt",
                "inner": [{
                    "kind": "BinaryOperator",
                    "opcode": "=",
                    "type": {"qualType": "bool"},
                    "inner": [
                        {
                            "kind": "MemberExpr",
                            "name": "_set",
                            "isArrow": true,
                            "referencedMemberDecl": "f_set",
                            "type": {"qualType": "bool"},
                            "range": {"begin":{"offset":10}, "end":{"offset":10}},
                            "inner": [derived_this(is_virtual)]
                        },
                        {"kind": "CXXBoolLiteralExpr", "type": {"qualType": "bool"}, "value": true}
                    ]
                }]
            })]
        };
        assert_eq!(
            setter(&inherited_setter(false), "demo::Derived", false, false, &BTreeSet::new()),
            Some(Member::Setter {
                parameters: vec![],
                assignments: BTreeMap::from([("_set".into(), Initial::Bool(true))]),
            })
        );
        assert!(setter(&inherited_setter(true), "demo::Derived", false, false, &BTreeSet::new()).is_none());

        let mut hidden = inherited_setter(false);
        hidden[0]["inner"][0]["inner"][0]["range"]["end"]["offset"] = json!(16);
        assert!(setter(&hidden, "demo::Derived", false, false, &BTreeSet::new()).is_none());
        let mut bad_path = inherited_setter(false);
        bad_path[0]["inner"][0]["inner"][0]["inner"][0]["path"] = json!([]);
        assert!(setter(&bad_path, "demo::Derived", false, false, &BTreeSet::new()).is_none());

        // Unsigned field-constant arithmetic (`self._id - 1`).
        let sub_const = json!({
            "kind": "BinaryOperator",
            "opcode": "-",
            "type": {"qualType": "unsigned int"},
            "inner": [
                {
                    "kind": "ImplicitCastExpr",
                    "castKind": "LValueToRValue",
                    "type": {"qualType": "unsigned int"},
                    "inner": [{
                        "kind": "MemberExpr",
                        "name": "_id",
                        "isArrow": true,
                        "referencedMemberDecl": "f_id",
                        "type": {"qualType": "const unsigned int"},
                        "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const demo::Sub *"}}]
                    }]
                },
                {
                    "kind": "ImplicitCastExpr",
                    "castKind": "IntegralCast",
                    "type": {"qualType": "unsigned int"},
                    "inner": [{"kind": "IntegerLiteral", "type": {"qualType": "int"}, "value": "1"}]
                }
            ]
        });
        assert_eq!(
            read(&sub_const),
            Some(Read::ArithmeticConst {
                field: "_id".into(),
                op: "-".into(),
                value: 1,
                width: 32,
            })
        );
    }

    #[test]
    fn inherited_field_lookup_rejects_explicitly_selected_hidden_bases() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("lookup.cc");
        std::fs::write(
            &file,
            r#"
    struct B { unsigned x; };
    struct Derived : B {
        unsigned x;
        unsigned plain() const { return x; }
        unsigned hidden() const { return B::x; }
        unsigned qualified() const { return this->B::x; }
    };
    struct Inherited : B {
        unsigned plain() const { return x; }
        unsigned explicit_this() const { return this->x; }
    };
    struct Virtual : virtual B { unsigned get() const { return x; } };
    "#,
        )
        .unwrap();
        let out = std::process::Command::new("clang++")
            .args(["-std=c++23", "-fsyntax-only", "-Xclang", "-ast-dump=json"])
            .arg(file)
            .output()
            .unwrap();
        assert!(out.status.success());
        let root: Value = serde_json::from_slice(&out.stdout).unwrap();
        fn collect(n: &Value, result: &mut Vec<Option<String>>) {
            if n["kind"] == "MemberExpr" {
                result.push(member_path(n));
            }
            for child in children(n) {
                collect(child, result);
            }
        }
        let mut got = Vec::new();
        collect(&root, &mut got);
        let field = Some("x".to_owned());
        assert_eq!(got, [field.clone(), None, None, field.clone(), field, None]);
    }

    #[test]
    fn dependent_returns_must_not_adjust_the_field_address() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        // With T = Both, the two conversions select a nonzero-offset base.
        // The primary template AST has no DerivedToBase cast yet.
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("box.hh");
        std::fs::write(
            &file,
            r#"
namespace ns { struct T { int x; }; struct Task {}; }
using ns::Task;
using Alias = ns::Task;
struct Other { int y; };
struct Both : Other, ns::T {};
template<class T> struct Box {
    T *p;
    T object;
    Task *short_name;
    ns::Task *full_name;
    Alias aliased;
    ns::Task *qualified_ptr() const { return short_name; }
    Task *unqualified_ptr() const { return full_name; }
    Alias &alias_ref() { return aliased; }
    ns::T *adjust_ptr() const { return p; }
    ns::T &adjust_ref() { return object; }
    T *ptr() const { return p; }
    T &ref() { return object; }
};
template struct Box<Both>;
"#,
        )
        .unwrap();
        let out = std::process::Command::new("clang++")
            .args(["-std=c++23", "-fsyntax-only", "-Xclang", "-ast-dump=json"])
            .arg(file)
            .output()
            .unwrap();
        assert!(out.status.success());
        let root: Value = serde_json::from_slice(&out.stdout).unwrap();
        let template = children(&root)
            .iter()
            .find(|n| n["kind"] == "ClassTemplateDecl")
            .unwrap();
        let record = children(template)
            .iter()
            .find(|n| n["kind"] == "CXXRecordDecl")
            .unwrap();
        for (name, result, field, accepted) in [
            ("ptr", "T *", "p", true),
            ("ref", "T &", "object", true),
            ("adjust_ptr", "ns::T *", "p", false),
            ("adjust_ref", "ns::T &", "object", false),
            ("qualified_ptr", "ns::Task *", "short_name", true),
            ("unqualified_ptr", "ns::Task *", "full_name", true),
            ("alias_ref", "ns::Task &", "aliased", true),
        ] {
            let method = children(record).iter().find(|n| n["name"] == name).unwrap();
            let is_const = name.ends_with("ptr");
            let suffix = if is_const { " const" } else { "" };
            let source = r#"
//@ target Box::NAME()SUFFIX
//@ bind {"canonical_signature":"RETURN ()SUFFIX","id":"clang:NAME","owner":{"column":5,"file":"box.hh","line":7,"offset":100},"ownership":"definition","profiles":{},"qualifiers":{"const":CONST,"exception_specification":0,"ref":"none","static":false},"template_context":[{"constraints":[],"display_name":"Box<T>","kind":"ClassTemplate","name":"Box","usr":"c:@ST>1#T@Box"}],"template_parameters":[],"toolchain":"tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self.FIELD
//@ throws false
//@ modifies nothing
RETURN c1(void* self);
"#.replace("NAME", name).replace("RETURN", result).replace("SUFFIX", suffix)
                .replace("CONST", &is_const.to_string())
                .replace("FIELD", field);
            let parsed = contracts_sidecar::parse_sidecar_str(
                "box.hh.contracts.hpp",
                &source,
                Some("box.hh"),
            )
            .unwrap();
            assert_eq!(
                lower(&parsed.target_blocks[0], method).is_some(),
                accepted,
                "{name}"
            );
        }
    }

    #[test]
    fn unnamed_struct_paths_tag_prefixes_and_dependent_template_pointer_getters() {
        assert!(unnamed_record_matches(
            "seastar::net::qp_stats::(unnamed struct at /seastar/include/seastar/net/net.hh:193:5)::(unnamed struct at /seastar/include/seastar/net/net.hh:196:9)",
            "seastar::net::qp_stats::(unnamed struct at include/seastar/net/net.hh:193:5)::(unnamed struct at include/seastar/net/net.hh:196:9)",
        ));
        assert!(!unnamed_record_matches(
            "seastar::net::qp_stats::(unnamed struct at /seastar/include/seastar/net/other.hh:193:5)",
            "seastar::net::qp_stats::(unnamed struct at include/seastar/net/net.hh:193:5)",
        ));
        assert!(!unnamed_record_matches(
            "seastar::net::qp_stats::(unnamed union at /seastar/include/seastar/net/net.hh:193:5)",
            "seastar::net::qp_stats::(unnamed struct at include/seastar/net/net.hh:193:5)",
        ));
        assert!(same_ref_target_type("const struct sockaddr_in", "const sockaddr_in &"));
        assert!(same_pointer_return("T *const", "T *"));
        assert!(same_pointer_return("T *const", "const T *"));
        assert!(!same_pointer_return("const T *const", "T *"));
        assert!(!same_pointer_return("const T *", "T *"));
        assert!(same_pointer_return("const T *", "const T *"));
        assert!(!same_pointer_return("T *", "ns::T *"));
        assert!(!same_pointer_return("T *", "::T *"));

        // Safe narrowing IntegralCast around MaskPowerOfTwo lowers when mask fits target portable max.
        let rw_idx = json!({
            "kind": "ImplicitCastExpr",
            "castKind": "IntegralCast",
            "type": {"qualType": "int"},
            "inner": [{
                "kind": "BinaryOperator",
                "opcode": "&",
                "type": {"desugaredQualType": "unsigned long"},
                "inner": [
                    {
                        "kind": "ImplicitCastExpr",
                        "castKind": "LValueToRValue",
                        "type": {"desugaredQualType": "unsigned long"},
                        "inner": [{
                            "kind": "MemberExpr",
                            "name": "_directed_length",
                            "referencedMemberDecl": "f_dl",
                            "isArrow": true,
                            "type": {"desugaredQualType": "const unsigned long"},
                            "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const dir *"}}]
                        }]
                    },
                    {
                        "kind": "ImplicitCastExpr",
                        "castKind": "IntegralCast",
                        "type": {"desugaredQualType": "unsigned long"},
                        "inner": [{"kind": "IntegerLiteral", "type": {"qualType": "int"}, "value": "1"}]
                    }
                ]
            }]
        });
        assert_eq!(
            read(&rw_idx),
            Some(Read::MaskPowerOfTwo {
                field: "_directed_length".into(),
                modulus: 2,
            })
        );
        // Overflowing cast mask (65535 -> int, portable max 32767) must be rejected.
        let mut wide_cast_mask = rw_idx.clone();
        wide_cast_mask["inner"][0]["inner"][1]["inner"][0]["value"] = json!("65535");
        assert!(read(&wide_cast_mask).is_none());

        // Compound pointer-null predicate (`!_name || !_info`) lowers to Predicate::Or(Null, Null).
        let null_or = json!({
            "kind": "BinaryOperator",
            "opcode": "||",
            "type": {"qualType": "bool"},
            "inner": [
                {
                    "kind": "UnaryOperator",
                    "opcode": "!",
                    "type": {"qualType": "bool"},
                    "inner": [{
                        "kind": "ImplicitCastExpr",
                        "castKind": "PointerToBoolean",
                        "type": {"qualType": "bool"},
                        "inner": [{
                            "kind": "ImplicitCastExpr",
                            "castKind": "LValueToRValue",
                            "type": {"qualType": "const char *"},
                            "inner": [{
                                "kind": "MemberExpr",
                                "name": "_name",
                                "referencedMemberDecl": "f1",
                                "isArrow": true,
                                "type": {"qualType": "const char *const"},
                                "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const fam *"}}]
                            }]
                        }]
                    }]
                },
                {
                    "kind": "UnaryOperator",
                    "opcode": "!",
                    "type": {"qualType": "bool"},
                    "inner": [{
                        "kind": "ImplicitCastExpr",
                        "castKind": "PointerToBoolean",
                        "type": {"qualType": "bool"},
                        "inner": [{
                            "kind": "ImplicitCastExpr",
                            "castKind": "LValueToRValue",
                            "type": {"qualType": "const void *"},
                            "inner": [{
                                "kind": "MemberExpr",
                                "name": "_info",
                                "referencedMemberDecl": "f2",
                                "isArrow": true,
                                "type": {"qualType": "const void *const"},
                                "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const fam *"}}]
                            }]
                        }]
                    }]
                }
            ]
        });
        assert_eq!(
            read(&null_or),
            Some(Read::Predicate(Predicate::Or(
                Box::new(Predicate::Null("_name".into())),
                Box::new(Predicate::Null("_info".into())),
            )))
        );

        // 1-parameter scalar comparison: equality allowed on signed int; ordering rejected on signed int, allowed on unsigned.
        let int_param = json!({"kind": "ParmVarDecl", "id": "p_r", "name": "r", "type": {"qualType": "int"}});
        let r_eq_1 = json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "type": {"qualType": "bool"},
            "inner": [
                {
                    "kind": "ImplicitCastExpr",
                    "castKind": "LValueToRValue",
                    "type": {"qualType": "int"},
                    "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "int"}, "referencedDecl": {"id": "p_r", "name": "r"}}]
                },
                {"kind": "IntegerLiteral", "type": {"qualType": "int"}, "value": "1"}
            ]
        });
        assert_eq!(
            param_compare_const(&r_eq_1, &int_param),
            Some(Read::ParamCompareConst {
                name: "r".into(),
                index: 0,
                value: 1,
                op: "==".into(),
            })
        );
        let mut r_gt_0 = r_eq_1.clone();
        r_gt_0["opcode"] = json!(">");
        assert!(param_compare_const(&r_gt_0, &int_param).is_none());

        let u8_param = json!({"kind": "ParmVarDecl", "id": "p_b", "name": "b", "type": {"qualType": "unsigned char"}});
        let b_lt_4 = json!({
            "kind": "BinaryOperator",
            "opcode": "<",
            "type": {"qualType": "bool"},
            "inner": [
                {
                    "kind": "ImplicitCastExpr",
                    "castKind": "IntegralCast",
                    "type": {"qualType": "int"},
                    "inner": [{
                        "kind": "ImplicitCastExpr",
                        "castKind": "LValueToRValue",
                        "type": {"qualType": "unsigned char"},
                        "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "unsigned char"}, "referencedDecl": {"id": "p_b", "name": "b"}}]
                    }]
                },
                {"kind": "IntegerLiteral", "type": {"qualType": "int"}, "value": "4"}
            ]
        });
        assert_eq!(
            param_compare_const(&b_lt_4, &u8_param),
            Some(Read::ParamCompareConst {
                name: "b".into(),
                index: 0,
                value: 4,
                op: "<".into(),
            })
        );

        // Templated raw-pointer equality matches primary template & rejects mismatched pointer types.
        let tpl_param = json!({"kind": "ParmVarDecl", "id": "p_o", "name": "o", "type": {"qualType": "const weak_ptr<T> &"}});
        let tpl_eq = json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "type": {"qualType": "<dependent type>"},
            "inner": [
                {
                    "kind": "MemberExpr",
                    "name": "_ptr",
                    "referencedMemberDecl": "f_ptr",
                    "isArrow": true,
                    "type": {"qualType": "T *const"},
                    "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const weak_ptr<T> *"}}]
                },
                {
                    "kind": "MemberExpr",
                    "name": "_ptr",
                    "referencedMemberDecl": "f_ptr",
                    "isArrow": false,
                    "type": {"qualType": "T *const"},
                    "inner": [{"kind": "DeclRefExpr", "type": {"qualType": "const weak_ptr<T>"}, "referencedDecl": {"id": "p_o", "name": "o"}}]
                }
            ]
        });
        assert_eq!(
            member_eq_param(&tpl_eq, &tpl_param, "weak_ptr", true),
            Some(Read::FieldCompareParam {
                param: "o".into(),
                pairs: vec![("_ptr".into(), "_ptr".into())],
                negated: false,
            })
        );
        let mut bad_tpl_eq = tpl_eq.clone();
        bad_tpl_eq["inner"][1]["type"]["qualType"] = json!("U *const");
        assert!(member_eq_param(&bad_tpl_eq, &tpl_param, "weak_ptr", true).is_none());

        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
            let dir = tempfile::tempdir().unwrap();
            let file = dir.path().join("ordering_and_eq.hh");
            std::fs::write(
                &file,
                r#"
#include <cstddef>
template<class T> struct Weak {
    T *_ptr;
    bool operator==(const Weak& o) const noexcept { return _ptr == o._ptr; }
    bool operator!=(const Weak& o) const noexcept { return _ptr != o._ptr; }
};
template struct Weak<int>;
struct Dir {
    size_t _directed_length;
    int rw_idx() const noexcept { return _directed_length & 0x1; }
};
struct Fam {
    const char *_name;
    const void *_info;
    bool end() const { return !_name || !_info; }
};
struct Meter {
    unsigned long _avail;
    unsigned long _limit;
    int _sa;
    int _sb;
    bool full() const noexcept { return _avail >= _limit; }
    bool signed_lt() const noexcept { return _sa < _sb; }
};
inline bool is_zero_byte(unsigned char b) noexcept { return b == 0; }
inline bool is_one_int(int r) noexcept { return r == 1; }
inline bool is_pos_int(int r) noexcept { return r > 0; }
"#,
            )
            .unwrap();
            let out = std::process::Command::new("clang++")
                .args(["-std=c++23", "-fsyntax-only", "-Xclang", "-ast-dump=json"])
                .arg(&file)
                .output()
                .unwrap();
            assert!(out.status.success());
            let root: Value = serde_json::from_slice(&out.stdout).unwrap();
            fn find_all<'a>(n: &'a Value, kind: &str, name: &str, out: &mut Vec<&'a Value>) {
                if n["kind"] == kind && n["name"] == name {
                    out.push(n);
                }
                for c in children(n) {
                    find_all(c, kind, name, out);
                }
            }
            // Weak<T> primary template and Weak<int> specialization must agree on operator==.
            let mut eqs = Vec::new();
            find_all(&root, "CXXMethodDecl", "operator==", &mut eqs);
            assert!(eqs.len() >= 2);
            let weak_sidecar = r#"
//@ target Weak::operator==(const Weak<T> &) const noexcept
//@ bind {"canonical_signature":"bool (const Weak<T> &) const noexcept","id":"clang:weak_eq","owner":{"column":10,"file":"ordering_and_eq.hh","line":5,"offset":50},"ownership":"definition","profiles":{},"qualifiers":{"const":true,"exception_specification":4,"ref":"none","static":false},"template_context":[{"constraints":[],"display_name":"Weak<T>","kind":"ClassTemplate","name":"Weak","usr":"c:@ST>1#T@Weak"}],"template_parameters":[],"toolchain":"tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._ptr == o._ptr)
//@ throws false
//@ modifies nothing
bool c1(const void* self, const void* o) noexcept;
"#;
            let weak_block = &contracts_sidecar::parse_sidecar_str(
                "ordering_and_eq.hh.contracts.hpp",
                weak_sidecar,
                Some("ordering_and_eq.hh"),
            )
            .unwrap()
            .target_blocks[0];
            let lowered_eqs: Vec<_> = eqs.iter().map(|m| lower(weak_block, m)).collect();
            let want_eq = Some(Member::Getter(Read::FieldCompareParam {
                param: "o".into(),
                pairs: vec![("_ptr".into(), "_ptr".into())],
                negated: false,
            }));
            assert!(lowered_eqs.iter().all(|got| got == &want_eq));

            let mut rw = Vec::new();
            find_all(&root, "CXXMethodDecl", "rw_idx", &mut rw);
            let dir_sidecar = r#"
//@ target Dir::rw_idx() const noexcept
//@ bind {"canonical_signature":"int () const noexcept","id":"clang:rw_idx","owner":{"column":9,"file":"ordering_and_eq.hh","line":11,"offset":100},"ownership":"definition","profiles":{},"qualifiers":{"const":true,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[],"toolchain":"tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._directed_length % 2)
//@ throws false
//@ modifies nothing
int c1(const void* self) noexcept;
"#;
            let dir_block = &contracts_sidecar::parse_sidecar_str(
                "ordering_and_eq.hh.contracts.hpp",
                dir_sidecar,
                Some("ordering_and_eq.hh"),
            )
            .unwrap()
            .target_blocks[0];
            assert_eq!(
                lower(dir_block, rw[0]),
                Some(Member::Getter(Read::MaskPowerOfTwo {
                    field: "_directed_length".into(),
                    modulus: 2,
                }))
            );

            let mut fam_end = Vec::new();
            find_all(&root, "CXXMethodDecl", "end", &mut fam_end);
            let fam_sidecar = r#"
//@ target Fam::end() const
//@ bind {"canonical_signature":"bool () const","id":"clang:fam_end","owner":{"column":10,"file":"ordering_and_eq.hh","line":16,"offset":150},"ownership":"definition","profiles":{},"qualifiers":{"const":true,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[],"toolchain":"tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._name == nullptr || self._info == nullptr)
//@ throws false
//@ modifies nothing
bool c1(const void* self);
"#;
            let fam_block = &contracts_sidecar::parse_sidecar_str(
                "ordering_and_eq.hh.contracts.hpp",
                fam_sidecar,
                Some("ordering_and_eq.hh"),
            )
            .unwrap()
            .target_blocks[0];
            assert_eq!(
                lower(fam_block, fam_end[0]),
                Some(Member::Getter(Read::Predicate(Predicate::Or(
                    Box::new(Predicate::Null("_name".into())),
                    Box::new(Predicate::Null("_info".into())),
                ))))
            );

            let mut full = Vec::new();
            find_all(&root, "CXXMethodDecl", "full", &mut full);
            let full_sidecar = r#"
//@ target Meter::full() const noexcept
//@ bind {"canonical_signature":"bool () const noexcept","id":"clang:meter_full","owner":{"column":10,"file":"ordering_and_eq.hh","line":23,"offset":200},"ownership":"definition","profiles":{},"qualifiers":{"const":true,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[],"toolchain":"tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._avail >= self._limit)
//@ throws false
//@ modifies nothing
bool c1(const void* self) noexcept;
"#;
            let full_block = &contracts_sidecar::parse_sidecar_str(
                "ordering_and_eq.hh.contracts.hpp",
                full_sidecar,
                Some("ordering_and_eq.hh"),
            )
            .unwrap()
            .target_blocks[0];
            assert_eq!(
                lower(full_block, full[0]),
                Some(Member::Getter(Read::CompareFields {
                    left: "_avail".into(),
                    right: "_limit".into(),
                    op: ">=".into(),
                }))
            );

            let mut signed_lt = Vec::new();
            find_all(&root, "CXXMethodDecl", "signed_lt", &mut signed_lt);
            let slt_sidecar = full_sidecar
                .replace("full", "signed_lt")
                .replace("_avail >= _limit", "_sa < _sb");
            let slt_block = &contracts_sidecar::parse_sidecar_str(
                "ordering_and_eq.hh.contracts.hpp",
                &slt_sidecar,
                Some("ordering_and_eq.hh"),
            )
            .unwrap()
            .target_blocks[0];
            assert!(lower(slt_block, signed_lt[0]).is_none());

            for (fname, sig, expected) in [
                (
                    "is_zero_byte",
                    "bool (unsigned char) noexcept",
                    Some(Member::Getter(Read::ParamCompareConst {
                        name: "b".into(),
                        index: 0,
                        value: 0,
                        op: "==".into(),
                    })),
                ),
                (
                    "is_one_int",
                    "bool (int) noexcept",
                    Some(Member::Getter(Read::ParamCompareConst {
                        name: "r".into(),
                        index: 0,
                        value: 1,
                        op: "==".into(),
                    })),
                ),
                ("is_pos_int", "bool (int) noexcept", None),
            ] {
                let mut fns = Vec::new();
                find_all(&root, "FunctionDecl", fname, &mut fns);
                let sc = format!(
                    r#"
//@ target {fname}({sig})
//@ bind {{"canonical_signature":"{sig}","id":"clang:{fname}","owner":{{"column":13,"file":"ordering_and_eq.hh","line":26,"offset":250}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (b == 0)
//@ throws false
//@ modifies nothing
bool c1(int x) noexcept;
"#
                );
                let blk = &contracts_sidecar::parse_sidecar_str(
                    "ordering_and_eq.hh.contracts.hpp",
                    &sc,
                    Some("ordering_and_eq.hh"),
                )
                .unwrap()
                .target_blocks[0];
                assert_eq!(lower(blk, fns[0]), expected, "{fname}");
            }

            // End-to-end extract_from_reader on real Clang 22 AST covering:
            // - same-line lambda inside a function body (nested descent + inherited line)
            // - const-field constructor
            // - ParenListExpr(nullptr) template constructor
            // - noexcept copy-initialization of enum-like struct in constructor
            // - dependent pointer setter `_container = container;`
            // - compound `(_weight > 0) && (_size > 0)` predicate
            let e2e_file = dir.path().join("e2e_features.hh");
            let e2e_src = r#"#include <cstddef>
namespace demo {
struct tag { unsigned _id; };
struct ticket {
    unsigned _weight;
    unsigned _size;
    bool is_non_zero() const noexcept { return (_weight > 0) && (_size > 0); }
};
struct cfg {
    const unsigned _max_queues;
    explicit cfg(unsigned max_queues) noexcept : _max_queues(max_queues) {}
};
struct task {
    tag _sg;
    explicit task(tag sg) noexcept : _sg(sg) {}
    void set_sg(tag sg) noexcept { _sg = sg; }
};
struct biased_tag {
    unsigned _id;
    biased_tag& operator=(const biased_tag& o) noexcept { _id = o._id + 1; return *this; }
};
struct throwing_tag {
    unsigned _id;
    throwing_tag& operator=(const throwing_tag& o) { _id = o._id; return *this; }
};
struct brace_buf {
    bool _immediate;
    unsigned _front;
    biased_tag _biased;
    throwing_tag _bad;
    explicit brace_buf(bool immediate) noexcept : _immediate{immediate}, _front{0} {}
    bool empty() const noexcept { return !_front; }
    void set_biased(biased_tag b) { _biased = b; }
    void set_bad(throwing_tag b) { _bad = b; }
};
template<class T> struct buf {
    T *_buffer;
    size_t _size;
    buf() noexcept : _buffer(nullptr), _size(0) {}
};
template<class S> struct svc {
    S *_container = nullptr;
    void set_container(S *container) noexcept { _container = container; }
};
template<class F> bool apply(F f) { return f(0); }
inline bool check_zero() { return apply([](unsigned char b) { return b == 0; }); }
}
"#;
            std::fs::write(&e2e_file, e2e_src).unwrap();
            let e2e_out = std::process::Command::new("clang++")
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=demo::",
                ])
                .arg(&e2e_file)
                .output()
                .unwrap();
            assert!(e2e_out.status.success());
            let e2e_json = String::from_utf8(e2e_out.stdout).unwrap();
            let loc_of = |needle: &str| -> (usize, u64, u64) {
                let off = e2e_src.find(needle).unwrap();
                let prefix = &e2e_src[..off];
                let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = (off - prefix.rfind('\n').map_or(0, |i| i + 1)) + 1;
                (line, col as u64, off as u64)
            };
            let (l1, c1, o1) = loc_of("is_non_zero");
            let (l2, c2, o2) = loc_of("cfg(unsigned");
            let (l3, c3, o3) = loc_of("task(tag");
            let (l4, c4, o4) = loc_of("buf() noexcept");
            let (l5, c5, o5) = loc_of("set_container");
            let (l6, c6, o6) = loc_of("[](unsigned char");
            let (l7, c7, o7) = loc_of("set_sg");
            let (l8, c8, o8) = loc_of("brace_buf(bool");
            let (l9, c9, o9) = loc_of("empty() const");
            let (l10, c10, o10) = loc_of("set_bad");
            let (l11, c11, o11) = loc_of("set_biased");
            let e2e_sidecar = format!(
                r#"
//@ target demo::ticket::is_non_zero() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:e2e_nz","owner":{{"column":{c1},"file":"e2e_features.hh","line":{l1},"offset":{o1}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._weight > 0 && self._size > 0)
//@ throws false
//@ modifies nothing
bool c1(const void* self) noexcept;

//@ target demo::cfg::cfg(unsigned int) noexcept
//@ bind {{"canonical_signature":"void (unsigned int) noexcept","id":"clang:e2e_cfg","owner":{{"column":{c2},"file":"e2e_features.hh","line":{l2},"offset":{o2}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._max_queues == max_queues
//@ throws false
//@ modifies self
void c2(void* self, unsigned int max_queues) noexcept;

//@ target demo::task::task(demo::tag) noexcept
//@ bind {{"canonical_signature":"void (demo::tag) noexcept","id":"clang:e2e_task","owner":{{"column":{c3},"file":"e2e_features.hh","line":{l3},"offset":{o3}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._sg == sg
//@ throws false
//@ modifies self
void c3(void* self, int sg) noexcept;

//@ target demo::buf::buf<T>() noexcept
//@ bind {{"canonical_signature":"void () noexcept","id":"clang:e2e_buf","owner":{{"column":{c4},"file":"e2e_features.hh","line":{l4},"offset":{o4}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[{{"constraints":[],"display_name":"buf<T>","kind":"ClassTemplate","name":"buf","usr":"c:@N@demo@ST>1#T@buf"}}],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._buffer == 0 && self._size == 0
//@ throws false
//@ modifies self
void c4(void* self) noexcept;

//@ target demo::svc::set_container(type-parameter-0-0 *) noexcept
//@ bind {{"canonical_signature":"void (type-parameter-0-0 *) noexcept","id":"clang:e2e_svc","owner":{{"column":{c5},"file":"e2e_features.hh","line":{l5},"offset":{o5}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[{{"constraints":[],"display_name":"svc<S>","kind":"ClassTemplate","name":"svc","usr":"c:@N@demo@ST>1#T@svc"}}],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._container == container
//@ throws false
//@ modifies self
void c5(void* self, void* container) noexcept;

//@ target demo::check_zero::(lambda at e2e_features.hh:{l6}:{c6})::operator()(unsigned char) const
//@ bind {{"canonical_signature":"bool (unsigned char) const","id":"clang:e2e_lam","owner":{{"column":{c6},"file":"e2e_features.hh","line":{l6},"offset":{o6}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (b == 0)
//@ throws false
//@ modifies nothing
bool c6(const void* self, unsigned char b);

//@ target demo::task::set_sg(demo::tag) noexcept
//@ bind {{"canonical_signature":"void (demo::tag) noexcept","id":"clang:e2e_set_sg","owner":{{"column":{c7},"file":"e2e_features.hh","line":{l7},"offset":{o7}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._sg == sg
//@ throws false
//@ modifies self
void c7(void* self, int sg) noexcept;

//@ target demo::brace_buf::brace_buf(bool) noexcept
//@ bind {{"canonical_signature":"void (bool) noexcept","id":"clang:e2e_brace","owner":{{"column":{c8},"file":"e2e_features.hh","line":{l8},"offset":{o8}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._immediate == immediate && self._front == 0
//@ throws false
//@ modifies self
void c8(void* self, bool immediate) noexcept;

//@ target demo::brace_buf::empty() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:e2e_empty","owner":{{"column":{c9},"file":"e2e_features.hh","line":{l9},"offset":{o9}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._front == 0)
//@ throws false
//@ modifies nothing
bool c9(const void* self) noexcept;

//@ target demo::brace_buf::set_bad(demo::throwing_tag)
//@ bind {{"canonical_signature":"void (demo::throwing_tag)","id":"clang:e2e_bad","owner":{{"column":{c10},"file":"e2e_features.hh","line":{l10},"offset":{o10}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._bad == b
//@ throws true
//@ modifies self
void c10(void* self, int b);

//@ target demo::brace_buf::set_biased(demo::biased_tag)
//@ bind {{"canonical_signature":"void (demo::biased_tag)","id":"clang:e2e_biased","owner":{{"column":{c11},"file":"e2e_features.hh","line":{l11},"offset":{o11}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._biased == b
//@ throws true
//@ modifies self
void c11(void* self, int b);
"#
            );
            let e2e_parsed = contracts_sidecar::parse_sidecar_str(
                "e2e_features.hh.contracts.hpp",
                &e2e_sidecar,
                Some("e2e_features.hh"),
            )
            .unwrap();
            let refs: Vec<_> = e2e_parsed.target_blocks.iter().collect();
            let extracted =
                extract_from_reader(dir.path(), std::io::Cursor::new(e2e_json.as_bytes()), &refs)
                    .unwrap();
            let fragmented =
                std::io::BufReader::with_capacity(7, e2e_json.trim_end_matches('\n').as_bytes());
            assert_eq!(
                extract_from_reader(dir.path(), fragmented, &refs).unwrap(),
                extracted
            );
            assert_eq!(
                extracted.get("clang:e2e_nz"),
                Some(&Member::Getter(Read::Predicate(Predicate::And(
                    Box::new(Predicate::GtZero("_weight".into())),
                    Box::new(Predicate::GtZero("_size".into())),
                ))))
            );
            assert_eq!(
                extracted.get("clang:e2e_cfg"),
                Some(&Member::Constructor {
                    parameters: vec!["max_queues".into()],
                    fields: BTreeMap::from([("_max_queues".into(), Initial::Parameter(0))]),
                })
            );
            assert_eq!(
                extracted.get("clang:e2e_task"),
                Some(&Member::Constructor {
                    parameters: vec!["sg".into()],
                    fields: BTreeMap::from([("_sg".into(), Initial::Parameter(0))]),
                })
            );
            assert_eq!(
                extracted.get("clang:e2e_buf"),
                Some(&Member::Constructor {
                    parameters: vec![],
                    fields: BTreeMap::from([
                        ("_buffer".into(), Initial::Zero),
                        ("_size".into(), Initial::Zero),
                    ]),
                })
            );
            assert_eq!(
                extracted.get("clang:e2e_svc"),
                Some(&Member::Setter {
                    parameters: vec!["container".into()],
                    assignments: BTreeMap::from([("_container".into(), Initial::Parameter(0))]),
                })
            );
            assert_eq!(
                extracted.get("clang:e2e_lam"),
                Some(&Member::Getter(Read::ParamCompareConst {
                    name: "b".into(),
                    index: 0,
                    value: 0,
                    op: "==".into(),
                }))
            );
            assert_eq!(
                extracted.get("clang:e2e_set_sg"),
                Some(&Member::Setter {
                    parameters: vec!["sg".into()],
                    assignments: BTreeMap::from([("_sg".into(), Initial::Parameter(0))]),
                })
            );
            assert_eq!(
                extracted.get("clang:e2e_brace"),
                Some(&Member::Constructor {
                    parameters: vec!["immediate".into()],
                    fields: BTreeMap::from([
                        ("_front".into(), Initial::Zero),
                        ("_immediate".into(), Initial::Parameter(0)),
                    ]),
                })
            );
            assert_eq!(
                extracted.get("clang:e2e_empty"),
                Some(&Member::Getter(Read::CompareZero {
                    field: "_front".into(),
                    op: "==".into(),
                }))
            );
            assert!(!extracted.contains_key("clang:e2e_bad"));
            assert!(!extracted.contains_key("clang:e2e_biased"));
            assert_eq!(extract(dir.path(), &e2e_json, &refs).unwrap(), extracted);
            // Even a matching signature needs an observed trivial definition.
            for invalid in [
                e2e_json.replace(r#""trivial": true"#, r#""trivial": false"#),
                e2e_json.replace(r#""explicitlyDefaulted": "default""#, r#""explicitlyDefaulted": "deleted""#),
            ] {
                let rejected = extract(dir.path(), &invalid, &refs).unwrap();
                assert!(!rejected.contains_key("clang:e2e_set_sg"));
                assert!(rejected.contains_key("clang:e2e_empty"));
            }
        }

        let ptr_member = json!({
            "kind": "MemberExpr",
            "name": "_p",
            "isArrow": true,
            "referencedMemberDecl": "f_p",
            "type": {"qualType": "T *const"},
            "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const demo::Box<T> *"}}]
        });
        assert_eq!(
            dependent_pointer_compare(&ptr_member, &BTreeMap::new()),
            Some(Read::CompareNullPtr {
                field: "_p".into(),
                is_not_null: true,
            })
        );
        let eq_null = json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "type": {"qualType": "bool"},
            "inner": [
                ptr_member,
                {"kind": "CXXNullPtrLiteralExpr", "type": {"qualType": "std::nullptr_t"}}
            ]
        });
        assert_eq!(
            dependent_pointer_compare(&eq_null, &BTreeMap::new()),
            Some(Read::CompareNullPtr {
                field: "_p".into(),
                is_not_null: false,
            })
        );
        assert!(receiver_matches_mode(&eq_null, "demo::Box", true));
        let non_ptr_member = json!({
            "kind": "MemberExpr",
            "name": "_obj",
            "isArrow": true,
            "referencedMemberDecl": "f_obj",
            "type": {"qualType": "demo::SmartPtr<T>"},
            "inner": [{"kind": "CXXThisExpr", "type": {"qualType": "const demo::Box<T> *"}}]
        });
        assert!(dependent_pointer_compare(&non_ptr_member, &BTreeMap::new()).is_none());

        assert!(copyable_value_type(
            "std::chrono::duration<long, std::ratio<1, 1000>>"
        ));
        assert!(copyable_value_type("demo::bool_class<demo::tag>"));
        assert!(copyable_value_type("std::optional<unsigned int>"));
        assert!(same_qualified_name(
            "bool_class<tag>",
            "demo::bool_class<demo::tag>"
        ));
        assert!(same_qualified_name(
            "bool_class<demo::tag>",
            "bool_class<tag>"
        ));
        assert!(same_qualified_name(
            "duration<long, ratio<1, 1000>>",
            "demo::duration<long, demo::ratio<1, 1000>>"
        ));
        assert!(!same_qualified_name(
            "bool_class<other::tag>",
            "demo::bool_class<demo::tag>"
        ));
        assert!(!same_qualified_name(
            "duration<long, ratio<1, 100>>",
            "demo::duration<long, demo::ratio<1, 1000>>"
        ));
        assert!(!copyable_value_type("type-parameter-0-0"));
        assert!(!copyable_value_type("demo::box<type-parameter-0-0>"));
        assert!(!copyable_value_type("<dependent type>"));
        assert!(!copyable_value_type("demo::broken<int"));

        if let Some(clang) = ["clang++", "clang++-22"]
            .into_iter()
            .find(|c| std::process::Command::new(c).arg("--version").output().is_ok())
        {
            let dir = tempfile::tempdir().unwrap();
            let src = dir.path().join("templated_val_e2e.cc");
            let cpp = r#"
namespace demo {
template <typename Tag>
struct bool_class {
    bool v;
};
struct tag {};
template <long N, long D>
struct ratio {};
template <typename Rep, typename Period>
struct duration {
    Rep count;
};
template <typename T>
struct throwing_box {
    T v;
    throwing_box(const throwing_box& o) : v(o.v) {}
    throwing_box& operator=(const throwing_box& o) { v = o.v; return *this; }
};
struct holder {
    bool_class<tag> _flag;
    duration<long, ratio<1, 1000>> _dur;
    throwing_box<int> _bad;
    holder(bool_class<tag> flag, duration<long, ratio<1, 1000>> dur, throwing_box<int> bad) noexcept
        : _flag(flag), _dur(dur), _bad(bad) {}
    bool_class<tag> flag() const noexcept { return _flag; }
    duration<long, ratio<1, 1000>> dur() const noexcept { return _dur; }
    throwing_box<int> bad() const { return _bad; }
    void set_dur(duration<long, ratio<1, 1000>> d) noexcept { _dur = d; }
    void set_bad(throwing_box<int> b) { _bad = b; }
};
}
"#;
            std::fs::write(&src, cpp).unwrap();
            let out = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=demo::",
                ])
                .arg(&src)
                .output()
                .unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            let json_str = String::from_utf8(out.stdout).unwrap();
            let loc_of = |needle: &str| -> (u64, u64, u64) {
                let off = cpp.find(needle).unwrap();
                let prefix = &cpp[..off];
                let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = (off - prefix.rfind('\n').map_or(0, |i| i + 1)) + 1;
                (line as u64, col as u64, off as u64)
            };
            let (l1, c1, o1) = loc_of("holder(bool_class");
            let (l2, c2, o2) = loc_of("flag() const");
            let (l3, c3, o3) = loc_of("dur() const");
            let (l4, c4, o4) = loc_of("bad() const");
            let (l5, c5, o5) = loc_of("set_dur(");
            let (l6, c6, o6) = loc_of("set_bad(");
            let tv_sidecar = format!(
                r#"
//@ target demo::holder::holder(demo::bool_class<demo::tag>, demo::duration<long, demo::ratio<1, 1000>>, demo::throwing_box<int>) noexcept
//@ bind {{"canonical_signature":"void (demo::bool_class<demo::tag>, demo::duration<long, demo::ratio<1, 1000>>, demo::throwing_box<int>) noexcept","id":"clang:tv_ctor","owner":{{"column":{c1},"file":"templated_val_e2e.cc","line":{l1},"offset":{o1}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._flag == flag && self._dur == dur
//@ throws false
//@ modifies self
void c1(void* self, int flag, int dur, int bad) noexcept;

//@ target demo::holder::flag() const noexcept
//@ bind {{"canonical_signature":"demo::bool_class<demo::tag> () const noexcept","id":"clang:tv_flag","owner":{{"column":{c2},"file":"templated_val_e2e.cc","line":{l2},"offset":{o2}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._flag
//@ throws false
//@ modifies nothing
void c2(const void* self) noexcept;

//@ target demo::holder::dur() const noexcept
//@ bind {{"canonical_signature":"demo::duration<long, demo::ratio<1, 1000>> () const noexcept","id":"clang:tv_dur","owner":{{"column":{c3},"file":"templated_val_e2e.cc","line":{l3},"offset":{o3}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._dur
//@ throws false
//@ modifies nothing
void c3(const void* self) noexcept;

//@ target demo::holder::bad() const
//@ bind {{"canonical_signature":"demo::throwing_box<int> () const","id":"clang:tv_bad","owner":{{"column":{c4},"file":"templated_val_e2e.cc","line":{l4},"offset":{o4}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._bad
//@ throws true
//@ modifies nothing
void c4(const void* self);

//@ target demo::holder::set_dur(demo::duration<long, demo::ratio<1, 1000>>) noexcept
//@ bind {{"canonical_signature":"void (demo::duration<long, demo::ratio<1, 1000>>) noexcept","id":"clang:tv_set_dur","owner":{{"column":{c5},"file":"templated_val_e2e.cc","line":{l5},"offset":{o5}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._dur == d
//@ throws false
//@ modifies self
void c5(void* self, int d) noexcept;

//@ target demo::holder::set_bad(demo::throwing_box<int>)
//@ bind {{"canonical_signature":"void (demo::throwing_box<int>)","id":"clang:tv_set_bad","owner":{{"column":{c6},"file":"templated_val_e2e.cc","line":{l6},"offset":{o6}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._bad == b
//@ throws true
//@ modifies self
void c6(void* self, int b);
"#
            );
            let tv_parsed = contracts_sidecar::parse_sidecar_str(
                "templated_val_e2e.cc.contracts.hpp",
                &tv_sidecar,
                Some("templated_val_e2e.cc"),
            )
            .unwrap();
            let refs: Vec<&TargetBlock> = tv_parsed.target_blocks.iter().collect();
            let extracted =
                extract_from_reader(dir.path(), std::io::Cursor::new(json_str.as_bytes()), &refs)
                    .unwrap();
            assert_eq!(
                extracted.get("clang:tv_ctor"),
                Some(&Member::Constructor {
                    parameters: vec!["flag".into(), "dur".into(), "bad".into()],
                    fields: BTreeMap::from([
                        ("_flag".into(), Initial::Parameter(0)),
                        ("_dur".into(), Initial::Parameter(1)),
                    ]),
                })
            );
            assert_eq!(
                extracted.get("clang:tv_flag"),
                Some(&Member::Getter(Read::CopyField("_flag".into())))
            );
            assert_eq!(
                extracted.get("clang:tv_dur"),
                Some(&Member::Getter(Read::CopyField("_dur".into())))
            );
            assert_eq!(
                extracted.get("clang:tv_set_dur"),
                Some(&Member::Setter {
                    parameters: vec!["d".into()],
                    assignments: BTreeMap::from([("_dur".into(), Initial::Parameter(0))]),
                })
            );
            assert!(!extracted.contains_key("clang:tv_bad"));
            assert!(!extracted.contains_key("clang:tv_set_bad"));

            // Real Clang 22 E2E test for unsigned left shifts, param-compare-any,
            // param field projections, multi-param inert parameter returns, and
            // non-static inert-param constant lambdas.
            let src2 = dir.path().join("stateless_ext_e2e.cc");
            let cpp2 = r#"#include <cstddef>
namespace ext {
struct label_key { size_t hash; };
struct key_hasher {
    size_t operator()(const label_key& lk) const noexcept { return lk.hash; }
};
struct visitor {
    bool visit_group_start(const label_key& name, bool used) { return used; }
};
struct ch {
    static bool is_inet(unsigned short family) { return family == 2 || family == 10; }
};
struct non_inert {
    ~non_inert() {}
};
struct bad_const {
    bool ignore_non_inert(non_inert x) const { return true; }
};
constexpr size_t operator""_KiB(unsigned long long n) { return n << 10; }
constexpr size_t bad_shift(unsigned long long n) { return n << 64; }
inline bool const_lambda_call(const label_key& k) {
    auto fn = [](const label_key&) { return true; };
    return fn(k);
}
}
"#;
            std::fs::write(&src2, cpp2).unwrap();
            let out2 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=ext::",
                ])
                .arg(&src2)
                .output()
                .unwrap();
            assert!(out2.status.success(), "{}", String::from_utf8_lossy(&out2.stderr));
            let json2 = String::from_utf8(out2.stdout).unwrap();
            let loc2 = |needle: &str| -> (u64, u64, u64) {
                let off = cpp2.find(needle).unwrap();
                let prefix = &cpp2[..off];
                let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = (off - prefix.rfind('\n').map_or(0, |i| i + 1)) + 1;
                (line as u64, col as u64, off as u64)
            };
            let (l1, c1, o1) = loc2("operator()(const label_key& lk)");
            let (l2, c2, o2) = loc2("visit_group_start(");
            let (l3, c3, o3) = loc2("is_inet(");
            let (l4, c4, o4) = loc2("operator\"\"_KiB");
            let (l5, c5, o5) = loc2("bad_shift(");
            let (l6, c6, o6) = loc2("ignore_non_inert(");
            let (l7, c7, o7) = loc2("[](const label_key&)");
            let sc2 = format!(
                r#"
//@ target ext::key_hasher::operator()(const ext::label_key &) const noexcept
//@ bind {{"canonical_signature":"unsigned long (const ext::label_key &) const noexcept","id":"clang:se_hash","owner":{{"column":{c1},"file":"stateless_ext_e2e.cc","line":{l1},"offset":{o1}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == lk.hash
//@ throws false
//@ modifies nothing
unsigned long c1(const void* self, const void* lk) noexcept;

//@ target ext::visitor::visit_group_start(const ext::label_key &, bool)
//@ bind {{"canonical_signature":"bool (const ext::label_key &, bool)","id":"clang:se_visit","owner":{{"column":{c2},"file":"stateless_ext_e2e.cc","line":{l2},"offset":{o2}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == used
//@ throws false
//@ modifies nothing
bool c2(void* self, const void* name, bool used);

//@ target ext::ch::is_inet(unsigned short)
//@ bind {{"canonical_signature":"bool (unsigned short)","id":"clang:se_inet","owner":{{"column":{c3},"file":"stateless_ext_e2e.cc","line":{l3},"offset":{o3}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":true}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (family == 2 || family == 10)
//@ throws false
//@ modifies nothing
bool c3(unsigned short family);

//@ target ext::operator""_KiB(unsigned long long)
//@ bind {{"canonical_signature":"unsigned long (unsigned long long)","id":"clang:se_kib","owner":{{"column":{c4},"file":"stateless_ext_e2e.cc","line":{l4},"offset":{o4}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == n * 1024
//@ throws false
//@ modifies nothing
unsigned long c4(unsigned long long n);

//@ target ext::bad_shift(unsigned long long)
//@ bind {{"canonical_signature":"unsigned long (unsigned long long)","id":"clang:se_bad_shift","owner":{{"column":{c5},"file":"stateless_ext_e2e.cc","line":{l5},"offset":{o5}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == n * 0
//@ throws false
//@ modifies nothing
unsigned long c5(unsigned long long n);

//@ target ext::bad_const::ignore_non_inert(ext::non_inert) const
//@ bind {{"canonical_signature":"bool (ext::non_inert) const","id":"clang:se_bad_const","owner":{{"column":{c6},"file":"stateless_ext_e2e.cc","line":{l6},"offset":{o6}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result
//@ throws false
//@ modifies nothing
bool c6(const void* self, int x);

//@ target ext::const_lambda_call::(lambda at stateless_ext_e2e.cc:{l7}:{c7})::operator()(const ext::label_key &) const
//@ bind {{"canonical_signature":"bool (const ext::label_key &) const","id":"clang:se_lam","owner":{{"column":{c7},"file":"stateless_ext_e2e.cc","line":{l7},"offset":{o7}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result
//@ throws false
//@ modifies nothing
bool c7(const void* self, const void* arg0);
"#
            );
            let parsed2 = contracts_sidecar::parse_sidecar_str(
                "stateless_ext_e2e.cc.contracts.hpp",
                &sc2,
                Some("stateless_ext_e2e.cc"),
            )
            .unwrap();
            let refs2: Vec<&TargetBlock> = parsed2.target_blocks.iter().collect();
            let ext2 =
                extract_from_reader(dir.path(), std::io::Cursor::new(json2.as_bytes()), &refs2)
                    .unwrap();
            assert_eq!(
                ext2.get("clang:se_hash"),
                Some(&Member::Getter(Read::ParamField {
                    param: "lk".into(),
                    field: "hash".into(),
                }))
            );
            assert_eq!(
                ext2.get("clang:se_visit"),
                Some(&Member::Getter(Read::Parameter {
                    name: "used".into(),
                    index: 1,
                }))
            );
            assert_eq!(
                ext2.get("clang:se_inet"),
                Some(&Member::Getter(Read::ParamCompareAny {
                    name: "family".into(),
                    index: 0,
                    values: vec![2, 10],
                }))
            );
            assert_eq!(
                ext2.get("clang:se_kib"),
                Some(&Member::Getter(Read::ParamShiftLeft {
                    name: "n".into(),
                    index: 0,
                    shift: 10,
                    width: 64,
                }))
            );
            assert_eq!(
                ext2.get("clang:se_lam"),
                Some(&Member::Getter(Read::Constant {
                    value: 1,
                    is_bool: true,
                }))
            );
            assert!(!ext2.contains_key("clang:se_bad_shift"));
            assert!(!ext2.contains_key("clang:se_bad_const"));

            // Real Clang 22 E2E test for stateless empty-body void NoOps
            // (free function, static method, inert-param lambda) and function-local
            // class receiver matching.
            let src3 = dir.path().join("noop_and_local_e2e.cc");
            let cpp3 = r#"
namespace loc {
struct err {};
struct non_inert { ~non_inert() {} };
inline void ntoh() {}
inline void bad_noop(non_inert x) {}
struct holder {
    static void static_nop() {}
};
inline unsigned make_local() {
    class local_iface final {
        unsigned _index = 7;
    public:
        unsigned index() const { return _index; }
    };
    auto handler = [](const err&) {};
    handler(err{});
    local_iface iface;
    return iface.index();
}
}
"#;
            std::fs::write(&src3, cpp3).unwrap();
            let out3 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=loc::",
                ])
                .arg(&src3)
                .output()
                .unwrap();
            assert!(out3.status.success(), "{}", String::from_utf8_lossy(&out3.stderr));
            let json3 = String::from_utf8(out3.stdout).unwrap();
            let loc3 = |needle: &str| -> (u64, u64, u64) {
                let off = cpp3.find(needle).unwrap();
                let prefix = &cpp3[..off];
                let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = (off - prefix.rfind('\n').map_or(0, |i| i + 1)) + 1;
                (line as u64, col as u64, off as u64)
            };
            let (l1, c1, o1) = loc3("ntoh()");
            let (l2, c2, o2) = loc3("bad_noop(");
            let (l3, c3, o3) = loc3("static_nop()");
            let (l4, c4, o4) = loc3("index() const");
            let (l5, c5, o5) = loc3("[](const err&)");
            let sc3 = format!(
                r#"
//@ target loc::ntoh()
//@ bind {{"canonical_signature":"void ()","id":"clang:nl_ntoh","owner":{{"column":{c1},"file":"noop_and_local_e2e.cc","line":{l1},"offset":{o1}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
void c1();

//@ target loc::bad_noop(loc::non_inert)
//@ bind {{"canonical_signature":"void (loc::non_inert)","id":"clang:nl_bad","owner":{{"column":{c2},"file":"noop_and_local_e2e.cc","line":{l2},"offset":{o2}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
void c2(int x);

//@ target loc::holder::static_nop()
//@ bind {{"canonical_signature":"void ()","id":"clang:nl_static","owner":{{"column":{c3},"file":"noop_and_local_e2e.cc","line":{l3},"offset":{o3}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":true}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
void c3();

//@ target loc::make_local::local_iface::index() const
//@ bind {{"canonical_signature":"unsigned int () const","id":"clang:nl_local","owner":{{"column":{c4},"file":"noop_and_local_e2e.cc","line":{l4},"offset":{o4}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._index
//@ throws false
//@ modifies nothing
unsigned int c4(const void* self);

//@ target loc::make_local::(lambda at noop_and_local_e2e.cc:{l5}:{c5})::operator()(const loc::err &) const
//@ bind {{"canonical_signature":"void (const loc::err &) const","id":"clang:nl_lam","owner":{{"column":{c5},"file":"noop_and_local_e2e.cc","line":{l5},"offset":{o5}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self == old(self)
//@ throws false
//@ modifies nothing
void c5(const void* self, const void* arg0);
"#
            );
            let parsed3 = contracts_sidecar::parse_sidecar_str(
                "noop_and_local_e2e.cc.contracts.hpp",
                &sc3,
                Some("noop_and_local_e2e.cc"),
            )
            .unwrap();
            let refs3: Vec<&TargetBlock> = parsed3.target_blocks.iter().collect();
            let ext3 =
                extract_from_reader(dir.path(), std::io::Cursor::new(json3.as_bytes()), &refs3)
                    .unwrap();
            assert_eq!(ext3.get("clang:nl_ntoh"), Some(&Member::NoOp));
            assert_eq!(ext3.get("clang:nl_static"), Some(&Member::NoOp));
            assert_eq!(ext3.get("clang:nl_lam"), Some(&Member::NoOp));
            assert_eq!(
                ext3.get("clang:nl_local"),
                Some(&Member::Getter(Read::Field("_index".into())))
            );
            assert!(!ext3.contains_key("clang:nl_bad"));

            // Negative controls for function-local receiver matching: wrong local name,
            // lambda receiver, or foreign qualified receiver must be rejected.
            let wrong_local = json!({"kind": "CXXThisExpr", "type": {"qualType": "const other_iface *"}});
            assert!(!receiver_matches_mode(&wrong_local, "loc::make_local::local_iface", false));
            let foreign_qual = json!({"kind": "CXXThisExpr", "type": {"qualType": "const other::local_iface *"}});
            assert!(!receiver_matches_mode(&foreign_qual, "loc::make_local::local_iface", false));
            let lambda_this = json!({"kind": "CXXThisExpr", "type": {"qualType": "const (lambda at a.cc:1:1) *"}});
            assert!(!receiver_matches_mode(&lambda_this, "loc::make_local::(lambda at b.cc:2:2)", false));

            // Real Clang E2E test for nested lambdas (without LambdaExpr double-visit
            // poisoning), template-aware split_signature (const std::function<int ()> &),
            // enum-field equality against EnumConstantDecl, and uint16_t field left-shift.
            let src4 = dir.path().join("nested_enum_shift_e2e.cc");
            let cpp4 = r#"#include <cstdint>
namespace pr426 {
template <typename Sig>
struct fn_wrap { int tag; };
struct err {};
struct ip_addr {
    enum class family : int { INET = 2, INET6 = 10 };
    enum class bad_neg : int { NEG = -1, ZERO = 0 };
    enum class frag_bits : uint8_t { offset_shift = 3, too_big = 15 };
    family _in_family;
    bad_neg _neg;
    uint16_t frag;
    fn_wrap<int ()> _cb;
    bool is_ipv4() const noexcept { return _in_family == family::INET; }
    bool is_ipv6() const noexcept { return _in_family == family::INET6; }
    bool is_neg_zero() const noexcept { return _neg == bad_neg::ZERO; }
    uint16_t offset() const noexcept { return frag << uint8_t(frag_bits::offset_shift); }
    uint16_t bad_offset() const noexcept { return frag << uint8_t(frag_bits::too_big); }
    const fn_wrap<int ()>& get_cb() const { return _cb; }
};
inline void outer_fn() {
    auto outer = []() {
        auto inner = [](const err&) {};
        auto inner_ret = [](int r) { return r == 1; };
        inner(err{});
        (void)inner_ret(1);
    };
    outer();
}
}
"#;
            std::fs::write(&src4, cpp4).unwrap();
            let out4 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr426::",
                ])
                .arg(&src4)
                .output()
                .unwrap();
            assert!(out4.status.success(), "{}", String::from_utf8_lossy(&out4.stderr));
            let json4 = String::from_utf8(out4.stdout).unwrap();
            let loc4 = |needle: &str| -> (u64, u64, u64) {
                let off = cpp4.find(needle).unwrap();
                let prefix = &cpp4[..off];
                let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = (off - prefix.rfind('\n').map_or(0, |i| i + 1)) + 1;
                (line as u64, col as u64, off as u64)
            };
            let (l1, c1, o1) = loc4("is_ipv4()");
            let (l2, c2, o2) = loc4("is_ipv6()");
            let (l3, c3, o3) = loc4("is_neg_zero()");
            let (l4, c4, o4) = loc4("offset() const");
            let (l5, c5, o5) = loc4("bad_offset()");
            let (l6, c6, o6) = loc4("get_cb()");
            let (l7, c7, o7) = loc4("[](const err&)");
            let (l8, c8, o8) = loc4("[](int r)");
            let sc4 = format!(
                r#"
//@ target pr426::ip_addr::is_ipv4() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p426_v4","owner":{{"column":{c1},"file":"nested_enum_shift_e2e.cc","line":{l1},"offset":{o1}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._in_family == 2)
//@ throws false
//@ modifies nothing
bool c1(const void* self) noexcept;

//@ target pr426::ip_addr::is_ipv6() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p426_v6","owner":{{"column":{c2},"file":"nested_enum_shift_e2e.cc","line":{l2},"offset":{o2}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._in_family == 10)
//@ throws false
//@ modifies nothing
bool c2(const void* self) noexcept;

//@ target pr426::ip_addr::is_neg_zero() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p426_neg","owner":{{"column":{c3},"file":"nested_enum_shift_e2e.cc","line":{l3},"offset":{o3}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._neg == 0)
//@ throws false
//@ modifies nothing
bool c3(const void* self) noexcept;

//@ target pr426::ip_addr::offset() const noexcept
//@ bind {{"canonical_signature":"unsigned short () const noexcept","id":"clang:p426_off","owner":{{"column":{c4},"file":"nested_enum_shift_e2e.cc","line":{l4},"offset":{o4}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self.frag * 8
//@ throws false
//@ modifies nothing
unsigned short c4(const void* self) noexcept;

//@ target pr426::ip_addr::bad_offset() const noexcept
//@ bind {{"canonical_signature":"unsigned short () const noexcept","id":"clang:p426_bad_off","owner":{{"column":{c5},"file":"nested_enum_shift_e2e.cc","line":{l5},"offset":{o5}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self.frag * 32768
//@ throws false
//@ modifies nothing
unsigned short c5(const void* self) noexcept;

//@ target pr426::ip_addr::get_cb() const
//@ bind {{"canonical_signature":"const pr426::fn_wrap<int ()> &() const","id":"clang:p426_cb","owner":{{"column":{c6},"file":"nested_enum_shift_e2e.cc","line":{l6},"offset":{o6}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._cb
//@ throws false
//@ modifies nothing
const void* c6(const void* self);

//@ target pr426::outer_fn::(lambda at nested_enum_shift_e2e.cc:22:18)::operator()::(lambda at nested_enum_shift_e2e.cc:{l7}:{c7})::operator()(const pr426::err &) const
//@ bind {{"canonical_signature":"void (const pr426::err &) const","id":"clang:p426_nlam","owner":{{"column":{c7},"file":"nested_enum_shift_e2e.cc","line":{l7},"offset":{o7}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self == old(self)
//@ throws false
//@ modifies nothing
void c7(const void* self, const void* arg0);

//@ target pr426::outer_fn::(lambda at nested_enum_shift_e2e.cc:22:18)::operator()::(lambda at nested_enum_shift_e2e.cc:{l8}:{c8})::operator()(int) const
//@ bind {{"canonical_signature":"bool (int) const","id":"clang:p426_nret","owner":{{"column":{c8},"file":"nested_enum_shift_e2e.cc","line":{l8},"offset":{o8}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (r == 1)
//@ throws false
//@ modifies nothing
bool c8(const void* self, int r);
"#
            );
            let parsed4 = contracts_sidecar::parse_sidecar_str(
                "nested_enum_shift_e2e.cc.contracts.hpp",
                &sc4,
                Some("nested_enum_shift_e2e.cc"),
            )
            .unwrap();
            let refs4: Vec<&TargetBlock> = parsed4.target_blocks.iter().collect();
            let ext4 =
                extract_from_reader(dir.path(), std::io::Cursor::new(json4.as_bytes()), &refs4)
                    .unwrap();
            assert_eq!(
                ext4.get("clang:p426_v4"),
                Some(&Member::Getter(Read::CompareConst {
                    field: "_in_family".into(),
                    value: 2,
                    op: "==".into(),
                }))
            );
            assert_eq!(
                ext4.get("clang:p426_v6"),
                Some(&Member::Getter(Read::CompareConst {
                    field: "_in_family".into(),
                    value: 10,
                    op: "==".into(),
                }))
            );
            assert!(!ext4.contains_key("clang:p426_neg"));
            assert_eq!(
                ext4.get("clang:p426_off"),
                Some(&Member::Getter(Read::ArithmeticConst {
                    field: "frag".into(),
                    op: "*".into(),
                    value: 8,
                    width: 16,
                }))
            );
            assert!(!ext4.contains_key("clang:p426_bad_off"));
            assert_eq!(
                ext4.get("clang:p426_cb"),
                Some(&Member::Getter(Read::RefField("_cb".into())))
            );
            assert_eq!(ext4.get("clang:p426_nlam"), Some(&Member::NoOp));
            assert_eq!(
                ext4.get("clang:p426_nret"),
                Some(&Member::Getter(Read::ParamCompareConst {
                    name: "r".into(),
                    index: 0,
                    value: 1,
                    op: "==".into(),
                }))
            );

            // Real Clang E2E test for PR #429: reference-member ctor binding,
            // built-in `&ref_param` pointer binding, reference-returning ParamField,
            // void* static_cast<T*>, and implicitly-defaulted trivial copyAssign setters.
            let src5 = dir.path().join("ref_cast_triv_e2e.cc");
            let cpp5 = r#"namespace pr429 {
struct payload { int x; };
struct derived_payload : payload { int y; };
struct weird_addr {
    weird_addr* operator&() { return nullptr; }
};
struct triv { int id; };
struct non_triv {
    int id;
    non_triv& operator=(const non_triv& o) noexcept { id = o.id + 1; return *this; }
};
struct host {
    payload& _ref;
    const payload& _cref;
    payload* _ptr;
    const payload* _cptr;
    host(payload& p, const payload& cp) noexcept : _ref(p), _cref(cp), _ptr(&p), _cptr(&cp) {}
    explicit host(payload& p) noexcept : _ref(p), _cref(p), _ptr(&p), _cptr(&p) {}
};
struct bad_dangling {
    const payload& _cref;
    bad_dangling(payload p) noexcept : _cref(p) {}
};
struct bad_base_bind {
    payload& _ref;
    bad_base_bind(derived_payload& d) noexcept : _ref(d) {}
};
struct bad_addr {
    weird_addr* _w;
    bad_addr(weird_addr& w) noexcept : _w(&w) {}
};
struct box {
    payload item;
    triv _t;
    non_triv _nt;
    void set_t(triv t) { _t = t; }
    void set_t_cref(const triv& t) { _t = t; }
    void set_nt(non_triv nt) { _nt = nt; }
};
inline payload& ref_item(box& b) noexcept { return b.item; }
inline const payload& cref_item(const box& b) noexcept { return b.item; }
inline const payload& cref_from_mut(box& b) noexcept { return b.item; }
inline payload& bad_by_val_ref(box b) noexcept { return b.item; }
inline box* unwrap_box(void* p) noexcept { return static_cast<box*>(p); }
inline const box* unwrap_cbox(const void* p) noexcept { return static_cast<const box*>(p); }
inline box* bad_reinterp(long* p) noexcept { return reinterpret_cast<box*>(p); }
}
"#;
            std::fs::write(&src5, cpp5).unwrap();
            let out5 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr429::",
                ])
                .arg(&src5)
                .output()
                .unwrap();
            assert!(out5.status.success(), "{}", String::from_utf8_lossy(&out5.stderr));
            let json5 = String::from_utf8(out5.stdout).unwrap();
            let loc5 = |needle: &str| -> (u64, u64, u64) {
                let off = cpp5.find(needle).unwrap();
                let prefix = &cpp5[..off];
                let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = (off - prefix.rfind('\n').map_or(0, |i| i + 1)) + 1;
                (line as u64, col as u64, off as u64)
            };
            let (h1l, h1c, h1o) = loc5("host(payload& p, const payload& cp)");
            let (h2l, h2c, h2o) = loc5("host(payload& p) noexcept");
            let (bdl, bdc, bdo) = loc5("bad_dangling(payload p)");
            let (bbl, bbc, bbo) = loc5("bad_base_bind(derived_payload& d)");
            let (bal, bac, bao) = loc5("bad_addr(weird_addr& w)");
            let (stl, stc, sto) = loc5("set_t(triv t)");
            let (scl, scc, sco) = loc5("set_t_cref(const triv& t)");
            let (snl, snc, sno) = loc5("set_nt(non_triv nt)");
            let (r1l, r1c, r1o) = loc5("ref_item(box& b)");
            let (r2l, r2c, r2o) = loc5("cref_item(const box& b)");
            let (r3l, r3c, r3o) = loc5("cref_from_mut(box& b)");
            let (r4l, r4c, r4o) = loc5("bad_by_val_ref(box b)");
            let (u1l, u1c, u1o) = loc5("unwrap_box(void* p)");
            let (u2l, u2c, u2o) = loc5("unwrap_cbox(const void* p)");
            let (u3l, u3c, u3o) = loc5("bad_reinterp(long* p)");
            let sc5 = format!(
                r#"
//@ target pr429::host::host(pr429::payload &, const pr429::payload &) noexcept
//@ bind {{"canonical_signature":"void (pr429::payload &, const pr429::payload &) noexcept","id":"clang:p429_h1","owner":{{"column":{h1c},"file":"ref_cast_triv_e2e.cc","line":{h1l},"offset":{h1o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._ref == p && self._cref == cp && self._ptr == &p && self._cptr == &cp
//@ throws false
//@ modifies self
void c1(void* self, void* p, const void* cp) noexcept;

//@ target pr429::host::host(pr429::payload &) noexcept
//@ bind {{"canonical_signature":"void (pr429::payload &) noexcept","id":"clang:p429_h2","owner":{{"column":{h2c},"file":"ref_cast_triv_e2e.cc","line":{h2l},"offset":{h2o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._ref == p && self._cref == p && self._ptr == &p && self._cptr == &p
//@ throws false
//@ modifies self
void c2(void* self, void* p) noexcept;

//@ target pr429::bad_dangling::bad_dangling(pr429::payload) noexcept
//@ bind {{"canonical_signature":"void (pr429::payload) noexcept","id":"clang:p429_bd","owner":{{"column":{bdc},"file":"ref_cast_triv_e2e.cc","line":{bdl},"offset":{bdo}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._cref == p
//@ throws false
//@ modifies self
void c3(void* self, void* p) noexcept;

//@ target pr429::bad_base_bind::bad_base_bind(pr429::derived_payload &) noexcept
//@ bind {{"canonical_signature":"void (pr429::derived_payload &) noexcept","id":"clang:p429_bb","owner":{{"column":{bbc},"file":"ref_cast_triv_e2e.cc","line":{bbl},"offset":{bbo}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._ref == d
//@ throws false
//@ modifies self
void c4(void* self, void* d) noexcept;

//@ target pr429::bad_addr::bad_addr(pr429::weird_addr &) noexcept
//@ bind {{"canonical_signature":"void (pr429::weird_addr &) noexcept","id":"clang:p429_ba","owner":{{"column":{bac},"file":"ref_cast_triv_e2e.cc","line":{bal},"offset":{bao}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._w == &w
//@ throws false
//@ modifies self
void c5(void* self, void* w) noexcept;

//@ target pr429::box::set_t(pr429::triv)
//@ bind {{"canonical_signature":"void (pr429::triv)","id":"clang:p429_st","owner":{{"column":{stc},"file":"ref_cast_triv_e2e.cc","line":{stl},"offset":{sto}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._t == t
//@ throws false
//@ modifies self._t
void c6(void* self, void* t);

//@ target pr429::box::set_t_cref(const pr429::triv &)
//@ bind {{"canonical_signature":"void (const pr429::triv &)","id":"clang:p429_sc","owner":{{"column":{scc},"file":"ref_cast_triv_e2e.cc","line":{scl},"offset":{sco}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._t == t
//@ throws false
//@ modifies self._t
void c7(void* self, const void* t);

//@ target pr429::box::set_nt(pr429::non_triv)
//@ bind {{"canonical_signature":"void (pr429::non_triv)","id":"clang:p429_sn","owner":{{"column":{snc},"file":"ref_cast_triv_e2e.cc","line":{snl},"offset":{sno}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._nt == nt
//@ throws false
//@ modifies self._nt
void c8(void* self, void* nt);

//@ target pr429::ref_item(pr429::box &) noexcept
//@ bind {{"canonical_signature":"pr429::payload &(pr429::box &) noexcept","id":"clang:p429_r1","owner":{{"column":{r1c},"file":"ref_cast_triv_e2e.cc","line":{r1l},"offset":{r1o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == b.item
//@ throws false
//@ modifies nothing
void* c9(void* b) noexcept;

//@ target pr429::cref_item(const pr429::box &) noexcept
//@ bind {{"canonical_signature":"const pr429::payload &(const pr429::box &) noexcept","id":"clang:p429_r2","owner":{{"column":{r2c},"file":"ref_cast_triv_e2e.cc","line":{r2l},"offset":{r2o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == b.item
//@ throws false
//@ modifies nothing
const void* c10(const void* b) noexcept;

//@ target pr429::cref_from_mut(pr429::box &) noexcept
//@ bind {{"canonical_signature":"const pr429::payload &(pr429::box &) noexcept","id":"clang:p429_r3","owner":{{"column":{r3c},"file":"ref_cast_triv_e2e.cc","line":{r3l},"offset":{r3o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == b.item
//@ throws false
//@ modifies nothing
const void* c11(void* b) noexcept;

//@ target pr429::bad_by_val_ref(pr429::box) noexcept
//@ bind {{"canonical_signature":"pr429::payload &(pr429::box) noexcept","id":"clang:p429_r4","owner":{{"column":{r4c},"file":"ref_cast_triv_e2e.cc","line":{r4l},"offset":{r4o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == b.item
//@ throws false
//@ modifies nothing
void* c12(void* b) noexcept;

//@ target pr429::unwrap_box(void *) noexcept
//@ bind {{"canonical_signature":"pr429::box *(void *) noexcept","id":"clang:p429_u1","owner":{{"column":{u1c},"file":"ref_cast_triv_e2e.cc","line":{u1l},"offset":{u1o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == p
//@ throws false
//@ modifies nothing
void* c13(void* p) noexcept;

//@ target pr429::unwrap_cbox(const void *) noexcept
//@ bind {{"canonical_signature":"const pr429::box *(const void *) noexcept","id":"clang:p429_u2","owner":{{"column":{u2c},"file":"ref_cast_triv_e2e.cc","line":{u2l},"offset":{u2o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == p
//@ throws false
//@ modifies nothing
const void* c14(const void* p) noexcept;

//@ target pr429::bad_reinterp(long *) noexcept
//@ bind {{"canonical_signature":"pr429::box *(long *) noexcept","id":"clang:p429_u3","owner":{{"column":{u3c},"file":"ref_cast_triv_e2e.cc","line":{u3l},"offset":{u3o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == p
//@ throws false
//@ modifies nothing
void* c15(long* p) noexcept;
"#
            );
            let parsed5 = contracts_sidecar::parse_sidecar_str(
                "ref_cast_triv_e2e.cc.contracts.hpp",
                &sc5,
                Some("ref_cast_triv_e2e.cc"),
            )
            .unwrap();
            let refs5: Vec<&TargetBlock> = parsed5.target_blocks.iter().collect();
            let ext5 =
                extract_from_reader(dir.path(), std::io::Cursor::new(json5.as_bytes()), &refs5)
                    .unwrap();
            assert_eq!(
                ext5.get("clang:p429_h1"),
                Some(&Member::Constructor {
                    parameters: vec!["p".into(), "cp".into()],
                    fields: BTreeMap::from([
                        ("_cptr".into(), Initial::AddressOfParameter(1)),
                        ("_cref".into(), Initial::Parameter(1)),
                        ("_ptr".into(), Initial::AddressOfParameter(0)),
                        ("_ref".into(), Initial::Parameter(0)),
                    ]),
                })
            );
            assert_eq!(
                ext5.get("clang:p429_h2"),
                Some(&Member::Constructor {
                    parameters: vec!["p".into()],
                    fields: BTreeMap::from([
                        ("_cptr".into(), Initial::AddressOfParameter(0)),
                        ("_cref".into(), Initial::Parameter(0)),
                        ("_ptr".into(), Initial::AddressOfParameter(0)),
                        ("_ref".into(), Initial::Parameter(0)),
                    ]),
                })
            );
            assert!(!ext5.contains_key("clang:p429_bd"));
            assert!(!ext5.contains_key("clang:p429_bb"));
            assert!(!ext5.contains_key("clang:p429_ba"));
            assert_eq!(
                ext5.get("clang:p429_st"),
                Some(&Member::Setter {
                    parameters: vec!["t".into()],
                    assignments: BTreeMap::from([("_t".into(), Initial::Parameter(0))]),
                })
            );
            assert_eq!(
                ext5.get("clang:p429_sc"),
                Some(&Member::Setter {
                    parameters: vec!["t".into()],
                    assignments: BTreeMap::from([("_t".into(), Initial::Parameter(0))]),
                })
            );
            assert!(!ext5.contains_key("clang:p429_sn"));
            assert_eq!(
                ext5.get("clang:p429_r1"),
                Some(&Member::Getter(Read::ParamField {
                    param: "b".into(),
                    field: "item".into(),
                }))
            );
            assert_eq!(
                ext5.get("clang:p429_r2"),
                Some(&Member::Getter(Read::ParamField {
                    param: "b".into(),
                    field: "item".into(),
                }))
            );
            assert_eq!(
                ext5.get("clang:p429_r3"),
                Some(&Member::Getter(Read::ParamField {
                    param: "b".into(),
                    field: "item".into(),
                }))
            );
            assert!(!ext5.contains_key("clang:p429_r4"));
            assert_eq!(
                ext5.get("clang:p429_u1"),
                Some(&Member::Getter(Read::Parameter {
                    name: "p".into(),
                    index: 0,
                }))
            );
            assert_eq!(
                ext5.get("clang:p429_u2"),
                Some(&Member::Getter(Read::Parameter {
                    name: "p".into(),
                    index: 0,
                }))
            );
            assert!(!ext5.contains_key("clang:p429_u3"));

            // Real Clang E2E test for PR #430: string-literal const char* returns,
            // return *this (including anonymous-namespace split_signature), return nullptr,
            // built-in &self.field / const void* / array-decay returns, and enum constants.
            let src6 = dir.path().join("str_self_null_addr_enum_e2e.cc");
            let cpp6 = r#"namespace pr430 {
enum class idle_res : int { no_more_work = 0, did_work = 1 };
struct inner { unsigned int len; };
struct weird { weird* operator&() { return nullptr; } };
struct base_obj {};
struct err_obj : base_obj {
    inner _in;
    unsigned char _buf[16];
    weird _w;
    const char* what() const noexcept { return "broken"; }
    static const char* role() { return "server"; }
    err_obj& done() noexcept { return *this; }
    base_obj& as_base() noexcept { return *this; }
    err_obj* parent() noexcept { return nullptr; }
    unsigned int* len_ptr() noexcept { return &_in.len; }
    const void* raw_in() const noexcept { return &_in; }
    unsigned char* buf() noexcept { return _buf; }
    weird* bad_addr() noexcept { return &_w; }
    idle_res step() const noexcept { return idle_res::did_work; }
};
namespace {
struct anon_iter {
    anon_iter& operator++() noexcept { return *this; }
};
}
inline idle_res idle_cb(int) noexcept { return idle_res::no_more_work; }
}
"#;
            std::fs::write(&src6, cpp6).unwrap();
            let out6 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr430::",
                ])
                .arg(&src6)
                .output()
                .unwrap();
            assert!(out6.status.success(), "{}", String::from_utf8_lossy(&out6.stderr));
            let json6 = String::from_utf8(out6.stdout).unwrap();
            let loc6 = |needle: &str| -> (u64, u64, u64) {
                let off = cpp6.find(needle).unwrap();
                let prefix = &cpp6[..off];
                let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = (off - prefix.rfind('\n').map_or(0, |i| i + 1)) + 1;
                (line as u64, col as u64, off as u64)
            };
            let (wl, wc, wo) = loc6("what() const");
            let (rl, rc, ro) = loc6("role()");
            let (dl, dc, doff) = loc6("done() noexcept");
            let (bl, bc, bo) = loc6("as_base() noexcept");
            let (pl, pc, po) = loc6("parent() noexcept");
            let (ll, lc, lo) = loc6("len_ptr() noexcept");
            let (vl, vc, vo) = loc6("raw_in() const");
            let (al, ac, ao) = loc6("buf() noexcept");
            let (xl, xc, xo) = loc6("bad_addr() noexcept");
            let (sl, sc, so) = loc6("step() const");
            let (il, ic, io) = loc6("operator++() noexcept");
            let (cl, cc, co) = loc6("idle_cb(int)");
            let sc6 = format!(
                r#"
//@ target pr430::err_obj::what() const noexcept
//@ bind {{"canonical_signature":"const char *() const noexcept","id":"clang:p430_what","owner":{{"column":{wc},"file":"str_self_null_addr_enum_e2e.cc","line":{wl},"offset":{wo}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result != nullptr
//@ throws false
//@ modifies nothing
const char* c1(const void* self) noexcept;

//@ target pr430::err_obj::role()
//@ bind {{"canonical_signature":"const char *()","id":"clang:p430_role","owner":{{"column":{rc},"file":"str_self_null_addr_enum_e2e.cc","line":{rl},"offset":{ro}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":true}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result != nullptr
//@ throws false
//@ modifies nothing
const char* c2();

//@ target pr430::err_obj::done() noexcept
//@ bind {{"canonical_signature":"pr430::err_obj &() noexcept","id":"clang:p430_done","owner":{{"column":{dc},"file":"str_self_null_addr_enum_e2e.cc","line":{dl},"offset":{doff}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self
//@ throws false
//@ modifies nothing
void* c3(void* self) noexcept;

//@ target pr430::err_obj::as_base() noexcept
//@ bind {{"canonical_signature":"pr430::base_obj &() noexcept","id":"clang:p430_base","owner":{{"column":{bc},"file":"str_self_null_addr_enum_e2e.cc","line":{bl},"offset":{bo}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self
//@ throws false
//@ modifies nothing
void* c4(void* self) noexcept;

//@ target pr430::err_obj::parent() noexcept
//@ bind {{"canonical_signature":"pr430::err_obj *() noexcept","id":"clang:p430_null","owner":{{"column":{pc},"file":"str_self_null_addr_enum_e2e.cc","line":{pl},"offset":{po}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == nullptr
//@ throws false
//@ modifies nothing
void* c5(void* self) noexcept;

//@ target pr430::err_obj::len_ptr() noexcept
//@ bind {{"canonical_signature":"unsigned int *() noexcept","id":"clang:p430_addr","owner":{{"column":{lc},"file":"str_self_null_addr_enum_e2e.cc","line":{ll},"offset":{lo}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == &self._in.len
//@ throws false
//@ modifies nothing
unsigned int* c6(void* self) noexcept;

//@ target pr430::err_obj::raw_in() const noexcept
//@ bind {{"canonical_signature":"const void *() const noexcept","id":"clang:p430_raw","owner":{{"column":{vc},"file":"str_self_null_addr_enum_e2e.cc","line":{vl},"offset":{vo}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == &self._in
//@ throws false
//@ modifies nothing
const void* c7(const void* self) noexcept;

//@ target pr430::err_obj::buf() noexcept
//@ bind {{"canonical_signature":"unsigned char *() noexcept","id":"clang:p430_buf","owner":{{"column":{ac},"file":"str_self_null_addr_enum_e2e.cc","line":{al},"offset":{ao}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._buf
//@ throws false
//@ modifies nothing
unsigned char* c8(void* self) noexcept;

//@ target pr430::err_obj::bad_addr() noexcept
//@ bind {{"canonical_signature":"pr430::weird *() noexcept","id":"clang:p430_bad","owner":{{"column":{xc},"file":"str_self_null_addr_enum_e2e.cc","line":{xl},"offset":{xo}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == &self._w
//@ throws false
//@ modifies nothing
void* c9(void* self) noexcept;

//@ target pr430::err_obj::step() const noexcept
//@ bind {{"canonical_signature":"pr430::idle_res () const noexcept","id":"clang:p430_step","owner":{{"column":{sc},"file":"str_self_null_addr_enum_e2e.cc","line":{sl},"offset":{so}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == 1
//@ throws false
//@ modifies nothing
int c10(const void* self) noexcept;

//@ target pr430::(anonymous)::anon_iter::operator++() noexcept
//@ bind {{"canonical_signature":"pr430::(anonymous namespace)::anon_iter &() noexcept","id":"clang:p430_anon","owner":{{"column":{ic},"file":"str_self_null_addr_enum_e2e.cc","line":{il},"offset":{io}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self
//@ throws false
//@ modifies nothing
void* c11(void* self) noexcept;

//@ target pr430::idle_cb(int) noexcept
//@ bind {{"canonical_signature":"pr430::idle_res (int) noexcept","id":"clang:p430_cb","owner":{{"column":{cc},"file":"str_self_null_addr_enum_e2e.cc","line":{cl},"offset":{co}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == 0
//@ throws false
//@ modifies nothing
int c12(int x) noexcept;
"#
            );
            let parsed6 = contracts_sidecar::parse_sidecar_str(
                "str_self_null_addr_enum_e2e.cc.contracts.hpp",
                &sc6,
                Some("str_self_null_addr_enum_e2e.cc"),
            )
            .unwrap();
            let refs6: Vec<&TargetBlock> = parsed6.target_blocks.iter().collect();
            let ext6 =
                extract_from_reader(dir.path(), std::io::Cursor::new(json6.as_bytes()), &refs6)
                    .unwrap();
            assert_eq!(ext6.get("clang:p430_what"), Some(&Member::Getter(Read::NonNullStringLiteral)));
            assert_eq!(ext6.get("clang:p430_role"), Some(&Member::Getter(Read::NonNullStringLiteral)));
            assert_eq!(ext6.get("clang:p430_done"), Some(&Member::Getter(Read::SelfRef)));
            assert!(!ext6.contains_key("clang:p430_base"));
            assert_eq!(ext6.get("clang:p430_null"), Some(&Member::Getter(Read::NullPtr)));
            assert_eq!(
                ext6.get("clang:p430_addr"),
                Some(&Member::Getter(Read::AddrOfField("_in.len".into())))
            );
            assert_eq!(
                ext6.get("clang:p430_raw"),
                Some(&Member::Getter(Read::AddrOfField("_in".into())))
            );
            assert_eq!(
                ext6.get("clang:p430_buf"),
                Some(&Member::Getter(Read::Field("_buf".into())))
            );
            assert!(!ext6.contains_key("clang:p430_bad"));
            assert_eq!(
                ext6.get("clang:p430_step"),
                Some(&Member::Getter(Read::Constant {
                    value: 1,
                    is_bool: false,
                }))
            );
            assert_eq!(ext6.get("clang:p430_anon"), Some(&Member::Getter(Read::SelfRef)));
            assert_eq!(
                ext6.get("clang:p430_cb"),
                Some(&Member::Getter(Read::Constant {
                    value: 0,
                    is_bool: false,
                }))
            );

            // Real Clang E2E test for PR #431: EmptyDestructor (interface & scalar-only
            // classes, rejecting bases and non-trivial fields), C struct pointer typedefs
            // (struct tag prefix stripping), anonymous-union member paths, and verified
            // EnumDecl inert parameters (rejecting by-value class parameters).
            let src7 = dir.path().join("dtor_cptr_union_enum_e2e.cc");
            let cpp7 = r#"namespace pr431 {
enum class ver : int { v1 = 1, v2 = 2 };
struct non_triv { ~non_triv() {} };
struct c_opaque;
typedef struct c_opaque* c_handle_t;
typedef struct c_datum { unsigned char* data; unsigned int size; } c_datum_t;
struct iface {
    virtual ~iface() noexcept {}
    virtual void set_ver(ver) {}
    virtual void set_bad(non_triv) {}
};
struct scalar_dtor {
    unsigned long _count = 0;
    virtual ~scalar_dtor() noexcept {}
};
struct bad_base_dtor : iface {
    virtual ~bad_base_dtor() noexcept {}
};
struct bad_field_dtor {
    non_triv _nt;
    ~bad_field_dtor() noexcept {}
};
struct c_wrap {
    c_handle_t _h;
    c_datum_t _d;
    operator c_handle_t() const { return _h; }
    const c_datum_t* get_datum() const { return &_d; }
};
struct anon_u {
    union {
        unsigned int _v4;
        unsigned long _v6;
    };
    const void* raw_v4() const noexcept { return &_v4; }
};
}
"#;
            std::fs::write(&src7, cpp7).unwrap();
            let out7 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr431::",
                ])
                .arg(&src7)
                .output()
                .unwrap();
            assert!(out7.status.success(), "{}", String::from_utf8_lossy(&out7.stderr));
            let json7 = String::from_utf8(out7.stdout).unwrap();
            let loc7 = |needle: &str| -> (u64, u64, u64) {
                let off = cpp7.find(needle).unwrap();
                let prefix = &cpp7[..off];
                let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = (off - prefix.rfind('\n').map_or(0, |i| i + 1)) + 1;
                (line as u64, col as u64, off as u64)
            };
            let (d1l, d1c, d1o) = loc7("~iface()");
            let (e1l, e1c, e1o) = loc7("set_ver(ver)");
            let (e2l, e2c, e2o) = loc7("set_bad(non_triv)");
            let (d2l, d2c, d2o) = loc7("~scalar_dtor()");
            let (d3l, d3c, d3o) = loc7("~bad_base_dtor()");
            let (d4l, d4c, d4o) = loc7("~bad_field_dtor()");
            let (c1l, c1c, c1o) = loc7("operator c_handle_t()");
            let (c2l, c2c, c2o) = loc7("get_datum()");
            let (u1l, u1c, u1o) = loc7("raw_v4()");
            let sc7 = format!(
                r#"
//@ target pr431::iface::~iface() noexcept
//@ bind {{"canonical_signature":"void () noexcept","id":"clang:p431_d1","owner":{{"column":{d1c},"file":"dtor_cptr_union_enum_e2e.cc","line":{d1l},"offset":{d1o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ antt resources_released(self) -> bool
//@ requires true
//@ ensures resources_released(self)
//@ throws false
//@ modifies self
void c1(void* self) noexcept;

//@ target pr431::iface::set_ver(pr431::ver)
//@ bind {{"canonical_signature":"void (pr431::ver)","id":"clang:p431_e1","owner":{{"column":{e1c},"file":"dtor_cptr_union_enum_e2e.cc","line":{e1l},"offset":{e1o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self == old(self)
//@ throws false
//@ modifies nothing
void c2(void* self, int arg0);

//@ target pr431::iface::set_bad(pr431::non_triv)
//@ bind {{"canonical_signature":"void (pr431::non_triv)","id":"clang:p431_e2","owner":{{"column":{e2c},"file":"dtor_cptr_union_enum_e2e.cc","line":{e2l},"offset":{e2o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self == old(self)
//@ throws false
//@ modifies nothing
void c3(void* self, void* arg0);

//@ target pr431::scalar_dtor::~scalar_dtor() noexcept
//@ bind {{"canonical_signature":"void () noexcept","id":"clang:p431_d2","owner":{{"column":{d2c},"file":"dtor_cptr_union_enum_e2e.cc","line":{d2l},"offset":{d2o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ antt resources_released(self) -> bool
//@ requires true
//@ ensures resources_released(self)
//@ throws false
//@ modifies self
void c4(void* self) noexcept;

//@ target pr431::bad_base_dtor::~bad_base_dtor() noexcept
//@ bind {{"canonical_signature":"void () noexcept","id":"clang:p431_d3","owner":{{"column":{d3c},"file":"dtor_cptr_union_enum_e2e.cc","line":{d3l},"offset":{d3o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ antt resources_released(self) -> bool
//@ requires true
//@ ensures resources_released(self)
//@ throws false
//@ modifies self
void c5(void* self) noexcept;

//@ target pr431::bad_field_dtor::~bad_field_dtor() noexcept
//@ bind {{"canonical_signature":"void () noexcept","id":"clang:p431_d4","owner":{{"column":{d4c},"file":"dtor_cptr_union_enum_e2e.cc","line":{d4l},"offset":{d4o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ antt resources_released(self) -> bool
//@ requires true
//@ ensures resources_released(self)
//@ throws false
//@ modifies self
void c6(void* self) noexcept;

//@ target pr431::c_wrap::operator pr431::c_opaque *() const
//@ bind {{"canonical_signature":"pr431::c_opaque *() const","id":"clang:p431_c1","owner":{{"column":{c1c},"file":"dtor_cptr_union_enum_e2e.cc","line":{c1l},"offset":{c1o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._h
//@ throws false
//@ modifies nothing
void* c7(const void* self);

//@ target pr431::c_wrap::get_datum() const
//@ bind {{"canonical_signature":"const pr431::c_datum *() const","id":"clang:p431_c2","owner":{{"column":{c2c},"file":"dtor_cptr_union_enum_e2e.cc","line":{c2l},"offset":{c2o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == &self._d
//@ throws false
//@ modifies nothing
const void* c8(const void* self);

//@ target pr431::anon_u::raw_v4() const noexcept
//@ bind {{"canonical_signature":"const void *() const noexcept","id":"clang:p431_u1","owner":{{"column":{u1c},"file":"dtor_cptr_union_enum_e2e.cc","line":{u1l},"offset":{u1o}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == &self._v4
//@ throws false
//@ modifies nothing
const void* c9(const void* self) noexcept;
"#
            );
            let parsed7 = contracts_sidecar::parse_sidecar_str(
                "dtor_cptr_union_enum_e2e.cc.contracts.hpp",
                &sc7,
                Some("dtor_cptr_union_enum_e2e.cc"),
            )
            .unwrap();
            let refs7: Vec<&TargetBlock> = parsed7.target_blocks.iter().collect();
            let ext7 =
                extract_from_reader(dir.path(), std::io::Cursor::new(json7.as_bytes()), &refs7)
                    .unwrap();
            assert_eq!(ext7.get("clang:p431_d1"), Some(&Member::EmptyDestructor));
            assert_eq!(ext7.get("clang:p431_e1"), Some(&Member::NoOp));
            assert!(!ext7.contains_key("clang:p431_e2"));
            assert_eq!(ext7.get("clang:p431_d2"), Some(&Member::EmptyDestructor));
            assert!(!ext7.contains_key("clang:p431_d3"));
            assert!(!ext7.contains_key("clang:p431_d4"));
            assert_eq!(
                ext7.get("clang:p431_c1"),
                Some(&Member::Getter(Read::Field("_h".into())))
            );
            assert_eq!(
                ext7.get("clang:p431_c2"),
                Some(&Member::Getter(Read::AddrOfField("_d".into())))
            );
            assert_eq!(
                ext7.get("clang:p431_u1"),
                Some(&Member::Getter(Read::AddrOfField("_v4".into())))
            );

            // Real Clang E2E test for PR #433: CXXOperatorCallExpr raw-ptr template
            // comparisons, templated EmptyDestructor / RefField typedef / direct scalar
            // MemberExpr / ParenListExpr ref ctor / AddrOfField / SelfRef with inert params,
            // widening unsigned IntegralCast, and raw-pointer DerefField (rejecting
            // smart-pointer operator* and dependent &member).
            let src8 = dir.path().join("template_deref_e2e.cc");
            let code8 = r#"namespace pr433 {
struct tag {};
inline bool operator==(const tag&, const tag&) { return true; }
inline bool operator!=(const tag&, const tag&) { return false; }

struct datum { int x; };
struct smart_ptr {
    datum* raw;
    datum& operator*() const { return *raw; }
};

template <typename T>
struct box {
    using buf_t = datum;
    struct chunk { int v; };
    chunk* _front = nullptr;
    T* _ptr = nullptr;
    long _count = 0;
    unsigned char _sz = 0;
    buf_t _buf{};
    datum _fd{};
    T _obj{};

    box& operator=(const box&) noexcept { return *this; }
    bool empty() const noexcept { return _front == nullptr; }
    explicit operator bool() const noexcept { return _ptr != nullptr; }
    bool operator==(const box& o) const noexcept { return _ptr == o._ptr; }
    long use_count() const noexcept { return _count; }
    bool zero_sz() const noexcept { return _sz == 0; }
    buf_t& get_buf() { return _buf; }
    const buf_t& get_buf() const { return _buf; }
    datum* fd() noexcept { return &_fd; }
    T* bad_addr() noexcept { return &_obj; }
    T& operator*() const noexcept { return *_ptr; }
    const T& cref() const noexcept { return *_ptr; }
};

template <typename T>
struct iface {
    virtual ~iface() {}
};

template <typename S>
struct ref_wrap {
    box<S>& _b;
    explicit ref_wrap(box<S>& b) noexcept : _b(b) {}
};

struct holder {
    const datum* _dp = nullptr;
    smart_ptr _sp{nullptr};
    unsigned int _u32 = 0;
    unsigned long _u64 = 0;
    const datum& get_d() const { return *_dp; }
    datum& bad_smart() const { return *_sp; }
    unsigned long wide() const noexcept { return _u32; }
    unsigned int narrow() const noexcept { return _u64; }
};

inline void instantiate() {
    box<int> b;
    (void)b.empty();
    (void)bool(b);
    (void)(b == b);
    (void)b.use_count();
    (void)b.zero_sz();
    (void)b.get_buf();
    (void)b.fd();
    (void)*b;
    (void)b.cref();
    ref_wrap<int> rw(b);
    (void)rw;
    iface<int> iv;
    (void)iv;
}
}
"#;
            std::fs::write(&src8, code8).unwrap();
            let out8 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr433::",
                ])
                .arg(&src8)
                .output()
                .unwrap();
            assert!(
                out8.status.success(),
                "clang failed: {}",
                String::from_utf8_lossy(&out8.stderr)
            );
            let json8 = String::from_utf8(out8.stdout).unwrap();
            let locate8 = |needle: &str| {
                let off = code8.find(needle).unwrap();
                let before = &code8[..off];
                let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = before.rsplit('\n').next().unwrap().len() + 1;
                (line, col, off)
            };
            let (l_assign, c_assign, o_assign) = locate8("operator=(const box&)");
            let (l_empty, c_empty, o_empty) = locate8("empty() const noexcept");
            let (l_bool, c_bool, o_bool) = locate8("operator bool()");
            let (l_eq, c_eq, o_eq) = locate8("operator==(const box& o)");
            let (l_cnt, c_cnt, o_cnt) = locate8("use_count() const noexcept");
            let (l_zsz, c_zsz, o_zsz) = locate8("zero_sz() const noexcept");
            let (l_gb1, c_gb1, o_gb1) = locate8("get_buf() {");
            let (l_gb2, c_gb2, o_gb2) = locate8("get_buf() const");
            let (l_fd, c_fd, o_fd) = locate8("fd() noexcept");
            let (l_baddr, c_baddr, o_baddr) = locate8("bad_addr() noexcept");
            let (l_deref, c_deref, o_deref) = locate8("operator*() const noexcept");
            let (l_cref, c_cref, o_cref) = locate8("cref() const noexcept");
            let (l_dtor, c_dtor, o_dtor) = locate8("~iface()");
            let (l_rctor, c_rctor, o_rctor) = locate8("ref_wrap(box<S>& b)");
            let (l_gd, c_gd, o_gd) = locate8("get_d() const");
            let (l_bsm, c_bsm, o_bsm) = locate8("bad_smart() const");
            let (l_wide, c_wide, o_wide) = locate8("wide() const noexcept");
            let (l_nar, c_nar, o_nar) = locate8("narrow() const noexcept");
            let tc_box = r#"[{"constraints":[],"display_name":"box<T>","kind":"ClassTemplate","name":"box","usr":"c:@N@pr433@ST>1#T@box"}]"#;
            let tc_iface = r#"[{"constraints":[],"display_name":"iface<T>","kind":"ClassTemplate","name":"iface","usr":"c:@N@pr433@ST>1#T@iface"}]"#;
            let tc_rw = r#"[{"constraints":[],"display_name":"ref_wrap<S>","kind":"ClassTemplate","name":"ref_wrap","usr":"c:@N@pr433@ST>1#T@ref_wrap"}]"#;
            let sc8 = format!(
                r#"// Adjacent source contract declarations.
#pragma once
//@ target pr433::box::operator=(const pr433::box<T> &) noexcept
//@ bind {{"canonical_signature":"pr433::box<T> &(const pr433::box<T> &) noexcept","id":"clang:p433_assign","owner":{{"column":{c_assign},"file":"template_deref_e2e.cc","line":{l_assign},"offset":{o_assign}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self
//@ throws false
//@ modifies nothing
void* t1(void* self, const void* o) noexcept;

//@ target pr433::box::empty() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p433_empty","owner":{{"column":{c_empty},"file":"template_deref_e2e.cc","line":{l_empty},"offset":{o_empty}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._front == nullptr)
//@ throws false
//@ modifies nothing
bool t2(const void* self) noexcept;

//@ target pr433::box::operator bool() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p433_bool","owner":{{"column":{c_bool},"file":"template_deref_e2e.cc","line":{l_bool},"offset":{o_bool}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._ptr != nullptr)
//@ throws false
//@ modifies nothing
bool t3(const void* self) noexcept;

//@ target pr433::box::operator==(const pr433::box<T> &) const noexcept
//@ bind {{"canonical_signature":"bool (const pr433::box<T> &) const noexcept","id":"clang:p433_eq","owner":{{"column":{c_eq},"file":"template_deref_e2e.cc","line":{l_eq},"offset":{o_eq}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._ptr == o._ptr)
//@ throws false
//@ modifies nothing
bool t4(const void* self, const void* o) noexcept;

//@ target pr433::box::use_count() const noexcept
//@ bind {{"canonical_signature":"long () const noexcept","id":"clang:p433_cnt","owner":{{"column":{c_cnt},"file":"template_deref_e2e.cc","line":{l_cnt},"offset":{o_cnt}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self._count
//@ throws false
//@ modifies nothing
long t5(const void* self) noexcept;

//@ target pr433::box::zero_sz() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p433_zsz","owner":{{"column":{c_zsz},"file":"template_deref_e2e.cc","line":{l_zsz},"offset":{o_zsz}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._sz == 0)
//@ throws false
//@ modifies nothing
bool t6(const void* self) noexcept;

//@ target pr433::box::get_buf()
//@ bind {{"canonical_signature":"pr433::datum &()","id":"clang:p433_gb1","owner":{{"column":{c_gb1},"file":"template_deref_e2e.cc","line":{l_gb1},"offset":{o_gb1}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self._buf
//@ throws false
//@ modifies nothing
void* t7(void* self);

//@ target pr433::box::get_buf() const
//@ bind {{"canonical_signature":"const pr433::datum &() const","id":"clang:p433_gb2","owner":{{"column":{c_gb2},"file":"template_deref_e2e.cc","line":{l_gb2},"offset":{o_gb2}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self._buf
//@ throws false
//@ modifies nothing
const void* t8(const void* self);

//@ target pr433::box::fd() noexcept
//@ bind {{"canonical_signature":"pr433::datum *() noexcept","id":"clang:p433_fd","owner":{{"column":{c_fd},"file":"template_deref_e2e.cc","line":{l_fd},"offset":{o_fd}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == &self._fd
//@ throws false
//@ modifies nothing
void* t9(void* self) noexcept;

//@ target pr433::box::bad_addr() noexcept
//@ bind {{"canonical_signature":"type-parameter-0-0 *() noexcept","id":"clang:p433_baddr","owner":{{"column":{c_baddr},"file":"template_deref_e2e.cc","line":{l_baddr},"offset":{o_baddr}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == &self._obj
//@ throws false
//@ modifies nothing
void* t10(void* self) noexcept;

//@ target pr433::box::operator*() const noexcept
//@ bind {{"canonical_signature":"type-parameter-0-0 &() const noexcept","id":"clang:p433_deref","owner":{{"column":{c_deref},"file":"template_deref_e2e.cc","line":{l_deref},"offset":{o_deref}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._ptr != nullptr
//@ ensures result == *self._ptr
//@ throws false
//@ modifies nothing
void* t11(const void* self) noexcept;

//@ target pr433::box::cref() const noexcept
//@ bind {{"canonical_signature":"const type-parameter-0-0 &() const noexcept","id":"clang:p433_cref","owner":{{"column":{c_cref},"file":"template_deref_e2e.cc","line":{l_cref},"offset":{o_cref}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_box},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._ptr != nullptr
//@ ensures result == *self._ptr
//@ throws false
//@ modifies nothing
const void* t12(const void* self) noexcept;

//@ target pr433::iface::~iface<T>()
//@ bind {{"canonical_signature":"void ()","id":"clang:p433_dtor","owner":{{"column":{c_dtor},"file":"template_deref_e2e.cc","line":{l_dtor},"offset":{o_dtor}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":{tc_iface},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ antt resources_released(self) -> bool
//@ requires true
//@ ensures resources_released(self)
//@ throws false
//@ modifies self
void t13(void* self);

//@ target pr433::ref_wrap::ref_wrap<S>(pr433::box<type-parameter-0-0> &) noexcept
//@ bind {{"canonical_signature":"void (pr433::box<type-parameter-0-0> &) noexcept","id":"clang:p433_rctor","owner":{{"column":{c_rctor},"file":"template_deref_e2e.cc","line":{l_rctor},"offset":{o_rctor}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_rw},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._b == b
//@ throws false
//@ modifies self
void t14(void* self, void* b) noexcept;

//@ target pr433::holder::get_d() const
//@ bind {{"canonical_signature":"const pr433::datum &() const","id":"clang:p433_gd","owner":{{"column":{c_gd},"file":"template_deref_e2e.cc","line":{l_gd},"offset":{o_gd}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._dp != nullptr
//@ ensures result == *self._dp
//@ throws false
//@ modifies nothing
const void* t15(const void* self);

//@ target pr433::holder::bad_smart() const
//@ bind {{"canonical_signature":"pr433::datum &() const","id":"clang:p433_bsm","owner":{{"column":{c_bsm},"file":"template_deref_e2e.cc","line":{l_bsm},"offset":{o_bsm}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._sp != nullptr
//@ ensures result == *self._sp
//@ throws false
//@ modifies nothing
void* t16(const void* self);

//@ target pr433::holder::wide() const noexcept
//@ bind {{"canonical_signature":"unsigned long () const noexcept","id":"clang:p433_wide","owner":{{"column":{c_wide},"file":"template_deref_e2e.cc","line":{l_wide},"offset":{o_wide}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._u32
//@ throws false
//@ modifies nothing
unsigned long t17(const void* self) noexcept;

//@ target pr433::holder::narrow() const noexcept
//@ bind {{"canonical_signature":"unsigned int () const noexcept","id":"clang:p433_nar","owner":{{"column":{c_nar},"file":"template_deref_e2e.cc","line":{l_nar},"offset":{o_nar}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._u64
//@ throws false
//@ modifies nothing
unsigned int t18(const void* self) noexcept;
"#
            );
            let parsed8 = contracts_sidecar::parse_sidecar_str(
                "template_deref_e2e.cc.contracts.hpp",
                &sc8,
                Some("template_deref_e2e.cc"),
            )
            .unwrap();
            let refs8: Vec<&TargetBlock> = parsed8.target_blocks.iter().collect();
            let ext8 =
                extract_from_reader(dir.path(), std::io::Cursor::new(json8.as_bytes()), &refs8)
                    .unwrap();
            assert_eq!(ext8.get("clang:p433_assign"), Some(&Member::Getter(Read::SelfRef)));
            assert_eq!(
                ext8.get("clang:p433_empty"),
                Some(&Member::Getter(Read::CompareNullPtr {
                    field: "_front".into(),
                    is_not_null: false,
                }))
            );
            assert_eq!(
                ext8.get("clang:p433_bool"),
                Some(&Member::Getter(Read::CompareNullPtr {
                    field: "_ptr".into(),
                    is_not_null: true,
                }))
            );
            assert_eq!(
                ext8.get("clang:p433_eq"),
                Some(&Member::Getter(Read::FieldCompareParam {
                    param: "o".into(),
                    pairs: vec![("_ptr".into(), "_ptr".into())],
                    negated: false,
                }))
            );
            assert_eq!(
                ext8.get("clang:p433_cnt"),
                Some(&Member::Getter(Read::Field("_count".into())))
            );
            assert_eq!(
                ext8.get("clang:p433_zsz"),
                Some(&Member::Getter(Read::CompareZero {
                    field: "_sz".into(),
                    op: "==".into(),
                }))
            );
            assert_eq!(
                ext8.get("clang:p433_gb1"),
                Some(&Member::Getter(Read::RefField("_buf".into())))
            );
            assert_eq!(
                ext8.get("clang:p433_gb2"),
                Some(&Member::Getter(Read::RefField("_buf".into())))
            );
            assert_eq!(
                ext8.get("clang:p433_fd"),
                Some(&Member::Getter(Read::AddrOfField("_fd".into())))
            );
            assert!(!ext8.contains_key("clang:p433_baddr"));
            assert_eq!(
                ext8.get("clang:p433_deref"),
                Some(&Member::Getter(Read::DerefField("_ptr".into())))
            );
            assert_eq!(
                ext8.get("clang:p433_cref"),
                Some(&Member::Getter(Read::DerefField("_ptr".into())))
            );
            assert_eq!(ext8.get("clang:p433_dtor"), Some(&Member::EmptyDestructor));
            assert_eq!(
                ext8.get("clang:p433_rctor"),
                Some(&Member::Constructor {
                    parameters: vec!["b".into()],
                    fields: BTreeMap::from([("_b".into(), Initial::Parameter(0))]),
                })
            );
            assert_eq!(
                ext8.get("clang:p433_gd"),
                Some(&Member::Getter(Read::DerefField("_dp".into())))
            );
            assert!(!ext8.contains_key("clang:p433_bsm"));
            assert_eq!(
                ext8.get("clang:p433_wide"),
                Some(&Member::Getter(Read::Field("_u32".into())))
            );
            assert!(!ext8.contains_key("clang:p433_nar"));

            // Real Clang E2E test for PR #438: typedef-desugared DerefField, const-qualified
            // templated RefField, enum-constant ctors, `&param` pointer setters, conditional
            // string-literal returns, and `static constexpr` unsigned sentinel comparisons.
            let src9 = dir.path().join("pr438_e2e.cc");
            let code9 = r#"namespace pr438 {
enum class kind_t { ZERO = 0, ONE = 1, TWO = 2 };
struct big_str { int len; };
using alias_str = big_str;

struct deref_alias {
    const alias_str* _name = nullptr;
    const alias_str& name() const { return *_name; }
};

template <typename Traits>
struct tcp_like {
    using inet_t = typename Traits::inet_t;
    inet_t& _inet;
    const inet_t& inet() const { return _inet; }
};

struct enum_ctor_demo {
    kind_t _k;
    enum_ctor_demo() : _k(kind_t::TWO) {}
    void set_zero() { _k = kind_t::ZERO; }
    const char* label() const { return _k == kind_t::ONE ? "Client" : "Server"; }
};

struct addr_setter_demo {
    big_str* _out = nullptr;
    void set_out(big_str& out) noexcept { _out = &out; }
};

template <typename T>
struct selector {
    static constexpr unsigned long sentinel = 999;
    static constexpr unsigned long abi_neg = static_cast<unsigned long>(-1);
    unsigned long _sel = sentinel;
    operator bool() const { return _sel != sentinel; }
    bool is_abi_neg() const { return _sel != abi_neg; }
};

struct dummy_traits { using inet_t = big_str; };
inline void inst9(big_str& b) {
    tcp_like<dummy_traits> t{b};
    (void)t.inet();
    selector<int> s;
    (void)bool(s);
    (void)s.is_abi_neg();
}
}
"#;
            std::fs::write(&src9, code9).unwrap();
            let out9 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr438::",
                ])
                .arg(&src9)
                .output()
                .unwrap();
            assert!(
                out9.status.success(),
                "clang failed: {}",
                String::from_utf8_lossy(&out9.stderr)
            );
            let json9 = String::from_utf8(out9.stdout).unwrap();
            let locate9 = |needle: &str| {
                let off = code9.find(needle).unwrap();
                let before = &code9[..off];
                let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = before.rsplit('\n').next().unwrap().len() + 1;
                (line, col, off)
            };
            let (l_dn, c_dn, o_dn) = locate9("name() const");
            let (l_ti, c_ti, o_ti) = locate9("inet() const");
            let (l_ec, c_ec, o_ec) = locate9("enum_ctor_demo()");
            let (l_sz, c_sz, o_sz) = locate9("set_zero()");
            let (l_lb, c_lb, o_lb) = locate9("label() const");
            let (l_so, c_so, o_so) = locate9("set_out(big_str& out)");
            let (l_sb, c_sb, o_sb) = locate9("operator bool()");
            let (l_an, c_an, o_an) = locate9("is_abi_neg()");
            let tc_tcp = r#"[{"constraints":[],"display_name":"tcp_like<Traits>","kind":"ClassTemplate","name":"tcp_like","usr":"c:@N@pr438@ST>1#T@tcp_like"}]"#;
            let tc_sel = r#"[{"constraints":[],"display_name":"selector<T>","kind":"ClassTemplate","name":"selector","usr":"c:@N@pr438@ST>1#T@selector"}]"#;
            let sc9 = format!(
                r#"// Adjacent source contract declarations.
#pragma once
//@ target pr438::deref_alias::name() const
//@ bind {{"canonical_signature":"const pr438::big_str &() const","id":"clang:p438_dn","owner":{{"column":{c_dn},"file":"pr438_e2e.cc","line":{l_dn},"offset":{o_dn}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._name != nullptr
//@ ensures result == *self._name
//@ throws false
//@ modifies nothing
const void* u1(const void* self);

//@ target pr438::tcp_like::inet() const
//@ bind {{"canonical_signature":"const type-parameter-0-0::inet_t &() const","id":"clang:p438_ti","owner":{{"column":{c_ti},"file":"pr438_e2e.cc","line":{l_ti},"offset":{o_ti}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":{tc_tcp},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self._inet
//@ throws false
//@ modifies nothing
const void* u2(const void* self);

//@ target pr438::enum_ctor_demo::enum_ctor_demo()
//@ bind {{"canonical_signature":"void ()","id":"clang:p438_ec","owner":{{"column":{c_ec},"file":"pr438_e2e.cc","line":{l_ec},"offset":{o_ec}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._k == 2
//@ throws false
//@ modifies self
void u3(void* self);

//@ target pr438::enum_ctor_demo::set_zero()
//@ bind {{"canonical_signature":"void ()","id":"clang:p438_sz","owner":{{"column":{c_sz},"file":"pr438_e2e.cc","line":{l_sz},"offset":{o_sz}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._k == 0
//@ throws false
//@ modifies self
void u4(void* self);

//@ target pr438::enum_ctor_demo::label() const
//@ bind {{"canonical_signature":"const char *() const","id":"clang:p438_lb","owner":{{"column":{c_lb},"file":"pr438_e2e.cc","line":{l_lb},"offset":{o_lb}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ pure
//@ requires true
//@ ensures result != nullptr
//@ throws false
//@ modifies nothing
const char* u5(const void* self);

//@ target pr438::addr_setter_demo::set_out(pr438::big_str &) noexcept
//@ bind {{"canonical_signature":"void (pr438::big_str &) noexcept","id":"clang:p438_so","owner":{{"column":{c_so},"file":"pr438_e2e.cc","line":{l_so},"offset":{o_so}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._out == &out
//@ throws false
//@ modifies self
void u6(void* self, void* out) noexcept;

//@ target pr438::selector::operator bool() const
//@ bind {{"canonical_signature":"bool () const","id":"clang:p438_sb","owner":{{"column":{c_sb},"file":"pr438_e2e.cc","line":{l_sb},"offset":{o_sb}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":{tc_sel},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._sel != 999)
//@ throws false
//@ modifies nothing
bool u7(const void* self);

//@ target pr438::selector::is_abi_neg() const
//@ bind {{"canonical_signature":"bool () const","id":"clang:p438_an","owner":{{"column":{c_an},"file":"pr438_e2e.cc","line":{l_an},"offset":{o_an}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":{tc_sel},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._sel != 18446744073709551615)
//@ throws false
//@ modifies nothing
bool u8(const void* self);
"#
            );
            let parsed9 = contracts_sidecar::parse_sidecar_str(
                "pr438_e2e.cc.contracts.hpp",
                &sc9,
                Some("pr438_e2e.cc"),
            )
            .unwrap();
            let refs9: Vec<&TargetBlock> = parsed9.target_blocks.iter().collect();
            let ext9 =
                extract_from_reader(dir.path(), std::io::Cursor::new(json9.as_bytes()), &refs9)
                    .unwrap();
            assert_eq!(
                ext9.get("clang:p438_dn"),
                Some(&Member::Getter(Read::DerefField("_name".into())))
            );
            assert_eq!(
                ext9.get("clang:p438_ti"),
                Some(&Member::Getter(Read::RefField("_inet".into())))
            );
            assert_eq!(
                ext9.get("clang:p438_ec"),
                Some(&Member::Constructor {
                    parameters: vec![],
                    fields: BTreeMap::from([("_k".into(), Initial::Literal(2))]),
                })
            );
            assert_eq!(
                ext9.get("clang:p438_sz"),
                Some(&Member::Setter {
                    parameters: vec![],
                    assignments: BTreeMap::from([("_k".into(), Initial::Zero)]),
                })
            );
            assert_eq!(
                ext9.get("clang:p438_lb"),
                Some(&Member::Getter(Read::NonNullStringLiteral))
            );
            assert_eq!(
                ext9.get("clang:p438_so"),
                Some(&Member::Setter {
                    parameters: vec!["out".into()],
                    assignments: BTreeMap::from([("_out".into(), Initial::AddressOfParameter(0))]),
                })
            );
            assert_eq!(
                ext9.get("clang:p438_sb"),
                Some(&Member::Getter(Read::CompareConst {
                    field: "_sel".into(),
                    value: 999,
                    op: "!=".into(),
                }))
            );
            assert!(!ext9.contains_key("clang:p438_an"));

            // Real Clang E2E test for PR #439: namespace-aliased DerefField & RefField,
            // const copyable-value ctor initializers, and templated nested dependent struct
            // concrete scalar fields (with negative control for dependent-base fields).
            let src10 = dir.path().join("pr439_e2e.cc");
            let code10 = r#"namespace pr439 {
namespace deep {
struct info { int v; };
}
namespace mi = deep;

struct alias_holder {
    const mi::info* _info = nullptr;
    mi::info& _ref;
    const mi::info& metadata() const { return *_info; }
    const mi::info& ref_meta() const { return _ref; }
};

template <typename Tag>
struct flag_box {
    bool _v;
    constexpr explicit flag_box(bool v) noexcept : _v(v) {}
};
struct bio_tag {};
struct const_ctor_demo {
    const flag_box<bio_tag> _bio;
    const_ctor_demo(flag_box<bio_tag> b) : _bio(b) {}
};

struct unrelated {};
bool operator==(unrelated, unrelated);

struct dummy_alloc { unsigned long from_alloc = 7; };

template <typename T, typename Alloc>
class ring_buf {
    struct impl : Alloc {
        unsigned long begin = 0;
        unsigned long end = 0;
        unsigned long capacity = 0;
    };
    impl _impl;
public:
    bool empty() const noexcept;
    unsigned long capacity() const noexcept;
    unsigned long bad_inherited() const noexcept;
    unsigned long via_base() const noexcept { return _impl.Alloc::capacity; }
    bool via_base_eq() const noexcept { return _impl.Alloc::begin == _impl.end; }
};

template <typename T, typename Alloc>
inline bool ring_buf<T, Alloc>::empty() const noexcept {
    return _impl.begin == _impl.end;
}

template <typename T, typename Alloc>
inline unsigned long ring_buf<T, Alloc>::capacity() const noexcept {
    return _impl.capacity;
}

template <typename T, typename Alloc>
inline unsigned long ring_buf<T, Alloc>::bad_inherited() const noexcept {
    return _impl.from_alloc;
}

// A type parameter may share the nested record's unqualified name.
template <typename impl>
struct unrelated_owner {
    impl _impl;
    unsigned long via_parameter() const noexcept { return _impl.capacity; }
};

inline void inst10() {
    ring_buf<int, dummy_alloc> rb;
    (void)rb.empty();
    (void)rb.capacity();
    (void)rb.bad_inherited();
}
}
"#;
            std::fs::write(&src10, code10).unwrap();
            let out10 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr439::",
                ])
                .arg(&src10)
                .output()
                .unwrap();
            assert!(
                out10.status.success(),
                "clang failed: {}",
                String::from_utf8_lossy(&out10.stderr)
            );
            let json10 = String::from_utf8(out10.stdout).unwrap();
            let locate10 = |needle: &str| {
                let off = code10.find(needle).unwrap();
                let before = &code10[..off];
                let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = before.rsplit('\n').next().unwrap().len() + 1;
                (line, col, off)
            };
            let (l_md, c_md, o_md) = locate10("metadata() const");
            let (l_rm, c_rm, o_rm) = locate10("ref_meta() const");
            let (l_cc, c_cc, o_cc) = locate10("const_ctor_demo(flag_box<bio_tag> b)");
            let (l_em, c_em, o_em) = locate10("empty() const noexcept {");
            let (l_cp, c_cp, o_cp) = locate10("capacity() const noexcept {");
            let (l_bi, c_bi, o_bi) = locate10("bad_inherited() const noexcept {");
            let tc_rb = r#"[{"constraints":[],"display_name":"ring_buf<T, Alloc>","kind":"ClassTemplate","name":"ring_buf","usr":"c:@N@pr439@ST>2#T#T@ring_buf"}]"#;
            let (l_qb, c_qb, o_qb) = locate10("via_base() const noexcept {");
            let (l_qe, c_qe, o_qe) = locate10("via_base_eq() const noexcept {");
            let (l_tp, c_tp, o_tp) = locate10("via_parameter() const noexcept {");
            let tc_other = r#"[{"constraints":[],"display_name":"unrelated_owner<impl>","kind":"ClassTemplate","name":"unrelated_owner","usr":"c:@N@pr439@ST>1#T@unrelated_owner"}]"#;
            let sc10 = format!(
                r#"// Adjacent source contract declarations.
#pragma once
//@ target pr439::alias_holder::metadata() const
//@ bind {{"canonical_signature":"const pr439::deep::info &() const","id":"clang:p439_md","owner":{{"column":{c_md},"file":"pr439_e2e.cc","line":{l_md},"offset":{o_md}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._info != nullptr
//@ ensures result == *self._info
//@ throws false
//@ modifies nothing
const void* v1(const void* self);

//@ target pr439::alias_holder::ref_meta() const
//@ bind {{"canonical_signature":"const pr439::deep::info &() const","id":"clang:p439_rm","owner":{{"column":{c_rm},"file":"pr439_e2e.cc","line":{l_rm},"offset":{o_rm}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self._ref
//@ throws false
//@ modifies nothing
const void* v2(const void* self);

//@ target pr439::const_ctor_demo::const_ctor_demo(pr439::flag_box<pr439::bio_tag>)
//@ bind {{"canonical_signature":"void (pr439::flag_box<pr439::bio_tag>)","id":"clang:p439_cc","owner":{{"column":{c_cc},"file":"pr439_e2e.cc","line":{l_cc},"offset":{o_cc}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._bio == b
//@ throws false
//@ modifies self
void v3(void* self, int b);

//@ target pr439::ring_buf::empty() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p439_em","owner":{{"column":{c_em},"file":"pr439_e2e.cc","line":{l_em},"offset":{o_em}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_rb},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._impl.begin == self._impl.end)
//@ throws false
//@ modifies nothing
bool v4(const void* self) noexcept;

//@ target pr439::ring_buf::capacity() const noexcept
//@ bind {{"canonical_signature":"unsigned long () const noexcept","id":"clang:p439_cp","owner":{{"column":{c_cp},"file":"pr439_e2e.cc","line":{l_cp},"offset":{o_cp}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_rb},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self._impl.capacity
//@ throws false
//@ modifies nothing
unsigned long v5(const void* self) noexcept;

//@ target pr439::ring_buf::bad_inherited() const noexcept
//@ bind {{"canonical_signature":"unsigned long () const noexcept","id":"clang:p439_bi","owner":{{"column":{c_bi},"file":"pr439_e2e.cc","line":{l_bi},"offset":{o_bi}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_rb},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self._impl.from_alloc
//@ throws false
//@ modifies nothing
unsigned long v6(const void* self) noexcept;

//@ target pr439::ring_buf::via_base() const noexcept
//@ bind {{"canonical_signature":"unsigned long () const noexcept","id":"clang:p439_qb","owner":{{"column":{c_qb},"file":"pr439_e2e.cc","line":{l_qb},"offset":{o_qb}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_rb},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self._impl.capacity
//@ throws false
//@ modifies nothing
unsigned long v7(const void* self) noexcept;

//@ target pr439::ring_buf::via_base_eq() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p439_qe","owner":{{"column":{c_qe},"file":"pr439_e2e.cc","line":{l_qe},"offset":{o_qe}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_rb},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._impl.begin == self._impl.end)
//@ throws false
//@ modifies nothing
bool v8(const void* self) noexcept;

//@ target pr439::unrelated_owner::via_parameter() const noexcept
//@ bind {{"canonical_signature":"unsigned long () const noexcept","id":"clang:p439_tp","owner":{{"column":{c_tp},"file":"pr439_e2e.cc","line":{l_tp},"offset":{o_tp}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_other},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == self._impl.capacity
//@ throws false
//@ modifies nothing
unsigned long v9(const void* self) noexcept;

"#
            );
            let parsed10 = contracts_sidecar::parse_sidecar_str(
                "pr439_e2e.cc.contracts.hpp",
                &sc10,
                Some("pr439_e2e.cc"),
            )
            .unwrap();
            let refs10: Vec<&TargetBlock> = parsed10.target_blocks.iter().collect();
            let ext10 = extract_from_reader(
                dir.path(),
                std::io::Cursor::new(json10.as_bytes()),
                &refs10,
            )
            .unwrap();
            assert_eq!(
                ext10.get("clang:p439_md"),
                Some(&Member::Getter(Read::DerefField("_info".into())))
            );
            assert_eq!(
                ext10.get("clang:p439_rm"),
                Some(&Member::Getter(Read::RefField("_ref".into())))
            );
            assert_eq!(
                ext10.get("clang:p439_cc"),
                Some(&Member::Constructor {
                    parameters: vec!["b".into()],
                    fields: BTreeMap::from([("_bio".into(), Initial::Parameter(0))]),
                })
            );
            assert_eq!(
                ext10.get("clang:p439_em"),
                Some(&Member::Getter(Read::CompareFields {
                    left: "_impl.begin".into(),
                    right: "_impl.end".into(),
                    op: "==".into(),
                }))
            );
            assert_eq!(
                ext10.get("clang:p439_cp"),
                Some(&Member::Getter(Read::Field("_impl.capacity".into())))
            );
            assert!(!ext10.contains_key("clang:p439_bi"));
            for id in ["clang:p439_qb", "clang:p439_qe", "clang:p439_tp"] {
                assert!(!ext10.contains_key(id), "unexpected {id} in {ext10:?}");
            }

            // Real Clang E2E test for PR #474: MoveConstructor ownership transfers
            // (concrete, templated multi-field with sibling move, bool cancel) and
            // constructor-body field initialization, plus negative controls.
            let src11 = dir.path().join("pr474_e2e.cc");
            let code11 = r#"namespace pr474 {
struct impl { int x; };
struct del {
    impl* _impl;
    del(del&& x) noexcept : _impl(x._impl) { x._impl = nullptr; }
};

template <typename T>
struct tbuf {
    T* _buffer;
    unsigned long _size;
    del _deleter;
    tbuf(tbuf&& x) noexcept : _buffer(x._buffer), _size(x._size), _deleter(static_cast<del&&>(x._deleter)) {
        x._buffer = nullptr;
        x._size = 0;
    }
};

template <typename F>
struct defer_act {
    F _func;
    bool _cancelled;
    defer_act(defer_act&& o) noexcept : _func(static_cast<F&&>(o._func)), _cancelled(o._cancelled) {
        o._cancelled = true;
    }
};

struct bad_mv {
    int* _a;
    int* _b;
    bad_mv(bad_mv&& x) noexcept : _a(x._a), _b(nullptr) { x._b = nullptr; }
};

struct gdatum {
    unsigned char* data;
    unsigned size;
    gdatum() { data = nullptr; size = 0; }
};

inline void inst11(tbuf<char>&& tb, defer_act<int>&& da) {
    tbuf<char> t2(static_cast<tbuf<char>&&>(tb));
    defer_act<int> d2(static_cast<defer_act<int>&&>(da));
    (void)t2;
    (void)d2;
}
}
"#;
            std::fs::write(&src11, code11).unwrap();
            let out11 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr474::",
                ])
                .arg(&src11)
                .output()
                .unwrap();
            assert!(
                out11.status.success(),
                "clang failed: {}",
                String::from_utf8_lossy(&out11.stderr)
            );
            let json11 = String::from_utf8(out11.stdout).unwrap();
            let locate11 = |needle: &str| {
                let off = code11.find(needle).unwrap();
                let before = &code11[..off];
                let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = before.rsplit('\n').next().unwrap().len() + 1;
                (line, col, off)
            };
            let (l_del, c_del, o_del) = locate11("del(del&& x)");
            let (l_tb, c_tb, o_tb) = locate11("tbuf(tbuf&& x)");
            let (l_da, c_da, o_da) = locate11("defer_act(defer_act&& o)");
            let (l_bad, c_bad, o_bad) = locate11("bad_mv(bad_mv&& x)");
            let (l_gd, c_gd, o_gd) = locate11("gdatum() {");
            let tc_tb = r#"[{"constraints":[],"display_name":"tbuf<T>","kind":"ClassTemplate","name":"tbuf","usr":"c:@N@pr474@ST>1#T@tbuf"}]"#;
            let tc_da = r#"[{"constraints":[],"display_name":"defer_act<F>","kind":"ClassTemplate","name":"defer_act","usr":"c:@N@pr474@ST>1#T@defer_act"}]"#;
            let sc11 = format!(
                r#"// Adjacent source contract declarations.
#pragma once
//@ target pr474::del::del(pr474::del &&) noexcept
//@ bind {{"canonical_signature":"void (pr474::del &&) noexcept","id":"clang:p474_del","owner":{{"column":{c_del},"file":"pr474_e2e.cc","line":{l_del},"offset":{o_del}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._impl == old(x._impl) && x._impl == nullptr
//@ throws false
//@ modifies self
//@ modifies x
void w1(void* self, void* x) noexcept;

//@ target pr474::tbuf::tbuf<T>(pr474::tbuf<T> &&) noexcept
//@ bind {{"canonical_signature":"void (pr474::tbuf<T> &&) noexcept","id":"clang:p474_tb","owner":{{"column":{c_tb},"file":"pr474_e2e.cc","line":{l_tb},"offset":{o_tb}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_tb},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._buffer == old(x._buffer) && x._buffer == nullptr && self._size == old(x._size) && x._size == 0
//@ throws false
//@ modifies self
//@ modifies x
void w2(void* self, void* x) noexcept;

//@ target pr474::defer_act::defer_act<F>(pr474::defer_act<F> &&) noexcept
//@ bind {{"canonical_signature":"void (pr474::defer_act<F> &&) noexcept","id":"clang:p474_da","owner":{{"column":{c_da},"file":"pr474_e2e.cc","line":{l_da},"offset":{o_da}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_da},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._cancelled == old(o._cancelled) && o._cancelled == true
//@ throws false
//@ modifies self
//@ modifies o
void w3(void* self, void* o) noexcept;

//@ target pr474::bad_mv::bad_mv(pr474::bad_mv &&) noexcept
//@ bind {{"canonical_signature":"void (pr474::bad_mv &&) noexcept","id":"clang:p474_bad","owner":{{"column":{c_bad},"file":"pr474_e2e.cc","line":{l_bad},"offset":{o_bad}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._b == old(x._b) && x._b == nullptr
//@ throws false
//@ modifies self
//@ modifies x
void w4(void* self, void* x) noexcept;

//@ target pr474::gdatum::gdatum()
//@ bind {{"canonical_signature":"void ()","id":"clang:p474_gd","owner":{{"column":{c_gd},"file":"pr474_e2e.cc","line":{l_gd},"offset":{o_gd}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self.data == nullptr && self.size == 0
//@ throws false
//@ modifies self
void w5(void* self);
"#
            );
            let parsed11 = contracts_sidecar::parse_sidecar_str(
                "pr474_e2e.cc.contracts.hpp",
                &sc11,
                Some("pr474_e2e.cc"),
            )
            .unwrap();
            let refs11: Vec<&TargetBlock> = parsed11.target_blocks.iter().collect();
            let ext11 = extract_from_reader(
                dir.path(),
                std::io::Cursor::new(json11.as_bytes()),
                &refs11,
            )
            .unwrap();
            assert_eq!(
                ext11.get("clang:p474_del"),
                Some(&Member::MoveConstructor {
                    param: "x".into(),
                    transfers: BTreeMap::from([("_impl".into(), Initial::Zero)]),
                })
            );
            assert_eq!(
                ext11.get("clang:p474_tb"),
                Some(&Member::MoveConstructor {
                    param: "x".into(),
                    transfers: BTreeMap::from([
                        ("_buffer".into(), Initial::Zero),
                        ("_size".into(), Initial::Zero),
                    ]),
                })
            );
            assert_eq!(
                ext11.get("clang:p474_da"),
                Some(&Member::MoveConstructor {
                    param: "o".into(),
                    transfers: BTreeMap::from([("_cancelled".into(), Initial::Bool(true))]),
                })
            );
            assert!(!ext11.contains_key("clang:p474_bad"));
            assert_eq!(
                ext11.get("clang:p474_gd"),
                Some(&Member::Constructor {
                    parameters: vec![],
                    fields: BTreeMap::from([
                        ("data".into(), Initial::Zero),
                        ("size".into(), Initial::Zero),
                    ]),
                })
            );

            // Real Clang E2E test for std::exchange move constructors, ExchangeField,
            // raw-pointer DerefMemberField/DerefMemberCompareConst, and recursive nested
            // template record setters.
            let inc_dir = dir.path().join("include");
            std::fs::create_dir_all(&inc_dir).unwrap();
            let src12 = inc_dir.join("pr481_e2e.hh");
            let code12 = r#"#include <utility>
#include <cstdint>
#include <cstddef>
namespace pr481 {
namespace evil {
template <typename T, typename U>
T exchange(T& a, U&& b) noexcept { T old = a; a = b; return old; }
}
namespace std {
template <typename T, typename U>
T exchange(T& a, U&& b) noexcept { T old = a; a = b; return old; }
}

struct addr_t {
    unsigned ip;
    addr_t(const addr_t&) noexcept = default;
};
struct entry {
    addr_t addr;
    long _count;
};
struct smart_entry {
    entry* p;
    entry* operator->() const noexcept { return p; }
};
template <typename T>
struct lwp {
    entry* _p;
    bool owned() const noexcept { return _p->_count == 1; }
    bool bad_lt() const noexcept { return _p->_count < 2; }
    long count() const noexcept { return _p->_count; }
};
struct listener {
    entry* _entry;
    addr_t address() const noexcept { return _entry->addr; }
};
struct smart_holder {
    smart_entry _sp;
    addr_t bad_addr() const noexcept { return _sp->addr; }
    bool bad_owned() const noexcept { return _sp->_count == 1; }
};

template <typename Traits>
struct tcp_like {
    struct tcb {
        struct send_s {
            uint16_t dupacks = 0;
            uint32_t limited_transfer = 0;
        } _snd;
        void exit_fast_recovery() {
            _snd.dupacks = 0;
            _snd.limited_transfer = 0;
        }
        void bad_overflow() {
            _snd.dupacks = 70000;
        }
    };
};

struct fmap {
    void* _addr;
    size_t _length;
    fmap(fmap&& other) noexcept
        : _addr(::std::exchange(other._addr, nullptr))
        , _length(::std::exchange(other._length, 0)) {}
    bool _signalled = false;
    bool consume() noexcept { return ::std::exchange(_signalled, false); }
    size_t swap_len(size_t next) noexcept { return ::std::exchange(_length, next); }
};

struct bad_evil_mv {
    void* _p;
    bad_evil_mv(bad_evil_mv&& o) noexcept : _p(evil::exchange(o._p, nullptr)) {}
};
struct bad_shadow_mv {
    void* _p;
    bad_shadow_mv(bad_shadow_mv&& o) noexcept : _p(std::exchange(o._p, nullptr)) {}
};

template <typename Obj>
struct def_close {
    Obj& _obj;
    bool _closed = false;
    def_close(def_close&& x) noexcept : _obj(x._obj), _closed(::std::exchange(x._closed, true)) {}
};

inline void inst12(lwp<int>& w, def_close<int>&& dc) {
    (void)w.owned();
    (void)w.count();
    def_close<int> dc2(static_cast<def_close<int>&&>(dc));
    (void)dc2;
}
}
"#;
            std::fs::write(&src12, code12).unwrap();
            let out12 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr481::",
                ])
                .arg(&src12)
                .output()
                .unwrap();
            assert!(
                out12.status.success(),
                "clang failed: {}",
                String::from_utf8_lossy(&out12.stderr)
            );
            let json12 = String::from_utf8(out12.stdout).unwrap();
            let locate12 = |needle: &str| {
                let off = code12.find(needle).unwrap();
                let before = &code12[..off];
                let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = before.rsplit('\n').next().unwrap().len() + 1;
                (line, col, off)
            };
            let (l_own, c_own, o_own) = locate12("owned() const");
            let (l_blt, c_blt, o_blt) = locate12("bad_lt() const");
            let (l_cnt, c_cnt, o_cnt) = locate12("count() const");
            let (l_adr, c_adr, o_adr) = locate12("address() const");
            let (l_ba, c_ba, o_ba) = locate12("bad_addr() const");
            let (l_bo, c_bo, o_bo) = locate12("bad_owned() const");
            let (l_efr, c_efr, o_efr) = locate12("exit_fast_recovery()");
            let (l_bov, c_bov, o_bov) = locate12("bad_overflow()");
            let (l_fm, c_fm, o_fm) = locate12("fmap(fmap&& other)");
            let (l_con, c_con, o_con) = locate12("consume() noexcept");
            let (l_swp, c_swp, o_swp) = locate12("swap_len(size_t next)");
            let (l_bev, c_bev, o_bev) = locate12("bad_evil_mv(bad_evil_mv&& o)");
            let (l_bsh, c_bsh, o_bsh) = locate12("bad_shadow_mv(bad_shadow_mv&& o)");
            let (l_dc, c_dc, o_dc) = locate12("def_close(def_close&& x)");
            let tc_lwp = r#"[{"constraints":[],"display_name":"lwp<T>","kind":"ClassTemplate","name":"lwp","usr":"c:@N@pr481@ST>1#T@lwp"}]"#;
            let tc_tcp = r#"[{"constraints":[],"display_name":"tcp_like<Traits>","kind":"ClassTemplate","name":"tcp_like","usr":"c:@N@pr481@ST>1#T@tcp_like"}]"#;
            let tc_dc = r#"[{"constraints":[],"display_name":"def_close<Obj>","kind":"ClassTemplate","name":"def_close","usr":"c:@N@pr481@ST>1#T@def_close"}]"#;
            let sc12 = format!(
                r#"// Adjacent source contract declarations.
#pragma once
//@ target pr481::lwp::owned() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p481_own","owner":{{"column":{c_own},"file":"include/pr481_e2e.hh","line":{l_own},"offset":{o_own}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_lwp},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._p != nullptr
//@ ensures result == (self._p->_count == 1)
//@ throws false
//@ modifies nothing
bool m1(const void* self) noexcept;

//@ target pr481::lwp::bad_lt() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p481_blt","owner":{{"column":{c_blt},"file":"include/pr481_e2e.hh","line":{l_blt},"offset":{o_blt}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_lwp},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._p != nullptr
//@ ensures result == (self._p->_count < 2)
//@ throws false
//@ modifies nothing
bool m2(const void* self) noexcept;

//@ target pr481::lwp::count() const noexcept
//@ bind {{"canonical_signature":"long () const noexcept","id":"clang:p481_cnt","owner":{{"column":{c_cnt},"file":"include/pr481_e2e.hh","line":{l_cnt},"offset":{o_cnt}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_lwp},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._p != nullptr
//@ ensures result == self._p->_count
//@ throws false
//@ modifies nothing
long m3(const void* self) noexcept;

//@ target pr481::listener::address() const noexcept
//@ bind {{"canonical_signature":"pr481::addr_t () const noexcept","id":"clang:p481_adr","owner":{{"column":{c_adr},"file":"include/pr481_e2e.hh","line":{l_adr},"offset":{o_adr}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._entry != nullptr
//@ ensures result == self._entry->addr
//@ throws false
//@ modifies nothing
int m4(const void* self) noexcept;

//@ target pr481::smart_holder::bad_addr() const noexcept
//@ bind {{"canonical_signature":"pr481::addr_t () const noexcept","id":"clang:p481_ba","owner":{{"column":{c_ba},"file":"include/pr481_e2e.hh","line":{l_ba},"offset":{o_ba}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._sp != nullptr
//@ ensures result == self._sp->addr
//@ throws false
//@ modifies nothing
int m5(const void* self) noexcept;

//@ target pr481::smart_holder::bad_owned() const noexcept
//@ bind {{"canonical_signature":"bool () const noexcept","id":"clang:p481_bo","owner":{{"column":{c_bo},"file":"include/pr481_e2e.hh","line":{l_bo},"offset":{o_bo}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires self._sp != nullptr
//@ ensures result == (self._sp->_count == 1)
//@ throws false
//@ modifies nothing
bool m6(const void* self) noexcept;

//@ target pr481::tcp_like::tcb::exit_fast_recovery()
//@ bind {{"canonical_signature":"void ()","id":"clang:p481_efr","owner":{{"column":{c_efr},"file":"include/pr481_e2e.hh","line":{l_efr},"offset":{o_efr}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":{tc_tcp},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._snd.dupacks == 0 && self._snd.limited_transfer == 0
//@ throws false
//@ modifies self
void m7(void* self);

//@ target pr481::tcp_like::tcb::bad_overflow()
//@ bind {{"canonical_signature":"void ()","id":"clang:p481_bov","owner":{{"column":{c_bov},"file":"include/pr481_e2e.hh","line":{l_bov},"offset":{o_bov}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":{tc_tcp},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._snd.dupacks == 70000
//@ throws false
//@ modifies self
void m8(void* self);

//@ target pr481::fmap::fmap(pr481::fmap &&) noexcept
//@ bind {{"canonical_signature":"void (pr481::fmap &&) noexcept","id":"clang:p481_fm","owner":{{"column":{c_fm},"file":"include/pr481_e2e.hh","line":{l_fm},"offset":{o_fm}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._addr == old(other._addr) && other._addr == nullptr && self._length == old(other._length) && other._length == 0
//@ throws false
//@ modifies self
//@ modifies other
void m9(void* self, void* other) noexcept;

//@ target pr481::fmap::consume() noexcept
//@ bind {{"canonical_signature":"bool () noexcept","id":"clang:p481_con","owner":{{"column":{c_con},"file":"include/pr481_e2e.hh","line":{l_con},"offset":{o_con}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == old(self._signalled) && self._signalled == false
//@ throws false
//@ modifies self
bool m10(void* self) noexcept;

//@ target pr481::fmap::swap_len(unsigned long) noexcept
//@ bind {{"canonical_signature":"unsigned long (unsigned long) noexcept","id":"clang:p481_swp","owner":{{"column":{c_swp},"file":"include/pr481_e2e.hh","line":{l_swp},"offset":{o_swp}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == old(self._length) && self._length == next
//@ throws false
//@ modifies self
unsigned long m11(void* self, unsigned long next) noexcept;

//@ target pr481::bad_evil_mv::bad_evil_mv(pr481::bad_evil_mv &&) noexcept
//@ bind {{"canonical_signature":"void (pr481::bad_evil_mv &&) noexcept","id":"clang:p481_bev","owner":{{"column":{c_bev},"file":"include/pr481_e2e.hh","line":{l_bev},"offset":{o_bev}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._p == old(o._p) && o._p == nullptr
//@ throws false
//@ modifies self
//@ modifies o
void m12(void* self, void* o) noexcept;

//@ target pr481::bad_shadow_mv::bad_shadow_mv(pr481::bad_shadow_mv &&) noexcept
//@ bind {{"canonical_signature":"void (pr481::bad_shadow_mv &&) noexcept","id":"clang:p481_bsh","owner":{{"column":{c_bsh},"file":"include/pr481_e2e.hh","line":{l_bsh},"offset":{o_bsh}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._p == old(o._p) && o._p == nullptr
//@ throws false
//@ modifies self
//@ modifies o
void m13(void* self, void* o) noexcept;

//@ target pr481::def_close::def_close<Obj>(pr481::def_close<Obj> &&) noexcept
//@ bind {{"canonical_signature":"void (pr481::def_close<Obj> &&) noexcept","id":"clang:p481_dc","owner":{{"column":{c_dc},"file":"include/pr481_e2e.hh","line":{l_dc},"offset":{o_dc}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_dc},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._closed == old(x._closed) && x._closed == true
//@ throws false
//@ modifies self
//@ modifies x
void m14(void* self, void* x) noexcept;
"#
            );
            let parsed12 = contracts_sidecar::parse_sidecar_str(
                "include/pr481_e2e.hh.contracts.hpp",
                &sc12,
                Some("include/pr481_e2e.hh"),
            )
            .unwrap();
            let refs12: Vec<&TargetBlock> = parsed12.target_blocks.iter().collect();
            let mut batch12 = extract_with_primary_methods(
                dir.path(),
                std::io::Cursor::new(json12.as_bytes()),
                &refs12,
            )
            .unwrap();
            assert_eq!(
                batch12.members.get("clang:p481_own"),
                Some(&Member::Getter(Read::DerefMemberCompareConst {
                    ptr: "_p".into(),
                    member: "_count".into(),
                    value: 1,
                    op: "==".into(),
                }))
            );
            assert!(!batch12.members.contains_key("clang:p481_blt"));
            assert_eq!(
                batch12.members.get("clang:p481_cnt"),
                Some(&Member::Getter(Read::DerefMemberField {
                    ptr: "_p".into(),
                    member: "_count".into(),
                }))
            );
            assert_eq!(
                batch12.members.get("clang:p481_adr"),
                Some(&Member::Getter(Read::DerefMemberField {
                    ptr: "_entry".into(),
                    member: "addr".into(),
                }))
            );
            assert!(!batch12.members.contains_key("clang:p481_ba"));
            assert!(!batch12.members.contains_key("clang:p481_bo"));
            assert_eq!(
                batch12.members.get("clang:p481_efr"),
                Some(&Member::Setter {
                    parameters: vec![],
                    assignments: BTreeMap::from([
                        ("_snd.dupacks".into(), Initial::Zero),
                        ("_snd.limited_transfer".into(), Initial::Zero),
                    ]),
                })
            );
            assert!(!batch12.members.contains_key("clang:p481_bov"));
            // std::exchange candidates MUST stay pending until libclang verifies them.
            assert!(batch12.needs_canonical_types());
            for id in [
                "clang:p481_fm",
                "clang:p481_con",
                "clang:p481_swp",
                "clang:p481_bev",
                "clang:p481_bsh",
                "clang:p481_dc",
            ] {
                assert!(!batch12.members.contains_key(id), "{id} leaked before libclang");
            }
            // Verify real libclang promotes ONLY genuine system-header ::std::exchange
            // and rejects both evil::exchange and shadowed pr481::std::exchange!
            if let Ok(lib) = crate::libclang::LibClang::load(None) {
                let scope = crate::ScopeFilter::new(
                    dir.path(),
                    vec!["include".into()],
                    vec![],
                )
                .unwrap();
                let profile = crate::ProfileSpec::new("c++23-test", "c++23", "", vec![]);
                let entry = crate::CompileCommandEntry {
                    directory: dir.path().to_owned(),
                    file: src12.clone(),
                    rel_path: Some("include/pr481_e2e.hh".into()),
                    cleaned_args: vec!["-x".into(), "c++".into()],
                    is_header_probe: false,
                    is_c_source: false,
                    source_std: None,
                    exclusion_reason: None,
                    context_id: "c++23-test".into(),
                };
                // Rebind pending targets using libclang's actual inventory IDs so
                // resolve_canonical_types matches every function in this test TU.
                let inv = lib.extract_translation_unit(&entry, &profile, &scope).unwrap();
                assert_eq!(inv.status, "parsed", "{:?}", inv.diagnostics);
                let id_for = |line: usize| {
                    inv.functions
                        .iter()
                        .find(|f| f.owner.line == line as u32)
                        .unwrap_or_else(|| {
                            panic!(
                                "missing line {line} in libclang inventory: {:?}",
                                inv.functions
                                    .iter()
                                    .map(|f| (&f.qualified_name, f.owner.line))
                                    .collect::<Vec<_>>()
                            )
                        })
                        .id
                        .clone()
                };
                let mut remapped = BTreeMap::new();
                for (fake, line) in [
                    ("clang:p481_fm", l_fm),
                    ("clang:p481_con", l_con),
                    ("clang:p481_swp", l_swp),
                    ("clang:p481_bev", l_bev),
                    ("clang:p481_bsh", l_bsh),
                    ("clang:p481_dc", l_dc),
                ] {
                    if let Some(p) = batch12.pending_exchange.remove(fake) {
                        remapped.insert(id_for(line), p);
                    }
                }
                batch12.pending_exchange = remapped;
                let deps: BTreeMap<String, String> = inv
                    .dependencies
                    .iter()
                    .map(|d| (d.path.clone(), d.sha256.clone()))
                    .collect();
                batch12
                    .resolve_canonical_types(&lib, &entry, &profile, &scope, &deps)
                    .unwrap();
                assert_eq!(
                    batch12.members.get(&id_for(l_fm)),
                    Some(&Member::MoveConstructor {
                        param: "other".into(),
                        transfers: BTreeMap::from([
                            ("_addr".into(), Initial::Zero),
                            ("_length".into(), Initial::Zero),
                        ]),
                    })
                );
                assert_eq!(
                    batch12.members.get(&id_for(l_con)),
                    Some(&Member::ExchangeField {
                        field: "_signalled".into(),
                        parameters: vec![],
                        replacement: Initial::Bool(false),
                    })
                );
                assert_eq!(
                    batch12.members.get(&id_for(l_swp)),
                    Some(&Member::ExchangeField {
                        field: "_length".into(),
                        parameters: vec!["next".into()],
                        replacement: Initial::Parameter(0),
                    })
                );
                assert_eq!(
                    batch12.members.get(&id_for(l_dc)),
                    Some(&Member::MoveConstructor {
                        param: "x".into(),
                        transfers: BTreeMap::from([("_closed".into(), Initial::Bool(true))]),
                    })
                );
                assert!(
                    !batch12.members.contains_key(&id_for(l_bev)),
                    "evil::exchange must be rejected!"
                );
                assert!(
                    !batch12.members.contains_key(&id_for(l_bsh)),
                    "shadowed pr481::std::exchange must be rejected!"
                );
            }

            // Real Clang + libclang E2E test for IfNonNullDerefMember, libclang-verified
            // std::swap (SwapField), and zero-param empty NoOp.
            let src13 = inc_dir.join("pr485_e2e.hh");
            let code13 = r#"#include <utility>
namespace pr485 {
namespace evil {
template <typename T>
void swap(T& a, T& b) noexcept { T t = a; a = b; b = t; }
}
namespace std {
template <typename T>
void swap(T& a, T& b) noexcept { T t = a; a = b; b = t; }
}

struct ctrl { long _count; };
struct smart_ctrl {
    ctrl* p;
    explicit operator bool() const noexcept { return p != nullptr; }
    ctrl* operator->() const noexcept { return p; }
};
template <typename T>
struct lwp {
    ctrl* _p;
    ctrl* _q;
    long use_count() const noexcept {
        if (_p) {
            return _p->_count;
        } else {
            return 0;
        }
    }
    long ternary_count() const noexcept {
        return _p ? _p->_count : 0;
    }
    long bad_mismatch() const noexcept {
        if (_p) {
            return _q->_count;
        } else {
            return 0;
        }
    }
};
struct bad_smart_uc {
    smart_ctrl _sp;
    long use_count() const noexcept {
        if (_sp) {
            return _sp->_count;
        } else {
            return 0;
        }
    }
};

template <typename T>
struct pipe_r {
    T* _bufp;
    pipe_r& operator=(pipe_r&& other) noexcept {
        ::std::swap(_bufp, other._bufp);
        return *this;
    }
};
struct topo {
    void* _topology;
    topo& operator=(topo&& o) noexcept {
        if (this != &o) {
            ::std::swap(_topology, o._topology);
        }
        return *this;
    }
};
struct bad_evil_swap {
    void* _p;
    bad_evil_swap& operator=(bad_evil_swap&& o) noexcept {
        evil::swap(_p, o._p);
        return *this;
    }
};
struct bad_shadow_swap {
    void* _p;
    bad_shadow_swap& operator=(bad_shadow_swap&& o) noexcept {
        std::swap(_p, o._p);
        return *this;
    }
};

inline void ntoh_empty() {}

inline void inst13(lwp<int>& w, pipe_r<char>& a, pipe_r<char>&& b) {
    (void)w.use_count();
    (void)w.ternary_count();
    a = static_cast<pipe_r<char>&&>(b);
}
}
"#;
            std::fs::write(&src13, code13).unwrap();
            let out13 = std::process::Command::new(clang)
                .args([
                    "-std=c++23",
                    "-x",
                    "c++",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr485::",
                ])
                .arg(&src13)
                .output()
                .unwrap();
            assert!(
                out13.status.success(),
                "clang failed: {}",
                String::from_utf8_lossy(&out13.stderr)
            );
            let json13 = String::from_utf8(out13.stdout).unwrap();
            let locate13 = |needle: &str| {
                let off = code13.find(needle).unwrap();
                let before = &code13[..off];
                let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = before.rsplit('\n').next().unwrap().len() + 1;
                (line, col, off)
            };
            let (l_uc, c_uc, o_uc) = locate13("use_count() const noexcept {\n        if (_p)");
            let (l_tc, c_tc, o_tc) = locate13("ternary_count() const");
            let (l_bm, c_bm, o_bm) = locate13("bad_mismatch() const");
            let (l_bs, c_bs, o_bs) = locate13("use_count() const noexcept {\n        if (_sp)");
            let (l_pr, c_pr, o_pr) = locate13("operator=(pipe_r&& other)");
            let (l_tp, c_tp, o_tp) = locate13("operator=(topo&& o)");
            let (l_be, c_be, o_be) = locate13("operator=(bad_evil_swap&& o)");
            let (l_bsh2, c_bsh2, o_bsh2) = locate13("operator=(bad_shadow_swap&& o)");
            let (l_nt, c_nt, o_nt) = locate13("ntoh_empty()");
            let tc_lwp2 = r#"[{"constraints":[],"display_name":"lwp<T>","kind":"ClassTemplate","name":"lwp","usr":"c:@N@pr485@ST>1#T@lwp"}]"#;
            let tc_pr = r#"[{"constraints":[],"display_name":"pipe_r<T>","kind":"ClassTemplate","name":"pipe_r","usr":"c:@N@pr485@ST>1#T@pipe_r"}]"#;
            let sc13 = format!(
                r#"// Adjacent source contract declarations.
#pragma once
//@ target pr485::lwp::use_count() const noexcept
//@ bind {{"canonical_signature":"long () const noexcept","id":"clang:p485_uc","owner":{{"column":{c_uc},"file":"include/pr485_e2e.hh","line":{l_uc},"offset":{o_uc}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_lwp2},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._p != nullptr ? self._p->_count : 0)
//@ throws false
//@ modifies nothing
long n1(const void* self) noexcept;

//@ target pr485::lwp::ternary_count() const noexcept
//@ bind {{"canonical_signature":"long () const noexcept","id":"clang:p485_tc","owner":{{"column":{c_tc},"file":"include/pr485_e2e.hh","line":{l_tc},"offset":{o_tc}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_lwp2},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._p != nullptr ? self._p->_count : 0)
//@ throws false
//@ modifies nothing
long n2(const void* self) noexcept;

//@ target pr485::lwp::bad_mismatch() const noexcept
//@ bind {{"canonical_signature":"long () const noexcept","id":"clang:p485_bm","owner":{{"column":{c_bm},"file":"include/pr485_e2e.hh","line":{l_bm},"offset":{o_bm}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_lwp2},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._p != nullptr ? self._q->_count : 0)
//@ throws false
//@ modifies nothing
long n3(const void* self) noexcept;

//@ target pr485::bad_smart_uc::use_count() const noexcept
//@ bind {{"canonical_signature":"long () const noexcept","id":"clang:p485_bs","owner":{{"column":{c_bs},"file":"include/pr485_e2e.hh","line":{l_bs},"offset":{o_bs}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":true,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures result == (self._sp != nullptr ? self._sp->_count : 0)
//@ throws false
//@ modifies nothing
long n4(const void* self) noexcept;

//@ target pr485::pipe_r::operator=(pr485::pipe_r<T> &&) noexcept
//@ bind {{"canonical_signature":"pr485::pipe_r<T> &(pr485::pipe_r<T> &&) noexcept","id":"clang:p485_pr","owner":{{"column":{c_pr},"file":"include/pr485_e2e.hh","line":{l_pr},"offset":{o_pr}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":{tc_pr},"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._bufp == old(other._bufp) && other._bufp == old(self._bufp)
//@ throws false
//@ modifies self
//@ modifies other
void* n5(void* self, void* other) noexcept;

//@ target pr485::topo::operator=(pr485::topo &&) noexcept
//@ bind {{"canonical_signature":"pr485::topo &(pr485::topo &&) noexcept","id":"clang:p485_tp","owner":{{"column":{c_tp},"file":"include/pr485_e2e.hh","line":{l_tp},"offset":{o_tp}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._topology == old(o._topology) && o._topology == old(self._topology)
//@ throws false
//@ modifies self
//@ modifies o
void* n6(void* self, void* o) noexcept;

//@ target pr485::bad_evil_swap::operator=(pr485::bad_evil_swap &&) noexcept
//@ bind {{"canonical_signature":"pr485::bad_evil_swap &(pr485::bad_evil_swap &&) noexcept","id":"clang:p485_be","owner":{{"column":{c_be},"file":"include/pr485_e2e.hh","line":{l_be},"offset":{o_be}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._p == old(o._p) && o._p == old(self._p)
//@ throws false
//@ modifies self
//@ modifies o
void* n7(void* self, void* o) noexcept;

//@ target pr485::bad_shadow_swap::operator=(pr485::bad_shadow_swap &&) noexcept
//@ bind {{"canonical_signature":"pr485::bad_shadow_swap &(pr485::bad_shadow_swap &&) noexcept","id":"clang:p485_bsh2","owner":{{"column":{c_bsh2},"file":"include/pr485_e2e.hh","line":{l_bsh2},"offset":{o_bsh2}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":4,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures self._p == old(o._p) && o._p == old(self._p)
//@ throws false
//@ modifies self
//@ modifies o
void* n8(void* self, void* o) noexcept;

//@ target pr485::ntoh_empty()
//@ bind {{"canonical_signature":"void ()","id":"clang:p485_nt","owner":{{"column":{c_nt},"file":"include/pr485_e2e.hh","line":{l_nt},"offset":{o_nt}}},"ownership":"definition","profiles":{{}},"qualifiers":{{"const":false,"exception_specification":0,"ref":"none","static":false}},"template_context":[],"template_parameters":[],"toolchain":"tc"}}
//@ status ready
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
void n9();
"#
            );
            let parsed13 = contracts_sidecar::parse_sidecar_str(
                "include/pr485_e2e.hh.contracts.hpp",
                &sc13,
                Some("include/pr485_e2e.hh"),
            )
            .unwrap();
            let refs13: Vec<&TargetBlock> = parsed13.target_blocks.iter().collect();
            let mut batch13 = extract_with_primary_methods(
                dir.path(),
                std::io::Cursor::new(json13.as_bytes()),
                &refs13,
            )
            .unwrap();
            assert_eq!(
                batch13.members.get("clang:p485_uc"),
                Some(&Member::Getter(Read::IfNonNullDerefMember {
                    ptr: "_p".into(),
                    member: "_count".into(),
                    else_val: 0,
                }))
            );
            assert_eq!(
                batch13.members.get("clang:p485_tc"),
                Some(&Member::Getter(Read::IfNonNullDerefMember {
                    ptr: "_p".into(),
                    member: "_count".into(),
                    else_val: 0,
                }))
            );
            assert!(!batch13.members.contains_key("clang:p485_bm"));
            assert!(!batch13.members.contains_key("clang:p485_bs"));
            assert_eq!(batch13.members.get("clang:p485_nt"), Some(&Member::NoOp));
            // Swap candidates MUST stay pending until libclang verifies ::std::swap!
            assert!(batch13.needs_canonical_types());
            for id in ["clang:p485_pr", "clang:p485_tp", "clang:p485_be", "clang:p485_bsh2"] {
                assert!(!batch13.members.contains_key(id), "{id} leaked before libclang");
            }
            if let Ok(lib) = crate::libclang::LibClang::load(None) {
                let scope = crate::ScopeFilter::new(
                    dir.path(),
                    vec!["include".into()],
                    vec![],
                )
                .unwrap();
                let profile = crate::ProfileSpec::new("c++23-test", "c++23", "", vec![]);
                let entry = crate::CompileCommandEntry {
                    directory: dir.path().to_owned(),
                    file: src13.clone(),
                    rel_path: Some("include/pr485_e2e.hh".into()),
                    cleaned_args: vec!["-x".into(), "c++".into()],
                    is_header_probe: false,
                    is_c_source: false,
                    source_std: None,
                    exclusion_reason: None,
                    context_id: "c++23-test".into(),
                };
                let inv = lib.extract_translation_unit(&entry, &profile, &scope).unwrap();
                assert_eq!(inv.status, "parsed", "{:?}", inv.diagnostics);
                let id_for = |line: usize| {
                    inv.functions
                        .iter()
                        .find(|f| f.owner.line == line as u32)
                        .unwrap()
                        .id
                        .clone()
                };
                let mut remapped = BTreeMap::new();
                for (fake, line) in [
                    ("clang:p485_pr", l_pr),
                    ("clang:p485_tp", l_tp),
                    ("clang:p485_be", l_be),
                    ("clang:p485_bsh2", l_bsh2),
                ] {
                    if let Some(p) = batch13.pending_exchange.remove(fake) {
                        remapped.insert(id_for(line), p);
                    }
                }
                batch13.pending_exchange = remapped;
                let deps: BTreeMap<String, String> = inv
                    .dependencies
                    .iter()
                    .map(|d| (d.path.clone(), d.sha256.clone()))
                    .collect();
                batch13
                    .resolve_canonical_types(&lib, &entry, &profile, &scope, &deps)
                    .unwrap();
                assert_eq!(
                    batch13.members.get(&id_for(l_pr)),
                    Some(&Member::SwapField {
                        param: "other".into(),
                        field: "_bufp".into(),
                    })
                );
                assert_eq!(
                    batch13.members.get(&id_for(l_tp)),
                    Some(&Member::SwapField {
                        param: "o".into(),
                        field: "_topology".into(),
                    })
                );
                assert!(
                    !batch13.members.contains_key(&id_for(l_be)),
                    "evil::swap must be rejected!"
                );
                assert!(
                    !batch13.members.contains_key(&id_for(l_bsh2)),
                    "shadowed pr485::std::swap must be rejected!"
                );
            }
            // PR #488 E2E: namespaced template std::swap, MoveAssign (copy+reset &
            // std::exchange), defaulted default ctors / in-class FieldDecl initializers,
            // and defaulted empty destructors.
            let src14 = inc_dir.join("pr488_e2e.hh");
            let code14 = "\
#include <memory>
#include <utility>
#include <vector>
namespace pr488 {
struct helper {
    int h = 0;
    helper() = default;
    helper(const helper&) = default;
    helper(helper&&) noexcept = default;
    helper& operator=(helper&&) noexcept = default;
    ~helper() {}
};
template <typename T>
struct pipe_r {
    T* _bufp;
    pipe_r& operator=(pipe_r&& other) noexcept {
        std::swap(_bufp, other._bufp);
        return *this;
    }
};
template <typename T>
struct tbuf {
    T* _buffer;
    unsigned long _size;
    helper _del;
    tbuf& operator=(tbuf&& x) noexcept {
        if (this != &x) {
            _buffer = x._buffer;
            _size = x._size;
            _del = std::move(x._del);
            x._buffer = nullptr;
            x._size = 0;
        }
        return *this;
    }
};
template <typename T>
struct ostrm {
    helper _del;
    unsigned long _n;
    bool _flag;
    ostrm& operator=(ostrm&& o) noexcept {
        if (this != &o) {
            _del = std::move(o._del);
            _n = std::exchange(o._n, 0);
            _flag = std::exchange(o._flag, false);
        }
        return *this;
    }
};
struct bad_no_guard {
    unsigned long _n;
    bad_no_guard& operator=(bad_no_guard&& o) noexcept {
        _n = o._n;
        o._n = 0;
        return *this;
    }
};
struct bad_touch {
    unsigned long _n;
    helper _del;
    bad_touch& operator=(bad_touch&& o) noexcept {
        if (this != &o) {
            _n = o._n;
            _del.h = static_cast<int>(o._n);
            o._n = 0;
        }
        return *this;
    }
};
namespace evil {
template <typename T, typename U>
T exchange(T& obj, U&& val) noexcept { T old = obj; obj = val; return old; }
}
struct bad_evil_ma {
    unsigned long _n;
    bad_evil_ma& operator=(bad_evil_ma&& o) noexcept {
        if (this != &o) {
            _n = evil::exchange(o._n, 0);
        }
        return *this;
    }
};
struct fmap {
    void* _addr = nullptr;
    unsigned long _length = 0;
    fmap() noexcept = default;
    fmap(const fmap&) = default;
};
inline fmap make_fmap() noexcept { return fmap(); }
template <typename T>
struct wptr {
    T* _ptr{nullptr};
    wptr() noexcept {}
};
template <typename F>
struct defer_a {
    F _f;
    bool _cancelled = false;
    defer_a(F&& f) noexcept : _f(static_cast<F&&>(f)) {}
};
struct bad_this_init {
    int _a = 0;
    void* _self = this;
    bad_this_init() = default;
};
struct iface {
    virtual ~iface() = default;
};
struct non_empty_dtor {
    helper _h;
    ~non_empty_dtor() = default;
};
}
";
            std::fs::write(&src14, code14).unwrap();
            let dump14 = std::process::Command::new(clang)
                .args([
                    "-x",
                    "c++",
                    "-std=c++23",
                    "-fsyntax-only",
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    "-ast-dump-filter=pr488::",
                ])
                .arg(&src14)
                .output()
                .unwrap();
            assert!(dump14.status.success(), "{}", String::from_utf8_lossy(&dump14.stderr));
            let locate14 = |needle: &str| {
                let off = code14.find(needle).unwrap();
                let before = &code14[..off];
                let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = before.rsplit('\n').next().unwrap().len() + 1;
                (line, (col, off))
            };
            let (l_pr, loc_pr) = locate14("operator=(pipe_r&& other)");
            let (l_tb, loc_tb) = locate14("operator=(tbuf&& x)");
            let (l_os, loc_os) = locate14("operator=(ostrm&& o)");
            let (l_bng, loc_bng) = locate14("operator=(bad_no_guard&& o)");
            let (l_bt, loc_bt) = locate14("operator=(bad_touch&& o)");
            let (l_be, loc_be) = locate14("operator=(bad_evil_ma&& o)");
            let (l_fm, loc_fm) = locate14("fmap() noexcept = default;");
            let (l_fmc, loc_fmc) = locate14("fmap(const fmap&) = default;");
            let (l_wp, loc_wp) = locate14("wptr() noexcept {}");
            let (l_da, loc_da) = locate14("defer_a(F&& f)");
            let (l_bti, loc_bti) = locate14("bad_this_init() = default;");
            let (l_if, loc_if) = locate14("~iface() = default;");
            let (l_ned, loc_ned) = locate14("~non_empty_dtor() = default;");
            let tpl_ctx = |n: &str| {
                serde_json::json!([{"constraints": [], "display_name": n, "kind": "ClassTemplate", "name": n, "usr": format!("u_{n}")}])
            };
            let sc14 = format!(
                "\
//@ target pr488::pipe_r::operator=(pr488::pipe_r<T> &&) noexcept
//@ bind {{\"canonical_signature\": \"pipe_r<type-parameter-0-0> &(pipe_r<type-parameter-0-0> &&) noexcept\", \"id\": \"clang:p488_pr\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 4, \"ref\": \"none\", \"static\": false}}, \"template_context\": {}, \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires true
//@ ensures self._bufp == old(other._bufp) && other._bufp == old(self._bufp)
//@ throws false
//@ modifies self
//@ modifies other
void* c1(void* self, void* other) noexcept;

//@ target pr488::tbuf::operator=(pr488::tbuf<T> &&) noexcept
//@ bind {{\"canonical_signature\": \"tbuf<type-parameter-0-0> &(tbuf<type-parameter-0-0> &&) noexcept\", \"id\": \"clang:p488_tb\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 4, \"ref\": \"none\", \"static\": false}}, \"template_context\": {}, \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires &self != &x
//@ ensures self._buffer == old(x._buffer) && x._buffer == nullptr && self._size == old(x._size) && x._size == 0
//@ throws false
//@ modifies self
//@ modifies x
void* c2(void* self, void* x) noexcept;

//@ target pr488::ostrm::operator=(pr488::ostrm<T> &&) noexcept
//@ bind {{\"canonical_signature\": \"ostrm<type-parameter-0-0> &(ostrm<type-parameter-0-0> &&) noexcept\", \"id\": \"clang:p488_os\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 4, \"ref\": \"none\", \"static\": false}}, \"template_context\": {}, \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires &self != &o
//@ ensures self._n == old(o._n) && o._n == 0 && self._flag == old(o._flag) && o._flag == false
//@ throws false
//@ modifies self
//@ modifies o
void* c3(void* self, void* o) noexcept;

//@ target pr488::bad_no_guard::operator=(pr488::bad_no_guard &&) noexcept
//@ bind {{\"canonical_signature\": \"pr488::bad_no_guard &(pr488::bad_no_guard &&) noexcept\", \"id\": \"clang:p488_bng\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 4, \"ref\": \"none\", \"static\": false}}, \"template_context\": [], \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires &self != &o
//@ ensures self._n == old(o._n) && o._n == 0
//@ throws false
//@ modifies self
//@ modifies o
void* c4(void* self, void* o) noexcept;

//@ target pr488::bad_touch::operator=(pr488::bad_touch &&) noexcept
//@ bind {{\"canonical_signature\": \"pr488::bad_touch &(pr488::bad_touch &&) noexcept\", \"id\": \"clang:p488_bt\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 4, \"ref\": \"none\", \"static\": false}}, \"template_context\": [], \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires &self != &o
//@ ensures self._n == old(o._n) && o._n == 0
//@ throws false
//@ modifies self
//@ modifies o
void* c5(void* self, void* o) noexcept;

//@ target pr488::bad_evil_ma::operator=(pr488::bad_evil_ma &&) noexcept
//@ bind {{\"canonical_signature\": \"pr488::bad_evil_ma &(pr488::bad_evil_ma &&) noexcept\", \"id\": \"clang:p488_be\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 4, \"ref\": \"none\", \"static\": false}}, \"template_context\": [], \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires &self != &o
//@ ensures self._n == old(o._n) && o._n == 0
//@ throws false
//@ modifies self
//@ modifies o
void* c6(void* self, void* o) noexcept;

//@ target pr488::fmap::fmap() noexcept
//@ bind {{\"canonical_signature\": \"void () noexcept\", \"id\": \"clang:p488_fm\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 4, \"ref\": \"none\", \"static\": false}}, \"template_context\": [], \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires true
//@ ensures self._addr == nullptr && self._length == 0
//@ throws false
//@ modifies self
void c7(void* self) noexcept;

//@ target pr488::fmap::fmap(const pr488::fmap &)
//@ bind {{\"canonical_signature\": \"void (const pr488::fmap &)\", \"id\": \"clang:p488_fmc\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 0, \"ref\": \"none\", \"static\": false}}, \"template_context\": [], \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires true
//@ ensures self._addr == nullptr && self._length == 0
//@ throws false
//@ modifies self
void c8(void* self, const void* o);

//@ target pr488::wptr::wptr() noexcept
//@ bind {{\"canonical_signature\": \"void () noexcept\", \"id\": \"clang:p488_wp\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 4, \"ref\": \"none\", \"static\": false}}, \"template_context\": {}, \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires true
//@ ensures self._ptr == nullptr
//@ throws false
//@ modifies self
void c9(void* self) noexcept;

//@ target pr488::defer_a::defer_a(F &&) noexcept
//@ bind {{\"canonical_signature\": \"void (type-parameter-0-0 &&) noexcept\", \"id\": \"clang:p488_da\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 4, \"ref\": \"none\", \"static\": false}}, \"template_context\": {}, \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires true
//@ ensures self._cancelled == false
//@ throws false
//@ modifies self
void c10(void* self, void* f) noexcept;

//@ target pr488::bad_this_init::bad_this_init()
//@ bind {{\"canonical_signature\": \"void ()\", \"id\": \"clang:p488_bti\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 0, \"ref\": \"none\", \"static\": false}}, \"template_context\": [], \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires true
//@ ensures self._a == 0
//@ throws false
//@ modifies self
void c11(void* self);

//@ target pr488::iface::~iface()
//@ bind {{\"canonical_signature\": \"void ()\", \"id\": \"clang:p488_if\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 0, \"ref\": \"none\", \"static\": false}}, \"template_context\": [], \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires true
//@ ensures resources_released(self)
//@ throws false
//@ modifies self
void c12(void* self);

//@ target pr488::non_empty_dtor::~non_empty_dtor()
//@ bind {{\"canonical_signature\": \"void ()\", \"id\": \"clang:p488_ned\", \"owner\": {{\"column\": {}, \"file\": \"include/pr488_e2e.hh\", \"line\": {}, \"offset\": {}}}, \"ownership\": \"definition\", \"profiles\": {{}}, \"qualifiers\": {{\"const\": false, \"exception_specification\": 0, \"ref\": \"none\", \"static\": false}}, \"template_context\": [], \"template_parameters\": [], \"toolchain\": \"tc\"}}
//@ status ready
//@ requires true
//@ ensures resources_released(self)
//@ throws false
//@ modifies self
void c13(void* self);
",
                loc_pr.0, l_pr, loc_pr.1, tpl_ctx("pipe_r"),
                loc_tb.0, l_tb, loc_tb.1, tpl_ctx("tbuf"),
                loc_os.0, l_os, loc_os.1, tpl_ctx("ostrm"),
                loc_bng.0, l_bng, loc_bng.1,
                loc_bt.0, l_bt, loc_bt.1,
                loc_be.0, l_be, loc_be.1,
                loc_fm.0, l_fm, loc_fm.1,
                loc_fmc.0, l_fmc, loc_fmc.1,
                loc_wp.0, l_wp, loc_wp.1, tpl_ctx("wptr"),
                loc_da.0, l_da, loc_da.1, tpl_ctx("defer_a"),
                loc_bti.0, l_bti, loc_bti.1,
                loc_if.0, l_if, loc_if.1,
                loc_ned.0, l_ned, loc_ned.1,
            );
            let parsed14 = contracts_sidecar::parse_sidecar_str(
                "include/pr488_e2e.hh.contracts.hpp",
                &sc14,
                Some("include/pr488_e2e.hh"),
            )
            .unwrap();
            let refs14: Vec<&TargetBlock> = parsed14.target_blocks.iter().collect();
            let mut batch14 = extract_with_primary_methods(
                dir.path(),
                std::io::Cursor::new(&dump14.stdout),
                &refs14,
            )
            .unwrap();
            assert_eq!(
                batch14.members.get("clang:p488_tb"),
                Some(&Member::MoveAssign {
                    param: "x".into(),
                    transfers: BTreeMap::from([
                        ("_buffer".into(), Initial::Zero),
                        ("_size".into(), Initial::Zero),
                    ]),
                })
            );
            assert_eq!(
                batch14.members.get("clang:p488_fm"),
                Some(&Member::Constructor {
                    parameters: vec![],
                    fields: BTreeMap::from([
                        ("_addr".into(), Initial::Zero),
                        ("_length".into(), Initial::Zero),
                    ]),
                })
            );
            assert_eq!(
                batch14.members.get("clang:p488_wp"),
                Some(&Member::Constructor {
                    parameters: vec![],
                    fields: BTreeMap::from([("_ptr".into(), Initial::Zero)]),
                })
            );
            assert_eq!(
                batch14.members.get("clang:p488_da"),
                Some(&Member::Constructor {
                    parameters: vec!["f".into()],
                    fields: BTreeMap::from([("_cancelled".into(), Initial::Bool(false))]),
                })
            );
            assert_eq!(
                batch14.members.get("clang:p488_if"),
                Some(&Member::EmptyDestructor)
            );
            for neg in [
                "clang:p488_bng",
                "clang:p488_bt",
                "clang:p488_fmc",
                "clang:p488_bti",
                "clang:p488_ned",
            ] {
                assert!(!batch14.members.contains_key(neg), "{neg} should be rejected");
            }
            for pend in ["clang:p488_pr", "clang:p488_os", "clang:p488_be"] {
                assert!(!batch14.members.contains_key(pend), "{pend} leaked before libclang");
            }
            if let Ok(lib) = crate::libclang::LibClang::load(None) {
                let scope = crate::ScopeFilter::new(
                    dir.path(),
                    vec!["include".into()],
                    vec![],
                )
                .unwrap();
                let profile = crate::ProfileSpec::new("c++23-test", "c++23", "", vec![]);
                let entry = crate::CompileCommandEntry {
                    directory: dir.path().to_owned(),
                    file: src14.clone(),
                    rel_path: Some("include/pr488_e2e.hh".into()),
                    cleaned_args: vec!["-x".into(), "c++".into()],
                    is_header_probe: false,
                    is_c_source: false,
                    source_std: None,
                    exclusion_reason: None,
                    context_id: "c++23-test".into(),
                };
                let inv = lib.extract_translation_unit(&entry, &profile, &scope).unwrap();
                assert_eq!(inv.status, "parsed", "{:?}", inv.diagnostics);
                let id_for = |line: usize| {
                    inv.functions
                        .iter()
                        .find(|f| f.owner.line == line as u32)
                        .unwrap()
                        .id
                        .clone()
                };
                let mut remapped = BTreeMap::new();
                for (fake, line) in [
                    ("clang:p488_pr", l_pr),
                    ("clang:p488_os", l_os),
                    ("clang:p488_be", l_be),
                ] {
                    if let Some(p) = batch14.pending_exchange.remove(fake) {
                        remapped.insert(id_for(line), p);
                    }
                }
                batch14.pending_exchange = remapped;
                let deps: BTreeMap<String, String> = inv
                    .dependencies
                    .iter()
                    .map(|d| (d.path.clone(), d.sha256.clone()))
                    .collect();
                batch14
                    .resolve_canonical_types(&lib, &entry, &profile, &scope, &deps)
                    .unwrap();
                assert_eq!(
                    batch14.members.get(&id_for(l_pr)),
                    Some(&Member::SwapField {
                        param: "other".into(),
                        field: "_bufp".into(),
                    })
                );
                assert_eq!(
                    batch14.members.get(&id_for(l_os)),
                    Some(&Member::MoveAssign {
                        param: "o".into(),
                        transfers: BTreeMap::from([
                            ("_flag".into(), Initial::Bool(false)),
                            ("_n".into(), Initial::Zero),
                        ]),
                    })
                );
                assert!(
                    !batch14.members.contains_key(&id_for(l_be)),
                    "evil::exchange in MoveAssign must be rejected!"
                );
            }
        }
    }
}
