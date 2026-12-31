//! Canonical symbolic VC expression IR, exact concrete evaluator,
//! algebraic/boolean simplifier, and SMT-LIB2 renderer.

use contracts_ir::{OverflowMode, SharedType};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Canonical symbolic type inside verification conditions.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum VcType {
    Bool,
    /// Integer type; `bits = None` denotes unbounded mathematical integers `ℤ`.
    Int {
        bits: Option<u16>,
        signed: bool,
    },
    /// Pointer address modeled as a non-negative integer (`0 == nullptr`).
    Pointer,
    /// Functional array mapping integer indices to element values.
    Array {
        elem: Box<VcType>,
    },
    /// Uninterpreted / opaque value domain.
    Opaque {
        tag: String,
    },
}

impl VcType {
    pub fn math_int() -> Self {
        Self::Int {
            bits: None,
            signed: true,
        }
    }

    pub fn machine_int(bits: u16, signed: bool) -> Self {
        Self::Int {
            bits: Some(bits),
            signed,
        }
    }

    pub fn from_shared(ty: &SharedType) -> Self {
        match ty {
            SharedType::Bool { .. } => Self::Bool,
            SharedType::Integer { bits, signed, .. } => Self::Int {
                bits: Some(*bits),
                signed: *signed,
            },
            SharedType::MathematicalInteger => Self::math_int(),
            SharedType::Pointer { .. } | SharedType::Reference { .. } => Self::Pointer,
            SharedType::Collection { element, .. } => Self::Array {
                elem: Box::new(Self::from_shared(element)),
            },
            SharedType::ByteSeq { .. } => Self::Array {
                elem: Box::new(Self::machine_int(8, false)),
            },
            SharedType::AsyncState { .. } => Self::machine_int(32, false),
            SharedType::Void { .. } | SharedType::Unit { .. } => Self::Opaque {
                tag: "unit".to_string(),
            },
            SharedType::Record { name, .. } => Self::Opaque {
                tag: format!("record:{name}"),
            },
            SharedType::Map { .. } => Self::Opaque {
                tag: "map".to_string(),
            },
            SharedType::Set { .. } => Self::Opaque {
                tag: "set".to_string(),
            },
            SharedType::Opaque { source_type } => Self::Opaque {
                tag: source_type.clone(),
            },
        }
    }

    pub fn is_int(&self) -> bool {
        matches!(self, Self::Int { .. })
    }

    pub fn is_bool(&self) -> bool {
        matches!(self, Self::Bool)
    }
}

/// Comparison operators in `VcExpr`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }

    pub const fn negate(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }
}

/// Arithmetic & bitwise binary operators in `VcExpr`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

impl ArithOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Mod => "%",
            Self::BitAnd => "&",
            Self::BitOr => "|",
            Self::BitXor => "^",
            Self::Shl => "<<",
            Self::Shr => ">>",
        }
    }

    pub fn parse(op: &str) -> Option<Self> {
        match op {
            "+" => Some(Self::Add),
            "-" => Some(Self::Sub),
            "*" => Some(Self::Mul),
            "/" => Some(Self::Div),
            "%" => Some(Self::Mod),
            "&" => Some(Self::BitAnd),
            "|" => Some(Self::BitOr),
            "^" => Some(Self::BitXor),
            "<<" => Some(Self::Shl),
            ">>" => Some(Self::Shr),
            _ => None,
        }
    }
}

/// Canonical symbolic expression used in verification conditions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VcExpr {
    BoolLit(bool),
    IntLit {
        value: i128,
        bits: Option<u16>,
        signed: bool,
    },
    NullLit,
    Var {
        name: String,
        ty: VcType,
    },
    Not(Box<VcExpr>),
    And(Vec<VcExpr>),
    Or(Vec<VcExpr>),
    Implies(Box<VcExpr>, Box<VcExpr>),
    Ite {
        cond: Box<VcExpr>,
        then_e: Box<VcExpr>,
        else_e: Box<VcExpr>,
        ty: VcType,
    },
    Cmp {
        op: CmpOp,
        lhs: Box<VcExpr>,
        rhs: Box<VcExpr>,
    },
    Arith {
        op: ArithOp,
        lhs: Box<VcExpr>,
        rhs: Box<VcExpr>,
        bits: Option<u16>,
        signed: bool,
        overflow: OverflowMode,
    },
    Neg {
        expr: Box<VcExpr>,
        bits: Option<u16>,
        signed: bool,
        overflow: OverflowMode,
    },
    BitNot {
        expr: Box<VcExpr>,
        bits: u16,
        signed: bool,
    },
    Cast {
        expr: Box<VcExpr>,
        target_bits: u16,
        target_signed: bool,
        rule: String,
    },
    Fits {
        expr: Box<VcExpr>,
        target_bits: u16,
        target_signed: bool,
    },
    BinaryFits {
        op: ArithOp,
        lhs: Box<VcExpr>,
        rhs: Box<VcExpr>,
        bits: u16,
        signed: bool,
    },
    Select {
        array: Box<VcExpr>,
        index: Box<VcExpr>,
        elem_ty: VcType,
    },
    Store {
        array: Box<VcExpr>,
        index: Box<VcExpr>,
        value: Box<VcExpr>,
    },
    ArrayLen {
        array: Box<VcExpr>,
    },
    Forall {
        var: String,
        lower: Box<VcExpr>,
        upper: Box<VcExpr>,
        inclusive: bool,
        body: Box<VcExpr>,
    },
    Exists {
        var: String,
        lower: Box<VcExpr>,
        upper: Box<VcExpr>,
        inclusive: bool,
        body: Box<VcExpr>,
    },
    UninterpretedCall {
        name: String,
        args: Vec<VcExpr>,
        ty: VcType,
    },
}

impl VcExpr {
    pub fn int_lit(value: i128) -> Self {
        Self::IntLit {
            value,
            bits: None,
            signed: true,
        }
    }

    pub fn machine_lit(value: i128, bits: u16, signed: bool) -> Self {
        Self::IntLit {
            value,
            bits: Some(bits),
            signed,
        }
    }

    pub fn var(name: impl Into<String>, ty: VcType) -> Self {
        Self::Var {
            name: name.into(),
            ty,
        }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn not(e: VcExpr) -> Self {
        Self::Not(Box::new(e))
    }

    pub fn and(items: Vec<VcExpr>) -> Self {
        match items.len() {
            0 => Self::BoolLit(true),
            1 => items.into_iter().next().unwrap(),
            _ => Self::And(items),
        }
    }

    pub fn or(items: Vec<VcExpr>) -> Self {
        match items.len() {
            0 => Self::BoolLit(false),
            1 => items.into_iter().next().unwrap(),
            _ => Self::Or(items),
        }
    }

    pub fn implies(a: VcExpr, b: VcExpr) -> Self {
        Self::Implies(Box::new(a), Box::new(b))
    }

    pub fn cmp(op: CmpOp, lhs: VcExpr, rhs: VcExpr) -> Self {
        Self::Cmp {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    pub fn add_math(lhs: VcExpr, rhs: VcExpr) -> Self {
        Self::Arith {
            op: ArithOp::Add,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            bits: None,
            signed: true,
            overflow: OverflowMode::NotApplicable,
        }
    }

    pub fn sub_math(lhs: VcExpr, rhs: VcExpr) -> Self {
        Self::Arith {
            op: ArithOp::Sub,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            bits: None,
            signed: true,
            overflow: OverflowMode::NotApplicable,
        }
    }

    pub fn ty(&self) -> VcType {
        match self {
            Self::BoolLit(_)
            | Self::Not(_)
            | Self::And(_)
            | Self::Or(_)
            | Self::Implies(_, _)
            | Self::Cmp { .. }
            | Self::Fits { .. }
            | Self::BinaryFits { .. }
            | Self::Forall { .. }
            | Self::Exists { .. } => VcType::Bool,
            Self::IntLit { bits, signed, .. } => VcType::Int {
                bits: *bits,
                signed: *signed,
            },
            Self::NullLit => VcType::Pointer,
            Self::Var { ty, .. }
            | Self::Ite { ty, .. }
            | Self::UninterpretedCall { ty, .. } => ty.clone(),
            Self::Arith { bits, signed, .. } | Self::Neg { bits, signed, .. } => VcType::Int {
                bits: *bits,
                signed: *signed,
            },
            Self::BitNot { bits, signed, .. } => VcType::Int {
                bits: Some(*bits),
                signed: *signed,
            },
            Self::Cast {
                target_bits,
                target_signed,
                ..
            } => VcType::Int {
                bits: Some(*target_bits),
                signed: *target_signed,
            },
            Self::Select { elem_ty, .. } => elem_ty.clone(),
            Self::Store { array, .. } => array.ty(),
            Self::ArrayLen { .. } => VcType::machine_int(64, false),
        }
    }

    /// Collect all free variable names (excluding quantifier-bound variables).
    pub fn collect_free_vars(&self, out: &mut BTreeMap<String, VcType>) {
        let mut bound = BTreeSet::new();
        self.collect_free_vars_inner(&mut bound, out);
    }

    fn collect_free_vars_inner(
        &self,
        bound: &mut BTreeSet<String>,
        out: &mut BTreeMap<String, VcType>,
    ) {
        match self {
            Self::BoolLit(_) | Self::IntLit { .. } | Self::NullLit => {}
            Self::Var { name, ty } => {
                if !bound.contains(name) {
                    out.entry(name.clone()).or_insert_with(|| ty.clone());
                }
            }
            Self::Not(e)
            | Self::Neg { expr: e, .. }
            | Self::BitNot { expr: e, .. }
            | Self::Cast { expr: e, .. }
            | Self::Fits { expr: e, .. }
            | Self::ArrayLen { array: e } => e.collect_free_vars_inner(bound, out),
            Self::And(items) | Self::Or(items) => {
                for item in items {
                    item.collect_free_vars_inner(bound, out);
                }
            }
            Self::Implies(a, b)
            | Self::Cmp { lhs: a, rhs: b, .. }
            | Self::Arith { lhs: a, rhs: b, .. }
            | Self::BinaryFits { lhs: a, rhs: b, .. }
            | Self::Select {
                array: a, index: b, ..
            } => {
                a.collect_free_vars_inner(bound, out);
                b.collect_free_vars_inner(bound, out);
            }
            Self::Ite {
                cond,
                then_e,
                else_e,
                ..
            } => {
                cond.collect_free_vars_inner(bound, out);
                then_e.collect_free_vars_inner(bound, out);
                else_e.collect_free_vars_inner(bound, out);
            }
            Self::Store {
                array,
                index,
                value,
            } => {
                array.collect_free_vars_inner(bound, out);
                index.collect_free_vars_inner(bound, out);
                value.collect_free_vars_inner(bound, out);
            }
            Self::Forall {
                var,
                lower,
                upper,
                body,
                ..
            }
            | Self::Exists {
                var,
                lower,
                upper,
                body,
                ..
            } => {
                lower.collect_free_vars_inner(bound, out);
                upper.collect_free_vars_inner(bound, out);
                let inserted = bound.insert(var.clone());
                body.collect_free_vars_inner(bound, out);
                if inserted {
                    bound.remove(var);
                }
            }
            Self::UninterpretedCall { args, .. } => {
                for a in args {
                    a.collect_free_vars_inner(bound, out);
                }
            }
        }
    }

    /// Capture-avoiding substitution of a single variable name.
    pub fn substitute(&self, target: &str, replacement: &VcExpr) -> VcExpr {
        match self {
            Self::BoolLit(_) | Self::IntLit { .. } | Self::NullLit => self.clone(),
            Self::Var { name, .. } => {
                if name == target {
                    replacement.clone()
                } else {
                    self.clone()
                }
            }
            Self::Not(e) => Self::Not(Box::new(e.substitute(target, replacement))),
            Self::And(items) => Self::And(
                items
                    .iter()
                    .map(|i| i.substitute(target, replacement))
                    .collect(),
            ),
            Self::Or(items) => Self::Or(
                items
                    .iter()
                    .map(|i| i.substitute(target, replacement))
                    .collect(),
            ),
            Self::Implies(a, b) => Self::Implies(
                Box::new(a.substitute(target, replacement)),
                Box::new(b.substitute(target, replacement)),
            ),
            Self::Ite {
                cond,
                then_e,
                else_e,
                ty,
            } => Self::Ite {
                cond: Box::new(cond.substitute(target, replacement)),
                then_e: Box::new(then_e.substitute(target, replacement)),
                else_e: Box::new(else_e.substitute(target, replacement)),
                ty: ty.clone(),
            },
            Self::Cmp { op, lhs, rhs } => Self::Cmp {
                op: *op,
                lhs: Box::new(lhs.substitute(target, replacement)),
                rhs: Box::new(rhs.substitute(target, replacement)),
            },
            Self::Arith {
                op,
                lhs,
                rhs,
                bits,
                signed,
                overflow,
            } => Self::Arith {
                op: *op,
                lhs: Box::new(lhs.substitute(target, replacement)),
                rhs: Box::new(rhs.substitute(target, replacement)),
                bits: *bits,
                signed: *signed,
                overflow: *overflow,
            },
            Self::Neg {
                expr,
                bits,
                signed,
                overflow,
            } => Self::Neg {
                expr: Box::new(expr.substitute(target, replacement)),
                bits: *bits,
                signed: *signed,
                overflow: *overflow,
            },
            Self::BitNot { expr, bits, signed } => Self::BitNot {
                expr: Box::new(expr.substitute(target, replacement)),
                bits: *bits,
                signed: *signed,
            },
            Self::Cast {
                expr,
                target_bits,
                target_signed,
                rule,
            } => Self::Cast {
                expr: Box::new(expr.substitute(target, replacement)),
                target_bits: *target_bits,
                target_signed: *target_signed,
                rule: rule.clone(),
            },
            Self::Fits {
                expr,
                target_bits,
                target_signed,
            } => Self::Fits {
                expr: Box::new(expr.substitute(target, replacement)),
                target_bits: *target_bits,
                target_signed: *target_signed,
            },
            Self::BinaryFits {
                op,
                lhs,
                rhs,
                bits,
                signed,
            } => Self::BinaryFits {
                op: *op,
                lhs: Box::new(lhs.substitute(target, replacement)),
                rhs: Box::new(rhs.substitute(target, replacement)),
                bits: *bits,
                signed: *signed,
            },
            Self::Select {
                array,
                index,
                elem_ty,
            } => Self::Select {
                array: Box::new(array.substitute(target, replacement)),
                index: Box::new(index.substitute(target, replacement)),
                elem_ty: elem_ty.clone(),
            },
            Self::Store {
                array,
                index,
                value,
            } => Self::Store {
                array: Box::new(array.substitute(target, replacement)),
                index: Box::new(index.substitute(target, replacement)),
                value: Box::new(value.substitute(target, replacement)),
            },
            Self::ArrayLen { array } => Self::ArrayLen {
                array: Box::new(array.substitute(target, replacement)),
            },
            Self::Forall {
                var,
                lower,
                upper,
                inclusive,
                body,
            } => Self::Forall {
                var: var.clone(),
                lower: Box::new(lower.substitute(target, replacement)),
                upper: Box::new(upper.substitute(target, replacement)),
                inclusive: *inclusive,
                body: if var == target {
                    body.clone()
                } else {
                    Box::new(body.substitute(target, replacement))
                },
            },
            Self::Exists {
                var,
                lower,
                upper,
                inclusive,
                body,
            } => Self::Exists {
                var: var.clone(),
                lower: Box::new(lower.substitute(target, replacement)),
                upper: Box::new(upper.substitute(target, replacement)),
                inclusive: *inclusive,
                body: if var == target {
                    body.clone()
                } else {
                    Box::new(body.substitute(target, replacement))
                },
            },
            Self::UninterpretedCall { name, args, ty } => Self::UninterpretedCall {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| a.substitute(target, replacement))
                    .collect(),
                ty: ty.clone(),
            },
        }
    }

    /// Bound the combined work of substituting finite quantifiers, including
    /// products of nested ranges and siblings flattened into one conjunction.
    /// A symbolic bound may become concrete when an outer variable is replaced.
    pub(crate) fn quantifier_budget_ok<'a>(
        expressions: impl IntoIterator<Item = &'a Self>,
    ) -> bool {
        let mut remaining = 4096;
        expressions
            .into_iter()
            .all(|e| e.charge_quantifiers(0, &mut remaining))
    }

    fn charge_quantifiers(&self, copies: usize, remaining: &mut usize) -> bool {
        let Some(left) = remaining.checked_sub(copies) else {
            return false;
        };
        *remaining = left;
        match self {
            Self::BoolLit(_) | Self::IntLit { .. } | Self::NullLit | Self::Var { .. } => true,
            Self::Not(e)
            | Self::Neg { expr: e, .. }
            | Self::BitNot { expr: e, .. }
            | Self::Cast { expr: e, .. }
            | Self::Fits { expr: e, .. }
            | Self::ArrayLen { array: e } => e.charge_quantifiers(copies, remaining),
            Self::And(items) | Self::Or(items) | Self::UninterpretedCall { args: items, .. } => {
                items
                    .iter()
                    .all(|e| e.charge_quantifiers(copies, remaining))
            }
            Self::Implies(a, b)
            | Self::Cmp { lhs: a, rhs: b, .. }
            | Self::Arith { lhs: a, rhs: b, .. }
            | Self::BinaryFits { lhs: a, rhs: b, .. }
            | Self::Select {
                array: a, index: b, ..
            } => a.charge_quantifiers(copies, remaining) && b.charge_quantifiers(copies, remaining),
            Self::Ite {
                cond: a,
                then_e: b,
                else_e: c,
                ..
            }
            | Self::Store {
                array: a,
                index: b,
                value: c,
            } => {
                a.charge_quantifiers(copies, remaining)
                    && b.charge_quantifiers(copies, remaining)
                    && c.charge_quantifiers(copies, remaining)
            }
            Self::Forall {
                lower,
                upper,
                inclusive,
                body,
                ..
            }
            | Self::Exists {
                lower,
                upper,
                inclusive,
                body,
                ..
            } => {
                // The simplifier substitutes at most 65 values. A larger range
                // stays symbolic and can still be instantiated by the solver.
                let count = match (lower.as_int_lit(), upper.as_int_lit()) {
                    (Some(lo), Some(hi)) => hi
                        .saturating_sub(lo)
                        .saturating_add(i128::from(*inclusive))
                        .clamp(1, 65) as usize,
                    _ => 65,
                };
                lower.charge_quantifiers(copies, remaining)
                    && upper.charge_quantifiers(copies, remaining)
                    && body.charge_quantifiers(copies.max(1) * count, remaining)
            }
        }
    }

    /// Sound algebraic, boolean, constant-folding, and read-over-write simplification.
    pub fn simplify(&self) -> VcExpr {
        if !Self::quantifier_budget_ok([self]) {
            // Preserve the original proposition. Callers must reject it before
            // solving instead of substituting a weaker formula.
            return self.clone();
        }
        self.simplify_inner()
    }

    fn simplify_inner(&self) -> VcExpr {
        match self {
            Self::BoolLit(_) | Self::IntLit { .. } | Self::NullLit | Self::Var { .. } => {
                self.clone()
            }
            Self::Not(inner) => {
                let s = inner.simplify_inner();
                match s {
                    Self::BoolLit(b) => Self::BoolLit(!b),
                    Self::Not(x) => *x,
                    Self::Cmp { op, lhs, rhs } => Self::Cmp {
                        op: op.negate(),
                        lhs,
                        rhs,
                    },
                    other => Self::Not(Box::new(other)),
                }
            }
            Self::And(items) => {
                let mut flat = Vec::new();
                for item in items {
                    let s = item.simplify_inner();
                    match s {
                        Self::BoolLit(false) => return Self::BoolLit(false),
                        Self::BoolLit(true) => continue,
                        Self::And(sub) => flat.extend(sub),
                        other => {
                            if !flat.contains(&other) {
                                flat.push(other);
                            }
                        }
                    }
                }
                Self::and(flat)
            }
            Self::Or(items) => {
                let mut flat = Vec::new();
                for item in items {
                    let s = item.simplify_inner();
                    match s {
                        Self::BoolLit(true) => return Self::BoolLit(true),
                        Self::BoolLit(false) => continue,
                        Self::Or(sub) => flat.extend(sub),
                        other => {
                            if !flat.contains(&other) {
                                flat.push(other);
                            }
                        }
                    }
                }
                Self::or(flat)
            }
            Self::Implies(a, b) => {
                let sa = a.simplify_inner();
                let sb = b.simplify_inner();
                match (&sa, &sb) {
                    (Self::BoolLit(false), _) | (_, Self::BoolLit(true)) => Self::BoolLit(true),
                    (Self::BoolLit(true), _) => sb,
                    (_, Self::BoolLit(false)) => Self::not(sa).simplify_inner(),
                    _ if sa == sb => Self::BoolLit(true),
                    _ => Self::Implies(Box::new(sa), Box::new(sb)),
                }
            }
            Self::Ite {
                cond,
                then_e,
                else_e,
                ty,
            } => {
                let sc = cond.simplify_inner();
                let st = then_e.simplify_inner();
                let se = else_e.simplify_inner();
                match sc {
                    Self::BoolLit(true) => st,
                    Self::BoolLit(false) => se,
                    _ if st == se => st,
                    _ => Self::Ite {
                        cond: Box::new(sc),
                        then_e: Box::new(st),
                        else_e: Box::new(se),
                        ty: ty.clone(),
                    },
                }
            }
            Self::Cmp { op, lhs, rhs } => {
                let l = lhs.simplify_inner();
                let r = rhs.simplify_inner();
                if l == r {
                    return Self::BoolLit(matches!(op, CmpOp::Eq | CmpOp::Le | CmpOp::Ge));
                }
                if let (Some(lv), Some(rv)) = (l.as_int_lit(), r.as_int_lit()) {
                    let res = match op {
                        CmpOp::Eq => lv == rv,
                        CmpOp::Ne => lv != rv,
                        CmpOp::Lt => lv < rv,
                        CmpOp::Le => lv <= rv,
                        CmpOp::Gt => lv > rv,
                        CmpOp::Ge => lv >= rv,
                    };
                    return Self::BoolLit(res);
                }
                if let (Self::BoolLit(lv), Self::BoolLit(rv)) = (&l, &r) {
                    let res = match op {
                        CmpOp::Eq => lv == rv,
                        CmpOp::Ne => lv != rv,
                        CmpOp::Lt => !lv && *rv,
                        CmpOp::Le => !lv || *rv,
                        CmpOp::Gt => *lv && !rv,
                        CmpOp::Ge => *lv || !rv,
                    };
                    return Self::BoolLit(res);
                }
                if matches!(op, CmpOp::Eq) {
                    if let (Self::BoolLit(true), other) | (other, Self::BoolLit(true)) = (&l, &r) {
                        return other.clone();
                    }
                    if let (Self::BoolLit(false), other) | (other, Self::BoolLit(false)) = (&l, &r)
                    {
                        return Self::not(other.clone()).simplify_inner();
                    }
                }
                if matches!(op, CmpOp::Ne) {
                    if let (Self::BoolLit(false), other) | (other, Self::BoolLit(false)) = (&l, &r)
                    {
                        return other.clone();
                    }
                    if let (Self::BoolLit(true), other) | (other, Self::BoolLit(true)) = (&l, &r) {
                        return Self::not(other.clone()).simplify_inner();
                    }
                }
                Self::Cmp {
                    op: *op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                }
            }
            Self::Arith {
                op,
                lhs,
                rhs,
                bits,
                signed,
                overflow,
            } => {
                let l = lhs.simplify_inner();
                let r = rhs.simplify_inner();
                if let (Some(lv), Some(rv)) = (l.as_int_lit(), r.as_int_lit()) {
                    if let Some(res) = eval_arith_op(*op, lv, rv, *bits, *signed, *overflow) {
                        return Self::IntLit {
                            value: res,
                            bits: *bits,
                            signed: *signed,
                        };
                    }
                }
                match (*op, l.as_int_lit(), r.as_int_lit()) {
                    (ArithOp::Add, _, Some(0)) if bits.is_none() || *overflow != OverflowMode::Modulo2Bits => return l,
                    (ArithOp::Add, Some(0), _) if bits.is_none() || *overflow != OverflowMode::Modulo2Bits => return r,
                    (ArithOp::Sub, _, Some(0)) if bits.is_none() || *overflow != OverflowMode::Modulo2Bits => return l,
                    (ArithOp::Sub, _, _) if l == r => {
                        return Self::IntLit {
                            value: 0,
                            bits: *bits,
                            signed: *signed,
                        }
                    }
                    (ArithOp::Mul, _, Some(1)) if bits.is_none() => return l,
                    (ArithOp::Mul, Some(1), _) if bits.is_none() => return r,
                    (ArithOp::Mul, _, Some(0)) | (ArithOp::Mul, Some(0), _) => {
                        return Self::IntLit {
                            value: 0,
                            bits: *bits,
                            signed: *signed,
                        }
                    }
                    (ArithOp::Div, _, Some(1)) => return l,
                    _ => {}
                }
                Self::Arith {
                    op: *op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    bits: *bits,
                    signed: *signed,
                    overflow: *overflow,
                }
            }
            Self::Neg {
                expr,
                bits,
                signed,
                overflow,
            } => {
                let s = expr.simplify_inner();
                if let Some(v) = s.as_int_lit() {
                    if let Some(neg) = eval_neg(v, *bits, *signed, *overflow) {
                        return Self::IntLit {
                            value: neg,
                            bits: *bits,
                            signed: *signed,
                        };
                    }
                }
                if bits.is_none() {
                    if let Self::Neg { expr: inner, .. } = s {
                        return *inner;
                    }
                }
                Self::Neg {
                    expr: Box::new(s),
                    bits: *bits,
                    signed: *signed,
                    overflow: *overflow,
                }
            }
            Self::BitNot { expr, bits, signed } => {
                let s = expr.simplify_inner();
                if let Some(v) = s.as_int_lit() {
                    let res = wrap_bits(!v, *bits, *signed);
                    return Self::IntLit {
                        value: res,
                        bits: Some(*bits),
                        signed: *signed,
                    };
                }
                Self::BitNot {
                    expr: Box::new(s),
                    bits: *bits,
                    signed: *signed,
                }
            }
            Self::Cast {
                expr,
                target_bits,
                target_signed,
                rule,
            } => {
                let s = expr.simplify_inner();
                if rule == "nonzero" {
                    if let Some(v) = s.as_int_lit() {
                        return Self::BoolLit(v != 0);
                    }
                }
                if let Some(v) = s.as_int_lit() {
                    let wrapped = wrap_bits(v, *target_bits, *target_signed);
                    return Self::IntLit {
                        value: wrapped,
                        bits: Some(*target_bits),
                        signed: *target_signed,
                    };
                }
                if let VcType::Int {
                    bits: Some(src_bits),
                    signed: src_signed,
                } = s.ty()
                {
                    if src_bits == *target_bits && src_signed == *target_signed {
                        return s;
                    }
                }
                Self::Cast {
                    expr: Box::new(s),
                    target_bits: *target_bits,
                    target_signed: *target_signed,
                    rule: rule.clone(),
                }
            }
            Self::Fits {
                expr,
                target_bits,
                target_signed,
            } => {
                let s = expr.simplify_inner();
                if let Some(v) = s.as_int_lit() {
                    return Self::BoolLit(in_int_bounds(v, *target_bits, *target_signed));
                }
                Self::Fits {
                    expr: Box::new(s),
                    target_bits: *target_bits,
                    target_signed: *target_signed,
                }
            }
            Self::BinaryFits {
                op,
                lhs,
                rhs,
                bits,
                signed,
            } => {
                let l = lhs.simplify_inner();
                let r = rhs.simplify_inner();
                if let (Some(lv), Some(rv)) = (l.as_int_lit(), r.as_int_lit()) {
                    if let Some(ok) = eval_binary_fits(*op, lv, rv, *bits, *signed) {
                        return Self::BoolLit(ok);
                    }
                }
                Self::BinaryFits {
                    op: *op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    bits: *bits,
                    signed: *signed,
                }
            }
            Self::Select {
                array,
                index,
                elem_ty,
            } => {
                let a = array.simplify_inner();
                let idx = index.simplify_inner();
                if let Self::Store {
                    array: prev,
                    index: store_idx,
                    value,
                } = a
                {
                    if *store_idx == idx {
                        return *value;
                    }
                    if let (Some(si), Some(qi)) = (store_idx.as_int_lit(), idx.as_int_lit()) {
                        if si != qi {
                            return Self::Select {
                                array: prev,
                                index: Box::new(idx),
                                elem_ty: elem_ty.clone(),
                            }
                            .simplify_inner();
                        }
                    }
                    return Self::Select {
                        array: Box::new(Self::Store {
                            array: prev,
                            index: store_idx,
                            value,
                        }),
                        index: Box::new(idx),
                        elem_ty: elem_ty.clone(),
                    };
                }
                Self::Select {
                    array: Box::new(a),
                    index: Box::new(idx),
                    elem_ty: elem_ty.clone(),
                }
            }
            Self::Store {
                array,
                index,
                value,
            } => Self::Store {
                array: Box::new(array.simplify_inner()),
                index: Box::new(index.simplify_inner()),
                value: Box::new(value.simplify_inner()),
            },
            Self::ArrayLen { array } => Self::ArrayLen {
                array: Box::new(array.simplify_inner()),
            },
            Self::Forall {
                var,
                lower,
                upper,
                inclusive,
                body,
            } => {
                let lo = lower.simplify_inner();
                let hi = upper.simplify_inner();
                let b = body.simplify_inner();
                if let (Some(lv), Some(hv)) = (lo.as_int_lit(), hi.as_int_lit()) {
                    let end = if *inclusive { hv } else { hv.saturating_sub(1) };
                    if end < lv {
                        return Self::BoolLit(true);
                    }
                    if end.saturating_sub(lv) <= 64 {
                        let mut conj = Vec::new();
                        let mut cur = lv;
                        while cur <= end {
                            conj.push(b.substitute(var, &Self::int_lit(cur)).simplify_inner());
                            if cur == end {
                                break;
                            }
                            cur += 1;
                        }
                        return Self::and(conj).simplify_inner();
                    }
                }
                Self::Forall {
                    var: var.clone(),
                    lower: Box::new(lo),
                    upper: Box::new(hi),
                    inclusive: *inclusive,
                    body: Box::new(b),
                }
            }
            Self::Exists {
                var,
                lower,
                upper,
                inclusive,
                body,
            } => {
                let lo = lower.simplify_inner();
                let hi = upper.simplify_inner();
                let b = body.simplify_inner();
                if let (Some(lv), Some(hv)) = (lo.as_int_lit(), hi.as_int_lit()) {
                    let end = if *inclusive { hv } else { hv.saturating_sub(1) };
                    if end < lv {
                        return Self::BoolLit(false);
                    }
                    if end.saturating_sub(lv) <= 64 {
                        let mut disj = Vec::new();
                        let mut cur = lv;
                        while cur <= end {
                            disj.push(b.substitute(var, &Self::int_lit(cur)).simplify_inner());
                            if cur == end {
                                break;
                            }
                            cur += 1;
                        }
                        return Self::or(disj).simplify_inner();
                    }
                }
                Self::Exists {
                    var: var.clone(),
                    lower: Box::new(lo),
                    upper: Box::new(hi),
                    inclusive: *inclusive,
                    body: Box::new(b),
                }
            }
            Self::UninterpretedCall { name, args, ty } => Self::UninterpretedCall {
                name: name.clone(),
                args: args.iter().map(Self::simplify_inner).collect(),
                ty: ty.clone(),
            },
        }
    }

    pub fn as_int_lit(&self) -> Option<i128> {
        match self {
            Self::IntLit { value, .. } => Some(*value),
            Self::NullLit => Some(0),
            _ => None,
        }
    }
}

impl fmt::Display for VcExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BoolLit(b) => write!(f, "{b}"),
            Self::IntLit { value, .. } => write!(f, "{value}"),
            Self::NullLit => f.write_str("nullptr"),
            Self::Var { name, .. } => f.write_str(name),
            Self::Not(e) => write!(f, "!({e})"),
            Self::And(items) => {
                let s: Vec<String> = items.iter().map(|i| format!("({i})")).collect();
                f.write_str(&s.join(" && "))
            }
            Self::Or(items) => {
                let s: Vec<String> = items.iter().map(|i| format!("({i})")).collect();
                f.write_str(&s.join(" || "))
            }
            Self::Implies(a, b) => write!(f, "({a}) ==> ({b})"),
            Self::Ite {
                cond,
                then_e,
                else_e,
                ..
            } => write!(f, "({cond} ? {then_e} : {else_e})"),
            Self::Cmp { op, lhs, rhs } => write!(f, "({lhs} {} {rhs})", op.as_str()),
            Self::Arith { op, lhs, rhs, .. } => write!(f, "({lhs} {} {rhs})", op.as_str()),
            Self::Neg { expr, .. } => write!(f, "(-{expr})"),
            Self::BitNot { expr, .. } => write!(f, "(~{expr})"),
            Self::Cast {
                expr,
                target_bits,
                target_signed,
                ..
            } => write!(
                f,
                "cast<{}{target_bits}>({expr})",
                if *target_signed { "i" } else { "u" }
            ),
            Self::Fits {
                expr,
                target_bits,
                target_signed,
            } => write!(
                f,
                "fits<{}{target_bits}>({expr})",
                if *target_signed { "i" } else { "u" }
            ),
            Self::BinaryFits {
                op,
                lhs,
                rhs,
                bits,
                signed,
            } => write!(
                f,
                "binary_fits<{}{bits}>({lhs} {} {rhs})",
                if *signed { "i" } else { "u" },
                op.as_str()
            ),
            Self::Select { array, index, .. } => write!(f, "{array}[{index}]"),
            Self::Store {
                array,
                index,
                value,
            } => write!(f, "store({array}, {index}, {value})"),
            Self::ArrayLen { array } => write!(f, "len({array})"),
            Self::Forall {
                var,
                lower,
                upper,
                inclusive,
                body,
            } => write!(
                f,
                "(forall {var} in {lower}{}{upper}: {body})",
                if *inclusive { "..=" } else { ".." }
            ),
            Self::Exists {
                var,
                lower,
                upper,
                inclusive,
                body,
            } => write!(
                f,
                "(exists {var} in {lower}{}{upper}: {body})",
                if *inclusive { "..=" } else { ".." }
            ),
            Self::UninterpretedCall { name, args, .. } => {
                let s: Vec<String> = args.iter().map(ToString::to_string).collect();
                write!(f, "{name}({})", s.join(", "))
            }
        }
    }
}

/// Exact signed/unsigned inclusive integer bounds `(min, max)` representable in `i128`.
pub fn int_bounds(bits: u16, signed: bool) -> (i128, i128) {
    if signed {
        match bits {
            1..=127 => {
                let half = 1i128 << (bits - 1);
                (-half, half - 1)
            }
            _ => (i128::MIN, i128::MAX),
        }
    } else {
        match bits {
            1..=126 => (0, (1i128 << bits) - 1),
            // 127/128-bit unsigned max exceeds i128::MAX; clamp upper to i128::MAX
            // (and never claim overflow/unsat solely from this cap).
            _ => (0, i128::MAX),
        }
    }
}

/// Check whether `val` lies inside the exact fixed-width integer range.
pub fn in_int_bounds(val: i128, bits: u16, signed: bool) -> bool {
    let (lo, hi) = int_bounds(bits, signed);
    val >= lo && val <= hi
}

/// Exact two's-complement / modular bitvector wrapping to `bits` width.
pub fn wrap_bits(val: i128, bits: u16, signed: bool) -> i128 {
    if bits == 0 {
        return 0;
    }
    if bits >= 128 {
        return if signed { val } else { val.max(0) };
    }
    let mask = (1u128 << bits) - 1;
    let raw = (val as u128) & mask;
    if signed {
        let sign_bit = 1u128 << (bits - 1);
        if (raw & sign_bit) != 0 {
            let signed_ext = raw | !mask;
            signed_ext as i128
        } else {
            raw as i128
        }
    } else {
        raw as i128
    }
}

/// Exact check of `BinaryFits(op, lhs, rhs, bits, signed)`.
pub fn eval_binary_fits(
    op: ArithOp,
    lhs: i128,
    rhs: i128,
    bits: u16,
    signed: bool,
) -> Option<bool> {
    let (lo, hi) = int_bounds(bits, signed);
    match op {
        ArithOp::Add => Some(lhs.checked_add(rhs).is_some_and(|v| v >= lo && v <= hi)),
        ArithOp::Sub => Some(lhs.checked_sub(rhs).is_some_and(|v| v >= lo && v <= hi)),
        ArithOp::Mul => Some(lhs.checked_mul(rhs).is_some_and(|v| v >= lo && v <= hi)),
        ArithOp::Div | ArithOp::Mod => {
            if rhs == 0 {
                return Some(false);
            }
            if signed && lhs == lo && rhs == -1 {
                return Some(false);
            }
            Some(true)
        }
        ArithOp::Shl => {
            if rhs < 0 || rhs >= i128::from(bits) {
                return Some(false);
            }
            if signed && lhs < 0 {
                return Some(false);
            }
            let shift = rhs as u32;
            let shifted = lhs.checked_shl(shift)?;
            Some(shifted >= lo && shifted <= hi)
        }
        ArithOp::Shr => Some(rhs >= 0 && rhs < i128::from(bits)),
        ArithOp::BitAnd | ArithOp::BitOr | ArithOp::BitXor => Some(true),
    }
}

/// Exact concrete evaluation of a unary negation.
pub fn eval_neg(val: i128, bits: Option<u16>, signed: bool, overflow: OverflowMode) -> Option<i128> {
    match bits {
        None => val.checked_neg(),
        Some(b) => match overflow {
            OverflowMode::Modulo2Bits => Some(wrap_bits(val.wrapping_neg(), b, signed)),
            _ => {
                let res = val.checked_neg()?;
                if in_int_bounds(res, b, signed) {
                    Some(res)
                } else {
                    None
                }
            }
        },
    }
}

/// Exact concrete evaluation of an arithmetic/bitwise binary operator.
pub fn eval_arith_op(
    op: ArithOp,
    lhs: i128,
    rhs: i128,
    bits: Option<u16>,
    signed: bool,
    overflow: OverflowMode,
) -> Option<i128> {
    let apply_width = |val: i128| -> Option<i128> {
        match bits {
            None => Some(val),
            Some(b) => match overflow {
                OverflowMode::Modulo2Bits | OverflowMode::MaskedShift => {
                    Some(wrap_bits(val, b, signed))
                }
                _ => {
                    if in_int_bounds(val, b, signed) {
                        Some(val)
                    } else {
                        Some(wrap_bits(val, b, signed))
                    }
                }
            },
        }
    };

    match op {
        ArithOp::Add => match (bits, overflow) {
            (Some(b), OverflowMode::Modulo2Bits) => Some(wrap_bits(lhs.wrapping_add(rhs), b, signed)),
            _ => lhs.checked_add(rhs).and_then(apply_width),
        },
        ArithOp::Sub => match (bits, overflow) {
            (Some(b), OverflowMode::Modulo2Bits) => Some(wrap_bits(lhs.wrapping_sub(rhs), b, signed)),
            _ => lhs.checked_sub(rhs).and_then(apply_width),
        },
        ArithOp::Mul => match (bits, overflow) {
            (Some(b), OverflowMode::Modulo2Bits) => Some(wrap_bits(lhs.wrapping_mul(rhs), b, signed)),
            _ => lhs.checked_mul(rhs).and_then(apply_width),
        },
        ArithOp::Div => {
            if rhs == 0 {
                return None;
            }
            if let Some(b) = bits {
                let (lo, _) = int_bounds(b, signed);
                if signed && lhs == lo && rhs == -1 {
                    return None;
                }
            }
            lhs.checked_div(rhs).and_then(apply_width)
        }
        ArithOp::Mod => {
            if rhs == 0 {
                return None;
            }
            if let Some(b) = bits {
                let (lo, _) = int_bounds(b, signed);
                if signed && lhs == lo && rhs == -1 {
                    return None;
                }
            }
            lhs.checked_rem(rhs).and_then(apply_width)
        }
        ArithOp::BitAnd => {
            let b = bits.unwrap_or(64);
            let mask = if b >= 128 { u128::MAX } else { (1u128 << b) - 1 };
            let raw = ((lhs as u128) & mask) & ((rhs as u128) & mask);
            Some(wrap_bits(raw as i128, b, signed))
        }
        ArithOp::BitOr => {
            let b = bits.unwrap_or(64);
            let mask = if b >= 128 { u128::MAX } else { (1u128 << b) - 1 };
            let raw = ((lhs as u128) & mask) | ((rhs as u128) & mask);
            Some(wrap_bits(raw as i128, b, signed))
        }
        ArithOp::BitXor => {
            let b = bits.unwrap_or(64);
            let mask = if b >= 128 { u128::MAX } else { (1u128 << b) - 1 };
            let raw = ((lhs as u128) & mask) ^ ((rhs as u128) & mask);
            Some(wrap_bits(raw as i128, b, signed))
        }
        ArithOp::Shl => {
            let b = bits.unwrap_or(64);
            if rhs < 0 {
                return None;
            }
            let shift = if overflow == OverflowMode::MaskedShift {
                (rhs as u32) % u32::from(b)
            } else {
                if rhs >= i128::from(b) {
                    return None;
                }
                rhs as u32
            };
            let shifted = (lhs as u128).wrapping_shl(shift);
            Some(wrap_bits(shifted as i128, b, signed))
        }
        ArithOp::Shr => {
            let b = bits.unwrap_or(64);
            if rhs < 0 {
                return None;
            }
            let shift = if overflow == OverflowMode::MaskedShift {
                (rhs as u32) % u32::from(b)
            } else {
                if rhs >= i128::from(b) {
                    return None;
                }
                rhs as u32
            };
            if signed {
                let s = wrap_bits(lhs, b, true);
                Some(s >> shift)
            } else {
                let mask = if b >= 128 { u128::MAX } else { (1u128 << b) - 1 };
                let u = (lhs as u128) & mask;
                Some((u >> shift) as i128)
            }
        }
    }
}

/// Concrete runtime value produced in counterexample models.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum ConcreteValue {
    Int { value: String },
    Bool { value: bool },
    Null,
    Ptr { addr: u64 },
    Array {
        entries: BTreeMap<String, ConcreteValue>,
        default: Box<ConcreteValue>,
    },
}

impl ConcreteValue {
    pub fn int(v: i128) -> Self {
        Self::Int {
            value: v.to_string(),
        }
    }

    pub fn as_int(&self) -> Option<i128> {
        match self {
            Self::Int { value } => value.parse::<i128>().ok(),
            Self::Null => Some(0),
            Self::Ptr { addr } => Some(i128::from(*addr)),
            Self::Bool { value } => Some(i128::from(*value)),
            Self::Array { .. } => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool { value } => Some(*value),
            Self::Int { value } => value.parse::<i128>().ok().map(|v| v != 0),
            Self::Null => Some(false),
            Self::Ptr { addr } => Some(*addr != 0),
            Self::Array { .. } => None,
        }
    }
}

impl fmt::Display for ConcreteValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int { value } => f.write_str(value),
            Self::Bool { value } => write!(f, "{value}"),
            Self::Null => f.write_str("nullptr"),
            Self::Ptr { addr } => write!(f, "0x{addr:x}"),
            Self::Array { entries, default } => {
                let parts: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| format!("{k} => {v}"))
                    .collect();
                write!(f, "[{}, _ => {default}]", parts.join(", "))
            }
        }
    }
}

/// Concrete assignment mapping symbolic variables to runtime values.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ConcreteModel {
    pub values: BTreeMap<String, ConcreteValue>,
    pub array_lens: BTreeMap<String, i128>,
}

impl ConcreteModel {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn set_int(&mut self, name: impl Into<String>, val: i128) {
        self.values.insert(name.into(), ConcreteValue::int(val));
    }

    pub fn set_bool(&mut self, name: impl Into<String>, val: bool) {
        self.values
            .insert(name.into(), ConcreteValue::Bool { value: val });
    }

    pub fn set_ptr(&mut self, name: impl Into<String>, addr: u64) {
        if addr == 0 {
            self.values.insert(name.into(), ConcreteValue::Null);
        } else {
            self.values
                .insert(name.into(), ConcreteValue::Ptr { addr });
        }
    }
}

/// Exact concrete evaluation of a `VcExpr` under a `ConcreteModel`.
/// Returns `None` if an expression is undefined (e.g. div-by-zero, unbound variable,
/// or uninterpreted call).
pub fn eval_expr(expr: &VcExpr, model: &ConcreteModel) -> Option<ConcreteValue> {
    match expr {
        VcExpr::BoolLit(b) => Some(ConcreteValue::Bool { value: *b }),
        VcExpr::IntLit { value, .. } => Some(ConcreteValue::int(*value)),
        VcExpr::NullLit => Some(ConcreteValue::Null),
        VcExpr::Var { name, .. } => model.values.get(name).cloned(),
        VcExpr::Not(e) => Some(ConcreteValue::Bool {
            value: !eval_expr(e, model)?.as_bool()?,
        }),
        VcExpr::And(items) => {
            for item in items {
                if !eval_expr(item, model)?.as_bool()? {
                    return Some(ConcreteValue::Bool { value: false });
                }
            }
            Some(ConcreteValue::Bool { value: true })
        }
        VcExpr::Or(items) => {
            for item in items {
                if eval_expr(item, model)?.as_bool()? {
                    return Some(ConcreteValue::Bool { value: true });
                }
            }
            Some(ConcreteValue::Bool { value: false })
        }
        VcExpr::Implies(a, b) => {
            let av = eval_expr(a, model)?.as_bool()?;
            if !av {
                return Some(ConcreteValue::Bool { value: true });
            }
            Some(ConcreteValue::Bool {
                value: eval_expr(b, model)?.as_bool()?,
            })
        }
        VcExpr::Ite {
            cond,
            then_e,
            else_e,
            ..
        } => {
            if eval_expr(cond, model)?.as_bool()? {
                eval_expr(then_e, model)
            } else {
                eval_expr(else_e, model)
            }
        }
        VcExpr::Cmp { op, lhs, rhs } => {
            let lv = eval_expr(lhs, model)?;
            let rv = eval_expr(rhs, model)?;
            if let (ConcreteValue::Bool { value: lb }, ConcreteValue::Bool { value: rb }) =
                (&lv, &rv)
            {
                let res = match op {
                    CmpOp::Eq => lb == rb,
                    CmpOp::Ne => lb != rb,
                    CmpOp::Lt => !lb && *rb,
                    CmpOp::Le => !lb || *rb,
                    CmpOp::Gt => *lb && !rb,
                    CmpOp::Ge => *lb || !rb,
                };
                return Some(ConcreteValue::Bool { value: res });
            }
            let li = lv.as_int()?;
            let ri = rv.as_int()?;
            let res = match op {
                CmpOp::Eq => li == ri,
                CmpOp::Ne => li != ri,
                CmpOp::Lt => li < ri,
                CmpOp::Le => li <= ri,
                CmpOp::Gt => li > ri,
                CmpOp::Ge => li >= ri,
            };
            Some(ConcreteValue::Bool { value: res })
        }
        VcExpr::Arith {
            op,
            lhs,
            rhs,
            bits,
            signed,
            overflow,
        } => {
            let li = eval_expr(lhs, model)?.as_int()?;
            let ri = eval_expr(rhs, model)?.as_int()?;
            let res = eval_arith_op(*op, li, ri, *bits, *signed, *overflow)?;
            Some(ConcreteValue::int(res))
        }
        VcExpr::Neg {
            expr,
            bits,
            signed,
            overflow,
        } => {
            let v = eval_expr(expr, model)?.as_int()?;
            let res = eval_neg(v, *bits, *signed, *overflow)?;
            Some(ConcreteValue::int(res))
        }
        VcExpr::BitNot { expr, bits, signed } => {
            let v = eval_expr(expr, model)?.as_int()?;
            Some(ConcreteValue::int(wrap_bits(!v, *bits, *signed)))
        }
        VcExpr::Cast {
            expr,
            target_bits,
            target_signed,
            rule,
        } => {
            let v = eval_expr(expr, model)?;
            if rule == "nonzero" {
                return Some(ConcreteValue::Bool {
                    value: v.as_bool()?,
                });
            }
            let i = v.as_int()?;
            Some(ConcreteValue::int(wrap_bits(
                i,
                *target_bits,
                *target_signed,
            )))
        }
        VcExpr::Fits {
            expr,
            target_bits,
            target_signed,
        } => {
            let v = eval_expr(expr, model)?.as_int()?;
            Some(ConcreteValue::Bool {
                value: in_int_bounds(v, *target_bits, *target_signed),
            })
        }
        VcExpr::BinaryFits {
            op,
            lhs,
            rhs,
            bits,
            signed,
        } => {
            let li = eval_expr(lhs, model)?.as_int()?;
            let ri = eval_expr(rhs, model)?.as_int()?;
            Some(ConcreteValue::Bool {
                value: eval_binary_fits(*op, li, ri, *bits, *signed)?,
            })
        }
        VcExpr::Select { array, index, .. } => {
            let arr = eval_expr(array, model)?;
            let idx = eval_expr(index, model)?.as_int()?;
            match arr {
                ConcreteValue::Array { entries, default } => {
                    Some(entries.get(&idx.to_string()).cloned().unwrap_or(*default))
                }
                _ => None,
            }
        }
        VcExpr::Store {
            array,
            index,
            value,
        } => {
            let arr = eval_expr(array, model)?;
            let idx = eval_expr(index, model)?.as_int()?;
            let val = eval_expr(value, model)?;
            match arr {
                ConcreteValue::Array {
                    mut entries,
                    default,
                } => {
                    entries.insert(idx.to_string(), val);
                    Some(ConcreteValue::Array { entries, default })
                }
                _ => None,
            }
        }
        VcExpr::ArrayLen { array } => {
            if let VcExpr::Var { name, .. } = array.as_ref() {
                if let Some(&len) = model.array_lens.get(name) {
                    return Some(ConcreteValue::int(len));
                }
                let len_key = format!("len::{name}");
                if let Some(v) = model.values.get(&len_key) {
                    return Some(v.clone());
                }
            }
            None
        }
        VcExpr::Forall {
            var,
            lower,
            upper,
            inclusive,
            body,
        } => {
            let lo = eval_expr(lower, model)?.as_int()?;
            let hi = eval_expr(upper, model)?.as_int()?;
            let end = if *inclusive { hi } else { hi.checked_sub(1)? };
            if end < lo {
                return Some(ConcreteValue::Bool { value: true });
            }
            if end.saturating_sub(lo) > 4096 {
                return None;
            }
            let mut local = model.clone();
            let mut cur = lo;
            while cur <= end {
                local.set_int(var.clone(), cur);
                if !eval_expr(body, &local)?.as_bool()? {
                    return Some(ConcreteValue::Bool { value: false });
                }
                if cur == end {
                    break;
                }
                cur += 1;
            }
            Some(ConcreteValue::Bool { value: true })
        }
        VcExpr::Exists {
            var,
            lower,
            upper,
            inclusive,
            body,
        } => {
            let lo = eval_expr(lower, model)?.as_int()?;
            let hi = eval_expr(upper, model)?.as_int()?;
            let end = if *inclusive { hi } else { hi.checked_sub(1)? };
            if end < lo {
                return Some(ConcreteValue::Bool { value: false });
            }
            if end.saturating_sub(lo) > 4096 {
                return None;
            }
            let mut local = model.clone();
            let mut cur = lo;
            while cur <= end {
                local.set_int(var.clone(), cur);
                if eval_expr(body, &local)?.as_bool()? {
                    return Some(ConcreteValue::Bool { value: true });
                }
                if cur == end {
                    break;
                }
                cur += 1;
            }
            Some(ConcreteValue::Bool { value: false })
        }
        VcExpr::UninterpretedCall { .. } => None,
    }
}

/// Exact outcome of concretely evaluating a `VerificationCondition` under a model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModelEvalOutcome {
    /// Every premise evaluated to `true` AND the goal evaluated to `false`.
    /// This model is a verified, zero-false-positive concrete counterexample.
    ViolatesGoal,
    /// At least one premise evaluated to `false` (infeasible under this model).
    PremisesNotSatisfied,
    /// Every premise evaluated to `true` AND the goal evaluated to `true`.
    SatisfiesGoal,
    /// Evaluation could not complete (e.g. undefined arithmetic or uninterpreted call).
    Indeterminate,
}

/// Evaluate all premises and the goal concretely under `model`.
pub fn eval_vc_under_model(
    premises: &[VcExpr],
    goal: &VcExpr,
    free_vars: &BTreeMap<String, VcType>,
    model: &ConcreteModel,
) -> ModelEvalOutcome {
    // Verify machine-type bounds on every concrete integer variable first.
    for (name, ty) in free_vars {
        if let VcType::Int {
            bits: Some(b),
            signed,
        } = ty
        {
            let Some(val) = model.values.get(name).and_then(ConcreteValue::as_int) else {
                return ModelEvalOutcome::Indeterminate;
            };
            if !in_int_bounds(val, *b, *signed) {
                return ModelEvalOutcome::PremisesNotSatisfied;
            }
        }
    }

    for p in premises {
        match eval_expr(p, model).and_then(|v| v.as_bool()) {
            Some(true) => {}
            Some(false) => return ModelEvalOutcome::PremisesNotSatisfied,
            None => return ModelEvalOutcome::Indeterminate,
        }
    }

    match eval_expr(goal, model).and_then(|v| v.as_bool()) {
        Some(false) => ModelEvalOutcome::ViolatesGoal,
        Some(true) => ModelEvalOutcome::SatisfiesGoal,
        None => ModelEvalOutcome::Indeterminate,
    }
}

/// Render a `VcExpr` as an SMT-LIB2 term (for audit logs or optional external SMT solver).
pub fn expr_to_smt2(expr: &VcExpr) -> String {
    match expr {
        VcExpr::BoolLit(b) => b.to_string(),
        VcExpr::IntLit { value, .. } => {
            if *value < 0 {
                format!("(- {})", value.unsigned_abs())
            } else {
                value.to_string()
            }
        }
        VcExpr::NullLit => "0".to_string(),
        VcExpr::Var { name, .. } => smt2_ident(name),
        VcExpr::Not(e) => format!("(not {})", expr_to_smt2(e)),
        VcExpr::And(items) => {
            if items.is_empty() {
                "true".to_string()
            } else {
                let parts: Vec<String> = items.iter().map(expr_to_smt2).collect();
                format!("(and {})", parts.join(" "))
            }
        }
        VcExpr::Or(items) => {
            if items.is_empty() {
                "false".to_string()
            } else {
                let parts: Vec<String> = items.iter().map(expr_to_smt2).collect();
                format!("(or {})", parts.join(" "))
            }
        }
        VcExpr::Implies(a, b) => format!("(=> {} {})", expr_to_smt2(a), expr_to_smt2(b)),
        VcExpr::Ite {
            cond,
            then_e,
            else_e,
            ..
        } => format!(
            "(ite {} {} {})",
            expr_to_smt2(cond),
            expr_to_smt2(then_e),
            expr_to_smt2(else_e)
        ),
        VcExpr::Cmp { op, lhs, rhs } => {
            let l = expr_to_smt2(lhs);
            let r = expr_to_smt2(rhs);
            match op {
                CmpOp::Eq => format!("(= {l} {r})"),
                CmpOp::Ne => format!("(distinct {l} {r})"),
                CmpOp::Lt => format!("(< {l} {r})"),
                CmpOp::Le => format!("(<= {l} {r})"),
                CmpOp::Gt => format!("(> {l} {r})"),
                CmpOp::Ge => format!("(>= {l} {r})"),
            }
        }
        VcExpr::Arith { op, lhs, rhs, .. } => {
            let l = expr_to_smt2(lhs);
            let r = expr_to_smt2(rhs);
            let sym = match op {
                ArithOp::Add => "+",
                ArithOp::Sub => "-",
                ArithOp::Mul => "*",
                ArithOp::Div => "div",
                ArithOp::Mod => "mod",
                ArithOp::BitAnd => "bv_and_int",
                ArithOp::BitOr => "bv_or_int",
                ArithOp::BitXor => "bv_xor_int",
                ArithOp::Shl => "bv_shl_int",
                ArithOp::Shr => "bv_shr_int",
            };
            format!("({sym} {l} {r})")
        }
        VcExpr::Neg { expr, .. } => format!("(- {})", expr_to_smt2(expr)),
        VcExpr::BitNot { expr, .. } => format!("(bv_not_int {})", expr_to_smt2(expr)),
        VcExpr::Cast { expr, .. } => expr_to_smt2(expr),
        VcExpr::Fits {
            expr,
            target_bits,
            target_signed,
        } => {
            let (lo, hi) = int_bounds(*target_bits, *target_signed);
            let e = expr_to_smt2(expr);
            let lo_s = expr_to_smt2(&VcExpr::int_lit(lo));
            let hi_s = expr_to_smt2(&VcExpr::int_lit(hi));
            format!("(and (<= {lo_s} {e}) (<= {e} {hi_s}))")
        }
        VcExpr::BinaryFits {
            op,
            lhs,
            rhs,
            bits,
            signed,
        } => {
            let (lo, hi) = int_bounds(*bits, *signed);
            let lo_s = expr_to_smt2(&VcExpr::int_lit(lo));
            let hi_s = expr_to_smt2(&VcExpr::int_lit(hi));
            let l = expr_to_smt2(lhs);
            let r = expr_to_smt2(rhs);
            match op {
                ArithOp::Add | ArithOp::Sub | ArithOp::Mul => {
                    let sym = op.as_str();
                    format!("(and (<= {lo_s} ({sym} {l} {r})) (<= ({sym} {l} {r}) {hi_s}))")
                }
                ArithOp::Div | ArithOp::Mod => {
                    if *signed {
                        format!("(and (distinct {r} 0) (not (and (= {l} {lo_s}) (= {r} (- 1)))))")
                    } else {
                        format!("(distinct {r} 0)")
                    }
                }
                _ => format!("(and (<= 0 {r}) (< {r} {bits}))"),
            }
        }
        VcExpr::Select { array, index, .. } => {
            format!("(select {} {})", expr_to_smt2(array), expr_to_smt2(index))
        }
        VcExpr::Store {
            array,
            index,
            value,
        } => format!(
            "(store {} {} {})",
            expr_to_smt2(array),
            expr_to_smt2(index),
            expr_to_smt2(value)
        ),
        VcExpr::ArrayLen { array } => format!("(arr_len {})", expr_to_smt2(array)),
        VcExpr::Forall {
            var,
            lower,
            upper,
            inclusive,
            body,
        } => {
            let v = smt2_ident(var);
            let upper_op = if *inclusive { "<=" } else { "<" };
            format!(
                "(forall (({v} Int)) (=> (and (<= {} {v}) ({upper_op} {v} {})) {}))",
                expr_to_smt2(lower),
                expr_to_smt2(upper),
                expr_to_smt2(body)
            )
        }
        VcExpr::Exists {
            var,
            lower,
            upper,
            inclusive,
            body,
        } => {
            let v = smt2_ident(var);
            let upper_op = if *inclusive { "<=" } else { "<" };
            format!(
                "(exists (({v} Int)) (and (<= {} {v}) ({upper_op} {v} {}) {}))",
                expr_to_smt2(lower),
                expr_to_smt2(upper),
                expr_to_smt2(body)
            )
        }
        VcExpr::UninterpretedCall { name, args, .. } => {
            if args.is_empty() {
                smt2_ident(name)
            } else {
                let parts: Vec<String> = args.iter().map(expr_to_smt2).collect();
                format!("({} {})", smt2_ident(name), parts.join(" "))
            }
        }
    }
}

/// Render a complete SMT-LIB2 refutation script (`premises && !goal`) for a VC.
pub fn vc_to_smt2(
    free_vars: &BTreeMap<String, VcType>,
    premises: &[VcExpr],
    goal: &VcExpr,
) -> String {
    let mut out = String::from("(set-logic ALL)\n");
    for (name, ty) in free_vars {
        let sort = match ty {
            VcType::Bool => "Bool",
            VcType::Int { .. } | VcType::Pointer | VcType::Opaque { .. } => "Int",
            VcType::Array { .. } => "(Array Int Int)",
        };
        out.push_str(&format!("(declare-const {} {sort})\n", smt2_ident(name)));
        if let VcType::Int {
            bits: Some(b),
            signed,
        } = ty
        {
            let (lo, hi) = int_bounds(*b, *signed);
            let v = smt2_ident(name);
            out.push_str(&format!(
                "(assert (and (<= {} {v}) (<= {v} {})))\n",
                expr_to_smt2(&VcExpr::int_lit(lo)),
                expr_to_smt2(&VcExpr::int_lit(hi))
            ));
        }
    }
    for p in premises {
        out.push_str(&format!("(assert {})\n", expr_to_smt2(p)));
    }
    out.push_str(&format!("(assert (not {}))\n", expr_to_smt2(goal)));
    out.push_str("(check-sat)\n(get-model)\n");
    out
}

fn smt2_ident(name: &str) -> String {
    if name
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.'))
        && name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
    {
        name.to_string()
    } else {
        format!("|{}|", name.replace('|', "_"))
    }
}
