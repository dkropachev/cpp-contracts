//! Conservative integer projection for the kernel's linear fragment.
//!
//! Every valuation violating the original VC must extend to one violating
//! the projection. Fresh variables are universally quantified, including
//! when they stand for machine expressions. Sharing is by full typed term.
use super::{int_bounds, ArithOp, CmpOp, OverflowMode, VcExpr, VcType, VerificationCondition};
use std::collections::BTreeMap;

struct Projection {
    names: BTreeMap<String, VcType>,
    terms: Vec<(VcExpr, VcExpr)>,
    constraints: Vec<VcExpr>,
}

impl Projection {
    fn fresh(&mut self) -> VcExpr {
        let mut idx = self.names.len();
        while self.names.contains_key(&format!("projection_{idx}")) {
            idx += 1;
        }
        let name = format!("projection_{idx}");
        self.names.insert(name.clone(), VcType::math_int());
        VcExpr::var(name, VcType::math_int())
    }

    fn bounded(&mut self, lo: i128, hi: i128) -> VcExpr {
        let v = self.fresh();
        self.constraints
            .push(VcExpr::cmp(CmpOp::Ge, v.clone(), VcExpr::int_lit(lo)));
        self.constraints
            .push(VcExpr::cmp(CmpOp::Le, v.clone(), VcExpr::int_lit(hi)));
        v
    }

    // Multiplication by a literal stays in Presburger arithmetic.
    fn scale(v: VcExpr, factor: i128) -> VcExpr {
        VcExpr::Arith {
            op: ArithOp::Mul,
            lhs: Box::new(VcExpr::int_lit(factor)),
            rhs: Box::new(v),
            signed: true,
            bits: None,
            overflow: OverflowMode::NotApplicable,
        }
    }

    // The representative is unique in any interval of length modulus.
    fn residue(&mut self, x: VcExpr, lo: i128, hi: i128) -> VcExpr {
        let r = self.bounded(lo, hi);
        let multiple = Self::scale(self.fresh(), hi - lo + 1);
        self.constraints.push(VcExpr::cmp(
            CmpOp::Eq,
            x,
            VcExpr::add_math(multiple, r.clone()),
        ));
        r
    }

    fn lower(&mut self, e: &VcExpr) -> Option<VcExpr> {
        use VcExpr::*;
        if let Some((_, v)) = self.terms.iter().find(|(key, _)| key == e) {
            return Some(v.clone());
        }
        let mut out = e.clone();
        match &mut out {
            // For unsigned x,y, xy <= max iff y = 0 or x <= floor(max/y).
            // Split off y = 0 so the quotient is unconstrained in that branch.
            BinaryFits {
                op: ArithOp::Mul,
                lhs,
                rhs,
                bits: b @ 1..=64,
                signed: false,
            } if lhs.ty() == VcType::machine_int(*b, false) && rhs.ty() == lhs.ty() => {
                let max = int_bounds(*b, false).1;
                let quotient = Arith {
                    op: ArithOp::Div,
                    lhs: Box::new(VcExpr::machine_lit(max, *b, false)),
                    rhs: rhs.clone(),
                    bits: Some(*b),
                    signed: false,
                    overflow: OverflowMode::NotApplicable,
                };
                let q = self.lower(&quotient)?;
                out = VcExpr::or(vec![
                    VcExpr::cmp(CmpOp::Eq, self.lower(rhs)?, VcExpr::int_lit(0)),
                    VcExpr::cmp(CmpOp::Le, self.lower(lhs)?, q),
                ]);
            }
            Arith {
                op: ArithOp::Div,
                lhs,
                rhs,
                signed: false,
                bits: Some(1..=64),
                ..
            } if matches!(
                lhs.ty(),
                VcType::Int {
                    signed: false,
                    bits: Some(1..=64)
                }
            ) =>
            {
                let q = self.fresh();
                if let Some(d @ 1..=18446744073709551615) = rhs.as_int_lit() {
                    let x = self.lower(lhs)?;
                    let product = Self::scale(q.clone(), d);
                    self.constraints
                        .push(VcExpr::cmp(CmpOp::Le, product.clone(), x.clone()));
                    self.constraints.push(VcExpr::cmp(
                        CmpOp::Lt,
                        x,
                        VcExpr::add_math(product, VcExpr::int_lit(d)),
                    ));
                }
                out = q;
            }
            // For a variable product, prove the consumer for every possible
            // wrapped value, independently of the product overflow VC.
            Arith {
                op: ArithOp::Mul,
                bits: Some(b @ 1..=64),
                signed: false,
                overflow: OverflowMode::Modulo2Bits,
                ..
            } => {
                out = self.bounded(0, int_bounds(*b, false).1);
            }
            Arith {
                op: ArithOp::BitAnd,
                lhs,
                rhs,
                bits: Some(b @ 1..=64),
                signed: false,
                ..
            } => {
                let mask = rhs.as_int_lit()?;
                if !(0..=int_bounds(*b, false).1).contains(&mask)
                    || !(mask as u128 + 1).is_power_of_two()
                {
                    return None;
                }
                let x = self.lower(lhs)?;
                out = self.residue(x, 0, mask);
            }
            Cast {
                expr,
                target_bits: b @ 1..=64,
                target_signed,
                rule,
            } if rule != "nonzero" => {
                let (lo, hi) = int_bounds(*b, *target_signed);
                let x = self.lower(expr)?;
                out = self.residue(x, lo, hi);
            }
            Not(x) | Fits { expr: x, .. } | Neg { expr: x, .. } | Cast { expr: x, .. } => {
                **x = self.lower(x)?
            }
            And(xs) | Or(xs) => {
                for x in xs {
                    *x = self.lower(x)?;
                }
            }
            Cmp { lhs, rhs, .. }
            | BinaryFits { lhs, rhs, .. }
            | Arith { lhs, rhs, .. }
            | Implies(lhs, rhs) => {
                **lhs = self.lower(lhs)?;
                **rhs = self.lower(rhs)?;
            }
            Ite {
                cond,
                then_e,
                else_e,
                ..
            } => {
                **cond = self.lower(cond)?;
                **then_e = self.lower(then_e)?;
                **else_e = self.lower(else_e)?;
            }
            BoolLit(_) | IntLit { .. } | Var { .. } | NullLit => return Some(out),
            _ => return None,
        }
        self.terms.push((e.clone(), out.clone()));
        Some(out)
    }
}

pub(super) fn project(vc: &VerificationCondition) -> Option<VerificationCondition> {
    let mut p = Projection {
        names: vc.free_vars.clone(),
        terms: Vec::new(),
        constraints: Vec::new(),
    };
    let mut result = vc.clone();
    result.goal = p.lower(&vc.goal.simplify())?;
    result.premises.clear();
    for pre in &vc.premises {
        // Array-copy quantifiers are not linear. Weakening the antecedent
        // requires the goal to hold even without this hypothesis.
        if matches!(pre, VcExpr::Forall { .. }) {
            continue;
        }
        result.premises.push(p.lower(pre)?);
    }
    result.premises.extend(p.constraints);
    result.free_vars.clear();
    for e in result.premises.iter().chain([&result.goal]) {
        e.collect_free_vars(&mut result.free_vars);
    }
    Some(result)
}
