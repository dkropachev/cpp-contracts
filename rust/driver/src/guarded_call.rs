//! Prove that an internal sysroot call selects a returning, call-free arm.
//! Facts belong to versions of scalar values, never to mutable places. Bail
//! out on possible aliasing, cycles, unexpected control flow or budget limits.
use crate::{eval_operand_interval, int_type_bounds, Interval};
use rustc_abi::BackendRepr;
use rustc_middle::mir::{
    self, BasicBlock, BinOp, Body, CastKind, Local, Operand, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{Ty, TyCtxt, TyKind, TypeVisitableExt};
use rustc_span::def_id::DefId;
use std::collections::HashMap;

#[derive(Clone, Default)]
struct Path {
    versions: HashMap<Local, usize>,
    ranges: Vec<Option<Interval>>,
    tests: HashMap<usize, (usize, BinOp, usize)>,
    comparisons: Vec<(usize, BinOp, usize)>,
    offsets: HashMap<usize, (usize, i128)>,
}

fn valid_bits<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, ty: Ty<'tcx>) -> Option<Interval> {
    if !matches!(ty.kind(), TyKind::Adt(..)) || ty.has_non_region_param() || ty.has_aliases() {
        return None;
    }
    let layout = tcx
        .layout_of(body.typing_env(tcx).as_query_input(ty))
        .ok()?;
    let BackendRepr::Scalar(scalar) = layout.backend_repr else {
        return None;
    };
    let bits = scalar.valid_range(&tcx);
    (bits.start <= bits.end && bits.end <= i128::MAX as u128).then_some(Interval {
        lo: bits.start as i128,
        hi: bits.end as i128,
    })
}

impl Path {
    fn fresh(&mut self, range: Option<Interval>) -> usize {
        self.ranges.push(range);
        self.ranges.len() - 1
    }

    fn read<'tcx>(&mut self, tcx: TyCtxt<'tcx>, body: &Body<'tcx>, op: &Operand<'tcx>) -> usize {
        let local = op.place().and_then(|p| p.as_local());
        if let Some(id) = local.and_then(|l| self.versions.get(&l)) {
            return *id;
        }
        let id = self.fresh(eval_operand_interval(tcx, body, &Default::default(), op));
        if let Some(l) = local {
            self.versions.insert(l, id);
        }
        id
    }

    fn restrict(&mut self, x: usize, op: BinOp, y: Interval) {
        let Some(mut r) = self.ranges[x] else { return };
        match op {
            BinOp::Lt => r.hi = r.hi.min(y.hi.saturating_sub(1)),
            BinOp::Le => r.hi = r.hi.min(y.hi),
            BinOp::Ge => r.lo = r.lo.max(y.lo),
            BinOp::Gt => r.lo = r.lo.max(y.lo.saturating_add(1)),
            BinOp::Ne if y.lo == y.hi && r.hi == y.hi => r.hi = r.hi.saturating_sub(1),
            _ => return,
        }
        if r.lo <= r.hi {
            self.ranges[x] = Some(r);
        }
    }

    fn arithmetic(&self, x: usize, op: BinOp, y: usize) -> Option<Interval> {
        let b = self.ranges[y]?;
        if op == BinOp::BitAnd && b.lo >= 0 {
            return Some(Interval { lo: 0, hi: b.hi });
        }
        let a = self.ranges[x]?;
        Some(match op {
            BinOp::Add => Interval {
                lo: a.lo.checked_add(b.lo)?,
                hi: a.hi.checked_add(b.hi)?,
            },
            BinOp::Sub => {
                let mut lo = a.lo.checked_sub(b.hi)?;
                let mut hi = a.hi.checked_sub(b.lo)?;
                if self.comparisons.contains(&(x, BinOp::Ge, y)) {
                    lo = lo.max(0);
                }
                // In a borrow arm x < y implies (x + radix) - y < radix.
                if let Some(&(base, k)) = self.offsets.get(&x) {
                    if self.comparisons.contains(&(base, BinOp::Lt, y)) {
                        hi = hi.min(k.checked_sub(1)?);
                    }
                }
                Interval { lo, hi }
            }
            // A nonnegative remainder is strictly below every positive
            // divisor on this path. The cast still has to preserve the range.
            BinOp::Rem if a.lo >= 0 && b.lo > 0 => Interval {
                lo: 0,
                hi: a.hi.min(b.hi.checked_sub(1)?),
            },
            BinOp::Mul if a.lo >= 0 && b.lo >= 0 => Interval {
                lo: 0,
                hi: a.hi.checked_mul(b.hi)?,
            },
            BinOp::BitOr if a.lo >= 0 && b.lo >= 0 => Interval {
                lo: 0,
                hi: a.hi.checked_add(b.hi)?,
            },
            BinOp::Shl if a.lo >= 0 && b.lo >= 0 && b.hi < 127 => Interval {
                lo: 0,
                hi: a.hi.checked_mul(1i128 << b.hi)?,
            },
            BinOp::Shr if a.lo >= 0 && b.lo >= 0 && b.hi < 127 => Interval {
                lo: 0,
                hi: a.hi >> b.lo,
            },
            _ => return None,
        })
    }

    fn assign<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        ty: Ty<'tcx>,
        rv: &Rvalue<'tcx>,
    ) -> Option<usize> {
        let full = int_type_bounds(tcx, ty);
        let fits = |r: &Interval| {
            r.lo <= r.hi
                && (full.is_some_and(|bounds| bounds.lo <= r.lo && r.hi <= bounds.hi)
                    || ty == tcx.types.u128 && r.lo >= 0)
        };
        match rv {
            Rvalue::Use(op, _) => Some(self.read(tcx, body, op)),
            Rvalue::BinaryOp(op, pair) => {
                let x = self.read(tcx, body, &pair.0);
                let y = self.read(tcx, body, &pair.1);
                let range = self.arithmetic(x, *op, y).filter(fits).filter(|_| {
                    if !matches!(op, BinOp::Shl | BinOp::Shr) {
                        return true;
                    }
                    tcx.layout_of(body.typing_env(tcx).as_query_input(ty))
                        .is_ok_and(|layout| {
                            self.ranges[y].is_some_and(|rhs| rhs.hi < layout.size.bits() as i128)
                        })
                });
                let id = self.fresh(range.or(full));
                if crate::invert_cmp(*op).is_some() && pair.0.ty(body, tcx).is_integral() {
                    self.tests.insert(id, (x, *op, y));
                }
                if *op == BinOp::Add && range.is_some() {
                    if let Some(k) = self.ranges[y].filter(|k| k.lo == k.hi) {
                        self.offsets.insert(id, (x, k.lo));
                    }
                }
                Some(id)
            }
            Rvalue::Cast(CastKind::Transmute, op, _) if matches!(ty.kind(), TyKind::Uint(_)) => {
                Some(
                    self.fresh(
                        valid_bits(tcx, body, op.ty(body, tcx))
                            .filter(fits)
                            .or(full),
                    ),
                )
            }
            Rvalue::Cast(CastKind::IntToInt, op, _) => {
                let x = self.read(tcx, body, op);
                Some(self.fresh(self.ranges[x].filter(fits).or(full)))
            }
            Rvalue::Ref(..) | Rvalue::RawPtr(..) => None,
            _ => Some(self.fresh(full)),
        }
    }
}

// Require the actual optimized callee to start with the bound check on an
// unmodified argument and have no other effects on the selected path.
fn fast_arm<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<(usize, i128)> {
    if tcx.crate_name(id.krate).as_str() != "core" || !tcx.is_mir_available(id) {
        return None;
    }
    let body = tcx.optimized_mir(id);
    let entry = &body.basic_blocks[mir::START_BLOCK];
    let mut stmts = entry
        .statements
        .iter()
        .filter(|s| !matches!(s.kind, StatementKind::StorageLive(_)));
    let StatementKind::Assign(a) = &stmts.next()?.kind else {
        return None;
    };
    let (flag, Rvalue::BinaryOp(BinOp::Lt, pair)) = a.as_ref() else {
        return None;
    };
    let arg = pair.0.place()?.as_local()?.as_usize();
    let TerminatorKind::SwitchInt { discr, targets } = &entry.terminator().kind else {
        return None;
    };
    if arg == 0
        || arg > body.arg_count
        || !pair.0.ty(body, tcx).is_integral()
        || stmts.next().is_some()
        || discr.place() != Some(*flag)
        || flag.as_local().is_none()
        || !matches!(pair.1, Operand::Constant(_))
    {
        return None;
    }
    let bound = eval_operand_interval(tcx, body, &Default::default(), &pair.1)?.lo;
    let mut bb = targets.target_for_value(1);
    for _ in 0..8 {
        match body.basic_blocks[bb].terminator().kind {
            TerminatorKind::Return => return Some((arg - 1, bound)),
            TerminatorKind::Goto { target } => bb = target,
            _ => return None,
        }
    }
    None
}

pub(super) fn selects_fast_arm<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    site: BasicBlock,
    id: DefId,
) -> bool {
    let Some((index, bound)) = fast_arm(tcx, id) else {
        return false;
    };
    let TerminatorKind::Call { args, .. } = &body.basic_blocks[site].terminator().kind else {
        return false;
    };
    let Some(arg) = args.get(index) else {
        return false;
    };
    let mut work = vec![(mir::START_BLOCK, Path::default())];
    let mut seen = false;
    for _ in 0..256 {
        let Some((bb, mut path)) = work.pop() else {
            return seen;
        };
        let data = &body.basic_blocks[bb];
        for s in &data.statements {
            match &s.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    path.versions.remove(l);
                }
                StatementKind::Assign(a) => {
                    let Some(l) = a.0.as_local() else {
                        return false;
                    };
                    let Some(v) = path.assign(tcx, body, body.local_decls[l].ty, &a.1) else {
                        return false;
                    };
                    path.versions.insert(l, v);
                }
                StatementKind::Nop => {}
                _ => return false,
            }
        }
        if bb == site {
            let v = path.read(tcx, body, &arg.node);
            if !path.ranges[v].is_some_and(|r| r.hi < bound) {
                return false;
            }
            seen = true;
            continue;
        }
        match &data.terminator().kind {
            TerminatorKind::Return | TerminatorKind::Unreachable => {}
            TerminatorKind::Goto { target } => work.push((*target, path)),
            TerminatorKind::SwitchInt { discr, targets } => {
                let v = path.read(tcx, body, discr);
                if targets.all_targets().len() > 8 {
                    return false;
                }
                if discr.ty(body, tcx) == tcx.types.bool {
                    for b in [false, true] {
                        let mut p = path.clone();
                        if let Some(&(x, op, y)) = p.tests.get(&v) {
                            let op = if b {
                                op
                            } else {
                                let Some(inv) = crate::invert_cmp(op) else {
                                    return false;
                                };
                                inv
                            };
                            if let Some(r) = p.ranges[y] {
                                p.restrict(x, op, r);
                            }
                            p.comparisons.push((x, op, y));
                        }
                        work.push((targets.target_for_value(b as u128), p));
                    }
                } else {
                    for (value, target) in targets.iter() {
                        work.push((target, path.clone()));
                        if matches!(discr.ty(body, tcx).kind(), TyKind::Uint(_))
                            && value <= i128::MAX as u128
                        {
                            path.restrict(v, BinOp::Ne, Interval::constant(value as i128));
                        }
                    }
                    work.push((targets.otherwise(), path));
                }
            }
            TerminatorKind::Call {
                func,
                target: Some(target),
                destination,
                ..
            } if matches!(func.ty(body,tcx).kind(), TyKind::FnDef(did,_) if tcx.intrinsic(*did).is_some_and(|i| i.name.as_str()=="cold_path")) =>
            {
                path.versions.remove(&destination.local);
                work.push((*target, path));
            }
            _ => return false,
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn remainder_needs_a_positive_divisor_and_nonnegative_dividend() {
        let mut p = Path::default();
        let x = p.fresh(Some(Interval { lo: 0, hi: 100 }));
        let y = p.fresh(Some(Interval { lo: 1, hi: 9 }));
        let zero = p.fresh(Some(Interval { lo: 0, hi: 9 }));
        let signed = p.fresh(Some(Interval { lo: -1, hi: 10 }));
        assert_eq!(p.arithmetic(x, BinOp::Rem, y).unwrap().hi, 8);
        assert!(p.arithmetic(x, BinOp::Rem, zero).is_none());
        assert!(p.arithmetic(signed, BinOp::Rem, y).is_none());
    }

    #[test]
    fn borrow_bound_requires_the_same_operands() {
        let mut p = Path::default();
        let digit = Interval { lo: 0, hi: 9 };
        let a = p.fresh(Some(digit));
        let b = p.fresh(Some(digit));
        let other = p.fresh(Some(digit));
        let sum = p.fresh(Some(Interval { lo: 10, hi: 19 }));
        p.offsets.insert(sum, (a, 10));
        p.comparisons.push((a, BinOp::Lt, b));
        assert_eq!(p.arithmetic(sum, BinOp::Sub, b).unwrap().hi, 9);
        assert_eq!(p.arithmetic(sum, BinOp::Sub, other).unwrap().hi, 19);
    }
}
