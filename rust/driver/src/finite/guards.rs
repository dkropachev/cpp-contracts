//! Recover a checked arithmetic operation from its actual MIR predicate.
//! The assertion message alone is not evidence of the comparison.
use super::*;

fn width<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<u128> {
    if !matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
        return None;
    }
    let bits = ty.int_size_and_signed(tcx).0.bits();
    (bits <= 64).then_some(bits.into())
}

fn literal<'tcx>(tcx: TyCtxt<'tcx>, value: &Operand<'tcx>) -> Option<u128> {
    let c = value.constant()?.const_;
    width(tcx, c.ty())?;
    c.try_to_bits(c.ty().int_size_and_signed(tcx).0)
}

// Require a contiguous chain of direct scalar assignments in this block.
// rustc may end the lifetime of a consumed temporary after its last use.
// Never skip a write, borrow or the end of the live operand's storage.
fn previous<'a, 'tcx>(
    before: &mut &'a [mir::Statement<'tcx>],
    operand: &Operand<'tcx>,
) -> Option<&'a Rvalue<'tcx>> {
    let local = operand.place()?.as_local()?;
    loop {
        let (stmt, rest) = before.split_last()?;
        *before = rest;
        match &stmt.kind {
            StatementKind::StorageDead(dead) if *dead != local => {}
            StatementKind::Assign(a) if a.0.as_local() == Some(local) => return Some(&a.1),
            _ => return None,
        }
    }
}

pub(super) fn extract<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, bb: BasicBlock) -> Option<Json> {
    let block = &body.basic_blocks[bb];
    let TerminatorKind::Assert {
        cond,
        expected,
        msg,
        target,
        ..
    } = &block.terminator().kind
    else {
        return None;
    };
    let (test, mut before) = block.statements.split_last()?;
    let StatementKind::Assign(test) = &test.kind else {
        return None;
    };
    let Rvalue::BinaryOp(compare, pair) = &test.1 else {
        return None;
    };
    let success = &body.basic_blocks[*target];
    let StatementKind::Assign(operation) = &success.statements.first()?.kind else {
        return None;
    };
    if test.0.as_local()? != cond.place()?.as_local()?
        || body.basic_blocks.predecessors()[*target].as_slice() != [bb]
    {
        return None;
    }
    let ty = pair.0.ty(body, tcx);
    if pair.1.ty(body, tcx) != ty {
        return None;
    }
    let limit = literal(tcx, &pair.1)?;
    let (kind, key, value, bits) = match (&**msg, *expected, compare, &operation.1) {
        (
            AssertKind::Overflow(op @ (BinOp::Shl | BinOp::Shr), lhs, rhs),
            true,
            BinOp::Lt,
            Rvalue::BinaryOp(actual, args),
        ) => {
            let bits = width(tcx, lhs.ty(body, tcx))?;
            let amount = literal(tcx, rhs)?;
            if actual != op
                || args.0.to_copy() != *lhs
                || args.1 != *rhs
                || lhs.place().is_some_and(|p| p.as_local().is_none())
                || limit != bits
                || amount >= bits
            {
                return None;
            }
            match rhs.ty(body, tcx).kind() {
                TyKind::Uint(_) if pair.0 == *rhs => {}
                TyKind::Int(signed) => {
                    // Every negative literal has unsigned bits >= 128.
                    // A same-width cast preserves every accepted amount.
                    let Rvalue::Cast(mir::CastKind::IntToInt, source, dest) =
                        previous(&mut before, &pair.0)?
                    else {
                        return None;
                    };
                    if source != rhs || *dest != ty || ty != Ty::new_uint(tcx, signed.to_unsigned())
                    {
                        return None;
                    }
                }
                _ => return None,
            }
            ("ConstantShift", "amount", amount, bits)
        }
        (AssertKind::OverflowNeg(arg), false, BinOp::Eq, Rvalue::UnaryOp(UnOp::Neg, actual)) => {
            let bits = width(tcx, ty)?;
            if !ty.is_signed()
                || limit != 1 << (bits - 1)
                || pair.0 != *arg
                || actual.to_copy() != *arg
            {
                return None;
            }
            let Rvalue::Cast(mir::CastKind::IntToInt, masked, dest) = previous(&mut before, arg)?
            else {
                return None;
            };
            let unsigned = masked.ty(body, tcx);
            if *dest != ty
                || !matches!(unsigned.kind(), TyKind::Uint(_))
                || width(tcx, unsigned)? != bits
            {
                return None;
            }
            let Rvalue::BinaryOp(BinOp::BitAnd, operands) = previous(&mut before, masked)? else {
                return None;
            };
            if operands.0.place()?.as_local()? == masked.place()?.as_local()?
                || operands.0.ty(body, tcx) != unsigned
                || operands.1.ty(body, tcx) != unsigned
            {
                return None;
            }
            let mask = literal(tcx, &operands.1)?;
            if mask >= limit {
                return None;
            }
            ("MaskedNegation", "mask", mask, bits)
        }
        _ => return None,
    };
    Some(Json::obj(vec![(
        kind,
        Json::obj(vec![
            ("target", number(target.index())),
            (key, Json::Uint(value)),
            ("width", Json::Uint(bits)),
        ]),
    )]))
}
