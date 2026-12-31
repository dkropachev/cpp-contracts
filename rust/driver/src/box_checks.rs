//! Trace rustc's own alignment and null checks back to a Box dereference.

use super::*;

// Only rustc can generate these assertion kinds and BoxDerefTransmute.
// Walk the compiler's check backwards, allowing a single preceding
// alignment check for the same pointer before the null check.
pub(super) fn proven<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, bb: BasicBlock) -> bool {
    let Some(pointer) = checked_pointer(body, bb) else {
        return false;
    };
    let mut source = bb;
    if !defines_box_pointer(tcx, body, source, pointer) {
        let [pred] = body.basic_blocks.predecessors()[bb].as_slice() else {
            return false;
        };
        if !matches!(&body.basic_blocks[*pred].terminator().kind,
            TerminatorKind::Assert { msg, target, .. }
            if *target == bb && matches!(**msg, AssertKind::MisalignedPointerDereference { .. }))
            || checked_pointer(body, *pred) != Some(pointer)
            || body.basic_blocks[bb].statements.iter().any(|s| {
                !matches!(&s.kind,
                StatementKind::Assign(a) if a.0.as_local().is_some() && a.0.local != pointer)
            })
        {
            return false;
        }
        source = *pred;
    }
    defines_box_pointer(tcx, body, source, pointer)
}

fn checked_pointer(body: &Body<'_>, bb: BasicBlock) -> Option<Local> {
    let block = &body.basic_blocks[bb];
    let TerminatorKind::Assert {
        cond,
        expected: true,
        msg,
        unwind: mir::UnwindAction::Unreachable,
        ..
    } = &block.terminator().kind
    else {
        return None;
    };
    if !matches!(
        **msg,
        AssertKind::MisalignedPointerDereference { .. }
            | AssertKind::NullPointerDereference
            | AssertKind::NullReferenceConstructed
    ) {
        return None;
    }
    let mut needed = HashSet::from([cond.place()?.as_local()?]);
    let mut saw_address = false;
    for stmt in block.statements.iter().rev() {
        let StatementKind::Assign(a) = &stmt.kind else {
            return None;
        };
        if !needed.remove(&a.0.as_local()?) {
            return None;
        }
        match &a.1 {
            Rvalue::UnaryOp(UnOp::Not, arg) => {
                needed.insert(arg.place()?.as_local()?);
            }
            Rvalue::BinaryOp(BinOp::Eq | BinOp::Ne | BinOp::BitAnd | BinOp::Sub, pair) => {
                for arg in [&pair.0, &pair.1] {
                    if !matches!(arg, Operand::Constant(_)) {
                        needed.insert(arg.place()?.as_local()?);
                    }
                }
            }
            Rvalue::Cast(mir::CastKind::Transmute, arg, ty)
                if matches!(ty.kind(), TyKind::Uint(UintTy::Usize)) && needed.is_empty() =>
            {
                saw_address = true;
                needed.insert(arg.place()?.as_local()?);
            }
            Rvalue::Cast(mir::CastKind::PtrToPtr, arg, _) if saw_address && needed.is_empty() => {
                return arg.place()?.as_local();
            }
            _ => return None,
        }
    }
    None
}

fn defines_box_pointer<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    pointer: Local,
) -> bool {
    for stmt in body.basic_blocks[bb].statements.iter().rev() {
        let StatementKind::Assign(a) = &stmt.kind else {
            return false;
        };
        if a.0.local != pointer {
            continue;
        }
        let Rvalue::Cast(mir::CastKind::BoxDerefTransmute, Operand::Copy(src), ty) = &a.1 else {
            return false;
        };
        let TyKind::Adt(adt, args) = body.local_decls[src.local].ty.kind() else {
            return false;
        };
        return a.0.as_local() == Some(pointer)
            && tcx.lang_items().owned_box() == Some(adt.did())
            && matches!(src.projection.as_slice(), [mir::ProjectionElem::Field(idx, _)] if idx.as_u32() == 0)
            && matches!(ty.kind(), TyKind::RawPtr(pointee, _) if *pointee == args.type_at(0));
    }
    false
}
