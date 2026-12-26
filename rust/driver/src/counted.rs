//! Identify an unsigned induction variable whose only update is an
//! overflow-checked unit increment. No other effects may cross the backedge.
use super::*;

pub(super) struct Loop {
    pub header: BasicBlock,
    pub counter: Local,
    pub bound: Local,
    pub receipt: Json,
}

fn local(op: &Operand<'_>) -> Option<Local> {
    match op {
        Operand::Move(p) | Operand::Copy(p) => p.as_local(),
        _ => None,
    }
}

fn field(op: &Operand<'_>, tuple: Local, index: usize) -> bool {
    matches!(op, Operand::Move(p) | Operand::Copy(p) if p.local == tuple &&
        matches!(p.projection.as_ref(), [mir::ProjectionElem::Field(f,_)] if f.index()==index))
}

fn assignments<'a, 'tcx>(
    body: &'a Body<'tcx>,
    bb: BasicBlock,
) -> Option<Vec<(Local, &'a Rvalue<'tcx>)>> {
    let mut result = Vec::new();
    for stmt in &body.basic_blocks[bb].statements {
        match &stmt.kind {
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {}
            StatementKind::Assign(a) => {
                let dest = a.0.as_local()?;
                if body.local_decls[dest].ty.is_unit()
                    && matches!(a.1, Rvalue::Use(Operand::Constant(_), _))
                {
                    continue;
                }
                result.push((dest, &a.1));
            }
            _ => return None,
        }
    }
    Some(result)
}

pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Loop> {
    if !(1..=2).contains(&body.arg_count)
        || !matches!(body.return_ty().kind(), TyKind::Uint(_))
        || !body
            .args_iter()
            .all(|a| body.local_decls[a].ty == body.return_ty())
    {
        return None;
    }
    let term = |bb: BasicBlock| &body.basic_blocks[bb].terminator().kind;
    let &TerminatorKind::Goto { target: header } = term(mir::START_BLOCK) else {
        return None;
    };
    let TerminatorKind::SwitchInt { discr, targets } = term(header) else {
        return None;
    };
    let head = assignments(body, header)?;
    let [(x, Rvalue::Use(a, _)), (y, Rvalue::Use(b, _)), (test, Rvalue::BinaryOp(BinOp::Lt, cmp))] =
        head.as_slice()
    else {
        return None;
    };
    let counter = local(a)?;
    let bound = local(b)?;
    if local(discr)? != *test
        || local(&cmp.0)? != *x
        || local(&cmp.1)? != *y
        || bound.index() == 0
        || bound.index() > body.arg_count
        || counter == bound
        || [x, y, test]
            .iter()
            .any(|v| v.index() <= body.arg_count || **v == counter)
        || x == y
        || body.local_decls[counter].ty != body.return_ty()
    {
        return None;
    }
    let entry = assignments(body, mir::START_BLOCK)?;
    let initial = match entry.as_slice() {
        [] if counter.index() > 0 && counter.index() <= body.arg_count => Json::obj(vec![(
            "parameter",
            Json::Uint((counter.index() - 1) as u128),
        )]),
        [(dest, Rvalue::Use(Operand::Constant(c), _))]
            if *dest == counter && counter.index() > body.arg_count =>
        {
            Json::obj(vec![(
                "literal",
                Json::Uint(
                    c.const_
                        .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())?,
                ),
            )])
        }
        _ => return None,
    };
    let step = targets.target_for_value(1);
    let exit = targets.target_for_value(0);
    let update = assignments(body, step)?;
    let [(tuple, Rvalue::BinaryOp(BinOp::AddWithOverflow, add))] = update.as_slice() else {
        return None;
    };
    let Operand::Constant(one) = &add.1 else {
        return None;
    };
    let TerminatorKind::Assert {
        cond,
        expected: false,
        target,
        ..
    } = term(step)
    else {
        return None;
    };
    if local(&add.0)? != counter
        || one
            .const_
            .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())?
            != 1
        || !field(cond, *tuple, 1)
        || !matches!(term(*target), TerminatorKind::Goto {target} if *target == header)
        || !matches!(assignments(body,*target)?.as_slice(), [(d,Rvalue::Use(v,_))] if *d == counter && field(v,*tuple,0))
        || !matches!(term(exit), TerminatorKind::Return)
        || !matches!(assignments(body,exit)?.as_slice(), [(d,Rvalue::Use(v,_))] if *d == mir::RETURN_PLACE && local(v)? == counter)
    {
        return None;
    }
    Some(Loop {
        header,
        counter,
        bound,
        receipt: Json::obj(vec![
            ("initial", initial),
            ("bound", Json::Uint((bound.index() - 1) as u128)),
            (
                "header",
                span_to_json(tcx, body.basic_blocks[header].terminator().source_info.span),
            ),
            (
                "step",
                span_to_json(tcx, body.basic_blocks[step].terminator().source_info.span),
            ),
        ]),
    })
}
