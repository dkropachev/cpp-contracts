//! Follow the pinned allocator's shrink-only error path. RawVec's shared
//! handler may also panic for capacity overflow on growth. Only delegate
//! a call with a checked shrink and an allocation-only error payload.
use rustc_middle::mir::{
    self, BasicBlock, Body, Local, Operand, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{TyCtxt, TyKind};
use rustc_span::{def_id::DefId, sym};
use std::collections::HashSet;

fn item(tcx: TyCtxt<'_>, id: DefId, name: &str) -> bool {
    tcx.crate_name(id.krate).as_str() == "alloc"
        && tcx.opt_item_name(id).is_some_and(|s| s.as_str() == name)
        && tcx
            .opt_item_name(tcx.parent(if tcx.impl_of_assoc(id).is_some() {
                tcx.parent(id)
            } else {
                id
            }))
            .is_some_and(|s| s.as_str() == "raw_vec")
}

fn local(op: &Operand<'_>) -> Option<Local> {
    op.place()?.as_local()
}

fn assignments<'a, 'tcx>(
    body: &'a Body<'tcx>,
    bb: BasicBlock,
) -> Vec<&'a (mir::Place<'tcx>, Rvalue<'tcx>)> {
    body.basic_blocks[bb]
        .statements
        .iter()
        .filter_map(|s| match &s.kind {
            StatementKind::Assign(a) => Some(a.as_ref()),
            _ => None,
        })
        .collect()
}

fn predecessor(body: &Body<'_>, bb: BasicBlock) -> Option<BasicBlock> {
    let [prev] = body.basic_blocks.predecessors()[bb].as_slice() else {
        return None;
    };
    Some(*prev)
}

// Follow single-field aggregate construction and extraction within each
// return block. Any other error source (including a constant Err) fails.
fn allocation_only(tcx: TyCtxt<'_>, id: DefId) -> Option<()> {
    if !item(tcx, id, "shrink_unchecked") || !tcx.is_mir_available(id) {
        return None;
    }
    let body = tcx.optimized_mir(id);
    let mut saw_error = false;
    for data in body.basic_blocks.iter() {
        if let TerminatorKind::Call { destination, .. } = &data.terminator().kind {
            if destination.local == mir::RETURN_PLACE {
                return None;
            }
        }
        let mut alloc = HashSet::new();
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    alloc.remove(l);
                }
                StatementKind::Assign(a) => {
                    let (dst, rv) = a.as_ref();
                    let from_alloc = match rv {
                        Rvalue::Aggregate(kind, fields) => {
                            let mir::AggregateKind::Adt(did, v, ..) = **kind else { return None };
                            let variant = tcx.adt_def(did).variant(v);
                            let alloc_error = variant.name.as_str() == "AllocError"
                                && fields.len() == 2
                                && tcx.opt_item_name(did).is_some_and(|n| n.as_str() == "TryReserveErrorKind")
                                && matches!(fields.iter().next()?.ty(body, tcx).kind(),
                                    TyKind::Adt(adt, _) if tcx.lang_items().alloc_layout() == Some(adt.did()));
                            alloc_error || (fields.len() == 1 && fields.iter().all(|op| {
                                local(op).is_some_and(|l| alloc.contains(&l))
                            }))
                        }
                        Rvalue::Use(op, _) => op.place().is_some_and(|p| {
                            alloc.contains(&p.local) && (p.projection.is_empty() ||
                                matches!(p.projection[..], [mir::ProjectionElem::Downcast(..),
                                    mir::ProjectionElem::Field(f, _)] if f.as_usize() == 0))
                        }),
                        _ => false,
                    };
                    alloc.remove(&dst.local);
                    if from_alloc && dst.as_local().is_some() {
                        alloc.insert(dst.local);
                    }
                    if dst.local == mir::RETURN_PLACE {
                        dst.as_local()?;
                        match rv {
                            Rvalue::Use(Operand::Constant(c), _) => {
                                let mir::Const::Val(val, ty) = c.const_ else {
                                    return None;
                                };
                                let TyKind::Adt(adt, _) = ty.kind() else {
                                    return None;
                                };
                                let v = tcx
                                    .try_destructure_mir_constant_for_user_output(val, ty)?
                                    .variant?;
                                if adt.variant(v).name.as_str() != "Ok" {
                                    return None;
                                }
                            }
                            Rvalue::Aggregate(_, _) if from_alloc => saw_error = true,
                            _ => return None,
                        }
                    }
                }
                StatementKind::Intrinsic(_) | StatementKind::Nop => {}
                _ => return None,
            }
        }
    }
    saw_error.then_some(())
}

pub(super) fn allocation_failure<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    failure: BasicBlock,
    handler: DefId,
) -> Option<()> {
    if !item(tcx, handler, "handle_error") || body.arg_count != 1 {
        return None;
    }
    let vector = Local::from_usize(1);
    let TyKind::Adt(adt, _) = body.local_decls[vector].ty.kind() else {
        return None;
    };
    if !tcx.is_diagnostic_item(sym::Vec, adt.did()) {
        return None;
    }
    let branch = predecessor(body, failure)?;
    let site = predecessor(body, branch)?;
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        ..
    } = &body.basic_blocks[site].terminator().kind
    else {
        return None;
    };
    let TyKind::FnDef(shrink, _) = func.ty(body, tcx).kind() else {
        return None;
    };
    if !item(tcx, *shrink, "shrink")
        || *next != branch
        || args.len() != 3
        || !tcx.is_mir_available(*shrink)
    {
        return None;
    }
    let [(flag, Rvalue::Discriminant(result))] = assignments(body, branch)[..] else {
        return None;
    };
    let TerminatorKind::SwitchInt { discr, targets } = &body.basic_blocks[branch].terminator().kind
    else {
        return None;
    };
    let [(error, Rvalue::Use(payload, _))] = assignments(body, failure)[..] else {
        return None;
    };
    let TerminatorKind::Call {
        args: failure_args, ..
    } = &body.basic_blocks[failure].terminator().kind
    else {
        return None;
    };
    let field = payload.place()?;
    if result != destination
        || discr.place() != Some(*flag)
        || targets.target_for_value(1) != failure
        || failure_args.len() != 1
        || failure_args[0].node.place() != Some(*error)
        || field.local != destination.as_local()?
        || !matches!(field.projection[..],[mir::ProjectionElem::Downcast(_,v),mir::ProjectionElem::Field(f,_)] if v.as_usize()==1 && f.as_usize()==0)
    {
        return None;
    }

    // Vec passes its current length to the raw buffer only under cap > len.
    let [(len, Rvalue::Use(src, _)), (buf, Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, raw))] =
        assignments(body, site)[..]
    else {
        return None;
    };
    let length = src.place()?;
    if length.local != vector
        || !matches!(length.projection[..],[mir::ProjectionElem::Field(i,_)] if adt.non_enum_variant().fields[i].name.as_str()=="len")
        || raw.local != vector
        || args[0].node.place() != Some(*buf)
        || args[1].node.place() != Some(*len)
    {
        return None;
    }
    let guard = predecessor(body, site)?;
    let [(tmp, Rvalue::Use(copy, _)), (cond, Rvalue::BinaryOp(mir::BinOp::Gt, values))] =
        assignments(body, guard)[..]
    else {
        return None;
    };
    let TerminatorKind::SwitchInt { discr, targets } = &body.basic_blocks[guard].terminator().kind
    else {
        return None;
    };
    if copy.place() != Some(length)
        || values.1.place() != Some(*tmp)
        || discr.place() != Some(*cond)
        || targets.target_for_value(1) != site
        || targets.target_for_value(0) == site
    {
        return None;
    }
    // Both ways to obtain the capacity must refer to this buffer.
    // For zero-sized elements the capacity is usize::MAX.
    let capacity = values.0.place()?;
    let incoming = &body.basic_blocks.predecessors()[guard];
    if incoming.len() != 2 {
        return None;
    }
    for &arm in incoming {
        match assignments(body, arm)[..] {
            [(out, Rvalue::Use(Operand::Constant(c), _))]
                if *out == capacity
                    && c.const_.try_eval_bits(tcx, body.typing_env(tcx))?
                        == tcx.data_layout.pointer_size().unsigned_int_max() => {}
            [(slot, Rvalue::Use(op, _)), (out, Rvalue::Cast(mir::CastKind::Transmute, val, _))]
                if *out == capacity && val.place() == Some(*slot) =>
            {
                let source = op.place()?;
                let (last, prefix) = source.projection.split_last()?;
                if source.local != raw.local || prefix != &raw.projection[..] {
                    return None;
                }
                let TyKind::Adt(buffer, _) = raw.ty(body, tcx).ty.kind() else {
                    return None;
                };
                if !matches!(last, mir::ProjectionElem::Field(i, _) if buffer.non_enum_variant().fields[*i].name.as_str() == "cap")
                {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let inner = tcx.optimized_mir(*shrink);
    let mut called = false;
    for block in inner.basic_blocks.iter() {
        if block
            .statements
            .iter()
            .any(|s| matches!(&s.kind,StatementKind::Assign(a) if a.0.local==mir::RETURN_PLACE))
        {
            return None;
        }
        if let TerminatorKind::Call {
            func,
            destination,
            target: Some(_),
            args,
            ..
        } = &block.terminator().kind
        {
            let TyKind::FnDef(unchecked, _) = func.ty(inner, tcx).kind() else {
                return None;
            };
            if destination.as_local() != Some(mir::RETURN_PLACE)
                || args.len() != 3
                || !args
                    .iter()
                    .enumerate()
                    .all(|(i, a)| local(&a.node) == Some(Local::from_usize(i + 1)))
            {
                return None;
            }
            allocation_only(tcx, *unchecked)?;
            called = true;
        }
    }
    called.then_some(())
}
