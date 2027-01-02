//! Total traces for small ownership protocols. A trace spans a whole MIR
//! body. An unrecognized statement, callee, projection or exit rejects it.
use super::*;
use mir::ProjectionElem::{Deref, Field};
use mir::UnwindAction;
use rustc_span::def_id::DefId;

fn hash(tcx: TyCtxt<'_>, id: DefId) -> Json {
    Json::Str(tcx.def_path_hash(id).0.to_string())
}

fn index(i: usize) -> Json {
    Json::Uint(i as u128)
}

type Assignment<'a, 'tcx> = (Place<'tcx>, &'a Rvalue<'tcx>);

fn assignments<'a, 'tcx>(
    body: &'a Body<'tcx>,
    bb: BasicBlock,
) -> Option<Vec<Assignment<'a, 'tcx>>> {
    let mut result = Vec::new();
    for stmt in &body.basic_blocks[bb].statements {
        match &stmt.kind {
            StatementKind::Nop | StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => {}
            StatementKind::Assign(pair) => result.push((pair.0, &pair.1)),
            _ => return None,
        }
    }
    Some(result)
}

fn unit((dest, rhs): &Assignment<'_, '_>) -> bool {
    dest.as_local() == Some(mir::RETURN_PLACE)
        && matches!(rhs, Rvalue::Use(Operand::Constant(c), _) if c.const_.ty().is_unit())
}

fn deref(place: &Place<'_>) -> Option<Local> {
    matches!(place.projection.as_ref(), [Deref]).then_some(place.local)
}

fn scalar(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), TyKind::Uint(_) | TyKind::Int(_) | TyKind::Bool)
}

fn write((dest, rhs): &Assignment<'_, '_>) -> Option<Local> {
    matches!(rhs, Rvalue::Use(Operand::Constant(c), _) if scalar(c.const_.ty())).then_some(())?;
    deref(dest)
}

fn read((dest, rhs): &Assignment<'_, '_>) -> Option<Local> {
    let Rvalue::Use(Operand::Copy(src), _) = rhs else {
        return None;
    };
    (dest.as_local()? == mir::RETURN_PLACE).then_some(())?;
    deref(src)
}

fn guard<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<(DefId, Ty<'tcx>)> {
    let TyKind::Adt(adt, args) = *ty.kind() else {
        return None;
    };
    if !adt.is_struct()
        || !adt.did().is_local()
        || args.types().next().is_some()
        || args.consts().next().is_some()
        || adt.non_enum_variant().fields.len() != 1
    {
        return None;
    }
    let field = adt
        .non_enum_variant()
        .fields
        .iter()
        .next()?
        .ty(tcx, args)
        .skip_norm_wip();
    let TyKind::Ref(_, inner, mode) = *field.kind() else {
        return None;
    };
    let id = adt.destructor(tcx)?.did;
    (mode.is_mut() && scalar(inner) && id.is_local()).then_some((id, inner))
}

fn layout<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Json> {
    let data = tcx
        .layout_of(ty::TypingEnv::fully_monomorphized().as_query_input(ty))
        .ok()?;
    Some(Json::obj(vec![
        ("ty", Json::Str(ty.to_string())),
        ("size", Json::Uint(data.size.bytes().into())),
        ("align", Json::Uint(data.align.abi.bytes().into())),
    ]))
}

fn single<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: LocalDefId,
    body: &Body<'tcx>,
    ty: Ty<'tcx>,
) -> Option<Json> {
    if body.arg_count != 1
        || body.basic_blocks.len() != 1
        || !matches!(
            body.basic_blocks[mir::START_BLOCK].terminator().kind,
            TerminatorKind::Return
        )
    {
        return None;
    }
    let steps = assignments(body, mir::START_BLOCK)?;
    let (kind, target, pointer) = match steps.as_slice() {
        [store, ret] if scalar(ty) && unit(ret) && write(store)?.index() == 1 => ("store", ty, 1),
        [(p, Rvalue::RawPtr(mir::RawPtrKind::Mut, src)), store, load]
            if scalar(ty)
                && deref(src)?.index() == 1
                && p.as_local()?.index() > 1
                && write(store)? == p.local
                && read(load)? == p.local =>
        {
            ("raw", ty, p.local.index())
        }
        [(p, Rvalue::CopyForDeref(src) | Rvalue::Use(Operand::Copy(src), _)), store, ret]
            if src.local.index() == 1
                && p.as_local()?.index() > 1
                && write(store)? == p.local
                && matches!(src.projection.as_ref(), [Deref, Field(f, _)] if f.index() == 0)
                && unit(ret) =>
        {
            let (drop, inner) = guard(tcx, ty)?;
            (drop == id.to_def_id()).then_some(())?;
            ("destructor", inner, p.local.index())
        }
        _ => return None,
    };
    Some(Json::obj(vec![
        ("kind", Json::Str(kind.into())),
        ("layout", layout(tcx, target)?),
        ("pointer", index(pointer)),
    ]))
}

fn reborrow<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, ty: Ty<'tcx>) -> Option<Json> {
    if !scalar(ty) || body.arg_count != 1 || body.basic_blocks.len() != 2 {
        return None;
    }
    let entry = &body.basic_blocks[mir::START_BLOCK];
    let TerminatorKind::Call {
        func,
        args,
        target: Some(next),
        unwind: UnwindAction::Continue,
        ..
    } = &entry.terminator().kind
    else {
        return None;
    };
    let TyKind::FnDef(id, subst) = *func.ty(body, tcx).kind() else {
        return None;
    };
    if !id.is_local()
        || subst.skip_binder().types().next().is_some()
        || subst.skip_binder().consts().next().is_some()
        || tcx.trait_of_assoc(id).is_some()
        || args.len() != 1
        || body.return_ty() != ty
    {
        return None;
    }
    let Operand::Move(arg) = args[0].node else {
        return None;
    };
    let mut loans = Vec::new();
    for (dest, rhs) in assignments(body, mir::START_BLOCK)? {
        let Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, src) = rhs else {
            return None;
        };
        loans.push(Json::obj(vec![
            ("parent", index(deref(src)?.index())),
            ("child", index(dest.as_local()?.index())),
        ]));
    }
    let tail = assignments(body, *next)?;
    if tail.len() != 1
        || !matches!(
            body.basic_blocks[*next].terminator().kind,
            TerminatorKind::Return
        )
    {
        return None;
    }
    Some(Json::obj(vec![
        ("kind", Json::Str("call".into())),
        ("layout", layout(tcx, ty)?),
        ("loans", Json::Arr(loans)),
        ("argument", index(arg.as_local()?.index())),
        ("callee", hash(tcx, id)),
        ("return_block", index(next.index())),
        ("read", index(read(&tail[0])?.index())),
    ]))
}

// Only follow unconditional chains of empty blocks after destruction.
// A second call/drop, cycle, abort or different exit has no derivation.
fn finish(body: &Body<'_>, mut bb: BasicBlock, cleanup: bool) -> Option<Json> {
    let mut path = Vec::new();
    loop {
        let node = &body.basic_blocks[bb];
        if path.len() >= body.basic_blocks.len()
            || node.is_cleanup != cleanup
            || !assignments(body, bb)?.is_empty()
        {
            return None;
        }
        path.push(index(bb.index()));
        match node.terminator().kind {
            TerminatorKind::Goto { target } => bb = target,
            TerminatorKind::Return if !cleanup => break,
            TerminatorKind::UnwindResume if cleanup => break,
            _ => return None,
        }
    }
    Some(Json::Arr(path))
}

fn drop_arm(body: &Body<'_>, bb: BasicBlock, cleanup: bool) -> Option<Json> {
    let node = &body.basic_blocks[bb];
    let TerminatorKind::Drop {
        place,
        target,
        unwind,
        ..
    } = node.terminator().kind
    else {
        return None;
    };
    let steps = assignments(body, bb)?;
    if node.is_cleanup != cleanup
        || !(steps.is_empty() || (!cleanup && steps.len() == 1 && unit(&steps[0])))
    {
        return None;
    }
    let exceptional = match unwind {
        UnwindAction::Cleanup(other) if !cleanup => finish(body, other, true)?,
        UnwindAction::Terminate(_) if cleanup => Json::Str("terminate".into()),
        UnwindAction::Continue if !cleanup => Json::Str("resume".into()),
        _ => return None,
    };
    Some(Json::obj(vec![
        ("block", index(bb.index())),
        ("owner", index(place.as_local()?.index())),
        ("exit", finish(body, target, cleanup)?),
        ("destructor_unwind", exceptional),
    ]))
}

// Validate the complete suffix shared by stack guards and heap handles.
// Handle moves are between locals of the same compiler type, never through
// a projection into the pointee. Both callback exits must destroy the owner.
fn owner_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    first: Place<'tcx>,
    steps: &[Assignment<'_, 'tcx>],
    mut fields: Vec<(&str, Json)>,
) -> Option<Json> {
    if body.arg_count != 2
        || !body.return_ty().is_unit()
        || !matches!(
            body.local_decls[Local::from_usize(2)].ty.kind(),
            TyKind::FnPtr(..)
        )
    {
        return None;
    }
    let TerminatorKind::Call {
        func: Operand::Move(called),
        args,
        destination,
        target: Some(next),
        unwind: UnwindAction::Cleanup(exception),
        ..
    } = &body.basic_blocks[bb].terminator().kind
    else {
        return None;
    };
    let [transfers @ .., (callback, Rvalue::Use(Operand::Copy(param), _))] = steps else {
        return None;
    };
    if !args.is_empty()
        || !destination.ty(body, tcx).ty.is_unit()
        || param.as_local()?.index() != 2
        || called.as_local()? != callback.as_local()?
    {
        return None;
    }
    let owner_ty = first.ty(body, tcx).ty;
    let mut moves = vec![];
    for (dest, rhs) in transfers {
        let Rvalue::Use(Operand::Move(from), _) = rhs else {
            return None;
        };
        if dest.ty(body, tcx).ty != owner_ty {
            return None;
        }
        moves.push(Json::obj(vec![
            ("from", index(from.as_local()?.index())),
            ("to", index(dest.as_local()?.index())),
        ]));
    }
    fields.extend([
        ("callback", index(bb.index())),
        ("owner", index(first.as_local()?.index())),
        ("moves", Json::Arr(moves)),
        ("normal", drop_arm(body, *next, false)?),
        ("unwind", drop_arm(body, *exception, true)?),
    ]);
    Some(Json::obj(fields))
}

fn guarded<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, ty: Ty<'tcx>) -> Option<Json> {
    let steps = assignments(body, mir::START_BLOCK)?;
    let [(loan, Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, src)), (first, Rvalue::Aggregate(_, fields)), rest @ ..] =
        steps.as_slice()
    else {
        return None;
    };
    let (drop, inner) = guard(tcx, first.ty(body, tcx).ty)?;
    if inner != ty
        || deref(src)?.index() != 1
        || fields.len() != 1
        || !matches!(fields.iter().next()?,Operand::Move(p) if p.as_local() == loan.as_local() && loan.as_local().is_some())
    {
        return None;
    }
    owner_path(
        tcx,
        body,
        mir::START_BLOCK,
        *first,
        rest,
        vec![
            ("kind", Json::Str("guard".into())),
            ("layout", layout(tcx, ty)?),
            ("loan", index(loan.as_local()?.index())),
            ("destructor", hash(tcx, drop)),
        ],
    )
}

// A successful construction returns the unique handle. Allocation,
// initialization and the sysroot destructor remain explicit premises.
fn heap<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, ty: Ty<'tcx>) -> Option<Json> {
    let entry = &body.basic_blocks[mir::START_BLOCK];
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        unwind: UnwindAction::Continue,
        ..
    } = &entry.terminator().kind
    else {
        return None;
    };
    let TyKind::FnDef(method, _) = *func.ty(body, tcx).kind() else {
        return None;
    };
    let box_id = tcx.lang_items().owned_box()?;
    let receiver = tcx
        .type_of(tcx.impl_of_assoc(method)?)
        .instantiate_identity()
        .skip_norm_wip();
    if ty.has_non_region_param()
        || ty.has_aliases()
        || ty.needs_drop(tcx, body.typing_env(tcx))
        || !matches!(receiver.kind(),TyKind::Adt(adt,_) if adt.did()==box_id)
        || tcx.trait_of_assoc(method).is_some()
        || method.krate != box_id.krate
        || args.len() != 1
    {
        return None;
    }
    let handle = destination.ty(body, tcx).ty;
    let (boxed, pinned) = match (tcx.item_name(method).as_str(), handle.kind()) {
        ("new", _) => (handle, false),
        ("pin", TyKind::Adt(adt, types)) if Some(adt.did()) == tcx.lang_items().pin_type() => {
            (types.types().next()?, true)
        }
        _ => return None,
    };
    let TyKind::Adt(adt, types) = *boxed.kind() else {
        return None;
    };
    if adt.did() != box_id || types.types().next()? != ty {
        return None;
    }
    let steps = assignments(body, mir::START_BLOCK)?;
    let [(temp, Rvalue::Use(Operand::Copy(source) | Operand::Move(source), _))] = steps.as_slice()
    else {
        return None;
    };
    if temp.as_local()?.index() <= body.arg_count
        || source.as_local()?.index() != 1
        || !matches!(args[0].node,Operand::Move(p) if p==*temp)
    {
        return None;
    }
    owner_path(
        tcx,
        body,
        *next,
        *destination,
        &assignments(body, *next)?,
        vec![
            ("kind", Json::Str("heap".into())),
            ("layout", layout(tcx, ty)?),
            ("pinned", Json::Bool(pinned)),
            ("constructor", hash(tcx, method)),
            ("boxed", hash(tcx, box_id)),
            ("drop_glue", hash(tcx, tcx.lang_items().drop_glue_fn()?)),
        ],
    )
}

// Storage markers apply to the handles. The referents of accepted traces
// are the entry argument or a heap allocation, never a stack temporary.
// Preserve the markers separately for auditing the loan and move sites.
pub(super) fn capture<'tcx>(tcx: TyCtxt<'tcx>, id: LocalDefId, body: &Body<'tcx>) -> Option<Json> {
    let Json::Obj(mut trace) = protocol(tcx, id, body)? else {
        return None;
    };
    let mut storage = Vec::new();
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        for (i, stmt) in block.statements.iter().enumerate() {
            let (local, live) = match stmt.kind {
                StatementKind::StorageLive(local) => (local, true),
                StatementKind::StorageDead(local) => (local, false),
                _ => continue,
            };
            storage.push(Json::obj(vec![
                ("block", index(bb.index())),
                ("step", index(i)),
                ("local", index(local.index())),
                ("live", Json::Bool(live)),
            ]));
        }
    }
    trace.insert("storage".into(), Json::Arr(storage));
    Some(Json::Obj(trace))
}

fn protocol<'tcx>(tcx: TyCtxt<'tcx>, id: LocalDefId, body: &Body<'tcx>) -> Option<Json> {
    if body.arg_count == 0 {
        return None;
    }
    let first = body.local_decls[Local::from_usize(1)].ty;
    let TyKind::Ref(_, target, mode) = *first.kind() else {
        return heap(tcx, body, first);
    };
    if mode.is_mut() {
        single(tcx, id, body, target)
            .or_else(|| reborrow(tcx, body, target))
            .or_else(|| guarded(tcx, body, target))
    } else {
        publication(tcx, body, target)
    }
}

// A core inherent method on the typed Atomic<T> field of the first argument.
// Source spellings and imported aliases cannot establish the identity.
fn atomic_access<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    store: bool,
    flag: bool,
) -> Option<(BasicBlock, Local, Json)> {
    let entry = &body.basic_blocks[bb];
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        unwind: UnwindAction::Continue,
        ..
    } = &entry.terminator().kind
    else {
        return None;
    };
    let TyKind::FnDef(method, _) = *func.ty(body, tcx).kind() else {
        return None;
    };
    let implementation = tcx
        .type_of(tcx.impl_of_assoc(method)?)
        .instantiate_identity()
        .skip_norm_wip();
    if method.krate != tcx.lang_items().drop_trait()?.krate
        || tcx.trait_of_assoc(method).is_some()
        || tcx.item_name(method).as_str() != if store { "store" } else { "load" }
        || args.len() != if store { 3 } else { 2 }
    {
        return None;
    }
    let steps = assignments(body, bb)?;
    let [(receiver, Rvalue::Ref(_, mir::BorrowKind::Shared, place)), value @ .., (order, Rvalue::Aggregate(kind, fields))] =
        steps.as_slice()
    else {
        return None;
    };
    let [Deref, Field(field, field_ty)] = place.projection.as_ref() else {
        return None;
    };
    let TyKind::Adt(atom, generics) = *field_ty.kind() else {
        return None;
    };
    let mir::AggregateKind::Adt(id, variant, ..) = **kind else {
        return None;
    };
    let payload = generics.types().next()?;
    if place.local.index() != 1
        || !matches!(implementation.kind(),TyKind::Adt(adt,_) if adt.did() == atom.did())
        || !tcx.is_diagnostic_item(rustc_span::Symbol::intern("Atomic"), atom.did())
        || !tcx.is_diagnostic_item(rustc_span::Symbol::intern("Ordering"), id)
        || !fields.is_empty()
        || !scalar(payload)
        || flag != (payload == tcx.types.bool)
        || !matches!(args[0].node,Operand::Move(p) if p==*receiver)
        || !matches!(args.last()?.node,Operand::Move(p) if p==*order)
        || receiver.as_local()?.index() <= body.arg_count
        || order.as_local()?.index() <= body.arg_count
    {
        return None;
    }
    if store && !flag {
        let [(temp, Rvalue::Use(Operand::Copy(arg), _))] = value else {
            return None;
        };
        if arg.as_local()?.index() != 2
            || temp.as_local()?.index() <= 2
            || !matches!(args[1].node,Operand::Move(p) if p==*temp)
        {
            return None;
        }
    } else if !value.is_empty() {
        return None;
    }
    if store && flag {
        let Operand::Constant(c) = &args[1].node else {
            return None;
        };
        if c.const_
            .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())?
            != 1
        {
            return None;
        }
    }
    let order_name = tcx.adt_def(id).variant(variant).name.to_string();
    Some((
        *next,
        destination.as_local()?,
        Json::obj(vec![
            ("block", index(bb.index())),
            ("field", index(field.index())),
            ("method", hash(tcx, method)),
            ("ordering", Json::Str(order_name)),
            ("ty", Json::Str(payload.to_string())),
        ]),
    ))
}

fn publication<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, ty: Ty<'tcx>) -> Option<Json> {
    let TyKind::Adt(adt, params) = *ty.kind() else {
        return None;
    };
    if !adt.is_struct()
        || !adt.did().is_local()
        || params.types().next().is_some()
        || params.consts().next().is_some()
    {
        return None;
    }
    let (kind, payload, flag, miss) = match body.arg_count {
        2 if body.return_ty().is_unit() => {
            let (next, _, data) = atomic_access(tcx, body, mir::START_BLOCK, true, false)?;
            let (end, _, publish) = atomic_access(tcx, body, next, true, true)?;
            let steps = assignments(body, end)?;
            if steps.len() != 1
                || !unit(&steps[0])
                || !matches!(
                    body.basic_blocks[end].terminator().kind,
                    TerminatorKind::Return
                )
            {
                return None;
            }
            ("publish", data, publish, Json::Null)
        }
        1 => {
            let (branch, temp, check) = atomic_access(tcx, body, mir::START_BLOCK, false, true)?;
            let TerminatorKind::SwitchInt {
                discr: Operand::Move(src),
                targets,
            } = &body.basic_blocks[branch].terminator().kind
            else {
                return None;
            };
            if !assignments(body, branch)?.is_empty()
                || src.as_local()? != temp
                || targets.iter().count() != 1
            {
                return None;
            }
            let miss = targets.target_for_value(0);
            let hit = targets.target_for_value(1);
            let (next, dest, data) = atomic_access(tcx, body, hit, false, false)?;
            if hit == miss || dest != mir::RETURN_PLACE {
                return None;
            }
            finish(body, next, false)?;
            let steps = assignments(body, miss)?;
            let [(dst, Rvalue::Use(Operand::Constant(_), _))] = steps.as_slice() else {
                return None;
            };
            if dst.as_local()? != mir::RETURN_PLACE {
                return None;
            }
            let TerminatorKind::Goto { target } = body.basic_blocks[miss].terminator().kind else {
                return None;
            };
            finish(body, target, false)?;
            ("consume", data, check, index(miss.index()))
        }
        _ => return None,
    };
    Some(Json::obj(vec![
        ("kind", Json::Str(kind.into())),
        ("object", hash(tcx, adt.did())),
        ("payload", payload),
        ("flag", flag),
        ("miss", miss),
    ]))
}
