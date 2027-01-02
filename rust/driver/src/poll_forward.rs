//! A safe wrapper may forward its receiver's field to another Future::poll.
//! Accept only straight-line normal control flow with one fresh assignment
//! and a direct, resolved call per step. Unwind stays a separate obligation.
use super::*;
use mir::ProjectionElem::{Deref, Field};
use rustc_span::{def_id::DefId, Symbol};

struct Step<'a, 'tcx> {
    local: Local,
    value: &'a Rvalue<'tcx>,
    method: DefId,
    implementation: DefId,
    args: Vec<Local>,
    result: Local,
    next: BasicBlock,
}

fn moved(arg: &Operand<'_>) -> Option<Local> {
    let Operand::Move(place) = arg else {
        return None;
    };
    place.as_local()
}

fn statements<'a, 'tcx>(
    block: &'a mir::BasicBlockData<'tcx>,
) -> impl Iterator<Item = &'a StatementKind<'tcx>> {
    block.statements.iter().map(|s| &s.kind).filter(|s| {
        !matches!(
            s,
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop
        )
    })
}

fn step<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    bb: BasicBlock,
    written: &mut HashSet<Local>,
) -> Option<Step<'a, 'tcx>> {
    let data = &body.basic_blocks[bb];
    let mut stmts = statements(data);
    let StatementKind::Assign(assign) = stmts.next()? else {
        return None;
    };
    let local = assign.0.as_local()?;
    if data.is_cleanup
        || stmts.next().is_some()
        || local == mir::RETURN_PLACE
        || !written.insert(local)
    {
        return None;
    }
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        ..
    } = &data.terminator().kind
    else {
        return None;
    };
    let result = destination.as_local()?;
    if !written.insert(result) {
        return None;
    }
    let TyKind::FnDef(method, types) = *func.ty(body, tcx).kind() else {
        return None;
    };
    let env = ty::TypingEnv::post_analysis(tcx, body.source.def_id());
    let instance = ty::Instance::try_resolve(tcx, env, method, types.skip_binder()).ok()??;
    let ty::InstanceKind::Item(implementation) = instance.def else {
        return None;
    };
    Some(Step {
        local,
        value: &assign.1,
        method,
        implementation,
        args: args.iter().map(|a| moved(&a.node)).collect::<Option<_>>()?,
        result,
        next: *next,
    })
}

// Identify inherent methods on the compiler's lang-item type, never an
// extension trait, a same-named type, or a call through a function pointer.
fn inherent(tcx: TyCtxt<'_>, method: DefId, owner: DefId, name: &str) -> bool {
    method.krate == owner.krate
        && tcx.opt_associated_item(method).is_some()
        && tcx.trait_of_assoc(method).is_none()
        && tcx
            .impl_of_assoc(method)
            .is_some_and(|id| tcx.inherent_impls(owner).contains(&id))
        && tcx.item_name(method).as_str() == name
}

pub(super) fn capture<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let poll = tcx.lang_items().future_poll_fn()?;
    if body.arg_count != 2
        || tcx
            .opt_associated_item(body.source.def_id())?
            .trait_item_def_id()?
            != poll
    {
        return None;
    }
    let pin = tcx.lang_items().pin_type()?;
    let receiver = Local::arg(0);
    let context = Local::arg(1);
    let mut written = HashSet::from([receiver, context]);
    let mut steps = vec![mir::START_BLOCK];
    let root = step(tcx, body, mir::START_BLOCK, &mut written)?;
    if root.args != [root.local] || root.implementation.krate != pin.krate {
        return None;
    }
    let by_pin = match root.value {
        Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p) => {
            p.as_local() == Some(receiver)
                && tcx.is_diagnostic_item(Symbol::intern("deref_mut_method"), root.method)
        }
        Rvalue::Use(op, _) => moved(op)? == receiver && inherent(tcx, root.method, pin, "get_mut"),
        _ => false,
    };
    let TyKind::Ref(_, wrapper, mode) = *body.local_decls[root.result].ty.kind() else {
        return None;
    };
    let TyKind::Adt(wrapper, _) = *wrapper.kind() else {
        return None;
    };
    if !by_pin || !mode.is_mut() || !wrapper.is_struct() {
        return None;
    }

    steps.push(root.next);
    let project = step(tcx, body, root.next, &mut written)?;
    let Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, place) = project.value else {
        return None;
    };
    let [Deref, Field(field, ty)] = place.projection.as_ref() else {
        return None;
    };
    let TyKind::Adt(state, _) = *ty.kind() else {
        return None;
    };
    if !state.is_enum()
        || place.local != root.result
        || project.args != [project.local]
        || !inherent(tcx, project.method, pin, "new")
    {
        return None;
    }

    steps.push(project.next);
    let inner = step(tcx, body, project.next, &mut written)?;
    let Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, cx) = inner.value else {
        return None;
    };
    if cx.local != context
        || !matches!(cx.projection.as_ref(), [Deref])
        || inner.args != [project.result, inner.local]
        || inner.method != poll
        || tcx
            .opt_associated_item(inner.implementation)?
            .trait_item_def_id()?
            != poll
    {
        return None;
    }

    // map_err only preserves the tag under the standard library contract.
    // The mapper must have no captured references into the wrapper.
    let (ret, map_err) = if inner.result == mir::RETURN_PLACE {
        (inner.next, Json::Null)
    } else {
        steps.push(inner.next);
        let map = step(tcx, body, inner.next, &mut written)?;
        let Rvalue::Aggregate(kind, captures) = map.value else {
            return None;
        };
        let TyKind::Adt(output, types) = *body.local_decls[inner.result].ty.kind() else {
            return None;
        };
        let result = tcx.parent(tcx.lang_items().result_ok_variant()?);
        if !matches!(**kind, mir::AggregateKind::Closure(..))
            || !captures.is_empty()
            || map.args != [inner.result, map.local]
            || map.result != mir::RETURN_PLACE
            || output.did() != tcx.lang_items().poll()?
            || !matches!(types.type_at(0).kind(), TyKind::Adt(adt, _) if adt.did() == result)
            || !inherent(tcx, map.method, output.did(), "map_err")
        {
            return None;
        }
        (map.next, cleanup::block(inner.next))
    };
    steps.push(ret);
    let exit = &body.basic_blocks[ret];
    if exit.is_cleanup
        || statements(exit).next().is_some()
        || !matches!(exit.terminator().kind, TerminatorKind::Return)
    {
        return None;
    }

    let callee = inner.implementation;
    Some(Json::obj(vec![
        ("wrapper", Json::Str(coverage::id(tcx, wrapper.did()))),
        ("state", Json::Str(coverage::id(tcx, state.did()))),
        ("field", Json::Uint(field.index() as u128)),
        ("poll_block", cleanup::block(project.next)),
        ("callee", Json::Str(coverage::id(tcx, callee))),
        ("provider", Json::Str(origins::safety_provider(tcx, callee))),
        ("map_err_block", map_err),
        (
            "steps",
            Json::Arr(steps.into_iter().map(cleanup::block).collect()),
        ),
    ]))
}
