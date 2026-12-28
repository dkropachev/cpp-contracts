//! Capture callback construction and use before inlining.  A declaration
//! or a reified function alone does not close a later indirect call.
use super::*;
use rustc_middle::mir::{AggregateKind, CastKind, Statement};
use rustc_middle::ty::adjustment::PointerCoercion;

fn mode(ty: Ty<'_>) -> &'static str {
    match ty.kind() {
        TyKind::Ref(_, _, m) if m.is_mut() => "unique",
        TyKind::Ref(..) => "shared",
        _ => "value",
    }
}

fn operand<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, op: &Operand<'tcx>) -> Json {
    Json::obj(vec![
        ("mode", Json::Str(mode(op.ty(body, tcx)).into())),
        ("type", Json::Str(op.ty(body, tcx).to_string())),
        (
            "value",
            effects::exit_operand(tcx, body, op, false).unwrap_or(Json::Null),
        ),
    ])
}

// Demand the actual conversion immediately before the use. Searching
// backwards for a matching item would ignore reassignment or aliasing.
fn reified<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    stmts: &[Statement<'tcx>],
    op: &Operand<'tcx>,
) -> Option<Json> {
    let local = op.place()?.as_local()?;
    let last = stmts
        .iter()
        .rev()
        .find(|stmt| !matches!(&stmt.kind, StatementKind::StorageDead(other) if *other != local))?;
    let StatementKind::Assign(a) = &last.kind else {
        return None;
    };
    let (dest, Rvalue::Cast(CastKind::PointerCoercion(cast, _), value, ty)) = &**a else {
        return None;
    };
    if dest.as_local()? != local || *ty != op.ty(body, tcx) {
        return None;
    }
    let (def, args) = match (cast, value.ty(body, tcx).kind()) {
        (PointerCoercion::ReifyFnPointer(Safety::Safe), TyKind::FnDef(def, args))
            if tcx.trait_of_assoc(*def).is_none() =>
        {
            (*def, format!("{args:?}"))
        }
        (PointerCoercion::ClosureFnPointer(Safety::Safe), TyKind::Closure(def, args)) => {
            (*def, format!("{args:?}"))
        }
        _ => return None,
    };
    Some(Json::obj(vec![
        ("id", Json::Str(id(tcx, def))),
        ("name", Json::Str(name(tcx, def))),
        ("args", Json::Str(args)),
    ]))
}

pub(super) fn call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    block: BasicBlock,
) -> Vec<(&'static str, Json)> {
    let data = &body.basic_blocks[block];
    let (func, args) = match &data.terminator().kind {
        TerminatorKind::Call { func, args, .. } | TerminatorKind::TailCall { func, args, .. } => {
            (func, args)
        }
        _ => unreachable!(),
    };
    let mut fields = vec![];
    match *func.ty(body, tcx).kind() {
        TyKind::FnDef(def, subst) if tcx.trait_of_assoc(def).is_some() => {
            fields.push((
                "dispatch",
                Json::Str(format!("{} {subst:?}", name(tcx, def))),
            ));
            let receiver = if tcx.associated_item(def).is_method() {
                operand(tcx, body, &args[0].node)
            } else {
                Json::Null
            };
            fields.push(("receiver", receiver));
        }
        TyKind::FnPtr(..) => {
            fields.push(("pointer", operand(tcx, body, func)));
            fields.push((
                "reified",
                reified(tcx, body, &data.statements, func).unwrap_or(Json::Null),
            ));
        }
        _ => (),
    }
    let mut pointers = vec![];
    let mut closures = vec![];
    for (i, arg) in args.iter().enumerate() {
        if let TyKind::Closure(def, _) = arg.node.ty(body, tcx).kind() {
            closures.push(Json::obj(vec![
                ("argument", Json::Uint(i as u128)),
                ("target", Json::Str(id(tcx, *def))),
                ("closure", operand(tcx, body, &arg.node)),
            ]));
        }
        if matches!(arg.node.ty(body, tcx).kind(), TyKind::FnPtr(..)) {
            pointers.push(Json::obj(vec![
                ("argument", Json::Uint(i as u128)),
                ("pointer", operand(tcx, body, &arg.node)),
                (
                    "reified",
                    reified(tcx, body, &data.statements, &arg.node).unwrap_or(Json::Null),
                ),
            ]));
        }
    }
    if !closures.is_empty() {
        fields.push(("closures", Json::Arr(closures)))
    }
    if !pointers.is_empty() {
        fields.push(("pointers", Json::Arr(pointers)))
    }
    fields
}

// Only associate a borrowed local with a capture within an uninterrupted
// sequence of reborrows. A source name is diagnostic, never an identity.
fn borrow<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    stmts: &[Statement<'tcx>],
    op: &Operand<'tcx>,
) -> Option<Json> {
    let local = op.place()?.as_local()?;
    for stmt in stmts.iter().rev() {
        match &stmt.kind {
            StatementKind::StorageLive(l) if *l != local => continue,
            StatementKind::Assign(a) => {
                let (dest, Rvalue::Ref(_, _, p)) = &**a else {
                    return None;
                };
                if dest.as_local()? == local {
                    let projection = match p.projection.as_ref() {
                        [] => Json::Null,
                        [Deref, mir::ProjectionElem::Downcast(_, v), mir::ProjectionElem::Field(field, _)] => {
                            Json::Arr(vec![
                                Json::Uint(v.index() as u128),
                                Json::Uint(field.index() as u128),
                            ])
                        }
                        _ => return None,
                    };
                    // These direct writes are observations, not a uniqueness
                    // or alias analysis. Keep unsupported writes visible.
                    let writes = body
                        .basic_blocks
                        .iter()
                        .flat_map(|bb| &bb.statements)
                        .filter_map(|stmt| {
                            let StatementKind::Assign(pair) = &stmt.kind else {
                                return None;
                            };
                            if pair.0 != *p {
                                return None;
                            }
                            Some(match &pair.1 {
                                Rvalue::Use(..) => effects::exit_value(tcx, body, &pair.1, false)
                                    .unwrap_or(Json::Null),
                                _ => Json::Null,
                            })
                        })
                        .collect();
                    let names = body
                        .var_debug_info
                        .iter()
                        .filter_map(|info| {
                            let mir::VarDebugInfoContents::Place(place) = info.value else {
                                return None;
                            };
                            (place == *p).then(|| Json::Str(info.name.to_string()))
                        })
                        .collect();
                    return Some(Json::obj(vec![
                        ("local", Json::Uint(p.local.index() as u128)),
                        ("variant_field", projection),
                        ("writes", Json::Arr(writes)),
                        ("names", Json::Arr(names)),
                    ]));
                }
            }
            _ => return None,
        }
    }
    None
}

pub(super) fn captures<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    number: usize,
    rows: &mut Vec<Json>,
) {
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (index, stmt) in data.statements.iter().enumerate() {
            let StatementKind::Assign(a) = &stmt.kind else {
                continue;
            };
            let (dest, Rvalue::Aggregate(kind, values)) = &**a else {
                continue;
            };
            let def = match **kind {
                AggregateKind::Closure(def, _)
                | AggregateKind::Coroutine(def, _)
                | AggregateKind::CoroutineClosure(def, _) => def,
                _ => continue,
            };
            rows.push(Json::obj(vec![
                ("body", Json::Uint(number as u128)),
                ("block", Json::Uint(block.as_u32() as u128)),
                ("statement", Json::Uint(index as u128)),
                (
                    "borrows",
                    Json::Arr(
                        values
                            .iter()
                            .map(|value| {
                                borrow(tcx, body, &data.statements[..index], value)
                                    .unwrap_or(Json::Null)
                            })
                            .collect(),
                    ),
                ),
                ("source", span_to_json(tcx, stmt.source_info.span)),
                ("target", Json::Str(id(tcx, def))),
                ("destination", Json::Str(format!("{dest:?}"))),
                (
                    "fields",
                    Json::Arr(values.iter().map(|v| operand(tcx, body, v)).collect()),
                ),
            ]));
        }
    }
}

// Only straight-line enum constructors and indirect adapters. Follow
// normal successor edges explicitly. No projected writes, loop, second
// call, cleanup on unwind, assertion, destructor or unknown operation.
pub(super) fn linear<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    if !matches!(body.return_ty().kind(), TyKind::Adt(d, _) if d.is_enum()) {
        return None;
    }
    let mut program = vec![];
    let mut called = false;
    let mut next = mir::START_BLOCK;
    let mut seen = HashSet::new();
    loop {
        if !seen.insert(next) {
            return None;
        }
        let data = &body.basic_blocks[next];
        if data.is_cleanup {
            return None;
        }
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    program.push(Json::obj(vec![("clear", Json::Uint(l.index() as u128))]))
                }
                StatementKind::Nop => (),
                StatementKind::Assign(a) => {
                    let value = match &a.1 {
                        Rvalue::Use(..) | Rvalue::Aggregate(..) => {
                            effects::exit_value(tcx, body, &a.1, false)?
                        }
                        Rvalue::CopyForDeref(place) => {
                            effects::exit_operand(tcx, body, &Operand::Copy(*place), false)?
                        }
                        _ => return None,
                    };
                    program.push(Json::obj(vec![
                        ("dest", Json::Uint(a.0.as_local()?.index() as u128)),
                        ("value", value),
                    ]));
                }
                _ => return None,
            }
        }
        match &data.terminator().kind {
            TerminatorKind::Return => break,
            TerminatorKind::Goto { target } => next = *target,
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                unwind: UnwindAction::Continue,
                ..
            } if !called && matches!(func.ty(body, tcx).kind(), TyKind::FnPtr(..)) => {
                called = true;
                program.push(Json::obj(vec![
                    ("block", Json::Uint(next.index() as u128)),
                    ("dest", Json::Uint(destination.as_local()?.index() as u128)),
                    ("call", effects::exit_operand(tcx, body, func, false)?),
                    (
                        "args",
                        Json::Arr(
                            args.iter()
                                .map(|a| effects::exit_operand(tcx, body, &a.node, false))
                                .collect::<Option<_>>()?,
                        ),
                    ),
                ]));
                next = *target;
            }
            _ => return None,
        }
    }
    Some(Json::obj(vec![
        (
            "arguments",
            Json::Arr(
                body.args_iter()
                    .map(|l| Json::Str(body.local_decls[l].ty.to_string()))
                    .collect(),
            ),
        ),
        ("program", Json::Arr(program)),
    ]))
}
