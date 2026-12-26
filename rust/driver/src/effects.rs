//! Preserve the places, arguments and values used on normal MIR edges.
//! This is a structural observation, independent of scalar eligibility.
use super::*;
use mir::ProjectionElem::{Deref, Downcast, Field};

fn text(value: &str) -> Json {
    Json::Str(value.into())
}

fn index(value: usize) -> Json {
    Json::Uint(value as u128)
}

fn place<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, p: Place<'tcx>) -> Option<Json> {
    let mut path = vec![index(p.local.index())];
    for (prefix, elem) in p.iter_projections() {
        path.push(match elem {
            Deref => text("*"),
            Field(field, _) => {
                let parent = prefix.ty(body, tcx);
                if let TyKind::Adt(def, _) = parent.ty.kind() {
                    let variant = if def.is_enum() {
                        def.variant(parent.variant_index?)
                    } else if def.is_struct() {
                        def.non_enum_variant()
                    } else {
                        return None;
                    };
                    let name = variant.fields[field].name.as_str();
                    if name.parse::<usize>().is_ok() {
                        index(field.index())
                    } else {
                        text(&format!(".{name}"))
                    }
                } else {
                    index(field.index())
                }
            }
            Downcast(_, v) => {
                let TyKind::Adt(def, _) = prefix.ty(body, tcx).ty.kind() else {
                    return None;
                };
                text(def.variant(v).name.as_str())
            }
            _ => return None,
        });
    }
    Some(Json::Arr(path))
}

fn operand<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, op: &Operand<'tcx>) -> Option<Json> {
    match op {
        Operand::Copy(p) => Some(Json::obj(vec![("copy", place(tcx, body, *p)?)])),
        Operand::Move(p) => Some(Json::obj(vec![("move", place(tcx, body, *p)?)])),
        Operand::Constant(c) => {
            let ty = c.const_.ty();
            if ty == tcx.types.bool {
                return Some(Json::Bool(
                    c.const_
                        .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())?
                        != 0,
                ));
            }
            if ty.is_unit() {
                return Some(text("unit"));
            }
            if matches!(ty.kind(), TyKind::Ref(_, t, _) if t.is_str()) {
                return Some(text("string-literal"));
            }
            None
        }
        _ => None,
    }
}

fn value<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, expr: &Rvalue<'tcx>) -> Option<Json> {
    match expr {
        Rvalue::Use(op, _) => operand(tcx, body, op),
        Rvalue::Ref(_, borrow, p) => Some(Json::obj(vec![(
            if matches!(borrow, mir::BorrowKind::Mut { .. }) {
                "mut"
            } else {
                "ref"
            },
            place(tcx, body, *p)?,
        )])),
        Rvalue::Discriminant(p) => {
            let TyKind::Adt(def, _) = p.ty(body, tcx).ty.kind() else {
                return None;
            };
            if !def.is_enum() {
                return None;
            }
            let variants = def
                .variants()
                .iter_enumerated()
                .map(|(v, variant)| {
                    Json::obj(vec![
                        ("name", text(variant.name.as_str())),
                        ("tag", Json::Uint(def.discriminant_for_variant(tcx, v).val)),
                    ])
                })
                .collect();
            Some(Json::obj(vec![
                ("tag", place(tcx, body, *p)?),
                ("variants", Json::Arr(variants)),
            ]))
        }
        Rvalue::Aggregate(kind, fields) => {
            let fields = Json::Arr(
                fields
                    .iter()
                    .map(|op| operand(tcx, body, op))
                    .collect::<Option<Vec<_>>>()?,
            );
            match **kind {
                mir::AggregateKind::Adt(id, v, ..) => Some(Json::obj(vec![
                    ("type", text(&tcx.def_path_str(id))),
                    ("variant", text(tcx.adt_def(id).variant(v).name.as_str())),
                    ("fields", fields),
                ])),
                mir::AggregateKind::Tuple => Some(Json::obj(vec![("tuple", fields)])),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    // Keep observations small. Skip unrelated bodies and unsupported operations.
    let result = body.return_ty();
    let mutable_input = body
        .args_iter()
        .any(|a| matches!(body.local_decls[a].ty.kind(),TyKind::Ref(_,_,m) if m.is_mut()));
    if !(mutable_input && matches!(result.kind(), TyKind::Adt(def,_) if def.is_enum()))
        && !body.basic_blocks.indices().any(|bb| sync::event(tcx,body,bb).is_some() ||
            matches!(&body.basic_blocks[bb].terminator().kind,TerminatorKind::Call{func,..}
                if matches!(func.ty(body,tcx).kind(),TyKind::FnDef(id,_) if tcx.def_path_str(*id)=="std::mem::forget")))
    { return None; }
    let Json::Arr(mut blocks) = suspension::flow(tcx, body) else {
        return None;
    };
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if data.is_cleanup {
            continue;
        }
        let Json::Obj(block) = &mut blocks[bb.index()] else {
            return None;
        };
        let mut statements = Vec::new();
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::Assign(a) => {
                    let (dest, expr) = a.as_ref();
                    statements.push(Json::obj(vec![
                        ("dest", place(tcx, body, *dest)?),
                        ("value", value(tcx, body, expr)?),
                    ]));
                }
                StatementKind::StorageDead(l) | StatementKind::StorageLive(l) => {
                    statements.push(Json::obj(vec![("clear", index(l.index()))]));
                }
                StatementKind::Nop | StatementKind::PlaceMention(_) => (),
                _ => return None,
            }
        }
        block.insert("statements".into(), Json::Arr(statements));
        match &data.terminator().kind {
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
                    return None;
                };
                block.insert("crate".into(), text(tcx.crate_name(id.krate).as_str()));
                block.insert(
                    "args".into(),
                    Json::Arr(
                        args.iter()
                            .map(|a| operand(tcx, body, &a.node))
                            .collect::<Option<Vec<_>>>()?,
                    ),
                );
                block.insert("dest".into(), index(destination.as_local()?.index()));
            }
            TerminatorKind::SwitchInt { discr, .. } => {
                block.insert("discr".into(), operand(tcx, body, discr)?);
                block.insert(
                    "boolean".into(),
                    Json::Bool(discr.ty(body, tcx) == tcx.types.bool),
                );
            }
            TerminatorKind::Drop { place: p, .. } => {
                block.insert("place".into(), place(tcx, body, *p)?);
            }
            TerminatorKind::Return | TerminatorKind::Unreachable | TerminatorKind::Goto { .. } => {
                ()
            }
            _ => return None,
        }
    }
    Some(Json::obj(vec![
        ("arguments", index(body.arg_count)),
        ("blocks", Json::Arr(blocks)),
    ]))
}
