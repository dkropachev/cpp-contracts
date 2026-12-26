//! Ownership evidence at rustc's StateTransform boundary.  The witness layout
//! precedes drop elaboration and can have *different* indices from this layout.
use super::*;
use mir::visit::{MutatingUseContext as M, NonMutatingUseContext as N, PlaceContext, Visitor};
use mir::ProjectionElem::{Deref, Downcast, Field};

fn text(s: &str) -> Json {
    Json::Str(s.into())
}
fn index(i: usize) -> Json {
    Json::Uint(i as u128)
}

pub(super) fn promoted(tcx: TyCtxt<'_>, body: &Body<'_>) -> Json {
    Json::Arr(
        body.var_debug_info
            .iter()
            .filter_map(|var| {
                let mir::VarDebugInfoContents::Place(p) = var.value else {
                    return None;
                };
                let local = p.as_local()?;
                if var.name.as_str() != "__awaitee" {
                    return None;
                }
                let info = body.local_decls[local].source_info;
                Some(Json::obj(vec![
                    ("local", index(local.index())),
                    ("scope", index(info.scope.index())),
                    ("source", span_to_json(tcx, info.span)),
                ]))
            })
            .collect(),
    )
}

pub(super) fn layout<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let layout = body.coroutine_layout_raw()?;
    let args = body.local_decls.iter().find_map(|d| {
        if let TyKind::Ref(_, inner, _) = d.ty.kind() {
            if let TyKind::Coroutine(id, args) = inner.kind() {
                if *id == body.source.def_id() {
                    return Some(args.as_coroutine());
                }
            }
        }
        None
    })?;
    let describe = |ty: Ty<'tcx>| {
        vec![
            ("type", Json::Str(ty.to_string())),
            (
                "needs_drop",
                Json::Bool(ty.needs_drop(tcx, body.typing_env(tcx))),
            ),
        ]
    };
    let saved = layout
        .field_tys
        .iter()
        .map(|field| {
            let mut data = describe(field.ty);
            data.push(("source", span_to_json(tcx, field.source_info.span)));
            data.push(("scope", index(field.source_info.scope.index())));
            data.push((
                "await",
                Json::Bool(
                    field
                        .debuginfo_name
                        .is_some_and(|name| name.as_str() == "__awaitee"),
                ),
            ));
            Json::obj(data)
        })
        .collect();
    Some(Json::obj(vec![
        ("saved", Json::Arr(saved)),
        (
            "captures",
            Json::Arr(
                args.upvar_tys()
                    .iter()
                    .map(|ty| Json::obj(describe(ty)))
                    .collect(),
            ),
        ),
        (
            "variants",
            Json::Arr(
                layout
                    .variant_fields
                    .iter()
                    .map(|fields| Json::Arr(fields.iter().map(|i| index(i.index())).collect()))
                    .collect(),
            ),
        ),
    ]))
}

// Retain the self local in each projection. A mutable reference of the
// right type alone does not establish that it denotes the frame being polled.
fn place<'tcx>(body: &Body<'tcx>, p: Place<'tcx>) -> (Json, bool) {
    let root = index(p.local.index());
    let base = body.local_decls[p.local].ty;
    let path = p.projection.as_ref();
    // Drop glue has a shim DefId. Its unique argument is &mut Self.
    let is_frame = match base.kind() {
        TyKind::Ref(_, ty, _) => match ty.kind() {
            TyKind::Coroutine(id, _) => {
                *id == body.source.def_id() || (body.arg_count == 1 && p.local.index() == 1)
            }
            _ => false,
        },
        _ => false,
    };
    if is_frame {
        match path {
            [Deref, Downcast(_, v), Field(f, _), tail @ ..] => {
                return (
                    Json::Arr(vec![root, index(v.index()), index(f.index())]),
                    !tail.is_empty(),
                )
            }
            [Deref, Field(f, _), tail @ ..] => {
                return (Json::Arr(vec![root, index(f.index())]), !tail.is_empty())
            }
            [Deref] => return (Json::Arr(vec![root]), false),
            _ => (),
        }
    }
    (root, !path.is_empty())
}

struct Reads<'a, 'tcx> {
    body: &'a Body<'tcx>,
    ops: Vec<Json>,
}
impl<'tcx> Visitor<'tcx> for Reads<'_, 'tcx> {
    fn visit_place(&mut self, p: &Place<'tcx>, context: PlaceContext, _: mir::Location) {
        let (slot, part) = place(self.body, *p);
        let op = match context {
            _ if matches!(p.projection.first(), Some(Deref))
                && matches!(self.body.local_decls[p.local].ty.kind(), TyKind::RawPtr(..)) =>
            {
                "raw"
            }
            PlaceContext::NonMutatingUse(N::Move) if !part => "move",
            PlaceContext::NonMutatingUse(N::Move) => "project",
            PlaceContext::NonMutatingUse(N::Inspect | N::Copy) => "read",
            PlaceContext::NonMutatingUse(N::SharedBorrow) => "borrow",
            PlaceContext::MutatingUse(M::Borrow) => "exclusive",
            _ => "unsupported",
        };
        self.ops.push(Json::Arr(vec![text(op), slot]));
    }
}

fn unwind(action: mir::UnwindAction) -> Json {
    match action {
        mir::UnwindAction::Cleanup(bb) => index(bb.index()),
        mir::UnwindAction::Continue => text("continue"),
        mir::UnwindAction::Terminate(_) => text("terminate"),
        mir::UnwindAction::Unreachable => text("unreachable"),
    }
}

pub(super) fn effects<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, bb: BasicBlock) -> Json {
    let mut ops = Vec::new();
    let data = &body.basic_blocks[bb];
    let mut reads = Reads {
        body,
        ops: Vec::new(),
    };
    for (statement_index, st) in data.statements.iter().enumerate() {
        let loc = mir::Location {
            block: bb,
            statement_index,
        };
        match &st.kind {
            StatementKind::Assign(a) => {
                let (dest, part) = place(body, a.0);
                reads.visit_rvalue(&a.1, loc);
                if let Rvalue::Use(Operand::Constant(c), _) = &a.1 {
                    if c.const_.ty() == tcx.types.bool {
                        if let Some(value) = c
                            .const_
                            .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())
                        {
                            reads
                                .ops
                                .push(Json::Arr(vec![text("bool"), Json::Bool(value != 0)]));
                        }
                    }
                }
                let op = match &a.1 {
                    Rvalue::Use(Operand::Copy(p), _)
                        if p.local.index() == 1
                            && matches!(p.projection.as_ref(), [Field(i,_)] if i.index()==0) =>
                    {
                        "self"
                    }
                    Rvalue::Discriminant(_) => "tag",
                    Rvalue::Aggregate(kind, _) if a.0.as_local() == Some(mir::RETURN_PLACE) => {
                        if let mir::AggregateKind::Adt(id, v, ..) = **kind {
                            match tcx.adt_def(id).variant(v).name.as_str() {
                                "Pending" => "Pending",
                                "Ready" => "Ready",
                                _ => "assign",
                            }
                        } else {
                            "assign"
                        }
                    }
                    _ if part => "partial",
                    Rvalue::Use(..) => "assign",
                    _ => "compute",
                };
                ops.push(Json::Arr(vec![
                    text(op),
                    dest,
                    Json::Arr(std::mem::take(&mut reads.ops)),
                ]));
            }
            StatementKind::SetDiscriminant {
                place: p,
                variant_index,
            } => {
                ops.push(Json::Arr(vec![
                    text("state"),
                    place(body, **p).0,
                    index(variant_index.index()),
                ]));
            }
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                ops.push(Json::Arr(vec![text("clear"), index(l.index())]));
            }
            StatementKind::Nop | StatementKind::PlaceMention(_) => (),
            _ => ops.push(Json::Null),
        }
    }
    let loc = body.terminator_loc(bb);
    let term = match &data.terminator().kind {
        TerminatorKind::Call {
            args,
            destination,
            unwind: u,
            ..
        } => {
            for arg in args {
                reads.visit_operand(&arg.node, loc);
            }
            let (d, part) = place(body, *destination);
            Json::obj(vec![
                ("dest", if part { Json::Null } else { d }),
                ("unwind", unwind(*u)),
            ])
        }
        TerminatorKind::SwitchInt { discr, .. } => {
            reads.visit_operand(discr, loc);
            Json::Null
        }
        TerminatorKind::Drop {
            place: p,
            unwind: u,
            ..
        } => {
            let (d, part) = place(body, *p);
            Json::obj(vec![
                ("drop", if part { Json::Null } else { d }),
                ("unwind", unwind(*u)),
            ])
        }
        _ => Json::Null,
    };
    Json::obj(vec![
        ("statements", Json::Arr(ops)),
        ("inputs", Json::Arr(reads.ops)),
        ("term", term),
    ])
}
