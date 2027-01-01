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

// SwitchInt targets are raw bit patterns, including negative sentinels.
fn integer_key<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Json> {
    let width = match ty.kind() {
        TyKind::Int(k) => k.bit_width(),
        TyKind::Uint(k) => k.bit_width(),
        _ => return None,
    }
    .unwrap_or(tcx.data_layout.pointer_size().bits());
    Some(Json::obj(vec![
        ("type", text(&ty.to_string())),
        ("width", Json::Uint(width.into())),
    ]))
}

pub(super) fn place<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, p: Place<'tcx>) -> Option<Json> {
    let mut path = vec![index(p.local.index())];
    for (prefix, elem) in p.iter_projections() {
        path.push(match elem {
            Deref => text("*"),
            mir::ProjectionElem::ConstantIndex {
                offset,
                min_length,
                from_end: false,
            } if offset < min_length => Json::obj(vec![
                ("offset", Json::Uint(offset as u128)),
                ("minimum", Json::Uint(min_length as u128)),
            ]),
            mir::ProjectionElem::Index(i) => Json::obj(vec![("index", index(i.index()))]),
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
    exit_operand(tcx, body, op, false)
}

pub(super) fn exit_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    op: &Operand<'tcx>,
    extended: bool,
) -> Option<Json> {
    match op {
        Operand::Copy(p) => Some(Json::obj(vec![("copy", place(tcx, body, *p)?)])),
        Operand::Move(p) => Some(Json::obj(vec![("move", place(tcx, body, *p)?)])),
        Operand::Constant(c) => {
            let ty = c.const_.ty();
            if let TyKind::FnDef(id, _) = ty.kind() {
                return Some(Json::obj(vec![("function", text(&tcx.def_path_str(*id)))]));
            }
            // A promoted constant has a compiler-assigned owner and index.
            // Preserve this origin without interpreting its contents.
            if !extended {
                if let mir::Const::Unevaluated(value, _) = c.const_ {
                    if let Some(promoted) = value.promoted {
                        let mut origin = vec![
                            text(&format!("{}", tcx.def_path_hash(value.def).0)),
                            index(promoted.index()),
                        ];
                        if let TyKind::Ref(_, t, _) = ty.kind() {
                            if let TyKind::Closure(id, _) = t.kind() {
                                origin.push(text(&tcx.def_path_str(*id)));
                            }
                        }
                        return Some(Json::obj(vec![("promoted", Json::Arr(origin))]));
                    }
                }
            }
            if matches!(ty.kind(),TyKind::Ref(_, t, _) if matches!(t.kind(), TyKind::Array(elem, _) if *elem == tcx.types.u8))
            {
                return Some(text("byte-string"));
            }
            if extended
                && matches!(
                    ty.kind(),
                    TyKind::Int(_) | TyKind::Uint(UintTy::U16 | UintTy::U128)
                )
            {
                return Some(Json::obj(vec![
                    (
                        "bits",
                        Json::Uint(
                            c.const_
                                .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())?,
                        ),
                    ),
                    ("type", text(&ty.to_string())),
                ]));
            }
            if matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
                let bits = c
                    .const_
                    .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())?;
                let literal = match ty.kind() {
                    TyKind::Int(kind) => Json::Int(signed_value(tcx, *kind, bits)),
                    _ => Json::Uint(bits),
                };
                return Some(Json::obj(vec![(&ty.to_string(), literal)]));
            }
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
    exit_value(tcx, body, expr, false)
}

pub(super) fn exit_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    expr: &Rvalue<'tcx>,
    extended: bool,
) -> Option<Json> {
    let operand = |tcx, body, arg| exit_operand(tcx, body, arg, extended);
    match expr {
        Rvalue::BinaryOp(op, args)
            if extended || matches!(args.0.ty(body, tcx).kind(), TyKind::Int(_)) =>
        {
            Some(Json::obj(vec![
                ("operation", text(&format!("{op:?}"))),
                ("type", text(&args.0.ty(body, tcx).to_string())),
                (
                    "args",
                    Json::Arr(vec![
                        operand(tcx, body, &args.0)?,
                        operand(tcx, body, &args.1)?,
                    ]),
                ),
            ]))
        }
        Rvalue::UnaryOp(op, arg)
            if extended || matches!(arg.ty(body, tcx).kind(), TyKind::Int(_)) =>
        {
            Some(Json::obj(vec![
                ("operation", text(&format!("{op:?}"))),
                ("type", text(&arg.ty(body, tcx).to_string())),
                ("args", Json::Arr(vec![operand(tcx, body, arg)?])),
            ]))
        }
        Rvalue::Use(op, _) => operand(tcx, body, op),
        Rvalue::Ref(_, borrow, p) => Some(Json::obj(vec![(
            if matches!(borrow, mir::BorrowKind::Mut { .. }) {
                "mut"
            } else {
                "ref"
            },
            place(tcx, body, *p)?,
        )])),
        Rvalue::Cast(kind, op, ty)
            if matches!(
                kind,
                mir::CastKind::PointerCoercion(..) | mir::CastKind::BoxDerefTransmute
            ) =>
        {
            Some(Json::obj(vec![
                ("cast", text(&format!("{kind:?}"))),
                ("type", text(&ty.to_string())),
                ("operand", operand(tcx, body, op)?),
            ]))
        }
        Rvalue::Repeat(op, count) => Some(Json::obj(vec![
            ("repeat", operand(tcx, body, op)?),
            (
                "length",
                Json::Uint(count.try_to_target_usize(tcx)? as u128),
            ),
        ])),
        Rvalue::Cast(mir::CastKind::IntToInt, op, ty) => Some(Json::obj(vec![
            ("cast", text(&format!("{} as {ty}", op.ty(body, tcx)))),
            ("type", text(&ty.to_string())),
            ("operand", operand(tcx, body, op)?),
        ])),
        Rvalue::BinaryOp(
            op @ (BinOp::Eq
            | BinOp::Ne
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::Lt
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::Le
            | BinOp::Mul
            | BinOp::MulWithOverflow
            | BinOp::Div
            | BinOp::Rem
            | BinOp::AddWithOverflow
            | BinOp::Add
            | BinOp::Sub
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::SubWithOverflow),
            args,
        ) if matches!(args.0.ty(body, tcx).kind(), TyKind::Uint(_)) => Some(Json::obj(vec![
            ("operation", text(&format!("{op:?}"))),
            (
                "args",
                Json::Arr(vec![
                    operand(tcx, body, &args.0)?,
                    operand(tcx, body, &args.1)?,
                ]),
            ),
        ])),
        Rvalue::UnaryOp(op @ (UnOp::PtrMetadata | UnOp::Not), arg) => Some(Json::obj(vec![
            ("operation", text(&format!("{op:?}"))),
            ("args", Json::Arr(vec![operand(tcx, body, arg)?])),
        ])),
        Rvalue::RawPtr(mir::RawPtrKind::FakeForPtrMetadata, p) => {
            Some(Json::obj(vec![("metadata", place(tcx, body, *p)?)]))
        }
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
                mir::AggregateKind::Array(..) => Some(Json::obj(vec![("array", fields)])),
                mir::AggregateKind::Coroutine(id, _) => Some(Json::obj(vec![
                    ("coroutine", text(&format!("{}", tcx.def_path_hash(id).0))),
                    ("captures", fields),
                ])),
                mir::AggregateKind::Closure(id, _) => Some(Json::obj(vec![
                    ("closure", text(&tcx.def_path_str(id))),
                    ("captures", fields),
                ])),
                mir::AggregateKind::Tuple => Some(Json::obj(vec![("tuple", fields)])),
                _ => None,
            }
        }
        _ => None,
    }
}

// Trait declaration names alone do not identify library summaries. Resolve
// against this body's parameter environment, including generic Vec<Arc<T>>.
fn collection_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
) -> Option<Json> {
    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
        return None;
    };
    if tcx.crate_name(id.krate).as_str() != "core"
        || !matches!(
            tcx.def_path_str(id).as_str(),
            "std::iter::IntoIterator::into_iter"
                | "std::iter::Iterator::next"
                | "std::clone::Clone::clone"
                | "std::ops::Index::index"
        )
    {
        return None;
    }
    resolved_impl(tcx, body, func)
}

pub(super) fn resolved_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
) -> Option<Json> {
    let TyKind::FnDef(id, args) = *func.ty(body, tcx).kind() else {
        return None;
    };
    let args = tcx.instantiate_bound_regions_with_erased(args);
    let target = ty::Instance::try_resolve(tcx, body.typing_env(tcx), id, args).ok()??;
    let def = target.def_id();
    Some(Json::obj(vec![
        ("crate", text(tcx.crate_name(def.krate).as_str())),
        ("name", text(&tcx.def_path_str(def))),
        ("def_hash", text(&format!("{}", tcx.def_path_hash(def).0))),
    ]))
}

/// Record local data flow in promoted coroutines. An opaque expression
/// still kills its destination. Unlike a complete effects graph, a missing
/// value may never be interpreted as preserving the previous origin.
pub(super) fn coroutine_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    data: &mir::BasicBlockData<'tcx>,
) -> Option<Json> {
    let mut assignments = Vec::new();
    for stmt in &data.statements {
        match &stmt.kind {
            StatementKind::Assign(a) => {
                assignments.push(Json::obj(vec![
                    ("dest", place(tcx, body, a.0)?),
                    ("value", value(tcx, body, &a.1).unwrap_or(Json::Null)),
                ]));
            }
            StatementKind::StorageDead(l) | StatementKind::StorageLive(l) => {
                assignments.push(Json::obj(vec![("clear", index(l.index()))]));
            }
            StatementKind::Nop
            | StatementKind::PlaceMention(_)
            | StatementKind::FakeRead(..)
            | StatementKind::AscribeUserType(..)
            | StatementKind::BackwardIncompatibleDropHint { .. } => (),
            _ => return None,
        }
    }
    let mut facts = vec![("assignments", Json::Arr(assignments))];
    match &data.terminator().kind {
        TerminatorKind::Call {
            func,
            destination,
            args,
            ..
        } => {
            if let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() {
                facts.push(("crate", text(tcx.crate_name(id.krate).as_str())));
            }
            if let Some(target) = collection_impl(tcx, body, func) {
                facts.push(("collection_impl", target));
            }
            facts.push(("dest", place(tcx, body, *destination)?));
            facts.push((
                "args",
                Json::Arr(
                    args.iter()
                        .map(|a| operand(tcx, body, &a.node).unwrap_or(Json::Null))
                        .collect(),
                ),
            ));
        }
        TerminatorKind::SwitchInt { discr, .. } => {
            facts.push(("discr", operand(tcx, body, discr)?));
            let ty = discr.ty(body, tcx);
            facts.push(("boolean", Json::Bool(ty == tcx.types.bool)));
            if let Some(key) = integer_key(tcx, ty) {
                facts.push(("integer", key));
            }
        }
        _ => (),
    }
    Some(Json::obj(facts))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum GraphMode {
    Basic,
    Exits,
    Preservation,
    Refinement,
}

pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    graph(tcx, body, GraphMode::Basic, None)
}

pub(super) fn inspect_closure<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    flow: &Json,
) -> Option<Json> {
    graph(tcx, body, GraphMode::Basic, Some(flow))
}

/// Capture unwind edges, cleanup blocks and operand widths only on request.
/// A partial graph is never evidence of a safe exit.
pub(super) fn exits<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    extended_graph(tcx, body, GraphMode::Exits)
}

pub(super) fn extended_graph<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    mode: GraphMode,
) -> Option<Json> {
    let Json::Obj(mut graph) = graph(tcx, body, mode, None)? else {
        return None;
    };
    graph.insert(
        "unwinds".into(),
        Json::Bool(tcx.sess.panic_strategy().unwinds()),
    );
    graph.insert(
        "types".into(),
        Json::Arr(
            body.local_decls
                .iter()
                .map(|d| text(&d.ty.to_string()))
                .collect(),
        ),
    );
    Some(Json::Obj(graph))
}

fn graph<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    mode: GraphMode,
    flow: Option<&Json>,
) -> Option<Json> {
    let extended = mode != GraphMode::Basic;
    let local_calls = matches!(mode, GraphMode::Preservation | GraphMode::Refinement);
    let operand = |tcx, body, arg| exit_operand(tcx, body, arg, extended);
    // Keep observations small. Skip unrelated bodies and unsupported operations.
    let result = body.return_ty();
    let mutable_input = body
        .args_iter()
        .any(|a| matches!(body.local_decls[a].ty.kind(),TyKind::Ref(_,_,m) if m.is_mut()));
    let returns_enum = matches!(result.kind(), TyKind::Adt(def, _) if def.is_enum());
    let returns_struct = matches!(result.kind(), TyKind::Adt(def, _) if def.is_struct());
    let relevant = || {
        body.basic_blocks.indices().any(|bb| {
        if sync::event(tcx,body,bb).is_some() { return true; }
        let TerminatorKind::Call{func,..} = &body.basic_blocks[bb].terminator().kind else {return false;};
        matches!(func.ty(body,tcx).kind(),TyKind::FnDef(id,_) if matches!(
            tcx.def_path_str(*id).as_str(),
            "std::vec::Vec::<T>::new" | "std::vec::Vec::<T>::with_capacity" | "std::mem::forget" | "std::sync::atomic::Atomic::<u64>::fetch_or"
            | "std::sync::atomic::Atomic::<u64>::fetch_and" | "std::sync::atomic::Atomic::<u64>::load"
        ))
    })
    };
    let indexed = || {
        body.basic_blocks.iter().any(|data| matches!(
        data.terminator().kind,TerminatorKind::Assert { msg: ref m, .. } if matches!(**m,AssertKind::BoundsCheck{..})))
    };
    let returns_pair = matches!(result.kind(), TyKind::Tuple(fields) if fields.len()==2);
    let mut closures = Vec::new();
    for stmt in body.basic_blocks.iter().flat_map(|b| &b.statements) {
        let StatementKind::Assign(a) = &stmt.kind else {
            continue;
        };
        let id = match &a.1 {
            Rvalue::Aggregate(kind, _) => match **kind {
                mir::AggregateKind::Closure(id, _) => id,
                _ => continue,
            },
            Rvalue::Use(Operand::Constant(c), _) => match c.const_.ty().kind() {
                TyKind::Ref(_, t, _) => match t.kind() {
                    TyKind::Closure(id, _) => *id,
                    _ => continue,
                },
                _ => continue,
            },
            _ => continue,
        };
        if let Some(local) = id.as_local() {
            if tcx.opt_parent(id) == Some(body.source.def_id()) && !closures.contains(&local) {
                closures.push(local);
            }
        }
    }
    let is_closure = matches!(
        tcx.def_kind(body.source.def_id()),
        rustc_hir::def::DefKind::Closure
    );
    // Keep the async constructor, whose aggregate maps the public
    // function arguments to captures in its returned coroutine.
    let is_async_fn = matches!(
        tcx.def_kind(body.source.def_id()),
        rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
    ) && tcx.asyncness(body.source.def_id()).is_async();
    if !extended
        && !(mutable_input
            || returns_enum
            || returns_pair
            || returns_struct
            || is_closure
            || is_async_fn)
        && closures.is_empty()
        && !relevant()
        && !indexed()
    {
        return None;
    }
    let Json::Arr(mut blocks) = flow.cloned().unwrap_or_else(|| suspension::flow(tcx, body)) else {
        return None;
    };
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if data.is_cleanup && !extended {
            continue;
        }
        let Json::Obj(block) = &mut blocks[bb.index()] else {
            return None;
        };
        if extended {
            if let Some(action) = data.terminator().kind.unwind() {
                let target = match action {
                    mir::UnwindAction::Continue => text("resume"),
                    mir::UnwindAction::Cleanup(bb) => index(bb.index()),
                    mir::UnwindAction::Terminate(_) => text("abort"),
                    mir::UnwindAction::Unreachable => text("unreachable"),
                };
                block.insert("on_panic".into(), target);
            }
        }
        let mut statements = Vec::new();
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::Assign(a) => {
                    let (dest, expr) = a.as_ref();
                    statements.push(Json::obj(vec![
                        ("dest", place(tcx, body, *dest)?),
                        ("value", exit_value(tcx, body, expr, extended)?),
                    ]));
                }
                StatementKind::StorageDead(l) | StatementKind::StorageLive(l) => {
                    let kind = if mode != GraphMode::Refinement {
                        "clear"
                    } else if matches!(stmt.kind, StatementKind::StorageLive(_)) {
                        "storage_live"
                    } else {
                        "storage_dead"
                    };
                    statements.push(Json::obj(vec![(kind, index(l.index()))]));
                }
                StatementKind::Nop => (),
                StatementKind::PlaceMention(_) if mode != GraphMode::Refinement => (),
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
                let TyKind::FnDef(id, generics) = *func.ty(body, tcx).kind() else {
                    return None;
                };
                if local_calls {
                    block.insert("internal".into(), Json::Bool(id.is_local()));
                }
                if extended && !(local_calls && id.is_local()) {
                    // A similarly named provider must not inherit core or
                    // alloc contracts. Bind to the actual lang-item crates.
                    let lang = tcx.lang_items();
                    if ![lang.slice_len_fn(), lang.owned_box()]
                        .into_iter()
                        .flatten()
                        .any(|item| item.krate == id.krate)
                    {
                        return None;
                    }
                }
                block.insert(
                    "constants".into(),
                    Json::Arr(
                        generics
                            .skip_binder()
                            .consts()
                            .map(|c| text(&c.to_string()))
                            .collect(),
                    ),
                );
                if let Some(target) = collection_impl(tcx, body, func) {
                    block.insert("collection_impl".into(), target);
                }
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
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                ..
            } => {
                block.insert("kind".into(), text("assert"));
                block.insert("condition".into(), operand(tcx, body, cond)?);
                block.insert("expected".into(), Json::Bool(*expected));
                block.insert("normal".into(), index(target.index()));
            }
            TerminatorKind::SwitchInt { discr, .. } => {
                block.insert("discr".into(), operand(tcx, body, discr)?);
                if !extended || local_calls {
                    if let Some(key) = integer_key(tcx, discr.ty(body, tcx)) {
                        block.insert("integer".into(), key);
                    }
                }
                block.insert(
                    "boolean".into(),
                    Json::Bool(discr.ty(body, tcx) == tcx.types.bool),
                );
            }
            TerminatorKind::Drop { place: p, .. } => {
                block.insert("place".into(), place(tcx, body, *p)?);
            }
            TerminatorKind::UnwindResume if extended => (),
            TerminatorKind::Return | TerminatorKind::Unreachable | TerminatorKind::Goto { .. } => {
                ()
            }
            _ => return None,
        }
    }
    // Closure parameters refer to captured places. Keep the child graph
    // separate so its locals cannot be confused with the parent's.
    let children = closures
        .into_iter()
        .map(|local| {
            let mir = tcx.mir_drops_elaborated_and_const_checked(local);
            let graph = if mir.is_stolen() {
                None
            } else {
                inspect(tcx, &mir.borrow())
            };
            Json::obj(vec![
                ("def_path", text(&tcx.def_path_str(local.to_def_id()))),
                (
                    "def_hash",
                    text(&format!("{}", tcx.def_path_hash(local.to_def_id()).0)),
                ),
                ("effects", graph.unwrap_or(Json::Null)),
            ])
        })
        .collect();
    Some(Json::obj(vec![
        ("closures", Json::Arr(children)),
        ("arguments", index(body.arg_count)),
        (
            "inputs",
            Json::Arr(
                body.args_iter()
                    .map(|a| match body.local_decls[a].ty.kind() {
                        TyKind::Param(_) => text("payload"),
                        TyKind::Bool => text("bool"),
                        _ => Json::Null,
                    })
                    .collect(),
            ),
        ),
        ("blocks", Json::Arr(blocks)),
    ]))
}
