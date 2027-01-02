//! Coroutine state and flow evidence, kept separate from the constructor.
//! A saved-field layout alone is insufficient to discharge a progress proof.
use super::*;
use rustc_hir::def::DefKind;
use rustc_middle::ty::print::with_no_trimmed_paths;
use std::sync::Mutex;
mod response;

// rustc consumes promoted MIR and replaces yields with return edges.
// Snapshot both sides of that transformation while the default
// provider still owns the body. Never steal or modify the compiler's MIR.
type Graphs = HashMap<LocalDefId, Vec<(&'static str, Json)>>;
static FLOWS: std::sync::LazyLock<Mutex<Graphs>> =
    std::sync::LazyLock::new(|| Mutex::new(HashMap::new()));

pub(super) fn install<const COVERAGE: bool>(config: &mut interface::Config) {
    config.override_queries = Some(|_, providers| {
        providers.queries.mir_promoted = |tcx, local| {
            let result = (rustc_interface::DEFAULT_QUERY_PROVIDERS
                .queries
                .mir_promoted)(tcx, local);
            if (!COVERAGE || cleanup::enabled()) && tcx.is_coroutine(local.to_def_id()) {
                let body = result.0.borrow();
                let graph = with_no_trimmed_paths!(with_facts(tcx, &body));
                FLOWS.lock().unwrap().entry(local).or_default().extend([
                    ("blocks", graph),
                    ("await_locals", with_no_trimmed_paths!(frame::promoted(tcx, &body))),
                ]);
            }
            result
        };
        providers.queries.mir_drops_elaborated_and_const_checked = |tcx, local| {
            let original = rustc_interface::DEFAULT_QUERY_PROVIDERS
                .queries
                .mir_drops_elaborated_and_const_checked;
            let mir = original(tcx, local);
            if COVERAGE {
                with_no_trimmed_paths!(coverage::snapshot(tcx, local, &mir.borrow()));
            }
            if (!COVERAGE || cleanup::enabled()) && tcx.is_coroutine(local.to_def_id()) {
                let body = mir.borrow();
                if !COVERAGE {
                    with_no_trimmed_paths!(await_protocol::snapshot(tcx, local, &body));
                }
                let mut graphs = vec![
                    ("poll_blocks", with_no_trimmed_paths!(flow_with_frame(tcx, &body, true))),
                    ("layout", with_no_trimmed_paths!(frame::layout(tcx, &body)).unwrap_or(Json::Null)),
                ];
                if let Some(response) = with_no_trimmed_paths!(response::frame(tcx, &body)) {
                    graphs.push(("response", response));
                }
                if let Some(drop) = body.coroutine_drop() {
                    graphs.push(("drop_blocks", with_no_trimmed_paths!(flow_with_frame(tcx, drop, true))));
                }
                FLOWS
                    .lock()
                    .unwrap()
                    .entry(local)
                    .or_default()
                    .extend(graphs);
            }
            mir
        };
    });
}

// Associate a successful boolean call with the precise outgoing edge
// only if its return local is tested immediately, without intervening writes.
fn bool_edges<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    place: Place<'tcx>,
    target: BasicBlock,
) -> Option<Json> {
    if place.as_local().is_none() || place.ty(body, tcx).ty != tcx.types.bool {
        return None;
    }
    let data = &body.basic_blocks[target];
    if data.statements.iter().any(|s| {
        !matches!(
            s.kind,
            StatementKind::StorageDead(_) | StatementKind::StorageLive(_) | StatementKind::Nop
        )
    }) {
        return None;
    }
    let TerminatorKind::SwitchInt {
        discr: Operand::Move(test) | Operand::Copy(test),
        targets,
    } = &data.terminator().kind
    else {
        return None;
    };
    (*test == place).then(|| {
        Json::obj(vec![
            ("local", Json::Uint(place.local.index() as u128)),
            ("true", block(targets.target_for_value(1))),
            ("false", block(targets.target_for_value(0))),
        ])
    })
}

// A callee name by itself does not connect a poll to a suspension.
// Follow the immediate discriminant test of this poll's return local.
fn poll_edges<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    dest: Place<'tcx>,
    target: BasicBlock,
) -> Option<Json> {
    let TyKind::Adt(def, _) = dest.ty(body, tcx).ty.kind() else {
        return None;
    };
    if !def.is_enum() || dest.as_local().is_none() {
        return None;
    }
    let data = &body.basic_blocks[target];
    let TerminatorKind::SwitchInt {
        discr: Operand::Copy(test) | Operand::Move(test),
        targets,
    } = &data.terminator().kind
    else {
        return None;
    };
    let mut found = false;
    for stmt in &data.statements {
        match &stmt.kind {
            StatementKind::Assign(a)
                if !found && a.0 == *test && matches!(a.1, Rvalue::Discriminant(p) if p==dest) =>
            {
                found = true
            }
            StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::Nop
            | StatementKind::PlaceMention(_) => (),
            _ => return None,
        }
    }
    if !found {
        return None;
    }
    let mut variants = Vec::new();
    for (v, variant) in def.variants().iter_enumerated() {
        let tag = def.discriminant_for_variant(tcx, v).val;
        let name = match variant.name.as_str() {
            "Pending" => "pending",
            "Ready" => "ready",
            _ => return None,
        };
        variants.push((
            name,
            Json::obj(vec![
                ("tag", Json::Uint(tag)),
                ("target", block(targets.target_for_value(tag))),
            ]),
        ));
    }
    Some(Json::obj(variants))
}

// After StateTransform the self pointer is copied from the Pin argument.
// Follow only rustc's direct mutable reborrow of one saved frame field.
fn saved_pin<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, bb: BasicBlock) -> Option<Json> {
    use mir::ProjectionElem::{Deref, Downcast, Field};
    let data = &body.basic_blocks[bb];
    let TerminatorKind::Call {
        args,
        destination,
        target: Some(mut next),
        ..
    } = &data.terminator().kind
    else {
        return None;
    };
    let pinned = destination.as_local()?;
    let [arg] = args.as_ref() else { return None };
    let Operand::Move(borrow) = arg.node else {
        return None;
    };
    let mut origin = borrow.as_local()?;
    let mut source = None;
    for stmt in data.statements.iter().rev() {
        match &stmt.kind {
            StatementKind::Assign(a) if a.0.as_local() == Some(origin) => {
                let Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p) = a.1 else {
                    return None;
                };
                match p.projection.as_ref() {
                    [Deref] => origin = p.local,
                    [Deref, Downcast(_, variant), Field(field, _)] => {
                        source = Some((p.local, *variant, *field));
                        break;
                    }
                    _ => return None,
                }
            }
            StatementKind::Nop => (),
            _ => return None,
        }
    }
    let (frame, variant, field) = source?;
    let layout = body.coroutine_layout_raw()?;
    let saved = *layout.variant_fields.get(variant)?.get(field)?;
    let actual = layout.field_tys[saved].ty;
    let entry = &body.basic_blocks[mir::START_BLOCK];
    if !entry.statements.iter().any(|stmt| {
        matches!(&stmt.kind,
        StatementKind::Assign(a) if a.0.as_local() == Some(frame) && matches!(a.1,
        Rvalue::Use(Operand::Copy(p), _) if p.local.index() == 1 &&
        matches!(p.projection.as_ref(), [Field(i, _)] if i.index()==0)))
    }) {
        return None;
    }
    let TyKind::Ref(_, ty, _) = body.local_decls[frame].ty.kind() else {
        return None;
    };
    if !matches!(ty.kind(), TyKind::Coroutine(id, _) if *id == body.source.def_id()) {
        return None;
    }
    // Follow the unique normal path to poll. No other call, branch,
    // reassignment or lifetime end of the pin is allowed in between.
    let mut path = Vec::new();
    let mut visited = HashSet::new();
    while visited.insert(next) {
        let step = &body.basic_blocks[next];
        if step.is_cleanup
            || step.statements.iter().any(|stmt| match &stmt.kind {
                StatementKind::Assign(a) => a.0.local == pinned || a.0.local == frame,
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    *l == pinned || *l == frame
                }
                StatementKind::Nop => false,
                _ => true,
            })
        {
            return None;
        }
        path.push(block(next));
        match &step.terminator().kind {
            TerminatorKind::Goto { target } => next = *target,
            TerminatorKind::Call { func, args, .. } => {
                let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
                    return None;
                };
                if tcx.lang_items().future_poll_fn() != Some(id)
                    || !matches!(args.first()?.node, Operand::Move(p) if p.as_local()==Some(pinned))
                {
                    return None;
                }
                return Some(Json::obj(vec![
                    ("variant", Json::Uint(variant.index() as u128)),
                    ("field", Json::Uint(field.index() as u128)),
                    ("saved", Json::Uint(saved.index() as u128)),
                    ("type", Json::Str(actual.to_string())),
                    (
                        "needs_drop",
                        Json::Bool(actual.needs_drop(tcx, body.typing_env(tcx))),
                    ),
                    ("local", Json::Uint(pinned.index() as u128)),
                    ("frame", Json::Uint(frame.index() as u128)),
                    ("path", Json::Arr(path)),
                ]));
            }
            _ => return None,
        }
    }
    None
}

fn block(bb: BasicBlock) -> Json {
    Json::Uint(bb.index() as u128)
}

pub(super) fn flow<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Json {
    flow_with_frame(tcx, body, false)
}

fn flow_with_frame<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, lowered: bool) -> Json {
    let mut blocks = Vec::new();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let term = data.terminator();
        let mut fields = vec![
            ("block", block(bb)),
            ("cleanup", Json::Bool(data.is_cleanup)),
            ("source", span_to_json(tcx, term.source_info.span)),
            (
                "successors",
                Json::Arr(term.successors().map(block).collect()),
            ),
        ];
        if lowered {
            fields.push(("ownership", frame::effects(tcx, body, bb)));
        }
        if let Some(event) = sync::event(tcx, body, bb) {
            fields.push(("event", Json::Str(event.into())));
        }
        let kind = match &term.kind {
            TerminatorKind::Yield {
                resume,
                drop,
                resume_arg,
                ..
            } => {
                fields.push(("resume", block(*resume)));
                fields.push(("cancel", drop.map_or(Json::Null, block)));
                fields.push(("resume_local", Json::Uint(resume_arg.local.index() as u128)));
                "suspend"
            }
            TerminatorKind::CoroutineDrop => "cancelled",
            TerminatorKind::Drop { place, target, .. } => {
                fields.push(("local", Json::Uint(place.local.index() as u128)));
                fields.push(("drop_type", Json::Str(place.ty(body, tcx).ty.to_string())));
                if let [mir::ProjectionElem::Deref, mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _)] =
                    place.projection.as_ref()
                {
                    fields.push(("variant", Json::Uint(variant.index() as u128)));
                    fields.push(("field", Json::Uint(field.index() as u128)));
                } else if let [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(field, _)] =
                    place.projection.as_ref()
                {
                    let root = body.local_decls[place.local].ty;
                    if matches!(root.kind(), TyKind::Ref(_, ty, _) if matches!(ty.kind(), TyKind::Coroutine(..)))
                    {
                        fields.push(("capture", Json::Uint(field.index() as u128)));
                    }
                }
                fields.push(("normal", block(*target)));
                "drop"
            }
            TerminatorKind::Call {
                func,
                target,
                destination,
                ..
            } => {
                fields.push(("normal", target.map_or(Json::Null, block)));
                if let Some(test) = target.and_then(|bb| bool_edges(tcx, body, *destination, bb)) {
                    fields.push(("tested_result", test));
                }
                if let TyKind::FnDef(id, args) = *func.ty(body, tcx).kind() {
                    let callee = tcx.def_path_str(id);
                    let is_pin_new_unchecked = tcx.crate_name(id.krate).as_str() == "core"
                        && callee == "std::pin::Pin::<Ptr>::new_unchecked";
                    fields.push(("callee", Json::Str(callee)));
                    fields.push((
                        "def_hash",
                        Json::Str(format!("{}", tcx.def_path_hash(id).0)),
                    ));
                    if is_pin_new_unchecked {
                        if let Some(pin) = saved_pin(tcx, body, bb) {
                            fields.push(("saved_pin", pin));
                        }
                    }
                    if tcx.lang_items().future_poll_fn() == Some(id) {
                        fields.push((
                            "future_type",
                            Json::Str(args.skip_binder().type_at(0).to_string()),
                        ));
                        if let Some(test) =
                            target.and_then(|bb| poll_edges(tcx, body, *destination, bb))
                        {
                            fields.push(("poll_cases", test));
                        }
                        "poll"
                    } else {
                        "call"
                    }
                } else {
                    "indirect"
                }
            }
            TerminatorKind::Return => {
                if tcx.is_coroutine(body.source.def_id()) {
                    for stmt in &data.statements {
                        if let StatementKind::SetDiscriminant {
                            place,
                            variant_index,
                        } = &stmt.kind
                        {
                            if matches!(place.ty(body,tcx).ty.kind(),TyKind::Coroutine(id,_) if *id == body.source.def_id())
                            {
                                fields.push((
                                    "saved_variant",
                                    Json::Uint(variant_index.index() as u128),
                                ));
                            }
                        }
                        if let StatementKind::Assign(a) = &stmt.kind {
                            if a.0.as_local() == Some(mir::RETURN_PLACE) {
                                if let Rvalue::Aggregate(kind, _) = &a.1 {
                                    if let mir::AggregateKind::Adt(id, v, ..) = **kind {
                                        fields.push((
                                            "result_variant",
                                            Json::Str(tcx.adt_def(id).variant(v).name.to_string()),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
                "return"
            }
            TerminatorKind::SwitchInt { targets, .. } => {
                fields.push((
                    "cases",
                    Json::Arr(
                        targets
                            .iter()
                            .map(|(v, bb)| {
                                Json::obj(vec![("value", Json::Uint(v)), ("target", block(bb))])
                            })
                            .collect(),
                    ),
                ));
                fields.push(("otherwise", block(targets.otherwise())));
                "switch"
            }
            TerminatorKind::FalseEdge { real_target, .. }
            | TerminatorKind::FalseUnwind { real_target, .. } => {
                fields.push(("normal", block(*real_target)));
                "imaginary"
            }
            TerminatorKind::Goto { .. } => "goto",
            TerminatorKind::Unreachable => "unreachable",
            TerminatorKind::UnwindResume => "unwind",
            _ => "other",
        };
        fields.push(("kind", Json::Str(kind.into())));
        blocks.push(Json::obj(fields));
    }
    Json::Arr(blocks)
}

fn with_facts<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Json {
    add_facts(tcx, body, flow(tcx, body))
}

fn add_facts<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, mut graph: Json) -> Json {
    if let Json::Arr(blocks) = &mut graph {
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if data.is_cleanup {
                continue;
            }
            if let Json::Obj(block) = &mut blocks[bb.index()] {
                block.insert(
                    "facts".into(),
                    effects::coroutine_facts(tcx, body, data).unwrap_or(Json::Null),
                );
            }
        }
    }
    graph
}

// poll_fn and selection macros can hide the actual poll operation in a
// closure. Keep its compiler identity and graph separate from the frame.
fn closures(tcx: TyCtxt<'_>) -> HashMap<LocalDefId, Vec<Json>> {
    let mut result: HashMap<LocalDefId, Vec<Json>> = HashMap::new();
    for local in tcx.hir_body_owners() {
        if !matches!(tcx.def_kind(local), DefKind::Closure) || tcx.coroutine_kind(local).is_some() {
            continue;
        }
        let Some(owner) = tcx.opt_local_parent(local) else {
            continue;
        };
        let Some(parent) = std::iter::successors(Some(owner), |id| tcx.opt_local_parent(*id))
            .take_while(|id| matches!(tcx.def_kind(*id), DefKind::Closure))
            .find(|id| tcx.is_coroutine(id.to_def_id()))
        else {
            continue;
        };
        let id = local.to_def_id();
        let mir = tcx.mir_drops_elaborated_and_const_checked(local);
        let mut fields = vec![
            (
                "parent_hash",
                Json::Str(format!("{}", tcx.def_path_hash(owner.to_def_id()).0)),
            ),
            (
                "def_hash",
                Json::Str(format!("{}", tcx.def_path_hash(id).0)),
            ),
            ("def_path", Json::Str(tcx.def_path_str(id))),
        ];
        if !mir.is_stolen() {
            let body = mir.borrow();
            // Both observations annotate the same flow independently. Share
            // the unannotated graph before adding coroutine facts.
            let graph = flow(tcx, &body);
            if let Some(machine) = response::machine(tcx, &body) {
                fields.push(("machine", machine));
            }
            let effects = effects::inspect_closure(tcx, &body, &graph);
            fields.push(("blocks", add_facts(tcx, &body, graph)));
            fields.push(("effects", effects.unwrap_or(Json::Null)));
        }
        result.entry(parent).or_default().push(Json::obj(fields));
    }
    result
}

pub(super) fn collect(tcx: TyCtxt<'_>) -> HashMap<LocalDefId, Vec<Json>> {
    let mut closures = closures(tcx);
    let mut result: HashMap<_, Vec<Json>> = HashMap::new();
    for local in tcx.hir_body_owners() {
        if !matches!(tcx.def_kind(local), DefKind::Closure) || tcx.coroutine_kind(local).is_none() {
            continue;
        }
        // Nested async blocks belong to the enclosing function. Their
        // individual compiler identities and control-flow graphs stay distinct.
        let Some(parent) =
            std::iter::successors(tcx.opt_local_parent(local), |id| tcx.opt_local_parent(*id))
                .find(|id| matches!(tcx.def_kind(*id), DefKind::Fn | DefKind::AssocFn))
        else {
            continue;
        };
        let id = local.to_def_id();
        let mut fields = vec![
            (
                "def_hash",
                Json::Str(format!("{}", tcx.def_path_hash(id).0)),
            ),
            ("def_path", Json::Str(tcx.def_path_str(id))),
            ("source", span_to_json(tcx, tcx.def_span(id))),
            (
                "closures",
                Json::Arr(closures.remove(&local).unwrap_or_default()),
            ),
        ];
        if let Some(layout) = tcx.mir_coroutine_witnesses(id) {
            let saved = layout
                .field_tys
                .iter_enumerated()
                .map(|(index, field)| {
                    Json::obj(vec![
                        ("index", Json::Uint(index.index() as u128)),
                        ("type", Json::Str(field.ty.to_string())),
                        ("source", span_to_json(tcx, field.source_info.span)),
                    ])
                })
                .collect();
            let variants = layout
                .variant_fields
                .iter_enumerated()
                .map(|(idx, members)| {
                    Json::obj(vec![
                        ("variant", Json::Uint(idx.index() as u128)),
                        (
                            "source",
                            span_to_json(tcx, layout.variant_source_info[idx].span),
                        ),
                        (
                            "fields",
                            Json::Arr(
                                members
                                    .iter()
                                    .map(|m| Json::Uint(m.index() as u128))
                                    .collect(),
                            ),
                        ),
                    ])
                })
                .collect();
            fields.push(("saved", Json::Arr(saved)));
            fields.push(("variants", Json::Arr(variants)));
        }
        fields.push((
            "outer",
            Json::Bool(tcx.opt_local_parent(local) == Some(parent)),
        ));
        tcx.ensure_done()
            .mir_drops_elaborated_and_const_checked(local);
        if let Some(graphs) = FLOWS.lock().unwrap().remove(&local) {
            fields.extend(graphs);
        }
        result.entry(parent).or_default().push(Json::obj(fields));
    }
    result
}
