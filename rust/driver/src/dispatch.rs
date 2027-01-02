//! Resolve call sites on concrete rustc substitutions. The emitted set of
//! vtables alone is never used to close a trait object's target set.
mod contracts;
pub(super) use contracts::inventory;
use super::*;
use crate::coverage::{id, name};
use rustc_hir::def::DefKind;
use rustc_middle::mir::visit::Visitor as MirVisitor;
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{Instance, InstanceKind, TypingEnv};
use rustc_span::def_id::DefId;

fn clauses<'tcx>(tcx: TyCtxt<'tcx>, def: DefId, args: ty::GenericArgsRef<'tcx>) -> Json {
    Json::Arr(
        tcx.clauses_of(def)
            .instantiate(tcx, args)
            .clauses
            .iter()
            .map(|clause| Json::Str(clause.skip_norm_wip().to_string()))
            .collect(),
    )
}

fn projections<'tcx>(tcx: TyCtxt<'tcx>, def: DefId, args: ty::GenericArgsRef<'tcx>) -> Json {
    let Some(trait_id) = tcx.trait_of_assoc(def) else {
        return Json::Arr(vec![]);
    };
    let inputs = args.truncate_to(tcx, tcx.generics_of(trait_id));
    Json::Arr(
        tcx.associated_items(trait_id)
            .in_definition_order()
            .filter(|item| item.is_type())
            .map(|item| {
                let assoc = item.def_id;
                let value = if tcx.generics_of(assoc).count() == inputs.len() {
                    let projection =
                        Ty::new_projection_from_args(tcx, ty::IsRigid::No, assoc, inputs);
                    tcx.try_normalize_erasing_regions(
                        TypingEnv::fully_monomorphized(),
                        ty::Unnormalized::new(projection),
                    )
                    .ok()
                } else {
                    None
                };
                Json::obj(vec![
                    ("item", Json::Str(id(tcx, assoc))),
                    ("name", Json::Str(name(tcx, assoc))),
                    (
                        "value",
                        value.map_or(Json::Null, |ty| Json::Str(ty.to_string())),
                    ),
                ])
            })
            .collect(),
    )
}

// Trace every assignment to a shared trait reference, including assignments
// on alternate paths. Any additional source, alias or argument keeps it open.
fn origins<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    receiver: &Operand<'tcx>,
    slot: usize,
    targets: &mut Vec<(Ty<'tcx>, Instance<'tcx>)>,
) -> Option<()> {
    let place = receiver.place()?;
    let object = place.ty(body, tcx).ty;
    let TyKind::Ref(_, dyn_ty, mode) = *object.kind() else {
        return None;
    };
    let TyKind::Dynamic(predicates, _) = *dyn_ty.kind() else {
        return None;
    };
    if mode.is_mut() {
        return None;
    }
    let principal = predicates.principal()?;
    let mut pending = vec![place.as_local()?];
    let mut seen = HashSet::new();
    let mut closed = true;
    while let Some(local) = pending.pop() {
        if !seen.insert(local) {
            continue;
        }
        if local.index() <= body.arg_count || body.local_decls[local].ty != object {
            closed = false;
            continue;
        }
        let mut assigned = false;
        for block in body.basic_blocks.iter() {
            match &block.terminator().kind {
                TerminatorKind::Call { destination, .. } if destination.local == local => {
                    closed = false
                }
                TerminatorKind::InlineAsm { .. } | TerminatorKind::Yield { .. } => closed = false,
                _ => {}
            }
            for stmt in &block.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (dst, rv) = &**assign;
                match rv {
                    Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p) if p.as_local() == Some(local) => {
                        closed = false
                    }
                    _ => {}
                }
                if dst.local != local {
                    continue;
                }
                if dst.as_local().is_none() {
                    closed = false;
                    continue;
                }
                assigned = true;
                let source = match rv {
                    Rvalue::Use(other, _) => other.place().and_then(|p| p.as_local()),
                    Rvalue::Ref(_, mir::BorrowKind::Shared, src)
                        if matches!(src.projection.as_ref(), [mir::ProjectionElem::Deref]) =>
                    {
                        Some(src.local)
                    }
                    Rvalue::Cast(
                        mir::CastKind::PointerCoercion(PointerCoercion::Unsize, _),
                        value,
                        ty,
                    ) if *ty == object => {
                        let from = value.ty(body, tcx);
                        if from == object {
                            value.place().and_then(|p| p.as_local())
                        } else if let TyKind::Ref(_, concrete, _) = *from.kind() {
                            if concrete.is_sized(tcx, TypingEnv::fully_monomorphized()) {
                                let tr = tcx.instantiate_bound_regions_with_erased(
                                    principal.with_self_ty(tcx, concrete),
                                );
                                if let Some(ty::VtblEntry::Method(method)) =
                                    tcx.vtable_entries(tr).get(slot)
                                {
                                    targets.push((concrete, *method));
                                    continue;
                                }
                            }
                            None
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                // Keep inspecting the other paths when one origin is
                // unknown. An external contract can cover only the remainder.
                if let Some(local) = source {
                    pending.push(local);
                } else {
                    closed = false;
                }
            }
        }
        closed &= assigned;
    }
    (closed && !targets.is_empty()).then_some(())
}

fn scalar(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), TyKind::Bool | TyKind::Uint(_) | TyKind::Int(_))
}

// The proof models the call itself, after arguments are evaluated. A shared
// receiver may be abstracted only when the entire lowered body ignores it.
fn lower<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, def: DefId) -> Result<Json, String> {
    if !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
        || tcx
            .fn_sig(def)
            .instantiate_identity()
            .skip_binder()
            .safety()
            == Safety::Unsafe
        || body_contains_unsafe(tcx, def.expect_local())
        || !scalar(body.return_ty())
    {
        return Err("expected a safe scalar result".into());
    }
    let inputs = body.args_iter().map(|local| body.local_decls[local].ty);
    let Some(Json::Obj(mut model)) = signature(tcx, inputs, body.return_ty()) else {
        return Err("unsupported non-scalar argument".into());
    };
    let mut param_map = HashMap::new();
    for local in body.args_iter() {
        let ty = body.local_decls[local].ty;
        if local.index() == 1 && matches!(ty.kind(), TyKind::Ref(_, _, mode) if !mode.is_mut()) {
            continue;
        }
        param_map.insert(
            local,
            (format!("arg{}", local.index()), ty_to_json(tcx, ty)),
        );
    }
    let mut lowerer = MirLowerer {
        tcx,
        body,
        param_map,
        next_id: 1,
        deps: Vec::new(),
        unrolled: 0,
        counted: None,
        cleanups: Vec::new(),
    };
    let mut code = lowerer.lower_block(
        BasicBlock::from_usize(0),
        HashMap::new(),
        &mut HashSet::new(),
    )?;
    if !lowerer.deps.is_empty() || !lowerer.cleanups.is_empty() {
        return Err("callee or cleanup requires separate proof".into());
    }
    code.number_nodes(&mut 0);
    model.insert("body".into(), code);
    Ok(Json::Obj(model))
}

fn symbol<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> String {
    tcx.symbol_name(instance).to_string()
}

fn signature<'tcx>(
    tcx: TyCtxt<'tcx>,
    inputs: impl Iterator<Item = Ty<'tcx>>,
    result: Ty<'tcx>,
) -> Option<Json> {
    if !scalar(result) {
        return None;
    }
    let mut parameters = vec![];
    for (index, ty) in inputs.enumerate() {
        if index == 0 && matches!(ty.kind(), TyKind::Ref(_, _, mode) if !mode.is_mut()) {
            continue;
        }
        if !scalar(ty) {
            return None;
        }
        let argument = format!("arg{}", index + 1);
        parameters.push(Json::obj(vec![
            ("id", Json::Str(argument.clone())),
            ("name", Json::Str(argument)),
            ("type", ty_to_json(tcx, ty)),
        ]));
    }
    Some(Json::obj(vec![
        ("parameters", Json::Arr(parameters)),
        ("result_type", ty_to_json(tcx, result)),
    ]))
}

// Function items used as values and nested bodies survive in pre-inline
// MIR even when they have no final codegen item. Keep each specialized
// occurrence independently of any direct calls to the same definition.
struct References<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    pending: &'a mut Vec<Instance<'tcx>>,
    rows: Vec<Json>,
}

impl<'tcx> References<'_, 'tcx> {
    fn record(
        &mut self,
        kind: &str,
        def: DefId,
        args: ty::GenericArgsRef<'tcx>,
        resolved: Option<Instance<'tcx>>,
    ) {
        let mut fields = vec![("kind", Json::Str(kind.into()))];
        let (target, substitution) =
            if let Some(instance) = resolved.filter(|i| matches!(i.def, InstanceKind::Item(_))) {
                fields.push(("symbol", Json::Str(symbol(self.tcx, instance))));
                if instance.def_id().is_local() {
                    self.pending.push(instance);
                }
                (instance.def_id(), instance.args)
            } else {
                (def, args)
            };
        fields.extend([
            ("definition", Json::Str(id(self.tcx, target))),
            ("name", Json::Str(name(self.tcx, target))),
            ("args", Json::Str(format!("{substitution:?}"))),
        ]);
        self.rows.push(Json::obj(fields));
    }
}

impl<'tcx> MirVisitor<'tcx> for References<'_, 'tcx> {
    fn visit_terminator(&mut self, term: &mir::Terminator<'tcx>, loc: mir::Location) {
        match &term.kind {
            // calls() already handles the callee. Arguments can themselves
            // contain function items with unrelated substitutions.
            TerminatorKind::Call { args, .. } | TerminatorKind::TailCall { args, .. } => {
                for arg in args {
                    self.visit_operand(&arg.node, loc);
                }
            }
            _ => self.super_terminator(term, loc),
        }
    }

    fn visit_operand(&mut self, op: &Operand<'tcx>, _: mir::Location) {
        if let TyKind::FnDef(def, args) = *op.ty(self.body, self.tcx).kind() {
            let args = self.tcx.instantiate_bound_regions_with_erased(args);
            let instance =
                Instance::try_resolve(self.tcx, TypingEnv::fully_monomorphized(), def, args)
                    .ok()
                    .flatten();
            self.record("function-item", def, args, instance);
        }
    }

    fn visit_rvalue(&mut self, value: &Rvalue<'tcx>, loc: mir::Location) {
        if let Rvalue::Aggregate(kind, _) = value {
            match **kind {
                mir::AggregateKind::Closure(def, args)
                | mir::AggregateKind::Coroutine(def, args)
                | mir::AggregateKind::CoroutineClosure(def, args) => {
                    self.record("nested-body", def, args, Some(Instance::new_raw(def, args)));
                }
                _ => {}
            }
        }
        self.super_rvalue(value, loc);
    }
}

fn calls<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, pending: &mut Vec<Instance<'tcx>>) -> Json {
    let mut sites = vec![];
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        let term = block.terminator();
        let (func, args) = match &term.kind {
            TerminatorKind::Call { func, args, .. }
            | TerminatorKind::TailCall { func, args, .. } => (func, args),
            _ => continue,
        };
        let mut fields = vec![
            ("block", Json::Uint(bb.index() as u128)),
            ("source", span_to_json(tcx, term.source_info.span)),
        ];
        if let TerminatorKind::Call { destination, .. } = &term.kind {
            let inputs = args.iter().map(|a| a.node.ty(body, tcx));
            if let Some(sig) = signature(tcx, inputs, destination.ty(body, tcx).ty) {
                fields.push(("signature", sig));
            }
        }
        let mut targets = vec![];
        let mut kind = "indirect";
        if let TyKind::FnDef(def, substs) = *func.ty(body, tcx).kind() {
            let substs = tcx.instantiate_bound_regions_with_erased(substs);
            let method = tcx.trait_item_of(def).unwrap_or(def);
            fields.extend([
                ("item", Json::Str(id(tcx, method))),
                ("name", Json::Str(name(tcx, method))),
                ("substitution", Json::Str(format!("{substs:?}"))),
                ("bounds", clauses(tcx, def, substs)),
                ("associated_types", projections(tcx, def, substs)),
            ]);
            let mut add = |instance: Instance<'tcx>, receiver: Option<Ty<'tcx>>| {
                let resolved = instance.def_id();
                let item = tcx.trait_item_of(resolved);
                let selection = if item.is_some() {
                    "override"
                } else if tcx.trait_of_assoc(resolved).is_some() {
                    "default"
                } else {
                    "function"
                };
                let mut target = vec![
                    ("definition", Json::Str(id(tcx, resolved))),
                    ("selection", Json::Str(selection.into())),
                    ("name", Json::Str(name(tcx, resolved))),
                    ("args", Json::Str(format!("{:?}", instance.args))),
                    (
                        "receiver",
                        receiver.map_or(Json::Null, |r| Json::Str(r.to_string())),
                    ),
                ];
                if matches!(instance.def, InstanceKind::Item(_)) {
                    target.push(("symbol", Json::Str(symbol(tcx, instance))));
                    target.push(("substitution", specialization::fingerprint(tcx, instance.args)));
                    if resolved.is_local() {
                        pending.push(instance);
                    }
                }
                targets.push(Json::obj(target));
            };
            match Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), def, substs) {
                Ok(Some(instance)) => match instance.def {
                    InstanceKind::Virtual(_, slot) => {
                        fields.push(("slot", Json::Uint(slot as u128)));
                        let mut known = vec![];
                        kind = if args
                            .first()
                            .and_then(|a| origins(tcx, body, &a.node, slot, &mut known))
                            .is_some()
                        {
                            "vtable"
                        } else {
                            "open"
                        };
                        let mut seen = HashSet::new();
                        for (concrete, method) in known {
                            if seen.insert((concrete, method)) {
                                add(method, Some(concrete));
                            }
                        }
                    }
                    _ => {
                        kind = "static";
                        add(instance, None);
                    }
                },
                _ => kind = "unresolved",
            }
        }
        fields.push(("kind", Json::Str(kind.into())));
        fields.push(("targets", Json::Arr(targets)));
        sites.push(Json::obj(fields));
    }
    Json::Arr(sites)
}

pub(super) fn collect(tcx: TyCtxt<'_>) -> Json {
    graph(tcx, false)
}

fn graph(tcx: TyCtxt<'_>, specialize: bool) -> Json {
    // Partitioning consumes unoptimized MIR. Keep a local snapshot for each
    // available source body before asking rustc for codegen instances.
    let mut bodies = HashMap::new();
    for local in tcx.mir_keys(()).iter().copied() {
        if !matches!(
            tcx.def_kind(local),
            DefKind::Fn | DefKind::AssocFn | DefKind::Closure
        ) {
            continue;
        }
        let source = tcx.mir_drops_elaborated_and_const_checked(local);
        if !source.is_stolen() {
            bodies.insert(local.to_def_id(), source.borrow().clone());
        }
    }
    let mut pending = Vec::new();
    let mut rows = BTreeMap::new();
    for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
        for &item in unit.items().keys() {
            if let MonoItem::Fn(instance) = item {
                if matches!(instance.def, InstanceKind::Item(def) if def.is_local()) {
                    pending.push(instance);
                    continue;
                }
            }
            if specialize {
                rows.entry(item.symbol_name(tcx).to_string())
                    .or_insert_with(|| contracts::other(tcx, item));
            }
        }
    }
    let emitted: HashSet<_> = pending.iter().copied().collect();
    // Also inspect exported monomorphic entry points which release-mode
    // inlining can remove from all codegen units.
    for &def in bodies.keys() {
        if matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
            && tcx
                .effective_visibilities(())
                .is_exported(def.expect_local())
            && tcx.generics_of(def).count() == 0
        {
            pending.push(Instance::mono(tcx, def));
        }
    }
    let mut visited = HashMap::new();
    let mut depth = 0;
    while !pending.is_empty() {
        // Reachable MIR can contain dead polymorphic recursion that codegen
        // elides. Stop with an explicit missing-body obligation at the limit.
        let current = std::mem::take(&mut pending);
        for instance in current {
            let key = symbol(tcx, instance);
            if let Some(previous) = visited.insert(key.clone(), instance) {
                assert_eq!(previous, instance, "ambiguous specialization symbol");
                continue;
            }
            let def = instance.def_id();
            let mut fields = vec![
                ("emitted", Json::Bool(emitted.contains(&instance))),
                ("definition", Json::Str(id(tcx, def))),
                ("name", Json::Str(name(tcx, def))),
                ("args", Json::Str(format!("{:?}", instance.args))),
                ("bounds", clauses(tcx, def, instance.args)),
            ];
            if specialize && matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
                fields.push(("binding", contracts::binding(tcx, instance)));
            }
            let materialized = bodies.get(&def).filter(|_| depth < 32).and_then(|body| {
                instance
                    .try_instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        TypingEnv::fully_monomorphized(),
                        ty::EarlyBinder::bind(tcx, body.clone()),
                    )
                    .ok()
            });
            if let Some(body) = materialized {
                fields.push(("calls", calls(tcx, &body, &mut pending)));
                let mut refs = References {
                    tcx,
                    body: &body,
                    pending: &mut pending,
                    rows: vec![],
                };
                refs.visit_body(&body);
                fields.push(("references", Json::Arr(refs.rows)));
                if specialize {
                    if let Some(map) = contracts::forward(tcx, &body, def) {
                        fields.push(("forward", map));
                    }
                }
                match lower(tcx, &body, def) {
                    Ok(model) => fields.push(("model", model)),
                    Err(reason) => fields.push(("unsupported", Json::Str(reason))),
                }
            } else {
                fields.push((
                    "unsupported",
                    Json::Str("MIR unavailable for specialization".into()),
                ));
            }
            assert!(rows.insert(key, Json::obj(fields)).is_none());
        }
        depth += 1;
    }
    Json::Obj(rows)
}
