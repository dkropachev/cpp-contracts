//! Join the pre-inline specialization graph to the exact HIR declaration
//! and to rustc's independently instantiated codegen signature.
use super::*;
use crate::specialization::fingerprint;

#[allow(deprecated)]
fn docs(tcx: TyCtxt<'_>, def: LocalDefId) -> Vec<String> {
    tcx.get_all_attrs(def)
        .iter()
        .filter_map(|attr| attr.doc_str())
        .map(|s| s.to_string())
        .filter(|s| s.starts_with("cpp-contracts:"))
        .collect()
}

fn definition(tcx: TyCtxt<'_>, local: LocalDefId) -> Json {
    let def = local.to_def_id();
    let source = tcx.hir_span_with_body(tcx.local_def_id_to_hir_id(local));
    let method = tcx.trait_item_of(def).unwrap_or(def);
    let direct = docs(tcx, local);
    // An implementation may not silently replace a trait requirement.
    // For now require identical clauses and parameter bindings.
    let contract = method.as_local().and_then(|item| {
        let inherited = docs(tcx, item);
        if item == local {
            return (!direct.is_empty()).then_some(direct);
        }
        let names = |d: LocalDefId| {
            tcx.fn_arg_idents(d)
                .iter()
                .map(|id| id.map(|i| i.name))
                .collect::<Vec<_>>()
        };
        (!inherited.is_empty()
            && (direct.is_empty() || direct == inherited)
            && names(local) == names(item))
        .then_some(inherited)
    });
    Json::obj(vec![
        ("owner", origins::owner(tcx, local)),
        ("source", span_to_json(tcx, source)),
        (
            "expansion",
            if tcx.needs_hir_hash() {
                Json::Arr(origins::expansion(tcx, tcx.def_span(def)))
            } else {
                Json::Null
            },
        ),
        ("item", Json::Str(id(tcx, method))),
        ("parameters", specialization::parameters(tcx, def)),
        (
            "contract",
            contract.map_or(Json::Null, |docs| {
                Json::Arr(docs.into_iter().map(Json::Str).collect())
            }),
        ),
    ])
}

pub(crate) fn inventory(tcx: TyCtxt<'_>) -> Json {
    let definitions = tcx
        .hir_body_owners()
        .filter(|&d| matches!(tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn))
        .map(|d| (id(tcx, d.to_def_id()), definition(tcx, d)))
        .collect();
    // Include exported trait methods with no default body. They have no
    // emitted copy here but a downstream crate can provide one.
    let external = tcx
        .iter_local_def_id()
        .filter(|&d| {
            matches!(tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn)
                && tcx.effective_visibilities(()).is_reachable(d)
                && has_type_or_const_generics(tcx, d.to_def_id())
        })
        .map(|d| (id(tcx, d.to_def_id()), span_to_json(tcx, tcx.def_span(d))))
        .collect();
    // Clone source bodies before partitioning consumes any of them.
    Json::obj(vec![
        ("definitions", Json::Obj(definitions)),
        ("external", Json::Obj(external)),
        ("instances", graph(tcx, true)),
    ])
}

// Keep unsupported and non-local symbols in the same denominator as
// proved items. A shim need not have the argument schema of its DefId.
pub(super) fn other<'tcx>(tcx: TyCtxt<'tcx>, item: MonoItem<'tcx>) -> Json {
    let def = item.def_id();
    let mut fields = vec![
        ("definition", Json::Str(id(tcx, def))),
        ("name", Json::Str(name(tcx, def))),
        ("emitted", Json::Bool(true)),
        ("provider", Json::Str(origins::safety_provider(tcx, def))),
    ];
    let reason = match item {
        MonoItem::Fn(instance) => {
            fields.push(("args", Json::Str(format!("{:?}", instance.args))));
            fields.push(("substitution", fingerprint(tcx, instance.args)));
            if matches!(instance.def, InstanceKind::Item(_))
                && matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
            {
                fields.push(("map", substitutions(tcx, instance)));
                "external function"
            } else {
                "compiler-generated instance"
            }
        }
        MonoItem::Static(_) => "static",
        MonoItem::GlobalAsm(_) => "global assembly",
    };
    fields.push(("unsupported", Json::Str(reason.into())));
    Json::obj(fields)
}

pub(super) fn binding<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Json {
    Json::obj(vec![
        ("map", substitutions(tcx, instance)),
        ("substitution", fingerprint(tcx, instance.args)),
        (
            "selection",
            specialization::capture(tcx, MonoItem::Fn(instance), ""),
        ),
    ])
}

fn substitutions<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Json {
    let def = instance.def_id();
    let params = tcx.generics_of(def);
    let entries = instance
        .args
        .iter()
        .enumerate()
        .map(|(i, arg)| {
            let param = params.param_at(i, tcx);
            Json::obj(vec![
                ("index", Json::Uint(i as u128)),
                ("parameter", Json::Str(param.name.to_string())),
                ("kind", Json::Str(param.kind.descr().into())),
                ("argument", Json::Str(format!("{arg:?}"))),
                ("identity", fingerprint(tcx, arg)),
            ])
        })
        .collect();
    Json::Arr(entries)
}

// Recognize an acyclic, side-effect-free wrapper around one call. Every
// branch reaches that call and returns its unmodified result. The caller's
// postcondition must hold for *every* concrete target independently.
pub(super) fn forward<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, def: DefId) -> Option<Json> {
    if !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
        || tcx
            .fn_sig(def)
            .instantiate_identity()
            .skip_binder()
            .safety()
            == Safety::Unsafe
        || body_contains_unsafe(tcx, def.expect_local())
        || !scalar(body.return_ty())
        || !body.args_iter().all(|l| scalar(body.local_decls[l].ty))
    {
        return None;
    }
    let mut call = None;
    let mut copies = HashMap::new();
    let mut exits = Vec::new();
    let mut jumps = HashSet::new();
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        if block.is_cleanup {
            return None;
        }
        for s in &block.statements {
            match &s.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => (),
                StatementKind::Assign(pair) => {
                    let (place, rhs) = &**pair;
                    let dst = place.as_local()?;
                    if dst.index() <= body.arg_count {
                        return None;
                    }
                    match *body.local_decls[dst].ty.kind() {
                        TyKind::Ref(_, _, mode) if !mode.is_mut() => match rhs {
                            Rvalue::Use(_, _)
                            | Rvalue::Cast(
                                mir::CastKind::PointerCoercion(PointerCoercion::Unsize, _),
                                _,
                                _,
                            ) => (),
                            Rvalue::Ref(_, mir::BorrowKind::Shared, p)
                                if matches!(
                                    p.projection.as_ref(),
                                    [mir::ProjectionElem::Deref]
                                ) =>
                            {
                                ()
                            }
                            _ => return None,
                        },
                        _ if scalar(body.local_decls[dst].ty) => {
                            let Rvalue::Use(src, _) = rhs else {
                                return None;
                            };
                            let input = src.place()?.as_local()?;
                            if copies.insert(dst, input).is_some() {
                                return None;
                            }
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        let term = block.terminator();
        if term.successors().any(|next| next.index() <= bb.index()) {
            return None;
        }
        match &term.kind {
            TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } => {
                jumps.extend(term.successors())
            }
            TerminatorKind::Call {
                args,
                destination,
                target: Some(next),
                unwind: mir::UnwindAction::Continue,
                ..
            } if *destination == Place::return_place() && call.is_none() => {
                call = Some((*next, args))
            }
            TerminatorKind::Return => exits.push(bb),
            _ => return None,
        }
    }
    let (ret, args) = call?;
    if exits != [ret] || jumps.contains(&ret) {
        return None;
    }
    let mut map = Vec::new();
    for (n, arg) in args.iter().enumerate() {
        let ty = arg.node.ty(body, tcx);
        if n == 0 && matches!(ty.kind(), TyKind::Ref(_, _, mode) if !mode.is_mut()) {
            continue;
        }
        if !scalar(ty) {
            return None;
        }
        let mut src = arg.node.place()?.as_local()?;
        let mut seen = HashSet::new();
        while let Some(&next) = copies.get(&src) {
            if !seen.insert(src) {
                return None;
            }
            src = next;
        }
        if src.index() == 0 || src.index() > body.arg_count {
            return None;
        }
        map.push(Json::Uint(src.index() as u128));
    }
    Some(Json::Arr(map))
}
