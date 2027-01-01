//! Observe the whole Cargo codegen partition, including unsupported rows.
//! Snapshot pre-optimization bodies before asking for any mono items.
use super::*;
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hashes::Hash128;
use rustc_hir::def::DefKind;
use rustc_middle::mono::MonoItem;
use rustc_session::config::OutputType;

fn fingerprint(tcx: TyCtxt<'_>, value: impl StableHash) -> Json {
    let key = tcx.with_stable_hashing_context(|mut hcx| {
        let mut hasher = StableHasher::new();
        value.stable_hash(&mut hcx, &mut hasher);
        hasher.finish::<Hash128>()
    });
    Json::Str(format!("{key:?}"))
}

fn scalar(t: Ty<'_>) -> bool {
    matches!(t.kind(), TyKind::Bool | TyKind::Uint(_) | TyKind::Int(_))
}

// Extract source and MIR signatures separately, before converting
// internal type identities to display strings. Return place is slot zero.
fn signature<'tcx>(tcx: TyCtxt<'tcx>, types: impl Iterator<Item = Ty<'tcx>>) -> Option<Json> {
    let mut slots = Vec::new();
    for (slot, t) in types.enumerate() {
        let role = match t.kind() {
            _ if scalar(t) => "scalar",
            TyKind::Ref(_, inner, mode) if slot > 0 && mode.is_mut() && scalar(*inner) => "cell",
            TyKind::Adt(..)
                if slot > 0 && t.needs_drop(tcx, ty::TypingEnv::fully_monomorphized()) =>
            {
                "owner"
            }
            _ => return None,
        };
        slots.push(Json::obj(vec![
            ("role", Json::Str(role.into())),
            ("type", Json::Str(t.to_string())),
            ("type_hash", fingerprint(tcx, t)),
        ]));
    }
    Some(Json::Arr(slots))
}

fn stage<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: ty::Instance<'tcx>,
    generic: &Body<'tcx>,
    query: &str,
) -> Option<Json> {
    let env = ty::TypingEnv::fully_monomorphized();
    let body = instance
        .try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            env,
            ty::EarlyBinder::bind(tcx, generic.clone()),
        )
        .ok()?;
    if body.source.def_id() != instance.def_id() || !scalar(body.return_ty()) {
        return None;
    }
    let args = body.arg_count + 1;
    if body.local_decls.iter().skip(args).any(|decl| {
        let t = decl.ty;
        !(scalar(t) || t.is_unit() || t.is_never())
    }) {
        return None;
    }
    let sig = signature(tcx, body.local_decls.iter().take(args).map(|decl| decl.ty))?;
    let Json::Obj(mut graph) = lowering::stage(tcx, &body, query, effects::GraphMode::Refinement)?
    else {
        return None;
    };
    graph.insert("body_hash".into(), fingerprint(tcx, &body));
    graph.insert("signature".into(), sig);
    graph.insert("instance_id".into(), fingerprint(tcx, instance));
    Some(Json::Obj(graph))
}

fn pair<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: ty::Instance<'tcx>,
    input: &Body<'tcx>,
    optimized: &Body<'tcx>,
) -> Option<Json> {
    let id = instance.def_id().as_local()?;
    if !std::ptr::eq(optimized, tcx.optimized_mir(id))
        || tcx.features().ergonomic_clones()
        || tcx.fn_sig(id).instantiate_identity().skip_binder().abi() != rustc_abi::ExternAbi::Rust
    {
        return None;
    }
    let sig = instance
        .try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            ty::TypingEnv::fully_monomorphized(),
            tcx.fn_sig(id),
        )
        .ok()?;
    let sig = tcx.instantiate_bound_regions_with_erased(sig);
    let Json::Obj(mut source) = preservation::capture_instance(tcx, id, Some(instance))? else {
        return None;
    };
    source.insert(
        "signature".into(),
        signature(
            tcx,
            std::iter::once(sig.output()).chain(sig.inputs().iter().copied()),
        )?,
    );
    source.insert(
        "def_hash".into(),
        Json::Str(tcx.def_path_hash(instance.def_id()).0.to_string()),
    );
    source.insert("instance_id".into(), fingerprint(tcx, instance));
    let mir = stage(tcx, instance, input, MIR_STAGE)?;
    Some(Json::obj(vec![
        ("instance_id", fingerprint(tcx, instance)),
        ("source", Json::Obj(source)),
        ("mir", mir),
        (
            "optimized",
            stage(tcx, instance, optimized, "instance_mir")?,
        ),
    ]))
}

pub(super) fn collect(tcx: TyCtxt<'_>) -> Json {
    if !tcx.sess.opts.output_types.contains_key(&OutputType::Exe)
        || tcx.sess.opts.unstable_opts.no_codegen
    {
        return Json::Null;
    }
    let mut inputs = HashMap::new();
    let mut definitions = Vec::new();
    for id in tcx.hir_body_owners() {
        let kind = tcx.def_kind(id);
        if !matches!(kind, DefKind::Fn | DefKind::AssocFn | DefKind::Closure) {
            continue;
        }
        let mut before = Json::Null;
        if !matches!(kind, DefKind::Closure) {
            let input = tcx.mir_drops_elaborated_and_const_checked(id);
            if !input.is_stolen() {
                let body = input.borrow();
                before = fingerprint(tcx, &*body);
                if !tcx.asyncness(id).is_async()
                    && (scalar(body.return_ty())
                        || matches!(body.return_ty().kind(), TyKind::Param(_)))
                {
                    inputs.insert(id, body.clone());
                }
            }
        }
        definitions.push(Json::obj(vec![
            ("pre_optimization_hash", before),
            (
                "def_hash",
                Json::Str(tcx.def_path_hash(id.to_def_id()).0.to_string()),
            ),
            ("kind", Json::Str(format!("{kind:?}"))),
            ("name", Json::Str(tcx.def_path_str(id.to_def_id()))),
            ("location", span_to_json(tcx, tcx.def_span(id))),
        ]));
    }
    let mut instances = Vec::new();
    let mut units = Vec::new();
    for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
        let name = unit.name().to_string();
        units.push(name.clone());
        for item in unit.items().keys() {
            let MonoItem::Fn(instance) = *item else {
                continue;
            };
            let id = instance.def_id();
            let mut observation = Json::Null;
            let mut optimized = Json::Null;
            let mut sites = Vec::new();
            let ordinary = matches!(instance.def, ty::InstanceKind::Item(_));
            if ordinary || matches!(instance.def, ty::InstanceKind::Shim(_)) {
                let body = tcx.instance_mir(instance.def);
                optimized = fingerprint(tcx, body);
                if ordinary {
                    observation = id
                        .as_local()
                        .and_then(|id| inputs.get(&id))
                        .and_then(|input| pair(tcx, instance, input, body))
                        .unwrap_or(Json::Null);
                }
                for (scope, data) in body.source_scopes.iter_enumerated() {
                    if let Some((callee, span)) = data.inlined {
                        sites.push(Json::obj(vec![
                            ("scope", Json::Uint(scope.index() as u128)),
                            (
                                "def_hash",
                                Json::Str(tcx.def_path_hash(callee.def_id()).0.to_string()),
                            ),
                            ("callee", Json::Str(callee.to_string())),
                            ("scope_instance_id", fingerprint(tcx, callee)),
                            ("call", span_to_json(tcx, span)),
                        ]));
                    }
                }
            }
            instances.push(Json::obj(vec![
                ("unit", Json::Str(name.clone())),
                ("def_hash", Json::Str(tcx.def_path_hash(id).0.to_string())),
                ("instance_id", fingerprint(tcx, instance)),
                ("instance", Json::Str(instance.to_string())),
                (
                    "symbol",
                    Json::Str(tcx.symbol_name(instance).name.to_string()),
                ),
                ("local_item", Json::Bool(ordinary && id.is_local())),
                ("inlined", Json::Arr(sites)),
                ("optimized_hash", optimized),
                ("pair", observation),
            ]));
        }
    }
    units.sort();
    instances.sort_by_cached_key(|v| {
        let Json::Obj(fields) = v else { unreachable!() };
        format!("{:?} {:?}", fields["unit"], fields["instance_id"])
    });
    let outputs = tcx.output_filenames(());
    let artifacts = tcx
        .crate_types()
        .iter()
        .map(|kind| {
            let path = rustc_session::output::out_filename(
                tcx.sess,
                *kind,
                outputs,
                tcx.crate_name(rustc_span::def_id::LOCAL_CRATE),
            );
            Json::Str(path.as_path().to_string_lossy().into_owned())
        })
        .collect();
    Json::obj(vec![
        ("definitions", Json::Arr(definitions)),
        ("instances", Json::Arr(instances)),
        (
            "units",
            Json::Arr(units.into_iter().map(Json::Str).collect()),
        ),
        ("settings", lowering::settings(tcx)),
        ("artifacts", Json::Arr(artifacts)),
    ])
}
