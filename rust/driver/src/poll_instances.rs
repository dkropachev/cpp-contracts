//! Observe actual poll instances selected by a code-generating parent.
//! The defining crate's pre-optimization blocks need independent source
//! origins. Block numbers only identify sites within one MIR body.
use super::*;
use coverage::id;
use rustc_middle::mono::MonoItem;
use rustc_span::{def_id::DefId, FileName};
use specialization::fingerprint;
use ty::{Instance, InstanceKind, ShimKind, TypingEnv};

pub(super) fn enabled() -> bool {
    // Other builds (for example feature certification) also enumerate
    // emitted items but never set up a dependency proof environment.
    env::var_os("CPP_CONTRACTS_RUST_VERIFY_DEPS").is_some()
        && env::var_os("CPP_CONTRACTS_RUST_POLL_PROVIDERS").is_some()
        && env::var_os("CPP_CONTRACTS_RUST_VERIFY_INSTANCES").is_some()
}

fn selected(tcx: TyCtxt<'_>, def: DefId) -> Option<DefId> {
    let item = tcx.opt_associated_item(def)?;
    item.trait_item_def_id()
        .or_else(|| (tcx.trait_of_assoc(def) == Some(tcx.parent(def))).then_some(def))
}

pub(super) fn details<'tcx>(
    tcx: TyCtxt<'tcx>,
    inst: Instance<'tcx>,
    emitted: &HashSet<Instance<'tcx>>,
) -> Vec<(&'static str, Json)> {
    let symbol = if !inst.args.has_param()
        && !inst.args.has_aliases()
        && matches!(inst.def, InstanceKind::Item(_) | InstanceKind::Shim(_))
    {
        Json::Str(tcx.symbol_name(inst).to_string())
    } else {
        Json::Null
    };
    let mut fields = vec![
        (
            "trait_item",
            selected(tcx, inst.def_id()).map_or(Json::Null, |item| Json::Str(id(tcx, item))),
        ),
        ("symbol", symbol),
        ("substitution", fingerprint(tcx, inst.args)),
        ("emitted", Json::Bool(emitted.contains(&inst))),
    ];
    if matches!(inst.def, InstanceKind::Shim(ShimKind::DropGlue(..))) {
        fields.push(("drop_type", fingerprint(tcx, inst.args.type_at(0))));
    }
    fields
}

pub(super) fn identity<'tcx>(
    tcx: TyCtxt<'tcx>,
    inst: Instance<'tcx>,
    emitted: &HashSet<Instance<'tcx>>,
) -> Json {
    let mut fields = details(tcx, inst, emitted);
    fields.push(("definition", Json::Str(id(tcx, inst.def_id()))));
    fields.push((
        "provider",
        Json::Str(origins::safety_provider(tcx, inst.def_id())),
    ));
    Json::obj(fields)
}

// The compiler's exported file ID incorporates an absolute path. Keep
// the entire name relative to the defining crate root (not a basename),
// its source hash and compiler crate identity across clean checkouts.
fn span_key(tcx: TyCtxt<'_>, span: Span) -> Option<Json> {
    if span.is_dummy() || span.lo() >= span.hi() {
        return None;
    }
    let files = tcx.sess.source_map();
    let file = files.lookup_source_file(span.lo());
    if span.hi() > file.end_position() || !matches!(file.name, FileName::Real(_)) {
        return None;
    }
    let root = tcx.def_span(file.cnum.as_def_id());
    if root.is_dummy() {
        return None;
    }
    let source = files.lookup_source_file(root.lo());
    if source.cnum != file.cnum || !matches!(source.name, FileName::Real(_)) {
        return None;
    }
    let name = |f: &rustc_span::SourceFile| {
        PathBuf::from(f.name.prefer_remapped_unconditionally().to_string())
    };
    let root_name = name(&source);
    let dir = root_name.parent()?;
    let path = name(&file);
    let relative = path.strip_prefix(dir).ok()?;
    if relative
        .components()
        .any(|c| !matches!(c, std::path::Component::Normal(_)))
        || files.files().iter().any(|f| {
            f.cnum == file.cnum
                && f.stable_id != file.stable_id
                && f.src_hash == file.src_hash
                && name(f).strip_prefix(dir).ok() == Some(relative)
        })
    {
        return None;
    }
    let stable = tcx.stable_crate_id(file.cnum).as_u64();
    Some(Json::obj(vec![
        (
            "file",
            Json::Str(format!(
                "{stable:016x}:{}:{}",
                file.src_hash,
                relative.display()
            )),
        ),
        (
            "lo",
            Json::Uint(file.original_relative_byte_pos(span.lo()).0 as u128),
        ),
        (
            "hi",
            Json::Uint(file.original_relative_byte_pos(span.hi()).0 as u128),
        ),
    ]))
}

fn origin<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    concrete: bool,
) -> Option<Json> {
    let data = &body.basic_blocks[bb];
    let t = data.terminator();
    let (kind, method, ty, generic_type) = match &t.kind {
        TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => {
            let kind = if matches!(t.kind, TerminatorKind::Call { .. }) {
                "call"
            } else {
                "tail"
            };
            match *func.ty(body, tcx).kind() {
                TyKind::FnDef(def, args)
                    if tcx.is_diagnostic_item(rustc_span::sym::mem_drop, def) =>
                {
                    ("drop", None, Some(args.skip_binder().type_at(0)), None)
                }
                TyKind::FnDef(def, args) => (kind, Some(def), None, Some(args.skip_binder())),
                _ => (kind, None, None, None),
            }
        }
        TerminatorKind::Drop { place, .. } => ("drop", None, Some(place.ty(body, tcx).ty), None),
        _ => return None,
    };
    let scope = &body.source_scopes[t.source_info.scope];
    let span = if scope.inlined.is_none() && scope.inlined_parent_scope.is_none() {
        span_key(tcx, t.source_info.span)
    } else {
        None
    };
    Some(Json::obj(vec![
        ("block", cleanup::block(bb)),
        ("kind", Json::Str(kind.into())),
        ("cleanup", Json::Bool(data.is_cleanup)),
        (
            "method",
            method.map_or(Json::Null, |d| Json::Str(id(tcx, d))),
        ),
        ("span", span.unwrap_or(Json::Null)),
        // A single source expression can lower to several drops or
        // to several calls of the same trait method. Match the generic
        // bodies with their pre-substitution types, never an ordinal.
        (
            "generic_type",
            if concrete {
                Json::Null
            } else if let Some(args) = generic_type {
                fingerprint(tcx, tcx.erase_and_anonymize_regions(args))
            } else {
                ty.map_or(Json::Null, |ty| {
                    fingerprint(tcx, tcx.erase_and_anonymize_regions(ty))
                })
            },
        ),
        (
            "drop_type",
            ty.filter(|_| concrete)
                .map_or(Json::Null, |ty| fingerprint(tcx, ty)),
        ),
    ]))
}

pub(super) fn origins<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, concrete: bool) -> Json {
    Json::Arr(
        body.basic_blocks
            .indices()
            .filter_map(|bb| origin(tcx, body, bb, concrete))
            .collect(),
    )
}

fn inventory<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    emitted: &HashSet<Instance<'tcx>>,
    concrete: bool,
) -> Json {
    let env = if concrete {
        TypingEnv::fully_monomorphized()
    } else {
        TypingEnv::post_analysis(tcx, body.source.def_id())
    };
    let edges = edges::specialized(tcx, env, body, emitted);
    Json::obj(vec![
        (
            "mir_sha256",
            Json::Str(safety_analysis::compute_mir_sha256(tcx, body)),
        ),
        ("block_count", Json::Uint(body.basic_blocks.len() as u128)),
        ("interaction_sites", Json::Arr(edges.sites)),
        ("box_cleanup", Json::Arr(edges.box_cleanup)),
        ("origins", origins(tcx, body, concrete)),
        ("open", Json::Bool(edges.open)),
        ("unknown_drop", Json::Bool(edges.unknown_drop)),
    ])
}

fn instantiate<'tcx>(tcx: TyCtxt<'tcx>, inst: Instance<'tcx>) -> Option<Body<'tcx>> {
    if !tcx.is_mir_available(inst.def_id()) {
        return None;
    }
    let body = tcx.instance_mir(inst.def);
    inst.try_instantiate_mir_and_normalize_erasing_regions(
        tcx,
        TypingEnv::fully_monomorphized(),
        ty::EarlyBinder::bind(tcx, body.clone()),
    )
    .ok()
}

fn field<'a>(json: &'a Json, key: &str) -> Option<&'a Json> {
    let Json::Obj(row) = json else { return None };
    row.get(key)
}

fn same_source(a: &Json, b: &Json) -> bool {
    matches!(field(a, "span"), Some(Json::Obj(_)))
        && ["span", "method", "cleanup", "kind"]
            .iter()
            .all(|key| field(a, key) == field(b, key))
}

struct Call<'tcx> {
    inst: Instance<'tcx>,
    block: BasicBlock,
    origin: Json,
}

fn poll<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, source: Option<&Json>) -> Option<Call<'tcx>> {
    let method = tcx.lang_items().future_poll_fn()?;
    let mut calls = body
        .basic_blocks
        .iter_enumerated()
        .filter_map(|(bb, data)| {
            let TerminatorKind::Call {
                func,
                target: Some(_),
                ..
            } = &data.terminator().kind
            else {
                return None;
            };
            let TyKind::FnDef(def, args) = *func.ty(body, tcx).kind() else {
                return None;
            };
            if data.is_cleanup || def != method {
                return None;
            }
            let origin = origin(tcx, body, bb, true)?;
            if source.is_some_and(|s| !same_source(s, &origin)) {
                return None;
            }
            Some((bb, origin, args.skip_binder()))
        });
    let (block, origin, args) = calls.next()?;
    if calls.next().is_some() || args.has_param() || args.has_aliases() {
        return None;
    }
    let TyKind::Adt(receiver, _) = args.type_at(0).kind() else {
        return None;
    };
    if (source.is_none() && !receiver.is_enum()) || (source.is_some() && !receiver.is_struct()) {
        return None;
    }
    let inst =
        Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), method, args).ok()??;
    if !matches!(inst.def, InstanceKind::Item(_)) || selected(tcx, inst.def_id()) != Some(method) {
        return None;
    }
    Some(Call {
        inst,
        block,
        origin,
    })
}

fn link<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    site: &Json,
    origins: &[Json],
) -> Option<Call<'tcx>> {
    let call = field(site, "poll")?;
    let block = field(call, "block")?;
    let src = origins
        .iter()
        .find(|row| field(row, "block") == Some(block))?;
    if origins.iter().filter(|a| same_source(src, a)).count() != 1 {
        return None;
    }
    let target = poll(tcx, body, Some(src))?;
    let def = target.inst.def_id();
    if field(call, "callee")? != &Json::Str(id(tcx, def))
        || field(call, "provider")? != &Json::Str(origins::safety_provider(tcx, def))
    {
        return None;
    }
    Some(target)
}

fn site<'tcx>(
    tcx: TyCtxt<'tcx>,
    emitted: &HashSet<Instance<'tcx>>,
    body: Option<&Body<'tcx>>,
    site: &Json,
    origins: &[Json],
) -> Json {
    let outer = body.and_then(|body| link(tcx, body, site, origins));
    let inner = outer
        .as_ref()
        .and_then(|c| instantiate(tcx, c.inst))
        .and_then(|body| poll(tcx, &body, None));
    let snapshot = inner
        .as_ref()
        .filter(|c| tcx.is_mir_available(c.inst.def_id()));
    let generic = snapshot.map(|c| inventory(tcx, tcx.instance_mir(c.inst.def), emitted, false));
    let concrete = snapshot
        .and_then(|c| instantiate(tcx, c.inst))
        .map(|b| inventory(tcx, &b, emitted, true));
    let mut row = vec![
        (
            "block",
            field(site, "poll")
                .and_then(|c| field(c, "block"))
                .cloned()
                .unwrap_or(Json::Null),
        ),
        ("generic", generic.unwrap_or(Json::Null)),
        ("concrete", concrete.unwrap_or(Json::Null)),
    ];
    for (name, block, source, call) in [
        ("wrapper", "wrapper_block", "wrapper_origin", outer),
        ("inner", "inner_block", "inner_origin", inner),
    ] {
        row.push((
            name,
            call.as_ref()
                .map_or(Json::Null, |c| identity(tcx, c.inst, emitted)),
        ));
        row.push((
            block,
            call.as_ref()
                .map_or(Json::Null, |c| cleanup::block(c.block)),
        ));
        row.push((source, call.map_or(Json::Null, |c| c.origin)));
    }
    Json::obj(row)
}

fn attach_in<'tcx>(
    tcx: TyCtxt<'tcx>,
    functions: &mut [Json],
    emitted: &HashSet<Instance<'tcx>>,
    owners: &BTreeMap<String, BTreeMap<String, Instance<'tcx>>>,
    providers: &HashSet<String>,
) {
    for function in functions {
        let Json::Obj(fields) = function else {
            continue;
        };
        let Some(Json::Obj(mir)) = fields.get_mut("mir_safety") else {
            continue;
        };
        for key in ["closures", "coroutine_bodies"] {
            if let Some(Json::Arr(children)) = mir.get_mut(key) {
                attach_in(tcx, children, emitted, owners, providers);
            }
        }
        let (Some(snapshot), Some(Json::Arr(origins))) =
            (mir.get("await_protocol"), mir.get("poll_origins"))
        else {
            continue;
        };
        let (Some(Json::Str(def)), Some(Json::Arr(sites))) =
            (field(snapshot, "def_hash"), field(snapshot, "sites"))
        else {
            continue;
        };
        let sites: Vec<_> = sites.iter().filter(|s| {
            matches!(field(s,"poll").and_then(|p|field(p,"provider")),Some(Json::Str(hash)) if providers.contains(hash))
        }).collect();
        if sites.is_empty() {
            continue;
        }
        let mut rows = Vec::new();
        if let Some(items) = owners.get(def) {
            for &inst in items.values() {
                let body = instantiate(tcx, inst);
                let calls = sites
                    .iter()
                    .map(|s| site(tcx, emitted, body.as_ref(), s, origins))
                    .collect();
                rows.push(Json::obj(vec![
                    ("coroutine", identity(tcx, inst, emitted)),
                    ("sites", Json::Arr(calls)),
                ]));
            }
        }
        mir.insert("poll_instances".into(), Json::Arr(rows));
    }
}

pub(super) fn attach<'tcx>(tcx: TyCtxt<'tcx>, functions: &mut [Json]) {
    // Package names only scope the requested Cargo build. The poll site
    // must resolve by the loaded provider and exact method definition.
    let requested: HashSet<_> = env::var("CPP_CONTRACTS_RUST_POLL_PROVIDERS")
        .unwrap_or_default()
        .split(',')
        .filter(|s| !s.is_empty())
        .map(|s| s.replace('-', "_"))
        .collect();
    let providers: HashSet<_> = tcx
        .crates(())
        .iter()
        .copied()
        .filter(|&c| requested.contains(tcx.crate_name(c).as_str()))
        .map(|c| tcx.crate_hash(c).to_string())
        .collect();
    if providers.is_empty() {
        return;
    }
    let mut emitted = HashSet::new();
    let mut owners = BTreeMap::<String, BTreeMap<String, Instance<'tcx>>>::new();
    for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
        for item in unit.items().keys() {
            let MonoItem::Fn(inst) = *item else { continue };
            if !emitted.insert(inst) {
                continue;
            }
            let InstanceKind::Item(def) = inst.def else {
                continue;
            };
            if def.is_local() && tcx.is_coroutine(def) {
                owners
                    .entry(id(tcx, def))
                    .or_default()
                    .insert(tcx.symbol_name(inst).to_string(), inst);
            }
        }
    }
    attach_in(tcx, functions, &emitted, &owners, &providers);
}
