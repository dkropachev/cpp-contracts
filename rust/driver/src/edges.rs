//! A call site is a terminator in the source body or in an instantiated
//! compiler shim. Walk unwind successors too. The normal-path interval
//! analysis deliberately does not supply facts for a cleanup block.
use super::*;
use rustc_hir::def::DefKind;
use rustc_middle::ty::{Instance, InstanceKind, ShimKind, TypingEnv};
use rustc_span::def_id::DefId;

pub(super) fn sysroot(tcx: TyCtxt<'_>, id: DefId) -> bool {
    !id.is_local()
        && tcx
            .used_crate_source(id.krate)
            .paths()
            .any(|path| path.starts_with(tcx.sess.opts.sysroot.path()))
}

#[derive(Default)]
pub(super) struct Inventory {
    pub sites: Vec<Json>,
    pub box_cleanup: Vec<Json>,
    pub calls: BTreeMap<String, String>,
    pub drops: Vec<(String, String, String)>,
    pub open: bool,
    pub unknown_drop: bool,
}

fn resolve<'tcx>(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> Option<Instance<'tcx>> {
    let TyKind::FnDef(def, args) = ty.kind() else {
        return None;
    };
    Instance::try_resolve(tcx, env, *def, args.skip_binder()).ok()?
}

fn glue<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Instance<'tcx>> {
    if ty.has_param()
        || ty.has_aliases()
        || !matches!(
            ty.kind(),
            TyKind::Adt(..)
                | TyKind::Tuple(..)
                | TyKind::Array(..)
                | TyKind::Slice(..)
                | TyKind::Closure(..)
        )
    {
        return None;
    }
    Instance::try_resolve(
        tcx,
        TypingEnv::fully_monomorphized(),
        tcx.lang_items().drop_glue_fn()?,
        tcx.mk_args(&[ty.into()]),
    )
    .ok()?
}

pub(super) fn collect<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    checked: &HashSet<BasicBlock>,
    boundaries: &HashMap<BasicBlock, String>,
) -> Inventory {
    collect_impl(tcx, env, body, checked, boundaries, None)
}

pub(super) fn specialized<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    emitted: &HashSet<Instance<'tcx>>,
) -> Inventory {
    collect_impl(
        tcx,
        env,
        body,
        &HashSet::new(),
        &HashMap::new(),
        Some(emitted),
    )
}

fn collect_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    checked: &HashSet<BasicBlock>,
    boundaries: &HashMap<BasicBlock, String>,
    emitted: Option<&HashSet<Instance<'tcx>>>,
) -> Inventory {
    let mut result = Inventory::default();
    let mut pending = Vec::new();
    let mut shims = HashMap::new();
    let owner = coverage::id(tcx, body.source.def_id());
    let mut visit = |body: &Body<'tcx>, caller: &str, source: bool, pending: &mut Vec<_>| {
        let env = if source {
            env
        } else {
            TypingEnv::fully_monomorphized()
        };
        // Specialization compares identical block inventories, including
        // dead blocks and no-op drops. Ordinary delegation uses reachable
        // blocks and omits unnecessary drops as before.
        let ordinary = emitted.is_none().then(|| mir::traversal::preorder(body));
        let all = emitted
            .is_some()
            .then(|| body.basic_blocks.iter_enumerated());
        for (bb, data) in ordinary
            .into_iter()
            .flatten()
            .chain(all.into_iter().flatten())
        {
            let mut noop = None;
            let (instance, normal, unwind, drop) = match &data.terminator().kind {
                TerminatorKind::Call {
                    func,
                    target,
                    unwind,
                    ..
                } => {
                    let instance = resolve(tcx, env, func.ty(body, tcx));
                    if let Some(i) = instance
                        .filter(|i| tcx.is_diagnostic_item(rustc_span::sym::mem_drop, i.def_id()))
                    {
                        let ty = i.args.type_at(0);
                        if ty.needs_drop(tcx, env) {
                            (glue(tcx, ty), *target, Some(*unwind), true)
                        } else if emitted.is_some() {
                            noop = Some(ty);
                            (None, *target, Some(*unwind), true)
                        } else {
                            (instance, *target, Some(*unwind), false)
                        }
                    } else {
                        (instance, *target, Some(*unwind), false)
                    }
                }
                TerminatorKind::Drop {
                    place,
                    target,
                    unwind,
                    ..
                } => {
                    let ty = place.ty(body, tcx).ty;
                    if !ty.needs_drop(tcx, env) {
                        if emitted.is_none() {
                            continue;
                        }
                        noop = Some(ty);
                        (None, Some(*target), Some(*unwind), true)
                    } else {
                        (glue(tcx, ty), Some(*target), Some(*unwind), true)
                    }
                }
                TerminatorKind::Assert {
                    target,
                    unwind: mir::UnwindAction::Cleanup(next),
                    ..
                } if source => {
                    result.sites.push(Json::obj(vec![
                        ("caller", Json::Str(caller.into())),
                        ("block", cleanup::block(bb)),
                        ("cleanup", Json::Bool(data.is_cleanup)),
                        ("normal", cleanup::block(*target)),
                        ("unwind", cleanup::block(*next)),
                        ("kind", Json::Str("unwind".into())),
                    ]));
                    continue;
                }
                TerminatorKind::Goto { .. }
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Return
                | TerminatorKind::UnwindResume
                | TerminatorKind::UnwindTerminate(_) => continue,
                // A tail call inherits the caller's unwind continuation.
                // Preserve the site and any known identity even though
                // tail-call transfer is not supported by the verifier.
                TerminatorKind::TailCall { func, .. } => {
                    (resolve(tcx, env, func.ty(body, tcx)), None, None, false)
                }
                // No ordinary source exit audit is run on compiler shims.
                // A control effect we cannot justify keeps this shim open.
                _ if !source => {
                    result.unknown_drop = true;
                    continue;
                }
                _ => continue,
            };
            let mut row = vec![
                ("caller", Json::Str(caller.into())),
                ("block", cleanup::block(bb)),
                ("cleanup", Json::Bool(data.is_cleanup)),
                ("normal", normal.map_or(Json::Null, cleanup::block)),
                (
                    "unwind",
                    unwind.map_or_else(|| Json::Str("caller".into()), cleanup::unwind),
                ),
            ];
            if source {
                if let Some(id) = boundaries.get(&bb) {
                    row.push(("boundary", Json::Str(id.clone())));
                }
            }
            let mut kind = if let Some(ty) = noop {
                row.push((
                    "drop_type",
                    specialization::fingerprint(tcx, tcx.erase_and_anonymize_regions(ty)),
                ));
                "noop-drop"
            } else if drop {
                "unknown-drop"
            } else {
                "open"
            };
            if let Some(inst) = instance {
                let def = inst.def_id();
                let hash = coverage::id(tcx, def);
                let provider = origins::safety_provider(tcx, def);
                row.push(("callee", Json::Str(hash.clone())));
                row.push(("provider", Json::Str(provider.clone())));
                if let Some(emitted) = emitted {
                    row.extend(poll_instances::details(tcx, inst, emitted));
                }
                match inst.def {
                    _ if unwind.is_none() => {}
                    InstanceKind::Shim(
                        shim @ (ShimKind::DropGlue(..) | ShimKind::ClosureOnce { .. }),
                    ) if !inst.args.has_param() && !inst.args.has_aliases() => {
                        if !shims.contains_key(&inst) {
                            let template = tcx.instance_mir(inst.def);
                            if let Ok(mir) = inst.try_instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                TypingEnv::fully_monomorphized(),
                                ty::EarlyBinder::bind(tcx, template.clone()),
                            ) {
                                // Debug rendering alone can collide for equally named
                                // types loaded from distinct crates.
                                let ty = tcx.type_id_hash(inst.args.type_at(0));
                                let body = safety_analysis::compute_mir_sha256(tcx, &mir);
                                let digest = safety_analysis::sha256_hex(
                                    format!("{hash}:{provider}:{ty:?}:{body}").as_bytes(),
                                );
                                if let Some(emitted) = emitted {
                                    if let Some(graph) = box_cleanup::capture(
                                        tcx, inst, &mir, &digest, &body, emitted,
                                    ) {
                                        result.box_cleanup.push(graph);
                                    }
                                }
                                shims.insert(inst, digest.clone());
                                pending.push((mir, digest));
                            }
                        }
                        if let Some(digest) = shims.get(&inst) {
                            row.push(("shim", Json::Str(digest.clone())));
                            kind = if matches!(shim, ShimKind::DropGlue(..)) {
                                "glue"
                            } else {
                                "once"
                            };
                        }
                    }
                    InstanceKind::Item(_) if tcx.def_kind(def) == DefKind::Closure => {
                        kind = "closure";
                    }
                    InstanceKind::Item(_)
                        if !source
                            && tcx.def_kind(def) == DefKind::AssocFn
                            && tcx.associated_item(def).trait_item_def_id().is_some_and(
                                |item| Some(tcx.parent(item)) == tcx.lang_items().drop_trait(),
                            ) =>
                    {
                        kind = "destructor";
                        let edge = (tcx.def_path_str(def), hash, provider);
                        if !result.drops.contains(&edge) {
                            result.drops.push(edge);
                        }
                    }
                    InstanceKind::Item(_)
                        if source && checked.contains(&bb) && sysroot(tcx, def) =>
                    {
                        kind = "checked"
                    }
                    InstanceKind::Item(_) => {
                        kind = "call";
                        result.calls.insert(hash, provider);
                    }
                    _ => {}
                }
            }
            result.open |= kind == "open";
            result.unknown_drop |= kind == "unknown-drop";
            row.push(("kind", Json::Str(kind.into())));
            result.sites.push(Json::obj(row));
        }
    };
    visit(body, &owner, true, &mut pending);
    while let Some((body, key)) = pending.pop() {
        visit(&body, &key, false, &mut pending);
    }
    result
}
