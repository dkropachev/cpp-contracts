//! Relate emitted items to their defining crate, and inspect actual shim MIR.
//! Use compiler identities for cross-crate comparisons. Pretty-printed paths
//! change with the importing crate, even when the definition is identical.
use super::*;
use crate::coverage::id;
use rustc_data_structures::fingerprint::Fingerprint;
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hir::def::{CtorKind, DefKind};
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::{
    GenericArgs, Instance, InstanceKind, ShimKind, TypeVisitableExt, TypingEnv,
};
use rustc_span::def_id::DefId;

pub(super) fn fingerprint(tcx: TyCtxt<'_>, value: impl StableHash) -> Json {
    let result: Fingerprint = tcx.with_stable_hashing_context(|mut hcx| {
        let mut hasher = StableHasher::new();
        hcx.while_hashing_spans(false, |ctx| value.stable_hash(ctx, &mut hasher));
        hasher.finish()
    });
    Json::Str(result.to_string())
}

fn clauses<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Vec<ty::Clause<'tcx>> {
    tcx.clauses_of(def)
        .instantiate(tcx, args)
        .clauses
        .into_iter()
        .map(|c| c.skip_norm_wip())
        .collect()
}

fn texts(values: &[ty::Clause<'_>]) -> Json {
    Json::Arr(values.iter().map(|v| Json::Str(v.to_string())).collect())
}

pub(super) fn parameters(tcx: TyCtxt<'_>, def: DefId) -> Json {
    if !matches!(
        tcx.def_kind(def),
        DefKind::Fn
            | DefKind::AssocFn
            | DefKind::Closure
            | DefKind::SyntheticCoroutineBody
            | DefKind::Ctor(_, CtorKind::Fn)
    ) {
        return Json::Null;
    }
    let params = tcx.generics_of(def);
    let bounds = clauses(tcx, def, GenericArgs::identity_for_item(tcx, def));
    Json::obj(vec![
        (
            "kinds",
            Json::Arr(
                (0..params.count())
                    .map(|i| Json::Str(params.param_at(i, tcx).kind.descr().into()))
                    .collect(),
            ),
        ),
        ("bounds", texts(&bounds)),
        ("schema", fingerprint(tcx, bounds)),
    ])
}

fn selected<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Json {
    Json::obj(vec![
        ("definition", Json::Str(id(tcx, instance.def_id()))),
        ("args", Json::Str(format!("{:?}", instance.args))),
        ("symbol", Json::Str(tcx.symbol_name(instance).to_string())),
    ])
}

// The codegen MIR and the instantiated declaration are independent inputs
// here. Closure and coroutine entry ABIs need their own receiver rules.
fn signature<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Option<Json> {
    let def = instance.def_id();
    let env = TypingEnv::fully_monomorphized();
    let generated = matches!(
        tcx.def_kind(def),
        DefKind::Closure | DefKind::SyntheticCoroutineBody
    );
    let declared = if generated {
        // Rustc provides the receiver and the post-transform resume/result
        // types for a generated body. Do not guess them from source text.
        let abi = tcx
            .fn_abi_of_instance_no_deduced_attrs(env.as_query_input((instance, ty::List::empty())))
            .ok()?;
        abi.args
            .iter()
            .map(|arg| arg.layout.ty)
            .chain([abi.ret.layout.ty])
            .collect::<Vec<_>>()
    } else {
        let sig = tcx
            .try_instantiate_and_normalize_erasing_regions(instance.args, env, tcx.fn_sig(def))
            .ok()?;
        tcx.instantiate_bound_regions_with_erased(sig)
            .inputs_and_output
            .to_vec()
    };
    let body = tcx.instance_mir(instance.def);
    let locals = body
        .args_iter()
        .map(|arg| body.local_decls[arg].ty)
        .chain([body.return_ty()])
        .collect::<Vec<_>>();
    let mut mir = instance
        .try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            env,
            ty::EarlyBinder::bind(tcx, locals),
        )
        .ok()?;
    if generated {
        let result = mir.pop()?;
        if let Some(spread) = body.spread_arg {
            if spread.index() != mir.len() {
                return None;
            }
            let TyKind::Tuple(fields) = *mir.pop()?.kind() else {
                return None;
            };
            mir.extend(fields.iter());
        }
        if instance.def.requires_caller_location(tcx) {
            mir.push(tcx.caller_location_ty());
        }
        mir.push(result);
    }
    let types =
        |values: &[Ty<'tcx>]| Json::Arr(values.iter().map(|ty| fingerprint(tcx, *ty)).collect());
    Some(Json::obj(vec![
        ("body", Json::Str(id(tcx, body.source.def_id()))),
        ("declaration", types(&declared)),
        ("mir", types(&mir)),
        ("equal", Json::Bool(declared == mir)),
    ]))
}

pub(super) fn capture<'tcx>(tcx: TyCtxt<'tcx>, item: MonoItem<'tcx>, crates: &str) -> Json {
    let MonoItem::Fn(instance) = item else {
        return Json::Null;
    };
    match instance.def {
        InstanceKind::Shim(ShimKind::DropGlue(..)) => Json::Null,
        InstanceKind::Shim(shim) => adapter(tcx, instance, shim),
        InstanceKind::Item(def)
            if def.is_local()
                || crates
                    .split(',')
                    .any(|c| c == tcx.crate_name(def.krate).as_str()) =>
        {
            let args = instance.args;
            let bounds = clauses(tcx, def, args);
            let kinds = args
                .iter()
                .map(|arg| {
                    Json::Str(
                        if arg.as_type().is_some() {
                            "type"
                        } else if arg.as_region().is_some() {
                            "lifetime"
                        } else {
                            "constant"
                        }
                        .into(),
                    )
                })
                .collect();
            let generic = clauses(tcx, def, GenericArgs::identity_for_item(tcx, def));
            Json::obj(vec![
                ("schema", fingerprint(tcx, generic)),
                ("substitution", fingerprint(tcx, args)),
                ("kinds", Json::Arr(kinds)),
                ("bounds", texts(&bounds)),
                (
                    "concrete",
                    Json::Bool(!args.has_param() && !bounds.has_param()),
                ),
                ("instantiable", Json::Bool(item.is_instantiable(tcx))),
                (
                    "selected",
                    direct(tcx, def, args)
                        .filter(|i| matches!(i.def, InstanceKind::Item(_)))
                        .map_or(Json::Null, |i| selected(tcx, i)),
                ),
                ("signature", signature(tcx, instance).unwrap_or(Json::Null)),
            ])
        }
        _ => Json::Null,
    }
}

fn adapter<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>, shim: ShimKind<'tcx>) -> Json {
    let label = match shim {
        ShimKind::ClosureOnce { .. } => "once",
        ShimKind::FnPtr(..) => "pointer",
        ShimKind::Reify(..) => "reify",
        ShimKind::VTable(..) => "vtable",
        ShimKind::Clone(..) => "clone",
        ShimKind::ConstructCoroutineInClosure { .. } => "coroutine",
        _ => "other",
    };
    let mut fields = vec![("kind", Json::Str(label.into()))];
    if matches!(label, "once" | "pointer" | "reify" | "vtable") {
        if let Ok(body) = instance.try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            TypingEnv::fully_monomorphized(),
            ty::EarlyBinder::bind(tcx, tcx.instance_mir(instance.def).clone()),
        ) {
            fields.push((
                "call",
                forwarding(tcx, instance, shim, &body).unwrap_or(Json::Null),
            ));
        }
    }
    Json::obj(fields)
}

fn direct<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<Instance<'tcx>> {
    Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), def, args)
        .ok()
        .flatten()
        .filter(|i| matches!(i.def, InstanceKind::Item(_) | InstanceKind::Shim(_)))
}

fn moved(op: &Operand<'_>, local: usize) -> bool {
    matches!(op, Operand::Move(p) if p.as_local().is_some_and(|l| l.index() == local))
}

fn deref(op: &Operand<'_>) -> bool {
    matches!(op, Operand::Move(p) if p.local.index() == 1 && matches!(p.projection.as_ref(), [mir::ProjectionElem::Deref]))
}

// Recognize all blocks and statements, including destruction on normal
// and exceptional exits. An unknown landing pad is never treated as resume.
fn exits(body: &Body<'_>, once: bool, unwind: mir::UnwindAction) -> Option<&'static str> {
    use mir::UnwindAction::{Cleanup, Continue, Terminate};
    use mir::UnwindTerminateReason::InCleanup;
    let blocks = &body.basic_blocks;
    if blocks.len() != if once { 5 } else { 2 }
        || blocks
            .iter()
            .enumerate()
            .any(|(i, b)| b.is_cleanup != (i >= 3) || (i > 0 && !b.statements.is_empty()))
    {
        return None;
    }
    let term = |i| &blocks[BasicBlock::from_usize(i)].terminator().kind;
    if !once {
        return (unwind == Continue && matches!(term(1), TerminatorKind::Return))
            .then_some("propagate");
    }
    let drops = |index, to, action| {
        matches!(term(index), TerminatorKind::Drop {
        place, target, unwind, replace: false, drop: None, ..
    } if place.as_local() == Some(Local::from_usize(1)) && target.index() == to && *unwind == action)
    };
    (unwind == Cleanup(BasicBlock::from_usize(3))
        && drops(1, 2, Continue)
        && matches!(term(2), TerminatorKind::Return)
        && drops(3, 4, Terminate(InCleanup))
        && matches!(term(4), TerminatorKind::UnwindResume))
    .then_some("drop-receiver")
}

fn forwarding<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    shim: ShimKind<'tcx>,
    body: &Body<'tcx>,
) -> Option<Json> {
    let first = &body.basic_blocks[mir::START_BLOCK];
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        unwind,
        ..
    } = &first.terminator().kind
    else {
        return None;
    };
    if *destination != Place::return_place() || next.index() != 1 {
        return None;
    }
    let once = matches!(shim, ShimKind::ClosureOnce { .. });
    let cleanup = exits(body, once, *unwind)?;
    if !once && !first.statements.is_empty() {
        return None;
    }
    let TyKind::FnDef(actual_def, actual_args) = *func.ty(body, tcx).kind() else {
        // A function pointer argument does not identify a concrete code target.
        return None;
    };
    let actual_args = tcx.instantiate_bound_regions_with_erased(actual_args);
    let actual = direct(tcx, actual_def, actual_args)?;
    let sig = tcx
        .try_instantiate_and_normalize_erasing_regions(
            actual_args,
            TypingEnv::fully_monomorphized(),
            tcx.fn_sig(actual_def),
        )
        .ok()?;
    let sig = tcx.instantiate_bound_regions_with_erased(sig);
    if sig.output() != body.return_ty()
        || !sig
            .inputs()
            .iter()
            .copied()
            .eq(args.iter().map(|a| a.node.ty(body, tcx)))
    {
        return None;
    }
    let mut positions = Vec::new();
    let expected = match shim {
        ShimKind::FnPtr(_, ty) => {
            let TyKind::FnDef(def, substs) = *ty.kind() else {
                return None;
            };
            if body.arg_count != 2 || !(moved(func, 1) || deref(func)) {
                return None;
            }
            let TyKind::Tuple(fields) = *body.local_decls[Local::from_usize(2)].ty.kind() else {
                return None;
            };
            if fields.len() != args.len() {
                return None;
            }
            for arg in args {
                let Operand::Move(place) = &arg.node else {
                    return None;
                };
                let [mir::ProjectionElem::Field(index, ty)] = place.projection.as_ref() else {
                    return None;
                };
                if place.local.index() != 2 || fields.get(index.index())? != ty {
                    return None;
                }
                positions.push(Json::Uint(index.index() as u128));
            }
            direct(tcx, def, tcx.instantiate_bound_regions_with_erased(substs))?
        }
        ShimKind::ClosureOnce { closure, .. } => {
            let [assignment] = first.statements.as_slice() else {
                return None;
            };
            let StatementKind::Assign(assign) = &assignment.kind else {
                return None;
            };
            let (dest, Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, source)) = &**assign else {
                return None;
            };
            let TyKind::Closure(def, substs) = *instance.args.type_at(0).kind() else {
                return None;
            };
            if closure != def
                || !matches!(func, Operand::Constant(_))
                || body.arg_count != 2
                || args.len() != 2
                || source.as_local()?.index() != 1
                || dest.as_local()?.index() <= 2
                || !moved(&args[0].node, dest.local.index())
                || !moved(&args[1].node, 2)
            {
                return None;
            }
            positions = vec![Json::Uint(0), Json::Uint(1)];
            Instance::new_raw(closure, substs)
        }
        ShimKind::VTable(def) | ShimKind::Reify(def, _) => {
            if !matches!(func, Operand::Constant(_)) || args.len() != body.arg_count {
                return None;
            }
            for (i, a) in args.iter().enumerate() {
                if matches!(shim, ShimKind::VTable(_)) && i == 0 {
                    if !deref(&a.node) {
                        return None;
                    }
                } else if !moved(&a.node, i + 1) {
                    return None;
                }
                positions.push(Json::Uint(i as u128));
            }
            direct(tcx, def, instance.args)?
        }
        _ => return None,
    };
    Some(Json::obj(vec![
        ("expected", selected(tcx, expected)),
        ("actual", selected(tcx, actual)),
        ("positions", Json::Arr(positions)),
        ("cleanup", Json::Str(cleanup.into())),
        ("result", fingerprint(tcx, body.return_ty())),
    ]))
}
