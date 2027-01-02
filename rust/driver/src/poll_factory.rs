//! Trace the initial state of a returned future on every normal path.
//! A returned wrapper either consumes a fresh enum aggregate, or is the
//! unchanged result of one resolved call. The latter needs a callee proof.
use super::*;
use cleanup::block;
use coverage::id;
use mir::visit::{PlaceContext, Visitor};
use rustc_span::def_id::DefId;
use rustc_trait_selection::infer::{InferCtxtExt, TyCtxtInferExt};

#[derive(Default)]
struct Uses(Vec<Local>);

impl<'tcx> Visitor<'tcx> for Uses {
    fn visit_local(&mut self, local: Local, _: PlaceContext, _: mir::Location) {
        self.0.push(local);
    }
}

fn number(n: usize) -> Json {
    Json::Uint(n as u128)
}

fn resolve<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<DefId> {
    let env = ty::TypingEnv::post_analysis(tcx, body.source.def_id());
    let instance = ty::Instance::try_resolve(tcx, env, def, args).ok()??;
    let ty::InstanceKind::Item(item) = instance.def else {
        return None;
    };
    Some(item)
}

fn exhaustive<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, bb: BasicBlock) -> Option<()> {
    let preds = &body.basic_blocks.predecessors()[bb];
    if preds.is_empty() {
        return None;
    }
    for &pred in preds {
        let data = &body.basic_blocks[pred];
        let TerminatorKind::SwitchInt { discr, targets } = &data.terminator().kind else {
            return None;
        };
        if data.is_cleanup || targets.otherwise() != bb {
            return None;
        }
        finite::exhausted(tcx, body, pred, discr, targets)?;
    }
    Some(())
}

// Each wrapper aggregate must move its state from a whole temporary.
// A later walk accounts for every use and every write of these locals.
fn wrappers(
    body: &Body<'_>,
    reachable: &HashSet<BasicBlock>,
    wrapper: DefId,
    field: rustc_abi::FieldIdx,
) -> Option<BTreeMap<BasicBlock, Local>> {
    let mut wraps = BTreeMap::new();
    for &bb in reachable {
        for stmt in &body.basic_blocks[bb].statements {
            let StatementKind::Assign(pair) = &stmt.kind else {
                continue;
            };
            if pair.0.as_local() != Some(mir::RETURN_PLACE) {
                continue;
            }
            let Rvalue::Aggregate(kind, values) = &pair.1 else {
                return None;
            };
            let mir::AggregateKind::Adt(def, _, _, None, None) = **kind else {
                return None;
            };
            let Operand::Move(place) = values.get(field)? else {
                return None;
            };
            let src = place.as_local()?;
            if def != wrapper || src.index() <= body.arg_count || wraps.insert(bb, src).is_some() {
                return None;
            }
        }
    }
    Some(wraps)
}

// A merge may join completed returns of different variants. Joining
// pending writes from different temporaries is ambiguous.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Empty,
    Constructed(Local),
    Returned,
}

pub(super) fn capture<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    reachable: &HashSet<BasicBlock>,
) -> Option<Json> {
    let TyKind::Adt(wrapper, args) = *body.return_ty().kind() else {
        return None;
    };
    if !wrapper.is_struct() || reachable.len() > 512 {
        return None;
    }
    // With more than one enum field we cannot select a unique state here.
    let mut enums = wrapper
        .non_enum_variant()
        .fields
        .iter_enumerated()
        .filter_map(|(i, field)| {
            let TyKind::Adt(adt, _) = *field.ty(tcx, args).skip_norm_wip().kind() else {
                return None;
            };
            adt.is_enum().then_some((i, adt))
        });
    let (field, state) = enums.next()?;
    if enums.next().is_some() || !(2..=32).contains(&state.variants().len()) {
        return None;
    }
    let method = tcx.lang_items().future_poll_fn()?;
    // Unlike an actual call in MIR, an arbitrary return type has no
    // obligation to implement Future. Speculative instance resolution
    // can emit a hard diagnostic for a recursive bound. First probe the
    // trait without diagnostics and skip ambiguous or overflowing cases.
    let env = ty::TypingEnv::post_analysis(tcx, body.source.def_id());
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(env);
    if !infcx
        .type_implements_trait(tcx.parent(method), [body.return_ty()], param_env)
        .must_apply_considering_regions()
    {
        return None;
    }
    let poll = resolve(tcx, body, method, tcx.mk_args(&[body.return_ty().into()]))?;
    if tcx.opt_associated_item(poll)?.trait_item_def_id()? != method {
        return None;
    }

    let wraps = wrappers(body, reachable, wrapper.did(), field)?;
    let sources: HashSet<_> = wraps.values().copied().collect();
    if sources.len() != wraps.len() {
        return None;
    }
    let protected = |local: &Local| *local == mir::RETURN_PLACE || sources.contains(local);
    let mut constructors = BTreeMap::new();
    let mut defined = HashSet::new();
    let mut forward = None;
    let mut returns = Vec::new();
    let mut unreachable = Vec::new();
    let mut incoming = HashMap::new();
    let mut pending = vec![(mir::START_BLOCK, Phase::Empty)];
    while let Some((bb, mut phase)) = pending.pop() {
        if let Some(previous) = incoming.insert(bb, phase) {
            if previous != phase {
                return None;
            }
            continue;
        }
        let data = &body.basic_blocks[bb];
        if data.is_cleanup {
            return None;
        }
        for (i, stmt) in data.statements.iter().enumerate() {
            if let StatementKind::StorageLive(l) | StatementKind::StorageDead(l) = stmt.kind {
                if phase == Phase::Constructed(l) || l == mir::RETURN_PLACE {
                    return None;
                }
                continue;
            }
            let mut uses = Uses::default();
            uses.visit_statement(
                stmt,
                mir::Location {
                    block: bb,
                    statement_index: i,
                },
            );
            uses.0.retain(protected);
            if uses.0.is_empty() {
                continue;
            }
            let StatementKind::Assign(pair) = &stmt.kind else {
                return None;
            };
            let dst = pair.0.as_local()?;
            if dst == mir::RETURN_PLACE {
                let src = wraps.get(&bb)?;
                if phase != Phase::Constructed(*src) || uses.0.len() != 2 {
                    return None;
                }
                phase = Phase::Returned;
            } else {
                let Rvalue::Aggregate(kind, _) = &pair.1 else {
                    return None;
                };
                let mir::AggregateKind::Adt(def, variant, _, None, None) = **kind else {
                    return None;
                };
                if !sources.contains(&dst)
                    || uses.0 != [dst]
                    || def != state.did()
                    || phase != Phase::Empty
                    || !defined.insert(dst)
                    || constructors.insert(bb, (dst, variant)).is_some()
                {
                    return None;
                }
                phase = Phase::Constructed(dst);
            }
        }
        let term = data.terminator();
        let mut uses = Uses::default();
        uses.visit_terminator(term, body.terminator_loc(bb));
        uses.0.retain(protected);
        match &term.kind {
            TerminatorKind::Return if phase == Phase::Returned => returns.push(block(bb)),
            TerminatorKind::Unreachable => {
                exhaustive(tcx, body, bb)?;
                unreachable.push(block(bb));
            }
            TerminatorKind::Call {
                func,
                destination,
                target: Some(_),
                ..
            } if destination.as_local() == Some(mir::RETURN_PLACE) => {
                if !sources.is_empty() || forward.is_some() || uses.0 != [mir::RETURN_PLACE] {
                    return None;
                }
                let TyKind::FnDef(def, args) = *func.ty(body, tcx).kind() else {
                    return None;
                };
                let callee = resolve(tcx, body, def, args.skip_binder())?;
                if callee == body.source.def_id() {
                    return None;
                }
                forward = Some(Json::obj(vec![
                    ("block", block(bb)),
                    ("callee", Json::Str(id(tcx, callee))),
                    ("provider", Json::Str(origins::safety_provider(tcx, callee))),
                ]));
                phase = Phase::Returned;
            }
            TerminatorKind::Call {
                target: Some(_), ..
            }
            | TerminatorKind::Goto { .. }
            | TerminatorKind::Drop { .. }
            | TerminatorKind::SwitchInt { .. }
                if uses.0.is_empty() => {}
            _ => return None,
        }
        pending.extend(
            term.successors()
                .filter(|next| !body.basic_blocks[*next].is_cleanup)
                .map(|next| (next, phase)),
        );
    }
    if returns.is_empty() || incoming.len() != reachable.len() || defined != sources {
        return None;
    }
    Some(Json::obj(vec![
        ("wrapper", Json::Str(id(tcx, wrapper.did()))),
        ("state", Json::Str(id(tcx, state.did()))),
        ("field", number(field.index())),
        ("poll", Json::Str(id(tcx, poll))),
        (
            "poll_provider",
            Json::Str(origins::safety_provider(tcx, poll)),
        ),
        ("variants", number(state.variants().len())),
        (
            "constructors",
            Json::Arr(
                constructors
                    .into_iter()
                    .map(|(bb, (src, v))| {
                        Json::obj(vec![
                            ("block", block(bb)),
                            ("local", number(src.index())),
                            ("variant", number(v.index())),
                        ])
                    })
                    .collect(),
            ),
        ),
        (
            "wraps",
            Json::Arr(
                wraps
                    .into_iter()
                    .map(|(bb, src)| {
                        Json::obj(vec![("block", block(bb)), ("local", number(src.index()))])
                    })
                    .collect(),
            ),
        ),
        ("forward", forward.unwrap_or(Json::Null)),
        ("returns", Json::Arr(returns)),
        ("unreachable", Json::Arr(unreachable)),
    ]))
}
