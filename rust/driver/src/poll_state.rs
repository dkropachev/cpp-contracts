//! State-machine poll implementations which take an enum out of Pin<&mut Self>
//! and leave a terminal variant behind. Keep all normal successors after
//! dispatch, including cycles. The verifier checks restoration on Pending.
use super::*;
use mir::visit::{PlaceContext, Visitor};
use rustc_span::{def_id::DefId, Symbol};

fn index(i: usize) -> Json {
    Json::Uint(i as u128)
}

fn moved(arg: &Operand<'_>) -> Option<Local> {
    let Operand::Move(p) = arg else { return None };
    p.as_local()
}

fn call<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    bb: BasicBlock,
) -> Option<(DefId, Vec<&'a Operand<'tcx>>, Local, BasicBlock)> {
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        ..
    } = &body.basic_blocks[bb].terminator().kind
    else {
        return None;
    };
    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
        return None;
    };
    Some((
        id,
        args.iter().map(|a| &a.node).collect(),
        destination.as_local()?,
        *next,
    ))
}

// Only compiler storage markers and initialization of boolean drop flags
// are immaterial before the first switch.
fn assignments<'a, 'tcx>(
    body: &'a Body<'tcx>,
    bb: BasicBlock,
) -> Option<Vec<(Local, &'a Rvalue<'tcx>)>> {
    let mut result = Vec::new();
    for stmt in &body.basic_blocks[bb].statements {
        match &stmt.kind {
            StatementKind::StorageDead(_)
            | StatementKind::StorageLive(_)
            | StatementKind::PlaceMention(_)
            | StatementKind::Nop => (),
            StatementKind::Assign(a) => {
                let l = a.0.as_local()?;
                if !matches!(
                    (body.local_decls[l].ty.kind(), &a.1),
                    (TyKind::Bool, Rvalue::Use(Operand::Constant(_), _))
                ) {
                    result.push((l, &a.1));
                }
            }
            _ => return None,
        }
    }
    Some(result)
}

fn slot(p: Place<'_>, receiver: Local) -> bool {
    p.local == receiver && matches!(p.projection.as_ref(), [mir::ProjectionElem::Deref])
}

#[derive(Default)]
struct Uses(Vec<Local>);
impl<'tcx> Visitor<'tcx> for Uses {
    fn visit_local(&mut self, l: Local, _: PlaceContext, _: mir::Location) {
        self.0.push(l);
    }
}

fn variant(tcx: TyCtxt<'_>, rhs: &Rvalue<'_>, adt: DefId) -> Option<(usize, DefId)> {
    let Rvalue::Aggregate(kind, _) = rhs else {
        return None;
    };
    let mir::AggregateKind::Adt(id, v, ..) = **kind else {
        return None;
    };
    (id == adt).then(|| (v.index(), tcx.adt_def(id).variant(v).def_id))
}

pub(super) fn capture<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<(DefId, Json)> {
    let poll = tcx.lang_items().future_poll_fn()?;
    if body.arg_count != 2
        || body.basic_blocks.len() > 512
        || tcx
            .opt_associated_item(body.source.def_id())?
            .trait_item_def_id()?
            != poll
    {
        return None;
    }
    let (get, args, receiver, take) = call(tcx, body, mir::START_BLOCK)?;
    let [pinned] = args.as_slice() else {
        return None;
    };
    let entry = assignments(body, mir::START_BLOCK)?;
    let [(pin, Rvalue::Use(src, _))] = entry.as_slice() else {
        return None;
    };
    let TyKind::Adt(pin_ty, _) = *body.local_decls[*pin].ty.kind() else {
        return None;
    };
    if moved(src)?.index() != 1
        || moved(pinned)? != *pin
        || Some(pin_ty.did()) != tcx.lang_items().pin_type()
        || get.krate != poll.krate
        || tcx.trait_of_assoc(get).is_some()
        || !tcx
            .inherent_impls(pin_ty.did())
            .contains(&tcx.impl_of_assoc(get)?)
        || tcx.item_name(get).as_str() != "get_mut"
    {
        return None;
    }
    let TyKind::Ref(_, inner, mode) = *body.local_decls[receiver].ty.kind() else {
        return None;
    };
    let TyKind::Adt(adt, _) = *inner.kind() else {
        return None;
    };
    if !mode.is_mut() || !adt.is_enum() || !(2..=32).contains(&adt.variants().len()) {
        return None;
    }
    let (replace, args, old, dispatch) = call(tcx, body, take)?;
    let [dst, val] = args.as_slice() else {
        return None;
    };
    let prep = assignments(body, take)?;
    let [(borrow, Rvalue::Ref(_, _, place)), (value, rhs)] = prep.as_slice() else {
        return None;
    };
    let (end, _) = variant(tcx, rhs, adt.did())?;
    if replace.krate != poll.krate
        || !tcx.is_diagnostic_item(Symbol::intern("mem_replace"), replace)
        || !slot(*place, receiver)
        || moved(dst)? != *borrow
        || moved(val)? != *value
        || !adt.variants().iter().nth(end)?.fields.is_empty()
    {
        return None;
    }
    let branch = assignments(body, dispatch)?;
    let [(tag, Rvalue::Discriminant(place))] = branch.as_slice() else {
        return None;
    };
    let TerminatorKind::SwitchInt { discr, targets } =
        &body.basic_blocks[dispatch].terminator().kind
    else {
        return None;
    };
    if place.as_local()? != old || moved(discr)? != *tag {
        return None;
    }
    let starts: Vec<_> = adt
        .variants()
        .indices()
        .map(|v| {
            let d = adt.discriminant_for_variant(tcx, v);
            targets.target_for_value(d.val)
        })
        .collect();

    // For a move into the receiver, require a single, unaliased enum
    // constructor as its source. No other assignment, call, borrow or
    // projection may touch those temporaries or the receiver.
    let mut sources = HashSet::new();
    for data in body.basic_blocks.iter().filter(|b| !b.is_cleanup) {
        for s in &data.statements {
            if let StatementKind::Assign(a) = &s.kind {
                if slot(a.0, receiver) {
                    if let Rvalue::Use(arg, _) = &a.1 {
                        sources.insert(moved(arg)?);
                    }
                }
            }
        }
    }
    // The source of a restore must be defined entirely after dispatch.
    // In particular the old value returned by replace can be reassigned
    // on one arm and moved without that reassignment on another.
    if sources.iter().any(|l| {
        l.index() <= body.arg_count || [*pin, receiver, *borrow, *value, old, *tag].contains(l)
    }) {
        return None;
    }
    let protected = |l: &Local| {
        [
            receiver,
            mir::RETURN_PLACE,
            *pin,
            *borrow,
            Local::from_usize(1),
        ]
        .contains(l)
            || sources.contains(l)
    };
    let mut constructors = BTreeMap::new();
    let mut blocks = BTreeMap::new();
    // Include an otherwise edge even for an exhaustive match. Such an
    // edge can be ignored only when it ends at an unreachable terminator.
    let mut pending = targets.all_targets().to_vec();
    while let Some(bb) = pending.pop() {
        if blocks.contains_key(&bb) {
            continue;
        }
        let data = &body.basic_blocks[bb];
        if data.is_cleanup || [mir::START_BLOCK, take, dispatch].contains(&bb) {
            return None;
        }
        let mut actions = Vec::new();
        for (i, s) in data.statements.iter().enumerate() {
            if matches!(
                s.kind,
                StatementKind::StorageDead(_) | StatementKind::StorageLive(_)
            ) {
                continue;
            }
            let at = mir::Location {
                block: bb,
                statement_index: i,
            };
            let mut touched = Uses::default();
            touched.visit_statement(s, at);
            if !touched.0.iter().any(protected) {
                continue;
            }
            let StatementKind::Assign(a) = &s.kind else {
                return None;
            };
            let mut reads = Uses::default();
            reads.visit_rvalue(&a.1, at);
            if slot(a.0, receiver) {
                if let Rvalue::Use(arg, _) = &a.1 {
                    actions.push(Json::obj(vec![("restore", index(moved(arg)?.index()))]));
                    continue;
                }
            }
            if reads.0.iter().any(protected) {
                return None;
            }
            if slot(a.0, receiver) {
                actions.push(Json::obj(vec![(
                    "set",
                    index(variant(tcx, &a.1, adt.did())?.0),
                )]));
            } else if a.0.as_local() == Some(mir::RETURN_PLACE) {
                let (_, id) = variant(tcx, &a.1, tcx.lang_items().poll()?)?;
                let ready = match Some(id) {
                    v if v == tcx.lang_items().poll_ready_variant() => true,
                    v if v == tcx.lang_items().poll_pending_variant() => false,
                    _ => return None,
                };
                actions.push(Json::obj(vec![("ready", Json::Bool(ready))]));
            } else {
                let temp = a.0.as_local()?;
                if !sources.contains(&temp)
                    || constructors
                        .insert(temp, variant(tcx, &a.1, adt.did())?.0)
                        .is_some()
                {
                    return None;
                }
            }
        }
        let term = data.terminator();
        let mut uses = Uses::default();
        uses.visit_terminator(term, body.terminator_loc(bb));
        let dropping =
            matches!(term.kind, TerminatorKind::Drop { place, .. } if slot(place, receiver));
        if !dropping && !matches!(term.kind, TerminatorKind::Return) && uses.0.iter().any(protected)
        {
            return None;
        }
        let (kind, next) = match &term.kind {
            TerminatorKind::Goto { target } | TerminatorKind::Drop { target, .. } => {
                ("step", vec![*target])
            }
            TerminatorKind::SwitchInt { targets, .. } => ("step", targets.all_targets().to_vec()),
            TerminatorKind::Call {
                target: Some(t), ..
            } => ("step", vec![*t]),
            TerminatorKind::Call {
                func, target: None, ..
            } => {
                let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
                    return None;
                };
                if ![tcx.lang_items().panic_fmt(), tcx.lang_items().panic_fn()].contains(&Some(id))
                {
                    return None;
                }
                ("panic", vec![])
            }
            TerminatorKind::Return => ("return", vec![]),
            TerminatorKind::Unreachable => ("unreachable", vec![]),
            _ => return None,
        };
        pending.extend(next.iter().copied());
        blocks.insert(
            bb,
            Json::obj(vec![
                ("block", index(bb.index())),
                ("actions", Json::Arr(actions)),
                ("kind", Json::Str(kind.into())),
                (
                    "next",
                    Json::Arr(next.iter().map(|b| index(b.index())).collect()),
                ),
            ]),
        );
    }
    if constructors.len() != sources.len() {
        return None;
    }
    let machine = Json::obj(vec![
        ("terminal", index(end)),
        ("variant_count", index(adt.variants().len())),
        ("take", index(take.index())),
        ("dispatch", index(dispatch.index())),
        (
            "starts",
            Json::Arr(starts.iter().map(|b| index(b.index())).collect()),
        ),
        (
            "constructors",
            Json::Arr(
                constructors
                    .into_iter()
                    .map(|(l, v)| Json::Arr(vec![index(l.index()), index(v)]))
                    .collect(),
            ),
        ),
        ("blocks", Json::Arr(blocks.into_values().collect())),
    ]);
    Some((adt.did(), machine))
}
