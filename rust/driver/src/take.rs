//! Path observations after mem::take of a mutex-protected enum. Restrict
//! analysis to a direct tag switch and acyclic normal successors.
use super::*;
use mir::ProjectionElem::{Deref, Downcast, Field};

fn argument(op: &Operand<'_>) -> Option<Local> {
    match op {
        Operand::Copy(p) | Operand::Move(p) => p.as_local(),
        _ => None,
    }
}

// Trace reborrows within the block and require the same local guard
// for the original take and each subsequent enum write.
fn guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    block: BasicBlock,
    mut reference: Local,
) -> Option<Local> {
    let data = &body.basic_blocks[block];
    for stmt in data.statements.iter().rev() {
        if let StatementKind::Assign(a) = &stmt.kind {
            if a.0.local == reference {
                let Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p) = &a.1 else {
                    return None;
                };
                if !matches!(p.projection.as_ref(), [Deref]) {
                    return None;
                }
                reference = p.local;
            }
        }
    }
    let [pred] = &body.basic_blocks.predecessors()[block][..] else {
        return None;
    };
    let data = &body.basic_blocks[*pred];
    let TerminatorKind::Call {
        func,
        args,
        destination,
        ..
    } = &data.terminator().kind
    else {
        return None;
    };
    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
        return None;
    };
    if destination.as_local()? != reference
        || tcx.crate_name(id.krate).as_str() != "core"
        || tcx.item_name(id).as_str() != "deref_mut"
    {
        return None;
    }
    let receiver = argument(&args.first()?.node)?;
    for stmt in data.statements.iter().rev() {
        if let StatementKind::Assign(a) = &stmt.kind {
            if a.0.local == receiver {
                let Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p) = &a.1 else {
                    return None;
                };
                let local = p.as_local()?;
                let TyKind::Adt(def, _) = body.local_decls[local].ty.kind() else {
                    return None;
                };
                return (tcx.crate_name(def.did().krate).as_str() == "std"
                    && tcx.item_name(def.did()).as_str() == "MutexGuard")
                    .then_some(local);
            }
        }
    }
    None
}

#[derive(Clone)]
struct Path {
    owner: Local,
    tags: HashMap<Local, (String, bool)>,
    aliases: HashMap<Local, Local>,
    taken: Local,
    result: Option<bool>,
    written: Option<(String, bool)>,
    blocks: Vec<BasicBlock>,
    waker: Option<Local>,
    signal: Option<Local>,
    has_signal: Option<bool>,
    wakes: usize,
}

impl Path {
    fn observe<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        bb: BasicBlock,
        ty: Ty<'tcx>,
    ) -> Option<()> {
        let data = &body.basic_blocks[bb];
        for stmt in &data.statements {
            let StatementKind::Assign(a) = &stmt.kind else {
                continue;
            };
            let (dest, expr) = a.as_ref();
            if dest.local == self.owner
                || (dest.projection.is_empty() && self.aliases.contains_key(&dest.local))
                || Some(dest.local) == self.signal
                || Some(dest.local) == self.waker
            {
                return None;
            }
            if dest.local == mir::RETURN_PLACE {
                let Rvalue::Use(Operand::Constant(c), _) = expr else {
                    return None;
                };
                self.result = Some(
                    c.const_
                        .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())?
                        != 0,
                );
            }
            if dest.ty(body, tcx).ty == ty {
                let tag = match expr {
                    Rvalue::Use(op, _) => self.tags.get(&argument(op)?)?.clone(),
                    Rvalue::Aggregate(kind, _) => {
                        let mir::AggregateKind::Adt(id, v, ..) = **kind else {
                            return None;
                        };
                        (tcx.adt_def(id).variant(v).name.to_string(), false)
                    }
                    _ => return None,
                };
                if dest.projection.is_empty() {
                    self.tags.insert(dest.local, tag);
                } else if matches!(dest.projection.as_ref(), [Deref])
                    && self.aliases.get(&dest.local) == Some(&self.owner)
                    && self.written.is_none()
                {
                    self.written = Some(tag);
                } else {
                    return None;
                }
            }
            if let Rvalue::Use(Operand::Move(p), _) = expr {
                if matches!(p.projection.as_ref(), [Downcast(..), Field(..)]) {
                    if p.local == self.taken && sync::is_optional_waker(tcx, dest.ty(body, tcx).ty)
                    {
                        self.signal = Some(dest.as_local()?);
                    } else if Some(p.local) == self.signal {
                        self.waker = Some(dest.as_local()?);
                    }
                } else if p.projection.is_empty() && Some(p.local) == self.waker {
                    self.waker = Some(dest.as_local()?);
                }
            }
        }
        if let TerminatorKind::Call {
            func,
            destination,
            args,
            ..
        } = &data.terminator().kind
        {
            if destination.local == self.owner
                || destination.local == mir::RETURN_PLACE
                || destination.ty(body, tcx).ty == ty
                || self.aliases.contains_key(&destination.local)
                || Some(destination.local) == self.signal
                || Some(destination.local) == self.waker
            {
                return None;
            }
            if let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() {
                if tcx
                    .opt_item_name(id)
                    .is_some_and(|name| name.as_str() == "deref_mut")
                    && matches!(destination.ty(body, tcx).ty.kind(), TyKind::Ref(_, t, _) if *t == ty)
                {
                    let TerminatorKind::Call {
                        target: Some(next), ..
                    } = data.terminator().kind
                    else {
                        return None;
                    };
                    self.aliases.insert(
                        destination.as_local()?,
                        guard(tcx, body, next, destination.local)?,
                    );
                }
            }
            let event = sync::event(tcx, body, bb);
            if event == Some("wake-ref") {
                return None;
            }
            if event == Some("wake") {
                if self.waker? != argument(&args.first()?.node)? {
                    return None;
                }
                self.wakes += 1;
            }
        }
        Some(())
    }
}

fn switch(data: &mir::BasicBlockData<'_>) -> Option<Local> {
    let TerminatorKind::SwitchInt { discr, .. } = &data.terminator().kind else {
        return None;
    };
    let local = argument(discr)?;
    for s in data.statements.iter().rev() {
        if let StatementKind::Assign(a) = &s.kind {
            if a.0.local == local {
                let Rvalue::Discriminant(p) = &a.1 else {
                    return None;
                };
                return p.as_local();
            }
        }
    }
    None
}

pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    if body.return_ty() != tcx.types.bool {
        return None;
    }
    let mut sites = body
        .basic_blocks
        .iter_enumerated()
        .filter_map(|(bb, data)| {
            let TerminatorKind::Call {
                func,
                destination,
                target: Some(next),
                args,
                ..
            } = &data.terminator().kind
            else {
                return None;
            };
            let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
                return None;
            };
            if tcx.crate_name(id.krate).as_str() != "core"
                || !tcx.def_path_str(id).ends_with("::mem::take")
            {
                return None;
            }
            Some((
                bb,
                destination.as_local()?,
                *next,
                argument(&args.first()?.node)?,
            ))
        });
    let (bb, taken, next, reference) = sites.next()?;
    if sites.next().is_some() {
        return None;
    }
    let ty = body.local_decls[taken].ty;
    let TyKind::Adt(def, _) = ty.kind() else {
        return None;
    };
    if !def.is_enum() || !def.did().is_local() {
        return None;
    }
    let owner = guard(tcx, body, bb, reference)?;
    let data = &body.basic_blocks[next];
    if data.statements.iter().any(|s| {
        matches!(&s.kind, StatementKind::Assign(a)
        if a.0.local==taken || a.0.local==owner || a.0.ty(body,tcx).ty==ty)
    }) || switch(data)? != taken
    {
        return None;
    }
    let TerminatorKind::SwitchInt { targets, .. } = &data.terminator().kind else {
        return None;
    };
    let mut paths = Vec::new();
    let mut budget = 4096usize;
    for (i, v) in def.variants().iter_enumerated() {
        let start = targets.target_for_value(def.discriminant_for_variant(tcx, i).val);
        let mut queue = vec![(
            start,
            Path {
                owner,
                taken,
                tags: HashMap::from([(taken, (v.name.to_string(), true))]),
                aliases: HashMap::new(),
                result: None,
                written: None,
                blocks: vec![],
                waker: None,
                signal: None,
                has_signal: None,
                wakes: 0,
            },
        )];
        while let Some((block, mut state)) = queue.pop() {
            budget = budget.checked_sub(1)?;
            let data = &body.basic_blocks[block];
            if state.blocks.contains(&block) || data.is_cleanup {
                return None;
            }
            state.blocks.push(block);
            state.observe(tcx, body, block, ty)?;
            match &data.terminator().kind {
                TerminatorKind::Return => {
                    paths.push(Json::obj(vec![
                        ("input", Json::Str(v.name.to_string())),
                        (
                            "restored",
                            Json::Bool(
                                state
                                    .written
                                    .as_ref()
                                    .is_some_and(|(_, restored)| *restored),
                            ),
                        ),
                        (
                            "write",
                            state.written.map_or(Json::Null, |(tag, _)| Json::Str(tag)),
                        ),
                        ("result", Json::Bool(state.result?)),
                        (
                            "registered",
                            state.has_signal.map_or(Json::Null, Json::Bool),
                        ),
                        ("wakes", Json::Uint(state.wakes as u128)),
                        (
                            "blocks",
                            Json::Arr(
                                state
                                    .blocks
                                    .into_iter()
                                    .map(|b| Json::Uint(b.index() as u128))
                                    .collect(),
                            ),
                        ),
                    ]));
                }
                TerminatorKind::SwitchInt { targets, .. }
                    if state.signal.is_some() && switch(data) == state.signal =>
                {
                    for present in [false, true] {
                        let mut branch = state.clone();
                        branch.has_signal = Some(present);
                        queue.push((targets.target_for_value(present as u128), branch));
                    }
                }
                TerminatorKind::Unreachable => {}
                TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Goto { .. }
                | TerminatorKind::Drop { .. }
                | TerminatorKind::Call { .. } => {
                    for n in data
                        .terminator()
                        .successors()
                        .filter(|n| !body.basic_blocks[*n].is_cleanup)
                    {
                        queue.push((n, state.clone()));
                    }
                }
                _ => return None,
            }
        }
    }
    Some(Json::obj(vec![
        (
            "source",
            span_to_json(tcx, body.basic_blocks[bb].terminator().source_info.span),
        ),
        ("enum", Json::Str(tcx.def_path_str(def.did()))),
        ("owner", Json::Uint(owner.index() as u128)),
        ("paths", Json::Arr(paths)),
    ]))
}

// A default used by mem::take can be bound to a direct constructor
// independently of the method that consumes the previous value.
pub(super) fn constructor<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    if body.arg_count != 0 {
        return None;
    }
    let data = &body.basic_blocks[mir::START_BLOCK];
    if !matches!(data.terminator().kind, TerminatorKind::Return) {
        return None;
    }
    let [stmt] = &data.statements[..] else {
        return None;
    };
    let StatementKind::Assign(a) = &stmt.kind else {
        return None;
    };
    let Rvalue::Aggregate(kind, args) = &a.1 else {
        return None;
    };
    let mir::AggregateKind::Adt(id, v, ..) = **kind else {
        return None;
    };
    if !args.is_empty() || a.0.as_local()? != mir::RETURN_PLACE || !tcx.adt_def(id).is_enum() {
        return None;
    }
    Some(Json::obj(vec![
        ("enum", Json::Str(tcx.def_path_str(id))),
        (
            "variant",
            Json::Str(tcx.adt_def(id).variant(v).name.to_string()),
        ),
    ]))
}

/// Observe a direct one-field enum constructor. Follow only whole-value
/// copies and moves, so no partial or transformed payload can qualify.
pub(super) fn payload_constructor<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    if body.arg_count != 1 || body.basic_blocks.len() != 1 {
        return None;
    }
    let TyKind::Adt(adt, args) = body.return_ty().kind() else {
        return None;
    };
    let bb = &body.basic_blocks[mir::START_BLOCK];
    if !adt.is_enum() || bb.is_cleanup || !matches!(bb.terminator().kind, TerminatorKind::Return) {
        return None;
    }
    let input = Local::from_usize(1);
    // The signature retains explicit lifetimes while the temporary
    // locals in post-cleanup MIR may have erased regions.
    let erased = |ty: Ty<'tcx>| tcx.erase_and_anonymize_regions(ty);
    let ty = erased(body.local_decls[input].ty);
    let mut sources = HashMap::from([(input, input)]);
    let mut built = None;
    for stmt in &bb.statements {
        match &stmt.kind {
            StatementKind::StorageLive(i) | StatementKind::StorageDead(i) if i.index() > 1 => {
                sources.remove(i);
            }
            StatementKind::Assign(a) => {
                let dst = a.0.as_local()?;
                match &a.1 {
                    // Rustc can retain an implicit unsizing coercion even
                    // when the complete source and destination types are
                    // identical. Reject every change of pointee or metadata.
                    Rvalue::Use(op, _)
                    | Rvalue::Cast(
                        mir::CastKind::PointerCoercion(
                            rustc_middle::ty::adjustment::PointerCoercion::Unsize,
                            _,
                        ),
                        op,
                        _,
                    ) if dst.index() > 1
                        && erased(body.local_decls[dst].ty) == ty
                        && erased(op.ty(body, tcx)) == ty
                        && erased(a.1.ty(body, tcx)) == ty =>
                    {
                        let origin = *sources.get(&argument(op)?)?;
                        if matches!(op, Operand::Move(_)) {
                            sources.remove(&argument(op)?);
                        }
                        sources.insert(dst, origin);
                    }
                    Rvalue::Aggregate(kind, ops)
                        if dst == mir::RETURN_PLACE && built.is_none() && ops.len() == 1 =>
                    {
                        let mir::AggregateKind::Adt(id, variant, substs, _, None) = **kind else {
                            return None;
                        };
                        if adt.did() != id || args != &substs {
                            return None;
                        }
                        let fields = &adt.variant(variant).fields;
                        if fields.len() != 1
                            || erased(fields.iter().next()?.ty(tcx, args).skip_norm_wip()) != ty
                        {
                            return None;
                        }
                        let op = ops.iter().next()?;
                        let origin = *sources.get(&argument(op)?)?;
                        if matches!(op, Operand::Move(_)) {
                            sources.remove(&argument(op)?);
                        }
                        built = Some((variant, origin));
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
    let (variant, origin) = built?;
    Some(Json::obj(vec![
        ("enum", Json::Str(coverage::id(tcx, adt.did()))),
        (
            "variants",
            Json::Arr(
                adt.variants()
                    .iter()
                    .map(|v| Json::Str(v.name.to_string()))
                    .collect(),
            ),
        ),
        (
            "tags",
            Json::Arr(
                adt.discriminants(tcx)
                    .map(|(_, d)| Json::Str(d.val.to_string()))
                    .collect(),
            ),
        ),
        ("index", Json::Uint(variant.index() as u128)),
        ("argument_count", Json::Uint(body.arg_count as u128)),
        ("input_local", Json::Uint(origin.index() as u128)),
    ]))
}
