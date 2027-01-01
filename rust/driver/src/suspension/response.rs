//! Extract finite, cooperative futures from typed MIR. A callback name or
//! a wake somewhere in the body cannot establish a transition. Execute the
//! callback from every valuation of its actual captured Boolean fields.
use super::*;
use mir::ProjectionElem::{Deref, Downcast, Field};
use rustc_span::def_id::DefId;

fn id(tcx: TyCtxt<'_>, def: DefId) -> Json {
    Json::Str(tcx.def_path_hash(def).0.to_string())
}
fn index(i: usize) -> Json {
    Json::Uint(i as u128)
}

fn constant<'tcx>(tcx: TyCtxt<'tcx>, arg: &Operand<'tcx>) -> Option<bool> {
    let Operand::Constant(c) = arg else {
        return None;
    };
    if c.const_.ty() != tcx.types.bool {
        return None;
    }
    Some(
        c.const_
            .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())?
            != 0,
    )
}

#[derive(Clone, Copy)]
enum Value {
    Bit(bool),
    Context,
    Waker,
    Unit,
    Output(bool),
}

struct Poll {
    bits: usize,
    locals: HashMap<Local, Value>,
}

fn capture(place: Place<'_>) -> Option<usize> {
    let [Deref, Field(i, _)] = place.projection.as_ref() else {
        return None;
    };
    (place.local.index() == 1).then(|| i.index())
}

impl Poll {
    fn operand<'tcx>(&self, tcx: TyCtxt<'tcx>, arg: &Operand<'tcx>) -> Option<Value> {
        match arg {
            Operand::Copy(p) | Operand::Move(p) => {
                if let Some(i) = capture(*p) {
                    Some(Value::Bit(self.bits & (1 << i) != 0))
                } else {
                    self.locals.get(&p.as_local()?).copied()
                }
            }
            Operand::Constant(c) if c.const_.ty().is_unit() => Some(Value::Unit),
            _ => constant(tcx, arg).map(Value::Bit),
        }
    }

    fn run<'tcx>(
        mut self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        core: rustc_span::def_id::CrateNum,
    ) -> Option<Json> {
        let mut bb = mir::START_BLOCK;
        let mut seen = HashSet::new();
        let mut path = Vec::new();
        let mut wakes = Vec::new();
        let start = self.bits;
        while seen.insert(bb) {
            let data = &body.basic_blocks[bb];
            if data.is_cleanup {
                return None;
            }
            path.push(block(bb));
            for stmt in &data.statements {
                let a = match &stmt.kind {
                    StatementKind::Nop | StatementKind::PlaceMention(_) => continue,
                    StatementKind::StorageDead(l) | StatementKind::StorageLive(l) => {
                        self.locals.remove(l);
                        continue;
                    }
                    StatementKind::Assign(a) => a,
                    _ => return None,
                };
                let v = match &a.1 {
                    Rvalue::Use(arg, _) => self.operand(tcx, arg)?,
                    Rvalue::Aggregate(kind, args)
                        if matches!(**kind, mir::AggregateKind::Tuple) && args.is_empty() =>
                    {
                        Value::Unit
                    }
                    Rvalue::UnaryOp(UnOp::Not, arg) => {
                        let Value::Bit(x) = self.operand(tcx, arg)? else {
                            return None;
                        };
                        Value::Bit(!x)
                    }
                    Rvalue::Ref(_, _, p) if matches!(p.projection.as_ref(), [Deref]) => {
                        *self.locals.get(&p.local)?
                    }
                    Rvalue::Aggregate(kind, args) if a.0.as_local() == Some(mir::RETURN_PLACE) => {
                        let mir::AggregateKind::Adt(adt, v, ..) = **kind else {
                            return None;
                        };
                        if adt.krate != core || tcx.item_name(adt).as_str() != "Poll" {
                            return None;
                        }
                        match (
                            tcx.adt_def(adt).variant(v).name.as_str(),
                            args.raw.as_slice(),
                        ) {
                            ("Pending", []) => Value::Output(false),
                            ("Ready", [val]) if matches!(self.operand(tcx, val)?, Value::Unit) => {
                                Value::Output(true)
                            }
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                if let Some(i) = capture(a.0) {
                    let Value::Bit(x) = v else { return None };
                    self.bits = (self.bits & !(1 << i)) | (usize::from(x) << i);
                } else {
                    self.locals.insert(a.0.as_local()?, v);
                }
            }
            bb = match &data.terminator().kind {
                TerminatorKind::SwitchInt { discr, targets } => {
                    let Value::Bit(bit) = self.operand(tcx, discr)? else {
                        return None;
                    };
                    targets.target_for_value(u128::from(bit))
                }
                TerminatorKind::Goto { target } => *target,
                TerminatorKind::Call {
                    func,
                    args,
                    target: Some(next),
                    destination,
                    ..
                } => {
                    let TyKind::FnDef(def, _) = *func.ty(body, tcx).kind() else {
                        return None;
                    };
                    if def.krate != core {
                        return None;
                    }
                    let [arg] = args.as_ref() else { return None };
                    let v = match (sync::event(tcx, body, bb)?, self.operand(tcx, &arg.node)?) {
                        ("context-waker", Value::Context) => Value::Waker,
                        ("wake-ref", Value::Waker) => {
                            wakes.push(Json::obj(vec![
                                ("block", block(bb)),
                                ("callee", id(tcx, def)),
                            ]));
                            Value::Unit
                        }
                        _ => return None,
                    };
                    self.locals.insert(destination.as_local()?, v);
                    *next
                }
                TerminatorKind::Return => {
                    let Value::Output(ready) = *self.locals.get(&mir::RETURN_PLACE)? else {
                        return None;
                    };
                    return Some(Json::obj(vec![
                        ("state", index(start)),
                        ("next", index(self.bits)),
                        ("ready", Json::Bool(ready)),
                        ("path", Json::Arr(path)),
                        ("wakes", Json::Arr(wakes)),
                    ]));
                }
                _ => return None,
            };
        }
        None
    }
}

pub(super) fn machine<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    if body.arg_count != 2 || body.basic_blocks.len() > 512 {
        return None;
    }
    let TyKind::Closure(def, args) = *body.local_decls[Local::from_usize(1)].ty.peel_refs().kind()
    else {
        return None;
    };
    if def != body.source.def_id() {
        return None;
    }
    let fields = args.as_closure().upvar_tys();
    if fields.len() > 6 || !fields.iter().all(|t| t == tcx.types.bool) {
        return None;
    }
    let core = tcx.lang_items().future_poll_fn()?.krate;
    let transitions = (0..(1 << fields.len()))
        .map(|bits| {
            Poll {
                bits,
                locals: HashMap::from([(Local::from_usize(2), Value::Context)]),
            }
            .run(tcx, body, core)
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Json::obj(vec![
        ("width", index(fields.len())),
        ("rows", Json::Arr(transitions)),
    ]))
}

// A release marker owns an exclusive reference to a Boolean. Only a
// straight-line, concrete local Drop body that writes that field is in scope.
fn release<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Json> {
    let TyKind::Adt(adt, args) = *ty.kind() else {
        return None;
    };
    if !adt.is_struct() || adt.non_enum_variant().fields.len() != 1 {
        return None;
    }
    let field = adt
        .non_enum_variant()
        .fields
        .iter()
        .next()?
        .ty(tcx, args)
        .skip_norm_wip();
    if !matches!(field.kind(),TyKind::Ref(_,t,m) if m.is_mut() && *t==tcx.types.bool) {
        return None;
    }
    let destructor = adt.destructor(tcx)?.did;
    let mir = tcx.mir_drops_elaborated_and_const_checked(destructor.as_local()?);
    if mir.is_stolen() {
        return None;
    }
    let body = mir.borrow();
    if body.basic_blocks.len() != 1
        || !matches!(
            body.basic_blocks[mir::START_BLOCK].terminator().kind,
            TerminatorKind::Return
        )
    {
        return None;
    }
    let mut dest = None;
    let mut written = None;
    for st in &body.basic_blocks[mir::START_BLOCK].statements {
        match &st.kind {
            StatementKind::Nop | StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => {
                ()
            }
            StatementKind::Assign(a) => match &a.1 {
                Rvalue::CopyForDeref(p) | Rvalue::Use(Operand::Copy(p), _)
                    if capture(*p) == Some(0) && dest.is_none() =>
                {
                    dest = Some(a.0.as_local()?)
                }
                Rvalue::Use(arg, _)
                    if Some(a.0.local) == dest
                        && matches!(a.0.projection.as_ref(), [Deref])
                        && written.is_none() =>
                {
                    written = Some(constant(tcx, arg)?)
                }
                Rvalue::Use(Operand::Constant(c), _)
                    if a.0.as_local() == Some(mir::RETURN_PLACE) && c.const_.ty().is_unit() =>
                {
                    ()
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    Some(Json::obj(vec![
        ("destructor", id(tcx, destructor)),
        ("sets_flag", Json::Bool(written?)),
    ]))
}

// Recognize the compiler wrapper, including its resolved IntoFuture impl,
// pin, and saved child type. Reject arbitrary code between polling steps.
// The verifier follows both outcomes and every applicable drop dispatch.
pub(super) fn frame<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let layout = body.coroutine_layout_raw()?;
    if layout.variant_fields.len() != 4 || body.arg_count != 2 {
        return None;
    }
    let saved = layout.variant_fields.iter().nth(3)?;
    let poll = tcx.lang_items().future_poll_fn()?;
    let mut roles = Vec::new();
    let mut awaited = None;
    let mut leaf = false;
    let mut poll_ty = None;
    let mut initializers = Vec::new();
    let mut pins = 0;
    for (bb, data) in body
        .basic_blocks
        .iter_enumerated()
        .filter(|(_, d)| !d.is_cleanup)
    {
        for st in &data.statements {
            let a = match &st.kind {
                StatementKind::Assign(a) => a,
                StatementKind::Nop
                | StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::PlaceMention(_)
                | StatementKind::SetDiscriminant { .. } => continue,
                _ => return None,
            };
            if !matches!(
                a.1,
                Rvalue::Use(..)
                    | Rvalue::Aggregate(..)
                    | Rvalue::Discriminant(..)
                    | Rvalue::Cast(mir::CastKind::Transmute, ..)
                    | Rvalue::Ref(..)
            ) {
                return None;
            }
            if !a.0.projection.is_empty() {
                let [Deref, Downcast(_, v), Field(f, _)] = a.0.projection.as_ref() else {
                    return None;
                };
                if v.index() != 3 {
                    return None;
                }
                initializers.push((f.index(), bb));
            }
        }
        let (role, def) = match &data.terminator().kind {
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(_),
                ..
            } => {
                let TyKind::FnDef(def, substs) = *func.ty(&*body, tcx).kind() else {
                    return None;
                };
                if def.krate != poll.krate || destination.as_local().is_none() {
                    return None;
                }
                let output = destination.ty(&*body, tcx).ty;
                let role = if def == poll {
                    let ty = substs.skip_binder().type_at(0);
                    if poll_ty.replace(ty).is_some() {
                        return None;
                    }
                    "poll"
                } else {
                    let [arg] = args.as_ref() else { return None };
                    let input = arg.node.ty(&*body, tcx);
                    match tcx.opt_item_name(def)?.as_str() {
                        "poll_fn" if tcx.trait_of_assoc(def).is_none() => {
                            let TyKind::Closure(owner, _) = *input.kind() else {
                                return None;
                            };
                            let TyKind::Adt(adt, t) = *output.kind() else {
                                return None;
                            };
                            if adt.did().krate != poll.krate
                                || tcx.item_name(adt.did()).as_str() != "PollFn"
                                || t.types().next()? != input
                                || awaited.replace(owner).is_some()
                            {
                                return None;
                            }
                            leaf = true;
                            "poll_fn"
                        }
                        "into_future"
                            if input == output
                                && tcx.trait_of_assoc(def).is_some_and(|d| {
                                    d.krate == poll.krate
                                        && tcx.item_name(d).as_str() == "IntoFuture"
                                }) =>
                        {
                            "into_future"
                        }
                        "new_unchecked" if saved_pin(tcx, &body, bb).is_some() => {
                            pins += 1;
                            "pin"
                        }
                        _ => return None,
                    }
                };
                (role, def)
            }
            _ => continue,
        };
        roles.push(Json::obj(vec![
            ("block", block(bb)),
            ("role", Json::Str(role.into())),
            ("callee", id(tcx, def)),
        ]));
    }
    if pins != 1 || initializers.len() != saved.len() {
        return None;
    }
    let child = poll_ty?;
    if let TyKind::Coroutine(def, _) = *child.kind() {
        if awaited.replace(def).is_some() {
            return None;
        }
    } else {
        let TyKind::Adt(adt, args) = *child.kind() else {
            return None;
        };
        let TyKind::Closure(owner, _) = *args.types().next()?.kind() else {
            return None;
        };
        if !leaf
            || adt.did().krate != poll.krate
            || tcx.item_name(adt.did()).as_str() != "PollFn"
            || Some(owner) != awaited
        {
            return None;
        }
    }
    let mut fields = Vec::new();
    for (i, v) in saved.iter().enumerate() {
        let ty = layout.field_tys[*v].ty;
        let (_, bb) = initializers.iter().find(|(slot, _)| *slot == i)?;
        let mut field = vec![
            ("slot", index(i)),
            ("init", block(*bb)),
            ("awaited", Json::Bool(ty == child)),
        ];
        if ty != child {
            field.push(("release", release(tcx, ty)?));
        }
        fields.push(Json::obj(field));
    }
    Some(Json::obj(vec![
        ("awaited", id(tcx, awaited?)),
        ("leaf", Json::Bool(leaf)),
        ("calls", Json::Arr(roles)),
        ("fields", Json::Arr(fields)),
    ]))
}
