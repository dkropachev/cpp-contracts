//! Record acyclic, normal paths for readers of a shared byte cursor.
//! Keep calls symbolic. A separate checker must supply the contracts
//! and check each selected definition against its compiler identity.
use super::*;
use mir::ProjectionElem::{Deref, Downcast, Field};

#[derive(Clone, Default)]
struct State {
    locals: HashMap<Local, Json>,
    tags: HashMap<Local, Local>,
    active: HashMap<Local, usize>,
    events: Vec<Json>,
    seen: HashSet<BasicBlock>,
    cursor_used: bool,
}

fn token(s: &str) -> Json {
    Json::Str(s.into())
}

impl State {
    fn frozen(&self, local: Local) -> bool {
        self.tags.contains_key(&local)
            || self.active.contains_key(&local)
            || self.tags.values().any(|&subject| subject == local)
    }

    fn read<'tcx>(&self, tcx: TyCtxt<'tcx>, body: &Body<'tcx>, p: Place<'tcx>) -> Option<Json> {
        let value = self.locals.get(&p.local)?.clone();
        match p.projection.as_ref() {
            [] => Some(value),
            [Deref] if p.local.index() == 1 => (!self.cursor_used).then(|| token("input")),
            [Deref] => Some(Json::obj(vec![("copy", value)])),
            [Field(i, _)] => Some(Json::obj(vec![
                ("tuple", value),
                ("index", Json::Uint(i.index() as u128)),
            ])),
            [Downcast(_, v), Field(i, _)]
                if i.index() == 0 && self.active.get(&p.local) == Some(&v.index()) =>
            {
                let TyKind::Adt(def, _) = body.local_decls[p.local].ty.kind() else {
                    return None;
                };
                let id = def.variant(*v).def_id;
                Some(Json::obj(vec![
                    ("payload", value),
                    ("variant", token(&tcx.item_name(id).to_string())),
                ]))
            }
            _ => None,
        }
    }

    fn operand<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        arg: &Operand<'tcx>,
    ) -> Option<Json> {
        match arg {
            Operand::Copy(p) | Operand::Move(p) => self.read(tcx, body, *p),
            Operand::Constant(_) => {
                let TyKind::FnDef(id, _) = *arg.ty(body, tcx).kind() else {
                    return None;
                };
                Some(Json::obj(vec![
                    ("function", token(&tcx.def_path_str(id))),
                    ("crate", token(tcx.crate_name(id.krate).as_str())),
                ]))
            }
            _ => None,
        }
    }

    fn follow<'tcx>(
        mut self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        mut bb: BasicBlock,
        budget: &mut usize,
        paths: &mut Vec<Json>,
    ) -> Option<()> {
        loop {
            *budget = budget.checked_sub(1)?;
            if !self.seen.insert(bb) {
                return None;
            }
            let data = &body.basic_blocks[bb];
            for stmt in &data.statements {
                let a = match &stmt.kind {
                    StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::Nop
                    | StatementKind::PlaceMention(_) => continue,
                    StatementKind::Assign(a) => a,
                    _ => return None,
                };
                let (dest, expr) = a.as_ref();
                let local = dest.local;
                if self.frozen(local) {
                    return None;
                }
                let value = match expr {
                    Rvalue::Use(op, _) => self.operand(tcx, body, op)?,
                    Rvalue::Ref(_, _, p) if matches!(p.projection.as_ref(), [Deref]) => {
                        self.locals.get(&p.local)?.clone()
                    }
                    Rvalue::Discriminant(p) => {
                        if dest.as_local()?.index() == 1 {
                            return None;
                        }
                        self.tags.insert(local, p.as_local()?);
                        continue;
                    }
                    Rvalue::Cast(mir::CastKind::IntToInt, op, ty)
                        if *ty == tcx.types.usize && op.ty(body, tcx) == tcx.types.i32 =>
                    {
                        Json::obj(vec![("usize", self.operand(tcx, body, op)?)])
                    }
                    Rvalue::Aggregate(kind, fields) => {
                        let mir::AggregateKind::Adt(id, v, ..) = **kind else {
                            return None;
                        };
                        let variant = tcx.adt_def(id).variant(v);
                        let values = fields
                            .iter()
                            .map(|op| self.operand(tcx, body, op))
                            .collect::<Option<Vec<_>>>()?;
                        Json::obj(vec![
                            ("type", token(&tcx.def_path_str(id))),
                            ("variant", token(variant.name.as_str())),
                            ("fields", Json::Arr(values)),
                        ])
                    }
                    _ => return None,
                };
                if local.index() == 1 && matches!(dest.projection.as_ref(), [Deref]) {
                    if self.cursor_used {
                        return None;
                    }
                    self.cursor_used = true;
                    self.events.push(Json::obj(vec![("advance", value)]));
                } else if dest.projection.is_empty() && local.index() != 1 {
                    self.locals.insert(local, value);
                } else {
                    return None;
                }
            }
            match &data.terminator().kind {
                TerminatorKind::Goto { target } => bb = *target,
                TerminatorKind::Return => {
                    paths.push(Json::obj(vec![
                        ("events", Json::Arr(self.events)),
                        ("return", self.locals.remove(&mir::RETURN_PLACE)?),
                    ]));
                    return Some(());
                }
                TerminatorKind::SwitchInt {
                    discr: Operand::Copy(p) | Operand::Move(p),
                    targets,
                } => {
                    let input = *self.tags.get(&p.as_local()?)?;
                    let TyKind::Adt(def, _) = body.local_decls[input].ty.kind() else {
                        return None;
                    };
                    if !def.is_enum() {
                        return None;
                    }
                    for (v, variant) in def.variants().iter_enumerated() {
                        let mut branch = self.clone();
                        branch.active.insert(input, v.index());
                        branch.events.push(Json::obj(vec![
                            ("match", self.locals.get(&input)?.clone()),
                            ("variant", token(variant.name.as_str())),
                        ]));
                        let target =
                            targets.target_for_value(def.discriminant_for_variant(tcx, v).val);
                        branch.follow(tcx, body, target, budget, paths)?;
                    }
                    return Some(());
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(next),
                    ..
                } => {
                    let TyKind::FnDef(id, substs) = *func.ty(body, tcx).kind() else {
                        return None;
                    };
                    let dest = destination.as_local()?;
                    if dest.index() == 1 || self.frozen(dest) {
                        return None;
                    }
                    let values = args
                        .iter()
                        .map(|a| self.operand(tcx, body, &a.node))
                        .collect::<Option<Vec<_>>>()?;
                    let constants = substs
                        .skip_binder()
                        .consts()
                        .map(|c| token(&c.to_string()))
                        .collect();
                    // Once a call can advance the cursor, the input snapshot is stale.
                    if values
                        .iter()
                        .any(|v| matches!(v, Json::Str(s) if s == "cursor"))
                    {
                        self.cursor_used = true;
                    }
                    let call = self.events.len();
                    self.events.push(Json::obj(vec![
                        ("call", token(&tcx.def_path_str(id))),
                        ("crate", token(tcx.crate_name(id.krate).as_str())),
                        ("def_hash", token(&format!("{}", tcx.def_path_hash(id).0))),
                        ("args", Json::Arr(values)),
                        ("constants", Json::Arr(constants)),
                        (
                            "source",
                            span_to_json(tcx, data.terminator().source_info.span),
                        ),
                    ]));
                    self.locals.insert(dest, Json::Uint(call as u128));
                    bb = *next;
                }
                _ => return None,
            }
        }
    }
}

pub(super) fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    sig: ty::FnSig<'tcx>,
    body: &Body<'tcx>,
) -> Option<Json> {
    let [cursor] = sig.inputs() else {
        return None;
    };
    let TyKind::Ref(_, slice, mode) = cursor.kind() else {
        return None;
    };
    let TyKind::Ref(_, bytes, inner) = slice.kind() else {
        return None;
    };
    if !mode.is_mut()
        || inner.is_mut()
        || !matches!(bytes.kind(),TyKind::Slice(t) if *t==tcx.types.u8)
    {
        return None;
    }
    let mut state = State::default();
    state.locals.insert(Local::from_usize(1), token("cursor"));
    let mut paths = Vec::new();
    state.follow(tcx, body, mir::START_BLOCK, &mut 256, &mut paths)?;
    Some(Json::Arr(paths))
}
