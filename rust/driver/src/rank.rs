//! Derive a natural-number rank from typed MIR, without relying on a
//! syntactic decreases clause. A loop header is interpreted with fresh
//! symbolic locals on every iteration. Nested loops invalidate every
//! local they may change. Unsupported branches or effects reject the path.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Original(Local),
    Constant(u128),
    Positive(Local, bool),
    Checked(Local),
    Previous(Local),
    Unknown,
}

#[derive(Default)]
struct State {
    locals: HashMap<Local, Value>,
    positive: Option<Local>,
}

impl State {
    fn read(&self, local: Local) -> Value {
        self.locals
            .get(&local)
            .copied()
            .unwrap_or(Value::Original(local))
    }

    fn operand<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        op: &Operand<'tcx>,
    ) -> Option<Value> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => match p.projection.as_ref() {
                [] => Some(self.read(p.local)),
                [mir::ProjectionElem::Field(idx, _)] if idx.index() == 0 => {
                    let Value::Checked(x) = self.read(p.local) else {
                        return None;
                    };
                    Some(Value::Previous(x))
                }
                _ => None,
            },
            Operand::Constant(c) if c.const_.ty().is_unit() => Some(Value::Unknown),
            Operand::Constant(c) => Some(Value::Constant(
                c.const_.try_eval_bits(tcx, body.typing_env(tcx))?,
            )),
            _ => None,
        }
    }

    fn value<'tcx>(&self, tcx: TyCtxt<'tcx>, body: &Body<'tcx>, r: &Rvalue<'tcx>) -> Option<Value> {
        let read = |arg| self.operand(tcx, body, arg);
        match r {
            Rvalue::Use(arg, _) => read(arg),
            Rvalue::UnaryOp(UnOp::PtrMetadata, arg) if slice(arg.ty(body, tcx)) => read(arg),
            Rvalue::Ref(_, mir::BorrowKind::Shared, p) if slice(body.local_decls[p.local].ty) => {
                use mir::ProjectionElem::{Deref, Subslice};
                match p.projection.as_ref() {
                    [Deref] => Some(self.read(p.local)),
                    [Deref, Subslice {
                        from: 1,
                        to: 0,
                        from_end: true,
                    }] => {
                        let Value::Original(x) = self.read(p.local) else {
                            return None;
                        };
                        (Some(x) == self.positive).then_some(Value::Previous(x))
                    }
                    _ => None,
                }
            }
            Rvalue::BinaryOp(op, pair)
                if matches!(pair.0.ty(body, tcx).kind(), TyKind::Uint(_)) =>
            {
                let Value::Original(x) = read(&pair.0)? else {
                    return None;
                };
                let Value::Constant(k) = read(&pair.1)? else {
                    return None;
                };
                match (op, k) {
                    (BinOp::Gt | BinOp::Ne, 0) | (BinOp::Ge, 1) => Some(Value::Positive(x, true)),
                    (BinOp::Eq | BinOp::Le, 0) | (BinOp::Lt, 1) => Some(Value::Positive(x, false)),
                    (BinOp::SubWithOverflow, 1) if self.positive == Some(x) => {
                        Some(Value::Checked(x))
                    }
                    (BinOp::Sub, 1) if self.positive == Some(x) => Some(Value::Previous(x)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn execute<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        bb: BasicBlock,
    ) -> Option<()> {
        for stmt in &body.basic_blocks[bb].statements {
            match &stmt.kind {
                StatementKind::StorageDead(x) | StatementKind::StorageLive(x) => {
                    self.locals.insert(*x, Value::Unknown);
                }
                StatementKind::PlaceMention(_) | StatementKind::Nop => (),
                StatementKind::Assign(a) => {
                    let dest = a.0.as_local()?;
                    let value = self.value(tcx, body, &a.1)?;
                    self.locals.insert(dest, value);
                }
                _ => return None,
            }
        }
        Some(())
    }
}

fn slice(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), TyKind::Ref(_, t, mir::Mutability::Not) if matches!(t.kind(), TyKind::Slice(_)))
}

struct Analysis<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    headers: HashSet<BasicBlock>,
    visited: HashSet<BasicBlock>,
    steps: Vec<Json>,
}

fn index(n: usize) -> Json {
    Json::Uint(n as u128)
}

impl Analysis<'_, '_> {
    fn guard(&self, bb: BasicBlock, state: &mut State) -> Option<(Local, BasicBlock, BasicBlock)> {
        let body = self.body;
        let TerminatorKind::SwitchInt { discr, targets } = &body.basic_blocks[bb].terminator().kind
        else {
            return None;
        };
        if !discr.ty(body, self.tcx).is_bool() {
            return None;
        }
        state.execute(self.tcx, body, bb)?;
        let Value::Positive(x, sign) = state.operand(self.tcx, body, discr)? else {
            return None;
        };
        // The rank must still refer to the value at header entry.
        if state.read(x) != Value::Original(x) {
            return None;
        }
        state.positive = Some(x);
        Some((
            x,
            targets.target_for_value(sign.into()),
            targets.target_for_value((!sign).into()),
        ))
    }

    fn next(&self, bb: BasicBlock, state: &mut State) -> Option<BasicBlock> {
        match &self.body.basic_blocks[bb].terminator().kind {
            TerminatorKind::Goto { target } => Some(*target),
            TerminatorKind::Assert {
                cond,
                expected: false,
                target,
                msg,
                ..
            } if matches!(**msg, AssertKind::Overflow(BinOp::Sub, ..)) => {
                let Operand::Move(p) = cond else { return None };
                if !matches!(p.projection.as_ref(), [mir::ProjectionElem::Field(f, _)] if f.index()==1)
                    || !matches!(state.read(p.local), Value::Checked(_))
                {
                    return None;
                }
                Some(*target)
            }
            _ => None,
        }
    }

    /// Visit the whole region once, with no alternate way around an update.
    fn region(
        &mut self,
        mut bb: BasicBlock,
        stop: Option<BasicBlock>,
        state: &mut State,
        depth: usize,
    ) -> Option<BasicBlock> {
        if depth > 64 {
            return None;
        }
        loop {
            if !self.visited.insert(bb) {
                return None;
            }
            if self.headers.contains(&bb) {
                let mut inner = State::default();
                let (rank, step, exit) = self.guard(bb, &mut inner)?;
                let latch = self.region(step, Some(bb), &mut inner, depth + 1)?;
                if inner.read(rank) != Value::Previous(rank) {
                    return None;
                }
                for changed in inner.locals.keys() {
                    state.locals.insert(*changed, Value::Unknown);
                }
                self.steps.push(Json::obj(vec![
                    ("header", index(bb.index())),
                    ("latch", index(latch.index())),
                    ("local", index(rank.index())),
                    ("depth", index(depth)),
                    ("slice", Json::Bool(slice(self.body.local_decls[rank].ty))),
                ]));
                bb = exit;
            } else {
                state.execute(self.tcx, self.body, bb)?;
                if matches!(
                    self.body.basic_blocks[bb].terminator().kind,
                    TerminatorKind::Return
                ) {
                    return stop.is_none().then_some(bb);
                }
                let next = self.next(bb, state)?;
                if Some(next) == stop {
                    return Some(bb);
                }
                bb = next;
            }
        }
    }

    /// A direct recursive edge must pass the predecessor of argument zero.
    /// Check the base branch and the continuation independently to Return.
    fn recursion(&mut self) -> Option<Json> {
        let body = self.body;
        let start = mir::START_BLOCK;
        let mut state = State::default();
        let (rank, positive, zero) = self.guard(start, &mut state)?;
        if rank.index() != 1 || body.arg_count != 1 {
            return None;
        }
        self.visited.insert(start);
        let mut edge = None;
        for (mut bb, take_call) in [(zero, false), (positive, true)] {
            let mut path = HashSet::from([start]);
            let mut path_state = State {
                locals: state.locals.clone(),
                positive: take_call.then_some(rank),
            };
            loop {
                if !path.insert(bb) {
                    return None;
                }
                self.visited.insert(bb);
                path_state.execute(self.tcx, body, bb)?;
                match &body.basic_blocks[bb].terminator().kind {
                    TerminatorKind::Return => break,
                    TerminatorKind::Call {
                        args,
                        destination,
                        func,
                        target: Some(target),
                        ..
                    } if take_call && edge.is_none() => {
                        let [arg] = &args[..] else { return None };
                        if path_state.operand(self.tcx, body, &arg.node)? != Value::Previous(rank) {
                            return None;
                        }
                        let TyKind::FnDef(id, _) = *func.ty(body, self.tcx).kind() else {
                            return None;
                        };
                        if !id.is_local() || has_type_or_const_generics(self.tcx, id) {
                            return None;
                        }
                        edge = Some(Json::obj(vec![
                            ("block", index(bb.index())),
                            (
                                "callee",
                                Json::Str(self.tcx.def_path_hash(id).0.to_string()),
                            ),
                        ]));
                        path_state
                            .locals
                            .insert(destination.as_local()?, Value::Unknown);
                        bb = *target;
                    }
                    _ => bb = self.next(bb, &mut path_state)?,
                }
            }
        }
        edge
    }
}

pub(super) fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    backedges: &[(BasicBlock, BasicBlock)],
) -> Option<Json> {
    if body.basic_blocks.is_empty() || body.basic_blocks.iter().any(|b| b.is_cleanup) {
        return None;
    }
    let mut proof = Analysis {
        tcx,
        body,
        headers: backedges.iter().map(|&(_, to)| to).collect(),
        visited: HashSet::new(),
        steps: vec![],
    };
    let recursion = if backedges.is_empty() {
        proof.recursion()?
    } else {
        proof.region(mir::START_BLOCK, None, &mut State::default(), 0)?;
        if proof.steps.len() != backedges.len() {
            return None;
        }
        Json::Null
    };
    let mut blocks: Vec<_> = proof.visited.iter().map(|b| b.index()).collect();
    blocks.sort_unstable();
    Some(Json::obj(vec![
        ("blocks", Json::Arr(blocks.into_iter().map(index).collect())),
        ("loops", Json::Arr(proof.steps)),
        ("recursive_call", recursion),
    ]))
}
