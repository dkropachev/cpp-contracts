//! Recover a checked prefix split from typed MIR. The only borrow that can
//! escape is the prefix of the original slice, at its original lifetime.
use super::*;
use mir::ProjectionElem::{Deref, Field};

#[derive(Clone, Copy, PartialEq)]
enum Value {
    Count,
    Slice,
    Length,
    Test(&'static str),
    Pair,
    Prefix,
    Suffix,
    Error,
    Result(bool),
}

#[derive(Clone)]
struct PathState {
    locals: HashMap<Local, Value>,
    consumed: bool,
    split: bool,
    seen: HashSet<BasicBlock>,
}

impl PathState {
    fn operand(&self, op: &Operand<'_>) -> Option<Value> {
        let place = match op {
            Operand::Copy(place) | Operand::Move(place) => place,
            _ => return None,
        };
        if place.local.index() == 2 && matches!(place.projection.as_ref(), [Deref]) {
            return (!self.consumed).then_some(Value::Slice);
        }
        let value = *self.locals.get(&place.local)?;
        match (value, place.projection.as_ref()) {
            (_, []) => Some(value),
            (Value::Pair, [Field(i, _)]) if i.index() == 0 => Some(Value::Prefix),
            (Value::Pair, [Field(i, _)]) if i.index() == 1 => Some(Value::Suffix),
            _ => None,
        }
    }

    fn walk<'tcx>(
        mut self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        mut bb: BasicBlock,
        branch: bool,
    ) -> Option<Json> {
        loop {
            if !self.seen.insert(bb) {
                return None;
            }
            let data = &body.basic_blocks[bb];
            for stmt in &data.statements {
                let assignment = match &stmt.kind {
                    StatementKind::StorageDead(_)
                    | StatementKind::StorageLive(_)
                    | StatementKind::PlaceMention(_)
                    | StatementKind::Nop => continue,
                    StatementKind::Assign(a) => a,
                    _ => return None,
                };
                let (place, expr) = assignment.as_ref();
                let dest = place.local;
                let val = match expr {
                    Rvalue::Use(Operand::Constant(_), _)
                        if body.local_decls[dest].ty.is_unit() && place.projection.is_empty() =>
                    {
                        continue
                    }
                    Rvalue::Use(op, _) => self.operand(op)?,
                    Rvalue::Ref(_, mir::BorrowKind::Shared, p)
                        if matches!(p.projection.as_ref(), [Deref]) =>
                    {
                        *self.locals.get(&p.local)?
                    }
                    Rvalue::BinaryOp(op, pair)
                        if self.operand(&pair.0)? == Value::Length
                            && self.operand(&pair.1)? == Value::Count =>
                    {
                        Value::Test(match op {
                            BinOp::Lt => "<",
                            BinOp::Le => "<=",
                            _ => return None,
                        })
                    }
                    Rvalue::Aggregate(kind, fields) => {
                        let mir::AggregateKind::Adt(id, variant, ..) = **kind else {
                            return None;
                        };
                        let variant_id = tcx.adt_def(id).variant(variant).def_id;
                        let args = fields
                            .iter()
                            .map(|arg| self.operand(arg))
                            .collect::<Option<Vec<_>>>()?;
                        if Some(variant_id) == tcx.lang_items().result_ok_variant() {
                            if args != [Value::Prefix] {
                                return None;
                            }
                            Value::Result(true)
                        } else if Some(variant_id) == tcx.lang_items().result_err_variant() {
                            if args != [Value::Error] {
                                return None;
                            }
                            Value::Result(false)
                        } else if args
                            .iter()
                            .all(|v| matches!(v, Value::Count | Value::Length))
                        {
                            Value::Error
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                };
                if dest.index() == 2 && matches!(place.projection.as_ref(), [Deref]) {
                    if self.consumed || val != Value::Suffix {
                        return None;
                    }
                    self.consumed = true;
                } else if place.projection.is_empty() && dest.index() != 2 {
                    self.locals.insert(dest, val);
                } else {
                    return None;
                }
            }
            let term = data.terminator();
            match &term.kind {
                TerminatorKind::Goto { target } => bb = *target,
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(target),
                    ..
                } => {
                    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
                        return None;
                    };
                    if self.operand(&args.first()?.node)? != Value::Slice || self.consumed {
                        return None;
                    }
                    let value = if tcx.lang_items().slice_len_fn() == Some(id) && args.len() == 1 {
                        Value::Length
                    } else if tcx.crate_name(id.krate).as_str() == "core"
                        && tcx.trait_of_assoc(id).is_none()
                        && tcx.item_name(id).as_str() == "split_at"
                        && args.len() == 2
                        && self.operand(&args[1].node)? == Value::Count
                        && !self.split
                        && branch
                    {
                        self.split = true;
                        Value::Pair
                    } else {
                        return None;
                    };
                    self.locals.insert(destination.as_local()?, value);
                    bb = *target;
                }
                TerminatorKind::SwitchInt { discr, targets } if !branch => {
                    let Value::Test(op) = self.operand(discr)? else {
                        return None;
                    };
                    return Some(Json::obj(vec![
                        ("comparison", Json::Str(op.into())),
                        ("source", span_to_json(tcx, term.source_info.span)),
                        (
                            "then",
                            self.clone()
                                .walk(tcx, body, targets.target_for_value(1), true)?,
                        ),
                        (
                            "else",
                            self.walk(tcx, body, targets.target_for_value(0), true)?,
                        ),
                    ]));
                }
                TerminatorKind::Return if branch => {
                    let Value::Result(ok) = self.locals.get(&mir::RETURN_PLACE)? else {
                        return None;
                    };
                    return Some(Json::obj(vec![
                        ("prefix", Json::Bool(*ok)),
                        ("consumed", Json::Bool(self.consumed)),
                        ("split", Json::Bool(self.split)),
                        ("source", span_to_json(tcx, term.source_info.span)),
                    ]));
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
    let [count, cursor] = sig.inputs() else {
        return None;
    };
    let TyKind::Ref(_, slice, mode) = cursor.kind() else {
        return None;
    };
    let TyKind::Ref(_, bytes, shared) = slice.kind() else {
        return None;
    };
    let TyKind::Adt(_, result_args) = sig.output().kind() else {
        return None;
    };
    if *count != tcx.types.usize
        || !mode.is_mut()
        || shared.is_mut()
        || !matches!(bytes.kind(), TyKind::Slice(t) if *t == tcx.types.u8)
        || result_args.types().next()? != *slice
    {
        return None;
    }
    PathState {
        locals: HashMap::from([(Local::from_usize(1), Value::Count)]),
        consumed: false,
        split: false,
        seen: HashSet::new(),
    }
    .walk(tcx, body, mir::START_BLOCK, false)
}
