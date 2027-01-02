//! Symbolically execute both edges of length switches. The only external
//! effects admitted are writes to the two argument places. A non-local
//! effect, unsupported edge, or exhausted expansion budget loses the entire
//! observation. No annotation is available to the interpreter.
use super::*;
use mir::ProjectionElem::{ConstantIndex, Deref, Downcast, Field, Index, Subslice};

#[derive(Clone, Copy)]
enum Byte {
    Initial(usize),
    Input(usize),
    Constant(u8),
}

impl Byte {
    fn json(self) -> Json {
        Json::obj(vec![match self {
            Self::Initial(i) => ("initial", number(i)),
            Self::Input(i) => ("input", number(i)),
            Self::Constant(x) => ("constant", Json::Uint(x.into())),
        }])
    }
}

fn number(x: usize) -> Json {
    Json::Uint(x as u128)
}

#[derive(Clone)]
enum Value {
    Unit,
    InputRoot,
    OutputRoot,
    Cursor(usize),
    ByteRef(Byte),
    Scalar(Byte),
    Snapshot(Vec<Byte>),
    Pointer(usize),
    Length(usize),
    Index(usize),
    AtLeast(usize),
    Checked(bool),
    Result { ok: bool, tag: u128, payload: Byte },
    Tag(u128),
}

#[derive(Clone)]
struct State<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    locals: HashMap<Local, Value>,
    cursor: usize,
    output: Vec<Byte>,
    // All accessed input places, including values later overwritten.
    required: usize,
    path: Vec<BasicBlock>,
    writes: Vec<Json>,
}

impl<'tcx> State<'_, 'tcx> {
    fn index(&self, local: &Local) -> Option<usize> {
        let Value::Index(i) = self.locals.get(local)? else {
            return None;
        };
        Some(*i)
    }

    fn operand(&self, op: &Operand<'tcx>) -> Option<Value> {
        if let Operand::Constant(c) = op {
            if op.ty(self.body, self.tcx).is_unit() {
                return Some(Value::Unit);
            }
            if c.const_.has_non_region_param() || c.const_.has_aliases() {
                return None;
            }
            let bits = c
                .const_
                .try_eval_bits(self.tcx, self.body.typing_env(self.tcx))?;
            let ty = op.ty(self.body, self.tcx);
            return if ty == self.tcx.types.usize {
                Some(Value::Index(bits.try_into().ok()?))
            } else if ty == self.tcx.types.u8 {
                Some(Value::Scalar(Byte::Constant(bits.try_into().ok()?)))
            } else {
                None
            };
        }
        let p = op.place()?;
        match (self.locals.get(&p.local)?, &p.projection[..]) {
            (v, []) => Some(v.clone()),
            (Value::InputRoot, [Deref]) => Some(Value::Cursor(self.cursor)),
            (Value::OutputRoot, [Deref]) => Some(Value::Snapshot(self.output.clone())),
            (Value::OutputRoot, [Deref, Index(i)]) => {
                Some(Value::Scalar(*self.output.get(self.index(i)?)?))
            }
            (Value::Snapshot(xs), [Index(i)]) => Some(Value::Scalar(*xs.get(self.index(i)?)?)),
            (Value::ByteRef(b), [Deref]) => Some(Value::Scalar(*b)),
            (Value::Result { tag, payload, .. }, [Downcast(_, variant), Field(i, _)])
                if i.index() == 0 =>
            {
                let TyKind::Adt(def, _) = self.body.return_ty().kind() else {
                    return None;
                };
                (def.discriminant_for_variant(self.tcx, *variant).val == *tag)
                    .then_some(Value::Scalar(*payload))
            }
            _ => None,
        }
    }

    fn read(&mut self, rv: &Rvalue<'tcx>) -> Option<Value> {
        match rv {
            Rvalue::Use(op, _) => self.operand(op),
            Rvalue::RawPtr(mir::RawPtrKind::FakeForPtrMetadata, p)
                if matches!(&p.projection[..], [Deref]) =>
            {
                let Value::Cursor(k) = self.locals.get(&p.local)? else {
                    return None;
                };
                Some(Value::Pointer(*k))
            }
            Rvalue::UnaryOp(UnOp::PtrMetadata, op) => {
                let Value::Pointer(k) = self.operand(op)? else {
                    return None;
                };
                Some(Value::Length(k))
            }
            Rvalue::BinaryOp(op, args) => {
                match (op, self.operand(&args.0)?, self.operand(&args.1)?) {
                    (BinOp::Ge, Value::Length(k), Value::Index(n)) => {
                        Some(Value::AtLeast(k.checked_add(n)?))
                    }
                    (BinOp::Lt, Value::Index(i), Value::Index(n)) => Some(Value::Checked(i < n)),
                    _ => None,
                }
            }
            Rvalue::Ref(_, mir::BorrowKind::Shared, p) => {
                let Value::Cursor(k) = *self.locals.get(&p.local)? else {
                    return None;
                };
                match &p.projection[..] {
                    [Deref] => Some(Value::Cursor(k)),
                    [Deref, ConstantIndex {
                        offset,
                        min_length,
                        from_end: false,
                    }] if offset < min_length => {
                        self.required = self
                            .required
                            .max(k.checked_add((*min_length).try_into().ok()?)?);
                        Some(Value::ByteRef(Byte::Input(
                            k.checked_add((*offset).try_into().ok()?)?,
                        )))
                    }
                    [Deref, Subslice {
                        from,
                        to: 0,
                        from_end: true,
                    }] => {
                        let next = k.checked_add((*from).try_into().ok()?)?;
                        self.required = self.required.max(next);
                        Some(Value::Cursor(next))
                    }
                    _ => None,
                }
            }
            Rvalue::Aggregate(kind, fields) => {
                let mir::AggregateKind::Adt(did, variant, args, None, None) = **kind else {
                    return None;
                };
                let TyKind::Adt(def, expected) = self.body.return_ty().kind() else {
                    return None;
                };
                if def.did() != did || args != *expected || fields.len() != 1 {
                    return None;
                }
                let id = Some(def.variant(variant).def_id);
                let ok = id == self.tcx.lang_items().result_ok_variant();
                if !ok && id != self.tcx.lang_items().result_err_variant() {
                    return None;
                }
                let Value::Scalar(payload) = self.operand(fields.iter().next()?)? else {
                    return None;
                };
                Some(Value::Result {
                    ok,
                    tag: def.discriminant_for_variant(self.tcx, variant).val,
                    payload,
                })
            }
            Rvalue::Discriminant(p) => {
                let Value::Result { tag, .. } = self.locals.get(&p.as_local()?)? else {
                    return None;
                };
                Some(Value::Tag(*tag))
            }
            _ => None,
        }
    }

    fn assign(&mut self, dst: Place<'tcx>, value: Value, statement: usize) -> Option<()> {
        if let Some(local) = dst.as_local() {
            self.locals.insert(local, value);
            return Some(());
        }
        let effect = match (self.locals.get(&dst.local)?, &dst.projection[..], value) {
            (Value::InputRoot, [Deref], Value::Cursor(k)) => {
                self.cursor = k;
                Json::obj(vec![("consume", number(k))])
            }
            (Value::OutputRoot, [Deref, Index(i)], Value::Scalar(x)) => {
                let i = self.index(i)?;
                *self.output.get_mut(i)? = x;
                Json::obj(vec![(
                    "store",
                    Json::obj(vec![("index", number(i)), ("value", x.json())]),
                )])
            }
            (Value::OutputRoot, [Deref], Value::Snapshot(xs)) if xs.len() == self.output.len() => {
                self.output = xs;
                Json::obj(vec![(
                    "replace",
                    Json::Arr(self.output.iter().copied().map(Byte::json).collect()),
                )])
            }
            _ => return None,
        };
        self.writes.push(Json::obj(vec![
            ("block", number(self.path.last()?.index())),
            ("statement", number(statement)),
            ("effect", effect),
        ]));
        Some(())
    }

    fn run(mut self, mut bb: BasicBlock, budget: &mut usize, depth: usize) -> Option<Json> {
        loop {
            *budget = budget.checked_sub(1)?;
            let block = &self.body.basic_blocks[bb];
            if depth > 16 || self.path.contains(&bb) || block.is_cleanup || self.writes.len() > 64 {
                return None;
            }
            self.path.push(bb);
            for (i, stmt) in block.statements.iter().enumerate() {
                match &stmt.kind {
                    StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                        self.locals.remove(l);
                    }
                    StatementKind::Nop => {}
                    StatementKind::Assign(a) => {
                        let value = self.read(&a.1)?;
                        self.assign(a.0, value, i)?;
                    }
                    _ => return None,
                }
            }
            bb = match &block.terminator().kind {
                TerminatorKind::Goto { target } => *target,
                TerminatorKind::Assert {
                    cond,
                    expected,
                    target,
                    msg,
                    ..
                } if matches!(**msg, AssertKind::BoundsCheck { .. })
                    && matches!(self.operand(cond)?, Value::Checked(b) if b == *expected) =>
                {
                    *target
                }
                TerminatorKind::SwitchInt { discr, targets } => match self.operand(discr)? {
                    Value::Tag(tag) => targets.target_for_value(tag),
                    Value::AtLeast(n) if (1..=16).contains(&n) => {
                        return Some(Json::obj(vec![
                            ("edge", Json::Str("branch".into())),
                            ("block", number(bb.index())),
                            ("at_least", number(n)),
                            (
                                "yes",
                                self.clone()
                                    .run(targets.target_for_value(1), budget, depth + 1)?,
                            ),
                            (
                                "no",
                                self.run(targets.target_for_value(0), budget, depth + 1)?,
                            ),
                        ]))
                    }
                    _ => return None,
                },
                TerminatorKind::Return if self.required <= 16 => {
                    let Value::Result { ok, payload, .. } = *self.locals.get(&mir::RETURN_PLACE)?
                    else {
                        return None;
                    };
                    return Some(Json::obj(vec![
                        ("edge", Json::Str("exit".into())),
                        (
                            "path",
                            Json::Arr(self.path.iter().map(|bb| number(bb.index())).collect()),
                        ),
                        ("required", number(self.required)),
                        ("writes", Json::Arr(self.writes)),
                        ("ok", Json::Bool(ok)),
                        ("payload", payload.json()),
                    ]));
                }
                _ => return None,
            };
        }
    }
}

pub(super) fn observe<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    if !(1..=2).contains(&body.arg_count) {
        return None;
    }
    let TyKind::Adt(def, args) = body.return_ty().kind() else {
        return None;
    };
    if def.did() != tcx.parent(tcx.lang_items().result_ok_variant()?)
        || args.type_at(0) != tcx.types.u8
        || args.type_at(1) != tcx.types.u8
    {
        return None;
    }
    let TyKind::Ref(_, inner, m) = *body.local_decls[Local::arg(0)].ty.kind() else {
        return None;
    };
    let TyKind::Ref(_, slice, shared) = *inner.kind() else {
        return None;
    };
    if !m.is_mut()
        || shared.is_mut()
        || !matches!(slice.kind(), TyKind::Slice(b) if *b == tcx.types.u8)
    {
        return None;
    }
    let mut locals = HashMap::from([(Local::arg(0), Value::InputRoot)]);
    let width = if body.arg_count == 2 {
        let TyKind::Ref(_, array, m) = *body.local_decls[Local::arg(1)].ty.kind() else {
            return None;
        };
        let TyKind::Array(t, size) = *array.kind() else {
            return None;
        };
        let n = size.try_to_target_usize(tcx)? as usize;
        if !m.is_mut() || t != tcx.types.u8 || !(1..=16).contains(&n) {
            return None;
        }
        locals.insert(Local::arg(1), Value::OutputRoot);
        n
    } else {
        0
    };
    let state = State {
        tcx,
        body,
        locals,
        cursor: 0,
        output: (0..width).map(Byte::Initial).collect(),
        required: 0,
        path: Vec::new(),
        writes: Vec::new(),
    };
    let mut budget = 256;
    Some(Json::obj(vec![
        ("width", number(width)),
        ("tree", state.run(mir::START_BLOCK, &mut budget, 0)?),
    ]))
}
