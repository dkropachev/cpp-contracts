//! Whole-body, straight-line MIR observations. Resolve owners and places here,
//! independently of contract text. An unsupported statement invalidates the trace.
use super::*;
use mir::ProjectionElem::{Deref, Field, Index};
use rustc_span::{sym, Symbol};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Slice,
    Vector,
    Iterator,
    Record,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Binding {
    Root,
    Pointer,
    Length,
    Index(u64),
    Test(u64),
    Element(u64),
    Value(Source),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Parameter,
    Constant(u8),
    Read(usize),
}

impl Source {
    fn json(self) -> Json {
        Json::obj(vec![match self {
            Self::Parameter => ("parameter", Json::Uint(2)),
            Self::Constant(byte) => ("constant", Json::Uint(byte as u128)),
            Self::Read(i) => ("read", Json::Uint(i as u128)),
        }])
    }
}

struct Trace<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    shape: Shape,
    locals: HashMap<Local, Binding>,
    events: Vec<Json>,
    location: (BasicBlock, usize),
}

impl<'tcx> Trace<'_, 'tcx> {
    fn emit(&mut self, op: &str, mut fields: Vec<(&'static str, Json)>) -> Binding {
        let (block, statement) = self.location;
        fields.extend([
            ("op", Json::Str(op.into())),
            ("block", Json::Uint(block.index() as u128)),
            ("statement", Json::Uint(statement as u128)),
        ]);
        let event = self.events.len();
        self.events.push(Json::obj(fields));
        Binding::Value(Source::Read(event))
    }

    fn index(&self, place: &Place<'tcx>) -> Option<u64> {
        match (
            self.shape,
            self.locals.get(&place.local)?,
            &place.projection[..],
        ) {
            (Shape::Slice, Binding::Root, [Deref, Index(i)]) => {
                let Binding::Index(value) = self.locals.get(i)? else {
                    return None;
                };
                Some(*value)
            }
            (Shape::Vector, Binding::Element(index), [Deref]) => Some(*index),
            (Shape::Record, Binding::Root, [Deref, Field(i, _)]) => Some(i.index() as u64),
            _ => None,
        }
    }

    fn operand(&mut self, op: &Operand<'tcx>) -> Option<Binding> {
        if let Operand::Constant(c) = op {
            if c.const_.has_non_region_param() || c.const_.has_aliases() {
                return None;
            }
            let bits = c
                .const_
                .try_eval_bits(self.tcx, self.body.typing_env(self.tcx))?;
            let ty = op.ty(self.body, self.tcx);
            return if ty == self.tcx.types.usize {
                Some(Binding::Index(bits.try_into().ok()?))
            } else if matches!(ty.kind(), TyKind::Uint(_)) {
                Some(Binding::Value(Source::Constant(bits.try_into().ok()?)))
            } else {
                None
            };
        }
        let place = op.place()?;
        if let Some(local) = place.as_local() {
            return self.locals.get(&local).copied();
        }
        let i = self.index(&place)?;
        Some(self.emit("read", vec![("index", Json::Uint(i as u128))]))
    }

    fn assign(&mut self, dst: Place<'tcx>, rv: &Rvalue<'tcx>) -> Option<()> {
        let value = match rv {
            Rvalue::Ref(_, mir::BorrowKind::Shared | mir::BorrowKind::Mut { .. }, p)
                if matches!(&p.projection[..], [Deref])
                    && self.locals.get(&p.local) == Some(&Binding::Root) =>
            {
                Binding::Root
            }
            Rvalue::RawPtr(mir::RawPtrKind::FakeForPtrMetadata, p)
                if self.shape == Shape::Slice
                    && matches!(&p.projection[..], [Deref])
                    && self.locals.get(&p.local) == Some(&Binding::Root) =>
            {
                Binding::Pointer
            }
            Rvalue::UnaryOp(UnOp::PtrMetadata, op) if self.operand(op)? == Binding::Pointer => {
                Binding::Length
            }
            Rvalue::BinaryOp(BinOp::Lt, ops) => {
                let (Binding::Index(i), Binding::Length) =
                    (self.operand(&ops.0)?, self.operand(&ops.1)?)
                else {
                    return None;
                };
                Binding::Test(i)
            }
            Rvalue::Use(op, _) => self.operand(op)?,
            Rvalue::Aggregate(kind, fields)
                if self.shape == Shape::Record && dst == Place::return_place() =>
            {
                let mir::AggregateKind::Adt(did, _, args, None, None) = **kind else {
                    return None;
                };
                let TyKind::Adt(def, expected) = self.body.return_ty().kind() else {
                    return None;
                };
                if def.did() != did
                    || args != *expected
                    || fields.len() != def.non_enum_variant().fields.len()
                {
                    return None;
                }
                let values = fields
                    .iter()
                    .map(|op| {
                        let Binding::Value(value) = self.operand(op)? else {
                            return None;
                        };
                        Some(value.json())
                    })
                    .collect::<Option<Vec<_>>>()?;
                self.emit("pack", vec![("fields", Json::Arr(values))])
            }
            _ => return None,
        };
        if let Some(local) = dst.as_local() {
            if local.index() > 0 && local.index() <= self.body.arg_count {
                return None;
            }
            self.locals.insert(local, value);
        } else {
            if !matches!(self.shape, Shape::Slice | Shape::Vector) {
                return None;
            }
            let i = self.index(&dst)?;
            let Binding::Value(source) = value else {
                return None;
            };
            self.emit(
                "write",
                vec![("index", Json::Uint(i as u128)), ("value", source.json())],
            );
        }
        Some(())
    }

    fn call(&mut self, term: &TerminatorKind<'tcx>) -> Option<BasicBlock> {
        let TerminatorKind::Call {
            func,
            args,
            destination,
            target: Some(next),
            ..
        } = term
        else {
            return None;
        };
        let tcx = self.tcx;
        let TyKind::FnDef(did, subst) = *func.ty(self.body, tcx).kind() else {
            return None;
        };
        let owner = tcx.trait_of_assoc(did)?;
        if !matches!(self.shape, Shape::Iterator | Shape::Vector) {
            return None;
        }
        let ty::InstanceKind::Item(implementation) =
            ty::Instance::try_resolve(tcx, self.body.typing_env(tcx), did, subst.no_bound_vars()?)
                .ok()??
                .def
        else {
            return None;
        };
        let dst = destination.as_local()?;
        if (dst.index() > 0 && dst.index() <= self.body.arg_count)
            || self.operand(&args.first()?.node)? != Binding::Root
            || tcx.associated_item(implementation).trait_item_def_id()? != did
        {
            return None;
        }
        let mut site = vec![
            ("trait_method", Json::Str(coverage::id(tcx, did))),
            (
                "implementation",
                Json::Str(coverage::id(tcx, implementation)),
            ),
        ];
        let result = match self.shape {
            Shape::Iterator
                if args.len() == 1
                    && Some(owner) == tcx.lang_items().iterator_trait()
                    && Some(did) == tcx.lang_items().next_fn()
                    && tcx.crate_name(implementation.krate).as_str() == "core" =>
            {
                self.emit("advance", site)
            }
            Shape::Vector
                if args.len() == 2
                    && (Some(owner) == tcx.lang_items().index_trait()
                        || Some(owner) == tcx.lang_items().index_mut_trait())
                    && tcx.crate_name(implementation.krate).as_str() == "alloc"
                    && args[1].node.ty(self.body, tcx) == tcx.types.usize
                    && matches!(destination.ty(self.body, tcx).ty.kind(), TyKind::Ref(_, t, _) if *t == self.body.return_ty()) =>
            {
                let Binding::Index(i) = self.operand(&args[1].node)? else {
                    return None;
                };
                site.push(("index", Json::Uint(i as u128)));
                self.emit("index", site);
                Binding::Element(i)
            }
            _ => return None,
        };
        self.locals.insert(dst, result);
        Some(*next)
    }

    fn run(mut self) -> Option<Json> {
        let mut bb = mir::START_BLOCK;
        let mut seen = HashSet::new();
        let mut path = vec![];
        while seen.insert(bb) {
            let block = &self.body.basic_blocks[bb];
            if block.is_cleanup {
                return None;
            }
            path.push(Json::Uint(bb.index() as u128));
            for (i, stmt) in block.statements.iter().enumerate() {
                self.location = (bb, i);
                match &stmt.kind {
                    StatementKind::StorageLive(l) | StatementKind::StorageDead(l)
                        if l.index() > self.body.arg_count =>
                    {
                        self.locals.remove(l);
                    }
                    StatementKind::Assign(a) => self.assign(a.0, &a.1)?,
                    _ => return None,
                }
            }
            self.location = (bb, block.statements.len());
            let term = &block.terminator().kind;
            bb = match term {
                TerminatorKind::Goto { target } => *target,
                TerminatorKind::Assert {
                    cond,
                    expected: true,
                    msg,
                    target,
                    ..
                } if matches!(**msg, AssertKind::BoundsCheck { .. }) => {
                    let Binding::Test(i) = self.operand(cond)? else {
                        return None;
                    };
                    self.emit("check", vec![("index", Json::Uint(i as u128))]);
                    *target
                }
                TerminatorKind::Call { .. } => self.call(term)?,
                TerminatorKind::Return if seen.len() == self.body.basic_blocks.len() => {
                    let Binding::Value(result) = *self.locals.get(&mir::RETURN_PLACE)? else {
                        return None;
                    };
                    self.emit("return", vec![("value", result.json())]);
                    return Some(Json::obj(vec![
                        (
                            "kind",
                            Json::Str(
                                match self.shape {
                                    Shape::Record => "record",
                                    Shape::Slice => "slice",
                                    Shape::Vector => "vector",
                                    Shape::Iterator => "iterator",
                                }
                                .into(),
                            ),
                        ),
                        ("path", Json::Arr(path)),
                        ("events", Json::Arr(self.events)),
                    ]));
                }
                _ => return None,
            };
        }
        None
    }
}

pub(super) fn observe<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    if !(1..=2).contains(&body.arg_count) {
        return None;
    }
    let arg = Local::arg(0);
    let TyKind::Ref(_, ty, mode) = *body.local_decls[arg].ty.kind() else {
        return None;
    };
    let mut locals = HashMap::from([(arg, Binding::Root)]);
    if body.arg_count == 2 {
        if !mode.is_mut() || body.local_decls[Local::arg(1)].ty != body.return_ty() {
            return None;
        }
        locals.insert(Local::arg(1), Binding::Value(Source::Parameter));
    }
    let mut record_fields = vec![];
    let shape = match *ty.kind() {
        TyKind::Slice(t) if t == body.return_ty() => Shape::Slice,
        TyKind::Adt(def, args)
            if tcx.is_diagnostic_item(sym::Vec, def.did())
                && args.type_at(0) == body.return_ty() =>
        {
            Shape::Vector
        }
        TyKind::Adt(def, args)
            if tcx.is_diagnostic_item(Symbol::intern("SliceIter"), def.did())
                && matches!(args.types().next()?.kind(), TyKind::Uint(_))
                && mode.is_mut()
                && body.arg_count == 1 =>
        {
            let TyKind::Adt(option, substs) = body.return_ty().kind() else {
                return None;
            };
            if !tcx.is_diagnostic_item(sym::Option, option.did())
                || !matches!(substs.type_at(0).kind(), TyKind::Ref(_, t, m) if !m.is_mut() && *t == args.types().next()?)
            {
                return None;
            }
            Shape::Iterator
        }
        TyKind::Adt(def, args)
            if def.is_struct()
                && !mode.is_mut()
                && body.arg_count == 1
                && body.return_ty() == ty
                && !def.has_dtor(tcx) =>
        {
            for field in &def.non_enum_variant().fields {
                if !matches!(field.ty(tcx, args).skip_norm_wip().kind(), TyKind::Uint(_)) {
                    return None;
                }
                record_fields.push(Json::Str(field.name.to_string()));
            }
            if record_fields.is_empty() {
                return None;
            }
            Shape::Record
        }
        _ => return None,
    };
    if matches!(shape, Shape::Slice | Shape::Vector)
        && !matches!(body.return_ty().kind(), TyKind::Uint(_))
    {
        return None;
    }
    let trace = Trace {
        tcx,
        body,
        shape,
        locals,
        events: vec![],
        location: (mir::START_BLOCK, 0),
    }
    .run()?;
    Some(Json::obj(vec![
        ("trace", trace),
        ("input_type", Json::Str(ty.to_string())),
        ("result_type", Json::Str(body.return_ty().to_string())),
        ("record_fields", Json::Arr(record_fields)),
        ("mutable", Json::Bool(mode.is_mut())),
        ("arity", Json::Uint(body.arg_count as u128)),
    ]))
}
