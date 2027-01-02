//! Typed transfers for replaying waker registration and resolution.
//! The guard-producing call identifies the returned guard, not the mutex
//! locked inside its implementation. Unknown effects stay in the trace.
pub(super) mod resolution;

use super::*;
use mir::visit::{PlaceContext, Visitor};
use mir::ProjectionElem::{Deref, Downcast, Field};
use rustc_span::{def_id::DefId, sym, Symbol};

fn local(l: Local) -> Json {
    Json::Uint(l.index() as u128)
}

fn op<const N: usize>(kind: &str, args: [Json; N]) -> Json {
    Json::Arr(
        std::iter::once(Json::Str(kind.into()))
            .chain(args)
            .collect(),
    )
}

fn reference(ty: Ty<'_>, mutable: bool) -> Option<Ty<'_>> {
    let TyKind::Ref(_, inner, mode) = *ty.kind() else {
        return None;
    };
    (mode.is_mut() == mutable).then_some(inner)
}

fn is(ty: Ty<'_>, id: DefId) -> bool {
    ty.ty_adt_def().is_some_and(|adt| adt.did() == id)
}

fn inner(ty: Ty<'_>, id: DefId) -> Option<Ty<'_>> {
    let TyKind::Adt(adt, args) = *ty.kind() else {
        return None;
    };
    (adt.did() == id).then(|| args.types().next()).flatten()
}

fn inherent(tcx: TyCtxt<'_>, method: DefId, owner: DefId, name: &str) -> bool {
    method.krate == owner.krate
        && tcx.opt_associated_item(method).is_some()
        && tcx.trait_of_assoc(method).is_none()
        && tcx
            .impl_of_assoc(method)
            .is_some_and(|i| tcx.inherent_impls(owner).contains(&i))
        && tcx.item_name(method) == Symbol::intern(name)
}

#[derive(Default)]
struct UsesReturn(bool);

impl<'tcx> Visitor<'tcx> for UsesReturn {
    fn visit_local(&mut self, l: Local, _: PlaceContext, _: mir::Location) {
        self.0 |= l == mir::RETURN_PLACE;
    }
}

#[derive(Clone, Copy)]
enum Protocol {
    Registration(Local),
    Resolution,
}

struct Trace<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    protocol: Protocol,
    cx: DefId,
    waker: DefId,
    option: DefId,
    guard: DefId,
    mutex: DefId,
}

impl<'a, 'tcx> Trace<'a, 'tcx> {
    fn new(tcx: TyCtxt<'tcx>, body: &'a Body<'tcx>, protocol: Protocol) -> Option<Self> {
        let cx = tcx.lang_items().context()?;
        let item = |name| tcx.get_diagnostic_item(Symbol::intern(name));
        let waker = item("Waker")?;
        let mutex = item("Mutex")?;
        let guard = item("MutexGuard")?;
        if waker.krate != cx.krate
            || guard.krate != mutex.krate
            || !edges::sysroot(tcx, guard)
            || !edges::sysroot(tcx, cx)
        {
            return None;
        }
        Some(Self {
            tcx,
            body,
            protocol,
            cx,
            waker,
            option: tcx.lang_items().option_type()?,
            guard,
            mutex,
        })
    }

    fn optional_waker(&self, ty: Ty<'tcx>) -> bool {
        inner(ty, self.option).is_some_and(|t| is(t, self.waker))
    }

    fn role(
        &self,
        method: DefId,
        resolved: DefId,
        args: &[&Operand<'tcx>],
        output: Ty<'tcx>,
    ) -> Option<&'static str> {
        let tcx = self.tcx;
        let lang = tcx.lang_items();
        let recv = args.first()?.ty(self.body, tcx);
        let implements = |owner: DefId| {
            resolved.krate == owner.krate
                && tcx
                    .opt_associated_item(resolved)
                    .and_then(|i| i.trait_item_def_id())
                    == Some(method)
        };
        // Projected operands cannot stand in for the whole recorded local.
        if args
            .iter()
            .any(|arg| arg.place().and_then(|p| p.as_local()).is_none())
        {
            return None;
        }
        match args {
            [_] if matches!(self.protocol, Protocol::Registration(_))
                && method == resolved
                && inherent(tcx, method, self.cx, "waker")
                && is(reference(recv, false)?, self.cx)
                && is(reference(output, false)?, self.waker) =>
            {
                Some("context")
            }
            [_] if matches!(self.protocol, Protocol::Registration(_))
                && Some(method) == lang.clone_fn()
                && implements(self.waker)
                && is(reference(recv, false)?, self.waker)
                && is(output, self.waker) =>
            {
                Some("clone")
            }
            [_] if is(output, self.guard)
                && inner(reference(recv, false)?, self.mutex)? == inner(output, self.guard)? =>
            {
                Some("guard")
            }
            [_] if tcx.is_diagnostic_item(Symbol::intern("deref_mut_method"), method)
                && tcx.trait_of_assoc(method) == lang.deref_mut_trait()
                && implements(self.guard)
                && inner(reference(recv, true)?, self.guard)? == reference(output, true)? =>
            {
                Some("deref")
            }
            [_, value]
                if matches!(self.protocol, Protocol::Registration(_))
                    && method == resolved
                    && inherent(tcx, method, self.option, "replace")
                    && self.optional_waker(reference(recv, true)?)
                    && matches!(value, Operand::Move(_))
                    && is(value.ty(self.body, tcx), self.waker)
                    && self.optional_waker(output) =>
            {
                Some("replace")
            }
            // Moving a reborrow into drop ends the borrow but leaves
            // the guard (and hence the lock) or the old waker alive.
            [Operand::Move(_)]
                if method == resolved
                    && method.krate == self.cx.krate
                    && (is(recv, self.guard) || self.optional_waker(recv))
                    && tcx.is_diagnostic_item(sym::mem_drop, method) =>
            {
                Some("drop")
            }
            [arg] if matches!(self.protocol, Protocol::Resolution) => {
                self.resolver_role(method, resolved, arg, output)
            }
            _ => None,
        }
    }

    fn call(&self, term: &TerminatorKind<'tcx>) -> Option<Json> {
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = term
        else {
            return None;
        };
        let tcx = self.tcx;
        let dest = destination.as_local()?;
        let TyKind::FnDef(method, types) = *func.ty(self.body, tcx).kind() else {
            return None;
        };
        let env = ty::TypingEnv::post_analysis(tcx, self.body.source.def_id());
        let resolved = match ty::Instance::try_resolve(tcx, env, method, types.skip_binder())
            .ok()
            .flatten()
            .map(|i| i.def)
        {
            Some(ty::InstanceKind::Item(id)) => Some(id),
            _ => None,
        };
        let args: Vec<_> = args.iter().map(|a| &a.node).collect();
        let role =
            resolved.and_then(|id| self.role(method, id, &args, self.body.local_decls[dest].ty));
        Some(Json::obj(vec![
            ("definition", Json::Str(coverage::id(tcx, method))),
            ("provider", Json::Str(origins::safety_provider(tcx, method))),
            (
                "resolved",
                resolved.map_or(Json::Null, |id| Json::Str(coverage::id(tcx, id))),
            ),
            (
                "resolved_provider",
                resolved.map_or(Json::Null, |id| {
                    Json::Str(origins::safety_provider(tcx, id))
                }),
            ),
            ("role", Json::Str(role.unwrap_or("other").into())),
            ("dest", local(dest)),
            (
                "args",
                Json::Arr(
                    args.iter()
                        .map(|a| {
                            a.place()
                                .and_then(|p| p.as_local())
                                .map_or(Json::Null, local)
                        })
                        .collect(),
                ),
            ),
        ]))
    }

    fn assignment(&self, dst: Local, rhs: &Rvalue<'tcx>) -> Option<Json> {
        let ty = |l: Local| self.body.local_decls[l].ty;
        let d = local(dst);
        let transfer = |name, src| op(name, [d.clone(), local(src)]);
        match rhs {
            Rvalue::Use(Operand::Constant(c), _) if ty(dst).is_bool() => {
                Some(op("flag", [d, Json::Bool(c.const_.try_to_bool()?)]))
            }
            Rvalue::Use(Operand::Move(p), _) => Some(transfer("move", p.as_local()?)),
            Rvalue::Use(Operand::Copy(p), _)
                if (1..=self.body.arg_count).contains(&p.local.index())
                    && !matches!(self.protocol, Protocol::Registration(cx) if p.local == cx)
                    && is(reference(ty(dst), false)?, self.mutex)
                    && p.projection.iter().all(|e| matches!(e, Deref | Field(..))) =>
            {
                Some(op("input", [d]))
            }
            Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p)
                if p.projection.is_empty() && is(ty(p.local), self.guard) =>
            {
                Some(transfer("borrow", p.local))
            }
            Rvalue::Ref(_, mir::BorrowKind::Mut { .. } | mir::BorrowKind::Shared, p)
                if matches!(p.projection.as_ref(), [Deref])
                    && matches!(ty(p.local).kind(), TyKind::Ref(..)) =>
            {
                Some(transfer("borrow", p.local))
            }
            Rvalue::Discriminant(p)
                if matches!(p.projection.as_ref(), [Deref])
                    && reference(ty(p.local), true)?.ty_adt_def()?.is_enum() =>
            {
                Some(transfer("tag", p.local))
            }
            Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p) => {
                let [Deref, Downcast(_, v), Field(i, field_ty)] = p.projection.as_ref() else {
                    return None;
                };
                let owner = reference(ty(p.local), true)?.ty_adt_def()?;
                if !owner.is_enum() || !self.optional_waker(*field_ty) {
                    return None;
                }
                let tag = owner.discriminant_for_variant(self.tcx, *v).val;
                Some(op(
                    "field",
                    [
                        d,
                        local(p.local),
                        Json::Uint(tag),
                        Json::Uint(i.index() as u128),
                    ],
                ))
            }
            _ => None,
        }
    }

    // Even a Ready-only arm may not alias or modify the return place.
    // Otherwise an opaque statement could turn a Ready path into Pending.
    fn statement(&self, stmt: &mir::Statement<'tcx>, at: mir::Location) -> Option<Json> {
        let mut ret = UsesReturn::default();
        if let StatementKind::Assign(a) = &stmt.kind {
            if a.0.as_local() == Some(mir::RETURN_PLACE) {
                ret.visit_rvalue(&a.1, at);
                let Rvalue::Aggregate(kind, _) = &a.1 else {
                    return None;
                };
                let mir::AggregateKind::Adt(id, v, ..) = **kind else {
                    return None;
                };
                let lang = self.tcx.lang_items();
                if ret.0 || id != lang.poll()? {
                    return None;
                }
                return match Some(self.tcx.adt_def(id).variant(v).def_id) {
                    v if v == lang.poll_pending_variant() => Some(op("pending", [])),
                    v if v == lang.poll_ready_variant() => Some(op("ready", [])),
                    _ => None,
                };
            }
        }
        ret.visit_statement(stmt, at);
        if ret.0 {
            return None;
        }
        Some(match &stmt.kind {
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                op("clear", [local(*l)])
            }
            StatementKind::Assign(a) => {
                a.0.as_local()
                    .and_then(|l| self.assignment(l, &a.1))
                    .unwrap_or_else(|| op("other", []))
            }
            _ => op("other", []),
        })
    }

    fn block(&self, bb: BasicBlock) -> Option<Json> {
        let data = &self.body.basic_blocks[bb];
        let term = data.terminator();
        if matches!(self.protocol, Protocol::Registration(_)) {
            let mut ret = UsesReturn::default();
            ret.visit_terminator(term, self.body.terminator_loc(bb));
            if (ret.0 && !matches!(term.kind, TerminatorKind::Return))
                || matches!(term.kind, TerminatorKind::TailCall { .. })
            {
                return None;
            }
        }
        let test = match &term.kind {
            TerminatorKind::SwitchInt { discr, .. } => discr.place().and_then(|p| p.as_local()),
            _ => None,
        };
        let mut ops = Vec::new();
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            if !matches!(stmt.kind, StatementKind::Nop) {
                ops.push(match self.protocol {
                    Protocol::Registration(_) => self.statement(
                        stmt,
                        mir::Location {
                            block: bb,
                            statement_index,
                        },
                    )?,
                    Protocol::Resolution => self
                        .resolver_statement(&stmt.kind)
                        .unwrap_or_else(|| op("other", [])),
                });
            }
        }
        let mut fields = vec![
            ("block", cleanup::block(bb)),
            ("ops", Json::Arr(ops)),
            ("call", self.call(&term.kind).unwrap_or(Json::Null)),
            ("test", test.map_or(Json::Null, local)),
            ("slot", self.guard_slot(&term.kind).unwrap_or(Json::Null)),
        ];
        if matches!(self.protocol, Protocol::Resolution) {
            fields.push((
                "dispose",
                self.dispose(&term.kind).map_or(Json::Null, local),
            ));
        }
        Some(Json::obj(fields))
    }
}

pub(super) fn capture<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    reachable: &HashSet<BasicBlock>,
) -> Option<Json> {
    let lang = tcx.lang_items();
    if !is(body.return_ty(), lang.poll()?) {
        return None;
    }
    let cx = lang.context()?;
    let mut inputs = body
        .args_iter()
        .filter(|&l| reference(body.local_decls[l].ty, true).is_some_and(|ty| is(ty, cx)));
    let context = inputs.next()?;
    if inputs.next().is_some() {
        return None;
    }
    let trace = Trace::new(tcx, body, Protocol::Registration(context))?;
    let blocks = body
        .basic_blocks
        .indices()
        .filter(|bb| reachable.contains(bb))
        .map(|bb| trace.block(bb))
        .collect::<Option<_>>()?;
    Some(Json::obj(vec![
        ("context", local(context)),
        ("blocks", Json::Arr(blocks)),
    ]))
}
