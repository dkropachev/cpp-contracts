//! Observe each guard-producing site, including sites in loops and calls
//! whose provenance cannot be resolved. Replay starts at the call's normal
//! successor and does not infer that the call or a given iteration occurs.
use super::*;
use rustc_hir::def::DefKind;

impl<'tcx> Trace<'_, 'tcx> {
    // Look at every declared field, independently of the projections in
    // this body. Two optional wakers or an uncertain field cannot identify
    // a unique registration slot.
    fn slot(&self, state: Ty<'tcx>) -> Option<Json> {
        let TyKind::Adt(adt, args) = *state.kind() else {
            return None;
        };
        if !adt.is_enum() {
            return None;
        }
        let tcx = self.tcx;
        let env = self.body.typing_env(tcx);
        let mut slot = None;
        for (v, variant) in adt.variants().iter_enumerated() {
            for (i, field) in variant.fields.iter_enumerated() {
                let ty = tcx
                    .try_normalize_erasing_regions(env, field.ty(tcx, args))
                    .ok()?;
                if ty.has_param() || ty.has_aliases() {
                    return None;
                }
                if self.optional_waker(ty) && slot.replace((v, i)).is_some() {
                    return None;
                }
            }
        }
        let (variant, field) = slot?;
        Some(Json::obj(vec![
            ("adt", Json::Str(coverage::id(tcx, adt.did()))),
            (
                "state",
                specialization::fingerprint(tcx, tcx.erase_and_anonymize_regions(state)),
            ),
            (
                "provider",
                Json::Str(origins::safety_provider(tcx, adt.did())),
            ),
            (
                "tag",
                Json::Uint(adt.discriminant_for_variant(tcx, variant).val),
            ),
            ("field", Json::Uint(field.index() as u128)),
        ]))
    }

    pub(super) fn guard_slot(&self, term: &TerminatorKind<'tcx>) -> Option<Json> {
        let TerminatorKind::Call {
            destination,
            target: Some(_),
            ..
        } = term
        else {
            return None;
        };
        self.slot(inner(destination.ty(self.body, self.tcx).ty, self.guard)?)
    }

    pub(super) fn dispose(&self, term: &TerminatorKind<'tcx>) -> Option<Local> {
        let TerminatorKind::Drop { place, .. } = term else {
            return None;
        };
        if !matches!(place.projection.as_ref(), [Deref]) {
            return None;
        }
        self.slot(reference(self.body.local_decls[place.local].ty, true)?)?;
        Some(place.local)
    }

    pub(super) fn resolver_role(
        &self,
        method: DefId,
        resolved: DefId,
        arg: &Operand<'tcx>,
        output: Ty<'tcx>,
    ) -> Option<&'static str> {
        let tcx = self.tcx;
        let input = arg.ty(self.body, tcx);
        if Some(method) == tcx.lang_items().clone_fn()
            && tcx.opt_associated_item(resolved)?.trait_item_def_id()? == method
            && reference(input, false)? == output
            && !output.has_param()
            && !output.has_aliases()
            && !matches!(output.kind(), TyKind::Ref(..))
            && !is(output, self.guard)
            && !is(output, self.waker)
            && !self.optional_waker(output)
            && self.slot(output).is_none()
        {
            return Some("clone_data");
        }
        if method != resolved || !matches!(arg, Operand::Move(_)) {
            return None;
        }
        if is(input, self.waker) && inherent(tcx, method, self.waker, "wake") {
            return Some("wake");
        }
        if reference(input, true)? != output {
            return None;
        }
        if self.optional_waker(output) && inherent(tcx, method, self.option, "take") {
            return Some("take_slot");
        }
        // mem::take has no diagnostic item. Require the exact free function
        // in the module which owns the compiler's mem_replace item.
        let replace = tcx.get_diagnostic_item(Symbol::intern("mem_replace"))?;
        if method.krate == self.cx.krate
            && tcx.def_kind(method) == DefKind::Fn
            && tcx.parent(method) == tcx.parent(replace)
            && tcx.item_name(method) == Symbol::intern("take")
            && self.slot(output).is_some()
        {
            return Some("take_state");
        }
        None
    }

    pub(super) fn resolver_statement(&self, stmt: &StatementKind<'tcx>) -> Option<Json> {
        let a = match stmt {
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                return Some(op("clear", [local(*l)]));
            }
            StatementKind::Assign(a) => a,
            _ => return None,
        };
        let ty = |l: Local| self.body.local_decls[l].ty;
        let tcx = self.tcx;
        if matches!(a.0.projection.as_ref(), [Deref]) {
            let Rvalue::Use(Operand::Move(src), _) = &a.1 else {
                return None;
            };
            let src = src.as_local()?;
            if reference(ty(a.0.local), true)? != ty(src) || !ty(src).ty_adt_def()?.is_enum() {
                return None;
            }
            return Some(op("publish", [local(a.0.local), local(src)]));
        }
        let dest = a.0.as_local()?;
        let d = local(dest);
        match &a.1 {
            Rvalue::Use(Operand::Constant(_), _) if !ty(dest).is_bool() => Some(op("data", [d])),
            Rvalue::Ref(_, mir::BorrowKind::Shared, p)
                if p.projection.is_empty()
                    || (matches!(p.projection.as_ref(), [Deref])
                        && matches!(ty(p.local).kind(), TyKind::Ref(..))) =>
            {
                Some(op("shared", [d, local(p.local)]))
            }
            Rvalue::Discriminant(p)
                if p.projection.is_empty() && ty(p.local).ty_adt_def()?.is_enum() =>
            {
                Some(op("owned_tag", [d, local(p.local)]))
            }
            Rvalue::Use(Operand::Move(p), _) if !p.projection.is_empty() => {
                let [Downcast(_, v), Field(i, field_ty)] = p.projection.as_ref() else {
                    return None;
                };
                let owner = ty(p.local).ty_adt_def()?;
                if !owner.is_enum() || ty(dest) != *field_ty {
                    return None;
                }
                if self.optional_waker(ty(p.local))
                    && owner.variant(*v).def_id == tcx.lang_items().option_some_variant()?
                    && i.index() == 0
                    && is(*field_ty, self.waker)
                {
                    return Some(op("unwrap", [d, local(p.local)]));
                }
                if !self.optional_waker(*field_ty) {
                    return None;
                }
                Some(op(
                    "extract",
                    [
                        d,
                        local(p.local),
                        Json::Uint(owner.discriminant_for_variant(tcx, *v).val),
                        Json::Uint(i.index() as u128),
                    ],
                ))
            }
            Rvalue::Aggregate(kind, _) => {
                let mir::AggregateKind::Adt(id, v, ..) = **kind else {
                    return None;
                };
                let adt = ty(dest).ty_adt_def()?;
                if !adt.is_enum() || adt.did() != id {
                    return None;
                }
                Some(op(
                    "make",
                    [
                        d,
                        Json::Str(coverage::id(tcx, id)),
                        Json::Str(origins::safety_provider(tcx, id)),
                        Json::Uint(adt.discriminant_for_variant(tcx, v).val),
                    ],
                ))
            }
            _ => self.assignment(dest, &a.1),
        }
    }
}

pub(crate) fn capture<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    reachable: &HashSet<BasicBlock>,
) -> Option<Json> {
    let trace = Trace::new(tcx, body, Protocol::Resolution)?;
    if !reachable.iter().any(|&bb| {
        trace
            .guard_slot(&body.basic_blocks[bb].terminator().kind)
            .is_some()
    }) {
        return None;
    }
    let option = tcx.adt_def(trace.option);
    let tag = |id| {
        Json::Uint(
            option
                .discriminant_for_variant(tcx, option.variant_index_with_id(id))
                .val,
        )
    };
    let blocks = body
        .basic_blocks
        .indices()
        .filter(|bb| reachable.contains(bb))
        .map(|bb| trace.block(bb))
        .collect::<Option<_>>()?;
    Some(Json::obj(vec![
        ("some", tag(tcx.lang_items().option_some_variant()?)),
        ("none", tag(tcx.lang_items().option_none_variant()?)),
        ("blocks", Json::Arr(blocks)),
    ]))
}
