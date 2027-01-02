//! Scalar operations in generated methods. Keep calls on records as ordinary
//! contract invocations so the callee's preconditions and body are still checked.
use super::*;
use rustc_span::def_id::DefId;

/// Resolve only the inherent method on the compiler's own unsigned primitive.
/// A trait method, wrapper type or another crate named core cannot match.
pub(super) fn unsigned_saturating_sub<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    term: &TerminatorKind<'tcx>,
) -> bool {
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(_),
        ..
    } = term
    else {
        return false;
    };
    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
        return false;
    };
    let Some(owner) = tcx.impl_of_assoc(id) else {
        return false;
    };
    if tcx
        .lang_items()
        .sized_trait()
        .is_none_or(|sized| sized.krate != id.krate)
        || tcx.trait_of_assoc(id).is_some()
        || tcx
            .opt_item_name(id)
            .is_none_or(|n| n.as_str() != "saturating_sub")
        || args.len() != 2
        || destination.as_local().is_none()
    {
        return false;
    }
    let ty = tcx.type_of(owner).instantiate_identity().skip_norm_wip();
    matches!(ty.kind(), TyKind::Uint(_))
        && args.iter().all(|a| a.node.ty(body, tcx) == ty)
        && destination.ty(body, tcx).ty == ty
        && edges::sysroot(tcx, id)
        && tcx.is_mir_available(id)
        && forwards_intrinsic(tcx, tcx.optimized_mir(id), ty)
}

/// Require the real, pinned sysroot wrapper to pass both arguments, unmodified
/// and in order, to the compiler intrinsic and to return its result directly.
/// No other statements, cleanup blocks or unwind successors are permitted.
fn forwards_intrinsic<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, ty: Ty<'tcx>) -> bool {
    if body.arg_count != 2
        || body.return_ty() != ty
        || body.basic_blocks.len() != 2
        || body.args_iter().any(|arg| body.local_decls[arg].ty != ty)
        || body
            .basic_blocks
            .iter()
            .any(|bb| bb.is_cleanup || !bb.statements.is_empty())
    {
        return false;
    }
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        unwind: mir::UnwindAction::Unreachable,
        ..
    } = &body.basic_blocks[mir::START_BLOCK].terminator().kind
    else {
        return false;
    };
    let TyKind::FnDef(intrinsic, _) = *func.ty(body, tcx).kind() else {
        return false;
    };
    tcx.intrinsic(intrinsic)
        .is_some_and(|i| i.name.as_str() == "saturating_sub")
        && *destination == Place::from(mir::RETURN_PLACE)
        && args.len() == 2
        && args
            .iter()
            .zip(body.args_iter())
            .all(|(a, local)| a.node.place() == Some(Place::from(local)))
        && matches!(
            body.basic_blocks[*next].terminator().kind,
            TerminatorKind::Return
        )
}

impl<'tcx> MirLowerer<'_, 'tcx> {
    /// The unsigned difference is representable when rhs < lhs. Use the
    /// ordinary typed MIR arithmetic lowerer on that branch only.
    pub(super) fn saturating_difference(
        &mut self,
        lhs: &Operand<'tcx>,
        rhs: &Operand<'tcx>,
        env: &HashMap<Local, SymVal>,
        span: Span,
    ) -> Result<Json, String> {
        let ty = lhs.ty(self.body, self.tcx);
        let less = Rvalue::BinaryOp(BinOp::Lt, Box::new((rhs.clone(), lhs.clone())));
        let sub = Rvalue::BinaryOp(BinOp::Sub, Box::new((lhs.clone(), rhs.clone())));
        let SymVal::Expr(cond) = self.eval_rvalue(&less, self.tcx.types.bool, env, span)? else {
            return Err("expected scalar comparison".into());
        };
        let SymVal::Expr(diff) = self.eval_rvalue(&sub, ty, env, span)? else {
            return Err("expected scalar difference".into());
        };
        let ty = ty_to_json(self.tcx, ty);
        let zero = Json::obj(vec![
            ("id", Json::Str(self.pending_id())),
            ("op", Json::Str("literal".into())),
            ("type", ty.clone()),
            ("source", span_to_json(self.tcx, span)),
            ("value", Json::Uint(0)),
        ]);
        Ok(Json::obj(vec![
            ("id", Json::Str(self.pending_id())),
            ("op", Json::Str("conditional".into())),
            ("type", ty),
            ("source", span_to_json(self.tcx, span)),
            ("condition", cond),
            ("then", diff),
            ("else", zero),
        ]))
    }

    /// Bind a whole shared receiver only when the compiler resolves exactly
    /// the same record and field layout at both ends of the invocation.
    pub(super) fn shared_record_arguments(
        &self,
        id: DefId,
        arg: &Operand<'tcx>,
        env: &HashMap<Local, SymVal>,
    ) -> Option<Vec<Json>> {
        let local = arg.place()?.as_local()?;
        let SymVal::Projected {
            shared: true,
            record: true,
            values,
            field_slots,
            nested_fields,
            ..
        } = env.get(&local)?
        else {
            return None;
        };
        let ty = self.body.local_decls[local].ty;
        let sig = self.tcx.instantiate_bound_regions_with_erased(
            self.tcx.fn_sig(id).instantiate_identity().skip_norm_wip(),
        );
        let [param] = sig.inputs() else {
            return None;
        };
        if self.tcx.erase_and_anonymize_regions(ty) != self.tcx.erase_and_anonymize_regions(*param)
            || !matches!(ty.kind(), TyKind::Ref(_, t, m) if !m.is_mut() && matches!(t.kind(), TyKind::Adt(def, _) if def.is_struct()))
        {
            return None;
        }
        let shape = projected_inputs(self.tcx, id, *param, "receiver", false)?;
        (shape.shared
            && shape.record
            && shape.fields.len() == values.len()
            && shape.field_slots == *field_slots
            && shape.nested_fields == *nested_fields)
            .then(|| values.clone())
    }
}

/// A generic body may return the same scalar for every instantiation. Only
/// permit literals and scalar temporaries, never an input, associated or const
/// parameter, callback or destructor. Lower the original overflow assertions.
pub(super) fn constant_result(body: &Body<'_>) -> bool {
    if !matches!(
        body.return_ty().kind(),
        TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_)
    ) || !body.args_iter().all(|arg| {
        matches!(body.local_decls[arg].ty.kind(),
            TyKind::Ref(_, _, mode) if !mode.is_mut())
    }) {
        return false;
    }
    let independent = |op: &Operand<'_>| match op {
        Operand::Constant(c) => {
            !c.const_.has_non_region_param()
                && !c.const_.has_aliases()
                && matches!(
                    c.const_.ty().kind(),
                    TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_)
                )
        }
        Operand::Copy(p) | Operand::Move(p) => {
            p.local.index() > body.arg_count
                && matches!(
                    p.projection.as_ref(),
                    [] | [mir::ProjectionElem::Field(_, _)]
                )
        }
        _ => false,
    };
    body.basic_blocks.iter().all(|block| {
        let clean = block.statements.iter().all(|stmt| match &stmt.kind {
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {
                true
            }
            StatementKind::Assign(a)
                if a.0.projection.is_empty()
                    && (a.0.local == mir::RETURN_PLACE || a.0.local.index() > body.arg_count) =>
            {
                match &a.1 {
                    Rvalue::Use(op, _) => independent(op),
                    Rvalue::BinaryOp(
                        BinOp::Eq
                        | BinOp::Ne
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Gt
                        | BinOp::Ge
                        | BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::AddWithOverflow
                        | BinOp::SubWithOverflow
                        | BinOp::MulWithOverflow,
                        pair,
                    ) => independent(&pair.0) && independent(&pair.1),
                    _ => false,
                }
            }
            _ => false,
        });
        clean
            && match &block.terminator().kind {
                TerminatorKind::Return => true,
                TerminatorKind::Assert {
                    cond,
                    expected: false,
                    msg,
                    ..
                } => {
                    independent(cond)
                        && matches!(
                            **msg,
                            AssertKind::Overflow(BinOp::Add | BinOp::Sub | BinOp::Mul, ..)
                        )
                }
                _ => false,
            }
    })
}
