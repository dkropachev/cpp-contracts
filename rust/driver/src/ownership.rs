//! A linear guard holding a single exclusive boolean loan. Follow MIR
//! transfers and consume the current owner at a compiler drop or mem::drop.
use super::*;
use mir::ProjectionElem::{Deref, Field};

#[derive(Debug, Clone)]
pub(super) struct Guard {
    loan: Local,
    definition: LocalDefId,
    value: bool,
    write: Span,
    transfers: Vec<Span>,
}

fn destructor<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, loan: Local, span: Span) -> Option<Guard> {
    let TyKind::Adt(def, args) = ty.kind() else {
        return None;
    };
    if !def.is_struct() || def.non_enum_variant().fields.len() != 1 {
        return None;
    }
    let field_ty = def
        .non_enum_variant()
        .fields
        .iter()
        .next()?
        .ty(tcx, args)
        .skip_norm_wip();
    if !matches!(field_ty.kind(), TyKind::Ref(_, ty, mode) if *ty == tcx.types.bool && mode.is_mut())
    {
        return None;
    }
    let definition = def.destructor(tcx)?.did.as_local()?;
    if body_contains_unsafe(tcx, definition) {
        return None;
    }
    let body = tcx.mir_drops_elaborated_and_const_checked(definition);
    if body.is_stolen() {
        return None;
    }
    let body = body.borrow();
    let entry = &body.basic_blocks[mir::START_BLOCK];
    // A single, non-panicking write. The reference field has no drop
    // glue, so no further action can occur on the unwind edge.
    if !matches!(entry.terminator().kind, TerminatorKind::Return) {
        return None;
    }
    let mut pointer = None;
    let mut write = None;
    for statement in &entry.statements {
        let assignment = match &statement.kind {
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {
                continue
            }
            StatementKind::Assign(pair) => pair,
            _ => return None,
        };
        let (dest, value) = assignment.as_ref();
        match value {
            Rvalue::Use(Operand::Copy(place), _)
                if pointer.is_none()
                    && place.local.index() == 1
                    && matches!(place.projection.as_ref(), [Deref, Field(i, _)] if i.index()==0) =>
            {
                pointer = Some(dest.as_local()?);
            }
            Rvalue::Use(Operand::Constant(c), _)
                if Some(dest.local) == pointer
                    && write.is_none()
                    && matches!(dest.projection.as_ref(), [Deref])
                    && c.const_.ty() == tcx.types.bool =>
            {
                let bits = c
                    .const_
                    .try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized())?;
                write = Some((bits != 0, statement.source_info.span));
            }
            Rvalue::Use(Operand::Constant(c), _)
                if dest.as_local() == Some(mir::RETURN_PLACE) && c.const_.ty().is_unit() => {}
            _ => return None,
        }
    }
    let (value, write) = write?;
    Some(Guard {
        loan,
        definition,
        value,
        write,
        transfers: vec![span],
    })
}

pub(super) fn assignment<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    dest: Place<'tcx>,
    value: &Rvalue<'tcx>,
    env: &mut HashMap<Local, SymVal>,
    span: Span,
) -> Result<bool, String> {
    if !dest.projection.is_empty() || dest.local.index() <= body.arg_count {
        return Ok(false);
    }
    if matches!(
        env.get(&dest.local),
        Some(SymVal::Guard(_) | SymVal::Loan(_))
    ) {
        return Err("overwriting a live guard or loan".into());
    }
    let next = match value {
        Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, place)
            if matches!(place.projection.as_ref(), [Deref])
                && matches!(env.get(&place.local), Some(SymVal::Mutable { .. }))
                && place.ty(body, tcx).ty == tcx.types.bool =>
        {
            SymVal::Loan(place.local)
        }
        Rvalue::Aggregate(kind, args)
            if matches!(**kind, mir::AggregateKind::Adt(..)) && args.len() == 1 =>
        {
            let Some(Operand::Move(input)) = args.iter().next() else {
                return Ok(false);
            };
            let Some(local) = input.as_local() else {
                return Ok(false);
            };
            let Some(SymVal::Loan(loan)) = env.get(&local) else {
                return Ok(false);
            };
            let guard = destructor(tcx, body.local_decls[dest.local].ty, *loan, span)
                .ok_or("guard destructor requires a checked cleanup model")?;
            env.remove(&local);
            SymVal::Guard(guard)
        }
        Rvalue::Use(Operand::Move(input), _)
            if input.projection.is_empty()
                && matches!(env.get(&input.local), Some(SymVal::Guard(_))) =>
        {
            let Some(SymVal::Guard(mut guard)) = env.remove(&input.local) else {
                unreachable!()
            };
            guard.transfers.push(span);
            SymVal::Guard(guard)
        }
        _ => return Ok(false),
    };
    env.insert(dest.local, next);
    Ok(true)
}

pub(super) fn destroy(
    tcx: TyCtxt<'_>,
    env: &mut HashMap<Local, SymVal>,
    local: Local,
    span: Span,
    explicit: bool,
) -> Result<Json, String> {
    let Some(SymVal::Guard(guard)) = env.remove(&local) else {
        return Err("destruction requires the current guard owner".into());
    };
    let Some(SymVal::Mutable { parameter, value }) = env.get_mut(&guard.loan) else {
        return Err("guard lost its exclusive loan".into());
    };
    *value = Json::obj(vec![
        ("id", Json::Str(String::new())),
        ("op", Json::Str("literal".into())),
        ("source", span_to_json(tcx, guard.write)),
        ("type", ty_to_json(tcx, tcx.types.bool)),
        ("value", Json::Bool(guard.value)),
    ]);
    let def = guard.definition.to_def_id();
    let body_span = tcx.hir_span_with_body(tcx.local_def_id_to_hir_id(guard.definition));
    let snippet = tcx
        .sess
        .source_map()
        .span_to_snippet(body_span)
        .map_err(|_| "missing destructor source")?;
    Ok(Json::obj(vec![
        (
            "definition",
            Json::Str(format!("{}", tcx.def_path_hash(def).0)),
        ),
        ("destructor", Json::Str(tcx.def_path_str(def))),
        ("source_text", Json::Str(snippet)),
        ("parameter", Json::Str(parameter.clone())),
        ("value", Json::Bool(guard.value)),
        ("explicit", Json::Bool(explicit)),
        ("write", span_to_json(tcx, guard.write)),
        ("drop", span_to_json(tcx, span)),
        (
            "transfers",
            Json::Arr(
                guard
                    .transfers
                    .into_iter()
                    .map(|s| span_to_json(tcx, s))
                    .collect(),
            ),
        ),
    ]))
}
