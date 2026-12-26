//! A single linearization point. No other communication, control flow,
//! aliases or intervening Rust code may occur in the wrapper.
use super::*;

pub(super) fn word_type<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let TyKind::Ref(_, inner, mode) = ty.kind() else {
        return None;
    };
    let TyKind::Adt(def, args) = inner.kind() else {
        return None;
    };
    if mode.is_mut()
        || tcx.crate_name(def.did().krate).as_str() != "core"
        || !tcx
            .def_path_str(def.did())
            .ends_with("::sync::atomic::Atomic")
    {
        return None;
    }
    args.types()
        .next()
        .filter(|t| matches!(t.kind(), TyKind::Uint(_)))
}

fn local(op: &Operand<'_>) -> Result<Local, String> {
    match op {
        Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => Ok(p.local),
        _ => Err("atomic operation requires direct local arguments".into()),
    }
}

pub(super) fn lower<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    word: Ty<'tcx>,
) -> Result<(Json, Json, bool), String> {
    let entry = &body.basic_blocks[mir::START_BLOCK];
    let term = entry.terminator();
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        ..
    } = &term.kind
    else {
        return Err("expected one unconditional atomic operation".into());
    };
    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
        return Err("unresolved atomic operation".into());
    };
    let method = tcx.item_name(id);
    let operator = match method.as_str() {
        "fetch_or" => Some("|"),
        "fetch_and" => Some("&"),
        "fetch_xor" => Some("^"),
        "load" => None,
        _ => return Err(format!("unsupported atomic operation {method}")),
    };
    let arity = if operator.is_some() { 2 } else { 1 };
    if tcx.crate_name(id.krate).as_str() != "core"
        || tcx.trait_of_assoc(id).is_some()
        || body.arg_count != arity
        || args.len() != arity + 1
        || body.return_ty() != word
        || destination.as_local() != Some(mir::RETURN_PLACE)
        || (operator.is_some() && body.local_decls[Local::from_usize(2)].ty != word)
    {
        return Err("unexpected atomic method signature".into());
    }
    let exit = &body.basic_blocks[*next];
    if !matches!(exit.terminator().kind, TerminatorKind::Return)
        || !exit
            .statements
            .iter()
            .all(|s| matches!(s.kind, StatementKind::StorageDead(_) | StatementKind::Nop))
    {
        return Err("atomic result must be returned directly".into());
    }
    let receiver = local(&args[0].node)?;
    let order = local(&args[arity].node)?;
    let mask = if operator.is_some() {
        Some(local(&args[1].node)?)
    } else {
        None
    };
    let mut seen = HashSet::new();
    let mut ordering = None;
    for stmt in &entry.statements {
        let assignment = match &stmt.kind {
            StatementKind::StorageLive(_) | StatementKind::Nop => continue,
            StatementKind::Assign(a) => a,
            _ => return Err("unsupported statement before atomic operation".into()),
        };
        let (place, expr) = assignment.as_ref();
        let dest = place.local;
        if dest.index() <= arity || !place.projection.is_empty() || !seen.insert(dest) {
            return Err("unexpected mutation before atomic operation".into());
        }
        match expr {
            Rvalue::Ref(_, mir::BorrowKind::Shared, p)
                if dest == receiver
                    && p.local.index() == 1
                    && matches!(p.projection.as_ref(), [mir::ProjectionElem::Deref]) => {}
            Rvalue::Use(operand, _) if Some(dest) == mask && local(operand)?.index() == 2 => {}
            Rvalue::Aggregate(kind, fields) if dest == order && fields.is_empty() => {
                let mir::AggregateKind::Adt(enum_id, variant, ..) = **kind else {
                    return Err("expected atomic ordering".into());
                };
                if tcx.crate_name(enum_id.krate).as_str() != "core"
                    || !tcx
                        .def_path_str(enum_id)
                        .ends_with("::sync::atomic::Ordering")
                {
                    return Err("expected core atomic ordering".into());
                }
                ordering = Some(tcx.adt_def(enum_id).variant(variant).name.to_string());
            }
            _ => return Err("atomic arguments must come directly from parameters".into()),
        }
    }
    let order = ordering.ok_or("atomic ordering must be a constant variant")?;
    if !seen.contains(&receiver)
        || mask.is_some_and(|m| !seen.contains(&m))
        || (operator.is_none() && matches!(order.as_str(), "Release" | "AcqRel"))
    {
        return Err("unsupported atomic arguments or load ordering".into());
    }

    let source = span_to_json(tcx, term.source_info.span);
    let ty = ty_to_json(tcx, word);
    let parameter = |name: &str| {
        Json::obj(vec![
            ("op", Json::Str("parameter".into())),
            ("id", Json::Str(String::new())),
            ("source", source.clone()),
            ("type", ty.clone()),
            ("parameter", Json::Str(name.into())),
            (
                "requires",
                Json::Arr(vec![
                    Json::Str("object-alive".into()),
                    Json::Str("initialized".into()),
                ]),
            ),
        ])
    };
    let mut ret = vec![
        ("op", Json::Str("return".into())),
        ("id", Json::Str(String::new())),
        ("source", source.clone()),
        ("type", ty.clone()),
        ("value", parameter("p0")),
    ];
    if let Some(op) = operator {
        let after = Json::obj(vec![
            ("op", Json::Str("binary".into())),
            ("id", Json::Str(String::new())),
            ("source", source.clone()),
            ("type", ty.clone()),
            ("operator", Json::Str(op.into())),
            ("left", parameter("p0")),
            ("right", parameter("p1")),
            (
                "domain",
                Json::obj(vec![
                    ("arithmetic", Json::Str("machine".into())),
                    ("type", ty),
                    ("overflow", Json::Str("not-applicable".into())),
                ]),
            ),
            ("requires", Json::Arr(vec![])),
            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
        ]);
        ret.push(("state", Json::obj(vec![("p0", after)])));
    }
    let receipt = Json::obj(vec![
        ("operation", Json::Str(method.to_string())),
        ("ordering", Json::Str(order)),
        ("parameter", Json::Str("p0".into())),
        ("source", source),
        (
            "def_hash",
            Json::Str(format!("{}", tcx.def_path_hash(id).0)),
        ),
    ]);
    Ok((Json::obj(ret), receipt, operator.is_some()))
}
