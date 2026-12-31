//! Same-session transfer observations. No source verdict is assigned here.
//! Keep the declaration independent from the MIR aggregate and its operands.
use super::*;
use rustc_hir::def::{CtorKind, DefKind};
use rustc_middle::ty::Unnormalized;

fn text(value: impl ToString) -> Json {
    Json::Str(value.to_string())
}

fn constructor<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let ctor = body.source.def_id();
    let sig = tcx
        .fn_sig(ctor)
        .instantiate_identity()
        .skip_norm_wip()
        .no_bound_vars()?;
    let env = ty::TypingEnv::post_analysis(tcx, ctor);
    let sig = tcx
        .try_normalize_erasing_regions(env, Unnormalized::new_wip(sig))
        .ok()?;
    let TyKind::Adt(def, args) = sig.output().kind() else {
        return None;
    };
    let expected = def.variant_index_with_ctor_id(ctor);
    let variant = def.variant(expected);
    if body.arg_count != sig.inputs().len()
        || body.local_decls.len() != body.arg_count + 1
        || body.return_ty() != sig.output()
        || variant.fields.len() != body.arg_count
    {
        return None;
    }
    for ((local, arg), field) in body.args_iter().zip(sig.inputs()).zip(&variant.fields) {
        let field_ty = tcx
            .try_normalize_erasing_regions(env, field.ty(tcx, args))
            .ok()?;
        if body.local_decls[local].ty != *arg || *arg != field_ty {
            return None;
        }
    }
    let [block] = &body.basic_blocks.raw[..] else {
        return None;
    };
    let [stmt] = &block.statements[..] else {
        return None;
    };
    let StatementKind::Assign(assignment) = &stmt.kind else {
        return None;
    };
    let (dest, Rvalue::Aggregate(kind, operands)) = assignment.as_ref() else {
        return None;
    };
    let mir::AggregateKind::Adt(actual, index, actual_args, None, None) = **kind else {
        return None;
    };
    if block.is_cleanup
        || !matches!(block.terminator().kind, TerminatorKind::Return)
        || *dest != Place::return_place()
        || actual != def.did()
        || actual_args != *args
    {
        return None;
    }
    let moves = operands
        .iter()
        .map(|op| {
            let Operand::Move(place) = op else {
                return None;
            };
            Some(Json::Uint(place.as_local()?.index() as u128))
        })
        .collect::<Option<Vec<_>>>()?;
    let describe = |idx| {
        Json::obj(vec![
            ("name", text(def.variant(idx).name)),
            ("index", Json::Uint(idx.index() as u128)),
            ("id", text(coverage::id(tcx, def.variant(idx).def_id))),
            (
                "tag",
                if def.is_enum() {
                    Json::Uint(def.discriminant_for_variant(tcx, idx).val)
                } else {
                    Json::Null
                },
            ),
        ])
    };
    Some(Json::obj(vec![
        ("owner", text(coverage::name(tcx, def.did()))),
        ("owner_id", text(coverage::id(tcx, def.did()))),
        ("return_type", text(sig.output())),
        ("fields", Json::Arr(sig.inputs().iter().map(text).collect())),
        ("declared", describe(expected)),
        ("aggregate", describe(index)),
        ("moves", Json::Arr(moves)),
        ("exit", text("return")),
    ]))
}

// Keep the declared field types and indices separate from MIR downcasts.
fn variants<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Json> {
    let TyKind::Adt(adt, args) = ty.kind() else {
        return None;
    };
    if !adt.is_enum() {
        return None;
    }
    Some(Json::Arr(
        adt.variants()
            .iter_enumerated()
            .map(|(idx, v)| {
                Json::obj(vec![
                    ("name", text(v.name)),
                    (
                        "tag",
                        Json::Uint(adt.discriminant_for_variant(tcx, idx).val),
                    ),
                    (
                        "fields",
                        Json::Arr(
                            v.fields
                                .iter()
                                .map(|f| {
                                    Json::obj(vec![
                                        ("name", text(f.name)),
                                        ("type", text(f.ty(tcx, args).skip_norm_wip())),
                                    ])
                                })
                                .collect(),
                        ),
                    ),
                ])
            })
            .collect(),
    ))
}

// Preserve every block, local type and downcast. The consumer must still
// reject cycles, unmodelled statements and unmatched exit shapes.
fn transfer<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    if body.basic_blocks.iter().any(|b| {
        b.is_cleanup
            || !matches!(
                b.terminator().kind,
                TerminatorKind::SwitchInt { .. }
                    | TerminatorKind::Return
                    | TerminatorKind::Unreachable
                    | TerminatorKind::Goto { .. }
            )
    }) {
        return None;
    }
    let mut fields = vec![];
    if body.arg_count == 1 {
        let input = body.local_decls[Local::arg(0)].ty;
        let shared = matches!(input.kind(), TyKind::Ref(_, _, m) if !m.is_mut());
        let inner = if shared { input.peel_refs() } else { input };
        let TyKind::Adt(adt, _) = inner.kind() else {
            return None;
        };
        if !adt.is_enum()
            || !matches!(
                body.basic_blocks[mir::START_BLOCK].terminator().kind,
                TerminatorKind::SwitchInt { .. }
            )
        {
            return None;
        }
        fields.extend([
            ("shared", Json::Bool(shared)),
            ("input", text(coverage::name(tcx, adt.did()))),
            ("variants", variants(tcx, inner)?),
        ]);
    } else if body.arg_count != 0 {
        return None;
    }
    if let TyKind::Adt(def, args) = body.return_ty().kind() {
        if tcx.is_diagnostic_item(rustc_span::sym::Option, def.did()) {
            fields.push(("some", text(args.type_at(0))));
        } else if tcx.is_diagnostic_item(rustc_span::sym::Result, def.did()) {
            fields.extend([
                ("ok", text(args.type_at(0))),
                ("error", text(args.type_at(1))),
                ("success_variants", variants(tcx, args.type_at(0))?),
            ]);
        } else if body.arg_count == 0 && def.is_enum() {
            fields.push(("variants", variants(tcx, body.return_ty())?));
        }
    }
    fields.push(("graph", effects::exits(tcx, body)?));
    Some(Json::obj(fields))
}

pub(super) fn observe(tcx: TyCtxt<'_>, local: LocalDefId, stage: &str) -> Option<Json> {
    let def = local.to_def_id();
    let body = match (tcx.def_kind(def), stage) {
        (DefKind::Const { .. } | DefKind::AssocConst { .. }, "trivial_const") => {
            let (value, ty) = tcx.trivial_const(def)?;
            if !matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
                return None;
            }
            let bits = value.try_to_bits_for_ty(tcx, ty::TypingEnv::fully_monomorphized(), ty)?;
            Json::obj(vec![("type", text(ty)), ("bits", Json::Uint(bits))])
        }
        (DefKind::Ctor(_, CtorKind::Fn), "mir_for_ctfe") => {
            constructor(tcx, tcx.mir_for_ctfe(def))?
        }
        (DefKind::Const { .. } | DefKind::AssocConst { .. }, "mir_for_ctfe") => {
            transfer(tcx, tcx.mir_for_ctfe(def))?
        }
        (DefKind::Fn | DefKind::AssocFn, MIR_STAGE) => {
            let mir = tcx.mir_drops_elaborated_and_const_checked(local);
            if mir.is_stolen() || mir.borrow().arg_count != 1 {
                return None;
            }
            transfer(tcx, &mir.borrow())?
        }
        _ => return None,
    };
    Some(Json::obj(vec![
        ("id", text(coverage::id(tcx, def))),
        ("body", body),
    ]))
}
