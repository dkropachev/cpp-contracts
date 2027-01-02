//! Preserve per-site unwind edges before the dependency graph combines uses.
//! Drop shims come from the monomorphized instance, never the generic callee.

use super::*;
use mir::ProjectionElem::{Deref, Field};
use std::sync::LazyLock;

static OBSERVERS: LazyLock<Option<String>> =
    LazyLock::new(|| env::var("CPP_CONTRACTS_RUST_CLEANUP").ok());

pub(super) fn enabled() -> bool {
    OBSERVERS.is_some()
}

pub(super) fn observes(name: &str) -> bool {
    OBSERVERS
        .as_ref()
        .is_some_and(|s| s.lines().any(|n| n == name))
}

fn index(i: usize) -> Json {
    Json::Uint(i as u128)
}

pub(super) fn block(bb: BasicBlock) -> Json {
    index(bb.index())
}

pub(super) fn unwind(action: mir::UnwindAction) -> Json {
    match action {
        mir::UnwindAction::Cleanup(bb) => block(bb),
        mir::UnwindAction::Continue => Json::Str("resume".into()),
        mir::UnwindAction::Terminate(_) => Json::Str("abort".into()),
        mir::UnwindAction::Unreachable => Json::Str("unreachable".into()),
    }
}

fn graph<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, glue: bool) -> Json {
    let mut blocks = vec![];
    for bb in body.basic_blocks.iter() {
        let term = bb.terminator();
        let mut row = vec![("cleanup", Json::Bool(bb.is_cleanup))];
        let kind = match &term.kind {
            TerminatorKind::Drop {
                place,
                target,
                unwind: u,
                ..
            } => {
                row.push(("normal", block(*target)));
                row.push(("unwind", unwind(*u)));
                row.push(("place", Json::Str(format!("{place:?}"))));
                if glue {
                    if let [Deref, Field(field, _)] = place.projection.as_ref() {
                        if place.local.index() == 1 {
                            row.push(("field", index(field.index())));
                        }
                    }
                } else {
                    row.push(("type", Json::Str(place.ty(body, tcx).ty.to_string())));
                }
                "drop"
            }
            TerminatorKind::Assert {
                target,
                unwind: u,
                msg,
                ..
            } => {
                row.push(("normal", block(*target)));
                row.push(("unwind", unwind(*u)));
                row.push(("message", Json::Str(format!("{msg:?}"))));
                "assert"
            }
            TerminatorKind::Call {
                target, unwind: u, ..
            } => {
                row.push(("normal", target.map_or(Json::Null, block)));
                row.push(("unwind", unwind(*u)));
                "call"
            }
            TerminatorKind::SwitchInt { .. } => "switch",
            TerminatorKind::Goto { .. } => "goto",
            TerminatorKind::Return => "return",
            TerminatorKind::UnwindResume => "resume",
            TerminatorKind::UnwindTerminate(_) => "abort",
            TerminatorKind::Unreachable => "unreachable",
            _ => "other",
        };
        row.push(("kind", Json::Str(kind.into())));
        row.push((
            "successors",
            Json::Arr(term.successors().map(block).collect()),
        ));
        blocks.push(Json::obj(row));
    }
    Json::Arr(blocks)
}

pub(super) fn source<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Json {
    if body.basic_blocks.iter().any(|bb| {
        matches!(
            &bb.terminator().kind,
            TerminatorKind::Assert { .. }
                | TerminatorKind::Drop { .. }
                | TerminatorKind::Call { target: None, .. }
        )
    }) {
        graph(tcx, body, false)
    } else {
        Json::Null
    }
}

// A direct field obligation is valid only for a plain, unmodified struct
// with no user Drop. Keep all other shapes visible as open obligations.
fn fields<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let TyKind::Adt(adt, args) = ty.kind() else {
        return None;
    };
    if !adt.is_struct()
        || adt.destructor(tcx).is_some()
        || body.arg_count != 1
        || body.basic_blocks.iter().any(|bb| !bb.statements.is_empty())
    {
        return None;
    }
    let env = ty::TypingEnv::fully_monomorphized();
    let mut fields = Vec::new();
    for (i, field) in adt.non_enum_variant().fields.iter_enumerated() {
        let field_ty = tcx
            .try_normalize_erasing_regions(env, field.ty(tcx, args))
            .ok()?;
        if field_ty.needs_drop(tcx, env) {
            fields.push(index(i.index()));
        }
    }
    Some(Json::Arr(fields))
}

pub(super) fn glue<'tcx>(tcx: TyCtxt<'tcx>, item: rustc_middle::mono::MonoItem<'tcx>) -> Json {
    if !enabled() {
        return Json::Null;
    }
    let rustc_middle::mono::MonoItem::Fn(instance) = item else {
        return Json::Null;
    };
    let ty::InstanceKind::Shim(ty::ShimKind::DropGlue(_, ty)) = instance.def else {
        return Json::Null;
    };
    let body = tcx.instance_mir(instance.def);
    Json::obj(vec![
        (
            "required",
            ty.and_then(|ty| fields(tcx, ty, body))
                .unwrap_or(Json::Null),
        ),
        ("blocks", graph(tcx, body, true)),
    ])
}
