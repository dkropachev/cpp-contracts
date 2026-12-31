//! Joint library builds also observe definitions without a function body.
//! Keep input hashes, compiler identities and observations together. This
//! collection is evidence for later checks and grants no proof status.
use super::*;
use rustc_hir::def::{CtorKind, DefKind};

fn item(tcx: TyCtxt<'_>, local: LocalDefId) -> Option<Json> {
    let id = local.to_def_id();
    let kind = tcx.def_kind(local);
    let body = tcx.mir_keys(()).contains(&local);
    let mut details = Vec::new();
    let (stage, observation) = match kind {
        DefKind::Ctor(_, CtorKind::Fn) if body => {
            let mir = tcx.mir_for_ctfe(id);
            details.push((
                "mir_sha256",
                Json::Str(safety_analysis::compute_mir_sha256(tcx, mir)),
            ));
            details.push((
                "transfer",
                structured::observe(tcx, local, "mir_for_ctfe").unwrap_or(Json::Null),
            ));
            ("mir_for_ctfe", "constructor")
        }
        DefKind::Ctor(_, CtorKind::Const) if !body => {
            let parent = tcx.parent(id);
            details.push(("owner_hash", Json::Str(coverage::id(tcx, parent))));
            ("declaration", "unit-constructor")
        }
        DefKind::Static {
            mutability, safety, ..
        } if body && !mutability.is_mut() && safety == rustc_hir::Safety::Safe => {
            let mir = tcx.mir_for_ctfe(id);
            details.push((
                "mir_sha256",
                Json::Str(safety_analysis::compute_mir_sha256(tcx, mir)),
            ));
            details.push((
                "evaluated",
                Json::Bool(tcx.eval_static_initializer(id).is_ok()),
            ));
            ("mir_for_ctfe", "immutable-static")
        }
        DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::AnonConst if body => {
            if tcx.is_trivial_const(local) {
                let (value, ty) = tcx.trivial_const(id)?;
                details.push(("value", Json::Str(format!("{value:?}"))));
                details.push(("type", Json::Str(ty.to_string())));
                ("trivial_const", "literal")
            } else {
                let mir = tcx.mir_for_ctfe(id);
                details.push((
                    "mir_sha256",
                    Json::Str(safety_analysis::compute_mir_sha256(tcx, mir)),
                ));
                details.push(("evaluated", Json::Bool(tcx.const_eval_poly(id).is_ok())));
                ("mir_for_ctfe", "constant")
            }
        }
        _ => return None,
    };
    Some(Json::obj(vec![
        ("def_hash", Json::Str(coverage::id(tcx, id))),
        ("qualified_name", Json::Str(coverage::name(tcx, id))),
        ("source", span_to_json(tcx, tcx.def_span(id))),
        ("kind", Json::Str(format!("{kind:?}"))),
        ("stage", Json::Str(stage.into())),
        ("observation", Json::Str(observation.into())),
        ("details", Json::obj(details)),
    ]))
}

pub(super) fn collect(tcx: TyCtxt<'_>) -> Json {
    Json::Arr(
        tcx.iter_local_def_id()
            .filter_map(|local| item(tcx, local))
            .collect(),
    )
}
