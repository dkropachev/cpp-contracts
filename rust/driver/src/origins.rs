//! Preserve macro and public binding identities before rustc drops the HIR.
use super::*;
use rustc_span::def_id::DefId;

pub(super) fn crate_hash(tcx: TyCtxt<'_>, def: DefId) -> Json {
    Json::Str(tcx.crate_hash(def.krate).to_string())
}

// Executables checked without metadata may have no HIR hashes. rustc
// cannot compute a crate hash in that mode. Their local calls can only
// resolve within this extraction, never through a library provider.
pub(super) fn safety_provider(tcx: TyCtxt<'_>, def: DefId) -> String {
    if def.is_local() && !tcx.needs_hir_hash() {
        format!("local:{:016x}", tcx.stable_crate_id(def.krate).as_u64())
    } else {
        tcx.crate_hash(def.krate).to_string()
    }
}

// macro_backtrace is for diagnostics and suppresses recursive invocations.
// Keep the complete call-site chain, including coincident source spans.
pub(super) fn expansion(tcx: TyCtxt<'_>, mut span: Span) -> Vec<Json> {
    let mut chain = Vec::new();
    while !span.ctxt().is_root() {
        let site = span.ctxt().outer_expn();
        let frame = site.expn_data();
        chain.push(Json::obj(vec![
            ("site", Json::Str(format!("{:?}", site.expn_hash()))),
            ("kind", Json::Str(format!("{:?}", frame.kind))),
            ("call", span_to_json(tcx, frame.call_site)),
            (
                "macro",
                frame
                    .macro_def_id
                    .map_or(Json::Null, |def| Json::Str(coverage::id(tcx, def))),
            ),
            (
                "provider_hash",
                frame
                    .macro_def_id
                    .map_or(Json::Null, |def| crate_hash(tcx, def)),
            ),
        ]));
        span = frame.call_site;
    }
    chain
}

pub(super) fn owner(tcx: TyCtxt<'_>, local: LocalDefId) -> Json {
    let owner = tcx.local_def_id_to_hir_id(local).owner;
    let hash = tcx.hir_owner_nodes(owner).opt_hash;
    Json::obj(vec![
        ("id", Json::Str(coverage::id(tcx, owner.to_def_id()))),
        ("hir", hash.map_or(Json::Null, |h| Json::Str(h.to_string()))),
    ])
}

// Observe a fieldless variant directly from a single returning MIR block.
// Keep the declaration separate so a changed selected variant is observable.
fn variant(tcx: TyCtxt<'_>, local: LocalDefId) -> Option<Json> {
    let mir = tcx.mir_drops_elaborated_and_const_checked(local);
    if mir.is_stolen() {
        return None;
    }
    let body = mir.borrow();
    let TyKind::Adt(adt, args) = body.return_ty().kind() else {
        return None;
    };
    if !adt.is_enum() || body.arg_count != 0 || body.local_decls.len() != 1 {
        return None;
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
    if actual != adt.did()
        || actual_args != *args
        || !operands.is_empty()
        || !adt.variant(index).fields.is_empty()
        || *dest != Place::return_place()
        || block.is_cleanup
        || !matches!(block.terminator().kind, TerminatorKind::Return)
    {
        return None;
    }
    Some(Json::obj(vec![
        ("enum", Json::Str(coverage::name(tcx, actual))),
        (
            "selected",
            Json::Str(coverage::id(tcx, adt.variant(index).def_id)),
        ),
        (
            "variants",
            Json::Obj(
                adt.variants()
                    .iter()
                    .map(|v| (v.name.to_string(), Json::Str(coverage::id(tcx, v.def_id))))
                    .collect(),
            ),
        ),
    ]))
}

pub(super) fn method(tcx: TyCtxt<'_>, local: LocalDefId) -> Option<Json> {
    let sig = tcx
        .fn_sig(local)
        .instantiate_identity()
        .skip_norm_wip()
        .skip_binder();
    if sig.inputs().is_empty() {
        return variant(tcx, local);
    }
    let [receiver] = sig.inputs() else {
        return None;
    };
    let TyKind::Ref(_, target, rustc_ast::Mutability::Not) = receiver.kind() else {
        return None;
    };
    if sig.output() != tcx.types.bool {
        return None;
    }
    let arity = match target.kind() {
        TyKind::Tuple(fields) => fields.len() as u128,
        TyKind::Array(_, length) => length.try_to_target_usize(tcx)? as u128,
        _ => return None,
    };
    Some(Json::obj(vec![
        ("arity", Json::Uint(arity)),
        ("source", preservation::capture(tcx, local)?),
    ]))
}
