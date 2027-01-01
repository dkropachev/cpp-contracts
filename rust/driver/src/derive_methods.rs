//! Bind an ADT's explicit contracts to its generated standard trait methods.
//! The derive macro spelling and the printed path play no part in selection.
use super::*;
use rustc_hir::def::DefKind;
use rustc_span::{def_id::DefId, ExpnKind, MacroKind, Symbol};

fn required_method(tcx: TyCtxt<'_>, selector: &str) -> Option<DefId> {
    let tr = match selector {
        "From" => tcx.get_diagnostic_item(Symbol::intern("From"))?,
        "Clone" => tcx.lang_items().clone_trait()?,
        "PartialEq" => tcx.lang_items().eq_trait()?,
        "Default" => tcx.get_diagnostic_item(Symbol::intern("Default"))?,
        _ => return None,
    };
    let mut required = tcx
        .associated_items(tr)
        .in_definition_order()
        .filter(|item| item.is_fn() && !tcx.defaultness(item.def_id).has_value());
    let method = required.next()?.def_id;
    required.next().is_none().then_some(method)
}

#[allow(deprecated)]
pub(crate) fn collect(tcx: TyCtxt<'_>) -> HashMap<LocalDefId, String> {
    let mut requested = HashMap::new();
    for adt in tcx.iter_local_def_id() {
        if !matches!(
            tcx.def_kind(adt),
            DefKind::Struct | DefKind::Enum | DefKind::Union
        ) {
            continue;
        }
        for attr in tcx.get_all_attrs(adt) {
            let Some(doc) = attr.doc_str() else { continue };
            let Some(rest) = doc.as_str().strip_prefix("cpp-contracts-derive-method:v1:") else {
                continue;
            };
            let Some((selector, contract)) = rest.split_once(':') else {
                tcx.dcx()
                    .span_fatal(tcx.def_span(adt), "malformed derived method contract")
            };
            // Several derived From implementations can share one enum.
            // Resolve the requested variant's payload type before inspecting
            // any method body. A wrong constructor must fail the proof.
            let (selector, input) = if let Some(variant) = selector.strip_prefix("From.") {
                let ty = tcx.type_of(adt).instantiate_identity().skip_norm_wip();
                let TyKind::Adt(def, args) = ty.kind() else {
                    unreachable!()
                };
                let field = def
                    .variants()
                    .iter()
                    .find(|v| def.is_enum() && v.name.as_str() == variant && v.fields.len() == 1)
                    .and_then(|v| v.fields.iter().next())
                    .unwrap_or_else(|| {
                        tcx.dcx()
                            .span_fatal(tcx.def_span(adt), "expected a one-field variant for From")
                    });
                ("From", Some(field.ty(tcx, args).skip_norm_wip()))
            } else {
                (selector, None)
            };
            let Some(method) = required_method(tcx, selector) else {
                tcx.dcx()
                    .span_fatal(tcx.def_span(adt), "unresolved required trait method")
            };
            if (selector == "From" && input.is_none())
                || !contract.starts_with("cpp-contracts:v1:")
                || requested
                    .insert((adt.to_def_id(), method, input), contract.to_owned())
                    .is_some()
            {
                tcx.dcx().span_fatal(
                    tcx.def_span(adt),
                    "duplicate or invalid derived method contract",
                )
            }
        }
    }
    let mut result = HashMap::new();
    if requested.is_empty() {
        return result;
    }
    for local in tcx.hir_body_owners() {
        let id = local.to_def_id();
        if !matches!(tcx.def_kind(id), DefKind::AssocFn)
            || !matches!(
                tcx.def_span(id).ctxt().outer_expn_data().kind,
                ExpnKind::Macro(MacroKind::Derive, _)
            )
        {
            continue;
        }
        let Some(method) = tcx.associated_item(id).trait_item_def_id() else {
            continue;
        };
        let parent = tcx.parent(id);
        if !matches!(tcx.def_kind(parent), DefKind::Impl { .. }) {
            continue;
        }
        let ty = tcx.type_of(parent).instantiate_identity().skip_norm_wip();
        let TyKind::Adt(adt, _) = ty.kind() else {
            continue;
        };
        let input = if Some(method) == required_method(tcx, "From") {
            let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
            let [arg] = sig.inputs() else { continue };
            Some(*arg)
        } else {
            None
        };
        if let Some(contract) = requested.remove(&(adt.did(), method, input)) {
            result.insert(local, contract);
        }
    }
    if let Some(((adt, _, _), _)) = requested.into_iter().next() {
        tcx.dcx().span_fatal(
            tcx.def_span(adt),
            "contract has no matching compiler-derived method",
        )
    }
    result
}
