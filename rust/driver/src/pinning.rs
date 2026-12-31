//! Recognize the pinned sysroot's safe `pin!` expansion. The helper remains
//! a delegated dependency. This rule never verifies an unsafe user block.
use super::*;
use rustc_hir::{def::Res, Block, BlockCheckMode, ExprKind, QPath, UnsafeSource};
use rustc_span::def_id::DefId;

#[derive(Default)]
struct Sites {
    calls: Vec<(Span, DefId)>,
    other: bool,
}

impl<'tcx> Visitor<'tcx> for Sites {
    fn visit_block(&mut self, block: &'tcx Block<'tcx>) {
        if matches!(
            block.rules,
            BlockCheckMode::UnsafeBlock(UnsafeSource::UserProvided)
        ) {
            if let Some(helper) = single_call(block) {
                self.calls.push((block.span, helper));
            } else {
                self.other = true;
            }
        }
        intravisit::walk_block(self, block);
    }
}

fn single_call(block: &Block<'_>) -> Option<DefId> {
    let ExprKind::Call(func, [arg]) = block.expr?.kind else {
        return None;
    };
    let ExprKind::Path(QPath::Resolved(None, path)) = func.kind else {
        return None;
    };
    let Res::Def(rustc_hir::def::DefKind::Fn, id) = path.res else {
        return None;
    };
    let ExprKind::AddrOf(_, _, value) = arg.kind else {
        return None;
    };
    let ExprKind::Path(QPath::Resolved(None, binding)) = value.kind else {
        return None;
    };
    (block.stmts.is_empty() && matches!(binding.res, Res::Local(_))).then_some(id)
}

/// Return evidence only if every user-provided HIR unsafe block maps to
/// a different, reachable MIR helper call in that exact compiler expansion.
pub(super) fn checked_calls<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    body: &Body<'tcx>,
    reachable: &HashSet<BasicBlock>,
) -> BTreeMap<BasicBlock, Json> {
    let mut sites = Sites::default();
    sites.visit_body(tcx.hir_body_owned_by(owner));
    let mut evidence = BTreeMap::new();
    if sites.other || sites.calls.is_empty() {
        return evidence;
    }
    for (span, helper) in sites.calls {
        let site = span.ctxt().outer_expn();
        let Some(provider) = site.expn_data().macro_def_id else {
            return BTreeMap::new();
        };
        if provider.is_local()
            || !tcx.is_diagnostic_item(rustc_span::Symbol::intern("pin_macro"), provider)
            || helper.krate != provider.krate
            || !tcx
                .opt_item_name(helper)
                .is_some_and(|name| name.as_str() == "pin_new_unchecked_in_helper")
        {
            return BTreeMap::new();
        }
        let mut calls = body.basic_blocks.iter_enumerated().filter(|(bb, data)| {
            let term = data.terminator();
            let TerminatorKind::Call { func, args, .. } = &term.kind else { return false };
            if !reachable.contains(bb) || args.len() != 1 || term.source_info.span.ctxt().outer_expn() != site {
                return false;
            }
            let TyKind::Ref(_, ty, mutability) = args[0].node.ty(body, tcx).kind() else { return false };
            matches!(func.ty(body, tcx).kind(), TyKind::FnDef(id, _) if *id == helper)
                && mutability.is_mut()
                && matches!(ty.kind(), TyKind::Adt(def, _) if tcx.is_diagnostic_item(rustc_span::sym::PinMacroHelper, def.did()))
        });
        let Some((bb, _)) = calls.next() else {
            return BTreeMap::new();
        };
        if calls.next().is_some() || evidence.contains_key(&bb) {
            return BTreeMap::new();
        }
        evidence.insert(
            bb,
            Json::obj(vec![
                ("block", Json::Uint(bb.index() as u128)),
                ("helper", Json::Str(coverage::id(tcx, helper))),
                ("expansion", Json::Arr(origins::expansion(tcx, span))),
            ]),
        );
    }
    evidence
}
