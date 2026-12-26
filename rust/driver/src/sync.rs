//! Resolve synchronization operations from compiler-owned call and drop
//! types. A graph records program order, not cross-thread visibility.
use super::*;

fn adt(tcx: TyCtxt<'_>, ty: Ty<'_>, owner: &str, name: &str) -> bool {
    matches!(ty.peel_refs().kind(), TyKind::Adt(def, _) if
        tcx.crate_name(def.did().krate).as_str() == owner &&
        tcx.item_name(def.did()).as_str() == name)
}

pub(super) fn event<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
) -> Option<&'static str> {
    let data = &body.basic_blocks[bb];
    let (func, args) = match &data.terminator().kind {
        TerminatorKind::Drop { place, .. }
            if adt(tcx, place.ty(body, tcx).ty, "std", "MutexGuard") =>
        {
            return Some("mutex-drop")
        }
        TerminatorKind::Call { func, args, .. } => (func, args),
        _ => return None,
    };
    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
        return None;
    };
    let arg = &args.first()?.node;
    let receiver = arg.ty(body, tcx);
    if tcx.get_diagnostic_item(rustc_span::sym::mem_drop) == Some(id)
        && !matches!(receiver.kind(), TyKind::Ref(..))
        && adt(tcx, receiver, "std", "MutexGuard")
    {
        return Some("mutex-drop");
    }
    if tcx.trait_of_assoc(id).is_some() {
        return None;
    }
    let name = tcx.opt_item_name(id)?;
    match (tcx.crate_name(id.krate).as_str(), name.as_str()) {
        ("std", "lock") if adt(tcx, receiver, "std", "Mutex") => Some("mutex-lock"),
        ("std", "get") if adt(tcx, receiver, "std", "OnceLock") => Some("once-read"),
        ("std", "get_or_init") if adt(tcx, receiver, "std", "OnceLock") => Some("once-init"),
        ("core", "waker") if adt(tcx, receiver, "core", "Context") => Some("context-waker"),
        ("core", "wake") if adt(tcx, receiver, "core", "Waker") => Some("wake"),
        ("core", "wake_by_ref") if adt(tcx, receiver, "core", "Waker") => Some("wake-ref"),
        ("core", "fence") if tcx.def_path_str(id).ends_with("::sync::atomic::fence") => {
            // Only accept an immediate constant in this block. An unknown
            // ordering must never discharge a sequentially consistent fence.
            if let Operand::Move(p) | Operand::Copy(p) = arg {
                let mut statements = data.statements.iter().rev().filter(|s| {
                    !matches!(s.kind, StatementKind::StorageDead(_) | StatementKind::Nop)
                });
                if let Some(StatementKind::Assign(a)) = statements.next().map(|s| &s.kind) {
                    if a.0 == *p && p.projection.is_empty() {
                        if let Rvalue::Aggregate(kind, _) = &a.1 {
                            if let mir::AggregateKind::Adt(def, variant, ..) = **kind {
                                return Some(
                                    match tcx.adt_def(def).variant(variant).name.as_str() {
                                        "SeqCst" => "fence-seqcst",
                                        "AcqRel" => "fence-acqrel",
                                        "Acquire" => "fence-acquire",
                                        "Release" => "fence-release",
                                        _ => "fence-other",
                                    },
                                );
                            }
                        }
                    }
                }
            }
            Some("fence-other")
        }
        _ => None,
    }
}

pub(super) fn graph<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Json {
    if body
        .basic_blocks
        .indices()
        .any(|bb| event(tcx, body, bb).is_some())
    {
        suspension::flow(tcx, body)
    } else {
        Json::Null
    }
}

pub(super) fn is_optional_waker(tcx: TyCtxt<'_>, ty: Ty<'_>) -> bool {
    let TyKind::Adt(def, args) = ty.kind() else {
        return false;
    };
    tcx.is_diagnostic_item(rustc_span::sym::Option, def.did())
        && args
            .types()
            .next()
            .is_some_and(|t| adt(tcx, t, "core", "Waker"))
}
