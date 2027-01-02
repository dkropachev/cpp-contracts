//! Preserve individual MIR uses, including addresses taken without a call.
//! Paths here identify rustc's actual imports. Cargo joins them to artifacts
//! and replaces paths with content hashes before publishing the inventory.
use super::*;
use crate::coverage::{id, name};
use rustc_hir::def::DefKind;
use rustc_middle::mono::MonoItem;
use rustc_span::def_id::{CrateNum, DefId};
use std::path::Path;

fn provider(tcx: TyCtxt<'_>, krate: CrateNum) -> String {
    format!("{:016x}", tcx.stable_crate_id(krate).as_u64())
}

pub(super) fn providers(tcx: TyCtxt<'_>) -> Json {
    Json::Obj(
        tcx.crates(())
            .iter()
            .map(|&krate| {
                let paths = tcx
                    .used_crate_source(krate)
                    .paths()
                    .map(|path| Json::Str(path.to_str().unwrap().to_owned()))
                    .collect();
                (
                    provider(tcx, krate),
                    Json::obj(vec![
                        ("crate", Json::Str(tcx.crate_name(krate).to_string())),
                        ("crate_hash", Json::Str(tcx.crate_hash(krate).to_string())),
                        ("paths", Json::Arr(paths)),
                    ]),
                )
            })
            .collect(),
    )
}

fn site_identity(tcx: TyCtxt<'_>, target: &Path, def: DefId) -> Json {
    let mut files = Vec::new();
    // Local overrides have no imported artifact. Never substitute a similarly
    // named file when rustc loaded an external provider outside this build.
    if !def.is_local() && target.is_absolute() {
        let root = target.canonicalize().ok();
        for path in tcx.used_crate_source(def.krate).paths() {
            let (Some(root), Ok(actual)) = (&root, path.canonicalize()) else {
                continue;
            };
            let Some(file) = path.strip_prefix(target).ok().and_then(Path::to_str) else {
                continue;
            };
            if actual == root.join(file) {
                files.push(file.to_owned());
            }
        }
        files.sort();
        files.dedup();
    }
    Json::obj(vec![
        ("definition", Json::Str(id(tcx, def))),
        ("provider", Json::Str(origins::safety_provider(tcx, def))),
        ("crate", Json::Str(tcx.crate_name(def.krate).to_string())),
        (
            "files",
            Json::Arr(files.into_iter().map(Json::Str).collect()),
        ),
    ])
}

/// A virtual call identifies the trait method, not an implementation.
pub(super) fn undeclared_site(
    tcx: TyCtxt<'_>,
    target: &Path,
    owner: LocalDefId,
    block: BasicBlock,
    diagnostic: &str,
    callee: DefId,
    instance: Option<ty::Instance<'_>>,
) -> Json {
    let declared = site_identity(tcx, target, callee);
    let (dispatch, resolved) = match instance.map(|i| i.def) {
        Some(ty::InstanceKind::Item(def)) => {
            let implementation = if def == callee {
                declared.clone()
            } else {
                site_identity(tcx, target, def)
            };
            ("direct", implementation)
        }
        Some(ty::InstanceKind::Virtual(..)) => ("virtual", Json::Null),
        Some(ty::InstanceKind::Shim(_)) => ("shim", Json::Null),
        _ => ("open", Json::Null),
    };
    Json::obj(vec![
        ("caller", Json::Str(id(tcx, owner.to_def_id()))),
        ("block", cleanup::block(block)),
        ("name", Json::Str(diagnostic.into())),
        ("dispatch", Json::Str(dispatch.into())),
        ("declared", declared),
        ("resolved", resolved),
    ])
}

fn identity<'tcx>(tcx: TyCtxt<'tcx>, def: DefId, args: ty::GenericArgsRef<'tcx>) -> Json {
    let mut fields = vec![
        ("provider", Json::Str(provider(tcx, def.krate))),
        ("substitution", Json::Str(format!("{args:?}"))),
    ];
    // An emitted coroutine or closure does not have an ordinary fn_sig.
    // Keep it as an explicit unsupported specialization.
    if matches!(
        tcx.def_kind(def),
        DefKind::Fn | DefKind::AssocFn | DefKind::Ctor(..)
    ) {
        let sig = tcx.fn_sig(def).instantiate(tcx, args).skip_norm_wip();
        let ty = tcx.type_of(def).instantiate(tcx, args).skip_norm_wip();
        fields.push(("signature", Json::Str(sig.to_string())));
        fields.push(("type_id", Json::Str(format!("{:?}", tcx.type_id_hash(ty)))));
    }
    Json::obj(fields)
}

pub(super) fn emitted<'tcx>(tcx: TyCtxt<'tcx>, item: MonoItem<'tcx>, kind: &str) -> Json {
    match item {
        MonoItem::Fn(instance) if kind == "function" && !item.def_id().is_local() => {
            identity(tcx, item.def_id(), instance.args)
        }
        _ => Json::Null,
    }
}

pub(super) fn call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    term: &TerminatorKind<'tcx>,
) -> Json {
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target,
        unwind,
        ..
    } = term
    else {
        let TerminatorKind::TailCall { func, .. } = term else {
            unreachable!()
        };
        let TyKind::FnDef(def, params) = *func.ty(body, tcx).kind() else {
            unreachable!()
        };
        return Json::obj(vec![
            ("identity", identity(tcx, def, params.skip_binder())),
            ("tail", Json::Bool(true)),
            ("literal", Json::Bool(matches!(func, Operand::Constant(_)))),
        ]);
    };
    let TyKind::FnDef(def, params) = *func.ty(body, tcx).kind() else {
        unreachable!()
    };
    let inputs = args
        .iter()
        .map(|operand| {
            Json::obj(vec![
                ("type", Json::Str(operand.node.ty(body, tcx).to_string())),
                ("value", Json::Str(format!("{:?}", operand.node))),
            ])
        })
        .collect();
    Json::obj(vec![
        ("identity", identity(tcx, def, params.skip_binder())),
        ("literal", Json::Bool(matches!(func, Operand::Constant(_)))),
        ("inputs", Json::Arr(inputs)),
        (
            "result",
            Json::Str(destination.ty(body, tcx).ty.to_string()),
        ),
        ("destination", Json::Str(format!("{destination:?}"))),
        (
            "normal",
            target.map_or(Json::Null, |bb| Json::Uint(bb.as_u32() as u128)),
        ),
        ("unwind", Json::Str(format!("{unwind:?}"))),
    ])
}

pub(super) fn reference<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    number: usize,
    op: &mir::ConstOperand<'tcx>,
    loc: mir::Location,
) -> Option<Json> {
    let TyKind::FnDef(def, args) = *op.const_.ty().kind() else {
        return None;
    };
    if def.is_local() {
        return None;
    }
    // Only the callee constant itself is already counted. For example
    // f(f) contributes both a call and a separate function value.
    let block = &body.basic_blocks[loc.block];
    if let TerminatorKind::Call {
        func: Operand::Constant(c),
        ..
    }
    | TerminatorKind::TailCall {
        func: Operand::Constant(c),
        ..
    } = &block.terminator().kind
    {
        if std::ptr::eq(&**c, op) {
            return None;
        }
    }
    Some(Json::obj(vec![
        ("target", Json::Str(id(tcx, def))),
        ("name", Json::Str(name(tcx, def))),
        ("body", Json::Uint(number as u128)),
        ("block", Json::Uint(loc.block.as_u32() as u128)),
        ("statement", Json::Uint(loc.statement_index as u128)),
        ("identity", identity(tcx, def, args.skip_binder())),
    ]))
}
