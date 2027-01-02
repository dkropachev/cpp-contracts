//! Coverage is independent of scalar lowering. Observe both generic MIR (before
//! inlining) and the actual codegen instance graph in the same rustc session.
use super::*;
use crate::safety_analysis::{ExternContractTable, TraitContractTable};
use rustc_hir::def::DefKind;
use rustc_middle::mir::{
    visit::Visitor as MirVisitor, AggregateKind, Const, ConstOperand, Location,
};
use rustc_middle::mono::{CollectionMode, MonoItem};
use rustc_span::def_id::DefId;
use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::sync::{LazyLock, Mutex};

type Uses = BTreeMap<(&'static str, String, String), Option<DefId>>;
static SNAPSHOTS: LazyLock<Mutex<HashMap<LocalDefId, (Uses, boundaries::Sites)>>> =
    LazyLock::new(Default::default);

// Some queries consume MIR before after_analysis (e.g. synthetic closures).
// Record edges at the provider boundary without stealing or rewriting the body.
pub(super) fn snapshot<'tcx>(tcx: TyCtxt<'tcx>, local: LocalDefId, body: &Body<'tcx>) {
    let mut edges = Edges {
        tcx,
        uses: Uses::new(),
        sites: boundaries::Sites::default(),
    };
    edges.scan(body);
    SNAPSHOTS
        .lock()
        .unwrap()
        .insert(local, (edges.uses, edges.sites));
}

pub(super) fn id(tcx: TyCtxt<'_>, def: DefId) -> String {
    tcx.def_path_hash(def).0.to_string()
}

pub(super) fn name(tcx: TyCtxt<'_>, def: DefId) -> String {
    let path = tcx.def_path_str(def);
    if def.is_local() {
        format!("{}::{path}", tcx.crate_name(def.krate))
    } else {
        path
    }
}

struct Edges<'tcx> {
    tcx: TyCtxt<'tcx>,
    uses: Uses,
    sites: boundaries::Sites,
}

impl<'tcx> Edges<'tcx> {
    fn add(&mut self, kind: &'static str, def: DefId) {
        self.uses
            .insert((kind, id(self.tcx, def), name(self.tcx, def)), Some(def));
    }

    fn boundary(&mut self, kind: &'static str, detail: String) {
        self.uses.insert((kind, String::new(), detail), None);
    }

    fn scan(&mut self, body: &Body<'tcx>) {
        let tcx = self.tcx;
        self.sites.scan(tcx, body);
        for block in body.basic_blocks.iter() {
            match &block.terminator().kind {
                TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => {
                    let ty = func.ty(body, tcx);
                    if let TyKind::FnDef(def, args) = ty.kind() {
                        self.add("call", *def);
                        if tcx.trait_of_assoc(*def).is_some() {
                            self.boundary(
                                "trait-dispatch",
                                format!("{} {args:?}", name(tcx, *def)),
                            );
                        }
                    } else {
                        self.boundary("indirect-call", ty.to_string());
                    }
                }
                TerminatorKind::Drop { place, .. } => {
                    self.boundary("drop", place.ty(body, tcx).ty.to_string());
                }
                TerminatorKind::InlineAsm { .. } => {
                    self.boundary("inline-assembly", "asm".into());
                }
                TerminatorKind::Assert { .. } => {
                    self.boundary("assert", "panic runtime".into());
                }
                _ => {}
            }
        }
        self.visit_body(body);
        if let Some(drop) = body.coroutine_drop() {
            self.scan(drop);
        }
    }
}

impl<'tcx> MirVisitor<'tcx> for Edges<'tcx> {
    fn visit_const_operand(&mut self, op: &ConstOperand<'tcx>, _: Location) {
        if let TyKind::FnDef(def, _) = op.const_.ty().kind() {
            self.add("function-item", *def);
        }
        if let Const::Unevaluated(value, _) = op.const_ {
            self.add("constant", value.def);
        }
        if let Some(def) = op.check_static_ptr(self.tcx) {
            self.add("static", def);
        }
    }

    fn visit_rvalue(&mut self, value: &Rvalue<'tcx>, loc: Location) {
        match value {
            Rvalue::Aggregate(kind, _) => match **kind {
                AggregateKind::Closure(def, _)
                | AggregateKind::Coroutine(def, _)
                | AggregateKind::CoroutineClosure(def, _) => self.add("nested-body", def),
                _ => {}
            },
            Rvalue::ThreadLocalRef(def) => self.add("thread-local", *def),
            _ => {}
        }
        self.super_rvalue(value, loc);
    }
}

fn return_error<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Json {
    let output = tcx.get_impl_future_output_ty(ty).unwrap_or(ty);
    let TyKind::Adt(result, args) = output.kind() else {
        return Json::Null;
    };
    if !tcx.is_diagnostic_item(rustc_span::sym::Result, result.did()) {
        return Json::Null;
    }
    let error = args.type_at(1);
    let TyKind::Adt(adt, _) = error.kind() else {
        return Json::Null;
    };
    if !adt.is_enum() {
        return Json::Null;
    }
    Json::obj(vec![
        ("name", Json::Str(name(tcx, adt.did()))),
        (
            "variants",
            Json::Arr(
                adt.variants()
                    .iter()
                    .map(|v| Json::Str(v.name.to_string()))
                    .collect(),
            ),
        ),
        (
            "non_exhaustive",
            Json::Bool(adt.is_variant_list_non_exhaustive()),
        ),
    ])
}

#[allow(deprecated)]
fn definition(
    tcx: TyCtxt<'_>,
    local: LocalDefId,
    trait_contracts: &OnceCell<TraitContractTable>,
    extern_contracts: &OnceCell<ExternContractTable>,
    nested: &NestedBodies,
) -> Json {
    let def = local.to_def_id();
    let kind = tcx.def_kind(def);
    let has_body = tcx.mir_keys(()).contains(&local);
    let function = has_body && matches!(kind, DefKind::Fn | DefKind::AssocFn);
    let mut edges = Edges {
        tcx,
        uses: Uses::new(),
        sites: boundaries::Sites::default(),
    };
    let stage = if !has_body {
        edges.boundary("declaration", name(tcx, def));
        "declaration"
    } else if tcx.is_trivial_const(local) {
        "trivial_const"
    } else if matches!(
        kind,
        DefKind::AnonConst
            | DefKind::Const { .. }
            | DefKind::AssocConst { .. }
            | DefKind::Static { .. }
            | DefKind::Ctor(..)
    ) {
        edges.scan(tcx.mir_for_ctfe(def));
        "mir_for_ctfe"
    } else {
        let _ = tcx.mir_drops_elaborated_and_const_checked(local);
        (edges.uses, edges.sites) = SNAPSHOTS
            .lock()
            .unwrap()
            .remove(&local)
            .expect("missing MIR snapshot");
        MIR_STAGE
    };
    if has_body && !tcx.is_trivial_const(local) {
        for promoted in tcx.promoted_mir(def) {
            edges.scan(promoted);
        }
    }
    let span = tcx.def_span(def);
    let origin = origins::expansion(tcx, span);
    let visibility = tcx.effective_visibilities(()).public_at_level(local);
    let loans = if function {
        loans::observe(tcx, local).unwrap_or(Json::Null)
    } else {
        Json::Null
    };
    let mut cleanup_effects = Json::Null;
    let lowering_error;
    let scalar = if function
        && !tcx
            .mir_drops_elaborated_and_const_checked(local)
            .is_stolen()
    {
        // Reuse the normal extractor's projection and signature for type checking.
        let mut sysroot_cache = std::collections::HashMap::new();
        let Json::Obj(mut receipt) = extract_function(
            tcx,
            local,
            trait_contracts.get_or_init(|| TraitContractTable::collect(tcx)),
            &mut sysroot_cache,
            extern_contracts.get_or_init(|| ExternContractTable::collect(tcx)),
            nested,
        )
        .unwrap()
        else {
            unreachable!()
        };
        if cleanup::observes(&name(tcx, def)) {
            cleanup_effects = receipt["effects"].clone();
        }
        lowering_error = receipt.remove("unsupported_reason").unwrap();
        // Keep candidate MIR through the shared signature and translation
        // checks. Cursor projections can recover a rejected Rust lowering,
        // even when the original function carries no inline annotation.
        if matches!(lowering_error, Json::Null)
            || !matches!(receipt["exits"], Json::Null)
            || !matches!(receipt["cursor_split"], Json::Null)
            || matches!(&receipt["contract_docs"], Json::Arr(docs) if !docs.is_empty())
        {
            receipt.insert("unsupported_reason".into(), lowering_error.clone());
            receipt.insert("coroutines".into(), Json::Arr(vec![]));
            Json::Obj(receipt)
        } else {
            Json::Null
        }
    } else {
        if function {
            let traits = trait_contracts.get_or_init(|| TraitContractTable::collect(tcx));
            assert!(
                extract_doc_contracts(tcx, local, traits).is_empty(),
                "annotated body consumed before checking"
            );
        }
        lowering_error = Json::Str("outside the scalar function extractor".into());
        Json::Null
    };
    // Trait items are public entry points in their own right. A default
    // body does not exclude overrides in an unknown downstream crate.
    if matches!(kind, DefKind::AssocFn) && tcx.trait_of_assoc(def).is_some() {
        edges.boundary("trait-dispatch", name(tcx, def));
    }
    let method = if matches!(kind, DefKind::AssocFn | DefKind::AssocConst { .. }) {
        tcx.trait_item_of(def)
    } else {
        None
    };
    let mut fields = vec![];
    if !origin.is_empty() || matches!(kind, DefKind::Macro(_)) {
        fields.push(("owner", origins::owner(tcx, local)));
        if function && matches!(kind, DefKind::AssocFn) {
            fields.push((
                "generated",
                origins::method(tcx, local).unwrap_or(Json::Null),
            ));
        }
    }
    if matches!(kind, DefKind::Fn | DefKind::AssocFn) {
        let sig = tcx.fn_sig(def).instantiate_identity().skip_norm_wip();
        let docs = tcx
            .get_all_attrs(local)
            .iter()
            .filter_map(|attr| attr.doc_str())
            .filter(|s| !s.as_str().starts_with("cpp-contracts:"))
            .map(|s| s.to_string())
            .collect::<Vec<_>>()
            .join("\n");
        fields.extend([
            ("docs", Json::Str(docs)),
            ("signature", Json::Str(sig.to_string())),
            (
                "unsafe",
                Json::Bool(sig.skip_binder().safety() == Safety::Unsafe),
            ),
            (
                "abi",
                Json::Str(sig.skip_binder().abi().as_str().to_string()),
            ),
            ("ffi", Json::Bool(!sig.skip_binder().abi().is_rustic_abi())),
            ("foreign", Json::Bool(tcx.is_foreign_item(def))),
            ("async", Json::Bool(tcx.asyncness(def).is_async())),
            (
                "return_error",
                return_error(tcx, sig.skip_binder().output()),
            ),
        ]);
    }
    fields.extend([
        ("id", Json::Str(id(tcx, def))),
        ("parameters", specialization::parameters(tcx, def)),
        ("name", Json::Str(name(tcx, def))),
        ("kind", Json::Str(format!("{kind:?}"))),
        ("stage", Json::Str(stage.into())),
        ("loans", loans),
        (
            "visibility",
            visibility.map_or(Json::Null, |v| Json::Str(format!("{v:?}"))),
        ),
        ("source", span_to_json(tcx, span)),
        ("expansion", Json::Arr(origin)),
        (
            "implements",
            method.map_or(Json::Null, |m| Json::Str(id(tcx, m))),
        ),
        ("boundaries", edges.sites.finish(tcx, local)),
        ("cleanup_effects", cleanup_effects),
        ("scalar", scalar),
        ("structured", structured::observe(tcx, local, stage).unwrap_or(Json::Null)),
        ("lowering_error", lowering_error),
        (
            "uses",
            Json::Arr(
                edges
                    .uses
                    .into_iter()
                    .map(|((kind, target, detail), definition)| {
                        let mut edge = vec![
                            ("kind", Json::Str(kind.into())),
                            (
                                "target",
                                if target.is_empty() {
                                    Json::Null
                                } else {
                                    Json::Str(target)
                                },
                            ),
                            ("detail", Json::Str(detail)),
                        ];
                        if let ("function-item", Some(def)) = (kind, definition) {
                            edge.extend(boundaries::callable(tcx, def));
                        }
                        Json::obj(edge)
                    })
                    .collect(),
            ),
        ),
    ]);
    Json::obj(fields)
}

/// Retain rustc's code generation identities from this invocation separately
/// from source proofs. The same generic definition can have several symbols.
pub(super) fn instance_ids(tcx: TyCtxt<'_>) -> Json {
    let mut items = HashSet::new();
    for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
        items.extend(unit.items().keys().copied());
    }
    let mut rows = BTreeMap::new();
    for item in items {
        let symbol = item.symbol_name(tcx).to_string();
        assert!(rows.insert(symbol, id(tcx, item.def_id())).is_none());
    }
    Json::Arr(rows.into_iter().map(|(symbol, definition)| {
        Json::Arr(vec![Json::Str(symbol), Json::Str(definition)])
    }).collect())
}

fn instances(tcx: TyCtxt<'_>) -> Json {
    let mut items = HashSet::new();
    for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
        items.extend(unit.items().keys().copied());
    }
    let mut rows = BTreeMap::new();
    let crates = env::var("CPP_CONTRACTS_RUST_TARGET_CRATE").unwrap_or_default();
    for item in items {
        let mut used = BTreeSet::new();
        let (kind, args) = match item {
            MonoItem::Fn(instance) => {
                let (deps, _) = tcx
                    .items_of_instance((instance, CollectionMode::UsedItems))
                    .unwrap();
                for dep in deps {
                    used.insert(dep.node.symbol_name(tcx).to_string());
                }
                let kind = match instance.def {
                    ty::InstanceKind::Shim(ty::ShimKind::DropGlue(..)) => "drop-glue",
                    ty::InstanceKind::Shim(_) => "shim",
                    _ => "function",
                };
                (kind, format!("{:?}", instance.args))
            }
            MonoItem::Static(_) => ("static", String::new()),
            MonoItem::GlobalAsm(_) => ("global-assembly", String::new()),
        };
        let def = item.def_id();
        let row = Json::obj(vec![
            ("glue_flow", cleanup::glue(tcx, item)),
            ("definition", Json::Str(id(tcx, def))),
            ("external", external::emitted(tcx, item, kind)),
            ("name", Json::Str(name(tcx, def))),
            ("args", Json::Str(args)),
            ("kind", Json::Str(kind.into())),
            ("specialization", specialization::capture(tcx, item, &crates)),
            ("uses", Json::Arr(used.into_iter().map(Json::Str).collect())),
        ]);
        assert!(rows
            .insert(item.symbol_name(tcx).to_string(), row)
            .is_none());
    }
    Json::Obj(rows)
}

fn in_inventory(tcx: TyCtxt<'_>, local: LocalDefId) -> bool {
    tcx.mir_keys(()).contains(&local)
        || matches!(
            tcx.def_kind(local),
            DefKind::Fn
                | DefKind::AssocFn
                | DefKind::Ctor(..)
                | DefKind::AssocConst { .. }
                | DefKind::Macro(_)
                | DefKind::GlobalAsm
        )
}

/// Use exactly the coverage inventory, independently of scalar lowering.
/// An unsupported item must remain a gap in the compiled feature partition.
pub(super) fn definition_ids(tcx: TyCtxt<'_>) -> Json {
    Json::Obj(tcx.iter_local_def_id()
        .filter(|&local| in_inventory(tcx, local))
        .map(|local| {
            let def = local.to_def_id();
            (id(tcx, def), Json::Str(name(tcx, def)))
        })
        .collect())
}

pub(super) fn collect(tcx: TyCtxt<'_>) -> Json {
    let mut definitions = Vec::new();
    let nested = nested_bodies(tcx);
    let mut coroutines = if cleanup::enabled() {
        suspension::collect(tcx)
    } else {
        HashMap::new()
    };
    let mut exports = Vec::new();
    let mut declarations = BTreeMap::new();
    // Each table scans the crate. Consumed bodies need only the trait table,
    // and crates without function bodies need neither.
    let trait_contracts = OnceCell::new();
    let extern_contracts = OnceCell::new();
    for local in tcx.iter_local_def_id() {
        // Ask each defining crate independently. A downstream DefPath may
        // use a preferred reexport and differ from this canonical path.
        if matches!(
            tcx.def_kind(local),
            DefKind::Struct
                | DefKind::Enum
                | DefKind::Trait
                | DefKind::TyAlias
                | DefKind::Mod
                | DefKind::Union
        ) && tcx.effective_visibilities(()).is_exported(local)
        {
            let def = local.to_def_id();
            declarations.insert(
                id(tcx, def),
                Json::obj(vec![
                    ("name", Json::Str(name(tcx, def))),
                    ("kind", Json::Str(format!("{:?}", tcx.def_kind(def)))),
                    ("source", span_to_json(tcx, tcx.def_span(def))),
                    ("owner", origins::owner(tcx, local)),
                ]),
            );
        }
        if tcx.def_kind(local) == DefKind::Mod
            && (local.is_top_level_module() || tcx.effective_visibilities(()).is_exported(local))
        {
            for child in tcx.module_children_local(local) {
                if !child.vis.is_public() || child.reexport_chain.is_empty() {
                    continue;
                }
                if let Some(def) = child.res.opt_def_id() {
                    exports.push(Json::obj(vec![
                        ("module", Json::Str(name(tcx, local.to_def_id()))),
                        ("alias", Json::Str(child.ident.name.to_string())),
                        ("target", Json::Str(id(tcx, def))),
                        ("provider_hash", origins::crate_hash(tcx, def)),
                        (
                            "namespace",
                            Json::Str(format!("{:?}", child.res.ns().unwrap())),
                        ),
                        (
                            "chain",
                            Json::Arr(
                                child
                                    .reexport_chain
                                    .iter()
                                    .map(|step| {
                                        step.id()
                                            .map_or(Json::Null, |item| Json::Str(id(tcx, item)))
                                    })
                                    .collect(),
                            ),
                        ),
                        ("name", Json::Str(name(tcx, def))),
                        ("kind", Json::Str(format!("{:?}", tcx.def_kind(def)))),
                    ]));
                }
            }
        }
        if in_inventory(tcx, local) {
            let mut row = definition(tcx, local, &trait_contracts, &extern_contracts, &nested);
            if let Some(frames) = coroutines.remove(&local) {
                let Json::Obj(fields) = &mut row else {
                    unreachable!()
                };
                fields.insert("frames".into(), Json::Arr(frames));
            }
            definitions.push(row);
        }
    }
    // Clone while the generic MIR is available. Partitioning can consume it.
    let dispatch = if env::var_os("CPP_CONTRACTS_RUST_DISPATCH").is_some() {
        dispatch::collect(tcx)
    } else {
        Json::Null
    };
    Json::obj(vec![
        // Include expanded HIR bodies, even when scalar lowering or the
        // dependency visitor does not distinguish two generated expressions.
        (
            "crate_hash",
            Json::Str(tcx.crate_hash(rustc_span::def_id::LOCAL_CRATE).to_string()),
        ),
        ("unsafe_impls", boundaries::unsafe_impls(tcx)),
        ("definitions", Json::Arr(definitions)),
        ("reexports", Json::Arr(exports)),
        ("declarations", Json::Obj(declarations)),
        ("providers", external::providers(tcx)),
        ("instances", instances(tcx)),
        ("dispatch", dispatch),
    ])
}
