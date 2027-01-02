//! Observe both ends of rustc's optimization pipeline. All selected input
//! bodies must already have been read before collecting codegen partitions.
use super::*;
use rustc_middle::mono::MonoItem;

/// Keep every codegen copy. Symbol deduplication across units would
/// silently drop obligations for repeated local instantiations.
pub(super) fn instances(tcx: TyCtxt<'_>) -> Json {
    let mut rows = Vec::new();
    for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
        for item in unit.items().keys() {
            rows.push((
                unit.name().to_string(),
                item.symbol_name(tcx).to_string(),
                coverage::id(tcx, item.def_id()),
            ));
        }
    }
    rows.sort();
    Json::Arr(
        rows.into_iter()
            .map(|(unit, symbol, definition)| {
                Json::Arr(vec![
                    Json::Str(unit),
                    Json::Str(symbol),
                    Json::Str(definition),
                ])
            })
            .collect(),
    )
}

fn num(n: usize) -> Json {
    Json::Uint(n as u128)
}

fn layout<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Json> {
    let data = tcx
        .layout_of(ty::TypingEnv::fully_monomorphized().as_query_input(ty))
        .ok()?;
    let offsets = match ty.kind() {
        TyKind::Tuple(fields) => (0..fields.len())
            .map(|i| Json::Uint(data.fields.offset(i).bytes().into()))
            .collect(),
        TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _) if matches!(t.kind(), TyKind::Slice(_)) => (0
            ..2)
            .map(|i| Json::Uint(data.fields.offset(i).bytes().into()))
            .collect(),
        _ => Vec::new(),
    };
    Some(Json::obj(vec![
        ("size", Json::Uint(data.size.bytes().into())),
        ("align", Json::Uint(data.align.abi.bytes().into())),
        ("offsets", Json::Arr(offsets)),
    ]))
}

pub(super) fn graph_mode() -> effects::GraphMode {
    if env::var_os("CPP_CONTRACTS_RUST_LLVM").is_some() {
        effects::GraphMode::Refinement
    } else {
        effects::GraphMode::Preservation
    }
}

pub(super) fn stage<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    query: &str,
    mode: effects::GraphMode,
) -> Option<Json> {
    let Json::Obj(mut graph) = effects::extended_graph(tcx, body, mode)? else {
        return None;
    };
    graph.insert("query".into(), Json::Str(query.into()));
    graph.insert("phase".into(), Json::Str(format!("{:?}", body.phase)));
    graph.insert("passes_in_phase".into(), num(body.pass_count));
    graph.insert(
        "def_hash".into(),
        Json::Str(tcx.def_path_hash(body.source.def_id()).0.to_string()),
    );
    graph.insert(
        "layouts".into(),
        Json::Arr(
            body.local_decls
                .iter()
                .map(|d| layout(tcx, d.ty))
                .collect::<Option<_>>()?,
        ),
    );
    graph.insert(
        "inlined".into(),
        Json::Arr(
            body.source_scopes
                .iter()
                .filter_map(|scope| {
                    let (callee, _) = scope.inlined?;
                    Some(Json::Str(tcx.def_path_hash(callee.def_id()).0.to_string()))
                })
                .collect(),
        ),
    );
    Some(Json::Obj(graph))
}

pub(super) fn word_pair<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    matches!(ty.kind(), TyKind::Ref(_, inner, mode) if mode.is_mut()
        && matches!(inner.kind(), TyKind::Tuple(fields) if fields.len() == 2
            && fields.iter().all(|t| t == tcx.types.u64)))
}

// Use compiler-resolved language items and concrete destructor instances.
// Neither a demangled name nor a prefix identifies an interaction.
fn interactions<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let lang = tcx.lang_items();
    let symbol = |id| {
        Json::Str(
            tcx.symbol_name(ty::Instance::mono(tcx, id))
                .name
                .to_string(),
        )
    };
    let mut entries = vec![
        ("overflow", symbol(lang.panic_const_add_overflow()?)),
        ("neg_overflow", symbol(lang.panic_const_neg_overflow()?)),
        ("terminate", symbol(lang.panic_in_cleanup()?)),
    ];
    if body.arg_count == 3 {
        let ty = body.local_decls[Local::from_usize(3)].ty;
        let TyKind::Adt(def, args) = ty.kind() else {
            return None;
        };
        if !def.is_struct()
            || !def.did().is_local()
            || !args.is_empty()
            || def.non_enum_variant().fields.len() != 1
            || def
                .non_enum_variant()
                .fields
                .iter()
                .next()?
                .ty(tcx, args)
                .skip_norm_wip()
                != tcx.types.u64
        {
            return None;
        }
        let dtor = def.destructor(tcx)?;
        let glue = ty::Instance::resolve_drop_glue(tcx, ty);
        entries.extend([
            ("owner", Json::Str(ty.to_string())),
            ("drop", symbol(dtor.did)),
            ("glue", Json::Str(tcx.symbol_name(glue).name.to_string())),
        ]);
    }
    let mut adds = Vec::new();
    let mut negs = Vec::new();
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        let TerminatorKind::Assert { msg, .. } = &block.terminator().kind else {
            continue;
        };
        match **msg {
            AssertKind::Overflow(BinOp::Add, ..) => adds.push(num(bb.index())),
            AssertKind::OverflowNeg(..) => negs.push(num(bb.index())),
            // The interpreter admits only statically discharged shift guards.
            AssertKind::Overflow(BinOp::Shl | BinOp::Shr, ..) => (),
            _ => return None,
        }
    }
    entries.push(("checked_add_blocks", Json::Arr(adds)));
    entries.push(("checked_neg_blocks", Json::Arr(negs)));
    Some(Json::obj(entries))
}

pub(super) fn settings(tcx: TyCtxt<'_>) -> Json {
    let opts = &tcx.sess.opts;
    let z = &opts.unstable_opts;
    Json::obj(vec![
        ("mir_opt_level", num(tcx.sess.mir_opt_level())),
        (
            "cpu",
            Json::Str(
                opts.cg
                    .target_cpu
                    .clone()
                    .unwrap_or_else(|| tcx.sess.target.cpu.to_string()),
            ),
        ),
        ("features", Json::Str(opts.cg.target_feature.clone())),
        (
            "mir_enable_passes",
            Json::Arr(
                z.mir_enable_passes
                    .iter()
                    .map(|(name, enabled)| {
                        Json::Arr(vec![Json::Str(name.clone()), Json::Bool(*enabled)])
                    })
                    .collect(),
            ),
        ),
        ("inline_mir", z.inline_mir.map_or(Json::Null, Json::Bool)),
        (
            "target_layout",
            Json::Str(tcx.sess.target.data_layout.to_string()),
        ),
        (
            "panic",
            Json::Str(
                if tcx.sess.panic_strategy().unwinds() {
                    "unwind"
                } else {
                    "abort"
                }
                .into(),
            ),
        ),
        ("opt_level", Json::Str(format!("{:?}", opts.optimize))),
        ("overflow_checks", Json::Bool(tcx.sess.overflow_checks())),
        ("debug_assertions", Json::Bool(opts.debug_assertions)),
    ])
}

fn llvm_paths(tcx: TyCtxt<'_>) -> Vec<Json> {
    use rustc_session::config::OutputType;
    let units = tcx.collect_and_partition_mono_items(()).codegen_units;
    let outputs = tcx.output_filenames(());
    units
        .iter()
        .map(|unit| {
            let path = if units.len() == 1 {
                outputs
                    .path(OutputType::LlvmAssembly)
                    .as_path()
                    .to_path_buf()
            } else {
                outputs.temp_path_for_cgu(OutputType::LlvmAssembly, unit.name().as_str())
            };
            Json::Str(path.to_string_lossy().into_owned())
        })
        .collect()
}

/// Crate-wide evidence also applies when no individual definition has a proof.
pub(super) fn outputs(tcx: TyCtxt<'_>) -> Json {
    let mut paths = llvm_paths(tcx);
    for kind in tcx.crate_types() {
        let path = rustc_session::output::out_filename(
            tcx.sess,
            *kind,
            tcx.output_filenames(()),
            tcx.crate_name(rustc_span::def_id::LOCAL_CRATE),
        );
        paths.push(Json::Str(path.as_path().to_string_lossy().into_owned()));
    }
    Json::Arr(paths)
}

// Some optimized library functions do not have a supported MIR proof.
// Preserve the compiler-resolved ABI and inlined definitions for a separate
// LLVM-to-object obligation in those cases.
pub(super) fn object_abi<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<&'static str> {
    if body.arg_count != 2 {
        return None;
    }
    let id = body.source.def_id();
    let first = body.local_decls[Local::from_usize(1)].ty;
    let second = body.local_decls[Local::from_usize(2)].ty;
    let abi = if body.return_ty() == tcx.types.u64 && second == tcx.types.u64 {
        let TyKind::Ref(_, inner, mode) = first.kind() else {
            return None;
        };
        match inner.kind() {
            TyKind::Slice(t) if !mode.is_mut() && *t == tcx.types.u64 => "slice",
            TyKind::Dynamic(..) if mode.is_mut() => "dispatch",
            _ => return None,
        }
    } else if tcx.opt_associated_item(id)?.trait_item_def_id()?
        == tcx.lang_items().future_poll_fn()?
    {
        "poll"
    } else {
        return None;
    };
    Some(abi)
}

fn object_origin<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let abi = object_abi(tcx, body)?;
    let id = body.source.def_id();
    Some(Json::obj(vec![
        ("abi", Json::Str(abi.into())),
        ("definition", Json::Str(tcx.def_path_hash(id).0.to_string())),
        (
            "inlined",
            Json::Arr(
                body.source_scopes
                    .iter()
                    .filter_map(|s| {
                        let (callee, _) = s.inlined?;
                        Some(Json::Str(tcx.def_path_hash(callee.def_id()).0.to_string()))
                    })
                    .collect(),
            ),
        ),
    ]))
}

pub(super) fn capture<'tcx>(
    tcx: TyCtxt<'tcx>,
    selected: Vec<(LocalDefId, usize)>,
    functions: &mut [Json],
) {
    if selected.is_empty()
        || !tcx
            .sess
            .opts
            .output_types
            .contains_key(&rustc_session::config::OutputType::Exe)
        || tcx.sess.opts.unstable_opts.no_codegen
        || tcx.features().ergonomic_clones()
    {
        return;
    }
    let units = tcx.collect_and_partition_mono_items(()).codegen_units;
    for (id, index) in selected {
        let Json::Obj(fields) = &mut functions[index] else {
            unreachable!()
        };
        let Some(Json::Obj(pair)) = fields.get_mut("preservation") else {
            unreachable!()
        };
        let instance = ty::Instance::mono(tcx, id.to_def_id());
        let body = tcx.instance_mir(instance.def);
        if !std::ptr::eq(body, tcx.optimized_mir(id)) {
            continue;
        }
        let mut owners: Vec<_> = units
            .iter()
            .filter(|unit| unit.items().contains_key(&MonoItem::Fn(instance)))
            .map(|unit| unit.name().to_string())
            .collect();
        owners.sort();
        if tcx
            .sess
            .opts
            .output_types
            .contains_key(&rustc_session::config::OutputType::LlvmAssembly)
        {
            pair.insert("llvm_paths".into(), Json::Arr(llvm_paths(tcx)));
            use rustc_session::config::Lto;
            let lto = match tcx.sess.lto() {
                Lto::No => "off",
                Lto::ThinLocal => "thin-local",
                _ => "unsupported",
            };
            pair.insert("lto".into(), Json::Str(lto.into()));
            pair.insert(
                "symbol".into(),
                Json::Str(tcx.symbol_name(instance).name.to_string()),
            );
            pair.insert(
                "abi".into(),
                Json::Str(format!(
                    "{:?}",
                    tcx.fn_sig(id).instantiate_identity().skip_binder().abi()
                )),
            );
            pair.insert(
                "partitions".into(),
                Json::Arr(
                    units
                        .iter()
                        .map(|u| Json::Str(u.name().to_string()))
                        .collect(),
                ),
            );
            let param = body
                .args_iter()
                .next()
                .map(|local| body.local_decls[local].ty);
            if let Some(origin) = object_origin(tcx, body) {
                pair.insert("object_origin".into(), origin);
            }
            let words = (1..=2).contains(&body.arg_count)
                && body
                    .local_decls
                    .iter()
                    .take(body.arg_count + 1)
                    .all(|d| d.ty == tcx.types.u64 || d.ty == tcx.types.i64);
            if words || param.is_some_and(|ty| word_pair(tcx, ty)) {
                pair.insert(
                    "interactions".into(),
                    interactions(tcx, body).unwrap_or(Json::Null),
                );
            }
            if let Some(TyKind::Ref(_, referent, _)) = param.map(|t| t.kind()) {
                if let TyKind::Tuple(fields) = referent.kind() {
                    pair.insert(
                        "referent".into(),
                        layout(tcx, *referent).unwrap_or(Json::Null),
                    );
                    pair.insert(
                        "fields".into(),
                        Json::Arr(
                            fields
                                .iter()
                                .map(|t| layout(tcx, t).unwrap_or(Json::Null))
                                .collect(),
                        ),
                    );
                }
            }
        }
        if owners.is_empty() {
            let (inventory, sites) = inline_sites(tcx, instance);
            pair.insert("inventory".into(), inventory);
            pair.insert("sites".into(), sites);
        }
        let mut flags = settings(tcx);
        if let Json::Obj(attrs) = &mut flags {
            attrs.insert(
                "always_inline".into(),
                Json::Bool(matches!(
                    tcx.codegen_fn_attrs(id).inline,
                    rustc_hir::attrs::InlineAttr::Always
                )),
            );
        }
        pair.insert("settings".into(), flags);
        pair.insert(
            "optimized".into(),
            stage(tcx, body, "instance_mir", graph_mode()).unwrap_or(Json::Null),
        );
        pair.insert(
            "units".into(),
            Json::Arr(owners.into_iter().map(Json::Str).collect()),
        );
    }
}

// Follow the parent's first reference to a scalar on each normal edge of
// the join. A storage marker, overwrite, reborrow or terminator argument
// must not count as handing the output to an aggregate field.
fn continuation<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, local: Local) -> Json {
    use mir::visit::{VisitPlacesWith, Visitor};
    let mut entries = Vec::new();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let mut seen = false;
        let mut consumer = None;
        let mut position = mir::Location {
            block: bb,
            statement_index: 0,
        };
        for stmt in &data.statements {
            VisitPlacesWith(|p: Place<'tcx>, _| seen |= p.local == local)
                .visit_statement(stmt, position);
            if seen {
                if let StatementKind::Assign(value) = &stmt.kind {
                    if value.0.local != local {
                        consumer = effects::exit_value(tcx, body, &value.1, true);
                    }
                }
                break;
            }
            position.statement_index += 1;
        }
        let term = data.terminator();
        if !seen {
            VisitPlacesWith(|p: Place<'tcx>, _| seen |= p.local == local)
                .visit_terminator(term, position);
        }
        let edges = match &term.kind {
            TerminatorKind::SwitchInt { targets, .. } => targets.all_targets().to_vec(),
            TerminatorKind::Goto { target }
            | TerminatorKind::Call {
                target: Some(target),
                ..
            } => vec![*target],
            _ => vec![],
        };
        entries.push(Json::obj(vec![
            ("first", num(position.statement_index)),
            ("touches", Json::Bool(seen)),
            ("consumer", consumer.unwrap_or(Json::Null)),
            (
                "unreachable",
                Json::Bool(matches!(term.kind, TerminatorKind::Unreachable)),
            ),
            (
                "normal",
                Json::Arr(edges.into_iter().map(|b| num(b.index())).collect()),
            ),
            (
                "predecessors",
                Json::Arr(
                    body.basic_blocks.predecessors()[bb]
                        .iter()
                        .map(|b| num(b.index()))
                        .collect(),
                ),
            ),
        ]));
    }
    Json::Arr(entries)
}

// An inline-only instance has no standalone codegen unit. Retain every
// instruction in its scope (including nested inlined scopes), the exact
// enclosing mono item, incoming control and the surrounding definitions.
// A missing or unrepresentable instruction invalidates the whole site.
fn site<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, root: mir::SourceScope) -> Option<Json> {
    let inside = |mut scope: mir::SourceScope| loop {
        if scope == root {
            break true;
        }
        let Some(parent) = body.source_scopes[scope].parent_scope else {
            break false;
        };
        scope = parent;
    };
    let assignment = |stmt: &mir::Statement<'tcx>| {
        let StatementKind::Assign(a) = &stmt.kind else {
            return None;
        };
        Some(Json::obj(vec![
            ("dest", Json::Arr(vec![num(a.0.as_local()?.index())])),
            ("value", effects::exit_value(tcx, body, &a.1, true)?),
        ]))
    };
    let mut blocks = Vec::new();
    let mut flow = Json::Null;
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let terminator = data.terminator();
        let in_term = inside(terminator.source_info.scope);
        let mut first = data.statements.len();
        let mut statements = Vec::new();
        for (i, stmt) in data.statements.iter().enumerate() {
            if inside(stmt.source_info.scope) {
                if statements.is_empty() {
                    first = i;
                }
                if first + statements.len() != i {
                    return None;
                }
                statements.push(assignment(stmt)?);
            }
        }
        if statements.is_empty() && !in_term {
            continue;
        }
        if data.is_cleanup || (in_term && first + statements.len() != data.statements.len()) {
            return None;
        }
        let previous = data.statements[..first]
            .iter()
            .rev()
            .find(|s| {
                !matches!(
                    s.kind,
                    StatementKind::StorageLive(_)
                        | StatementKind::StorageDead(_)
                        | StatementKind::Nop
                )
            })
            .and_then(assignment);
        let mut fields = vec![
            ("block", num(bb.index())),
            ("index", num(first)),
            ("previous", previous.unwrap_or(Json::Null)),
            ("statements", Json::Arr(statements)),
            (
                "predecessors",
                Json::Arr(
                    body.basic_blocks.predecessors()[bb]
                        .iter()
                        .map(|b| num(b.index()))
                        .collect(),
                ),
            ),
        ];
        if !in_term {
            // Bind the destination independently to its first consumer.
            let next = data.statements[first + 1..]
                .iter()
                .find(|s| !matches!(s.kind, StatementKind::StorageDead(_) | StatementKind::Nop))?;
            fields.push(("next", assignment(next)?));
            fields.push(("kind", Json::Str("fallthrough".into())));
        } else {
            match &terminator.kind {
                TerminatorKind::Goto { target } => {
                    fields.push(("kind", Json::Str("goto".into())));
                    fields.push(("target", num(target.index())));
                }
                TerminatorKind::SwitchInt { discr, targets } => {
                    let Operand::Copy(place) = discr else {
                        return None;
                    };
                    flow = continuation(tcx, body, place.as_local()?);
                    fields.push(("kind", Json::Str("switch".into())));
                    fields.push(("discr", effects::exit_operand(tcx, body, discr, true)?));
                    // Some LLVM optimizations fuse the helper with a
                    // predecessor's narrowing / constant bypass. Bind that
                    // comparison and both physical MIR edges as well.
                    if let [pred] = &body.basic_blocks.predecessors()[bb][..] {
                        let before = &body.basic_blocks[*pred];
                        if let TerminatorKind::SwitchInt { discr, targets } =
                            &before.terminator().kind
                        {
                            if let Some(test) = before.statements.last().and_then(assignment) {
                                fields.push((
                                    "incoming",
                                    Json::obj(vec![
                                        ("test", test),
                                        ("discr", effects::exit_operand(tcx, body, discr, true)?),
                                        ("zero", num(targets.target_for_value(0).index())),
                                        ("one", num(targets.target_for_value(1).index())),
                                    ]),
                                ));
                            }
                        }
                    }
                    fields.push((
                        "cases",
                        Json::Arr(
                            targets
                                .iter()
                                .map(|(v, dest)| {
                                    Json::obj(vec![
                                        ("value", Json::Uint(v)),
                                        ("target", num(dest.index())),
                                    ])
                                })
                                .collect(),
                        ),
                    ));
                    fields.push(("otherwise", num(targets.otherwise().index())));
                }
                _ => return None,
            }
        }
        blocks.push(Json::obj(fields));
    }
    Some(Json::obj(vec![
        ("blocks", Json::Arr(blocks)),
        ("continuation", flow),
        (
            "types",
            Json::Arr(
                body.local_decls
                    .iter()
                    .map(|d| Json::Str(d.ty.to_string()))
                    .collect(),
            ),
        ),
    ]))
}

fn inline_sites<'tcx>(tcx: TyCtxt<'tcx>, selected: ty::Instance<'tcx>) -> (Json, Json) {
    let mut sites = Vec::new();
    let mut inventory = Vec::new();
    for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
        for item in unit.items().keys() {
            let MonoItem::Fn(owner) = *item else {
                continue;
            };
            // Only Item and Shim have instance MIR. Include every function
            // partition and reject an unsupported owner of a matching site.
            if !matches!(
                owner.def,
                ty::InstanceKind::Item(_) | ty::InstanceKind::Shim(_)
            ) {
                return (Json::Null, Json::Null);
            }
            let id = owner.def_id();
            let body = tcx.instance_mir(owner.def);
            for (root, scope) in body.source_scopes.iter_enumerated() {
                let Some((instance, call)) = scope.inlined else {
                    continue;
                };
                if instance.def_id() != selected.def_id() {
                    continue;
                }
                inventory.push(Json::Arr(vec![
                    Json::Str(unit.name().to_string()),
                    Json::Str(tcx.def_path_hash(id).0.to_string()),
                    Json::Str(owner.to_string()),
                    num(root.index()),
                ]));
                let region = if instance == selected
                    && matches!(owner.def, ty::InstanceKind::Item(_))
                    && id.is_local()
                {
                    site(tcx, body, root)
                } else {
                    None
                };
                sites.push(Json::obj(vec![
                    ("unit", Json::Str(unit.name().to_string())),
                    ("owner", Json::Str(owner.to_string())),
                    ("symbol", Json::Str(tcx.symbol_name(owner).name.to_string())),
                    ("owner_hash", Json::Str(tcx.def_path_hash(id).0.to_string())),
                    (
                        "def_hash",
                        Json::Str(tcx.def_path_hash(instance.def_id()).0.to_string()),
                    ),
                    ("phase", Json::Str(format!("{:?}", body.phase))),
                    ("scope", num(root.index())),
                    ("call", span_to_json(tcx, call)),
                    ("region", region.unwrap_or(Json::Null)),
                ]));
            }
        }
    }
    // Keep the same lexicographic order as the compact JSON text.
    let sort_key = |value: &Json| {
        let mut bytes = Vec::new();
        value.write_to(&mut bytes).expect("writing JSON to Vec");
        bytes
    };
    sites.sort_by_cached_key(sort_key);
    inventory.sort_by_cached_key(sort_key);
    (Json::Arr(inventory), Json::Arr(sites))
}
