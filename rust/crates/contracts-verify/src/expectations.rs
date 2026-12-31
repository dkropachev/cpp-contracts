//! Live expectation verification for total scalar functions.
use crate::vc::*;
use contracts_antt::AnTTRunner;
use contracts_ir::{CfgFunction, CfgStmt, CfgTerminator};
use contracts_schema::{
    expectations::*, read_regular_to_string, sha256_file, strict_contained_path, ProofStatus,
};
use contracts_sidecar::parse_sidecar_str;
use serde_json::{json, Value};
use std::{collections::BTreeSet, path::Path};

pub fn profile_flags(
    root: &Path,
    e: &Expectation,
    profile: &str,
    config: &contracts_schema::ProfileConfig,
) -> Result<Vec<String>, String> {
    use contracts_frontend_cpp::compile_commands::{
        load_compile_commands, ProfileSpec, ScopeFilter,
    };
    let Binding::Function { source, .. } = &e.binding else {
        return Err("expected function binding".into());
    };
    if !config.features.is_empty()
        || !config.cfgs.is_empty()
        || !config.rustflags.is_empty()
        || config.cargo_profile.is_some()
    {
        return Err("unsupported feature profile".into());
    }
    let mode = config.mode.as_deref().unwrap_or_default();
    if !matches!(mode, "debug" | "dev" | "release" | "") {
        return Err("unsupported compilation mode".into());
    }
    let mut flags = ProfileSpec::default_mode_flags(mode);
    if let Some(file) = &config.compile_commands {
        let db_path = strict_contained_path(root, file).map_err(|e| e.to_string())?;
        let scope = ScopeFilter::new(root, vec![".".into()], vec![]).map_err(|e| e.to_string())?;
        let db = load_compile_commands(&db_path, &scope).map_err(|e| e.to_string())?;
        let entries = db
            .selected_entries(false)
            .into_iter()
            .filter(|entry| entry.rel_path.as_ref() == Some(source))
            .collect::<Vec<_>>();
        let [entry] = entries.as_slice() else {
            return Err("missing or ambiguous translation unit".into());
        };
        let mut spec = ProfileSpec::new(
            profile,
            config.std.as_ref().ok_or("missing language standard")?,
            mode,
            flags,
        );
        if let Some(target) = &config.target_triple {
            spec.target_triple = target.clone()
        }
        return Ok(entry.arguments_for_profile(&spec, None));
    }
    if let Some(std) = &config.std {
        flags.push(format!("-std={std}"))
    }
    if let Some(triple) = &config.target_triple {
        flags.push(format!("--target={triple}"))
    }
    Ok(flags)
}

fn extract(
    root: &Path,
    e: &Expectation,
    profile: &str,
    flags: &[String],
    mutation: Option<&str>,
) -> Result<CfgFunction, String> {
    let Binding::Function {
        source,
        sidecar,
        target_id,
    } = &e.binding
    else {
        return Err("missing transition correspondence".into());
    };
    let src = strict_contained_path(root, source).map_err(|err| err.to_string())?;
    let spec = strict_contained_path(root, sidecar).map_err(|err| err.to_string())?;
    let text = read_regular_to_string(&spec).map_err(|err| err.to_string())?;
    let sc = parse_sidecar_str(sidecar, &text, Some(source)).map_err(|err| err.to_string())?;
    let matches = sc
        .target_blocks
        .iter()
        .filter(|t| {
            &t.bind.id == target_id
                && t.bind.owner.file == *source
                && t.effective_profiles.iter().any(|p| p == profile)
                && t.status == contracts_schema::AnnotationStatus::Ready
        })
        .collect::<Vec<_>>();
    let [target] = matches.as_slice() else {
        return Err("missing or ambiguous target/profile binding".into());
    };
    if !target.models().is_empty() {
        return Err("untranslated model clauses".into());
    }
    let before = sha256_file(&src).map_err(|err| err.to_string())?;
    use contracts_exec::llvm_ir::extract::{
        compiler_command, discover_compiler, probe_compiler_identity,
    };
    let compiler =
        probe_compiler_identity(&discover_compiler("clang++").map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let mut cmd = compiler_command(&compiler);
    let temp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let depfile = temp.path().join("depfile");
    cmd.args(["-MD", "-MT", "expectation", "-MF"]).arg(&depfile);
    cmd.current_dir(root).args(flags);
    // Overlay the complete translation unit at its original path so includes
    // and the definition selector still resolve in the target checkout.

    let input_sha = if let Some(edit) = mutation {
        let dir = &temp;
        let changed = dir.path().join("source");
        let overlay = dir.path().join("overlay.json");
        std::fs::write(&changed, edit).map_err(|e| e.to_string())?;
        std::fs::write(
            &overlay,
            json!({"version":0,"use-external-names":false,
             "roots":[{"type":"file","name":src,"external-contents":changed}]})
            .to_string(),
        )
        .map_err(|e| e.to_string())?;
        cmd.arg("-ivfsoverlay").arg(overlay);
        contracts_schema::sha256_bytes(edit.as_bytes())
    } else {
        before.clone()
    };
    let ast = cmd
        .args(["-fsyntax-only", "-Xclang", "-ast-dump=json"])
        .arg(&src)
        .output()
        .map_err(|err| err.to_string())?;
    if !ast.status.success() {
        return Err(format!(
            "compilation failed: {}",
            String::from_utf8_lossy(&ast.stderr)
        ));
    }
    let mut summaries =
        contracts_frontend_cpp::exits::extract_from_reader(root, ast.stdout.as_slice(), &[*target])
            .map_err(|err| err.to_string())?;
    let summary = summaries.remove(target_id).ok_or("unmatched definition")?;
    if sha256_file(&src).map_err(|err| err.to_string())? != before {
        return Err("source changed during extraction".into());
    }
    let mut cfg = summary
        .lower_definition(target, profile, &input_sha)
        .map_err(|err| err.to_string())?;
    let deps = read_regular_to_string(&depfile).map_err(|e| e.to_string())?;
    let mut closure = std::collections::BTreeMap::new();
    let mut found = false;
    for dep in contracts_frontend_cpp::native_replay::parse_make_depfile(&deps, "expectation:")
        .map_err(|e| e.to_string())?
    {
        let path = Path::new(&dep);
        if path == src {
            found = true;
            continue;
        }
        if !path.is_absolute() {
            return Err(format!("unresolved dependency {dep}"));
        }
        let resolved = path.canonicalize().map_err(|e| e.to_string())?;
        closure.insert(dep, sha256_file(&resolved).map_err(|e| e.to_string())?);
    }
    if !found {
        return Err("translation unit absent from dependency closure".into());
    }
    let key = contracts_schema::canonical_json_sha256(&(
        e,
        profile,
        flags,
        compiler,
        closure,
        contracts_schema::sha256_bytes(text.as_bytes()),
    ))
    .map_err(|e| e.to_string())?;
    cfg.metadata
        .attributes
        .insert("expectation.inputs".into(), key);
    cfg.contract =
        parse_sidecar_contract_for_cfg(&cfg, target, None).map_err(|errors| errors.join(", "))?;
    cfg.seal().map_err(|err| err.to_string())
}

fn total(cfg: &CfgFunction) -> bool {
    let mut visited = BTreeSet::new();
    let mut todo = vec![cfg.entry_block];
    while let Some(id) = todo.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(b) = cfg.blocks.iter().find(|b| b.id == id) else {
            return false;
        };
        if b.loop_header.is_some()
            || !matches!(
                b.terminator,
                CfgTerminator::Return { value: Some(_), .. }
                    | CfgTerminator::Branch { .. }
                    | CfgTerminator::Goto { .. }
                    | CfgTerminator::Switch { .. }
            )
            || b.statements
                .iter()
                .any(|s| !matches!(s, CfgStmt::Assign { .. } | CfgStmt::Assert { .. }))
        {
            return false;
        }
        for next in b.successors() {
            if next <= id {
                return false;
            }
            todo.push(next);
        }
    }
    true
}

pub fn check(
    root: &Path,
    e: &Expectation,
    profile: &str,
    flags: &[String],
    prove: bool,
) -> Result<Value, String> {
    let cfg = extract(root, e, profile, flags, None)?;
    if !total(&cfg) {
        return Err("unsupported transition or non-total control flow".into());
    }
    let vcs = vcgen::expectation_conditions(&cfg, e)?;
    let mut witnesses = vec![];
    let mut proofs = vec![];
    for vc in vcs {
        let outcome = solve_vc(&vc, &Default::default());
        match vc.description.as_str() {
            "reachable" | "non-vacuous" | "consistent" => match outcome {
                VcOutcome::Refuted(cex) if verify_counterexample_against_vc(&vc, &cex) => {
                    witnesses.push(cex)
                }
                _ => return Err(format!("missing checked {} witness", vc.description)),
            },
            _ if !prove => continue,
            _ => match outcome {
                VcOutcome::Proved(_) => proofs.push(VcResult { vc, outcome }),
                VcOutcome::Refuted(cex) if verify_counterexample_against_vc(&vc, &cex) => {
                    return Err(format!("{} refuted: {}", vc.description, json!(cex)))
                }
                _ => return Err(format!("{} unproved", vc.description)),
            },
        }
    }
    if !prove {
        return Ok(json!({"witnesses":witnesses}));
    }
    let runner = AnTTRunner::discover().map_err(|err| err.to_string())?;
    let implementation = verify_cfg_function_with_antt(&cfg, &Default::default(), &runner)
        .map_err(|err| err.to_string())?;
    if implementation.to_target_verdict().proof_status != ProofStatus::Proved
        || !implementation
            .vc_results
            .iter()
            .any(|r| r.vc.kind == VcKind::Postcondition)
    {
        return Err(format!(
            "implementation {:?}: {}",
            implementation.overall_status,
            json!(implementation.counterexamples)
        ));
    }
    let project =
        build_vc_antt_project("expectation", &cfg, &proofs).map_err(|err| err.to_string())?;
    let receipt = runner
        .verify_project(&project.project)
        .map_err(|err| err.to_string())?;
    if !crate::vc::receipt_matches_vcs(
        Some(&project.project),
        &implementation.cfg_fingerprint,
        &proofs,
        &receipt,
    ) {
        return Err("kernel receipt does not match implication and domain".into());
    }
    Ok(
        json!({"cfg":implementation.cfg_fingerprint,"witnesses":witnesses,
        "implementation":implementation.antt_receipt,"conditions":proofs,"expectation":receipt}),
    )
}

/// Run after the unchanged source and contract have passed. An implementation
/// mutant must falsify the expectation itself, not merely an auxiliary clause.
pub fn mutate(
    root: &Path,
    e: &Expectation,
    profile: &str,
    flags: &[String],
    path: &str,
) -> Result<Value, String> {
    use contracts_sidecar::{parse_contract_expr, ClausePhase};
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Edit {
        before: String,
        after: String,
    }
    let Binding::Function { source, .. } = &e.binding else {
        return Err("unsupported transition mutation".into());
    };
    let read = |name: &str| {
        strict_contained_path(root, name)
            .and_then(|p| read_regular_to_string(&p))
            .map_err(|e| e.to_string())
    };
    let edit: Edit = serde_json::from_str(&read(path)?).map_err(|e| e.to_string())?;
    let original = read(source)?;
    if edit.before.is_empty()
        || edit.before == edit.after
        || original.matches(&edit.before).count() != 1
    {
        return Err("stale or ambiguous mutation".into());
    }
    let changed = original.replacen(&edit.before, &edit.after, 1);
    let mut cfg = extract(root, e, profile, flags, Some(&changed))?;
    if !total(&cfg) {
        return Err("unsupported mutant control flow".into());
    }
    let env = build_contract_env_from_cfg(&cfg);
    cfg.contract.requires = e
        .assumptions
        .iter()
        .chain([&e.trigger])
        .map(|p| parse_contract_expr(p, ClausePhase::Requires, &env).map_err(|err| err.to_string()))
        .collect::<Result<_, _>>()?;
    cfg.contract.ensures =
        vec![parse_contract_expr(&e.property, ClausePhase::Ensures, &env)
            .map_err(|e| e.to_string())?];
    let cfg = cfg.seal().map_err(|e| e.to_string())?;
    let report =
        verify_cfg_function(&cfg, &VcVerifyOptions::default()).map_err(|e| e.to_string())?;
    if !report.unsupported_constructs.is_empty() || !report.unknown_reasons.is_empty() {
        return Err("unsupported mutant verification".into());
    }
    for r in &report.vc_results {
        if r.vc.kind != VcKind::Postcondition && !r.outcome.is_proved() {
            return Err("mutant safety obligations incomplete".into());
        }
    }
    for r in &report.vc_results {
        if let VcOutcome::Refuted(cex) = &r.outcome {
            if r.vc.kind == VcKind::Postcondition && verify_counterexample_against_vc(&r.vc, cex) {
                return Ok(
                    json!({"mutant":path,"source_sha256":contracts_schema::sha256_bytes(changed.as_bytes()),
                    "cfg":report.cfg_fingerprint,"obligation":r.vc,"counterexample":cex}),
                );
            }
        }
    }
    Err("mutation survived".into())
}

/// Search for models of the specification alone. These witnesses cannot
/// establish reachability in any particular program or temporal progress.
pub fn transition_witnesses(e: &Expectation) -> Result<Value, String> {
    use contracts_ir::{OverflowMode, SharedExpr};
    use contracts_sidecar::{parse_contract_expr, ClausePhase};
    fn lower(expr: &SharedExpr) -> Result<VcExpr, String> {
        Ok(match expr {
            SharedExpr::Literal { value, ty } => vcgen::lower_literal(value, ty),
            SharedExpr::Parameter { name, ty } => VcExpr::var(name, VcType::from_shared(ty)),
            SharedExpr::Unary {
                operator, operand, ..
            } if operator == "!" => VcExpr::not(lower(operand)?),
            SharedExpr::Binary {
                operator,
                left,
                right,
                ..
            } => {
                let (l, r) = (lower(left)?, lower(right)?);
                match operator.as_str() {
                    "&&" => VcExpr::and(vec![l, r]),
                    "||" => VcExpr::or(vec![l, r]),
                    "==" => VcExpr::cmp(CmpOp::Eq, l, r),
                    "!=" => VcExpr::cmp(CmpOp::Ne, l, r),
                    "<" => VcExpr::cmp(CmpOp::Lt, l, r),
                    "<=" => VcExpr::cmp(CmpOp::Le, l, r),
                    ">" => VcExpr::cmp(CmpOp::Gt, l, r),
                    ">=" => VcExpr::cmp(CmpOp::Ge, l, r),
                    "+" | "-" => VcExpr::Arith {
                        op: if operator == "+" {
                            ArithOp::Add
                        } else {
                            ArithOp::Sub
                        },
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                        bits: None,
                        signed: true,
                        overflow: OverflowMode::NotApplicable,
                    },
                    _ => return Err(format!("unsupported transition operator {operator}")),
                }
            }
            SharedExpr::Convert {
                operand,
                ty: contracts_ir::SharedType::MathematicalInteger,
                ..
            } => lower(operand)?,
            _ => return Err("unsupported transition expression".into()),
        })
    }
    let env = contracts_sidecar::expectations::transition_env(e)?;
    let Binding::Transition { fairness, .. } = &e.binding else {
        return Err("expected a transition".into());
    };
    let parse = |p: &String| {
        lower(&parse_contract_expr(p, ClausePhase::Ensures, &env).map_err(|err| err.to_string())?)
    };
    let premises = e
        .assumptions
        .iter()
        .chain(fairness)
        .chain([&e.trigger])
        .map(parse)
        .collect::<Result<Vec<_>, _>>()?;
    let goal = parse(&e.property)?;
    let free = env
        .variables
        .iter()
        .map(|(k, t)| (k.clone(), VcType::from_shared(t)))
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut yes = None;
    let mut no = None;
    // Bound the search, never infer unsatisfiability from exhaustion.
    let samples = [0, 1, 2, -1, 3];
    let size = free.values().fold(1usize, |n, t| {
        n.saturating_mul(if t.is_bool() { 2 } else { samples.len() })
    });
    for mut i in 0..size.min(65536) {
        let mut model = ConcreteModel::new();
        for (name, ty) in &free {
            let value = if ty.is_bool() {
                let value = i % 2 == 1;
                i /= 2;
                ConcreteValue::Bool { value }
            } else {
                let value = samples[i % samples.len()];
                i /= samples.len();
                ConcreteValue::int(value)
            };
            model.values.insert(name.clone(), value);
        }
        match eval_vc_under_model(&premises, &goal, &free, &model) {
            ModelEvalOutcome::SatisfiesGoal => yes = Some(model.values),
            ModelEvalOutcome::ViolatesGoal => no = Some(model.values),
            _ => continue,
        }
        if yes.is_some() && no.is_some() {
            return Ok(json!({"satisfying":yes,"non_vacuity":no}));
        }
    }
    Err("missing satisfying or non-vacuity witness for transition".into())
}
