//! Inventory validation and review bindings. Evidence changes invalidate approval.
use crate::{parse_contract_expr, ClausePhase, ContractEnv};
use contracts_ir::SharedType;
use contracts_schema::{
    canonical_json_sha256, expectations::*, read_regular_to_string, sha256_file,
    strict_contained_path,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

pub fn inventory(root: &Path) -> Result<Inventory, String> {
    let path = strict_contained_path(root, MANIFEST).map_err(|e| e.to_string())?;
    let data = read_regular_to_string(&path).map_err(|e| e.to_string())?;
    let inv: Inventory = serde_json::from_str(&data).map_err(|e| e.to_string())?;
    let mut ids = BTreeSet::new();
    if inv.expectations.is_empty()
        || inv.repository.split('/').count() != 2
        || inv.repository.split('/').any(|p| {
            p.is_empty()
                || p == ".."
                || !p
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b))
        })
    {
        return Err("invalid repository or empty expectation inventory".into());
    }
    for e in &inv.expectations {
        if !ids.insert(&e.id)
            || [&e.id, &e.behavior, &e.trigger, &e.property]
                .iter()
                .any(|v| v.trim().is_empty())
            || e.profiles.is_empty()
            || e.evidence.is_empty()
        {
            return Err(format!("incomplete or duplicate expectation {}", e.id));
        }
        for list in [
            &e.profiles,
            &e.evidence,
            &e.required_mutations,
            &e.assumptions,
            &e.exclusions,
        ] {
            if list.iter().any(|v| v.trim().is_empty())
                || list.iter().collect::<BTreeSet<_>>().len() != list.len()
            {
                return Err(format!("empty or duplicate entry in {}", e.id));
            }
        }
    }
    Ok(inv)
}

pub fn digest(root: &Path, repo: &str, e: &Expectation) -> Result<String, String> {
    let mut graph = BTreeMap::new();
    for file in review_files(e) {
        if file == MANIFEST
            || matches!(&e.binding, Binding::Function{source,sidecar,..} if file==source || file==sidecar)
        {
            return Err(format!("{} requires independent evidence", e.id));
        }
        let p = strict_contained_path(root, file).map_err(|err| err.to_string())?;
        graph.insert(file, sha256_file(&p).map_err(|err| err.to_string())?);
    }
    let identity = if let Binding::Function { sidecar, .. } = &e.binding {
        let path = strict_contained_path(root, sidecar).map_err(|err| err.to_string())?;
        let text = read_regular_to_string(&path).map_err(|err| err.to_string())?;
        Some(function_identity(e, &text)?)
    } else {
        None
    };
    canonical_json_sha256(&(repo, e, graph, identity)).map_err(|err| err.to_string())
}

/// The reviewed API stays stable when a body moves within the same file.
/// A target ID alone does not identify the function or name its arguments.
pub fn function_identity(e: &Expectation, text: &str) -> Result<String, String> {
    let Binding::Function {
        source,
        sidecar,
        target_id,
    } = &e.binding
    else {
        return Err("expected a function binding".into());
    };
    let sc =
        crate::parse_sidecar_str(sidecar, text, Some(source)).map_err(|err| err.to_string())?;
    let mut bindings = BTreeMap::new();
    for profile in &e.profiles {
        let (target, _) = sc
            .target_review(target_id, profile)
            .map_err(|err| err.to_string())?;
        let bind = &target.bind;
        if &bind.owner.file != source {
            return Err(format!("wrong source for {target_id}"));
        }
        bindings.insert(
            profile,
            (
                &target.qualified_name,
                &target.selector,
                &bind.canonical_signature,
                &bind.qualifiers,
                &bind.ownership,
                &bind.template_context,
                &bind.template_parameters,
                &target.stub.return_type,
                &target.stub.params,
            ),
        );
    }
    canonical_json_sha256(&bindings).map_err(|err| err.to_string())
}

pub fn transition_env(e: &Expectation) -> Result<ContractEnv, String> {
    let Binding::Transition {
        variables,
        operations,
        fairness,
    } = &e.binding
    else {
        return Err("expected transition".into());
    };
    if operations.iter().collect::<BTreeSet<_>>().len() != operations.len()
        || fairness.iter().collect::<BTreeSet<_>>().len() != fairness.len()
        || operations.is_empty()
        || variables.is_empty()
        || operations
            .iter()
            .chain(fairness)
            .any(|v| v.trim().is_empty())
    {
        return Err("missing transition scope".into());
    }
    let mut env = ContractEnv::default();
    for (name, ty) in variables {
        env.variables.insert(
            name.clone(),
            match ty {
                Sort::Integer => SharedType::MathematicalInteger,
                Sort::Bool => SharedType::bool_type(),
            },
        );
    }
    for p in e
        .assumptions
        .iter()
        .chain([&e.trigger, &e.property])
        .chain(fairness)
    {
        let expr =
            parse_contract_expr(p, ClausePhase::Ensures, &env).map_err(|err| err.to_string())?;
        if !matches!(expr.ty(), SharedType::Bool { .. }) {
            return Err(format!("non-boolean predicate {p}"));
        }
    }
    Ok(env)
}

pub fn review_files(e: &Expectation) -> impl Iterator<Item = &String> {
    e.evidence.iter().chain(
        e.required_mutations
            .iter()
            .filter(|_| matches!(e.binding, Binding::Function { .. })),
    )
}

/// Discover independently attributed clauses before looking for a matching
/// expectation. The matches are review leads and never source proof evidence.
pub fn discover(
    root: &Path,
    project: &contracts_schema::ProjectConfig,
) -> Result<Vec<serde_json::Value>, String> {
    let files = crate::scanner::scan_files(
        root,
        &crate::ScanOptions {
            source_roots: project.source_roots.clone(),
            exclude_prefixes: project.exclude_prefixes.clone(),
            paths: Vec::new(),
            sidecar_root: None,
        },
    )
    .map_err(|err| err.to_string())?;
    let mut candidates = Vec::new();
    for file in files {
        for t in &file.target_blocks {
            if !t.provenance.is_some_and(|p| p.is_independent()) || t.ensures().is_empty() {
                continue;
            }
            candidates.push(serde_json::json!({
                "provenance":t.provenance,"source":file.source_relpath,"sidecar":file.relpath,
                "sidecar_sha256":file.sha256,"binding":t.bind,"profiles":t.effective_profiles,
                "requires":t.requires(),"ensures":t.ensures(),
            }));
        }
    }
    Ok(candidates)
}

/// Flag directly contradictory observations over the same transition scope.
/// This check is deliberately incomplete. No consistency credit follows from
/// failing to find a pair.
pub fn conflicting_transitions(inv: &Inventory) -> Result<Vec<String>, String> {
    use contracts_ir::SharedExpr;
    let mut results = vec![];
    let mut seen = Vec::new();
    for e in &inv.expectations {
        if !matches!(e.binding, Binding::Transition { .. }) {
            continue;
        }
        let env = transition_env(e)?;
        let property = parse_contract_expr(&e.property, ClausePhase::Ensures, &env)
            .map_err(|err| err.to_string())?;
        let opposite = |a: &SharedExpr, b: &SharedExpr| matches!(a,SharedExpr::Unary{operator,operand,..} if operator=="!" && operand.as_ref()==b);
        for &(prior, ref observation) in &seen {
            let prior: &Expectation = prior;
            if prior.binding == e.binding
                && prior.trigger == e.trigger
                && prior.assumptions == e.assumptions
                && prior.profiles.iter().any(|p| e.profiles.contains(p))
                && (opposite(&property, observation) || opposite(observation, &property))
            {
                results.push(format!(
                    "conflicting observations {} and {}",
                    prior.id, e.id
                ));
            }
        }
        seen.push((e, property));
    }
    Ok(results)
}
