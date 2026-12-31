//! Exhaustive observations of pure Boolean functions from joint rustc builds.
//! The proof of the attached contract must already have passed both kernels.
use super::*;
use contracts_frontend_rust::{
    parse_rust_contract_expr, ContractExpr, ContractPhase, ContractType, ContractTypeEnv,
    SharedExpr, SharedLanguage, SharedType, SharedVerificationUnit,
};
use contracts_schema::{canonical_json_sha256, ProofStatus};
use contracts_verify::{evaluate_contract_clause, evaluate_shared_expr, expectations::ScalarCheck};

pub(crate) type Units = BTreeMap<String, BTreeMap<String, (SharedVerificationUnit, ProofStatus)>>;

fn predicate(expr: &ContractExpr) -> bool {
    use ContractExpr::*;
    expr.ty() == &ContractType::Bool
        && match expr {
            BoolLit { .. } | Symbol { .. } => true,
            Unary { operand, .. } => predicate(operand),
            Binary { left, right, .. } => predicate(left) && predicate(right),
            _ => false,
        }
}

fn boolean_body(expr: &SharedExpr) -> bool {
    use SharedExpr::*;
    matches!(expr.ty(), SharedType::Bool { .. })
        && match expr {
            Literal { value, .. } => value.is_boolean(),
            Parameter { .. } => true,
            Unary { operand, .. } => boolean_body(operand),
            Binary {
                left,
                right,
                requires,
                outcomes,
                ..
            } => {
                requires.is_empty()
                    && outcomes.is_empty()
                    && boolean_body(left)
                    && boolean_body(right)
            }
            Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => boolean_body(condition) && boolean_body(then_expr) && boolean_body(else_expr),
            _ => false,
        }
}

pub(super) fn check(
    root: &Path,
    units: Option<&Units>,
    e: &Expectation,
    profile: &str,
    prove: bool,
    mutate: bool,
) -> Result<(ScalarCheck, bool, usize, usize), String> {
    let Binding::RustBoolean {
        source,
        qualified_name,
        parameters,
        targets,
    } = &e.binding
    else {
        return Err("missing Rust binding".into());
    };
    let target = targets
        .get(profile)
        .ok_or("missing reviewed rustc identity")?;
    let (unit, status) = units
        .and_then(|all| all.get(profile))
        .and_then(|m| m.get(target))
        .ok_or("requires a passing live Rust library proof of the exact Boolean definition")?;
    unit.validate().map_err(|e| e.to_string())?;
    let body = unit.body.as_ref().ok_or("missing Rust body")?;
    if unit.language != SharedLanguage::Rust
        || unit.id != *target
        || unit.qualified_name != *qualified_name
        || unit.source.begin.file != *source
        || parameters.len() > 10
        || !unit.parameters.iter().map(|p| &p.name).eq(parameters)
        || !matches!(unit.return_type, SharedType::Bool { .. })
        || !unit
            .parameters
            .iter()
            .all(|p| matches!(p.ty, SharedType::Bool { .. }) && p.source_type == "bool")
        || !boolean_body(body)
        || !unit.contract.modifies.is_empty()
        || !unit.contract.invariants.is_empty()
        || !unit.contract.assumptions.is_empty()
        || unit.contract.ensures.is_empty()
    {
        return Err("unsupported Rust scalar or mismatched signature, source or target".into());
    }
    // Reject stale or macro-remapped spans even if an ID remains stable.
    let path = contracts_schema::strict_contained_path(root, source).map_err(|e| e.to_string())?;
    let bytes = contracts_schema::read_regular_bytes(&path).map_err(|e| e.to_string())?;
    let span = unit.source.begin.offset as usize..unit.source.end.offset as usize;
    if !bytes
        .get(span)
        .is_some_and(|text| contracts_schema::sha256_bytes(text) == unit.source_sha256)
    {
        return Err("Rust source bytes changed or declaration span is not direct".into());
    }
    let types = ContractTypeEnv::from_shared_signature(&unit.parameters, &unit.return_type, None)
        .map_err(|err| err.to_string())?;
    let inputs = e
        .assumptions
        .iter()
        .chain([&e.trigger])
        .chain(&unit.contract.requires);
    let outputs = unit.contract.ensures.iter().chain([&e.property]);
    for (text, phase) in inputs
        .map(|s| (s, ContractPhase::Requires))
        .chain(outputs.map(|s| (s, ContractPhase::Ensures)))
    {
        let expr = parse_rust_contract_expr(text, &types, phase).map_err(|err| err.to_string())?;
        if !predicate(&expr) {
            return Err(format!("unsupported Boolean clause {text}"));
        }
    }
    let mut rows = vec![];
    let mut controls = vec![];
    let mut detected = 0;
    let mut non_vacuous = false;
    for bits in 0..(1usize << parameters.len()) {
        let mut env: BTreeMap<_, _> = parameters
            .iter()
            .enumerate()
            .map(|(i, name)| (name.clone(), ((bits >> i) & 1) as i128))
            .collect();
        let pre = |text: &String| {
            evaluate_contract_clause(unit, text, false, &env).map_err(|err| err.to_string())
        };
        if !pre(&e.trigger)?
            || !e
                .assumptions
                .iter()
                .map(pre)
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .all(|v| v)
        {
            continue;
        }
        for clause in &unit.contract.requires {
            if !pre(clause)? {
                return Err(format!("trigger outside the contract domain at {env:?}"));
            }
        }
        let actual = evaluate_shared_expr(body, &env).map_err(|err| err.to_string())?;
        if !matches!(actual, 0 | 1) {
            return Err("non-Boolean evaluation".into());
        }
        let mut rejected = false;
        for result in [actual, 1 - actual] {
            env.insert("result".into(), result);
            let post = |text: &String| {
                evaluate_contract_clause(unit, text, true, &env).map_err(|err| err.to_string())
            };
            let mut consistent = true;
            for clause in &unit.contract.ensures {
                consistent &= post(clause)?;
            }
            let property = post(&e.property)?;
            if result == actual && !consistent {
                return Err(format!("contract contradicted by MIR at {env:?}"));
            }
            if consistent && !property {
                return Err(format!("contract permits counterexample {env:?}"));
            }
            if result != actual {
                rejected = !property;
            }
        }
        env.remove("result");
        non_vacuous |= rejected;
        rows.push(json!({"input":env,"result":actual}));
        if mutate {
            // Each possible single-row change in the triggered truth table
            // is a distinct behavioral control. No source edit is claimed.
            detected += usize::from(rejected);
            controls.push(json!({"input":env,"mutated_result":1-actual,"detected":rejected}));
        }
    }
    if rows.is_empty() {
        return Err("unreachable Rust trigger".into());
    }
    if !non_vacuous {
        return Err("vacuous Rust observation".into());
    }
    let body_hash = canonical_json_sha256(body).map_err(|err| err.to_string())?;
    let required = controls.len();
    let check = ScalarCheck {
        satisfiable: true,
        non_vacuous,
        implication_proved: prove,
        source_proved: prove,
        evidence: json!({"target":target,"source_sha256":unit.source_sha256,"body_sha256":body_hash,
            "status":status, "contract":unit.contract, "rows":rows,"single_row_controls":controls}),
        ..Default::default()
    };
    Ok((
        check,
        *status == ProofStatus::Conditional,
        required,
        detected,
    ))
}
