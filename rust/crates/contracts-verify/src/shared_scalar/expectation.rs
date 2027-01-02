//! Independent Rust scalar observations. The implication theorem quantifies
//! over the output, so a correct implementation cannot hide a weak contract.
use super::*;
use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_frontend_rust::ContractCastKind;
use contracts_schema::expectations::{Binding, Expectation};
use serde_json::{json, Value};

/// Arithmetic on unsigned operands is interpreted in mathematical integers.
/// Reject casts, partial operators and any implicit machine arithmetic here.
fn arithmetic(expr: &ContractExpr) -> bool {
    use ContractBinaryOp::*;
    match expr {
        ContractExpr::BoolLit { .. } | ContractExpr::Symbol { .. } => true,
        ContractExpr::IntLit { value, .. } => match value {
            IntLiteralValue::Signed(n) => u64::try_from(*n).is_ok(),
            IntLiteralValue::Unsigned(n) => u64::try_from(*n).is_ok(),
        },
        ContractExpr::Cast {
            kind: ContractCastKind::ToMath,
            expr,
            ..
        } => arithmetic(expr),
        ContractExpr::Unary {
            operator: ContractUnaryOp::Not,
            operand,
            ..
        } => arithmetic(operand),
        ContractExpr::Binary {
            operator,
            left,
            right,
            domain,
            ..
        } => {
            (matches!(operator, Eq | Ne | Lt | Le | Gt | Ge | And | Or | Implies)
                || (*domain == ContractDomain::Mathematical && matches!(operator, Add | Sub | Mul)))
                && arithmetic(left)
                && arithmetic(right)
        }
        _ => false,
    }
}

fn limit(t: &SharedType, signed: bool) -> Result<u128, String> {
    match t {
        SharedType::Bool { .. } => Ok(2),
        SharedType::Integer {
            bits: bits @ (8 | 16 | 32 | 64),
            signed: negative,
            source_type: Some(name),
            ..
        } if (!negative || signed)
            && *name == format!("{}{bits}", if *negative { "i" } else { "u" }) =>
        {
            Ok(1u128 << bits)
        }
        _ => Err(format!("unsupported scalar observation type {t:?}")),
    }
}

fn conjunction(terms: Vec<String>) -> String {
    if terms.is_empty() {
        "true".into()
    } else {
        terms
            .into_iter()
            .map(|s| format!("({s})"))
            .collect::<Vec<_>>()
            .join(" && ")
    }
}

#[derive(Serialize)]
struct Claims {
    activation: Vec<ContractExpr>,
    requires: Vec<ContractExpr>,
    ensures: Vec<ContractExpr>,
    property: ContractExpr,
}

impl Claims {
    fn parse(unit: &SharedVerificationUnit, e: &Expectation) -> Result<Self, String> {
        let env = ContractTypeEnv::from_shared_signature(&unit.parameters, &unit.return_type, None)
            .map_err(|err| err.to_string())?;
        let clause = |s: &String, phase| {
            let expr = parse_rust_contract_expr(s, &env, phase).map_err(|err| err.to_string())?;
            if expr.ty() != &ContractType::Bool
                || (matches!(e.binding, Binding::RustScalar { .. }) && !arithmetic(&expr))
            {
                return Err(format!("unsupported Rust observation clause {s}"));
            }
            Ok(expr)
        };
        let pre = |s: &String| clause(s, RustContractPhase::Requires);
        let post = |s: &String| clause(s, RustContractPhase::Ensures);
        Ok(Self {
            activation: e
                .assumptions
                .iter()
                .chain([&e.trigger])
                .map(pre)
                .collect::<Result<_, _>>()?,
            requires: unit
                .contract
                .requires
                .iter()
                .map(pre)
                .collect::<Result<_, _>>()?,
            ensures: unit
                .contract
                .ensures
                .iter()
                .map(post)
                .collect::<Result<_, _>>()?,
            property: post(&e.property)?,
        })
    }
}

/// This search only selects a concrete rejection witness. A successful proof
/// checks that witness in the kernels and never samples for implication.
fn witness(
    unit: &SharedVerificationUnit,
    clauses: &Claims,
    inputs: &BTreeMap<String, i128>,
    output_limit: u128,
) -> Result<(i128, i128), String> {
    let mut env = inputs.clone();
    let holds = |expr: &ContractExpr, env: &BTreeMap<String, i128>| {
        eval_rust_contract_expr(expr, env)
            .map(|v| v == 1)
            .map_err(|err| err.to_string())
    };
    for c in &clauses.activation {
        if !holds(c, &env)? {
            return Err(format!(
                "Rust activation does not reach the trigger at {env:?}"
            ));
        }
    }
    for c in &clauses.requires {
        if !holds(c, &env)? {
            return Err(format!("trigger outside the contract domain at {env:?}"));
        }
    }
    let actual = evaluate_shared_expr(unit.body.as_ref().ok_or("missing body")?, &env)
        .map_err(|err| err.to_string())?;
    if !(0..output_limit as i128).contains(&actual) {
        return Err("result outside machine range".into());
    }
    env.insert("result".into(), actual);
    for c in clauses.ensures.iter().chain([&clauses.property]) {
        if !holds(c, &env)? {
            return Err(format!("MIR counterexample to Rust observation at {env:?}"));
        }
    }
    let end = output_limit as i128 - 1;
    for changed in [0, end, actual - 1, actual + 1] {
        if !(0..=end).contains(&changed) || changed == actual {
            continue;
        }
        env.insert("result".into(), changed);
        if !holds(&clauses.property, &env)? {
            return Ok((actual, changed));
        }
    }
    Err("no non-vacuity witness at Rust activation".into())
}

pub struct Build<'a> {
    pub profile: &'a str,
    pub inventory: &'a str,
    pub termination: Option<&'a str>,
}

pub struct Observation {
    pub evidence: Value,
    pub witnesses_proved: bool,
    pub implication_proved: bool,
    pub mutation_detected: bool,
    pub transition_detected: bool,
    pub gaps: Vec<String>,
}

fn check(project: &AnTTProjectInput) -> Result<AnTTReceipt, String> {
    let receipt = AnTTRunner::discover()
        .and_then(|r| r.verify_project(project))
        .map_err(|err| err.to_string())?;
    check_scalar_receipt(&receipt, project).map_err(|err| err.to_string())?;
    if receipt.verdict != DualKernelVerdict::Passed {
        return Err(format!("dual-kernel result {:?}", receipt.verdict));
    }
    Ok(receipt)
}

fn theorem(
    project: &mut AnTTProjectInput,
    key: &str,
    role: &str,
    arguments: &[String],
    hyps: &[String],
    goal: String,
) -> Result<(), String> {
    let name = format!("expectation_{role}_{key}");
    let binders = arguments
        .iter()
        .map(|s| format!("({s} : ℕ) → "))
        .collect::<String>();
    let premises = hyps.iter().map(|s| format!("{s} → ")).collect::<String>();
    let vars = arguments
        .iter()
        .cloned()
        .chain((0..hyps.len()).map(|i| format!("h{i}")))
        .collect::<Vec<_>>()
        .join(" ");
    let proof = if arguments.is_empty() && hyps.is_empty() {
        "refl"
    } else {
        "grind"
    };
    project
        .files
        .get_mut("src/Lib.antt")
        .ok_or("missing scalar program")?
        .push_str(&format!(
            "\npub {name} : {binders}{premises}({goal}) ≡ true\n{name} {vars} = {proof}\n"
        ));
    project.show_theorem(format!("obligations.{name}"));
    Ok(())
}

/// The coverage gate supplies a successfully verified live rustc definition.
/// Witnesses, the domain and implication have distinct theorem requests. An
/// optional universal control checks all different well-typed outputs.
pub fn verify(
    unit: &SharedVerificationUnit,
    e: &Expectation,
    build: Build<'_>,
    inputs: &BTreeMap<String, i128>,
    prove: bool,
    mutate: bool,
) -> Result<Observation, String> {
    let Build {
        profile,
        inventory,
        termination,
    } = build;
    let scalar = matches!(&e.binding, Binding::RustScalar { .. });
    if unit.language != SharedLanguage::Rust
        || !matches!(
            &e.binding,
            Binding::RustScalar { .. } | Binding::RustBoolean { .. }
        )
        || unit.parameters.len() != inputs.len()
        || unit.contract.ensures.is_empty()
    {
        return Err("invalid Rust observation".into());
    }
    let mut names = BTreeMap::new();
    let mut args = vec![];
    let mut values = vec![];
    let mut ranges = vec![];
    let mut witness_bounds = vec![];
    for (i, p) in unit.parameters.iter().enumerate() {
        let n = format!("p{i}");
        let upper = limit(&p.ty, !scalar)?;
        let value = inputs
            .get(&p.name)
            .ok_or_else(|| format!("missing input {}", p.name))?;
        let value = match p.ty {
            SharedType::Integer { bits, signed, .. } => {
                encode_machine_bits(*value, bits, signed).map_err(|err| err.to_string())?
            }
            _ if matches!(value, 0 | 1) => *value as u128,
            _ => return Err(format!("invalid Boolean input {}", p.name)),
        };
        args.push(n.clone());
        values.push(value.to_string());
        ranges.push(format!("{n} < {upper}"));
        witness_bounds.push(format!("(ltb {value} {upper})"));
        names.insert(p.name.clone(), n);
    }
    let upper = limit(&unit.return_type, false)?;
    let claims = Claims::parse(unit, e)?;
    let (actual, changed) = witness(unit, &claims, inputs, upper)?;
    let term = |expr: &ContractExpr| {
        translate_rust_contract_expr_to_antt(expr, &names, "observed")
            .map_err(|err| err.to_string())
    };
    let terms = |clauses: &[ContractExpr]| {
        clauses
            .iter()
            .map(term)
            .collect::<Result<Vec<_>, _>>()
            .map(conjunction)
    };
    let activation = terms(&claims.activation)?;
    let requires = terms(&claims.requires)?;
    let ensures = terms(&claims.ensures)?;
    let property = term(&claims.property)?;
    let key = canonical_json_sha256(&(
        profile,
        inventory,
        termination,
        &unit.fingerprint,
        e,
        inputs,
    ))
    .map_err(|e| e.to_string())?;
    let mut project = generate_shared_scalar_artifacts(unit)
        .map_err(|e| e.to_string())?
        .project;
    let arrows = "ℕ → ".repeat(args.len());
    let params = args.join(" ");
    let vals = values.join(" ");
    let bounds = if ranges.is_empty() {
        "true".into()
    } else {
        witness_bounds.join(" && ")
    };
    let source = format!(
        "
abbrev pub active : {arrows}Bool
active {params} = {activation}

abbrev pub admissible : {arrows}Bool
admissible {params} = {requires}

abbrev pub guarantee : {arrows}ℕ → Bool
guarantee {params} observed = {ensures}

abbrev pub required : {arrows}ℕ → Bool
required {params} observed = {property}
"
    );
    project
        .files
        .get_mut("src/Lib.antt")
        .ok_or("missing scalar program")?
        .push_str(&source);
    theorem(
        &mut project,
        &key,
        "reachable",
        &[],
        &[],
        format!("{bounds} && (active {vals}) && (admissible {vals})"),
    )?;
    let consistent = format!(
        "(safe {vals}) && (eqb (source {vals}) {actual}) && (ltb {actual} {upper}) \
         && (guarantee {vals} {actual}) && (required {vals} {actual})"
    );
    theorem(&mut project, &key, "consistent", &[], &[], consistent)?;
    let rejection = format!(
        "(ltb {changed} {upper}) && (not (eqb {actual} {changed})) && (not (required {vals} {changed}))"
    );
    theorem(&mut project, &key, "nonvacuous", &[], &[], rejection)?;
    let witnesses = check(&project)
        .map_err(|reason| format!("Rust witness for {} failed: {reason}", unit.id))?;
    let mut result = Observation {
        witnesses_proved: true,
        implication_proved: false,
        mutation_detected: false,
        transition_detected: false,
        gaps: vec![],
        evidence: json!({
            "unit_sha256":unit.fingerprint, "inventory_sha256":inventory, "profile":profile, "typed":claims,
            "input_sha256":key, "witness":{"input":inputs,"result":actual,"rejected_result":changed},
            "witness_receipt":witnesses,
        }),
    };
    let response = match &e.binding {
        Binding::RustScalar {
            response: Some(response),
            ..
        } => {
            response::validate(unit, e, response, termination)?;
            Some(response)
        }
        _ => None,
    };
    if !prove {
        return Ok(result);
    }
    ranges.push(format!("(active {params}) ≡ true"));
    theorem(
        &mut project,
        &key,
        "domain",
        &args,
        &ranges,
        format!("admissible {params}"),
    )?;
    // Retain a separate checkpoint to distinguish a trigger outside the
    // contract domain from a genuine contract-to-requirement proof failure.
    let domain = project.clone();
    args.push("observed".into());
    ranges.push(format!("observed < {upper}"));
    ranges.push(format!("(admissible {params}) ≡ true"));
    ranges.push(format!("(guarantee {params} observed) ≡ true"));
    theorem(
        &mut project,
        &key,
        "implication",
        &args,
        &ranges,
        format!("required {params} observed"),
    )?;
    match check(&project) {
        Ok(receipt) => {
            result.implication_proved = true;
            result.evidence["receipt"] = json!(receipt);
        }
        Err(reason) => {
            match check(&domain) {
                Ok(receipt) => {
                    result.evidence["domain_receipt"] = json!(receipt);
                    result.gaps.push(format!(
                        "Rust contract implication unproved for {}: {reason}",
                        unit.id
                    ));
                }
                Err(domain_error) => {
                    result.gaps.push(format!(
                        "Rust trigger domain unproved for {}: {domain_error}",
                        unit.id
                    ));
                }
            }
            return Ok(result);
        }
    }
    if scalar && mutate {
        // Remove the guarantee. Otherwise the contract itself might exclude
        // the mutation, letting a weak independent requirement pass.
        ranges.pop();
        ranges.push(format!("(required {params} observed) ≡ true"));
        theorem(
            &mut project,
            &key,
            "distinguishes_outputs",
            &args,
            &ranges,
            format!("eqb observed (source {params})"),
        )?;
        match check(&project) {
            Ok(receipt) => {
                result.mutation_detected = true;
                result.evidence["output_mutation"] = json!({"detected":true,"receipt":receipt});
            }
            Err(reason) => {
                result.evidence["output_mutation"] = json!({"detected":false,"reason":reason});
                result.gaps.push(format!(
                    "Rust output mutation unproved for {}: {reason}",
                    unit.id
                ));
            }
        }
    }
    if let Some(response) = response {
        match response::prove(&mut project, unit, response, &key, termination) {
            Ok(evidence) => {
                result.transition_detected = mutate;
                result.evidence["response"] = evidence;
            }
            Err(reason) => {
                result.implication_proved = false;
                result
                    .gaps
                    .push(format!("Rust response unproved for {}: {reason}", unit.id));
            }
        }
    }
    Ok(result)
}

mod response;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_total_mathematical_operations_are_observable() {
        let mut env = ContractTypeEnv::new(None);
        env.insert_symbol("x", ContractType::integer(8, false, "u8"));
        env.set_result_type(ContractType::integer(8, false, "u8"));
        let admitted = |s| {
            parse_rust_contract_expr(s, &env, RustContractPhase::Ensures)
                .is_ok_and(|expr| arithmetic(&expr))
        };
        assert!(admitted("result == 1 + x"));
        assert!(admitted("result == x * x - 1"));
        assert!(!admitted("result == x / x"));
        assert!(!admitted("result == x % x"));
        assert!(!admitted("result == (x as u16)"));
        assert!(!admitted("result == (x & 1)"));
    }
}
