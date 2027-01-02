//! Scalar and transactional observations from joint rustc builds.
//! The proof of the attached contract must already have passed both kernels.
use super::*;
use contracts_frontend_rust::{
    parse_rust_contract_expr, ContractBinaryOp, ContractCastKind, ContractExpr, ContractPhase,
    ContractType, ContractTypeEnv, SharedExpr, SharedLanguage, SharedParameter, SharedType,
    SharedVerificationUnit,
};
use contracts_schema::{canonical_json_sha256, ProofStatus};
use contracts_verify::{evaluate_contract_clause, evaluate_shared_expr, expectations::ScalarCheck};

#[derive(Clone, Debug)]
pub(crate) struct LiveScalar {
    pub unit: SharedVerificationUnit,
    pub status: ProofStatus,
    pub termination: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct LiveDefinitions {
    pub inventory: String,
    pub targets: BTreeMap<String, (String, String, ProofStatus)>,
    pub scalars: BTreeMap<String, LiveScalar>,
    pub transactions: BTreeMap<String, contracts_verify::rust_mir::functional::Rollback>,
}

pub(crate) type Units = BTreeMap<String, LiveDefinitions>;

/// The candidate inventory must not define its own denominator. Include
/// unannotated and unsupported Rust bodies observed by the compiler too.
pub(super) fn discover(
    units: Option<&Units>,
    candidates: &[Expectation],
    stage: Stage,
    out: &mut Assessment,
) {
    let Some(units) = units.filter(|_| matches!(stage, Stage::Inventory | Stage::Verify)) else {
        return;
    };
    for (profile, defs) in units {
        let mut links = BTreeMap::<_, Vec<_>>::new();
        for e in candidates {
            let targets = match &e.binding {
                Binding::RustBoolean { targets, .. }
                | Binding::RustScalar { targets, .. }
                | Binding::RustRollback { targets, .. } => targets,
                _ => continue,
            };
            if let Some(id) = targets.get(profile) {
                links.entry(id).or_default().push(&e.id);
            }
        }
        for (target, (name, file, status)) in &defs.targets {
            let related = links.get(target).map_or(&[][..], Vec::as_slice);
            let available =
                defs.scalars.contains_key(target) || defs.transactions.contains_key(target);
            out.discovered.push(json!({
                "kind":"rust-definition","profile":profile,"target":target,
                "qualified_name":name,"source":file,"source_status":status,
                "inventory_sha256":defs.inventory,"related_expectations":related,
                "has_checked_input":available
            }));
            if stage == Stage::Verify && related.is_empty() {
                out.gaps
                    .push(format!("{profile} {target} {name} has no Rust expectation"));
            }
        }
    }
}

/// Replacing each distinct integer by its rank preserves every accepted
/// integer comparison, and therefore every Boolean expression built from
/// them. Conversely every such rank vector is realizable even for i8.
/// Include ties, but discard vectors with gaps (duplicate orderings).
fn order_types(n: usize) -> Vec<Vec<i128>> {
    (0..n.pow(n as u32))
        .map(|mut code| {
            (0..n)
                .map(|_| {
                    let rank = code % n;
                    code /= n;
                    rank as i128
                })
                .collect::<Vec<_>>()
        })
        .filter(|ranks| ranks.iter().all(|&r| r == 0 || ranks.contains(&(r - 1))))
        .collect()
}

struct Inputs<'a> {
    bools: Vec<&'a str>,
    integers: Vec<&'a str>,
    signed: bool,
}

impl<'a> Inputs<'a> {
    fn new(parameters: &'a [SharedParameter]) -> Result<Self, String> {
        let mut bools = vec![];
        let mut integers = vec![];
        let mut integer_type = None;
        for p in parameters {
            match &p.ty {
                SharedType::Bool { .. } if p.source_type == "bool" => bools.push(p.name.as_str()),
                SharedType::Integer {
                    bits: 8 | 16 | 32 | 64,
                    source_type: Some(name),
                    ..
                } if *name == p.source_type && !name.ends_with("size") => {
                    if integers.len() >= 4 || integer_type.is_some_and(|ty| ty != &p.ty) {
                        return Err("expected at most four integers of one fixed-width type".into());
                    }
                    integer_type = Some(&p.ty);
                    integers.push(p.name.as_str());
                }
                _ => return Err("unsupported Rust predicate input".into()),
            }
        }
        let signed = matches!(integer_type, Some(SharedType::Integer { signed: true, .. }));
        Ok(Self {
            bools,
            integers,
            signed,
        })
    }

    fn rows(&self, zero: bool) -> impl Iterator<Item = BTreeMap<String, i128>> + '_ {
        // When zero is observed, include it as one more ordered value.
        // Shift all ranks to place its rank at 0. Unsigned inputs cannot
        // precede that rank. All representatives lie in -4..=4.
        order_types(self.integers.len() + usize::from(zero))
            .into_iter()
            .filter_map(move |mut ranks| {
                if zero {
                    let origin = ranks.pop()?;
                    if !self.signed && origin != 0 {
                        return None;
                    }
                    for rank in &mut ranks {
                        *rank -= origin;
                    }
                }
                Some(ranks)
            })
            .flat_map(move |ranks| {
                (0..1usize << self.bools.len()).map(move |bits| {
                    self.bools
                        .iter()
                        .enumerate()
                        .map(|(i, name)| (name.to_string(), ((bits >> i) & 1) as i128))
                        .chain(
                            self.integers
                                .iter()
                                .zip(&ranks)
                                .map(|(name, &rank)| (name.to_string(), rank)),
                        )
                        .collect()
                })
            })
    }
}

// The parser promotes integer operands to mathematical integers by default.
// This conversion preserves order. A machine cast or arithmetic need not.
fn integer_operand(expr: &ContractExpr, zero: &mut bool) -> bool {
    let inner = match expr {
        ContractExpr::Cast {
            kind: ContractCastKind::ToMath,
            expr,
            ..
        } => expr.as_ref(),
        _ => expr,
    };
    match inner {
        ContractExpr::Symbol {
            ty: ContractType::Integer { .. },
            ..
        } => true,
        ContractExpr::IntLit { value, .. } if value.is_zero() => {
            *zero = true;
            true
        }
        _ => false,
    }
}

fn mir_integer_operand(expr: &SharedExpr, zero: &mut bool) -> bool {
    match expr {
        SharedExpr::Parameter { .. } => true,
        SharedExpr::Literal { value, .. } if value.as_i64() == Some(0) => {
            *zero = true;
            true
        }
        _ => false,
    }
}

fn predicate(expr: &ContractExpr, zero: &mut bool) -> bool {
    use ContractBinaryOp::{Eq, Ge, Gt, Le, Lt, Ne};
    use ContractExpr::*;
    expr.ty() == &ContractType::Bool
        && match expr {
            BoolLit { .. } | Symbol { .. } => true,
            Unary { operand, .. } => predicate(operand, zero),
            Binary {
                operator: Eq | Ne | Lt | Le | Gt | Ge,
                left,
                right,
                ..
            } if left.ty() != &ContractType::Bool => {
                integer_operand(left, zero) && integer_operand(right, zero)
            }
            Binary { left, right, .. } => predicate(left, zero) && predicate(right, zero),
            _ => false,
        }
}

fn boolean_body(expr: &SharedExpr, zero: &mut bool) -> bool {
    use SharedExpr::*;
    matches!(expr.ty(), SharedType::Bool { .. })
        && match expr {
            Literal { value, .. } => value.is_boolean(),
            Parameter { .. } => true,
            Unary { operand, .. } => boolean_body(operand, zero),
            Binary {
                operator,
                left,
                right,
                requires,
                outcomes,
                ..
            } => {
                requires.is_empty()
                    && outcomes.as_slice() == [contracts_frontend_rust::OutcomeKind::Normal]
                    && if matches!(left.ty(), SharedType::Integer { .. }) {
                        matches!(operator.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=")
                            && left.ty() == right.ty()
                            && mir_integer_operand(left, zero)
                            && mir_integer_operand(right, zero)
                    } else {
                        boolean_body(left, zero) && boolean_body(right, zero)
                    }
            }
            Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                boolean_body(condition, zero)
                    && boolean_body(then_expr, zero)
                    && boolean_body(else_expr, zero)
            }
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
    table: Option<&contracts_schema::config::RustPredicateTable>,
) -> Result<(ScalarCheck, bool, usize, usize), String> {
    let definitions = units.and_then(|all| all.get(profile))
        .ok_or("requires a passing live Rust library proof of the exact Boolean or integer definition or transaction")?;
    let inventory = &definitions.inventory;
    if let Binding::RustRollback { targets, .. } = &e.binding {
        if table.is_some() {
            return Err("a rollback binding cannot replace a required Boolean table".into());
        }
        let target = targets
            .get(profile)
            .ok_or("missing reviewed rustc identity")?;
        let tx = definitions.transactions.get(target).ok_or_else(|| {
            format!("requires checked Rust rollback and termination proofs for {target}")
        })?;
        let checked = tx.verify(root, e, profile, inventory, prove, mutate)?;
        let controls = if mutate { 2 } else { 0 };
        return Ok((checked, false, controls, controls));
    }
    let (source, qualified_name, parameters, targets, activation) = match &e.binding {
        Binding::RustBoolean {
            source,
            qualified_name,
            parameters,
            targets,
        } => (source, qualified_name, parameters, targets, None),
        Binding::RustScalar {
            source,
            qualified_name,
            parameters,
            targets,
            activation,
            ..
        } => (
            source,
            qualified_name,
            parameters,
            targets,
            Some(activation),
        ),
        _ => return Err("missing Rust binding".into()),
    };
    let target = targets
        .get(profile)
        .ok_or("missing reviewed rustc identity")?;
    let LiveScalar {
        unit,
        status,
        termination,
    } = definitions.scalars.get(target).ok_or(
        "requires a passing live Rust library proof of the exact Boolean or integer definition",
    )?;
    unit.validate().map_err(|e| e.to_string())?;
    let body = unit.body.as_ref().ok_or("missing Rust body")?;
    let mut zero = false;
    if unit.language != SharedLanguage::Rust
        || unit.id != *target
        || unit.qualified_name != *qualified_name
        || unit.source.begin.file != *source
        || unit.parameters.iter().any(|p| match &p.ty {
            SharedType::Bool { .. } => p.source_type != "bool",
            SharedType::Integer {
                source_type: Some(ty),
                ..
            } => ty != &p.source_type,
            _ => true,
        })
        || parameters.len() > 10
        || !unit.parameters.iter().map(|p| &p.name).eq(parameters)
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
    let response = matches!(
        e.binding,
        Binding::RustScalar {
            response: Some(_),
            ..
        }
    );
    let conditional =
        *status == ProofStatus::Conditional || !unit.contract.requires.is_empty() || response;
    let check = |inputs| {
        use contracts_verify::shared_scalar::expectation::{verify, Build};
        verify(
            unit,
            e,
            Build {
                profile,
                inventory,
                termination: termination.as_deref(),
            },
            inputs,
            prove,
            mutate,
        )
    };
    if let Some(activation) = activation {
        if table.is_some() {
            return Err("a scalar binding cannot replace a required Boolean table".into());
        }
        let inputs = activation
            .iter()
            .map(|(k, v)| (k.clone(), i128::from(*v)))
            .collect();
        let obs = check(&inputs)?;
        let verified = obs.witnesses_proved;
        let result = ScalarCheck {
            satisfiable: verified,
            non_vacuous: verified,
            implication_proved: obs.implication_proved,
            source_proved: prove,
            gaps: obs.gaps,
            evidence: json!({"target":target,"source_sha256":unit.source_sha256,
                "status":status, "contract":unit.contract, "observation":obs.evidence}),
            ..Default::default()
        };
        return Ok((
            result,
            conditional,
            usize::from(mutate) * (1 + usize::from(response)),
            usize::from(obs.mutation_detected) + usize::from(obs.transition_detected),
        ));
    }
    if !matches!(unit.return_type, SharedType::Bool { .. }) || !boolean_body(body, &mut zero) {
        return Err("unsupported Rust Boolean body".into());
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
        if !predicate(&expr, &mut zero) {
            return Err(format!("unsupported Boolean clause {text}"));
        }
    }
    let mut rows = vec![];
    let mut controls = vec![];
    let mut detected = 0;
    let mut witness = None;
    let domain = Inputs::new(&unit.parameters)?;
    if let Some(table) = table {
        if domain.integers != table.integer_rank_parameters || zero != table.zero_anchored {
            return Err(format!(
                "computed integer ranks {:?}, zero_anchored={zero}, expected {:?}, zero_anchored={}",
                domain.integers, table.integer_rank_parameters, table.zero_anchored
            ));
        }
    }
    let mut seen = BTreeSet::new();
    for mut env in domain.rows(zero) {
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
        if table.is_some() && !seen.insert(env.clone()) {
            return Err(format!("duplicate table input {env:?}"));
        }
        if rejected && witness.is_none() {
            witness = Some(env.clone());
        }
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
    let witness = witness.ok_or("vacuous Rust observation")?;
    if let Some(table) = table {
        if rows.len() != table.rows || controls.len() != table.rows {
            return Err(format!(
                "expected {} distinct rows and controls, observed {} rows and {} controls",
                table.rows,
                rows.len(),
                controls.len()
            ));
        }
    }
    let body_hash = canonical_json_sha256(body).map_err(|err| err.to_string())?;
    let required = controls.len();
    let obs = check(&witness)?;
    let check = ScalarCheck {
        satisfiable: obs.witnesses_proved,
        non_vacuous: obs.witnesses_proved,
        implication_proved: obs.implication_proved,
        source_proved: prove,
        gaps: obs.gaps,
        evidence: json!({"observation":obs.evidence, "target":target,"source_sha256":unit.source_sha256,"body_sha256":body_hash,
            "status":status, "contract":unit.contract, "integer_rank_parameters":domain.integers, "zero_anchored":zero, "rows":rows,"single_row_controls":controls}),
        ..Default::default()
    };
    Ok((check, conditional, required, detected))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn partitions_retain_ties_and_all_strict_orders() {
        for (n, count) in [1, 1, 3, 13, 75].into_iter().enumerate() {
            let ranks = order_types(n);
            assert_eq!(ranks.len(), count);
            assert_eq!(ranks.iter().collect::<BTreeSet<_>>().len(), count);
        }
        let ranks = order_types(3);
        for a in [i32::MIN, -1, 0, 1, i32::MAX] {
            for b in -2..=2 {
                for c in -2..=2 {
                    assert_eq!(
                        ranks
                            .iter()
                            .filter(|r| {
                                a.cmp(&b) == r[0].cmp(&r[1])
                                    && a.cmp(&c) == r[0].cmp(&r[2])
                                    && b.cmp(&c) == r[1].cmp(&r[2])
                            })
                            .count(),
                        1
                    );
                }
            }
        }
    }

    #[test]
    fn boolean_rows_cross_each_order() {
        let inputs = Inputs {
            bools: vec!["flag", "other"],
            integers: vec!["x", "y"],
            signed: true,
        };
        let rows: BTreeSet<_> = inputs.rows(false).collect();
        assert_eq!(rows.len(), 12);
        for flag in 0..=1 {
            for other in 0..=1 {
                let cases: BTreeSet<_> = rows
                    .iter()
                    .filter(|r| r["flag"] == flag && r["other"] == other)
                    .map(|r| r["x"].cmp(&r["y"]))
                    .collect();
                assert_eq!(cases.len(), 3);
            }
        }
    }

    #[test]
    fn anchored_orders_match_integer_sign_and_equality() {
        let mut inputs = Inputs {
            bools: vec![],
            integers: vec!["x", "y"],
            signed: true,
        };
        for signed in [true, false] {
            inputs.signed = signed;
            let cases: Vec<_> = inputs.rows(true).collect();
            assert_eq!(cases.len(), if signed { 13 } else { 6 });
            let min = if signed { -2 } else { 0 };
            for a in min..=2 {
                for b in min..=2 {
                    assert_eq!(
                        cases
                            .iter()
                            .filter(|r| {
                                a.cmp(&b) == r["x"].cmp(&r["y"])
                                    && a.cmp(&0) == r["x"].cmp(&0)
                                    && b.cmp(&0) == r["y"].cmp(&0)
                            })
                            .count(),
                        1
                    );
                }
            }
        }
    }

    #[test]
    fn only_direct_integer_comparisons_are_invariant() {
        let mut env = ContractTypeEnv::new(None);
        for name in ["x", "y"] {
            env.insert_symbol(name, ContractType::integer(32, true, "i32"));
        }
        env.set_result_type(ContractType::Bool);
        let accepts = |s: &str| {
            let expr = parse_rust_contract_expr(s, &env, ContractPhase::Ensures).unwrap();
            predicate(&expr, &mut false)
        };
        for op in ["==", "!=", "<", "<=", ">", ">="] {
            assert!(accepts(&format!("result == (x {op} y)")));
        }
        assert!(accepts("x < 0"));
        for text in [
            "x < 2",
            "x + y >= y",
            "result == (x == 1)",
            "x < y || x > 42",
        ] {
            assert!(!accepts(text), "{text}");
        }
    }
}
