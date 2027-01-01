//! Exhaustive observations of pure Boolean functions from joint rustc builds.
//! The proof of the attached contract must already have passed both kernels.
use super::*;
use contracts_frontend_rust::{
    parse_rust_contract_expr, ContractBinaryOp, ContractCastKind, ContractExpr, ContractPhase,
    ContractType, ContractTypeEnv, SharedExpr, SharedLanguage, SharedParameter, SharedType,
    SharedVerificationUnit,
};
use contracts_schema::{canonical_json_sha256, ProofStatus};
use contracts_verify::{evaluate_contract_clause, evaluate_shared_expr, expectations::ScalarCheck};

pub(crate) type Units = BTreeMap<String, BTreeMap<String, (SharedVerificationUnit, ProofStatus)>>;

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
        Ok(Self { bools, integers })
    }

    fn rows(&self) -> impl Iterator<Item = BTreeMap<String, i128>> + '_ {
        order_types(self.integers.len())
            .into_iter()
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
fn integer_symbol(expr: &ContractExpr) -> Option<&ContractType> {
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
            ty: ty @ ContractType::Integer { .. },
            ..
        } => Some(ty),
        _ => None,
    }
}

fn predicate(expr: &ContractExpr) -> bool {
    use ContractBinaryOp::{Eq, Ge, Gt, Le, Lt, Ne};
    use ContractExpr::*;
    expr.ty() == &ContractType::Bool
        && match expr {
            BoolLit { .. } | Symbol { .. } => true,
            Unary { operand, .. } => predicate(operand),
            Binary {
                operator: Eq | Ne | Lt | Le | Gt | Ge,
                left,
                right,
                ..
            } if left.ty() != &ContractType::Bool => {
                integer_symbol(left).is_some_and(|ty| Some(ty) == integer_symbol(right))
            }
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
                            && matches!(**left, Parameter { .. })
                            && matches!(**right, Parameter { .. })
                    } else {
                        boolean_body(left) && boolean_body(right)
                    }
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
    let domain = Inputs::new(&unit.parameters)?;
    for mut env in domain.rows() {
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
            "status":status, "contract":unit.contract, "integer_rank_parameters":domain.integers, "rows":rows,"single_row_controls":controls}),
        ..Default::default()
    };
    Ok((
        check,
        *status == ProofStatus::Conditional,
        required,
        detected,
    ))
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
        };
        let rows: BTreeSet<_> = inputs.rows().collect();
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
    fn only_direct_integer_comparisons_are_invariant() {
        let mut env = ContractTypeEnv::new(None);
        for name in ["x", "y"] {
            env.insert_symbol(name, ContractType::integer(32, true, "i32"));
        }
        env.set_result_type(ContractType::Bool);
        let accepts = |s: &str| {
            let expr = parse_rust_contract_expr(s, &env, ContractPhase::Ensures).unwrap();
            predicate(&expr)
        };
        for op in ["==", "!=", "<", "<=", ">", ">="] {
            assert!(accepts(&format!("result == (x {op} y)")));
        }
        for text in [
            "x < 0",
            "x + y >= y",
            "result == (x == 1)",
            "x < y || x > 42",
        ] {
            assert!(!accepts(text), "{text}");
        }
    }
}
