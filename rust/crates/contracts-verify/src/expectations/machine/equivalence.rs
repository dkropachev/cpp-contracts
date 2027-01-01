//! Compare the complete externally visible step, even outside the trigger.
//! Both executions start in the same concrete state. Keep their temporary
//! writes and outputs disjoint so a disagreement cannot falsify the premises.
use super::*;

fn paired(original: &Execution, edited: &Execution) -> (Vec<VcExpr>, VcExpr) {
    let mut separate = VcExpr::and(edited.relation.clone());
    let mut variables = BTreeMap::new();
    separate.collect_free_vars(&mut variables);
    let mut equalities = Vec::new();
    for name in variables.keys() {
        let output = name == "returned" || name.starts_with("next_");
        if output || name.starts_with("@write_") {
            let other = variable(&format!("@edited_{name}"));
            separate = separate.substitute(name, &other);
            if output {
                equalities.push(VcExpr::cmp(CmpOp::Eq, variable(name), other));
            }
        }
    }
    let mut premises = original.relation.clone();
    premises.push(separate);
    (premises, VcExpr::and(equalities))
}

impl Machine {
    /// Traverse from the common initial state until a difference or closure.
    /// The operation domains are shared. Both traces have already established
    /// feasibility and deterministic successors for each reachable step.
    pub(super) fn compare(
        &self,
        original: &BTreeMap<String, Flow>,
        edited: &BTreeMap<String, Flow>,
        baseline: &str,
        mutant: &str,
    ) -> Result<(mutations::Outcome, Value), ScalarError> {
        let mut queue = VecDeque::from([(self.initial.clone(), None::<usize>)]);
        let mut seen = BTreeSet::from([self.initial.clone()]);
        let mut check = Check::default();
        while let Some((before, parent)) = queue.pop_front() {
            for (op, contract) in &self.operations {
                if !holds(&contract.domain, &before)? {
                    continue;
                }
                let left = execute(&original[op], &before)?;
                let right = execute(&edited[op], &before)?;
                let index = check.steps.len();
                check.steps.push(json!({
                    "operation":op,"pre":before,"predecessor":parent,
                    "original":{"path":left.path,"post":left.after,"returned":left.returned},
                    "edited":{"path":right.path,"post":right.after,"returned":right.returned}
                }));
                if left.after != right.after || left.returned != right.returned {
                    return Ok((
                        mutations::Outcome::Survived,
                        json!({"steps":check.steps,"difference":index}),
                    ));
                }
                let (premises, goal) = paired(&left, &right);
                check.obligation(
                    op,
                    "equivalence",
                    VcKind::Assertion,
                    &right.path,
                    premises,
                    goal,
                )?;
                if seen.insert(left.after.clone()) {
                    queue.push_back((left.after, Some(index)));
                }
            }
        }
        if !check.gaps.is_empty() {
            return Err(ScalarError::Failed(
                "inconclusive receiver equivalence".into(),
            ));
        }
        let digest = canonical_json_sha256(&(baseline, mutant, original, edited, &check.steps))
            .map_err(|err| err.to_string())?;
        let receipt = discharge(&digest, &check.conditions)?;
        Ok((
            mutations::Outcome::Equivalent,
            json!({
                "cfg":digest,"steps":check.steps,"conditions":check.conditions,"kernel":receipt
            }),
        ))
    }
}
