//! Exhaustive receiver traces, with separate verification conditions for
//! each source step, contract, invariant, domain and behavioral observation.
mod equivalence;
mod receipt;
pub use receipt::validate_finite_campaign;
pub(super) mod resource;
use super::*;
use contracts_frontend_cpp::transitions::{Edge, Flow, Predicate};
use contracts_ir::BlockId;
use contracts_schema::canonical_json_sha256;
use contracts_sidecar::{parse_contract_expr, ClauseKind, ClausePhase};
use sources::Record;
use std::collections::VecDeque;

type State = BTreeMap<String, bool>;

fn variable(name: &str) -> VcExpr {
    VcExpr::var(name, VcType::Bool)
}

fn holds(expression: &VcExpr, state: &State) -> Result<bool, String> {
    let mut model = ConcreteModel::new();
    for (name, value) in state {
        model.set_bool(name, *value);
    }
    eval_expr(expression, &model)
        .and_then(|v| v.as_bool())
        .ok_or_else(|| "undefined Boolean predicate".into())
}

fn fact(expression: VcExpr, value: bool) -> VcExpr {
    if value {
        expression
    } else {
        VcExpr::not(expression)
    }
}

fn facts(state: &State) -> Vec<VcExpr> {
    state
        .iter()
        .map(|(name, value)| fact(variable(name), *value))
        .collect()
}

fn expression(p: &Predicate) -> VcExpr {
    match p {
        Predicate::Constant(b) => VcExpr::BoolLit(*b),
        Predicate::Field(name) => variable(name),
        Predicate::Not(x) => VcExpr::not(expression(x)),
        Predicate::And(l, r) => VcExpr::and(vec![expression(l), expression(r)]),
        Predicate::Or(l, r) => VcExpr::or(vec![expression(l), expression(r)]),
        Predicate::Equal(l, r) => VcExpr::cmp(CmpOp::Eq, expression(l), expression(r)),
    }
}

struct Execution {
    path: Vec<BlockId>,
    after: State,
    returned: bool,
    bindings: State,
    relation: Vec<VcExpr>,
}

// Every write introduces a new version of a field. Its value has to be
// established from the preceding versions before it can be used downstream.
fn execute(flow: &Flow, before: &State) -> Result<Execution, String> {
    let mut pc = flow.entry;
    let mut path = vec![];
    let mut after = before.clone();
    let mut versions = BTreeMap::<String, String>::new();
    let mut bindings = before.clone();
    let mut relation = facts(before);
    loop {
        let block = flow.blocks.get(pc).ok_or("invalid control flow")?;
        if path.len() >= flow.blocks.len() {
            return Err("cyclic receiver path".into());
        }
        path.push(BlockId(
            u32::try_from(pc).map_err(|_| "invalid block number")?,
        ));
        let observe = |p: &Predicate| -> Result<(VcExpr, bool), String> {
            let mut expr = expression(p);
            for (field, version) in &versions {
                expr = expr.substitute(field, &variable(version));
            }
            let value = holds(&expr, &bindings)?;
            Ok((expr, value))
        };
        match &block.edge {
            Edge::Branch {
                guard: Some(test),
                yes,
                no,
            } => {
                let (test, taken) = observe(test)?;
                relation.push(fact(test, taken));
                pc = if taken { *yes } else { *no };
            }
            Edge::Write { field, value, next } => {
                let (rhs, updated) = observe(value)?;
                let version = format!("@write_{pc}");
                relation.push(VcExpr::cmp(CmpOp::Eq, variable(&version), rhs));
                *after.get_mut(field).ok_or("undeclared field")? = updated;
                bindings.insert(version.clone(), updated);
                versions.insert(field.clone(), version);
                pc = *next;
            }
            Edge::Return {
                value: Some(result),
            } => {
                let (rhs, returned) = observe(result)?;
                relation.push(VcExpr::cmp(CmpOp::Eq, variable("returned"), rhs));
                for field in before.keys() {
                    relation.push(VcExpr::cmp(
                        CmpOp::Eq,
                        variable(&format!("next_{field}")),
                        variable(versions.get(field).unwrap_or(field)),
                    ));
                }
                return Ok(Execution {
                    path,
                    after,
                    returned,
                    bindings,
                    relation,
                });
            }
            _ => return Err(format!("unsupported control flow at {}", block.span)),
        }
    }
}

struct Contract {
    domain: VcExpr,
    ensures: VcExpr,
}

struct Machine {
    initial: State,
    operations: BTreeMap<String, Contract>,
    invariant: VcExpr,
    trigger: VcExpr,
    property: VcExpr,
}

impl Machine {
    fn bind(record: &Record, e: &Expectation, binding: &Implementation) -> Result<Self, String> {
        let Binding::Transition {
            variables,
            operations,
            fairness,
            ..
        } = &e.binding
        else {
            return Err("expected transition".into());
        };
        if operations.len() != binding.methods.len()
            || operations
                .iter()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .ne(binding.methods.keys())
        {
            return Err("operation set differs from receiver binding".into());
        }
        if binding.resource_model.is_some() {
            return Err("resource model requires a separate correspondence proof".into());
        }
        if !fairness.is_empty() {
            return Err("temporal correspondence requires a separate progress proof".into());
        }
        let env = contracts_sidecar::expectations::transition_env(e)?;
        let method = binding
            .methods
            .values()
            .next()
            .ok_or("empty operation set")?;
        let initial = record.flow(method)?.initial.clone();
        let symbols = binding
            .methods
            .values()
            .map(|m| m.symbol.clone())
            .collect::<BTreeSet<_>>();
        if symbols.len() != binding.methods.len() {
            return Err("receiver operations share a declaration".into());
        }
        for m in binding.methods.values() {
            if record.flow(m)?.methods != symbols || !record.flow(m)?.gaps.is_empty() {
                return Err("unmatched receiver methods or unsupported control flow".into());
            }
        }
        if initial.is_empty() || initial.len() > 6 || binding.methods.len() > 8 {
            return Err("receiver exceeds finite verification bounds".into());
        }
        let mut expected = BTreeSet::from(["returned".to_owned()]);
        for field in initial.keys() {
            if field.starts_with("next_") || field == "returned" {
                return Err("ambiguous state name".into());
            }
            expected.insert(field.clone());
            expected.insert(format!("next_{field}"));
        }
        if variables.keys().cloned().collect::<BTreeSet<_>>() != expected
            || variables.values().any(|v| *v != Sort::Bool)
        {
            return Err("state, post-state and return bindings differ from receiver".into());
        }
        let parse = |s: &str, pre: bool| -> Result<VcExpr, String> {
            let expr =
                parse_contract_expr(s, ClausePhase::Ensures, &env).map_err(|e| e.to_string())?;
            let x = lower_transition(&expr)?;
            let mut free = BTreeMap::new();
            x.collect_free_vars(&mut free);
            if !x.ty().is_bool()
                || free
                    .keys()
                    .any(|k| !expected.contains(k) || (pre && !initial.contains_key(k)))
            {
                return Err(format!("invalid predicate scope: {s}"));
            }
            Ok(x)
        };
        let trigger = VcExpr::and(
            e.assumptions
                .iter()
                .chain([&e.trigger])
                .map(|s| parse(s, true))
                .collect::<Result<_, _>>()?,
        );
        let property = parse(&e.property, false)?;
        let mut operations = BTreeMap::new();
        let mut invariants = BTreeSet::new();
        for (op, m) in &binding.methods {
            let target = record.target(m)?;
            if target.bind.canonical_signature != m.signature
                || target.allows_wrap
                || !target.antt_decls.is_empty()
                || !target.domains.is_empty()
                || !target.object_domains.is_empty()
            {
                return Err(format!("{op} has unsupported contract metadata"));
            }
            let mut requires = vec![];
            let mut ensures = vec![];
            let mut modified = BTreeSet::new();
            for clause in &target.clauses {
                let text = clause.text.as_str();
                match clause.kind {
                    ClauseKind::Requires => requires.push(parse(text, true)?),
                    ClauseKind::Ensures => ensures.push(parse(text, false)?),
                    ClauseKind::Invariant => {
                        invariants.insert(text.to_owned());
                    }
                    ClauseKind::Throws if text == "false" => (),
                    ClauseKind::Modifies if text == "nothing" => (),
                    ClauseKind::Modifies if initial.contains_key(text) => {
                        modified.insert(text);
                    }
                    _ => return Err(format!("{op} unsupported clause {text}")),
                }
            }
            if ensures.is_empty()
                || target.throws().len() != 1
                || target.modifies().is_empty()
                || (target.is_pure && !modified.is_empty())
                || (target.modifies().len() > 1
                    && target.modifies().iter().any(|c| c.text == "nothing"))
            {
                return Err(format!(
                    "{op} lacks consistent observation, frame or exception clauses"
                ));
            }
            if record.flow(m)?.blocks.iter().any(
                |b| matches!(&b.edge,Edge::Write{field,..} if !modified.contains(field.as_str())),
            ) {
                return Err(format!("{op} writes outside its declared frame"));
            }
            for field in initial.keys().filter(|f| !modified.contains(f.as_str())) {
                ensures.push(VcExpr::cmp(
                    CmpOp::Eq,
                    variable(field),
                    variable(&format!("next_{field}")),
                ));
            }
            operations.insert(
                op.clone(),
                Contract {
                    domain: VcExpr::and(requires),
                    ensures: VcExpr::and(ensures),
                },
            );
        }
        if invariants.is_empty() {
            return Err("missing receiver invariant".into());
        }
        let invariant = VcExpr::and(
            invariants
                .iter()
                .map(|s| parse(s, true))
                .collect::<Result<_, _>>()?,
        );
        Ok(Self {
            initial,
            operations,
            invariant,
            trigger,
            property,
        })
    }
}

#[derive(Default)]
struct Check {
    conditions: Vec<VcResult>,
    steps: Vec<Value>,
    gaps: Vec<String>,
    violation: Option<usize>,
}

impl Check {
    fn obligation(
        &mut self,
        op: &str,
        role: &str,
        kind: VcKind,
        path: &[BlockId],
        premises: Vec<VcExpr>,
        goal: VcExpr,
    ) -> Result<bool, String> {
        let mut free_vars = BTreeMap::new();
        for p in premises.iter().chain([&goal]) {
            p.collect_free_vars(&mut free_vars);
        }
        let vc = VerificationCondition {
            id: format!("receiver-{}", self.conditions.len()),
            kind,
            description: format!("{op} {role}"),
            clause_text: format!("{goal:?}"),
            source_span: None,
            cfg_path: path.to_owned(),
            free_vars,
            premises,
            goal,
            observed_exprs: BTreeMap::new(),
        };
        let outcome = solve_vc(&vc, &Default::default());
        if let VcOutcome::Refuted(cex) = &outcome {
            if !verify_counterexample_against_vc(&vc, cex) {
                return Err("invalid receiver witness".into());
            }
        }
        let refuted = outcome.is_refuted();
        if !outcome.is_proved() {
            self.gaps.push(format!("{} unproved", vc.description));
        }
        self.conditions.push(VcResult { vc, outcome });
        Ok(refuted)
    }
}

impl Machine {
    fn check(&self, flows: &BTreeMap<String, Flow>, mutant: bool) -> Result<Check, String> {
        if flows.keys().ne(self.operations.keys())
            || flows
                .values()
                .any(|f| !f.gaps.is_empty() || f.initial != self.initial)
        {
            return Err(
                "missing operation, inconsistent initial state or unsupported receiver effect"
                    .into(),
            );
        }
        let mut post_invariant = self.invariant.clone();
        for name in self.initial.keys() {
            post_invariant = post_invariant.substitute(name, &variable(&format!("next_{name}")));
        }
        let mut check = Check::default();
        let mut witnessed = BTreeSet::new();
        let mut non_vacuous = false;
        if !mutant {
            for (op, c) in &self.operations {
                let entry = [BlockId(
                    u32::try_from(flows[op].entry).map_err(|_| "invalid entry")?,
                )];
                check.obligation(
                    op,
                    "initial invariant",
                    VcKind::Assertion,
                    &entry,
                    facts(&self.initial),
                    self.invariant.clone(),
                )?;
                let scope = vec![self.invariant.clone(), self.trigger.clone()];
                check.obligation(
                    op,
                    "domain",
                    VcKind::CallPrecondition,
                    &entry,
                    scope.clone(),
                    c.domain.clone(),
                )?;
                let mut premises = scope;
                premises.extend([c.domain.clone(), c.ensures.clone()]);
                check.obligation(
                    op,
                    "implication",
                    VcKind::Postcondition,
                    &entry,
                    premises,
                    self.property.clone(),
                )?;
            }
        }

        // Enumerate the least reachable set, retaining a predecessor for
        // every newly reached state. A specification witness alone cannot
        // make a trigger reachable in the implementation.
        let mut queue = VecDeque::from([(self.initial.clone(), None::<usize>)]);
        let mut seen = BTreeSet::from([self.initial.clone()]);
        while let Some((before, parent)) = queue.pop_front() {
            for (op, c) in &self.operations {
                if !holds(&c.domain, &before)? {
                    check.obligation(
                        op,
                        "disabled",
                        VcKind::Assertion,
                        &[BlockId(
                            u32::try_from(flows[op].entry).map_err(|_| "invalid entry")?,
                        )],
                        facts(&before),
                        VcExpr::not(c.domain.clone()),
                    )?;
                    continue;
                }
                let step = execute(&flows[op], &before)?;
                let triggered = holds(&self.trigger, &before)?;
                let mut observed = before.clone();
                for (field, value) in &step.after {
                    observed.insert(format!("next_{field}"), *value);
                }
                observed.insert("returned".into(), step.returned);
                let index = check.steps.len();
                let start = check.conditions.len();
                // Check that the concrete trace satisfies the full symbolic
                // path, then that this path forces the recorded successor.
                let mut bindings = step.bindings;
                bindings.extend(observed.clone());
                let mut decisions = step.relation.clone();
                decisions.extend([c.domain.clone(), fact(self.trigger.clone(), triggered)]);
                check.obligation(
                    op,
                    "path",
                    VcKind::Assertion,
                    &step.path,
                    facts(&bindings),
                    VcExpr::and(decisions),
                )?;
                check.obligation(
                    op,
                    "successor",
                    VcKind::Assertion,
                    &step.path,
                    step.relation.clone(),
                    VcExpr::and(facts(&observed)),
                )?;
                if !mutant {
                    check.obligation(
                        op,
                        "implementation",
                        VcKind::Postcondition,
                        &step.path,
                        step.relation.clone(),
                        c.ensures.clone(),
                    )?;
                    check.obligation(
                        op,
                        "preservation",
                        VcKind::Assertion,
                        &step.path,
                        step.relation.clone(),
                        post_invariant.clone(),
                    )?;
                }
                if triggered {
                    witnessed.insert(op);
                    let refuted = check.obligation(
                        op,
                        "observation",
                        VcKind::Postcondition,
                        &step.path,
                        step.relation.clone(),
                        self.property.clone(),
                    )?;
                    if refuted && !holds(&self.property, &observed)? {
                        check.violation.get_or_insert(index);
                    }
                    // A non-vacuous property must reject some alternate
                    // observation at a genuinely reachable pre-state.
                    if !non_vacuous && !mutant {
                        let outputs = observed
                            .keys()
                            .filter(|k| !before.contains_key(*k))
                            .collect::<Vec<_>>();
                        for bits in 0..(1usize << outputs.len()) {
                            let mut alternative = before.clone();
                            for (i, name) in outputs.iter().enumerate() {
                                alternative.insert((*name).clone(), bits & (1 << i) != 0);
                            }
                            if !holds(&self.property, &alternative)? {
                                check.obligation(
                                    op,
                                    "non-vacuity",
                                    VcKind::Assertion,
                                    &step.path,
                                    facts(&alternative),
                                    VcExpr::not(self.property.clone()),
                                )?;
                                non_vacuous = true;
                                break;
                            }
                        }
                    }
                }
                check.steps.push(json!({"operation":op,"pre":before,"post":step.after,"returned":step.returned,
                    "path":step.path,"trigger":triggered,"predecessor":parent,"conditions":(start..check.conditions.len())}));
                if seen.insert(step.after.clone()) {
                    queue.push_back((step.after, Some(index)));
                }
            }
        }
        if !mutant {
            for op in self
                .operations
                .keys()
                .filter(|name| !witnessed.contains(name))
            {
                check.gaps.push(format!("{op} has no reachable trigger"));
            }
            if !non_vacuous {
                check.gaps.push("vacuous reachable observation".into());
            }
        }
        Ok(check)
    }
}

fn discharge(fingerprint: &str, results: &[VcResult]) -> Result<Value, ScalarError> {
    if results.is_empty() || results.len() > 512 {
        return Err(ScalarError::Unsupported(
            "receiver proof budget exceeded".into(),
        ));
    }
    let project =
        antt_discharge::emit_project("receiver", None, &[(fingerprint.to_owned(), results)])
            .map_err(|err| match err {
                crate::VerifyError::Unsupported { reason, .. } => ScalarError::Unsupported(reason),
                other => ScalarError::Invalid(other.to_string()),
            })?;
    let receipt = AnTTRunner::discover()
        .map_err(|err| err.to_string())?
        .verify_project(&project.project)
        .map_err(|err| err.to_string())?;
    if !receipt_matches_vcs(Some(&project.project), fingerprint, results, &receipt) {
        return Err(ScalarError::Invalid(
            "receiver kernel receipt does not match the source conditions".into(),
        ));
    }
    Ok(json!(receipt))
}

impl Record {
    fn original_flows(&self, i: &Implementation) -> Result<BTreeMap<String, Flow>, ScalarError> {
        Ok(i.methods
            .iter()
            .map(|(op, m)| Ok((op.clone(), self.flow(m)?.clone())))
            .collect::<Result<BTreeMap<_, _>, String>>()?)
    }

    /// A proof is available only for a complete finite receiver with a
    /// shared state invariant. Progress is deliberately outside this check.
    pub fn receiver_proof(&self, e: &Expectation) -> Result<Value, ScalarError> {
        let Binding::Transition {
            implementation: Some(i),
            ..
        } = &e.binding
        else {
            return Err(ScalarError::Invalid("missing implementation".into()));
        };
        self.check_binding(i)?;
        self.check_profile(e)?;
        let machine = Machine::bind(self, e, i).map_err(ScalarError::Unsupported)?;
        let flows = self.original_flows(i)?;
        let check = machine.check(&flows, false)?;
        let digest =
            canonical_json_sha256(&(e, &self.source_sha256, &self.inputs, &flows, &check.steps))
                .map_err(|err| err.to_string())?;
        let receipt = if check.gaps.is_empty() {
            discharge(&digest, &check.conditions)?
        } else {
            Value::Null
        };
        Ok(
            json!({"cfg":digest,"initial":machine.initial,"steps":check.steps,"conditions":check.conditions,
                  "gaps":check.gaps,"violation":check.violation,"kernel":receipt,"passed":check.gaps.is_empty()}),
        )
    }

    /// Rebuild the reachable set from the edited translation unit. No
    /// original path or successful baseline VC is reused for the edit.
    pub(super) fn receiver_mutant(
        &self,
        e: &Expectation,
        method: &Method,
        edit: &mutations::Edit,
    ) -> Result<(mutations::Outcome, Value), ScalarError> {
        let Binding::Transition {
            implementation: Some(i),
            ..
        } = &e.binding
        else {
            return Err(ScalarError::Invalid(
                "missing transition implementation".into(),
            ));
        };
        self.check_binding(i)?;
        self.check_profile(e)?;
        let machine = Machine::bind(self, e, i).map_err(ScalarError::Unsupported)?;
        let receipt = self
            .compiled
            .get(&(method.symbol.clone(), edit.clone()))
            .ok_or_else(|| ScalarError::Invalid("uncompiled transition site".into()))?;
        let source = edit.apply(&self.text)?;
        if receipt["compiled"] != true
            || receipt["source_sha256"] != contracts_schema::sha256_bytes(source.as_bytes())
            || receipt["inputs"] != self.inputs
        {
            return Err(ScalarError::Invalid(
                "changed compilation context or missing source identity".into(),
            ));
        }
        let mut flows = BTreeMap::new();
        for (op, m) in &i.methods {
            let graph = if m == method {
                &receipt["flow"]["graph"]
            } else {
                &receipt["peers"][&m.symbol]
            };
            let flow: Flow = serde_json::from_value(graph.clone())
                .map_err(|_| format!("missing edited method {op}"))?;
            if flow.methods != self.flow(m)?.methods {
                return Err(ScalarError::Invalid("edited receiver scope changed".into()));
            }
            flows.insert(op.clone(), flow);
        }
        if flows.values().any(|f| !f.gaps.is_empty()) {
            return Err(ScalarError::Unsupported(
                "unsupported edited control flow".into(),
            ));
        }
        let check = machine.check(&flows, true)?;
        let digest = canonical_json_sha256(&(
            e,
            &receipt["source_sha256"],
            &self.inputs,
            &flows,
            &check.steps,
        ))
        .map_err(|err| err.to_string())?;
        // Check the negation at the concrete violating state as a positive
        // kernel theorem. The original refutation is retained for replay.
        let (certified, violations) = certify_observations(&check.conditions)?;
        if certified.iter().any(|c| !c.outcome.is_proved())
            || (violations > 0) != check.violation.is_some()
            || !check.steps.iter().any(|step| step["trigger"] == true)
        {
            return Err(ScalarError::Failed(
                "inconclusive receiver observations".into(),
            ));
        }
        let receipt = discharge(&digest, &certified)?;
        let (outcome, comparison) = if violations > 0 {
            (mutations::Outcome::Detected, Value::Null)
        } else {
            machine.compare(
                &self.original_flows(i)?,
                &flows,
                &self.source_sha256,
                &digest,
            )?
        };
        Ok((
            outcome,
            json!({"cfg":digest,"initial":machine.initial,"steps":check.steps,"conditions":check.conditions,
            "violation":check.violation,"comparison":comparison,"kernel_conditions":certified,"kernel":receipt}),
        ))
    }
}

fn certify_observations(conditions: &[VcResult]) -> Result<(Vec<VcResult>, usize), ScalarError> {
    let mut certified = conditions.to_vec();
    let mut violations = 0;
    for condition in &mut certified {
        if let (VcKind::Postcondition, VcOutcome::Refuted(witness)) =
            (&condition.vc.kind, &condition.outcome)
        {
            if !verify_counterexample_against_vc(&condition.vc, witness) {
                return Err("invalid receiver counterexample".to_owned().into());
            }
            condition.vc.goal = VcExpr::not(condition.vc.goal.clone());
            condition.vc.description.push_str(" violated");
            condition.vc.clause_text = format!("{:?}", condition.vc.goal);
            condition.outcome = solve_vc(&condition.vc, &Default::default());
            violations += 1;
        }
    }
    Ok((certified, violations))
}
