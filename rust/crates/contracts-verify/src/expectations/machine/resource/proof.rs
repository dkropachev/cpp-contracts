//! Split on all possible receiver flags. Counts stay symbolic inside
//! disjoint intervals, including the largest representable unsigned value.
use super::*;
use contracts_ir::SharedType;
use contracts_sidecar::ContractEnv;
use mutations::Outcome;

type Subst = BTreeMap<String, VcExpr>;

fn apply(expr: &VcExpr, env: &Subst) -> VcExpr {
    env.iter()
        .fold(expr.clone(), |x, (k, v)| x.substitute(k, v))
        .simplify()
}

fn number(n: i128) -> VcExpr {
    VcExpr::int_lit(n)
}
fn count() -> VcExpr {
    VcExpr::var("count", VcType::math_int())
}
fn plus(delta: i128) -> VcExpr {
    VcExpr::Arith {
        op: if delta < 0 {
            ArithOp::Sub
        } else {
            ArithOp::Add
        },
        lhs: Box::new(count()),
        rhs: Box::new(number(delta.abs())),
        bits: None,
        signed: true,
        overflow: contracts_ir::OverflowMode::NotApplicable,
    }
}
fn eq(l: VcExpr, r: VcExpr) -> VcExpr {
    VcExpr::cmp(CmpOp::Eq, l, r)
}
fn bounds(x: VcExpr, lo: i128, hi: i128) -> VcExpr {
    if lo == hi {
        return eq(x, number(lo));
    }
    VcExpr::and(vec![
        VcExpr::cmp(CmpOp::Le, number(lo), x.clone()),
        VcExpr::cmp(CmpOp::Le, x, number(hi)),
    ])
}
fn at(expr: &VcExpr, n: i128) -> Result<bool, String> {
    let mut model = ConcreteModel::new();
    model.set_int("count", n);
    eval_expr(expr, &model)
        .and_then(|v| v.as_bool())
        .ok_or_else(|| "nonconcrete resource witness".into())
}

struct Clauses {
    domain: VcExpr,
    contract: VcExpr,
    trigger: VcExpr,
    property: VcExpr,
}
impl Clauses {
    fn read(e: &Expectation, c: &Component) -> Result<Self, String> {
        let Binding::Transition {
            variables,
            fairness,
            ..
        } = &e.binding
        else {
            return Err("expected transition".into());
        };
        if !fairness.is_empty() {
            return Err("progress needs a separate temporal proof".into());
        }
        contracts_sidecar::expectations::transition_env(e)?;
        let mut env = ContractEnv::default();
        for name in ["count", "next_count"] {
            env.variables
                .insert(name.into(), SharedType::MathematicalInteger);
        }
        for name in [
            "live",
            "closed",
            "matching",
            "closing",
            "attempting",
            "next_live",
            "peer_live",
            "next_closed",
            "ready",
            "admitted",
        ] {
            env.variables.insert(name.into(), SharedType::bool_type());
        }
        for (name, sort) in variables {
            if env.variables.get(name).is_none_or(|ty| {
                (*ty == SharedType::MathematicalInteger) != (*sort == Sort::Integer)
            }) {
                return Err(format!("unbound resource variable {name}"));
            }
        }
        let parse = |s: &str| -> Result<VcExpr, String> {
            let v = lower_transition(
                &parse_contract_expr(s, ClausePhase::Ensures, &env).map_err(|e| e.to_string())?,
            )?;
            if !v.ty().is_bool() {
                return Err(format!("non-Boolean resource predicate {s}"));
            }
            Ok(v)
        };
        let domain = parse(&c.requires)?;
        let mut vars = BTreeMap::new();
        domain.collect_free_vars(&mut vars);
        if vars.keys().any(|v| {
            !matches!(
                v.as_str(),
                "count" | "live" | "closed" | "matching" | "attempting" | "closing"
            )
        }) {
            return Err("post-state in resource precondition".into());
        }
        let trigger = VcExpr::and(
            e.assumptions
                .iter()
                .chain([&e.trigger])
                .map(|s| parse(s))
                .collect::<Result<Vec<_>, _>>()?,
        );
        Ok(Self {
            domain,
            contract: parse(&c.ensures)?,
            trigger,
            property: parse(&e.property)?,
        })
    }
}

#[derive(Debug, Clone, Copy, Serialize)]
struct Input {
    lo: i128,
    hi: i128,
    closed: bool,
    live: bool,
    role: Role,
}

impl Input {
    fn cases(role: Role) -> Vec<Self> {
        let mut cases = vec![];
        for (lo, hi) in [(0, 0), (1, 1), (2, 2), (3, MAX - 1), (MAX, MAX)] {
            for closed in [false, true] {
                for live in [false, true] {
                    if live
                        && (!matches!(role, Role::Retain | Role::Transfer | Role::Release)
                            || lo == 0)
                        || role == Role::Decrement && lo == 0
                        || role == Role::Seal && closed
                        || lo == MAX
                            && (role == Role::Retain && live
                                || !closed
                                    && matches!(
                                        role,
                                        Role::Attempt
                                            | Role::Admit
                                            | Role::Factory
                                            | Role::OptionalFactory
                                    ))
                    {
                        continue;
                    }
                    cases.push(Self {
                        lo,
                        hi,
                        closed,
                        live,
                        role,
                    });
                }
            }
        }
        cases
    }
    fn pre(self) -> Subst {
        [
            ("closed", self.closed),
            ("live", self.live),
            ("closing", self.role == Role::Seal),
            (
                "attempting",
                matches!(
                    self.role,
                    Role::Attempt | Role::Admit | Role::Factory | Role::OptionalFactory
                ),
            ),
            (
                "matching",
                self.role == Role::Decrement || self.role == Role::Release && self.live,
            ),
        ]
        .into_iter()
        .map(|(n, b)| (n.into(), VcExpr::BoolLit(b)))
        .collect()
    }
    fn run(self, model: &Model, p: &Program) -> Result<ResourceState, String> {
        let mut s = ResourceState::input(self.role, self.lo, self.hi, self.closed, self.live);
        s.run(model, p, self.role)?;
        Ok(s)
    }
    fn prefix(self, model: &Model, image: &Image) -> Result<Option<ResourceState>, String> {
        if self.hi > 2
            || matches!(self.role, Role::Retain | Role::Transfer | Role::Release) && !self.live
        {
            return Ok(None);
        }
        let mut s = ResourceState::input(Role::Initialize, 0, 0, false, false);
        s.run(model, &image[&model.initialize.symbol], Role::Initialize)?;
        if s.closed || s.ready || s.lo + s.delta != 0 {
            return Err("invalid resource initial state".into());
        }
        if self.lo == 2 {
            s.run(model, &image[&model.manual.symbol], Role::Attempt)?;
            if s.result != Some(true) || s.lo + s.delta != 1 {
                return Ok(None);
            }
        }
        if self.lo >= 1 {
            if !self.live {
                s.run(model, &image[&model.manual.symbol], Role::Attempt)?;
                if s.result != Some(true) {
                    return Ok(None);
                }
            } else {
                s.run(model, &image[&model.acquire.symbol], Role::Acquire)?;
                if !s.dest {
                    return Ok(None);
                }
            }
        }
        if self.closed {
            s.run(model, &image[&model.seal.symbol], Role::Seal)?;
        }
        if s.closed != self.closed
            || s.ready != (self.closed && self.lo == 0)
            || s.lo + s.delta != self.lo
        {
            return Ok(None);
        }
        Ok(Some(s))
    }
}

fn path_predicate(s: &ResourceState) -> VcExpr {
    let mut facts = vec![];
    for (delta, nonzero) in &s.guards {
        facts.push(fact(eq(plus(*delta), number(0)), !*nonzero));
    }
    for delta in &s.updates {
        facts.push(bounds(plus(*delta), 0, MAX));
    }
    facts.push(bounds(plus(s.delta), 0, MAX));
    VcExpr::and(facts)
}

// A held token counts once. A transfer splits or moves tokens, a release
// returns its token, and a successful direct acquisition adds one.
fn conservation(input: Input, s: &ResourceState) -> VcExpr {
    let delta = match input.role {
        Role::Transfer | Role::Retain => {
            i128::from(s.dest) + i128::from(s.peer) - i128::from(input.live)
        }
        Role::Release => i128::from(s.dest) - i128::from(input.live),
        Role::Decrement => -1,
        Role::Attempt | Role::Admit | Role::Factory | Role::OptionalFactory => {
            i128::from(s.result == Some(true))
        }
        _ => 0,
    };
    eq(plus(s.delta), plus(delta))
}

fn outputs(s: &ResourceState) -> Subst {
    let mut out: Subst = [
        ("next_live", s.dest),
        ("peer_live", s.peer),
        ("next_closed", s.closed),
        ("ready", s.ready),
        ("admitted", s.result.unwrap_or(false)),
    ]
    .into_iter()
    .map(|(n, b)| (n.into(), VcExpr::BoolLit(b)))
    .collect();
    out.insert("next_count".into(), plus(s.delta));
    out
}

fn relation(out: &Subst) -> Vec<VcExpr> {
    out.iter()
        .map(|(name, expr)| eq(VcExpr::var(name, expr.ty()), expr.clone()))
        .collect()
}

#[derive(Default)]
struct Evidence {
    check: Check,
    seen: BTreeSet<String>,
    rejected: bool,
    divergence: Option<usize>,
    deferred: BTreeSet<String>,
    temporal_edit: bool,
}

impl Evidence {
    fn operation(
        &mut self,
        model: &Model,
        op: &str,
        e: &Expectation,
        image: &Image,
        original: Option<&Image>,
    ) -> Result<(), String> {
        let c = &model.operations[op];
        let clauses = Clauses::read(e, c)?;
        let p = &image[&c.method.symbol];
        let offset = p.functions[&p.entry].offset;
        let path = [BlockId(
            u32::try_from(offset).map_err(|_| "invalid operation offset")?,
        )];
        let mut enabled = false;
        for input in Input::cases(c.role) {
            let pre = input.pre();
            let range = bounds(count(), input.lo, input.hi);
            let domain = apply(&clauses.domain, &pre);
            let trigger = apply(&clauses.trigger, &pre);
            let property = apply(&clauses.property, &pre);
            let contract = apply(&clauses.contract, &pre);
            let index = self.check.steps.len();
            let start = self.check.conditions.len();
            if original.is_none() {
                self.check.obligation(
                    op,
                    "domain",
                    VcKind::CallPrecondition,
                    &path,
                    vec![range.clone(), trigger.clone()],
                    domain.clone(),
                )?;
            }
            if !at(&domain, input.lo)? {
                if original.is_none() {
                    self.check.obligation(
                        op,
                        "disabled",
                        VcKind::Assertion,
                        &path,
                        vec![range.clone()],
                        VcExpr::not(domain),
                    )?;
                }
                continue;
            }
            enabled = true;
            if original.is_none() {
                self.check.obligation(
                    op,
                    "enabled",
                    VcKind::Assertion,
                    &path,
                    vec![range.clone()],
                    domain.clone(),
                )?;
                self.check.obligation(
                    op,
                    "implication",
                    VcKind::Postcondition,
                    &path,
                    vec![range.clone(), contract.clone(), trigger.clone()],
                    property.clone(),
                )?;
            }
            let state = match input.run(model, p) {
                Ok(s) => s,
                Err(reason) if original.is_some() => {
                    self.deferred.insert(reason);
                    continue;
                }
                Err(reason) => return Err(format!("{op} {reason}")),
            };
            self.check.obligation(
                op,
                "source path and intermediate bounds",
                VcKind::Assertion,
                &path,
                vec![range.clone()],
                path_predicate(&state),
            )?;
            let out = outputs(&state);
            let mut implementation = relation(&out);
            implementation.push(range.clone());
            let observed_trigger = apply(&trigger, &out);
            let witnessed = if at(&observed_trigger, input.lo)? {
                input.prefix(model, image)?
            } else {
                None
            };
            if let Some(prefix) = &witnessed {
                self.check.obligation(
                    op,
                    "construction to entry",
                    VcKind::Assertion,
                    &path,
                    vec![eq(count(), number(0))],
                    VcExpr::and(vec![
                        path_predicate(prefix),
                        eq(plus(prefix.delta), number(input.lo)),
                    ]),
                )?;
                self.seen.insert(op.to_owned());
                self.check.obligation(
                    op,
                    "reachable trigger",
                    VcKind::Assertion,
                    &path,
                    vec![eq(count(), number(input.lo))],
                    observed_trigger,
                )?;
                if !self.rejected && original.is_none() {
                    for (key, v) in &out {
                        let mut alternate = out.clone();
                        let replacement = if let VcExpr::BoolLit(b) = v {
                            VcExpr::BoolLit(!*b)
                        } else {
                            number(if input.lo + state.delta == 0 { 1 } else { 0 })
                        };
                        alternate.insert(key.clone(), replacement);
                        let invalid = VcExpr::and(vec![
                            apply(&trigger, &alternate),
                            VcExpr::not(apply(&property, &alternate)),
                        ]);
                        if at(&invalid, input.lo)? {
                            self.check.obligation(
                                op,
                                "non-vacuity",
                                VcKind::Assertion,
                                &path,
                                vec![eq(count(), number(input.lo))],
                                invalid,
                            )?;
                            self.rejected = true;
                            break;
                        }
                    }
                }
            }
            if let Some(reference) = original {
                let left = input.run(model, &reference[&c.method.symbol])?;
                let agree = VcExpr::and(
                    outputs(&left)
                        .iter()
                        .map(|(k, v)| eq(v.clone(), out[k].clone()))
                        .collect(),
                );
                if !at(&agree, input.lo)?
                    || left.boundaries != state.boundaries
                    || left.signals != state.signals
                    || left.raised != state.raised
                {
                    self.divergence.get_or_insert(index);
                } else {
                    self.check.obligation(
                        op,
                        "paired outputs",
                        VcKind::Assertion,
                        &path,
                        vec![range.clone()],
                        agree,
                    )?;
                }
            } else {
                self.check.obligation(
                    op,
                    "component",
                    VcKind::Postcondition,
                    &path,
                    vec![range.clone()],
                    apply(&contract, &out),
                )?;
                let invariant = VcExpr::and(vec![
                    conservation(input, &state),
                    bounds(VcExpr::var("next_count", VcType::math_int()), 0, MAX),
                    eq(
                        variable("ready"),
                        VcExpr::and(vec![
                            variable("next_closed"),
                            eq(VcExpr::var("next_count", VcType::math_int()), number(0)),
                        ]),
                    ),
                    VcExpr::BoolLit(
                        state.signals <= 1
                            && !(input.closed && input.hi == 0 && state.signals != 0),
                    ),
                ]);
                self.check.obligation(
                    op,
                    "preservation",
                    VcKind::Assertion,
                    &path,
                    vec![range.clone()],
                    apply(&invariant, &out),
                )?;
            }
            implementation.push(trigger.clone());
            // An arbitrary failed ranking step is not a liveness failure.
            // Check a reachable suffix with no live unit, no unfulfilled
            // release duty, and an observed handle that remains pending.
            let idle = self.temporal_edit
                && witnessed.is_some()
                && state.closed
                && !state.ready
                && !state.dest
                && !state.peer
                && input.lo + state.delta == 0
                && state.signals == 0
                && match c.role {
                    Role::Seal => input.lo == 0 && state.returned_handle,
                    Role::Decrement => input.lo == 1 && input.closed,
                    Role::Release => input.lo == 1 && input.closed && input.live,
                    _ => false,
                };
            if idle {
                let mut premises = implementation.clone();
                premises.push(eq(count(), number(input.lo)));
                self.check.obligation(
                    op,
                    "closed and empty pending suffix",
                    VcKind::Assertion,
                    &path,
                    premises,
                    VcExpr::and(vec![
                        variable("next_closed"),
                        eq(VcExpr::var("next_count", VcType::math_int()), number(0)),
                        VcExpr::not(variable("ready")),
                        VcExpr::not(variable("next_live")),
                        VcExpr::not(variable("peer_live")),
                    ]),
                )?;
            }
            let violated = self.check.obligation(
                op,
                "observation",
                VcKind::Postcondition,
                &path,
                implementation,
                property.clone(),
            )?;
            if violated
                && (!self.temporal_edit || idle)
                && witnessed.is_some()
                && !at(&apply(&property, &out), input.lo)?
            {
                self.check.violation.get_or_insert(index);
            }
            self.check.steps.push(json!({"operation":op,"input":input,"execution":state,"prefix":witnessed,"conditions":(start..self.check.conditions.len())}));
            if original.is_some() && self.check.violation.is_some() {
                break;
            }
        }
        if !enabled || !self.seen.contains(op) {
            return Err(format!("{op} has no reachable resource trigger"));
        }
        Ok(())
    }
}

impl Model {
    pub(crate) fn verify(
        &self,
        record: &Record,
        e: &Expectation,
        edit: Option<(&Method, &mutations::Edit)>,
        campaign: &mut Campaign,
    ) -> Result<(Option<Outcome>, Value), ScalarError> {
        let Binding::Transition {
            implementation: Some(i),
            ..
        } = &e.binding
        else {
            return Err("missing implementation".to_string().into());
        };
        record.check_binding(i)?;
        record.check_profile(e)?;
        let image = record.resource_image(self, i, edit)?;
        let original = if edit.is_some() {
            Some(record.resource_image(self, i, None)?)
        } else {
            None
        };
        let response = match &e.binding {
            Binding::Transition { fairness, .. } if !fairness.is_empty() => self.response.as_ref(),
            _ => None,
        };
        let mut step_goals = BTreeMap::new();
        let mut proof = Evidence {
            temporal_edit: response.is_some() && edit.is_some(),
            ..Evidence::default()
        };
        let mut order = i.methods.keys().collect::<Vec<_>>();
        if let Some((method, _)) = edit {
            order.sort_by_key(|op| i.methods[*op].symbol != method.symbol);
        }
        for op in order {
            let goal = if response.is_some() {
                step_goals
                    .entry(op.clone())
                    .or_insert_with(|| progress::Response::step(e, self.operations[op].role))
            } else {
                e
            };
            proof
                .operation(self, op, goal, &image, original.as_ref())
                .map_err(ScalarError::Unsupported)?;
            if edit.is_some() && proof.check.violation.is_some() {
                break;
            }
        }
        if response.is_some()
            && edit.is_some()
            && proof.check.violation.is_none()
            && proof.divergence.is_some()
        {
            return Err(ScalarError::Unsupported(
                "changed step needs a fair temporal trace".into(),
            ));
        }
        let mut check = proof.check;
        // Refutation is existential. An unrelated path may be unsupported
        // or need a different witness. Retain only the complete, reachable
        // violating path and check every obligation in its prefix.
        if let Some(index) = check.violation.filter(|_| edit.is_some()) {
            let mut step = check.steps.swap_remove(index);
            let start = step["conditions"]["start"]
                .as_u64()
                .ok_or("missing witness conditions".to_string())? as usize;
            check.conditions.drain(..start);
            step["conditions"] = json!(0..check.conditions.len());
            check.steps = vec![step];
            check.violation = Some(0);
            proof.divergence = None;
        }
        let source = match edit {
            Some((_, edit)) => contracts_schema::sha256_bytes(edit.apply(&record.text)?.as_bytes()),
            None => record.source_sha256.clone(),
        };
        let digest = canonical_json_sha256(&(
            self,
            e,
            &record.inputs,
            &record.source_sha256,
            source,
            &image,
            &check.steps,
        ))
        .map_err(|err| err.to_string())?;
        let mut certified = check.conditions.clone();
        let outcome = if edit.is_none() {
            if !proof.rejected || !check.gaps.is_empty() {
                return Ok((
                    None,
                    json!({"passed":false,"steps":check.steps,"conditions":check.conditions,"gaps":check.gaps,"non_vacuous":proof.rejected}),
                ));
            }
            None
        } else if let Some(index) = check.violation {
            let step = &check.steps[index];
            let n: i128 = serde_json::from_value(step["input"]["lo"].clone())
                .map_err(|err| err.to_string())?;
            let last = certified
                .last_mut()
                .ok_or_else(|| "missing refutation".to_owned())?;
            if !last.outcome.is_refuted()
                || last.vc.kind != VcKind::Postcondition
                || step["prefix"].is_null()
            {
                return Err("unbound resource refutation".to_owned().into());
            }
            last.vc.premises.push(eq(count(), number(n)));
            last.vc.goal = VcExpr::not(last.vc.goal.clone());
            last.vc.description.push_str(" violated");
            last.vc.clause_text = format!("{:?}", last.vc.goal);
            last.outcome = solve_vc(&last.vc, &Default::default());
            Some(Outcome::Detected)
        } else if !proof.deferred.is_empty() {
            return Err(ScalarError::Unsupported(
                proof.deferred.into_iter().collect::<Vec<_>>().join(", "),
            ));
        } else if proof.divergence.is_some() {
            Some(Outcome::Survived)
        } else {
            Some(Outcome::Equivalent)
        };
        if certified.iter().any(|c| !c.outcome.is_proved()) {
            return Err(ScalarError::Failed("unproved resource obligation".into()));
        }
        let mut evidence = json!({"cfg":digest,"steps":check.steps,"violation":check.violation,
            "difference":proof.divergence,"conditional":true,"premises":self.premises,"deferred":proof.deferred});
        if edit.is_some() {
            if check.violation.is_some() {
                if let Some(response) = response {
                    evidence["progress_counterexample"] = response.refute(&digest, &certified)?;
                }
                evidence["refutation"] = json!(check.conditions.last());
                evidence["programs"] = json!(image);
            }
            evidence["conditions_sha256"] =
                json!(canonical_json_sha256(&certified).map_err(|e| e.to_string())?);
            evidence["paths"] = json!(certified
                .iter()
                .map(|c| (&c.vc.id, &c.vc.cfg_path))
                .collect::<Vec<_>>());
            evidence["kernel_conditions"] = json!(campaign.register(certified)?);
        } else {
            evidence["kernel"] = discharge_resource(&digest, &certified)?;
            evidence["conditions"] = json!(check.conditions);
            if let Some(response) = response {
                evidence["progress"] = response.prove(&digest, &evidence["kernel"], &step_goals)?;
            }
            evidence["passed"] = json!(true);
            evidence["programs"] = json!(image);
        }
        Ok((outcome, evidence))
    }
}

// The same proposition often occurs on many distinct paths. Retain each
// original VC and check one theorem per identical quantified statement.
// Include the entire mapping in the source binding of every kernel batch.
fn discharge_resource(digest: &str, conditions: &[VcResult]) -> Result<Value, ScalarError> {
    resource_kernel(digest, conditions, |_, fingerprint, group| {
        discharge(fingerprint, group)
    })
}

// Construct the same binding and partition for fresh checks and for receipt
// validation. Only the former runs the external kernels.
fn resource_kernel(
    digest: &str,
    conditions: &[VcResult],
    mut batch: impl FnMut(usize, &str, &[VcResult]) -> Result<Value, ScalarError>,
) -> Result<Value, ScalarError> {
    if conditions.is_empty() || conditions.len() > 4096 {
        return Err(ScalarError::Unsupported(
            "resource proof budget exceeded".into(),
        ));
    }
    let mut statements = BTreeMap::new();
    let mut indices = vec![];
    let mut unique = vec![];
    for result in conditions {
        let vc = &result.vc;
        let key = serde_json::to_vec(&(&vc.free_vars, &vc.premises, &vc.goal))
            .map_err(|err| err.to_string())?;
        let index = *statements.entry(key).or_insert_with(|| {
            let index = unique.len();
            unique.push(result.clone());
            index
        });
        indices.push(index);
    }
    let binding =
        canonical_json_sha256(&(digest, conditions, &indices)).map_err(|err| err.to_string())?;
    let mut batches = vec![];
    for (i, group) in unique.chunks(160).enumerate() {
        let fingerprint = canonical_json_sha256(&(&binding, i)).map_err(|err| err.to_string())?;
        let receipt = batch(i, &fingerprint, group)?;
        batches.push(
            json!({"first":i*160,"count":group.len(),"fingerprint":fingerprint,"receipt":receipt}),
        );
    }
    Ok(json!({"binding":binding,"indices":indices,"batches":batches}))
}

// A campaign lives for one expectation and one compilation profile. The
// table keeps a representative for each identical named proposition.
// Per-edit IDs and paths are retained separately from the shared table.
// Bind all observation IDs, edited source digests, traces, outcomes and
// per-edit indices in the kernel project. Never consult a prior campaign.
#[derive(Default)]
pub(crate) struct Campaign {
    index: BTreeMap<Vec<u8>, usize>,
    conditions: Vec<VcResult>,
}

impl Campaign {
    fn register(&mut self, certified: Vec<VcResult>) -> Result<Vec<usize>, ScalarError> {
        let mut indices = Vec::with_capacity(certified.len());
        for condition in certified {
            let vc = &condition.vc;
            let key = serde_json::to_vec(&(
                &vc.description,
                &vc.kind,
                &vc.free_vars,
                &vc.premises,
                &vc.goal,
                &vc.observed_exprs,
            ))
            .map_err(|err| err.to_string())?;
            let id = *self.index.entry(key).or_insert_with(|| {
                let id = self.conditions.len();
                self.conditions.push(condition);
                id
            });
            indices.push(id);
        }
        Ok(indices)
    }

    pub(crate) fn finish(self, observations: &[Value]) -> Result<Option<Value>, ScalarError> {
        if self.conditions.is_empty() {
            return Ok(None);
        }
        let binding = canonical_json_sha256(&observations).map_err(|err| err.to_string())?;
        let proof = discharge_resource(&binding, &self.conditions)?;
        Ok(Some(
            json!({"observations_sha256":binding,"conditions":self.conditions,"kernel":proof}),
        ))
    }
}

/// Validate the shared proof for one resource expectation and profile.
/// The outer binding covers every ordered edit, including its outcome, trace,
/// paths and indices. Each batch must prove the corresponding statements.
pub fn validate_resource_campaign(edits: &[Value], proof: &Value) -> Result<(), ScalarError> {
    let invalid = || ScalarError::Invalid("inconsistent resource mutation proof".into());
    let checked = edits.iter().filter(|edit| {
        matches!(
            edit["outcome"].as_str(),
            Some("detected" | "survived" | "equivalent")
        )
    });
    if checked.clone().next().is_none() {
        return if proof.is_null() {
            Ok(())
        } else {
            Err(invalid())
        };
    }
    let digest = canonical_json_sha256(edits).map_err(|err| err.to_string())?;
    if proof["observations_sha256"] != digest {
        return Err(invalid());
    }
    let conditions: Vec<VcResult> =
        serde_json::from_value(proof["conditions"].clone()).map_err(|_| invalid())?;
    for edit in checked {
        let evidence = &edit["evidence"];
        let result = &evidence["result"];
        let indices = result["kernel_conditions"].as_array().ok_or_else(invalid)?;
        if evidence["compiled"] != true
            || indices.is_empty()
            || result["paths"].as_array().map(Vec::len) != Some(indices.len())
            || !indices
                .iter()
                .all(|i| i.as_u64().is_some_and(|n| n < conditions.len() as u64))
            || (edit["outcome"] == "detected"
                && (result["violation"] != 0
                    || result["refutation"]["outcome"]["status"] != "refuted"))
        {
            return Err(invalid());
        }
    }
    let kernel = &proof["kernel"];
    let expected = resource_kernel(&digest, &conditions, |i, fingerprint, group| {
        let value = &kernel["batches"][i]["receipt"];
        let receipt = serde_json::from_value(value.clone()).map_err(|_| invalid())?;
        let project =
            antt_discharge::emit_project("receiver", None, &[(fingerprint.to_owned(), group)])
                .map_err(|_| invalid())?;
        if !receipt_matches_vcs(Some(&project.project), fingerprint, group, &receipt) {
            return Err(invalid());
        }
        Ok(value.clone())
    })?;
    if kernel != &expected {
        return Err(invalid());
    }
    Ok(())
}
