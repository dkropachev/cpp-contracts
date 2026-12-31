//! Finite, language-independent protocol contracts. Evidence here is about
//! the supplied transition system. It never certifies extraction or code.
mod controls;
pub use controls::{check_model_controls, ModelControls, Omission};
mod dispatch;
pub use dispatch::Dispatch;
mod drain;
pub use drain::{Job, Replacement};
mod observation;
mod resource;
mod response;
mod transitions;
pub use transitions::TransitionDomain;

use crate::temporal::{bfs, components, fair_cyclic_components, reconstruct_path, Graph};
use crate::{
    check_invariant, FairnessPremise, FiniteModel, InvariantOutcome, StateId, Transition,
    VerifyError,
};
use contracts_schema::{canonical_json_sha256, ProofStatus};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

type States = BTreeSet<StateId>;
type Names = BTreeSet<String>;
type Result<T> = std::result::Result<T, VerifyError>;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Protocol {
    pub name: String,
    /// Indices are the IDs in all claims and transitions.
    pub states: Vec<String>,
    pub initial: StateId,
    pub terminal: States,
    pub transitions: Vec<Step>,
    #[serde(default)]
    pub services: Vec<Service>,
    pub claims: Vec<Claim>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub from: StateId,
    pub event: String,
    pub to: StateId,
    pub cost: Option<u64>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Service {
    pub name: String,
    pub events: Names,
    pub provider: Provider,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Provider {
    Environment { assumption: String },
    Internal { requires: Names },
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Claim {
    Response {
        name: String,
        trigger: States,
        target: States,
        #[serde(default)]
        services: Names,
        /// Lexicographic natural tuple for each pending state, in state order.
        rank: Option<Vec<Vec<u64>>>,
        deadline: Option<u64>,
        #[serde(default)]
        forbidden: States,
    },
    Dispatch(Dispatch),
    Fault {
        name: String,
        event: String,
        at: States,
        recovery: String,
    },
    Drain {
        name: String,
        jobs: Vec<Job>,
    },
    Knowledge {
        name: String,
        report: States,
        truth: States,
        hidden: Names,
    },
    Resource {
        name: String,
        acquire: Names,
        release: Names,
        held: States,
        #[serde(default)]
        empty: States,
    },
    Invariant {
        name: String,
        forbidden: States,
    },
}

#[derive(Debug, Serialize)]
pub struct Report {
    pub scope: &'static str,
    pub model_sha256: String,
    pub passed: bool,
    pub unreachable: States,
    pub environment: BTreeMap<String, String>,
    pub services: BTreeMap<String, Finding>,
    pub claims: BTreeMap<String, Finding>,
}

#[derive(Debug, Serialize)]
pub struct Finding {
    pub outcome: ProofStatus,
    pub assumptions: Names,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub maximum_cost: Option<u64>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub generations: BTreeMap<String, usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub traces: Vec<Vec<Transition>>,
}

impl Finding {
    fn new(outcome: ProofStatus, diagnostic: impl Into<String>) -> Self {
        let diagnostic = diagnostic.into();
        Self {
            outcome,
            assumptions: Names::new(),
            diagnostic: (!diagnostic.is_empty()).then_some(diagnostic),
            maximum_cost: None,
            generations: BTreeMap::new(),
            traces: vec![],
        }
    }
    fn checked() -> Self {
        Self::new(ProofStatus::Conditional, "")
    }
    fn violation(message: impl Into<String>) -> Self {
        Self::new(ProofStatus::Violated, message)
    }
    pub fn unsupported(message: impl Into<String>) -> Self {
        Self::new(ProofStatus::Unsupported, message)
    }
    fn passed(&self) -> bool {
        self.outcome == ProofStatus::Conditional
    }
}

fn require(ok: bool, why: impl Into<String>) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(VerifyError::Temporal(why.into()))
    }
}

type CostIndex<'a> = BTreeMap<(StateId, &'a str, StateId), u64>;

struct System<'a> {
    model: FiniteModel,
    graph: Graph,
    events: BTreeMap<String, Vec<(StateId, StateId)>>,
    steps: &'a [Step],
    costs: std::cell::OnceCell<CostIndex<'a>>,
    fairness: BTreeMap<String, FairnessPremise>,
}

impl<'a> System<'a> {
    fn new(spec: &'a Protocol) -> Result<Self> {
        require(
            !spec.name.trim().is_empty() && !spec.claims.is_empty(),
            "model requires a name and claims",
        )?;
        let mut model = FiniteModel::new(&spec.name, spec.initial);
        let mut labels = BTreeSet::new();
        for (i, name) in spec.states.iter().enumerate() {
            require(
                !name.trim().is_empty() && labels.insert(name),
                "invalid or duplicate state name",
            )?;
            model.add_state(StateId(i), name);
        }
        let valid = |s: StateId| s.0 < spec.states.len();
        require(
            valid(spec.initial) && spec.terminal.iter().copied().all(valid),
            "unknown initial or terminal state",
        )?;
        let mut events = BTreeMap::<_, Vec<_>>::new();
        let mut seen = BTreeSet::new();
        for step in &spec.transitions {
            require(
                valid(step.from) && valid(step.to) && !spec.terminal.contains(&step.from),
                "unknown state or transition from a terminal",
            )?;
            require(
                !step.event.trim().is_empty() && step.event != "__terminal__",
                "invalid event name",
            )?;
            require(
                seen.insert((step.from, &step.event, step.to)),
                "duplicate transition",
            )?;
            model.add_transition(step.from, &step.event, step.to);
        }
        for &s in &spec.terminal {
            // No user edge can start here, so we can install the absorbing
            // edge directly without scanning all transitions per terminal.
            model.terminal_states.insert(s);
            model.add_transition(s, "__terminal__", s);
        }
        let InvariantOutcome::Closed {
            states,
            transitions,
            ..
        } = check_invariant(&model, |_| None, spec.states.len())?
        else {
            return Err(VerifyError::Temporal("incomplete graph".into()));
        };
        let mut graph: Graph = Graph::new();
        for edge in transitions {
            if !spec.terminal.contains(&edge.from) {
                events
                    .entry(edge.event.clone())
                    .or_default()
                    .push((edge.from, edge.to));
            }
            graph.entry(edge.from).or_default().push(edge);
        }
        require(
            graph.len() == states.len(),
            "reachable dead end requires a terminal marker",
        )?;
        model
            .transitions
            .retain(|edge| graph.contains_key(&edge.from));
        let mut fairness = BTreeMap::new();
        for service in &spec.services {
            require(
                !service.name.trim().is_empty()
                    && !service.events.is_empty()
                    && service.events.iter().all(|e| events.contains_key(e)),
                "invalid service name or events",
            )?;
            let statement = match &service.provider {
                Provider::Environment { assumption } => {
                    require(
                        !assumption.trim().is_empty(),
                        "missing environment assumption",
                    )?;
                    assumption
                }
                Provider::Internal { .. } => &service.name,
            };
            require(
                fairness
                    .insert(
                        service.name.clone(),
                        FairnessPremise::new(
                            &service.name,
                            statement,
                            service.events.iter().cloned(),
                        ),
                    )
                    .is_none(),
                "duplicate service",
            )?;
        }
        Ok(Self {
            model,
            graph,
            events,
            steps: &spec.transitions,
            costs: std::cell::OnceCell::new(),
            fairness,
        })
    }

    // Build one index on the first deadline lookup, after validation. Both
    // the keys and the lookup borrow event names from immutable transitions.
    fn cost(&self, edge: &Transition) -> Option<u64> {
        self.costs
            .get_or_init(|| {
                let mut costs = CostIndex::new();
                for step in self.steps {
                    if let Some(cost) = step.cost {
                        costs.insert((step.from, step.event.as_str(), step.to), cost);
                    }
                }
                costs
            })
            .get(&(edge.from, edge.event.as_str(), edge.to))
            .copied()
    }

    fn check_forbidden(&self, states: &States) -> Result<()> {
        require(
            states
                .iter()
                .all(|s| self.model.state_names.contains_key(s)),
            "unknown forbidden state",
        )
    }

    fn check_states(&self, states: &States) -> Result<()> {
        require(
            states.iter().all(|s| self.graph.contains_key(s)),
            "claim names an unknown or unreachable state",
        )
    }

    // Violation of weak fairness means there is an infinite suffix
    // continuously enabling the requested service without ever taking it.
    fn provider(&self, service: &Service, requires: &Names) -> Finding {
        let enabled: States = service
            .events
            .iter()
            .flat_map(|event| self.events[event].iter().map(|&(from, _)| from))
            .collect();
        let missed: Graph<&Transition> = enabled
            .iter()
            .map(|&s| {
                (
                    s,
                    self.graph[&s]
                        .iter()
                        .filter(|e| enabled.contains(&e.to) && !service.events.contains(&e.event))
                        .collect(),
                )
            })
            .collect();
        let premises: Vec<_> = requires.iter().map(|name| &self.fairness[name]).collect();
        let starts = enabled.into_iter().collect::<Vec<_>>();
        let starving = fair_cyclic_components(
            &components(&starts, &missed),
            &missed,
            &self.graph,
            &premises,
            &self.model.terminal_states,
        )
        .next()
        .map(|(s, _, _)| s);
        if let Some(s) = starving {
            Finding::violation(format!(
                "service can starve on cycle through {}",
                self.model.state_names[&s]
            ))
        } else {
            Finding::checked()
        }
    }

    fn services(&self, services: &[Service]) -> Result<BTreeMap<String, Finding>> {
        let mut result = BTreeMap::new();
        let mut waiting = BTreeMap::<_, Vec<_>>::new();
        let mut remaining = vec![0; services.len()];
        let mut ready = Vec::new();
        for (i, s) in services.iter().enumerate() {
            if let Provider::Internal { requires } = &s.provider {
                for name in requires {
                    require(
                        self.fairness.contains_key(name),
                        format!("unknown service {name}"),
                    )?;
                    waiting.entry(name).or_default().push(i);
                }
                remaining[i] = requires.len();
            }
            if remaining[i] == 0 {
                ready.push(i);
            }
        }
        while let Some(i) = ready.pop() {
            let service = &services[i];
            let finding = match &service.provider {
                Provider::Environment { .. } => {
                    let mut f = Finding::checked();
                    f.assumptions.insert(service.name.clone());
                    f
                }
                Provider::Internal { requires } => {
                    compose(&result, requires, || Ok(self.provider(service, requires)))?
                }
            };
            result.insert(service.name.clone(), finding);
            for &j in waiting.get(&service.name).into_iter().flatten() {
                remaining[j] -= 1;
                if remaining[j] == 0 {
                    ready.push(j);
                }
            }
        }
        require(
            result.len() == services.len(),
            "circular service dependencies",
        )?;
        Ok(result)
    }
}

fn compose(
    checked: &BTreeMap<String, Finding>,
    requires: &Names,
    check: impl FnOnce() -> Result<Finding>,
) -> Result<Finding> {
    let mut assumptions = Names::new();
    for name in requires {
        let Some(f) = checked.get(name) else {
            return Err(VerifyError::Temporal(format!("unknown service {name}")));
        };
        if !f.passed() {
            return Ok(Finding::unsupported(format!("unverified provider {name}")));
        }
        // Merge distinct providers directly. For shared premises, clone
        // only names that have not already been contributed.
        if assumptions.is_empty() {
            assumptions.clone_from(&f.assumptions);
        } else if assumptions.is_disjoint(&f.assumptions) {
            assumptions.extend(f.assumptions.iter().cloned());
        } else {
            // A provider may share only a few names with a much smaller set.
            // Compute the sorted difference before mutating the destination.
            let additions: Vec<_> = f.assumptions.difference(&assumptions).cloned().collect();
            assumptions.extend(additions);
        }
    }
    let mut f = check()?;
    f.assumptions = assumptions;
    Ok(f)
}

pub fn check_protocol(spec: &Protocol) -> Result<Report> {
    let sys = System::new(spec)?;
    let services = sys.services(&spec.services)?;
    let mut claims = BTreeMap::new();
    let mut responses = BTreeMap::new();
    let mut bindings = BTreeMap::new();
    let mut invariant_paths = None;
    for claim in &spec.claims {
        let (name, finding) = match claim {
            Claim::Drain { .. } | Claim::Fault { .. } | Claim::Dispatch(_) => continue,
            Claim::Response {
                name,
                trigger,
                target,
                services: needs,
                rank,
                deadline,
                forbidden,
            } => {
                responses.insert(name.as_str(), target);
                bindings.insert(
                    name.as_str(),
                    dispatch::Response {
                        trigger,
                        target,
                        forbidden,
                    },
                );
                sys.check_forbidden(forbidden)?;
                for states in [trigger, target] {
                    sys.check_states(states)?;
                }
                require(
                    !trigger.is_empty() && !target.is_empty() && trigger.is_disjoint(target),
                    "response needs nonempty, disjoint trigger and target",
                )?;
                (
                    name,
                    compose(&services, needs, || {
                        sys.response(
                            trigger,
                            target,
                            needs,
                            rank.as_deref(),
                            *deadline,
                            forbidden,
                        )
                    })?,
                )
            }
            Claim::Knowledge {
                name,
                report,
                truth,
                hidden,
            } => {
                sys.check_states(report)?;
                sys.check_states(truth)?;
                require(
                    !report.is_empty() && hidden.iter().all(|e| sys.events.contains_key(e)),
                    "empty report or unknown hidden event",
                )?;
                (name, sys.knowledge(report, truth, hidden))
            }
            Claim::Resource {
                name,
                acquire,
                release,
                held,
                empty,
            } => (name, sys.resource(acquire, release, held, empty)?),
            Claim::Invariant { name, forbidden } => {
                sys.check_forbidden(forbidden)?;
                require(!forbidden.is_empty(), "empty invariant")?;
                let mut finding = Finding::checked();
                if forbidden.iter().any(|s| sys.graph.contains_key(s)) {
                    // Reuse one FIFO search across failures. The first forbidden
                    // state in discovery order gives the original shortest trace.
                    let initial = sys.model.initial;
                    let (state, trace) = if forbidden.contains(&initial) {
                        (initial, Vec::new())
                    } else {
                        let paths = invariant_paths
                            .get_or_insert_with(|| bfs(&[initial], &sys.graph, None));
                        require(paths.len() == sys.graph.len(), "inconsistent reachability")?;
                        let state = forbidden
                            .iter()
                            .filter_map(|s| paths.get(s).map(|visit| (visit.order, *s)))
                            .min()
                            .ok_or_else(|| {
                                VerifyError::Temporal("inconsistent reachability".into())
                            })?
                            .1;
                        (state, reconstruct_path(paths, state))
                    };
                    finding = Finding::violation(format!(
                        "forbidden state {}",
                        sys.model.state_names[&state]
                    ));
                    finding.traces.push(trace);
                }
                (name, finding)
            }
        };
        require(
            !name.trim().is_empty() && claims.insert(name.clone(), finding).is_none(),
            "invalid or duplicate claim name",
        )?;
    }
    for claim in &spec.claims {
        let (name, finding) = match claim {
            Claim::Dispatch(site) => (&site.name, sys.dispatch(site, &bindings, &claims)?),
            Claim::Drain { name, jobs } => (name, drain::check(jobs, &responses, &claims)?),
            Claim::Fault {
                name,
                event,
                at,
                recovery,
            } => {
                let binding = bindings.get(recovery.as_str()).ok_or_else(|| {
                    VerifyError::Temporal(format!("unknown recovery response {recovery}"))
                })?;
                sys.check_states(at)?;
                require(
                    !at.is_empty() && !event.trim().is_empty() && event != "__terminal__",
                    "fault needs an event and interruption points",
                )?;
                // Require the exact set of sites and check every possible
                // destination, including nondeterministic recovery variants.
                let mut sites = States::new();
                let mut destinations = States::new();
                for &(from, to) in sys.events.get(event).into_iter().flatten() {
                    sites.insert(from);
                    destinations.insert(to);
                }
                let finding = if &sites != at {
                    Finding::unsupported(format!(
                        "fault {event} has missing or unexpected interruption points"
                    ))
                } else if !destinations.is_subset(binding.trigger) {
                    Finding::violation(format!("fault {event} can bypass recovery {recovery}"))
                } else if !claims[recovery].passed() {
                    Finding::unsupported(format!("unverified recovery {recovery}"))
                } else {
                    let mut f = Finding::checked();
                    f.assumptions = claims[recovery].assumptions.clone();
                    f
                };
                (name, finding)
            }
            _ => continue,
        };
        require(
            !name.trim().is_empty() && claims.insert(name.clone(), finding).is_none(),
            "invalid or duplicate claim name",
        )?;
    }
    Ok(Report {
        scope: "model-only",
        unreachable: sys
            .model
            .state_names
            .keys()
            .filter(|s| !sys.graph.contains_key(s))
            .copied()
            .collect(),
        environment: spec
            .services
            .iter()
            .filter_map(|s| match &s.provider {
                Provider::Environment { assumption } => Some((s.name.clone(), assumption.clone())),
                Provider::Internal { .. } => None,
            })
            .collect(),
        model_sha256: canonical_json_sha256(spec)?,
        passed: services
            .values()
            .chain(claims.values())
            .all(Finding::passed),
        services,
        claims,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compose_merges_reverse_and_interleaved_assumptions() {
        let provider = |names: &[&str]| {
            let mut finding = Finding::checked();
            finding.assumptions = names.iter().map(|name| name.to_string()).collect();
            finding
        };
        let checked = BTreeMap::from([
            ("first".to_owned(), provider(&["z"])),
            ("second".to_owned(), provider(&["a", "b", "y"])),
            ("third".to_owned(), provider(&["c", "x"])),
        ]);
        let requires = checked.keys().cloned().collect();
        let result = compose(&checked, &requires, || Ok(Finding::checked())).unwrap();
        assert_eq!(
            result.assumptions,
            provider(&["a", "b", "c", "x", "y", "z"]).assumptions
        );
    }

    #[test]
    fn compose_handles_partial_overlap_with_a_larger_provider() {
        let mut first = Finding::checked();
        first.assumptions.insert("shared".into());
        let mut second = Finding::checked();
        second.assumptions.insert("shared".into());
        second
            .assumptions
            .extend((0..100).map(|i| format!("worker-{i}")));
        let checked = BTreeMap::from([("first".to_owned(), first), ("second".to_owned(), second)]);
        let requires = checked.keys().cloned().collect();
        let result = compose(&checked, &requires, || Ok(Finding::checked())).unwrap();
        assert_eq!(result.assumptions, checked["second"].assumptions);
    }

    #[test]
    fn unbounded_callback_does_not_request_dispatch_costs() {
        let mut spec: Protocol = serde_json::from_str(include_str!(
            "../../../../../examples/protocol/callback.json"
        ))
        .unwrap();
        for claim in &mut spec.claims {
            if let Claim::Response { deadline, .. } = claim {
                *deadline = None;
            }
        }
        let report = check_protocol(&spec).unwrap();
        let sys = System::new(&spec).unwrap();
        let Claim::Dispatch(site) = &spec.claims[0] else {
            unreachable!()
        };
        let bindings = spec
            .claims
            .iter()
            .filter_map(|claim| {
                let Claim::Response {
                    name,
                    trigger,
                    target,
                    forbidden,
                    ..
                } = claim
                else {
                    return None;
                };
                Some((
                    name.as_str(),
                    dispatch::Response {
                        trigger,
                        target,
                        forbidden,
                    },
                ))
            })
            .collect();
        let finding = sys.dispatch(site, &bindings, &report.claims).unwrap();
        assert_eq!(
            finding.diagnostic.as_deref(),
            Some("callback first callback lacks dispatch or execution bound")
        );
        assert!(sys.costs.get().is_none());
    }

    #[test]
    fn costs_are_indexed_only_on_demand() {
        let spec: Protocol = serde_json::from_str(include_str!(
            "../../../../../examples/protocol/callback.json"
        ))
        .unwrap();
        let sys = System::new(&spec).unwrap();
        assert!(sys.costs.get().is_none());
        assert_eq!(sys.cost(&sys.graph[&spec.initial][0]), Some(1));
        assert_eq!(sys.costs.get().unwrap().len(), spec.transitions.len());
        assert_eq!(sys.cost(&sys.graph[&spec.initial][1]), Some(2));
    }
}
