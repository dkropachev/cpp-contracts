//! Finite-state model checking, fair Büchi/lasso leads-to temporal verification,
//! concrete trace certificate verification, proof-transfer non-promotion guards,
//! and multi-profile/feature verification orchestration.
//!
//! Strictly enforces:
//! - `progress.discharged_by_safety == false` (safety NEVER discharges liveness/progress)
//! - Explicit `FairnessPremise` tracking & omission-cycle witness generation
//! - Fail-closed non-promotion guard (`model-only` / `relation-only` / `supplemental-trace`
//!   receipts NEVER promote to unconditional source `ProofStatus::Proved`).

use contracts_antt::AnTTProjectInput;
use contracts_schema::{canonical_json_sha256, ProgressRecord, ProofStatus};
use serde::{Deserialize, Serialize};
use std::borrow::{Borrow, Cow};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

#[cfg(test)]
thread_local! {
    static TEST_COMPONENT_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_BFS_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn reset_temporal_test_counters() {
    TEST_COMPONENT_CALLS.with(|c| c.set(0));
    TEST_BFS_VISITS.with(|c| c.set(0));
}

#[cfg(test)]
fn test_component_calls() -> usize {
    TEST_COMPONENT_CALLS.with(|c| c.get())
}

#[cfg(test)]
fn test_bfs_visits() -> usize {
    TEST_BFS_VISITS.with(|c| c.get())
}

use crate::classify::build_progress_record;
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::evidence::VerificationReceipt;
use crate::model::VerificationTarget;

/// Canonical temporal step formula for each of the 6 reviewed C-3 premises (#504).
/// Shared identically by Rust (`rust_mir/progress.rs`) and C++ (`cpp_progress.rs`),
/// rejecting any unknown or unreviewed premise fail-closed (`None`).
pub fn premise_temporal_formula(premise: &str) -> Option<&'static str> {
    match premise {
        "runnable_eventually_polled" => Some("Leads Runnable Polled"),
        "wake_eventually_delivered" => Some("Leads Woken Runnable"),
        "timer_eventually_fires" => Some("Leads Armed Fired"),
        "peer_eventually_responds_or_closes" => {
            Some("Leads Waiting (Choice Responded ClosedOrError)")
        }
        "peer_eventually_signals_or_drops" => Some("Leads Waiting (Choice Signaled Dropped)"),
        "external_call_eventually_completes" => Some("Leads Entered Completed"),
        _ => None,
    }
}

/// Strongly typed finite-state identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct StateId(pub usize);

/// Directed labeled edge in a finite-state transition system.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Transition {
    pub from: StateId,
    pub event: String,
    pub to: StateId,
}

/// Named justice / weak-fairness premise over edges of a `FiniteModel`.
///
/// An infinite path is fair with respect to this premise iff it takes infinitely
/// many transitions whose `event` is listed in `fair_events` (or loops in a
/// terminal state).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FairnessPremise {
    pub name: String,
    pub statement: String,
    pub fair_events: BTreeSet<String>,
}

impl FairnessPremise {
    pub fn new(
        name: impl Into<String>,
        statement: impl Into<String>,
        fair_events: impl IntoIterator<Item = impl Into<String>>,
    ) -> Self {
        Self {
            name: name.into(),
            statement: statement.into(),
            fair_events: fair_events.into_iter().map(Into::into).collect(),
        }
    }

    /// Weak-fairness (justice) predicate on an edge of the full transition system:
    /// satisfied iff `edge.event` is in `fair_events` OR no edge in `fair_events`
    /// is enabled from `edge.from` (including terminal states).
    pub fn matches_edge(
        &self,
        edge: &Transition,
        all_edges: &BTreeMap<StateId, Vec<Transition>>,
        terminal_states: &BTreeSet<StateId>,
    ) -> bool {
        if self.fair_events.contains(&edge.event) {
            return true;
        }
        if edge.from == edge.to && terminal_states.contains(&edge.from) {
            return true;
        }
        let enabled_here = all_edges
            .get(&edge.from)
            .is_some_and(|out| out.iter().any(|e| self.fair_events.contains(&e.event)));
        !enabled_here
    }
}

/// Explicit finite-state transition system model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiniteModel {
    pub name: String,
    pub state_names: BTreeMap<StateId, String>,
    pub initial: StateId,
    pub transitions: Vec<Transition>,
    pub terminal_states: BTreeSet<StateId>,
    pub fairness: Vec<FairnessPremise>,
}

impl FiniteModel {
    pub fn new(name: impl Into<String>, initial: StateId) -> Self {
        let mut state_names = BTreeMap::new();
        state_names.insert(initial, format!("s{}", initial.0));
        Self {
            name: name.into(),
            state_names,
            initial,
            transitions: Vec::new(),
            terminal_states: BTreeSet::new(),
            fairness: Vec::new(),
        }
    }

    pub fn add_state(&mut self, id: StateId, label: impl Into<String>) {
        self.state_names.insert(id, label.into());
    }

    pub fn add_transition(&mut self, from: StateId, event: impl Into<String>, to: StateId) {
        self.state_names
            .entry(from)
            .or_insert_with(|| format!("s{}", from.0));
        self.state_names
            .entry(to)
            .or_insert_with(|| format!("s{}", to.0));
        self.transitions.push(Transition {
            from,
            event: event.into(),
            to,
        });
    }

    pub fn mark_terminal(&mut self, state: StateId) {
        self.terminal_states.insert(state);
        let has_self_loop = self
            .transitions
            .iter()
            .any(|t| t.from == state && t.to == state && t.event == "__terminal__");
        if !has_self_loop {
            self.add_transition(state, "__terminal__", state);
        }
    }

    pub fn add_fairness(&mut self, premise: FairnessPremise) {
        self.fairness.push(premise);
    }

    pub fn outgoing(&self, state: StateId) -> Vec<&Transition> {
        self.transitions
            .iter()
            .filter(|t| t.from == state)
            .collect()
    }
}

/// Outcome of BFS reachability & invariant checking.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum InvariantOutcome {
    Closed {
        initial: StateId,
        states: Vec<StateId>,
        transitions: Vec<Transition>,
    },
    Violated {
        initial: StateId,
        reason: String,
        /// Shortest concrete counterexample trace from `initial` to the violating state.
        trace: Vec<Transition>,
    },
    Unsupported {
        reason: String,
    },
}

/// Exhaustive BFS reachability and inductive safety invariant checker.
///
/// Explores reachable states up to `state_limit` and returns either the closed
/// transition graph or a shortest concrete counterexample trace to the first
/// violating state.
pub fn check_invariant<F>(
    model: &FiniteModel,
    violation: F,
    state_limit: usize,
) -> Result<InvariantOutcome, VerifyError>
where
    F: Fn(StateId) -> Option<String>,
{
    if state_limit == 0 {
        return Err(VerifyError::Temporal(
            "state_limit must be a positive integer".to_string(),
        ));
    }

    let mut todo = VecDeque::new();
    let mut parents: BTreeMap<StateId, Option<Transition>> = BTreeMap::new();
    let mut explored_edges = Vec::new();

    let mut outgoing = BTreeMap::<StateId, Vec<&Transition>>::new();
    for edge in &model.transitions {
        outgoing.entry(edge.from).or_default().push(edge);
    }
    todo.push_back(model.initial);
    parents.insert(model.initial, None);

    while let Some(state) = todo.pop_front() {
        if let Some(reason) = violation(state) {
            let mut trace = Vec::new();
            let mut cur = state;
            while let Some(Some(edge)) = parents.get(&cur) {
                trace.push(edge.clone());
                cur = edge.from;
            }
            trace.reverse();
            return Ok(InvariantOutcome::Violated {
                initial: model.initial,
                reason,
                trace,
            });
        }
        for &edge in outgoing.get(&state).into_iter().flatten() {
            if !parents.contains_key(&edge.to) {
                if parents.len() >= state_limit {
                    return Ok(InvariantOutcome::Unsupported {
                        reason: format!("state budget exhausted at limit {state_limit}"),
                    });
                }
                parents.insert(edge.to, Some(edge.clone()));
                todo.push_back(edge.to);
            }
            explored_edges.push(edge.clone());
        }
    }

    Ok(InvariantOutcome::Closed {
        initial: model.initial,
        states: parents.keys().copied().collect(),
        transitions: explored_edges,
    })
}

pub(crate) type Graph<E = Transition> = BTreeMap<StateId, Vec<E>>;

pub(crate) struct Visit<'a> {
    // FIFO discovery order also gives dequeue order, including ties in depth.
    pub(crate) order: usize,
    parent: Option<&'a Transition>,
}

pub(crate) fn bfs_in_subset<'a, E: Borrow<Transition>>(
    starts: &[StateId],
    edges: &'a Graph<E>,
    allowed: Option<&[StateId]>,
    destination: Option<StateId>,
) -> BTreeMap<StateId, Visit<'a>> {
    use std::collections::btree_map::Entry;
    let mut parents = BTreeMap::new();
    let mut todo = VecDeque::new();
    for &s in starts {
        if allowed.is_some_and(|set| set.binary_search(&s).is_err()) {
            continue;
        }
        let order = parents.len();
        if let Entry::Vacant(e) = parents.entry(s) {
            #[cfg(test)]
            TEST_BFS_VISITS.with(|c| c.set(c.get() + 1));
            e.insert(Visit {
                order,
                parent: None,
            });
            if destination == Some(s) {
                return parents;
            }
            todo.push_back(s);
        }
    }
    while let Some(src) = todo.pop_front() {
        for edge in edges.get(&src).into_iter().flatten() {
            let edge = edge.borrow();
            if allowed.is_some_and(|set| set.binary_search(&edge.to).is_err()) {
                continue;
            }
            let order = parents.len();
            if let Entry::Vacant(e) = parents.entry(edge.to) {
                #[cfg(test)]
                TEST_BFS_VISITS.with(|c| c.set(c.get() + 1));
                e.insert(Visit {
                    order,
                    parent: Some(edge),
                });
                if destination == Some(edge.to) {
                    return parents;
                }
                todo.push_back(edge.to);
            }
        }
    }
    parents
}

pub(crate) fn bfs<'a, E: Borrow<Transition>>(
    starts: &[StateId],
    edges: &'a Graph<E>,
    destination: Option<StateId>,
) -> BTreeMap<StateId, Visit<'a>> {
    bfs_in_subset(starts, edges, None, destination)
}

pub(crate) fn reconstruct_path(
    parents: &BTreeMap<StateId, Visit<'_>>,
    end: StateId,
) -> Vec<Transition> {
    let mut path = Vec::new();
    let mut cur = end;
    while let Some(edge) = parents.get(&cur).and_then(|visit| visit.parent) {
        path.push(edge.clone());
        cur = edge.from;
    }
    path.reverse();
    path
}

pub(crate) fn shortest_path<E: Borrow<Transition>>(
    starts: &[StateId],
    edges: &Graph<E>,
    end: StateId,
) -> Vec<Transition> {
    reconstruct_path(&bfs(starts, edges, Some(end)), end)
}

pub(crate) fn shortest_path_in_component<E: Borrow<Transition>>(
    start: StateId,
    edges: &Graph<E>,
    members: &[StateId],
    end: StateId,
) -> Vec<Transition> {
    reconstruct_path(&bfs_in_subset(&[start], edges, Some(members), Some(end)), end)
}

// Iterative Kosaraju. Both passes stay inside the selected subgraph, including
// when unreachable states have edges into it. Components are in topological order.
pub(crate) fn components<E: Borrow<Transition>>(
    states: &[StateId],
    edges: &Graph<E>,
) -> Vec<Vec<StateId>> {
    #[cfg(test)]
    TEST_COMPONENT_CALLS.with(|c| c.set(c.get() + 1));
    let mut reverse: BTreeMap<_, Vec<_>> = states.iter().map(|&s| (s, vec![])).collect();
    for s in states {
        for edge in &edges[s] {
            if let Some(pred) = reverse.get_mut(&edge.borrow().to) {
                pred.push(*s);
            }
        }
    }
    let mut seen = BTreeSet::new();
    let mut finish = Vec::with_capacity(states.len());
    for &start in states {
        if !seen.insert(start) {
            continue;
        }
        let mut stack = vec![(start, edges[&start].iter())];
        while let Some((s, remaining)) = stack.last_mut() {
            if let Some(edge) = remaining.next() {
                let edge = edge.borrow();
                if reverse.contains_key(&edge.to) && seen.insert(edge.to) {
                    stack.push((edge.to, edges[&edge.to].iter()));
                }
            } else {
                finish.push(*s);
                stack.pop();
            }
        }
    }
    let mut result = Vec::new();
    for s in finish.into_iter().rev() {
        if !seen.remove(&s) {
            continue;
        }
        let mut component = vec![s];
        let mut i = 0;
        while i < component.len() {
            for &prev in &reverse[&component[i]] {
                if seen.remove(&prev) {
                    component.push(prev);
                }
            }
            i += 1;
        }
        result.push(component);
    }
    result
}

fn sorted_members(component: &[StateId]) -> Cow<'_, [StateId]> {
    if component.is_sorted() {
        Cow::Borrowed(component)
    } else {
        let mut sorted = component.to_vec();
        sorted.sort_unstable();
        Cow::Owned(sorted)
    }
}

fn find_premise_witness<'a, E: Borrow<Transition>>(
    members: &[StateId],
    edges: &'a Graph<E>,
    premise: &FairnessPremise,
    terminal_states: &BTreeSet<StateId>,
    mut is_enabled: impl FnMut(StateId) -> bool,
) -> Option<&'a Transition> {
    members.iter().find_map(|&s| {
        let mut outgoing = edges[&s]
            .iter()
            .map(Borrow::borrow)
            .filter(|e| members.binary_search(&e.to).is_ok());
        let first = outgoing.next()?;
        if premise.fair_events.contains(&first.event)
            || (first.from == first.to && terminal_states.contains(&first.from))
            || !is_enabled(s)
        {
            return Some(first);
        }
        outgoing.find(|e| {
            premise.fair_events.contains(&e.event)
                || (e.from == e.to && terminal_states.contains(&e.from))
        })
    })
}

fn component_is_fair_cyclic<E: Borrow<Transition>>(
    component: &[StateId],
    edges: &Graph<E>,
    premises: &[&FairnessPremise],
    enabled_by_premise: &[&BTreeSet<StateId>],
    terminal_states: &BTreeSet<StateId>,
) -> bool {
    let start = component[0];
    if component.len() == 1 && !edges[&start].iter().any(|e| e.borrow().to == start) {
        return false;
    }
    let members = sorted_members(component);
    premises
        .iter()
        .zip(enabled_by_premise)
        .all(|(premise, enabled)| {
            find_premise_witness(&members, edges, premise, terminal_states, |s| {
                enabled.contains(&s)
            })
            .is_some()
        })
}

type FairCyclicComponent<'a> = (StateId, Cow<'a, [StateId]>, Vec<&'a Transition>);

fn first_fair_cyclic_component<'a, E: Borrow<Transition>>(
    order: &'a [Vec<StateId>],
    edges: &'a Graph<E>,
    premises: &[&FairnessPremise],
    enabled_by_premise: &[&BTreeSet<StateId>],
    terminal_states: &BTreeSet<StateId>,
) -> Option<FairCyclicComponent<'a>> {
    for component in order {
        let start = component[0];
        if component.len() == 1 && !edges[&start].iter().any(|e| e.borrow().to == start) {
            continue;
        }
        let members = sorted_members(component);
        let mut witnesses = Vec::with_capacity(premises.len().max(1));
        let mut ok = true;
        for (premise, enabled) in premises.iter().zip(enabled_by_premise) {
            match find_premise_witness(&members, edges, premise, terminal_states, |s| {
                enabled.contains(&s)
            }) {
                Some(w) => witnesses.push(w),
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        if witnesses.is_empty() {
            let first = members
                .iter()
                .flat_map(|s| {
                    edges[s]
                        .iter()
                        .map(Borrow::borrow)
                        .filter(|e| members.binary_search(&e.to).is_ok())
                })
                .next()
                .unwrap();
            witnesses.push(first);
        }
        return Some((start, members, witnesses));
    }
    None
}

pub(crate) fn fair_cyclic_components<'a, E: Borrow<Transition>>(
    order: &'a [Vec<StateId>],
    edges: &'a Graph<E>,
    full_edges: &'a Graph,
    premises: &'a [&FairnessPremise],
    terminal_states: &'a BTreeSet<StateId>,
) -> impl Iterator<Item = (StateId, Cow<'a, [StateId]>, Vec<&'a Transition>)> + 'a {
    // Memoize per-(premise, state) enablement checks across components so
    // full_edges[s] is scanned at most once per queried (premise, state).
    let mut enabled_cache: HashMap<(usize, StateId), bool> = HashMap::new();
    order.iter().filter_map(move |component| {
        let start = component[0];
        if component.len() == 1 && !edges[&start].iter().any(|e| e.borrow().to == start) {
            return None;
        }
        let members = sorted_members(component);
        let mut witnesses = Vec::with_capacity(premises.len().max(1));
        for (p_idx, premise) in premises.iter().enumerate() {
            let witness = find_premise_witness(&members, edges, premise, terminal_states, |s| {
                *enabled_cache.entry((p_idx, s)).or_insert_with(|| {
                    full_edges
                        .get(&s)
                        .is_some_and(|out| out.iter().any(|e| premise.fair_events.contains(&e.event)))
                })
            })?;
            witnesses.push(witness);
        }
        if witnesses.is_empty() {
            let first = members
                .iter()
                .flat_map(|s| {
                    edges[s]
                        .iter()
                        .map(Borrow::borrow)
                        .filter(|e| members.binary_search(&e.to).is_ok())
                })
                .next()
                .unwrap();
            witnesses.push(first);
        }
        Some((start, members, witnesses))
    })
}

/// Connect service witnesses strictly within their strongly connected component.
/// Because any path between two vertices of an SCC stays inside that SCC,
/// restricting BFS to `members` yields the exact shortest cycle segments
/// without exploring unrelated states outside the SCC.
pub(crate) fn fair_cycle<E: Borrow<Transition>>(
    graph: &Graph<E>,
    members: &[StateId],
    start: StateId,
    witnesses: &[&Transition],
) -> Vec<Transition> {
    let members = sorted_members(members);
    let mut cycle = Vec::new();
    let mut current = start;
    for &w in witnesses {
        if current != w.from {
            cycle.extend(shortest_path_in_component(current, graph, &members, w.from));
        }
        cycle.push(w.clone());
        current = w.to;
    }
    if current != start {
        cycle.extend(shortest_path_in_component(current, graph, &members, start));
    }
    cycle
}

/// Concrete fair Büchi lasso counterexample `(prefix, trigger, suffix, cycle)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LassoWitness {
    pub prefix: Vec<Transition>,
    pub trigger: StateId,
    pub suffix: Vec<Transition>,
    pub cycle: Vec<Transition>,
    pub omitted_premises: Vec<String>,
}

/// Result of checking `G(trigger -> F target)` under explicit `FairnessPremise`s.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FairLeadsToReport {
    pub status: ProofStatus,
    pub progress: ProgressRecord,
    pub active_premises: Vec<String>,
    pub omitted_premises: Vec<String>,
    pub trigger_count: usize,
    pub pending_count: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lasso: Option<LassoWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
}

struct ClosedLeadsToModel {
    initial: StateId,
    edges: Graph,
    all_states: Vec<StateId>,
    predecessors: BTreeMap<StateId, Vec<StateId>>,
    all_sccs: Vec<Vec<StateId>>,
    /// For each premise index in `model.fairness`, the set of states where
    /// at least one outgoing edge in `edges` belongs to `premise.fair_events`.
    enabled_by_premise: Vec<BTreeSet<StateId>>,
}

enum PreparedModel {
    Unsupported(String),
    Ready(ClosedLeadsToModel),
}

impl ClosedLeadsToModel {
    fn prepare(model: &FiniteModel) -> Result<PreparedModel, VerifyError> {
        let closure = check_invariant(model, |_| None, model.state_names.len().max(1) + 1024)?;
        let InvariantOutcome::Closed {
            initial,
            states,
            transitions,
        } = closure
        else {
            return Ok(PreparedModel::Unsupported(
                "incomplete state space closure".to_string(),
            ));
        };

        let mut edges: Graph = states.iter().map(|&s| (s, Vec::new())).collect();
        for e in transitions {
            edges.entry(e.from).or_default().push(e);
        }

        if edges.values().any(|out| out.is_empty()) {
            return Ok(PreparedModel::Unsupported(
                "expected a reachable total transition system (found dead-end or unreachable state)"
                    .to_string(),
            ));
        }

        let all_states: Vec<StateId> = edges.keys().copied().collect();
        let mut predecessors = BTreeMap::<StateId, Vec<StateId>>::new();
        let mut event_to_premises: HashMap<&str, Vec<usize>> = HashMap::new();
        for (p_idx, premise) in model.fairness.iter().enumerate() {
            for ev in &premise.fair_events {
                event_to_premises.entry(ev.as_str()).or_default().push(p_idx);
            }
        }
        let mut enabled_by_premise = vec![BTreeSet::new(); model.fairness.len()];
        for (&s, out) in &edges {
            for edge in out {
                predecessors.entry(edge.to).or_default().push(edge.from);
                if let Some(p_indices) = event_to_premises.get(edge.event.as_str()) {
                    for &p_idx in p_indices {
                        enabled_by_premise[p_idx].insert(s);
                    }
                }
            }
        }
        let all_sccs = components(&all_states, &edges);

        Ok(PreparedModel::Ready(Self {
            initial,
            edges,
            all_states,
            predecessors,
            all_sccs,
            enabled_by_premise,
        }))
    }
}

struct PreparedLeadsToQuery<'a> {
    model: &'a FiniteModel,
    closed: &'a ClosedLeadsToModel,
    reachable: BTreeMap<StateId, Visit<'a>>,
    triggers: Vec<StateId>,
    outside: Graph<&'a Transition>,
    pending_sccs: Vec<Vec<StateId>>,
}

impl<'a> PreparedLeadsToQuery<'a> {
    fn build<Tr, Ta>(
        model: &'a FiniteModel,
        closed: &'a ClosedLeadsToModel,
        trigger: Tr,
        target: Ta,
    ) -> Self
    where
        Tr: Fn(StateId) -> bool,
        Ta: Fn(StateId) -> bool,
    {
        let reachable = bfs(&[closed.initial], &closed.edges, None);
        let triggers: Vec<StateId> = closed
            .all_states
            .iter()
            .copied()
            .filter(|&s| trigger(s))
            .collect();
        let mut outside: Graph<&'a Transition> = Graph::new();
        let mut outside_edge_count = 0usize;
        let mut full_edge_count = 0usize;
        for (&s, out) in &closed.edges {
            full_edge_count += out.len();
            if !target(s) {
                let filtered: Vec<&'a Transition> =
                    out.iter().filter(|e| !target(e.to)).collect();
                outside_edge_count += filtered.len();
                outside.insert(s, filtered);
            }
        }
        let pending_sccs = if triggers.is_empty() {
            Vec::new()
        } else {
            let pending_starts: Vec<StateId> = triggers
                .iter()
                .copied()
                .filter(|s| outside.contains_key(s))
                .collect();
            let pending = bfs(&pending_starts, &outside, None);
            if pending.len() == closed.all_states.len() && outside_edge_count == full_edge_count {
                // Pending graph is identical to the full graph: reuse its SCC decomposition.
                closed.all_sccs.clone()
            } else {
                let pending_states: Vec<StateId> = pending.keys().copied().collect();
                components(&pending_states, &outside)
            }
        };
        Self {
            model,
            closed,
            reachable,
            triggers,
            outside,
            pending_sccs,
        }
    }

    fn evaluate(&self, omit_premises: &[&str]) -> Result<FairLeadsToReport, VerifyError> {
        let omit_set: BTreeSet<&str> = omit_premises.iter().copied().collect();
        for &name in &omit_set {
            if !self.model.fairness.iter().any(|p| p.name == name) {
                return Err(VerifyError::Temporal(format!(
                    "unknown omitted fairness premise `{name}`"
                )));
            }
        }

        if self.reachable.len() != self.closed.edges.len() {
            let progress = build_progress_record(ProofStatus::Unsupported, Vec::new())?;
            return Ok(FairLeadsToReport {
                status: ProofStatus::Unsupported,
                progress,
                active_premises: Vec::new(),
                omitted_premises: omit_premises.iter().map(|s| (*s).to_string()).collect(),
                trigger_count: 0,
                pending_count: 0,
                lasso: None,
                diagnostic: Some(
                    "expected a reachable total transition system (found dead-end or unreachable state)"
                        .to_string(),
                ),
            });
        }

        let mut active_premises = Vec::with_capacity(self.model.fairness.len());
        let mut active_enabled = Vec::with_capacity(self.model.fairness.len());
        let mut active_names = Vec::with_capacity(self.model.fairness.len());
        let mut active_statements = Vec::with_capacity(self.model.fairness.len());
        for (p_idx, p) in self.model.fairness.iter().enumerate() {
            if !omit_set.contains(p.name.as_str()) {
                active_premises.push(p);
                active_enabled.push(&self.closed.enabled_by_premise[p_idx]);
                active_names.push(p.name.clone());
                active_statements.push(p.statement.clone());
            }
        }

        // Check fairness viability in reverse topological order (sinks first):
        // skip fairness checks on any SCC that can already reach a downstream fair cycle,
        // and never allocate witness edge vectors during viability checking.
        let mut viable = BTreeSet::new();
        let mut todo = Vec::new();
        for component in self.closed.all_sccs.iter().rev() {
            let start = component[0];
            if viable.contains(&start) {
                continue;
            }
            if component_is_fair_cyclic(
                component,
                &self.closed.edges,
                &active_premises,
                &active_enabled,
                &self.model.terminal_states,
            ) {
                todo.push(start);
                while let Some(s) = todo.pop() {
                    if viable.insert(s) {
                        todo.extend(
                            self.closed
                                .predecessors
                                .get(&s)
                                .into_iter()
                                .flatten()
                                .copied(),
                        );
                    }
                }
            }
        }
        if viable.len() != self.reachable.len() {
            let progress = build_progress_record(ProofStatus::Unsupported, active_statements)?;
            return Ok(FairLeadsToReport {
                status: ProofStatus::Unsupported,
                progress,
                active_premises: active_names,
                omitted_premises: omit_premises.iter().map(|s| (*s).to_string()).collect(),
                trigger_count: 0,
                pending_count: 0,
                lasso: None,
                diagnostic: Some(
                    "fairness premises exclude all fair continuations from at least one reachable state"
                        .to_string(),
                ),
            });
        }

        if self.triggers.is_empty() {
            let progress = build_progress_record(ProofStatus::Unsupported, active_statements)?;
            return Ok(FairLeadsToReport {
                status: ProofStatus::Unsupported,
                progress,
                active_premises: active_names,
                omitted_premises: omit_premises.iter().map(|s| (*s).to_string()).collect(),
                trigger_count: 0,
                pending_count: 0,
                lasso: None,
                diagnostic: Some("trigger predicate is unreachable".to_string()),
            });
        }

        let pending_count: usize = self.pending_sccs.iter().map(Vec::len).sum();
        if let Some((start, members, witnesses)) = first_fair_cyclic_component(
            &self.pending_sccs,
            &self.outside,
            &active_premises,
            &active_enabled,
            &self.model.terminal_states,
        ) {
            let cycle = fair_cycle(&self.outside, &members, start, &witnesses);
            let pending_starts: Vec<StateId> = self
                .triggers
                .iter()
                .copied()
                .filter(|s| self.outside.contains_key(s))
                .collect();
            let suffix = shortest_path(&pending_starts, &self.outside, start);
            let origin = suffix.first().map(|e| e.from).unwrap_or(start);
            let prefix = reconstruct_path(&self.reachable, origin);

            let progress = build_progress_record(ProofStatus::Violated, active_statements)?;
            return Ok(FairLeadsToReport {
                status: ProofStatus::Violated,
                progress,
                active_premises: active_names,
                omitted_premises: omit_premises.iter().map(|s| (*s).to_string()).collect(),
                trigger_count: self.triggers.len(),
                pending_count,
                lasso: Some(LassoWitness {
                    prefix,
                    trigger: origin,
                    suffix,
                    cycle,
                    omitted_premises: omit_premises.iter().map(|s| (*s).to_string()).collect(),
                }),
                diagnostic: Some(format!(
                    "fair Büchi lasso counterexample found from trigger state s{}",
                    origin.0
                )),
            });
        }

        // Discharged under explicit fairness premises -> max `Conditional`, NEVER unconditional `Proved`.
        // Finite paths may force completion even without a fairness premise.
        // The closed model itself remains a premise of any such result.
        let statements = if active_statements.is_empty() {
            vec!["All executions follow paths in the supplied total transition system".into()]
        } else {
            active_statements
        };
        let progress = build_progress_record(ProofStatus::Conditional, statements)?;
        Ok(FairLeadsToReport {
            status: ProofStatus::Conditional,
            progress,
            active_premises: active_names,
            omitted_premises: omit_premises.iter().map(|s| (*s).to_string()).collect(),
            trigger_count: self.triggers.len(),
            pending_count,
            lasso: None,
            diagnostic: None,
        })
    }
}

/// Check `G(trigger -> F target)` over all fair infinite paths of `model`.
///
/// - Rejects non-total transition systems (dead ends) fail-closed.
/// - Rejects vacuous fairness premises that exclude all continuations from any state.
/// - Returns `ProofStatus::Conditional` (NEVER unconditional `Proved`) when all
///   fair paths satisfy the leads-to obligation under explicit fairness premises,
///   and `ProofStatus::Violated` with a concrete fair Büchi lasso when violated!
/// - Strictly enforces `progress.discharged_by_safety == false`.
pub fn check_fair_leads_to<Tr, Ta>(
    model: &FiniteModel,
    trigger: Tr,
    target: Ta,
    omit_premises: &[&str],
) -> Result<FairLeadsToReport, VerifyError>
where
    Tr: Fn(StateId) -> bool,
    Ta: Fn(StateId) -> bool,
{
    for &name in omit_premises {
        if !model.fairness.iter().any(|p| p.name == name) {
            return Err(VerifyError::Temporal(format!(
                "unknown omitted fairness premise `{name}`"
            )));
        }
    }
    let closed = match ClosedLeadsToModel::prepare(model)? {
        PreparedModel::Ready(c) => c,
        PreparedModel::Unsupported(reason) => {
            let progress = build_progress_record(ProofStatus::Unsupported, Vec::new())?;
            return Ok(FairLeadsToReport {
                status: ProofStatus::Unsupported,
                progress,
                active_premises: Vec::new(),
                omitted_premises: omit_premises.iter().map(|s| (*s).to_string()).collect(),
                trigger_count: 0,
                pending_count: 0,
                lasso: None,
                diagnostic: Some(reason),
            });
        }
    };
    let query = PreparedLeadsToQuery::build(model, &closed, trigger, target);
    query.evaluate(omit_premises)
}

/// Omission-cycle witness report verifying that dropping each `FairnessPremise`
/// produces a genuine violating lasso (proving every premise is load-bearing).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmissionWitnessReport {
    pub full_report: FairLeadsToReport,
    pub omissions: BTreeMap<String, FairLeadsToReport>,
    pub all_premises_necessary: bool,
}

/// Verify leads-to under all premises AND generate an omission-cycle witness for
/// every individual fairness premise.
pub fn check_fair_leads_to_with_omissions<Tr, Ta>(
    model: &FiniteModel,
    trigger: Tr,
    target: Ta,
) -> Result<OmissionWitnessReport, VerifyError>
where
    Tr: Fn(StateId) -> bool,
    Ta: Fn(StateId) -> bool,
{
    let closed = match ClosedLeadsToModel::prepare(model)? {
        PreparedModel::Ready(c) => c,
        PreparedModel::Unsupported(reason) => {
            let make_unsupported = |omitted: Vec<String>| -> Result<FairLeadsToReport, VerifyError> {
                let progress = build_progress_record(ProofStatus::Unsupported, Vec::new())?;
                Ok(FairLeadsToReport {
                    status: ProofStatus::Unsupported,
                    progress,
                    active_premises: Vec::new(),
                    omitted_premises: omitted,
                    trigger_count: 0,
                    pending_count: 0,
                    lasso: None,
                    diagnostic: Some(reason.clone()),
                })
            };
            let full_report = make_unsupported(Vec::new())?;
            let mut omissions = BTreeMap::new();
            for premise in &model.fairness {
                omissions.insert(
                    premise.name.clone(),
                    make_unsupported(vec![premise.name.clone()])?,
                );
            }
            return Ok(OmissionWitnessReport {
                full_report,
                omissions,
                all_premises_necessary: false,
            });
        }
    };
    let query = PreparedLeadsToQuery::build(model, &closed, &trigger, &target);
    let full_report = query.evaluate(&[])?;
    let mut omissions = BTreeMap::new();
    let mut all_necessary = true;
    for premise in &model.fairness {
        let rep = query.evaluate(&[premise.name.as_str()])?;
        if rep.status != ProofStatus::Violated || rep.lasso.is_none() {
            all_necessary = false;
        }
        omissions.insert(premise.name.clone(), rep);
    }
    Ok(OmissionWitnessReport {
        full_report,
        omissions,
        all_premises_necessary: all_necessary && !model.fairness.is_empty(),
    })
}

/// Simulation & proof-transfer certificate linking a concrete finite model to
/// an abstract model (strictly `guarantee_level = "relation-only"` — never promoted
/// to unconditional source `Proved`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceCertificate {
    pub schema_version: u32,
    pub kind: String,
    pub guarantee_level: String,
    pub concrete_model: String,
    pub abstract_model: String,
    pub abstraction_map: BTreeMap<StateId, StateId>,
    pub simulated_edges: usize,
    pub progress: ProgressRecord,
    pub theorem_name: String,
    pub certificate_sha256: String,
}

/// Fail-closed proof-transfer non-promotion guard.
///
/// Refuses any attempt to promote `model-only`, `relation-only`, or
/// `supplemental-trace` receipts to unconditional source `ProofStatus::Proved`.
pub fn enforce_non_promotion_guard(
    guarantee_level: &str,
    claimed_status: ProofStatus,
    progress: &ProgressRecord,
) -> Result<(), VerifyError> {
    if progress.discharged_by_safety {
        return Err(VerifyError::SafetyCannotDischargeProgress);
    }
    if progress.outcome == ProofStatus::Proved {
        return Err(VerifyError::ProgressSeparation(
            "progress outcome cannot be promoted to unconditional `proved`".to_string(),
        ));
    }
    if matches!(
        guarantee_level,
        "model-only" | "relation-only" | "supplemental-trace" | "preservation-assessment-only"
    ) && claimed_status == ProofStatus::Proved
    {
        return Err(VerifyError::IntegrityViolation(format!(
            "proof-transfer non-promotion guard: `{guarantee_level}` evidence cannot be promoted to unconditional `proved`"
        )));
    }
    Ok(())
}

/// Check simulation from `concrete` to `abstract_model` under `abstraction` and
/// emit a constructive `Transfer.antt` + `Temporal.antt` certificate project.
pub fn verify_trace_certificate<E: AnTTExecutor>(
    concrete: &FiniteModel,
    abstract_model: &FiniteModel,
    abstraction: &BTreeMap<StateId, StateId>,
    executor: &E,
) -> Result<(TraceCertificate, AnTTProjectInput), VerifyError> {
    // 1. Validate initial state mapping.
    let mapped_init = abstraction.get(&concrete.initial).copied().ok_or_else(|| {
        VerifyError::Temporal("abstraction map missing concrete initial state".to_string())
    })?;
    if mapped_init != abstract_model.initial {
        return Err(VerifyError::Temporal(format!(
            "initial state simulation mismatch: alpha(s{}) = s{}, expected s{}",
            concrete.initial.0, mapped_init.0, abstract_model.initial.0
        )));
    }

    // 2. Validate terminal state correspondence.
    for (&cs, &as_) in abstraction {
        if concrete.terminal_states.contains(&cs) != abstract_model.terminal_states.contains(&as_) {
            return Err(VerifyError::Temporal(format!(
                "terminal state mismatch for concrete s{} -> abstract s{}",
                cs.0, as_.0
            )));
        }
    }

    // 3. Validate every concrete transition maps to a matching abstract transition (or stutter).
    let abstract_steps: BTreeSet<(StateId, &str, StateId)> = abstract_model
        .transitions
        .iter()
        .map(|t| (t.from, t.event.as_str(), t.to))
        .collect();
    for edge in &concrete.transitions {
        let a_from = abstraction.get(&edge.from).copied().ok_or_else(|| {
            VerifyError::Temporal(format!(
                "abstraction map missing concrete state s{}",
                edge.from.0
            ))
        })?;
        let a_to = abstraction.get(&edge.to).copied().ok_or_else(|| {
            VerifyError::Temporal(format!(
                "abstraction map missing concrete state s{}",
                edge.to.0
            ))
        })?;
        let is_stutter = a_from == a_to && edge.event.starts_with("tau");
        if !is_stutter && !abstract_steps.contains(&(a_from, edge.event.as_str(), a_to)) {
            return Err(VerifyError::Temporal(format!(
                "simulation failed: concrete edge s{} --{}--> s{} has no abstract match s{} --> s{}",
                edge.from.0, edge.event, edge.to.0, a_from.0, a_to.0
            )));
        }
    }

    // 4. Emit constructive AnTT certificate targeting packaged Temporal + Transfer libraries.
    let mut project = AnTTProjectInput::new("transfer");
    project.add_packaged_library("asynchronous/Temporal")?;
    project.add_packaged_library("verification/Transfer")?;
    let edge_count = concrete.transitions.len() as u64;
    let theorem_name = "transfer.trace_certificate".to_string();
    let lib = format!(
        "pub mod Temporal\n\
         pub mod Transfer\n\
         from Prim.Native.Nat use ℕ\n\
         from native.Bool use eqb\n\
         from std.Bool use Bool, true\n\
         from std.Path use refl, ◌≡◌\n\
         from transfer.Temporal use Eventually, now\n\n\
         pub trace_certificate : Eventually (λ t. eqb t {edge_count} ≡ true) {edge_count}\n\
         trace_certificate = now refl\n"
    );
    project.add_file("src/Lib.antt", lib);
    project.show_theorem(theorem_name.clone());

    let receipt = executor.execute(&project)?;
    receipt.verify_integrity()?;

    let progress = build_progress_record(
        ProofStatus::Conditional,
        concrete
            .fairness
            .iter()
            .map(|p| p.statement.clone())
            .collect(),
    )?;
    enforce_non_promotion_guard("relation-only", ProofStatus::Conditional, &progress)?;

    let mut cert = TraceCertificate {
        schema_version: 1,
        kind: "trace-transfer-certificate".to_string(),
        guarantee_level: "relation-only".to_string(),
        concrete_model: concrete.name.clone(),
        abstract_model: abstract_model.name.clone(),
        abstraction_map: abstraction.clone(),
        simulated_edges: concrete.transitions.len(),
        progress,
        theorem_name,
        certificate_sha256: String::new(),
    };
    cert.certificate_sha256 = canonical_json_sha256(&cert)?;
    Ok((cert, project))
}

/// Profile specification for multi-profile/feature verification orchestration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProfileVerificationSpec {
    pub profile_id: String,
    pub feature_flags: Vec<String>,
    pub targets: Vec<VerificationTarget>,
}

/// Sealed multi-profile verification orchestration report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MultiProfileReport {
    pub schema_version: u32,
    pub kind: String,
    pub suite: String,
    pub overall_status: ProofStatus,
    pub profile_receipts: BTreeMap<String, VerificationReceipt>,
    pub feature_coverage: BTreeMap<String, Vec<String>>,
    pub report_sha256: String,
}

/// Multi-profile and feature-matrix verification orchestrator.
pub struct MultiProfileOrchestrator;

impl MultiProfileOrchestrator {
    pub fn run<E: AnTTExecutor>(
        suite_name: impl Into<String>,
        profiles: &[ProfileVerificationSpec],
        engine: &VerificationEngine<E>,
    ) -> Result<MultiProfileReport, VerifyError> {
        if profiles.is_empty() {
            return Err(VerifyError::Temporal(
                "multi-profile orchestrator requires at least one profile".to_string(),
            ));
        }
        let suite = suite_name.into();
        let mut profile_receipts = BTreeMap::new();
        let mut feature_coverage = BTreeMap::new();
        let mut all_verdicts = Vec::new();

        for spec in profiles {
            if profile_receipts.contains_key(&spec.profile_id) {
                return Err(VerifyError::Temporal(format!(
                    "duplicate profile_id `{}` in multi-profile run",
                    spec.profile_id
                )));
            }
            let receipt = engine.verify_targets(&suite, &spec.profile_id, &spec.targets)?;
            receipt.verify_integrity()?;
            all_verdicts.extend(receipt.verdicts.iter().cloned());
            feature_coverage.insert(spec.profile_id.clone(), spec.feature_flags.clone());
            profile_receipts.insert(spec.profile_id.clone(), receipt);
        }

        let overall_status = crate::classify::aggregate_proof_status(&all_verdicts);
        let mut report = MultiProfileReport {
            schema_version: 1,
            kind: "multi-profile-verification-report".to_string(),
            suite,
            overall_status,
            profile_receipts,
            feature_coverage,
            report_sha256: String::new(),
        };
        report.report_sha256 = canonical_json_sha256(&report)?;
        Ok(report)
    }
}

/// Language-neutral Tier 2 protocol fair-progress obligation specification.
///
/// Reusable across C++ (Seastar `gate`, `semaphore`, `condition_variable`, `rpc`, `http`)
/// and Rust (`scylla-rust-driver` retry/reconnection/pool protocols).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProtocolProgressSpec {
    pub protocol_id: String,
    pub model: FiniteModel,
    pub trigger_states: BTreeSet<StateId>,
    pub target_states: BTreeSet<StateId>,
    pub required_fairness_premises: Vec<String>,
}

/// Sealed result of verifying a Tier 2 protocol fair-progress obligation together
/// with mandatory per-premise omission counterexamples (fair Büchi lassos).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProtocolProgressVerification {
    pub protocol_id: String,
    pub status: ProofStatus,
    pub progress: ProgressRecord,
    pub positive_report: FairLeadsToReport,
    pub omission_counterexamples: BTreeMap<String, LassoWitness>,
    pub verification_sha256: String,
}

/// Verify a Tier 2 protocol fair-progress obligation fail-closed:
/// 1. All `required_fairness_premises` active -> `ProofStatus::Conditional`
///    (never unconditional `Proved`), `progress.discharged_by_safety == false`.
/// 2. Omitting ANY required fairness premise -> `ProofStatus::Violated` with a
///    concrete fair Büchi `LassoWitness` (proving non-vacuity and necessity of
///    every fairness premise).
pub fn verify_protocol_fair_progress(
    spec: &ProtocolProgressSpec,
) -> Result<ProtocolProgressVerification, VerifyError> {
    if spec.protocol_id.trim().is_empty() {
        return Err(VerifyError::Temporal(
            "protocol_id must be non-empty".to_string(),
        ));
    }
    if spec.required_fairness_premises.is_empty() {
        return Err(VerifyError::Temporal(format!(
            "protocol `{}` requires at least one explicit fairness premise",
            spec.protocol_id
        )));
    }
    let closed = match ClosedLeadsToModel::prepare(&spec.model)? {
        PreparedModel::Ready(c) => c,
        PreparedModel::Unsupported(reason) => {
            return Err(VerifyError::Temporal(format!(
                "protocol `{}` failed positive fair leads-to check (status=unsupported, diag=Some({reason:?}))",
                spec.protocol_id
            )));
        }
    };
    let query = PreparedLeadsToQuery::build(
        &spec.model,
        &closed,
        |s| spec.trigger_states.contains(&s),
        |s| spec.target_states.contains(&s),
    );
    let positive = query.evaluate(&[])?;
    if positive.status != ProofStatus::Conditional
        || positive.progress.discharged_by_safety
        || positive.active_premises.is_empty()
    {
        return Err(VerifyError::Temporal(format!(
            "protocol `{}` failed positive fair leads-to check (status={}, diag={:?})",
            spec.protocol_id, positive.status, positive.diagnostic
        )));
    }

    let mut omission_counterexamples = BTreeMap::new();
    for premise in &spec.required_fairness_premises {
        let omitted = query.evaluate(&[premise.as_str()])?;
        if omitted.status != ProofStatus::Violated {
            return Err(VerifyError::Temporal(format!(
                "protocol `{}` fairness premise `{premise}` is vacuous: omitting it produced status={} instead of violated",
                spec.protocol_id, omitted.status
            )));
        }
        let lasso = omitted.lasso.ok_or_else(|| {
            VerifyError::Temporal(format!(
                "protocol `{}` omission of `{premise}` violated without a concrete lasso witness",
                spec.protocol_id
            ))
        })?;
        omission_counterexamples.insert(premise.clone(), lasso);
    }

    let progress = positive.progress.clone();
    let mut verification = ProtocolProgressVerification {
        protocol_id: spec.protocol_id.clone(),
        status: ProofStatus::Conditional,
        progress,
        positive_report: positive,
        omission_counterexamples,
        verification_sha256: String::new(),
    };
    verification.verification_sha256 = canonical_json_sha256(&verification)?;
    Ok(verification)
}

/// Build a dual-kernel `AnTTProjectInput` using `asynchronous/Temporal.antt`
/// cryptographically bound to `verifications`, emitting one positive leads-to
/// theorem (`compose`) and one omission-refutation theorem (`propagate`) per protocol.
pub fn build_protocol_progress_antt_project(
    project_name: &str,
    verifications: &[ProtocolProgressVerification],
) -> Result<AnTTProjectInput, VerifyError> {
    if verifications.is_empty() {
        return Err(VerifyError::Temporal(
            "cannot build protocol progress AnTT project with zero verifications".to_string(),
        ));
    }
    let digest = canonical_json_sha256(verifications)?;
    let mut lib = format!(
        "-- Bound Tier 2 protocol fair-progress verifications digest: {digest}\n\
         pub mod Temporal\n\
         from Prim.Native.Nat use ℕ\n\
         from std.Bool use true, false\n\
         from std.Path use ◌≡◌\n\
         from {project_name}.Temporal use Leads, compose, propagate\n\n"
    );
    let mut project = AnTTProjectInput::new(project_name);
    project.add_packaged_library_as("asynchronous/Temporal", "src/Temporal.antt")?;

    for (idx, v) in verifications.iter().enumerate() {
        let leads_name = format!("protocol_{idx}_fair_leads_to");
        let omit_name = format!("protocol_{idx}_omission_refutes");
        lib.push_str(&format!(
            "-- Protocol: {} (sha256={})\n\
             pub {leads_name} : {{Start Mid Done : ℕ → Type 0}} → Leads Start Mid → Leads Mid Done → Leads Start Done\n\
             {leads_name} s1 s2 = compose s1 s2\n\n\
             pub {omit_name} : {{Start Done : ℕ → Type 0}} → Leads Start Done → ((t : ℕ) → Done t → false ≡ true) → (t : ℕ) → Start t → false ≡ true\n\
             {omit_name} step blocked = propagate step blocked\n\n",
            v.protocol_id, v.verification_sha256
        ));
        project.show_theorem(format!("{project_name}.{leads_name}"));
        project.show_theorem(format!("{project_name}.{omit_name}"));
    }

    project.add_file("src/Lib.antt", lib);
    Ok(project)
}

#[cfg(test)]
mod protocol_progress_tests {
    use super::*;

    #[test]
    fn targeted_bfs_stops_at_first_discovery_and_preserves_parallel_edges() {
        let mut model = FiniteModel::new("paths", StateId(0));
        for (from, event, to) in [
            (0, "first", 2),
            (0, "parallel", 2),
            (0, "other", 1),
            (2, "finish", 3),
            (2, "later", 4),
            (1, "tie", 3),
        ] {
            model.add_transition(StateId(from), event, StateId(to));
        }
        let mut graph: Graph<&Transition> = Graph::new();
        for edge in &model.transitions {
            graph.entry(edge.from).or_default().push(edge);
        }
        let paths = bfs(&[model.initial], &graph, Some(StateId(3)));
        assert!(!paths.contains_key(&StateId(4)));
        assert_eq!(
            reconstruct_path(&paths, StateId(3)),
            [model.transitions[0].clone(), model.transitions[3].clone()]
        );
        assert!(shortest_path(&[StateId(3)], &graph, StateId(0)).is_empty());
    }

    #[test]
    fn viability_visits_both_sinks_and_lasso_uses_first_fair_component() {
        let mut model = FiniteModel::new("sinks", StateId(0));
        model.add_transition(StateId(0), "left", StateId(1));
        model.add_transition(StateId(0), "right", StateId(2));
        model.mark_terminal(StateId(1));
        model.mark_terminal(StateId(2));
        let report = check_fair_leads_to(&model, |s| s == model.initial, |_| false, &[]).unwrap();
        let lasso = report.lasso.unwrap();
        assert_eq!(lasso.suffix, [model.transitions[1].clone()]);
        assert_eq!(lasso.cycle, [model.transitions[3].clone()]);
    }

    fn sample_gate_spec() -> ProtocolProgressSpec {
        let mut model = FiniteModel::new("sample_gate", StateId(0));
        model.add_state(StateId(0), "open");
        model.add_state(StateId(1), "closing");
        model.add_state(StateId(2), "closed");
        model.add_transition(StateId(0), "enter_or_idle", StateId(0));
        model.add_transition(StateId(0), "begin_close", StateId(1));
        model.add_transition(StateId(1), "holder_busy", StateId(1));
        model.add_transition(StateId(1), "last_holder_leaves", StateId(2));
        model.mark_terminal(StateId(2));
        model.add_fairness(FairnessPremise::new(
            "gate_holders_eventually_leave",
            "Every admitted gate holder eventually leaves so closing drains to closed.",
            ["last_holder_leaves"],
        ));
        ProtocolProgressSpec {
            protocol_id: "sample::gate::close".into(),
            model,
            trigger_states: BTreeSet::from([StateId(1)]),
            target_states: BTreeSet::from([StateId(2)]),
            required_fairness_premises: vec!["gate_holders_eventually_leave".into()],
        }
    }

    #[test]
    fn verifies_fair_leads_to_with_omission_lasso_and_rejects_vacuous_premises() {
        let spec = sample_gate_spec();
        let verified = verify_protocol_fair_progress(&spec).unwrap();
        assert_eq!(verified.status, ProofStatus::Conditional);
        assert!(!verified.progress.discharged_by_safety);
        assert!(verified
            .omission_counterexamples
            .contains_key("gate_holders_eventually_leave"));
        assert!(!verified.omission_counterexamples["gate_holders_eventually_leave"]
            .cycle
            .is_empty());

        // Negative control: vacuous premise (no busy loop so closing finishes unconditionally)
        // must fail closed!
        let mut vacuous = sample_gate_spec();
        vacuous
            .model
            .transitions
            .retain(|t| t.event != "holder_busy");
        assert!(verify_protocol_fair_progress(&vacuous).is_err());

        // Negative control: an unguarded livelock even under fairness must fail closed!
        let mut livelock = sample_gate_spec();
        livelock.model.add_transition(StateId(1), "last_holder_leaves", StateId(1));
        assert!(verify_protocol_fair_progress(&livelock).is_err());
    }

    #[test]
    fn omission_checks_decompose_graphs_once_and_cycle_reconstruction_stays_inside_scc() {
        let mut model = FiniteModel::new("two_premise_chain", StateId(0));
        model.add_transition(StateId(0), "start", StateId(1));
        model.add_transition(StateId(1), "wait1", StateId(1));
        model.add_transition(StateId(1), "step1", StateId(2));
        model.add_transition(StateId(2), "wait2", StateId(2));
        model.add_transition(StateId(2), "step2", StateId(3));
        model.mark_terminal(StateId(3));
        model.add_fairness(FairnessPremise::new("p1", "p1 holds", ["step1"]));
        model.add_fairness(FairnessPremise::new("p2", "p2 holds", ["step2"]));

        reset_temporal_test_counters();
        let report =
            check_fair_leads_to_with_omissions(&model, |s| s == StateId(1), |s| s == StateId(3))
                .unwrap();
        assert!(report.all_premises_necessary);
        assert_eq!(report.full_report.status, ProofStatus::Conditional);
        // Full graph + pending graph decomposed ONCE total across all 3 evaluations (full + 2 omissions).
        assert_eq!(test_component_calls(), 2);

        // When pending graph equals full graph (empty target), components() is called only ONCE.
        reset_temporal_test_counters();
        let no_target = check_fair_leads_to(&model, |s| s == StateId(0), |_| false, &[]).unwrap();
        assert_eq!(no_target.status, ProofStatus::Violated);
        assert_eq!(test_component_calls(), 1);

        // Cycle reconstruction must NOT explore states outside the fair SCC.
        let mut branch_graph: Graph<Transition> = Graph::new();
        let e01 = Transition {
            from: StateId(0),
            event: "a".into(),
            to: StateId(1),
        };
        let e10 = Transition {
            from: StateId(1),
            event: "b".into(),
            to: StateId(0),
        };
        let mut out0 = Vec::new();
        for detour in 10..200 {
            out0.push(Transition {
                from: StateId(0),
                event: "detour".into(),
                to: StateId(detour),
            });
            branch_graph.insert(
                StateId(detour),
                vec![Transition {
                    from: StateId(detour),
                    event: "loop".into(),
                    to: StateId(detour),
                }],
            );
        }
        out0.push(e01.clone());
        branch_graph.insert(StateId(0), out0);
        branch_graph.insert(StateId(1), vec![e10.clone()]);

        let scc = [StateId(0), StateId(1)];
        reset_temporal_test_counters();
        let cycle = fair_cycle(&branch_graph, &scc, StateId(0), &[&e10]);
        assert_eq!(cycle, vec![e01, e10]);
        // Only the 2 SCC states should be visited — none of the 190 outside detour states!
        assert_eq!(test_bfs_visits(), 2);
    }
}
