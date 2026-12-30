use super::*;
use std::collections::{btree_map::Entry, VecDeque};

// Synchronize visible events, letting each run take hidden steps on its
// own. Build only reachable pairs. Bound both memory and candidate matches.
const PAIRS: usize = 100_000;
const MATCHES: usize = 1_000_000;
type Pair = (StateId, StateId);
type Parent<'a> = (Pair, Option<&'a Transition>, Option<&'a Transition>);

impl System<'_> {
    pub(super) fn knowledge<'a>(
        &'a self,
        report: &States,
        truth: &States,
        hidden: &Names,
    ) -> Finding {
        let start = (self.model.initial, self.model.initial);
        let mut parents: BTreeMap<Pair, Option<Parent>> = BTreeMap::from([(start, None)]);
        let mut todo = VecDeque::from([start]);
        let mut visible = BTreeMap::<_, Vec<_>>::new();
        let mut silent = BTreeMap::<_, Vec<_>>::new();
        for e in &self.model.transitions {
            if hidden.contains(&e.event) {
                silent.entry(e.from).or_default().push(e);
            } else if !self.model.terminal_states.contains(&e.from) {
                visible.entry((e.from, &e.event)).or_default().push(e);
            }
        }
        let mut budget = MATCHES;
        while let Some((a, b)) = todo.pop_front() {
            if report.contains(&a) && !truth.contains(&b) {
                let mut finding = Finding::violation(format!(
                    "{} is indistinguishable from {}",
                    self.model.state_names[&a], self.model.state_names[&b]
                ));
                let mut traces = vec![vec![], vec![]];
                let mut current = (a, b);
                while let Some((prev, left, right)) = parents[&current] {
                    if let Some(e) = left {
                        traces[0].push(e.clone());
                    }
                    if let Some(e) = right {
                        traces[1].push(e.clone());
                    }
                    current = prev;
                }
                for trace in &mut traces {
                    trace.reverse();
                }
                finding.traces = traces;
                return finding;
            }
            let Some(remaining) = budget.checked_sub(self.graph[&a].len()) else {
                return Finding::unsupported("observation match budget exhausted");
            };
            budget = remaining;
            let mut add = |left: Option<&'a Transition>, right: Option<&'a Transition>| {
                if budget == 0 || parents.len() >= PAIRS {
                    return false;
                }
                budget -= 1;
                let next = (left.map_or(a, |e| e.to), right.map_or(b, |e| e.to));
                if let Entry::Vacant(slot) = parents.entry(next) {
                    slot.insert(Some(((a, b), left, right)));
                    todo.push_back(next);
                }
                true
            };
            for e in &self.graph[&a] {
                if hidden.contains(&e.event) {
                    if !add(Some(e), None) {
                        return Finding::unsupported("observation budget exhausted");
                    }
                } else {
                    for &other in visible.get(&(b, &e.event)).into_iter().flatten() {
                        if !add(Some(e), Some(other)) {
                            return Finding::unsupported("observation budget exhausted");
                        }
                    }
                }
            }
            for &e in silent.get(&b).into_iter().flatten() {
                if !add(None, Some(e)) {
                    return Finding::unsupported("observation budget exhausted");
                }
            }
        }
        Finding::checked()
    }
}
