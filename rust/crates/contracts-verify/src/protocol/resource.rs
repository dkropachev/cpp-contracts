use super::*;
use std::collections::{btree_map::Entry, VecDeque};

impl System<'_> {
    // A protocol state can be reached with either balance. Never merge those
    // histories until the ownership bit agrees. Each pair is explored once.
    pub(super) fn resource(
        &self,
        acquire: &Names,
        release: &Names,
        held: &States,
        empty: &States,
    ) -> Result<Finding> {
        self.check_states(held)?;
        self.check_states(empty)?;
        require(
            !held.is_empty()
                && held.is_disjoint(empty)
                && !acquire.is_empty()
                && !release.is_empty()
                && acquire.is_disjoint(release)
                && acquire.union(release).all(|e| self.events.contains_key(e)),
            "resource requires distinct reachable effects and consistent ownership states",
        )?;
        let start = (self.model.initial, false);
        let mut queue = VecDeque::from([start]);
        let mut parents = BTreeMap::from([(start, None)]);
        while let Some((state, live)) = queue.pop_front() {
            for edge in &self.graph[&state] {
                let take = acquire.contains(&edge.event);
                let drop = release.contains(&edge.event);
                let after = take || (live && !drop);
                let violation = if live && take {
                    Some("duplicate acquisition")
                } else if !live && drop {
                    Some("release without ownership")
                } else if !live && held.contains(&state) {
                    Some("required resource absent")
                } else if live
                    && (empty.contains(&state) || self.model.terminal_states.contains(&state))
                {
                    Some("resource leaked")
                } else {
                    None
                };
                if let Some(why) = violation {
                    let mut finding =
                        Finding::violation(format!("{why} at {}", self.model.state_names[&state]));
                    let mut trace = vec![];
                    if (live && take) || (!live && drop) {
                        trace.push(edge.clone());
                    }
                    let mut current = (state, live);
                    while let Some(&(prev, e)) = parents[&current].as_ref() {
                        let step: &Transition = e;
                        trace.push(step.clone());
                        current = prev;
                    }
                    trace.reverse();
                    finding.traces.push(trace);
                    return Ok(finding);
                }
                let next = (edge.to, after);
                if let Entry::Vacant(slot) = parents.entry(next) {
                    slot.insert(Some(((state, live), edge)));
                    queue.push_back(next);
                }
            }
        }
        Ok(Finding::checked())
    }
}
