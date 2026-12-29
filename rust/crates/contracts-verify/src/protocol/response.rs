use super::*;
use crate::temporal::{bfs_reachable, components, fair_cycle, reconstruct_path};

impl System {
    pub(super) fn response(
        &self,
        trigger: &States,
        target: &States,
        needs: &Names,
        rank: Option<&[Vec<u64>]>,
        deadline: Option<u64>,
        forbidden: &States,
    ) -> Result<Finding> {
        if let Some(values) = rank {
            require(
                values.len() == self.model.state_names.len()
                    && !values[0].is_empty()
                    && values.iter().all(|v| v.len() == values[0].len()),
                "rank requires a fixed nonempty tuple per state",
            )?;
        }
        // Scope every check to the interval from any trigger to first response.
        let mut pending = Graph::new();
        let mut todo: Vec<_> = trigger.iter().copied().collect();
        while let Some(s) = todo.pop() {
            if pending.contains_key(&s) {
                continue;
            }
            if forbidden.contains(&s) {
                return Ok(Finding::violation(format!(
                    "forbidden while pending: {}",
                    self.model.state_names[&s]
                )));
            }
            let mut edges = vec![];
            for edge in &self.graph[&s] {
                let done = target.contains(&edge.to);
                if let Some(values) = rank {
                    let next = &values[edge.to.0];
                    if done != next.iter().all(|v| *v == 0)
                        || values[s.0].iter().all(|v| *v == 0)
                        || next > &values[s.0]
                    {
                        return Ok(Finding::violation(format!(
                            "invalid rank on {} --{}--> {}",
                            s.0, edge.event, edge.to.0
                        )));
                    }
                }
                if !done {
                    edges.push(edge.clone());
                    todo.push(edge.to);
                }
            }
            pending.insert(s, edges);
        }
        // Reachability and totality were checked once for the entire model.
        // Every reachable state can reach a bottom SCC, where cycling through
        // all edges satisfies weak fairness. Only pending SCCs can refute this
        // response, so unrelated callbacks never expand its search space.
        let premises = needs
            .iter()
            .map(|name| &self.fairness[name])
            .collect::<Vec<_>>();
        let states = pending.keys().copied().collect::<Vec<_>>();
        if let Some((start, witnesses)) = fair_cyclic_components(
            &states,
            &pending,
            &self.graph,
            &premises,
            &self.model.terminal_states,
        )
        .into_iter()
        .next()
        {
            let mut finding = Finding::violation(format!(
                "fair cycle through {} avoids the response",
                self.model.state_names[&start]
            ));
            finding
                .traces
                .push(self.pending_trace(trigger, &pending, start, &witnesses));
            return Ok(finding);
        }
        Ok(match deadline {
            Some(limit) => self.deadline(&pending, trigger, limit),
            None => Finding::checked(),
        })
    }

    // Reach a trigger in the full graph, then stay inside the pending
    // interval, including on the return path to the start of the cycle.
    fn pending_trace(
        &self,
        trigger: &States,
        pending: &Graph,
        start: StateId,
        witnesses: &[Transition],
    ) -> Vec<Transition> {
        let roots = trigger.iter().copied().collect::<Vec<_>>();
        let suffix = reconstruct_path(&bfs_reachable(&roots, pending), start);
        let origin = suffix.first().map_or(start, |edge| edge.from);
        let prefix = reconstruct_path(&bfs_reachable(&[self.model.initial], &self.graph), origin);
        let cycle = fair_cycle(pending, start, witnesses);
        [prefix, suffix, cycle].concat()
    }

    // Weak fairness cannot bound the finite number of times around a
    // positive-cost cycle. Collapse zero-cost SCCs, then solve longest paths
    // in reverse topological order, including the edge into the first target.
    fn deadline(&self, pending: &Graph, trigger: &States, limit: u64) -> Finding {
        let order = components(&pending.keys().copied().collect::<Vec<_>>(), pending);
        let mut component = BTreeMap::new();
        for (i, states) in order.iter().enumerate() {
            for &s in states {
                component.insert(s, i);
            }
        }
        let mut longest = vec![0; order.len()];
        for (i, states) in order.iter().enumerate().rev() {
            for s in states {
                for e in &self.graph[s] {
                    let Some(cost) = self.costs.get(&(e.from, e.event.clone(), e.to)) else {
                        return Finding::unsupported(format!("missing cost for {}", e.event));
                    };
                    let rest = match component.get(&e.to) {
                        Some(&j) if i == j => {
                            if *cost > 0 {
                                // The cycle need only repeat finitely many times.
                                // Infinite repetition could violate weak fairness.
                                let mut finding = Finding::violation(format!(
                                    "unbounded cost on cycle through {}",
                                    e.event
                                ));
                                finding.traces.push(self.pending_trace(
                                    trigger,
                                    pending,
                                    *s,
                                    std::slice::from_ref(e),
                                ));
                                return finding;
                            }
                            continue;
                        }
                        Some(&j) => longest[j],
                        None => 0,
                    };
                    let Some(total) = cost.checked_add(rest) else {
                        return Finding::violation("path cost exceeds every u64 deadline");
                    };
                    longest[i] = longest[i].max(total);
                }
            }
        }
        let maximum = trigger.iter().map(|s| longest[component[s]]).max().unwrap();
        let mut f = if maximum > limit {
            Finding::violation(format!("cost {maximum} exceeds deadline {limit}"))
        } else {
            Finding::checked()
        };
        f.maximum_cost = Some(maximum);
        f
    }
}
