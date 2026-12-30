//! Shared language-agnostic Tarjan SCC & two-tier bottom-up call-graph closure.
//!
//! Reusable by both C++ (Seastar RAII `~T()` + first-party helper chains, #187)
//! and Rust (`Drop::drop` + workspace callees, #500 B-2).
//!
//! Two strictly disjoint closure tiers (zero contamination, zero double-counting):
//! 1. **`closed_acyclic_nodes`** (strictly single-thread, non-blocking, acyclic):
//!    Admits `v` iff:
//!    - `v` does not participate in any recursive cycle (SCC of size > 1 or self-loop),
//!    - `v.is_acyclic && !v.has_external_callees && !v.has_external_destructor && !v.has_concurrent_protocol_sync`,
//!    - Every callee in `v.local_callees` and `v.destructor_callees` is already in
//!      `initially_closed` or itself admitted to `closed_acyclic_nodes`.
//! 2. **`closed_concurrent_protocol_nodes`** (verified Tier 2 concurrent-sync protocol closure):
//!    Admits `v` (strictly disjoint from `closed_acyclic_nodes`) iff:
//!    - `v` is NOT in `closed_acyclic_nodes` and NOT in `cyclic_nodes`,
//!    - `v.is_acyclic && !v.has_external_callees && !v.has_external_destructor`,
//!    - Every callee in `v.local_callees` and `v.destructor_callees` is in
//!      `closed_acyclic_nodes ∪ closed_concurrent_protocol_nodes`, AND
//!    - Either `v.has_concurrent_protocol_sync == true` (admitted ONLY when `v` has
//!      both a verified Tier 2 C-3 `//@ progress` protocol AND matches `#219`
//!      `environment/scheduler-and-resource-starvation`, capping verdict at
//!      `Conditional` with `unconditional_proved == false`), OR `v` calls at least
//!      one callee in `closed_concurrent_protocol_nodes`.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Language-neutral call-graph & destructor/drop summary for one function/method.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallGraphNode {
    pub id: String,
    pub is_acyclic: bool,
    pub has_external_callees: bool,
    pub has_external_destructor: bool,
    /// True ONLY when this node performs blocking concurrent synchronization
    /// backed by BOTH a verified Tier 2 C-3 concurrent-sync protocol AND `#219`
    /// `environment/scheduler-and-resource-starvation` (never enters
    /// `closed_acyclic_nodes`; capped at `Conditional`, `unconditional_proved == false`).
    #[serde(default)]
    pub has_concurrent_protocol_sync: bool,
    pub local_callees: BTreeSet<String>,
    pub destructor_callees: BTreeSet<String>,
}

/// Output of Tarjan SCC detection + two-tier bottom-up fixed-point closure.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosureResult {
    /// Nodes participating in a recursive cycle (SCC of size > 1 or self-loop).
    pub cyclic_nodes: BTreeSet<String>,
    /// Nodes whose local CFG and transitive local/destructor call graph are
    /// strictly single-thread, non-blocking, acyclic, and free of unverified
    /// external/open-world callees.
    pub closed_acyclic_nodes: BTreeSet<String>,
    /// Nodes strictly disjoint from `closed_acyclic_nodes` whose blocking
    /// concurrent synchronization (or transitive call to one) is backed by a
    /// verified Tier 2 C-3 protocol under `#219` `environment/scheduler-and-resource-starvation`.
    #[serde(default)]
    pub closed_concurrent_protocol_nodes: BTreeSet<String>,
}

impl ClosureResult {
    /// Total audited closed nodes across both strictly disjoint tiers.
    pub fn total_closed_count(&self) -> usize {
        self.closed_acyclic_nodes.len() + self.closed_concurrent_protocol_nodes.len()
    }

    /// Returns `true` iff `id` is closed in either tier.
    pub fn is_closed(&self, id: &str) -> bool {
        self.closed_acyclic_nodes.contains(id)
            || self.closed_concurrent_protocol_nodes.contains(id)
    }
}

/// Detect every node participating in a cycle (SCC of size > 1 or self-loop)
/// via Tarjan's strongly connected components algorithm.
pub fn find_cyclic_nodes(graph: &BTreeMap<String, BTreeSet<String>>) -> BTreeSet<String> {
    struct State<'a> {
        graph: &'a BTreeMap<String, BTreeSet<String>>,
        index: usize,
        indices: BTreeMap<String, usize>,
        lowlink: BTreeMap<String, usize>,
        on_stack: BTreeSet<String>,
        stack: Vec<String>,
        cyclic: BTreeSet<String>,
    }

    fn strongconnect(v: &str, st: &mut State<'_>) {
        let idx = st.index;
        st.index += 1;
        st.indices.insert(v.to_string(), idx);
        st.lowlink.insert(v.to_string(), idx);
        st.stack.push(v.to_string());
        st.on_stack.insert(v.to_string());

        let neighbors: Vec<String> = st
            .graph
            .get(v)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        for w in neighbors {
            if !st.graph.contains_key(&w) {
                continue;
            }
            if !st.indices.contains_key(&w) {
                strongconnect(&w, st);
                let low_w = st.lowlink[&w];
                let low_v = st.lowlink.get_mut(v).unwrap();
                *low_v = (*low_v).min(low_w);
            } else if st.on_stack.contains(&w) {
                let idx_w = st.indices[&w];
                let low_v = st.lowlink.get_mut(v).unwrap();
                *low_v = (*low_v).min(idx_w);
            }
        }

        if st.lowlink[v] == st.indices[v] {
            let mut scc = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(&w);
                let done = w == v;
                scc.push(w);
                if done {
                    break;
                }
            }
            if scc.len() > 1 {
                for node in scc {
                    st.cyclic.insert(node);
                }
            } else if let Some(only) = scc.first() {
                if st.graph.get(only).is_some_and(|n| n.contains(only)) {
                    st.cyclic.insert(only.clone());
                }
            }
        }
    }

    let mut st = State {
        graph,
        index: 0,
        indices: BTreeMap::new(),
        lowlink: BTreeMap::new(),
        on_stack: BTreeSet::new(),
        stack: Vec::new(),
        cyclic: BTreeSet::new(),
    };
    let keys: Vec<String> = graph.keys().cloned().collect();
    for k in keys {
        if !st.indices.contains_key(&k) {
            strongconnect(&k, &mut st);
        }
    }
    st.cyclic
}

/// Compute two-tier bottom-up closure across `nodes`, seeded with `initially_closed`.
///
/// Phase 1 computes strictly single-thread, non-blocking `closed_acyclic_nodes`.
/// Phase 2 computes strictly disjoint `closed_concurrent_protocol_nodes` for
/// verified Tier 2 concurrent-sync nodes and callers reaching them.
pub fn compute_acyclic_closure(
    nodes: &[CallGraphNode],
    initially_closed: &BTreeSet<String>,
) -> ClosureResult {
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for n in nodes {
        let mut deps = n.local_callees.clone();
        deps.extend(n.destructor_callees.iter().cloned());
        graph.insert(n.id.clone(), deps);
    }
    let cyclic_nodes = find_cyclic_nodes(&graph);
    let mut closed_acyclic = initially_closed.clone();

    // Phase 1: strictly single-thread, non-blocking, acyclic closure.
    loop {
        let mut changed = false;
        for n in nodes {
            if closed_acyclic.contains(&n.id) || cyclic_nodes.contains(&n.id) {
                continue;
            }
            if !n.is_acyclic
                || n.has_external_callees
                || n.has_external_destructor
                || n.has_concurrent_protocol_sync
            {
                continue;
            }
            let callees_ok = n.local_callees.iter().all(|c| closed_acyclic.contains(c));
            let dtors_ok = n
                .destructor_callees
                .iter()
                .all(|d| closed_acyclic.contains(d));
            if callees_ok && dtors_ok {
                closed_acyclic.insert(n.id.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Phase 2: strictly disjoint Tier 2 concurrent-sync protocol closure.
    // A caller calling a `closed_concurrent_protocol_nodes` callee enters
    // `closed_concurrent_protocol_nodes` (NEVER `closed_acyclic_nodes`).
    let mut closed_concurrent: BTreeSet<String> = BTreeSet::new();
    loop {
        let mut changed = false;
        for n in nodes {
            if closed_acyclic.contains(&n.id)
                || closed_concurrent.contains(&n.id)
                || cyclic_nodes.contains(&n.id)
            {
                continue;
            }
            if !n.is_acyclic || n.has_external_callees || n.has_external_destructor {
                continue;
            }
            let is_closed_either =
                |id: &String| closed_acyclic.contains(id) || closed_concurrent.contains(id);
            let callees_ok = n.local_callees.iter().all(is_closed_either);
            let dtors_ok = n.destructor_callees.iter().all(is_closed_either);
            let reaches_concurrent = n.has_concurrent_protocol_sync
                || n.local_callees
                    .iter()
                    .chain(n.destructor_callees.iter())
                    .any(|c| closed_concurrent.contains(c));
            if callees_ok && dtors_ok && reaches_concurrent {
                closed_concurrent.insert(n.id.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    ClosureResult {
        cyclic_nodes,
        closed_acyclic_nodes: closed_acyclic,
        closed_concurrent_protocol_nodes: closed_concurrent,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn node(id: &str, acyclic: bool, ext: bool, callees: &[&str], dtors: &[&str]) -> CallGraphNode {
        CallGraphNode {
            id: id.into(),
            is_acyclic: acyclic,
            has_external_callees: ext,
            has_external_destructor: false,
            has_concurrent_protocol_sync: false,
            local_callees: callees.iter().map(|s| (*s).into()).collect(),
            destructor_callees: dtors.iter().map(|s| (*s).into()).collect(),
        }
    }

    #[test]
    fn closes_acyclic_chains_and_rejects_cycles_loops_and_external_callees() {
        let nodes = vec![
            node("leaf", true, false, &[], &[]),
            node("mid", true, false, &["leaf"], &[]),
            node("top", true, false, &["mid"], &["leaf"]),
            node("rec_a", true, false, &["rec_b"], &[]),
            node("rec_b", true, false, &["rec_a"], &[]),
            node("self_rec", true, false, &["self_rec"], &[]),
            node("loopy", false, false, &["leaf"], &[]),
            node("ext_caller", true, true, &["leaf"], &[]),
            node("caller_of_rec", true, false, &["rec_a"], &[]),
        ];

        let res = compute_acyclic_closure(&nodes, &BTreeSet::new());
        assert!(res.closed_acyclic_nodes.contains("leaf"));
        assert!(res.closed_acyclic_nodes.contains("mid"));
        assert!(res.closed_acyclic_nodes.contains("top"));
        assert!(res.closed_concurrent_protocol_nodes.is_empty());
        assert!(res.cyclic_nodes.contains("rec_a"));
        assert!(res.cyclic_nodes.contains("rec_b"));
        assert!(res.cyclic_nodes.contains("self_rec"));
        assert!(!res.closed_acyclic_nodes.contains("rec_a"));
        assert!(!res.closed_acyclic_nodes.contains("self_rec"));
        assert!(!res.closed_acyclic_nodes.contains("loopy"));
        assert!(!res.closed_acyclic_nodes.contains("ext_caller"));
        assert!(!res.closed_acyclic_nodes.contains("caller_of_rec"));
    }

    #[test]
    fn separates_concurrent_protocol_closure_from_acyclic_without_contamination() {
        // Blocking thread-sync node WITHOUT verified concurrent protocol -> has_external_callees=true -> stays UNCLOSED.
        let unverified_join = node("unverified_join", true, true, &["leaf"], &[]);

        // Blocking thread-sync node WITH verified Tier 2 concurrent protocol + #219 boundary.
        let mut verified_join = node("verified_join", true, false, &["leaf"], &[]);
        verified_join.has_concurrent_protocol_sync = true;

        // Verified concurrent-sync node that ALSO calls an unmodeled external callee -> stays UNCLOSED.
        let mut mixed_ext_join = node("mixed_ext_join", true, true, &["leaf"], &[]);
        mixed_ext_join.has_concurrent_protocol_sync = true;

        // Caller & transitive caller of verified_join enter closed_concurrent_protocol_nodes (NOT closed_acyclic_nodes!).
        let direct_caller = node("direct_caller", true, false, &["verified_join", "leaf"], &[]);
        let transitive_caller = node("transitive_caller", true, false, &["direct_caller"], &[]);
        let caller_of_unverified = node("caller_of_unverified", true, false, &["unverified_join"], &[]);

        let nodes = vec![
            node("leaf", true, false, &[], &[]),
            unverified_join,
            verified_join,
            mixed_ext_join,
            direct_caller,
            transitive_caller,
            caller_of_unverified,
        ];

        let res = compute_acyclic_closure(&nodes, &BTreeSet::new());

        // Single-thread acyclic closure contains ONLY `leaf`.
        assert_eq!(res.closed_acyclic_nodes, BTreeSet::from(["leaf".to_string()]));

        // Concurrent-protocol closure contains verified_join + direct_caller + transitive_caller.
        assert_eq!(
            res.closed_concurrent_protocol_nodes,
            BTreeSet::from([
                "verified_join".to_string(),
                "direct_caller".to_string(),
                "transitive_caller".to_string(),
            ])
        );

        // Strictly disjoint (zero double-counting).
        assert!(res
            .closed_acyclic_nodes
            .is_disjoint(&res.closed_concurrent_protocol_nodes));
        assert_eq!(res.total_closed_count(), 4);

        // Unverified blocking sync & mixed external callers stay strictly unclosed.
        assert!(!res.is_closed("unverified_join"));
        assert!(!res.is_closed("mixed_ext_join"));
        assert!(!res.is_closed("caller_of_unverified"));
    }
}
