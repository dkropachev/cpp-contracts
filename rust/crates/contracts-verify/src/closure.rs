//! Shared language-agnostic Tarjan SCC & bottom-up acyclic call-graph closure.
//!
//! Reusable by both C++ (Seastar RAII `~T()` + first-party helper chains, #187)
//! and Rust (`Drop::drop` + workspace callees, #500 B-2).
//!
//! A node `v` is admitted to `closed_acyclic_nodes` iff:
//! 1. `v` does not participate in any recursive cycle (SCC of size > 1 or self-loop),
//! 2. `v.is_acyclic && !v.has_external_callees && !v.has_external_destructor`,
//! 3. Every callee in `v.local_callees` and `v.destructor_callees` is either
//!    already in `initially_closed` or itself admitted to `closed_acyclic_nodes`.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Language-neutral call-graph & destructor/drop summary for one function/method.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallGraphNode {
    pub id: String,
    pub is_acyclic: bool,
    pub has_external_callees: bool,
    pub has_external_destructor: bool,
    pub local_callees: BTreeSet<String>,
    pub destructor_callees: BTreeSet<String>,
}

/// Output of Tarjan SCC detection + bottom-up acyclic fixed-point closure.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosureResult {
    /// Nodes participating in a recursive cycle (SCC of size > 1 or self-loop).
    pub cyclic_nodes: BTreeSet<String>,
    /// Nodes whose local CFG and transitive local/destructor call graph are
    /// acyclic and free of unverified external/open-world callees.
    pub closed_acyclic_nodes: BTreeSet<String>,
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

/// Compute bottom-up acyclic closure across `nodes`, seeded with `initially_closed`.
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
    let mut closed = initially_closed.clone();

    loop {
        let mut changed = false;
        for n in nodes {
            if closed.contains(&n.id) || cyclic_nodes.contains(&n.id) {
                continue;
            }
            if !n.is_acyclic || n.has_external_callees || n.has_external_destructor {
                continue;
            }
            let callees_ok = n.local_callees.iter().all(|c| closed.contains(c));
            let dtors_ok = n.destructor_callees.iter().all(|d| closed.contains(d));
            if callees_ok && dtors_ok {
                closed.insert(n.id.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    ClosureResult {
        cyclic_nodes,
        closed_acyclic_nodes: closed,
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
        assert!(res.cyclic_nodes.contains("rec_a"));
        assert!(res.cyclic_nodes.contains("rec_b"));
        assert!(res.cyclic_nodes.contains("self_rec"));
        assert!(!res.closed_acyclic_nodes.contains("rec_a"));
        assert!(!res.closed_acyclic_nodes.contains("self_rec"));
        assert!(!res.closed_acyclic_nodes.contains("loopy"));
        assert!(!res.closed_acyclic_nodes.contains("ext_caller"));
        assert!(!res.closed_acyclic_nodes.contains("caller_of_rec"));
    }
}
