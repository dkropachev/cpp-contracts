//! Shared language-agnostic Tarjan SCC & three-tier bottom-up call-graph closure.
//!
//! Reusable by both C++ (Seastar RAII `~T()` + first-party helper chains, #187)
//! and Rust (`Drop::drop` + workspace callees, #500 B-2).
//!
//! Three strictly disjoint closure tiers (zero contamination, zero double-counting):
//! 1. **`closed_acyclic_nodes`** (strictly single-thread, non-blocking, acyclic):
//!    Admits `v` iff:
//!    - `v` does not participate in any recursive cycle (SCC of size > 1 or self-loop),
//!    - `v.is_acyclic && !v.has_external_callees && !v.has_external_destructor && !v.has_concurrent_protocol_sync`,
//!    - Every callee in `v.local_callees` and `v.destructor_callees` is already in
//!      `initially_closed` or itself admitted to `closed_acyclic_nodes`.
//! 2. **`closed_well_founded_recursive_nodes`** (verified well-founded recursive SCCs & callers):
//!    Strictly disjoint from `closed_acyclic_nodes` and `closed_concurrent_protocol_nodes`.
//!    - Admits a cyclic SCC `C` iff EVERY node `v ∈ C` has `v.has_well_founded_measure == true`,
//!      `v.is_acyclic && !v.has_external_callees && !v.has_external_destructor && !v.has_concurrent_protocol_sync`,
//!      and every callee outside `C` is in `closed_acyclic_nodes ∪ closed_well_founded_recursive_nodes`.
//!    - Admits a non-cyclic caller `v` iff `v` has all callees in
//!      `closed_acyclic_nodes ∪ closed_well_founded_recursive_nodes` with at least one callee
//!      in `closed_well_founded_recursive_nodes`.
//! 3. **`closed_concurrent_protocol_nodes`** (verified Tier 2 concurrent-sync / event-loop protocol closure):
//!    Strictly disjoint from `closed_acyclic_nodes` and `closed_well_founded_recursive_nodes`.
//!    Admits `v` iff:
//!    - `v` is NOT in `closed_acyclic_nodes` and NOT in `closed_well_founded_recursive_nodes`,
//!    - `v.is_acyclic && !v.has_external_callees && !v.has_external_destructor`,
//!    - If `v` is in a cyclic SCC `C`, every node in `C` has `has_well_founded_measure == true`,
//!    - Every callee outside `C` is in `closed_acyclic_nodes ∪ closed_well_founded_recursive_nodes ∪ closed_concurrent_protocol_nodes`, AND
//!    - Either `v.has_concurrent_protocol_sync == true` (admitted ONLY when `v` has
//!      both a verified Tier 2 C-3 `//@ progress` protocol AND matches an active `#219`
//!      boundary, capping verdict at `Conditional` with `unconditional_proved == false`),
//!      OR `v` calls at least one callee in `closed_concurrent_protocol_nodes`.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Language-neutral call-graph & destructor/drop summary for one function/method.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallGraphNode {
    pub id: String,
    pub is_acyclic: bool,
    pub has_external_callees: bool,
    pub has_external_destructor: bool,
    /// True ONLY when this node performs blocking concurrent synchronization or
    /// event-loop quiescence backed by BOTH a verified Tier 2 C-3 `//@ progress`
    /// protocol AND an active `#219` boundary (never enters `closed_acyclic_nodes`;
    /// capped at `Conditional`, `unconditional_proved == false`).
    #[serde(default)]
    pub has_concurrent_protocol_sync: bool,
    /// True ONLY when this node has an AST-verified `//@ decreases` well-founded
    /// ranking measure (plus verified `Kind::Progress`), enabling cyclic SCCs where
    /// EVERY member carries a verified measure to close in
    /// `closed_well_founded_recursive_nodes` (NEVER in `closed_acyclic_nodes`).
    #[serde(default)]
    pub has_well_founded_measure: bool,
    pub local_callees: BTreeSet<String>,
    pub destructor_callees: BTreeSet<String>,
}

/// Output of Tarjan SCC detection + three-tier bottom-up fixed-point closure.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosureResult {
    /// Nodes participating in a recursive cycle (SCC of size > 1 or self-loop).
    pub cyclic_nodes: BTreeSet<String>,
    /// Nodes whose local CFG and transitive local/destructor call graph are
    /// strictly single-thread, non-blocking, acyclic, and free of unverified
    /// external/open-world callees.
    pub closed_acyclic_nodes: BTreeSet<String>,
    /// Nodes strictly disjoint from `closed_acyclic_nodes` and
    /// `closed_concurrent_protocol_nodes` that belong to (or transitively call)
    /// a cyclic SCC where every member carries an AST-verified well-founded
    /// `//@ decreases` ranking measure.
    #[serde(default)]
    pub closed_well_founded_recursive_nodes: BTreeSet<String>,
    /// Nodes strictly disjoint from `closed_acyclic_nodes` and
    /// `closed_well_founded_recursive_nodes` whose blocking concurrent
    /// synchronization or event-loop quiescence (or transitive call to one)
    /// is backed by a verified Tier 2 C-3 protocol under `#219`.
    #[serde(default)]
    pub closed_concurrent_protocol_nodes: BTreeSet<String>,
}

impl ClosureResult {
    /// Total audited closed nodes across all three strictly disjoint tiers.
    pub fn total_closed_count(&self) -> usize {
        self.closed_acyclic_nodes.len()
            + self.closed_well_founded_recursive_nodes.len()
            + self.closed_concurrent_protocol_nodes.len()
    }

    /// Returns `true` iff `id` is closed in any of the three disjoint tiers.
    pub fn is_closed(&self, id: &str) -> bool {
        self.closed_acyclic_nodes.contains(id)
            || self.closed_well_founded_recursive_nodes.contains(id)
            || self.closed_concurrent_protocol_nodes.contains(id)
    }
}

/// Decompose `graph` into strongly connected components via Tarjan's algorithm,
/// returning `(sccs, cyclic_nodes)` where each SCC is paired with a bool indicating
/// whether it contains at least one cycle (size > 1 or self-loop).
pub fn find_sccs(
    graph: &BTreeMap<String, BTreeSet<String>>,
) -> (Vec<(Vec<String>, bool)>, BTreeSet<String>) {
    struct State<'a> {
        graph: &'a BTreeMap<String, BTreeSet<String>>,
        index: usize,
        indices: BTreeMap<String, usize>,
        lowlink: BTreeMap<String, usize>,
        on_stack: BTreeSet<String>,
        stack: Vec<String>,
        sccs: Vec<(Vec<String>, bool)>,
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
            let is_cyclic = scc.len() > 1
                || scc
                    .first()
                    .is_some_and(|only| st.graph.get(only).is_some_and(|n| n.contains(only)));
            if is_cyclic {
                for node in &scc {
                    st.cyclic.insert(node.clone());
                }
            }
            st.sccs.push((scc, is_cyclic));
        }
    }

    let mut st = State {
        graph,
        index: 0,
        indices: BTreeMap::new(),
        lowlink: BTreeMap::new(),
        on_stack: BTreeSet::new(),
        stack: Vec::new(),
        sccs: Vec::new(),
        cyclic: BTreeSet::new(),
    };
    let keys: Vec<String> = graph.keys().cloned().collect();
    for k in keys {
        if !st.indices.contains_key(&k) {
            strongconnect(&k, &mut st);
        }
    }
    (st.sccs, st.cyclic)
}

/// Detect every node participating in a cycle (SCC of size > 1 or self-loop)
/// via Tarjan's strongly connected components algorithm.
pub fn find_cyclic_nodes(graph: &BTreeMap<String, BTreeSet<String>>) -> BTreeSet<String> {
    find_sccs(graph).1
}

/// Compute three-tier bottom-up closure across `nodes`, seeded with `initially_closed`.
///
/// - Phase 1 computes strictly single-thread, non-blocking `closed_acyclic_nodes`.
/// - Phase 2 computes strictly disjoint `closed_well_founded_recursive_nodes` for
///   cyclic SCCs where EVERY member has `has_well_founded_measure == true` and
///   callers reaching them.
/// - Phase 3 computes strictly disjoint `closed_concurrent_protocol_nodes` for
///   verified Tier 2 concurrent-sync / event-loop protocol nodes and callers reaching them.
pub fn compute_acyclic_closure(
    nodes: &[CallGraphNode],
    initially_closed: &BTreeSet<String>,
) -> ClosureResult {
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut node_by_id: BTreeMap<&str, &CallGraphNode> = BTreeMap::new();
    for n in nodes {
        let mut deps = n.local_callees.clone();
        deps.extend(n.destructor_callees.iter().cloned());
        graph.insert(n.id.clone(), deps);
        node_by_id.insert(n.id.as_str(), n);
    }
    let (sccs, cyclic_nodes) = find_sccs(&graph);
    let cyclic_sccs: Vec<BTreeSet<String>> = sccs
        .into_iter()
        .filter_map(|(members, is_cyc)| is_cyc.then(|| members.into_iter().collect()))
        .collect();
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

    // Phase 2: strictly disjoint well-founded recursive SCC closure.
    // A cyclic SCC closes ONLY if EVERY node in the SCC has `has_well_founded_measure == true`
    // and all callees outside the SCC are already in `closed_acyclic ∪ closed_well_founded`.
    let mut closed_well_founded: BTreeSet<String> = BTreeSet::new();
    loop {
        let mut changed = false;
        for scc in &cyclic_sccs {
            if scc.iter().all(|id| closed_well_founded.contains(id)) {
                continue;
            }
            let scc_ok = scc.iter().all(|id| {
                let Some(n) = node_by_id.get(id.as_str()) else {
                    return false;
                };
                if !n.has_well_founded_measure
                    || !n.is_acyclic
                    || n.has_external_callees
                    || n.has_external_destructor
                    || n.has_concurrent_protocol_sync
                {
                    return false;
                }
                n.local_callees
                    .iter()
                    .chain(n.destructor_callees.iter())
                    .all(|c| {
                        scc.contains(c)
                            || closed_acyclic.contains(c)
                            || closed_well_founded.contains(c)
                    })
            });
            if scc_ok {
                for id in scc {
                    if closed_well_founded.insert(id.clone()) {
                        changed = true;
                    }
                }
            }
        }
        for n in nodes {
            if closed_acyclic.contains(&n.id)
                || closed_well_founded.contains(&n.id)
                || cyclic_nodes.contains(&n.id)
            {
                continue;
            }
            if !n.is_acyclic
                || n.has_external_callees
                || n.has_external_destructor
                || n.has_concurrent_protocol_sync
            {
                continue;
            }
            let is_closed_p12 = |id: &String| {
                closed_acyclic.contains(id) || closed_well_founded.contains(id)
            };
            let callees_ok = n.local_callees.iter().all(is_closed_p12);
            let dtors_ok = n.destructor_callees.iter().all(is_closed_p12);
            let reaches_wf = n
                .local_callees
                .iter()
                .chain(n.destructor_callees.iter())
                .any(|c| closed_well_founded.contains(c));
            if callees_ok && dtors_ok && reaches_wf {
                closed_well_founded.insert(n.id.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Phase 3: strictly disjoint Tier 2 concurrent-sync / protocol quiescence closure.
    // A caller calling a `closed_concurrent_protocol_nodes` callee enters
    // `closed_concurrent_protocol_nodes` (NEVER `closed_acyclic_nodes`).
    let mut closed_concurrent: BTreeSet<String> = BTreeSet::new();
    loop {
        let mut changed = false;
        for scc in &cyclic_sccs {
            if scc
                .iter()
                .all(|id| closed_well_founded.contains(id) || closed_concurrent.contains(id))
            {
                continue;
            }
            let mut reaches_concurrent = false;
            let scc_ok = scc.iter().all(|id| {
                let Some(n) = node_by_id.get(id.as_str()) else {
                    return false;
                };
                if !n.has_well_founded_measure
                    || !n.is_acyclic
                    || n.has_external_callees
                    || n.has_external_destructor
                {
                    return false;
                }
                if n.has_concurrent_protocol_sync {
                    reaches_concurrent = true;
                }
                n.local_callees
                    .iter()
                    .chain(n.destructor_callees.iter())
                    .all(|c| {
                        if closed_concurrent.contains(c) {
                            reaches_concurrent = true;
                        }
                        scc.contains(c)
                            || closed_acyclic.contains(c)
                            || closed_well_founded.contains(c)
                            || closed_concurrent.contains(c)
                    })
            });
            if scc_ok && reaches_concurrent {
                for id in scc {
                    if closed_concurrent.insert(id.clone()) {
                        changed = true;
                    }
                }
            }
        }
        for n in nodes {
            if closed_acyclic.contains(&n.id)
                || closed_well_founded.contains(&n.id)
                || closed_concurrent.contains(&n.id)
                || cyclic_nodes.contains(&n.id)
            {
                continue;
            }
            if !n.is_acyclic || n.has_external_callees || n.has_external_destructor {
                continue;
            }
            let is_closed_any = |id: &String| {
                closed_acyclic.contains(id)
                    || closed_well_founded.contains(id)
                    || closed_concurrent.contains(id)
            };
            let callees_ok = n.local_callees.iter().all(is_closed_any);
            let dtors_ok = n.destructor_callees.iter().all(is_closed_any);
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
        closed_well_founded_recursive_nodes: closed_well_founded,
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
            has_well_founded_measure: false,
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

    #[test]
    fn closes_well_founded_recursive_sccs_only_when_all_members_have_measures() {
        let leaf = node("leaf", true, false, &[], &[]);

        // Partial ranking: A has measure, B does NOT -> NEITHER may close!
        let mut partial_a = node("partial_a", true, false, &["partial_b", "leaf"], &[]);
        partial_a.has_well_founded_measure = true;
        let partial_b = node("partial_b", true, false, &["partial_a"], &[]);

        // Fully ranked 2-node mutual recursion: BOTH wf_a and wf_b have verified measures.
        let mut wf_a = node("wf_a", true, false, &["wf_b", "leaf"], &[]);
        wf_a.has_well_founded_measure = true;
        let mut wf_b = node("wf_b", true, false, &["wf_a"], &[]);
        wf_b.has_well_founded_measure = true;

        // Caller of wf_a enters closed_well_founded_recursive_nodes (NEVER closed_acyclic_nodes).
        let caller_wf = node("caller_wf", true, false, &["wf_a", "leaf"], &[]);

        // Caller of BOTH wf_a and verified_join enters closed_concurrent_protocol_nodes.
        let mut verified_join = node("verified_join", true, false, &["leaf"], &[]);
        verified_join.has_concurrent_protocol_sync = true;
        let caller_both = node("caller_both", true, false, &["wf_a", "verified_join"], &[]);

        let res = compute_acyclic_closure(
            &[
                leaf,
                partial_a,
                partial_b,
                wf_a,
                wf_b,
                caller_wf,
                verified_join,
                caller_both,
            ],
            &BTreeSet::new(),
        );

        // Strictly acyclic tier contains ONLY `leaf` (NEVER any cyclic node!).
        assert_eq!(res.closed_acyclic_nodes, BTreeSet::from(["leaf".to_string()]));

        // Partially ranked SCC stays strictly UNCLOSED.
        assert!(!res.is_closed("partial_a"));
        assert!(!res.is_closed("partial_b"));

        // Fully ranked SCC + its non-concurrent caller close in closed_well_founded_recursive_nodes.
        assert_eq!(
            res.closed_well_founded_recursive_nodes,
            BTreeSet::from([
                "wf_a".to_string(),
                "wf_b".to_string(),
                "caller_wf".to_string(),
            ])
        );

        // Mixed concurrent + well-founded caller enters closed_concurrent_protocol_nodes.
        assert_eq!(
            res.closed_concurrent_protocol_nodes,
            BTreeSet::from(["verified_join".to_string(), "caller_both".to_string()])
        );

        // All three tiers are strictly pairwise disjoint.
        assert!(res
            .closed_acyclic_nodes
            .is_disjoint(&res.closed_well_founded_recursive_nodes));
        assert!(res
            .closed_acyclic_nodes
            .is_disjoint(&res.closed_concurrent_protocol_nodes));
        assert!(res
            .closed_well_founded_recursive_nodes
            .is_disjoint(&res.closed_concurrent_protocol_nodes));
        assert_eq!(res.total_closed_count(), 6);
    }
}
