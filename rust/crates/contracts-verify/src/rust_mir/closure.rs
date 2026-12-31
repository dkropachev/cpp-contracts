//! Bottom-up SCC / topological workspace call-graph & drop closure (#500 B-2).
//!
//! Promotes `Conditional` functions whose ONLY remaining boundary is
//! `mir-exits-delegated-callees` to unconditional `Proved` iff:
//! 1. The function is NOT part of any recursive call-graph cycle (Tarjan SCC check),
//! 2. Its local MIR CFG is acyclic (`is_acyclic == true`) and has no external/allocator drops,
//! 3. Every non-sysroot callee and every local `Drop::drop` callee in its call graph
//!    is ALREADY unconditionally `Proved` in the verified workspace.
//!
//! Any function calling an external crate, FFI, OS/allocator helper, open-world trait
//! method, `exits(unwind)` callee, or cyclic recursion stays honestly `Conditional`.

use contracts_frontend_rust::RustExtractionReport;
use contracts_schema::ProofStatus;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::model::TargetVerdict;

const DELEGATED_BOUNDARY_ID: &str = "mir-exits-delegated-callees";
const UNWIND_BOUNDARY_ID: &str = "mir-exits-unwind-cleanup-only";

#[derive(Debug, Default)]
struct FunctionClosureInfo<'a> {
    is_acyclic: bool,
    has_external_drop: bool,
    unresolved_callees: BTreeSet<&'a str>,
    local_drops: BTreeSet<&'a str>,
    candidates: Vec<usize>,
}

impl<'a> FunctionClosureInfo<'a> {
    fn dependencies(&self) -> impl Iterator<Item = &'a str> + '_ {
        self.unresolved_callees.union(&self.local_drops).copied()
    }
}

fn collect_closure_info<'a>(mir_safety: &'a Value, info: &mut FunctionClosureInfo<'a>) {
    if !mir_safety
        .get("is_acyclic")
        .and_then(Value::as_bool)
        .unwrap_or(false)
    {
        info.is_acyclic = false;
    }
    let verified_sysroot: BTreeSet<&str> = mir_safety
        .get("verified_sysroot_callees")
        .and_then(Value::as_array)
        .map(|arr| arr.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();

    if let Some(qnames) = mir_safety
        .get("callee_qualified_names")
        .and_then(Value::as_array)
    {
        for q in qnames.iter().filter_map(Value::as_str) {
            if !q.is_empty() && !verified_sysroot.contains(q) {
                info.unresolved_callees.insert(q);
            }
        }
    } else if let Some(callees) = mir_safety.get("callees").and_then(Value::as_array) {
        for c in callees.iter().filter_map(Value::as_str) {
            if !c.is_empty() && !verified_sysroot.contains(c) {
                info.unresolved_callees.insert(c);
            }
        }
    }

    if let Some(dgi) = mir_safety.get("drop_glue_info").and_then(Value::as_object) {
        if dgi
            .get("has_external_drop")
            .and_then(Value::as_bool)
            .unwrap_or(false)
        {
            info.has_external_drop = true;
        }
        if let Some(lds) = dgi.get("local_drops").and_then(Value::as_array) {
            for ld in lds.iter().filter_map(Value::as_str) {
                if !ld.is_empty() {
                    info.local_drops.insert(ld);
                }
            }
        }
    } else if mir_safety
        .get("normal_drops")
        .and_then(Value::as_array)
        .is_some_and(|a| !a.is_empty())
    {
        info.has_external_drop = true;
    }

    for key in ["closures", "coroutine_bodies"] {
        if let Some(children) = mir_safety.get(key).and_then(Value::as_array) {
            for ch in children {
                if let Some(csum) = ch.get("mir_safety").filter(|v| v.is_object()) {
                    collect_closure_info(csum, info);
                }
            }
        }
    }
}

type Graph<'a> = BTreeMap<&'a str, FunctionClosureInfo<'a>>;

/// Tarjan completes dependencies before callers. Emit only singleton components
/// without self-loops, since recursive functions are never promotion candidates.
fn acyclic_order<'a>(graph: &Graph<'a>) -> Vec<&'a str> {
    #[derive(Default)]
    struct State<'a> {
        indices: BTreeMap<&'a str, usize>,
        lowlink: BTreeMap<&'a str, usize>,
        on_stack: BTreeSet<&'a str>,
        stack: Vec<&'a str>,
        order: Vec<&'a str>,
    }

    fn strongconnect<'a>(v: &'a str, graph: &Graph<'a>, st: &mut State<'a>) {
        let idx = st.indices.len();
        st.indices.insert(v, idx);
        st.lowlink.insert(v, idx);
        st.stack.push(v);
        st.on_stack.insert(v);

        let mut self_loop = false;
        for w in graph[v].dependencies() {
            if w == v {
                self_loop = true;
                continue;
            }
            if !graph.contains_key(w) {
                continue;
            }
            let low_w = if !st.indices.contains_key(w) {
                strongconnect(w, graph, st);
                st.lowlink[w]
            } else if st.on_stack.contains(w) {
                st.indices[w]
            } else {
                continue;
            };
            let low_v = st.lowlink.get_mut(v).unwrap();
            *low_v = (*low_v).min(low_w);
        }

        if st.lowlink[v] == idx {
            if !self_loop && st.stack.last() == Some(&v) {
                st.order.push(v);
            }
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(w);
                if w == v {
                    break;
                }
            }
        }
    }

    let mut st = State::default();
    for &v in graph.keys() {
        if !st.indices.contains_key(v) {
            strongconnect(v, graph, &mut st);
        }
    }
    st.order
}

fn is_candidate(v: &TargetVerdict) -> bool {
    v.proof_status == ProofStatus::Conditional
        && v.active_boundaries.len() == 1
        && v.active_boundaries[0].boundary_id == DELEGATED_BOUNDARY_ID
}

fn is_unwind_verdict(v: &TargetVerdict) -> bool {
    v.active_boundaries
        .iter()
        .any(|b| b.boundary_id == UNWIND_BOUNDARY_ID)
}

/// Inter-procedural `exits(unwind)` propagation across one or more verified Rust crates
/// (and optional `--verify-dep` crates).
///
/// Any workspace function claiming panic-freedom (verified as `Proved` or `Conditional`
/// without `mir-exits-unwind-cleanup-only`) that directly or transitively calls an
/// `exits(unwind)` callee (local, workspace-sibling, or `--verify-dep`) or a panicking
/// local `Drop::drop` fails closed as `ProofStatus::Violated`.
///
/// Dependency functions in `dep_qualified_names` carry no user-declared panic-freedom
/// claim: if a dep function calls an `exits(unwind)` dep function, it is downgraded to
/// `mir-exits-unwind-cleanup-only` (`Conditional`) so its unwind propagates to workspace
/// callers without spuriously marking the upstream dependency crate `Violated`.
///
/// Returns the number of workspace verdicts downgraded to `ProofStatus::Violated`.
pub fn propagate_unwind_exits(
    verdicts: &mut [TargetVerdict],
    extractions: &[&RustExtractionReport],
    dep_qualified_names: &BTreeSet<String>,
) -> usize {
    let mut graph = Graph::new();
    for report in extractions {
        for raw in &report.extraction.functions {
            if !raw.mir_safety.is_object() {
                continue;
            }
            let mut info = FunctionClosureInfo {
                is_acyclic: true,
                ..Default::default()
            };
            collect_closure_info(&raw.mir_safety, &mut info);
            graph.insert(&raw.qualified_name, info);
        }
    }

    let mut unwind_set: BTreeSet<String> = BTreeSet::new();
    let mut verdict_indices: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, v) in verdicts.iter().enumerate() {
        verdict_indices
            .entry(v.qualified_name.clone())
            .or_default()
            .push(idx);
        if is_unwind_verdict(v) {
            unwind_set.insert(v.qualified_name.clone());
        }
    }

    if unwind_set.is_empty() {
        return 0;
    }

    let mut violated_count = 0usize;
    loop {
        let mut newly_added: Vec<(String, String)> = Vec::new();
        for (&caller, info) in &graph {
            if unwind_set.contains(caller) {
                continue;
            }
            if let Some(bad_callee) = info.dependencies().find(|dep| unwind_set.contains(*dep)) {
                newly_added.push((caller.to_owned(), bad_callee.to_owned()));
            }
        }
        if newly_added.is_empty() {
            break;
        }
        for (caller, bad_callee) in newly_added {
            unwind_set.insert(caller.clone());
            let Some(indices) = verdict_indices.get(&caller) else {
                continue;
            };
            let is_dep = dep_qualified_names.contains(&caller);
            for &idx in indices {
                let v = &mut verdicts[idx];
                if !matches!(v.proof_status, ProofStatus::Proved | ProofStatus::Conditional)
                    || is_unwind_verdict(v)
                {
                    continue;
                }
                if is_dep {
                    v.proof_status = ProofStatus::Conditional;
                    v.active_boundaries.push(crate::model::ActiveBoundary {
                        boundary_id: UNWIND_BOUNDARY_ID.to_string(),
                        category: "third_party".to_string(),
                        reason: "unwind-safety-not-panic-freedom".to_string(),
                        assumption_text: format!(
                            "--verify-dep function transitively calls exits(unwind) callee `{bad_callee}`; panic-freedom remains unproved"
                        ),
                    });
                } else {
                    v.proof_status = ProofStatus::Violated;
                    v.theorem_names.clear();
                    v.antt_receipt = None;
                    let msg = format!(
                        "inter-procedural unwind violation: panic-free contract calls exits(unwind) callee `{bad_callee}`"
                    );
                    match v.diagnostic {
                        Some(ref mut d) if !d.is_empty() => {
                            d.push_str("; ");
                            d.push_str(&msg);
                        }
                        _ => v.diagnostic = Some(msg),
                    }
                    violated_count += 1;
                }
            }
        }
    }

    violated_count
}

/// Apply sound bottom-up SCC/topological call-graph & drop closure across one or more
/// verified Rust crates. Returns the number of `Conditional` verdicts promoted to `Proved`.
pub fn apply_workspace_call_graph_closure(
    verdicts: &mut [TargetVerdict],
    extractions: &[&RustExtractionReport],
) -> usize {
    if !verdicts.iter().any(is_candidate) {
        return 0;
    }

    let mut graph = Graph::new();
    for report in extractions {
        for raw in &report.extraction.functions {
            if !raw.mir_safety.is_object() {
                continue;
            }
            let mut info = FunctionClosureInfo {
                is_acyclic: true,
                ..Default::default()
            };
            collect_closure_info(&raw.mir_safety, &mut info);
            graph.insert(&raw.qualified_name, info);
        }
    }

    // Preserve every verdict index for duplicate names. Seed proofs even when
    // there is no local MIR summary or the function participates in a cycle.
    let mut proved = BTreeSet::new();
    for (idx, v) in verdicts.iter().enumerate() {
        if v.proof_status == ProofStatus::Proved && v.active_boundaries.is_empty() {
            proved.insert(v.qualified_name.clone());
        } else if is_candidate(v) {
            if let Some(info) = graph.get_mut(v.qualified_name.as_str()) {
                info.candidates.push(idx);
            }
        }
    }

    let mut promoted_count = 0;
    for name in acyclic_order(&graph) {
        let info = &graph[name];
        if info.candidates.is_empty()
            || !info.is_acyclic
            || info.has_external_drop
            || !info.dependencies().all(|dep| proved.contains(dep))
        {
            continue;
        }
        proved.insert(name.to_owned());
        for &idx in &info.candidates {
            let v = &mut verdicts[idx];
            v.active_boundaries.clear();
            v.proof_status = ProofStatus::Proved;
            // C-3 (#504) Tier 0: Acyclic synchronous function whose entire call graph is
            // acyclic & proved terminating achieves unconditional Tier 0 termination
            // (independently proved from CFG + call-graph acyclicity; discharged_by_safety == false).
            if v.progress.outcome == ProofStatus::Unproved && v.progress.premises.is_empty() {
                if let Ok(prog) =
                    crate::classify::build_progress_record(ProofStatus::Proved, Vec::new())
                {
                    v.progress = prog;
                }
            }
            let extra = format!(
                " [B-2 call-graph closure discharged {} callee(s) and {} local drop(s)]",
                info.unresolved_callees.len(),
                info.local_drops.len()
            );
            match v.diagnostic {
                Some(ref mut d) => d.push_str(&extra),
                None => v.diagnostic = Some(extra),
            }
            promoted_count += 1;
        }
    }

    promoted_count
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{ActiveBoundary, DomainFamily, VerificationDomain};
    use contracts_frontend_rust::{
        RawDriverExtraction, RawRustFunction, RustExtractionReport, SourceLocation, SourceSpan,
    };
    use contracts_schema::{AnnotationStatus, ProgressRecord};
    use serde_json::json;

    fn mk_raw_fn(qname: &str, mir_safety: serde_json::Value) -> RawRustFunction {
        let sp = SourceSpan {
            begin: SourceLocation {
                file: "src/lib.rs".into(),
                line: 1,
                column: 1,
                offset: 0,
            },
            end: SourceLocation {
                file: "src/lib.rs".into(),
                line: 5,
                column: 1,
                offset: 50,
            },
        };
        RawRustFunction {
            crate_name: qname.split("::").next().unwrap_or("demo").into(),
            def_path: qname.into(),
            qualified_name: qname.into(),
            def_hash: format!("h_{qname}"),
            source: sp,
            source_text: None,
            contract_docs: Vec::new(),
            parameters: Vec::new(),
            projections: Vec::new(),
            mutable_parameters: Vec::new(),
            atomic_event: serde_json::Value::Null,
            cursor_split: serde_json::Value::Null,
            cleanups: Vec::new(),
            induction: serde_json::Value::Null,
            unrolled_backedges: 0,
            result_type: json!({"kind": "unit"}),
            result_variants: serde_json::Value::Array(Vec::new()),
            synchronization: serde_json::Value::Null,
            constructor: serde_json::Value::Null,
            guarded_take: serde_json::Value::Null,
            reader_paths: serde_json::Value::Null,
            effects: serde_json::Value::Null,
            preservation: serde_json::Value::Null,
            exits: serde_json::Value::Null,
            coroutines: Vec::new(),
            extraction_status: "unsupported".into(),
            unsupported_reason: None,
            body: serde_json::Value::Null,
            dependencies: Vec::new(),
            is_unsafe: false,
            mir_safety,
            is_async: false,
            is_generic: false,
        }
    }

    fn mk_report(crate_name: &str, fns: Vec<RawRustFunction>) -> RustExtractionReport {
        RustExtractionReport {
            schema_version: 1,
            kind: "rust-driver-extraction".into(),
            profile: "rust-dev".into(),
            proof_status: ProofStatus::Unproved,
            receipt_sha256: "0".repeat(64),
            extraction: RawDriverExtraction {
                schema_version: 1,
                kind: "rust-mir-extraction".into(),
                driver_version: "0.1.0".into(),
                mir_stage: "elaborated".into(),
                nonce: "n".into(),
                crate_name: crate_name.into(),
                target_triple: "x86_64-unknown-linux-gnu".into(),
                opt_level: "0".into(),
                panic: "unwind".into(),
                cfg: Vec::new(),
                overflow_checks: true,
                debug_assertions: true,
                features: Vec::new(),
                source_files: Vec::new(),
                pointer_width: 64,
                rustc_args: Vec::new(),
                functions: fns,
                events: serde_json::Value::Null,
            },
            units: Vec::new(),
        }
    }

    fn mk_verdict(qname: &str, status: ProofStatus, boundary_id: Option<&str>) -> TargetVerdict {
        TargetVerdict {
            target_id: format!("rustc:{qname}"),
            qualified_name: qname.into(),
            source_file: "src/lib.rs".into(),
            domain: VerificationDomain::Exits,
            family: DomainFamily::Verification,
            annotation_status: AnnotationStatus::Ready,
            proof_status: status,
            theorem_names: vec!["obligations.exits_panic_free_ok".into()],
            active_boundaries: boundary_id
                .map(|id| {
                    vec![ActiveBoundary {
                        boundary_id: id.into(),
                        category: "third_party".into(),
                        reason: "delegated".into(),
                        assumption_text: "delegated callee".into(),
                    }]
                })
                .unwrap_or_default(),
            progress: ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: Vec::new(),
            },
            async_progress: None,
            antt_receipt: None,
            theorem_strength: None,
            unlowered_clause_count: 0,
            counterexamples: Vec::new(),
            diagnostic: Some("ok".into()),
        }
    }

    #[test]
    fn tarjan_detects_direct_and_mutual_recursion_only() {
        let mut graph = Graph::new();
        for (name, dep) in [
            ("leaf", "external"),
            ("caller", "leaf"),
            ("self_rec", "self_rec"),
            ("mut_a", "mut_b"),
            ("mut_b", "mut_a"),
        ] {
            graph.insert(
                name,
                FunctionClosureInfo {
                    unresolved_callees: BTreeSet::from([dep]),
                    ..Default::default()
                },
            );
        }
        assert_eq!(acyclic_order(&graph), ["leaf", "caller"]);
    }

    #[test]
    fn caller_first_chain_promotes_duplicates_but_never_extra_boundaries_or_cycles() {
        let report = mk_report(
            "demo",
            vec![
                mk_raw_fn(
                    "outer",
                    json!({
                        "is_acyclic": true,
                        "closures": [{"mir_safety": {
                            "is_acyclic": true, "callee_qualified_names": ["inner"]
                        }}]
                    }),
                ),
                mk_raw_fn(
                    "inner",
                    json!({
                        "is_acyclic": true, "drop_glue_info": {"local_drops": ["drop"]}
                    }),
                ),
                mk_raw_fn("drop", json!({"is_acyclic": true, "callees": ["leaf"]})),
                mk_raw_fn(
                    "recursive",
                    json!({
                        "is_acyclic": true, "drop_glue_info": {"local_drops": ["recursive"]}
                    }),
                ),
            ],
        );
        let candidate =
            |name| mk_verdict(name, ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID));
        let mut blocked = candidate("inner");
        blocked
            .active_boundaries
            .push(blocked.active_boundaries[0].clone());
        let mut verdicts = vec![
            candidate("outer"),
            candidate("inner"),
            blocked.clone(),
            candidate("inner"),
            candidate("drop"),
            mk_verdict("leaf", ProofStatus::Proved, None),
            candidate("recursive"),
            mk_verdict("recursive", ProofStatus::Proved, None),
        ];

        assert_eq!(
            apply_workspace_call_graph_closure(&mut verdicts, &[&report]),
            4
        );
        assert_eq!(verdicts[2], blocked);
        assert_eq!(verdicts[6], candidate("recursive"));
        for i in [0, 1, 3, 4] {
            assert_eq!(verdicts[i].proof_status, ProofStatus::Proved);
            assert!(verdicts[i].active_boundaries.is_empty());
            assert_eq!(verdicts[i].progress.outcome, ProofStatus::Proved);
            assert!(!verdicts[i].progress.discharged_by_safety);
        }
        assert!(verdicts[1]
            .diagnostic
            .as_deref()
            .unwrap()
            .contains("1 local drop(s)"));
        let once = verdicts.clone();
        assert_eq!(
            apply_workspace_call_graph_closure(&mut verdicts, &[&report]),
            0
        );
        assert_eq!(verdicts, once);
        assert!(!verdicts[..6].iter().any(is_candidate));
    }

    #[test]
    fn multi_crate_closure_promotes_pure_chains_and_preserves_open_world_boundaries() {
        // Crate A: proved pure leaf + proved local Drop::drop
        let rep_a = mk_report(
            "crate_a",
            vec![
                mk_raw_fn(
                    "crate_a::leaf",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": [],
                        "verified_sysroot_callees": ["core::option::Option::is_some"],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "crate_a::Handle::drop",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": [],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
            ],
        );

        // Crate B:
        // - `caller_pure` calls `crate_a::leaf` + sysroot verified helper + drops `crate_a::Handle` -> PROMOTES to Proved!
        // - `caller_indirect` calls `<indirect-call>` (open-world trait/fn-ptr) -> STAYS Conditional!
        // - `caller_ffi` has non-delegated `ffi/tls` boundary -> STAYS Conditional!
        // - `caller_ext_drop` has `has_external_drop: true` -> STAYS Conditional!
        let rep_b = mk_report(
            "crate_b",
            vec![
                mk_raw_fn(
                    "crate_b::caller_pure",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["crate_a::leaf", "core::num::NonZeroU16::get"],
                        "verified_sysroot_callees": ["core::num::NonZeroU16::get"],
                        "drop_glue_info": {"local_drops": ["crate_a::Handle::drop"], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "crate_b::caller_indirect",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["<indirect-call>"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "crate_b::caller_ffi",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["crate_a::leaf"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "crate_b::caller_ext_drop",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["crate_a::leaf"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": true}
                    }),
                ),
            ],
        );

        let mut verdicts = vec![
            mk_verdict("crate_a::leaf", ProofStatus::Proved, None),
            mk_verdict("crate_a::Handle::drop", ProofStatus::Proved, None),
            mk_verdict(
                "crate_b::caller_pure",
                ProofStatus::Conditional,
                Some("mir-exits-delegated-callees"),
            ),
            mk_verdict(
                "crate_b::caller_indirect",
                ProofStatus::Conditional,
                Some("mir-exits-delegated-callees"),
            ),
            mk_verdict(
                "crate_b::caller_ffi",
                ProofStatus::Conditional,
                Some("ffi/tls"),
            ),
            mk_verdict(
                "crate_b::caller_ext_drop",
                ProofStatus::Conditional,
                Some("mir-exits-delegated-callees"),
            ),
        ];

        let promoted = apply_workspace_call_graph_closure(&mut verdicts, &[&rep_a, &rep_b]);
        assert_eq!(promoted, 1);
        assert_eq!(verdicts[2].proof_status, ProofStatus::Proved);
        assert!(verdicts[2].active_boundaries.is_empty());
        assert_eq!(verdicts[3].proof_status, ProofStatus::Conditional);
        assert_eq!(verdicts[4].proof_status, ProofStatus::Conditional);
        assert_eq!(verdicts[5].proof_status, ProofStatus::Conditional);
    }

    #[test]
    fn propagate_unwind_exits_fails_panic_free_callers_across_workspace_and_deps() {
        let rep_ws = mk_report(
            "app",
            vec![
                mk_raw_fn(
                    "app::direct_caller",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["app::panicking_leaf"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "app::transitive_caller",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["app::direct_caller"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "app::honest_unwind_caller",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["app::panicking_leaf"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "app::dep_caller",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["dep::wrapper"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
            ],
        );
        let rep_dep = mk_report(
            "dep",
            vec![
                mk_raw_fn(
                    "dep::wrapper",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["dep::panics"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "dep::panics",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": [],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
            ],
        );

        let mut verdicts = vec![
            mk_verdict(
                "app::panicking_leaf",
                ProofStatus::Conditional,
                Some(UNWIND_BOUNDARY_ID),
            ),
            mk_verdict(
                "app::direct_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "app::transitive_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "app::honest_unwind_caller",
                ProofStatus::Conditional,
                Some(UNWIND_BOUNDARY_ID),
            ),
            mk_verdict(
                "app::dep_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "dep::wrapper",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "dep::panics",
                ProofStatus::Conditional,
                Some(UNWIND_BOUNDARY_ID),
            ),
        ];

        let deps = BTreeSet::from(["dep::wrapper".to_string(), "dep::panics".to_string()]);
        let violated = propagate_unwind_exits(&mut verdicts, &[&rep_ws, &rep_dep], &deps);
        assert_eq!(violated, 3);
        assert_eq!(verdicts[1].proof_status, ProofStatus::Violated);
        assert_eq!(verdicts[2].proof_status, ProofStatus::Violated);
        // Honest exits(unwind) caller remains Conditional
        assert_eq!(verdicts[3].proof_status, ProofStatus::Conditional);
        // Dep wrapper downgraded to unwind-Conditional (not Violated), while workspace caller is Violated
        assert_eq!(verdicts[5].proof_status, ProofStatus::Conditional);
        assert!(is_unwind_verdict(&verdicts[5]));
        assert_eq!(verdicts[4].proof_status, ProofStatus::Violated);
    }
}
