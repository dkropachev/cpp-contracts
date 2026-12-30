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

#[derive(Debug, Default)]
struct FunctionClosureInfo {
    is_acyclic: bool,
    has_external_drop: bool,
    unresolved_callees: BTreeSet<String>,
    local_drops: BTreeSet<String>,
}

fn collect_closure_info(mir_safety: &Value, info: &mut FunctionClosureInfo) {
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
                info.unresolved_callees.insert(q.to_string());
            }
        }
    } else if let Some(callees) = mir_safety.get("callees").and_then(Value::as_array) {
        for c in callees.iter().filter_map(Value::as_str) {
            if !c.is_empty() && !verified_sysroot.contains(c) {
                info.unresolved_callees.insert(c.to_string());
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
                    info.local_drops.insert(ld.to_string());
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

    if let Some(closures) = mir_safety.get("closures").and_then(Value::as_array) {
        for ch in closures {
            if let Some(csum) = ch.get("mir_safety").filter(|v| v.is_object()) {
                collect_closure_info(csum, info);
            }
        }
    }
}

/// Detect every node participating in a cycle (SCC of size > 1 or self-loop)
/// using iterative/recursive Tarjan's SCC algorithm.
fn find_cyclic_nodes(graph: &BTreeMap<String, BTreeSet<String>>) -> BTreeSet<String> {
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

/// Apply sound bottom-up SCC/topological call-graph & drop closure across one or more
/// verified Rust crates. Returns the number of `Conditional` verdicts promoted to `Proved`.
pub fn apply_workspace_call_graph_closure(
    verdicts: &mut [TargetVerdict],
    extractions: &[&RustExtractionReport],
) -> usize {
    let mut info_by_qname: BTreeMap<String, FunctionClosureInfo> = BTreeMap::new();
    for report in extractions {
        for raw in &report.extraction.functions {
            if !raw.mir_safety.is_object() {
                continue;
            }
            let mut info = FunctionClosureInfo {
                is_acyclic: true,
                has_external_drop: false,
                unresolved_callees: BTreeSet::new(),
                local_drops: BTreeSet::new(),
            };
            collect_closure_info(&raw.mir_safety, &mut info);
            info_by_qname.insert(raw.qualified_name.clone(), info);
        }
    }

    // Build dependency graph (callees + local drops) for SCC cycle detection.
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (qname, info) in &info_by_qname {
        let mut deps = info.unresolved_callees.clone();
        deps.extend(info.local_drops.iter().cloned());
        graph.insert(qname.clone(), deps);
    }
    let cyclic = find_cyclic_nodes(&graph);

    // Seed initially proved qualified names (including scalar/stateful/structural Proved).
    let mut proved_set: BTreeSet<String> = verdicts
        .iter()
        .filter(|v| v.proof_status == ProofStatus::Proved && v.active_boundaries.is_empty())
        .map(|v| v.qualified_name.clone())
        .collect();

    let mut promoted_count = 0usize;
    loop {
        let mut changed = false;
        for v in verdicts.iter_mut() {
            if v.proof_status != ProofStatus::Conditional {
                continue;
            }
            // Only eligible if the SOLE active boundary is `mir-exits-delegated-callees`
            // (never bypass `boundaries.toml`, U3 unsafe_boundary, mem::forget, or exits(unwind)!).
            if v.active_boundaries.len() != 1
                || v.active_boundaries[0].boundary_id != DELEGATED_BOUNDARY_ID
            {
                continue;
            }
            if cyclic.contains(&v.qualified_name) {
                continue;
            }
            let Some(info) = info_by_qname.get(&v.qualified_name) else {
                continue;
            };
            if !info.is_acyclic || info.has_external_drop {
                continue;
            }
            let all_callees_proved = info
                .unresolved_callees
                .iter()
                .all(|c| proved_set.contains(c));
            let all_drops_proved = info.local_drops.iter().all(|d| proved_set.contains(d));
            if all_callees_proved && all_drops_proved {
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
                proved_set.insert(v.qualified_name.clone());
                promoted_count += 1;
                changed = true;
            }
        }
        if !changed {
            break;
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
            fingerprint: "1".repeat(64),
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
            diagnostic: Some("ok".into()),
        }
    }

    #[test]
    fn tarjan_detects_direct_and_mutual_recursion_only() {
        let mut g = BTreeMap::new();
        g.insert("leaf".into(), BTreeSet::new());
        g.insert("caller".into(), BTreeSet::from(["leaf".into()]));
        g.insert("self_rec".into(), BTreeSet::from(["self_rec".into()]));
        g.insert("mut_a".into(), BTreeSet::from(["mut_b".into()]));
        g.insert("mut_b".into(), BTreeSet::from(["mut_a".into()]));
        let cyc = find_cyclic_nodes(&g);
        assert!(!cyc.contains("leaf"));
        assert!(!cyc.contains("caller"));
        assert!(cyc.contains("self_rec"));
        assert!(cyc.contains("mut_a"));
        assert!(cyc.contains("mut_b"));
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
}
