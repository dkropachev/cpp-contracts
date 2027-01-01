//! Three-tier liveness & progress verification backed by `asynchronous/Temporal.antt` (#504 C-3).
//!
//! Strictly enforces `progress.discharged_by_safety == false` everywhere:
//! - **Tier 0 (`progress: proved`, zero premises)**:
//!   - Check a return derivation over all reachable MIR edges, including
//!     concrete callees. Cyclic bodies require independent rank evidence.
//! - **Tier 1 (`progress: conditional`, suspending `async fn`s ONLY)**:
//!   - Project-wide `[progress.defaults]` (`runnable_eventually_polled`,
//!     `wake_eventually_delivered`), applied strictly to suspending `async fn`s
//!     (`is_async || !coroutines.is_empty()`), never to synchronous functions.
//! - **Tier 2 (protocol-specific eventualities)**: retain explicit premises
//!   and leave progress open without a source-linked proof of the goal.

mod poll;
pub(super) mod ranked;
pub(super) mod termination;
pub use termination::THEOREM as CFG_RETURNS;

use contracts_antt::{AnTTProjectInput, DualKernelVerdict};
use contracts_frontend_rust::{ContractMetadata, RawRustFunction};
use contracts_schema::{ProgressRecord, ProofStatus, TIER1_ASYNC_DEFAULT_PREMISES};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::classify::build_progress_record;
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
pub use crate::temporal::premise_temporal_formula;

/// A discharged progress check carries its independent kernel receipt.
pub type CheckedProgress = (ProgressRecord, Option<contracts_antt::AnTTReceipt>);

fn without_kernel(
    status: ProofStatus,
    premises: Vec<String>,
) -> Result<CheckedProgress, VerifyError> {
    Ok((build_progress_record(status, premises)?, None))
}

/// A generic induction principle is insufficient without a derivation of
/// its step for each reachable backedge. Diagnose a concrete first-step
/// counterexample only when no precondition can exclude the witness.
pub fn verify_decreases_progress<E: AnTTExecutor>(
    raw: &RawRustFunction,
    engine: &VerificationEngine<E>,
    rank_expr: &str,
    requires: &[String],
) -> Result<CheckedProgress, VerifyError> {
    let rank = rank_expr.trim();
    if rank.is_empty() {
        return without_kernel(ProofStatus::Violated, Vec::new());
    }
    if ranked::matches_rank(raw, rank) {
        return termination::check(raw, None, engine);
    }
    if raw.mir_safety["is_acyclic"] == true {
        return termination::check(raw, None, engine);
    }
    let facts = &raw.mir_safety["loop_progress"];
    let witness = &facts["counterexample"];
    let parameter = witness["parameter"]
        .as_u64()
        .and_then(|v| usize::try_from(v).ok())
        .and_then(|i| raw.parameters.get(i));
    let positive = |v: &Value| {
        v.as_str()
            .and_then(|s| s.parse::<u128>().ok())
            .is_some_and(|n| n > 0)
    };
    let refuted = requires.is_empty()
        && !raw.is_async
        && !raw.is_unsafe
        && raw.coroutines.is_empty()
        && raw.mir_safety["is_acyclic"] == false
        && raw.mir_safety["has_unsafe_block"] == false
        && parameter.is_some_and(|p| {
            p.name == rank && p.ty["kind"] == "integer" && p.ty["signed"] == false
        })
        && witness["rank"] == rank
        && witness["before"] == 0
        && positive(&witness["limit"])
        && positive(&witness["after"])
        && witness["header"].is_u64()
        && witness["latch"].is_u64()
        && facts["backedges"] == serde_json::json!([[witness["latch"], witness["header"]]]);
    without_kernel(
        if refuted {
            ProofStatus::Violated
        } else {
            ProofStatus::Unproved
        },
        Vec::new(),
    )
}

/// Validate that an extracted MIR coroutine transition graph (`mir_safety.functional_facts.async_protocol`)
/// has at least one reachable goal state and no deadlocked active suspension state (#529 G-3).
fn coroutine_graph_reaches_goal(raw: &RawRustFunction) -> bool {
    let Some(ap) = raw
        .mir_safety
        .get("functional_facts")
        .and_then(|ff| ff.get("async_protocol"))
        .and_then(Value::as_object)
    else {
        return true;
    };
    let goal_states: BTreeSet<u64> = ap
        .get("goal_states")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_u64).collect())
        .unwrap_or_default();
    if goal_states.is_empty() {
        return false;
    }
    let active_states: BTreeSet<u64> = ap
        .get("active_region_states")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_u64).collect())
        .unwrap_or_default();
    let mut rev_adj: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    if let Some(edges) = ap.get("edges").and_then(Value::as_array) {
        for e in edges {
            if let (Some(from), Some(to)) = (
                e.get("from_state").and_then(Value::as_u64),
                e.get("to_state").and_then(Value::as_u64),
            ) {
                rev_adj.entry(to).or_default().push(from);
            }
        }
    }
    let mut can_reach: BTreeSet<u64> = goal_states.clone();
    let mut queue: VecDeque<u64> = goal_states.into_iter().collect();
    while let Some(cur) = queue.pop_front() {
        if let Some(ps) = rev_adj.get(&cur) {
            for &p in ps {
                if can_reach.insert(p) {
                    queue.push_back(p);
                }
            }
        }
    }
    active_states.iter().all(|s| can_reach.contains(s))
}

/// Check the executable coroutine dispatch and prove polling under the
/// declared scheduling assumptions. A protocol-specific goal needs its
/// own derivation from the state transitions.
pub fn verify_conditional_temporal_progress<E: AnTTExecutor>(
    raw: &RawRustFunction,
    engine: &VerificationEngine<E>,
    premises: &[String],
    target_state: &str,
) -> Result<CheckedProgress, VerifyError> {
    if premises.is_empty() {
        return without_kernel(ProofStatus::Unproved, Vec::new());
    }
    for p in premises {
        if premise_temporal_formula(p).is_none() {
            return Err(VerifyError::RustMir(format!(
                "unknown C-3 progress premise `{p}`"
            )));
        }
    }
    if !coroutine_graph_reaches_goal(raw) {
        return without_kernel(ProofStatus::Violated, premises.to_vec());
    }

    if target_state != "Polled"
        || !premises
            .iter()
            .map(String::as_str)
            .eq(TIER1_ASYNC_DEFAULT_PREMISES.iter().copied())
    {
        return without_kernel(ProofStatus::Unproved, premises.to_vec());
    }
    let Some(project) = poll::project(raw) else {
        return without_kernel(ProofStatus::Unproved, premises.to_vec());
    };
    let receipt = engine.executor().execute(&project)?;
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || !receipt.dual_kernel.terminal_passed
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || project.files.iter().any(|(name, contents)| {
            receipt.input_digests.get(name)
                != Some(&contracts_schema::sha256_bytes(contents.as_bytes()))
        })
    {
        return Err(VerifyError::IntegrityViolation(
            "invalid coroutine polling proof".into(),
        ));
    }
    Ok((
        build_progress_record(ProofStatus::Conditional, premises.to_vec())?,
        Some(receipt),
    ))
}

/// Evaluate the three-tier C-3 progress record for a Rust function.
/// - Tier 2 requires a separate protocol proof for the declared eventuality.
/// - Tier 0 rank claims require checked progress on every reachable backedge.
/// - Tier 1: suspending `async fn` (`raw.is_async || !raw.coroutines.is_empty()`) ->
///   automatic executor defaults (`runnable_eventually_polled`, `wake_eventually_delivered`)
/// - Tier 0 synchronous returns require a dual-kernel derivation for the extracted CFG.
/// - Otherwise: honestly `Unproved` (never conflated with safety!).
///
/// Returns the validated progress record and the kernel receipt when applicable.
pub fn check_rust_function_progress<E: AnTTExecutor>(
    raw: &RawRustFunction,
    meta: &ContractMetadata,
    safety_status: ProofStatus,
    has_unproved_callees: bool,
    engine: &VerificationEngine<E>,
) -> Result<CheckedProgress, VerifyError> {
    // Tier 2: Explicit per-function / per-trait progress contract
    if let Some(ref prog) = meta.progress {
        if prog.assumes.is_empty() {
            // Termination alone cannot establish an arbitrary eventuality.
            return without_kernel(ProofStatus::Unproved, Vec::new());
        }
        return verify_conditional_temporal_progress(raw, engine, &prog.assumes, &prog.eventually);
    }

    // Tier 0: Explicit `decreases(rank)` termination rank
    if let Some(ref rank) = meta.decreases {
        return verify_decreases_progress(raw, engine, rank, &meta.requires);
    }

    // Tier 1: Automatic async executor defaults (STRICTLY for suspending async fns only!)
    if (raw.is_async || !raw.coroutines.is_empty())
        && matches!(
            safety_status,
            ProofStatus::Proved | ProofStatus::Conditional
        )
    {
        let defaults: Vec<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect();
        return verify_conditional_temporal_progress(raw, engine, &defaults, "Polled");
    }

    if has_unproved_callees || meta.exits.as_deref() == Some("unwind") {
        return without_kernel(ProofStatus::Unproved, Vec::new());
    }
    termination::check(raw, None, engine)
}

pub fn evaluate_rust_function_progress<E: AnTTExecutor>(
    raw: &RawRustFunction,
    meta: &ContractMetadata,
    safety_status: ProofStatus,
    has_unproved_callees: bool,
    engine: &VerificationEngine<E>,
) -> Result<ProgressRecord, VerifyError> {
    let (rec, _) =
        check_rust_function_progress(raw, meta, safety_status, has_unproved_callees, engine)?;
    Ok(rec)
}

#[cfg(test)]
mod tests {
    use super::*;
    use contracts_antt::AnTTError;
    use contracts_antt::{
        audit_antt_source, AnTTCheckSummary, AnTTCoreSummary, AnTTReceipt, AnTTToolIdentity,
        ModuleCheckLine, OanttReceiptEntry, ANTT_RECEIPT_KIND, ANTT_RECEIPT_SCHEMA_VERSION,
    };
    use contracts_frontend_rust::{ProgressClauseSpec, SourceLocation, SourceSpan};
    use contracts_schema::sha256_bytes;
    use serde_json::json;
    use std::collections::BTreeMap;

    struct ConstructiveAuditExecutor;
    impl AnTTExecutor for ConstructiveAuditExecutor {
        fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
            let mut input_digests = BTreeMap::new();
            for (k, v) in &project.files {
                audit_antt_source(v).map_err(|diagnostics| AnTTError::ConstructiveAuditFailed {
                    summary: "audit failed".into(),
                    diagnostics,
                })?;
                input_digests.insert(k.clone(), sha256_bytes(v.as_bytes()));
            }
            let mut oantt_digests = BTreeMap::new();
            oantt_digests.insert(
                format!("{}.oantt", project.project_name),
                OanttReceiptEntry {
                    module: project.project_name.clone(),
                    format_version: 98,
                    sha256: sha256_bytes(b"ATB2MOCK"),
                    body_len: 8,
                    axioms_count: 0,
                    holes_count: 0,
                    refused_count: 0,
                },
            );
            let mut receipt = AnTTReceipt {
                schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
                kind: ANTT_RECEIPT_KIND.into(),
                project_name: project.project_name.clone(),
                allow_axioms_used: false,
                allow_holes_used: false,
                native_extensions: project.native_extensions.clone(),
                input_digests,
                library_digests: BTreeMap::new(),
                oantt_digests,
                tools: AnTTToolIdentity {
                    antt_version: "antt 0.0.0 (stub)".into(),
                    antt_sha256: sha256_bytes(b"antt"),
                    antt_core_sha256: sha256_bytes(b"antt-core"),
                },
                elaboration: AnTTCheckSummary {
                    exit_code: 0,
                    modules_checked: 1,
                    declarations_admitted: project.shown_theorems.len() as u64,
                    declarations_rejected: 0,
                    declarations_with_holes: 0,
                    modules: vec![ModuleCheckLine {
                        path: "src/Lib.antt".into(),
                        admitted: project.shown_theorems.len() as u64,
                        rejected: 0,
                        with_holes: 0,
                    }],
                },
                dual_kernel: AnTTCoreSummary {
                    exit_code: 0,
                    saw_kernel_new: true,
                    saw_kernel_proved: true,
                    items_checked: 6,
                    shown_theorems: project.shown_theorems.clone(),
                    axioms_none_count: project.shown_theorems.len(),
                    terminal_passed: true,
                },
                verdict: DualKernelVerdict::Passed,
                receipt_sha256: String::new(),
            };
            receipt.receipt_sha256 = receipt.compute_sha256()?;
            Ok(receipt)
        }
    }

    fn base_fn(is_async: bool, is_acyclic: bool) -> RawRustFunction {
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
                offset: 40,
            },
        };
        RawRustFunction {
            crate_name: "demo".into(),
            def_path: "demo::f".into(),
            qualified_name: "demo::f".into(),
            def_hash: "h1".into(),
            source: sp,
            source_text: None,
            contract_docs: Vec::new(),
            parameters: Vec::new(),
            projections: Vec::new(),
            mutable_parameters: Vec::new(),
            atomic_event: Value::Null,
            cursor_split: Value::Null,
            cleanups: Vec::new(),
            induction: Value::Null,
            unrolled_backedges: 0,
            result_type: json!({"kind": "unit"}),
            result_variants: Value::Array(Vec::new()),
            synchronization: Value::Null,
            constructor: Value::Null,
            guarded_take: Value::Null,
            reader_paths: Value::Null,
            effects: Value::Null,
            preservation: Value::Null,
            exits: Value::Null,
            coroutines: Vec::new(),
            extraction_status: "unsupported".into(),
            unsupported_reason: None,
            body: Value::Null,
            dependencies: Vec::new(),
            is_unsafe: false,
            mir_safety: json!({"is_acyclic": is_acyclic}),
            is_async,
            is_generic: false,
        }
    }

    fn base_meta() -> ContractMetadata {
        ContractMetadata {
            schema_version: 1,
            macro_version: "0.1.0".into(),
            requires: Vec::new(),
            ensures: vec!["true".into()],
            modifies: Vec::new(),
            ordering: None,
            exits: None,
            decreases: None,
            progress: None,
            unsafe_boundary: None,
            excluded_derives: Vec::new(),
        }
    }

    #[test]
    fn all_six_reviewed_premises_map_to_temporal_formulas() {
        for p in contracts_schema::ALL_PROGRESS_PREMISES {
            assert!(
                premise_temporal_formula(p).is_some(),
                "missing Temporal.antt formula for `{p}`"
            );
        }
        assert!(premise_temporal_formula("fair_poll").is_none());
    }

    #[test]
    fn three_tier_progress_enforces_tier0_tier1_async_only_and_tier2_all_four_premises() {
        let engine = VerificationEngine::new(ConstructiveAuditExecutor);

        // Acyclicity and a passing safety result without compiler edges are insufficient.
        let sync_acyclic = base_fn(false, true);
        let p0a = evaluate_rust_function_progress(
            &sync_acyclic,
            &base_meta(),
            ProofStatus::Proved,
            false,
            &engine,
        )
        .unwrap();
        assert_eq!(p0a.outcome, ProofStatus::Unproved);
        assert!(p0a.premises.is_empty());
        assert!(!p0a.discharged_by_safety);

        // A list of variable names supplies no proof of the loop step.
        let mut sync_loop = base_fn(false, false);
        sync_loop.mir_safety = json!({
            "is_acyclic": false,
            "loop_progress": {
                "backedge_count": 1,
                "loop_headers": [1],
                "strictly_decreasing_vars": ["remaining"],
                "has_unbounded_backedge": false
            }
        });
        let mut dec_meta = base_meta();
        dec_meta.decreases = Some("remaining".into());
        let p0b = evaluate_rust_function_progress(
            &sync_loop,
            &dec_meta,
            ProofStatus::Conditional,
            false,
            &engine,
        )
        .unwrap();
        assert_eq!(p0b.outcome, ProofStatus::Unproved);
        assert!(p0b.premises.is_empty());
        assert!(!p0b.discharged_by_safety);

        // Missing rank evidence alone supplies no counterexample.
        let mut bad_dec_meta = base_meta();
        bad_dec_meta.decreases = Some("non_decreasing".into());
        let p0_bad = evaluate_rust_function_progress(
            &sync_loop,
            &bad_dec_meta,
            ProofStatus::Conditional,
            false,
            &engine,
        )
        .unwrap();
        assert_eq!(p0_bad.outcome, ProofStatus::Unproved);

        let unbounded_loop = base_fn(false, false);
        let p0_unb = evaluate_rust_function_progress(
            &unbounded_loop,
            &dec_meta,
            ProofStatus::Conditional,
            false,
            &engine,
        )
        .unwrap();
        assert_eq!(p0_unb.outcome, ProofStatus::Unproved);

        // Negative control (#529 G-3): deadlocked async coroutine with no reachable goal state -> Violated!
        let mut deadlocked_async = base_fn(true, false);
        deadlocked_async.mir_safety = json!({
            "is_acyclic": false,
            "functional_facts": {
                "async_protocol": {
                    "active_region_states": [0, 1],
                    "goal_states": [],
                    "edges": [
                        { "name": "loop", "from_state": 0, "to_state": 1, "is_goal": false, "is_justice": true },
                        { "name": "back", "from_state": 1, "to_state": 0, "is_goal": false, "is_justice": false }
                    ]
                }
            }
        });
        let p_deadlock = evaluate_rust_function_progress(
            &deadlocked_async,
            &base_meta(),
            ProofStatus::Conditional,
            true,
            &engine,
        )
        .unwrap();
        assert_eq!(p_deadlock.outcome, ProofStatus::Violated);

        // Sync loop WITHOUT decreases stays Unproved (Tier 1 defaults NEVER apply to sync fns!)
        let p_sync_unproved = evaluate_rust_function_progress(
            &sync_loop,
            &base_meta(),
            ProofStatus::Proved,
            false,
            &engine,
        )
        .unwrap();
        assert_eq!(p_sync_unproved.outcome, ProofStatus::Unproved);
        assert!(p_sync_unproved.premises.is_empty());

        // Default premises without a real poll graph supply no scheduling proof.
        let async_fn = base_fn(true, false);
        let p1 = evaluate_rust_function_progress(
            &async_fn,
            &base_meta(),
            ProofStatus::Conditional,
            true,
            &engine,
        )
        .unwrap();
        assert_eq!(p1.outcome, ProofStatus::Unproved);
        assert_eq!(
            p1.premises,
            vec![
                "runnable_eventually_polled".to_string(),
                "wake_eventually_delivered".to_string()
            ]
        );
        assert!(!p1.discharged_by_safety);

        // A scheduler theorem cannot establish a named completion event.
        for explicit_premise in [
            "timer_eventually_fires",
            "peer_eventually_responds_or_closes",
            "peer_eventually_signals_or_drops",
            "external_call_eventually_completes",
        ] {
            let mut t2_meta = base_meta();
            t2_meta.progress = Some(ProgressClauseSpec {
                assumes: vec![
                    "runnable_eventually_polled".into(),
                    "wake_eventually_delivered".into(),
                    explicit_premise.into(),
                ],
                eventually: "CompletedOrClosed".into(),
            });
            let p2 = evaluate_rust_function_progress(
                &async_fn,
                &t2_meta,
                ProofStatus::Conditional,
                true,
                &engine,
            )
            .unwrap();
            assert_eq!(p2.outcome, ProofStatus::Unproved);
            assert!(p2.premises.contains(&explicit_premise.to_string()));
            assert!(!p2.discharged_by_safety);
        }

        // Unknown / unreviewed premise name fails closed
        let mut bad_meta = base_meta();
        bad_meta.progress = Some(ProgressClauseSpec {
            assumes: vec!["fair_poll".into()],
            eventually: "Done".into(),
        });
        assert!(evaluate_rust_function_progress(
            &async_fn,
            &bad_meta,
            ProofStatus::Conditional,
            true,
            &engine
        )
        .is_err());
    }
}
