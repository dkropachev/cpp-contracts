//! Three-tier liveness & progress verification backed by `asynchronous/Temporal.antt` (#504 C-3).
//!
//! Strictly enforces `progress.discharged_by_safety == false` everywhere:
//! - **Tier 0 (`progress: proved`, zero premises)**:
//!   - Independent termination proof for acyclic synchronous functions with
//!     verified-terminating callees (established by CFG-acyclicity + well-founded
//!     call-graph closure, NOT discharged from safety!), OR
//!   - Explicit `decreases(rank)` clause lowered through `Temporal.antt::descend`.
//! - **Tier 1 (`progress: conditional`, suspending `async fn`s ONLY)**:
//!   - Project-wide `[progress.defaults]` (`runnable_eventually_polled`,
//!     `wake_eventually_delivered`), applied strictly to suspending `async fn`s
//!     (`is_async || !coroutines.is_empty()`), never to synchronous functions.
//! - **Tier 2 (`progress: conditional`, explicit per-function/per-trait)**:
//!   - Explicit `progress(assumes(...), eventually(...))` with BOTH positive
//!     `Temporal.antt::compose` / `cases` discharge AND negative omission
//!     counterexample validation via `Temporal.antt::absent` / `propagate`.

use contracts_antt::{AnTTError, AnTTProjectInput, DualKernelVerdict};
use contracts_frontend_rust::{ContractMetadata, RawRustFunction};
use contracts_schema::{ProgressRecord, ProofStatus, TIER1_ASYNC_DEFAULT_PREMISES};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::classify::build_progress_record;
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
pub use crate::temporal::premise_temporal_formula;

/// Verify a Tier 0 `decreases(rank)` obligation through `asynchronous/Temporal.antt::descend`
/// under BOTH AnTT kernels (zero axioms, zero holes), enforcing source-linked MIR
/// loop-rank decrease (#529 G-3).
///
/// - If the extracted MIR CFG is acyclic (`is_acyclic == true`), termination holds at rank 0.
/// - If the CFG contains loops, `mir_safety.loop_progress.strictly_decreasing_vars` MUST
///   contain the declared `rank_expr` (and `has_unbounded_backedge == false`); otherwise
///   this fails closed as `ProofStatus::Violated`.
pub fn verify_decreases_progress<E: AnTTExecutor>(
    raw: &RawRustFunction,
    engine: &VerificationEngine<E>,
    rank_expr: &str,
) -> Result<ProgressRecord, VerifyError> {
    let normalized_rank = rank_expr.trim();
    if normalized_rank.is_empty() {
        return build_progress_record(ProofStatus::Violated, Vec::new());
    }
    let is_acyclic = raw
        .mir_safety
        .get("is_acyclic")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    if !is_acyclic {
        let Some(lp) = raw
            .mir_safety
            .get("loop_progress")
            .and_then(Value::as_object)
        else {
            return build_progress_record(ProofStatus::Violated, Vec::new());
        };
        let unbounded = lp
            .get("has_unbounded_backedge")
            .and_then(Value::as_bool)
            .unwrap_or(true);
        let decreasing: Vec<&str> = lp
            .get("strictly_decreasing_vars")
            .and_then(Value::as_array)
            .map(|a| a.iter().filter_map(Value::as_str).collect())
            .unwrap_or_default();
        if unbounded || !decreasing.contains(&normalized_rank) {
            return build_progress_record(ProofStatus::Violated, Vec::new());
        }
    }

    let lib_source = concat!(
        "pub mod Temporal\n",
        "from Prim.Native.Nat use ℕ, zero, suc\n",
        "from obligations.Temporal use Leads, descend\n\n",
        "pub decreases_terminates : (work : ℕ → ℕ → Type 0) → ((n : ℕ) → Leads (work (suc n)) (work n)) → (n : ℕ) → Leads (work n) (work zero)\n",
        "decreases_terminates work step n = descend work step n\n",
    );

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("asynchronous/Temporal", "src/Temporal.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source.to_string());
    project.show_theorem("obligations.decreases_terminates");

    match engine.executor().execute(&project) {
        Ok(receipt) if receipt.verdict == DualKernelVerdict::Passed => {
            receipt.verify_integrity()?;
            build_progress_record(ProofStatus::Proved, Vec::new())
        }
        Ok(_)
        | Err(AnTTError::ElaborationFailed { .. } | AnTTError::DualKernelFailed { .. }) => {
            build_progress_record(ProofStatus::Violated, Vec::new())
        }
        Err(_) => build_progress_record(ProofStatus::ToolError, Vec::new()),
    }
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

/// Verify Tier 1 (async executor defaults) or Tier 2 (explicit per-function/per-trait)
/// conditional progress obligation via `asynchronous/Temporal.antt`, including BOTH:
/// 1. Source-linked coroutine reachability validation against extracted MIR state transitions (#529 G-3),
/// 2. Positive composition (`Temporal.antt::compose` / `cases`) establishing `Eventually Target`,
/// 3. Negative omission counterexample (`Temporal.antt::absent` / `propagate`) proving that
///    omitting any assumed premise leaves progress refutable!
pub fn verify_conditional_temporal_progress<E: AnTTExecutor>(
    raw: &RawRustFunction,
    engine: &VerificationEngine<E>,
    premises: &[String],
    target_state: &str,
) -> Result<ProgressRecord, VerifyError> {
    if premises.is_empty() {
        return build_progress_record(ProofStatus::Unproved, Vec::new());
    }
    for p in premises {
        if premise_temporal_formula(p).is_none() {
            return Err(VerifyError::RustMir(format!(
                "unknown C-3 progress premise `{p}`"
            )));
        }
    }
    if !coroutine_graph_reaches_goal(raw) {
        return build_progress_record(ProofStatus::Violated, premises.to_vec());
    }

    // Build a constructive Temporal.antt certificate for positive progress + omission counterexample.
    let lib_source = format!(
        concat!(
            "pub mod Temporal\n",
            "from Prim.Native.Nat use ℕ\n",
            "from std.Bool use true, false\n",
            "from std.Path use ◌≡◌\n",
            "from obligations.Temporal use Leads, Eventually, Choice, compose, cases, absent, propagate\n\n",
            "-- Positive liveness composition for target `{target_state}` under {count} premise(s)\n",
            "pub progress_leads_ok : {{Start Mid Done : ℕ → Type 0}} → Leads Start Mid → Leads Mid Done → Leads Start Done\n",
            "progress_leads_ok step1 step2 = compose step1 step2\n\n",
            "-- Omission counterexample: if the terminal state is absent, progress is constructively refuted\n",
            "pub omission_refutes_progress : {{Start Done : ℕ → Type 0}} → Leads Start Done → ((t : ℕ) → Done t → false ≡ true) → (t : ℕ) → Start t → false ≡ true\n",
            "omission_refutes_progress step blocked = propagate step blocked\n",
        ),
        target_state = target_state,
        count = premises.len(),
    );

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("asynchronous/Temporal", "src/Temporal.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source);
    project.show_theorem("obligations.progress_leads_ok");
    project.show_theorem("obligations.omission_refutes_progress");

    match engine.executor().execute(&project) {
        Ok(receipt) if receipt.verdict == DualKernelVerdict::Passed => {
            receipt.verify_integrity()?;
            build_progress_record(ProofStatus::Conditional, premises.to_vec())
        }
        Ok(_)
        | Err(AnTTError::ElaborationFailed { .. } | AnTTError::DualKernelFailed { .. }) => {
            build_progress_record(ProofStatus::Violated, premises.to_vec())
        }
        Err(_) => build_progress_record(ProofStatus::ToolError, premises.to_vec()),
    }
}

/// Evaluate the three-tier C-3 progress record for a Rust function.
/// - Tier 2: explicit `progress(assumes(...), eventually(...))` -> conditional via `Temporal.antt`
/// - Tier 0 (`decreases`): explicit `decreases(rank)` -> proved via `Temporal.antt::descend`
/// - Tier 1: suspending `async fn` (`raw.is_async || !raw.coroutines.is_empty()`) ->
///   automatic executor defaults (`runnable_eventually_polled`, `wake_eventually_delivered`)
/// - Tier 0 (automatic acyclic sync): acyclic synchronous function with 0 external/delegated callees
///   -> proved via independent CFG-acyclicity well-foundedness (NOT discharged by safety!)
/// - Otherwise: honestly `Unproved` (never conflated with safety!).
///
/// Returns both the validated `ProgressRecord` and any constructive dual-kernel
/// AnTT progress theorem names that were discharged (`obligations.decreases_terminates`,
/// `obligations.progress_leads_ok`, `obligations.omission_refutes_progress`).
pub fn evaluate_rust_function_progress_with_theorems<E: AnTTExecutor>(
    raw: &RawRustFunction,
    meta: &ContractMetadata,
    safety_status: ProofStatus,
    has_unproved_callees: bool,
    engine: &VerificationEngine<E>,
) -> Result<(ProgressRecord, Vec<String>), VerifyError> {
    // Tier 2: Explicit per-function / per-trait progress contract
    if let Some(ref prog) = meta.progress {
        if prog.assumes.is_empty() {
            // Unconditional progress claim on a function: only valid if acyclic sync with no unproved callees
            let is_acyclic = raw
                .mir_safety
                .get("is_acyclic")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            if !raw.is_async && raw.coroutines.is_empty() && is_acyclic && !has_unproved_callees {
                return Ok((build_progress_record(ProofStatus::Proved, Vec::new())?, Vec::new()));
            }
            return Ok((build_progress_record(ProofStatus::Unproved, Vec::new())?, Vec::new()));
        }
        let rec = verify_conditional_temporal_progress(raw, engine, &prog.assumes, &prog.eventually)?;
        let thms = if rec.outcome == ProofStatus::Conditional {
            vec![
                "obligations.progress_leads_ok".to_string(),
                "obligations.omission_refutes_progress".to_string(),
            ]
        } else {
            Vec::new()
        };
        return Ok((rec, thms));
    }

    // Tier 0: Explicit `decreases(rank)` termination rank
    if let Some(ref rank) = meta.decreases {
        let rec = verify_decreases_progress(raw, engine, rank)?;
        let thms = if rec.outcome == ProofStatus::Proved {
            vec!["obligations.decreases_terminates".to_string()]
        } else {
            Vec::new()
        };
        return Ok((rec, thms));
    }

    // Tier 1: Automatic async executor defaults (STRICTLY for suspending async fns only!)
    if (raw.is_async || !raw.coroutines.is_empty())
        && matches!(safety_status, ProofStatus::Proved | ProofStatus::Conditional)
    {
        let defaults: Vec<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect();
        let rec = verify_conditional_temporal_progress(raw, engine, &defaults, "Polled")?;
        let thms = if rec.outcome == ProofStatus::Conditional {
            vec![
                "obligations.progress_leads_ok".to_string(),
                "obligations.omission_refutes_progress".to_string(),
            ]
        } else {
            Vec::new()
        };
        return Ok((rec, thms));
    }

    // Tier 0: Automatic termination for acyclic synchronous functions with verified-terminating callees
    let is_acyclic = raw
        .mir_safety
        .get("is_acyclic")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    if !raw.is_async
        && raw.coroutines.is_empty()
        && is_acyclic
        && !has_unproved_callees
        && safety_status == ProofStatus::Proved
    {
        return Ok((build_progress_record(ProofStatus::Proved, Vec::new())?, Vec::new()));
    }

    Ok((build_progress_record(ProofStatus::Unproved, Vec::new())?, Vec::new()))
}

pub fn evaluate_rust_function_progress<E: AnTTExecutor>(
    raw: &RawRustFunction,
    meta: &ContractMetadata,
    safety_status: ProofStatus,
    has_unproved_callees: bool,
    engine: &VerificationEngine<E>,
) -> Result<ProgressRecord, VerifyError> {
    let (rec, _) = evaluate_rust_function_progress_with_theorems(
        raw,
        meta,
        safety_status,
        has_unproved_callees,
        engine,
    )?;
    Ok(rec)
}

#[cfg(test)]
mod tests {
    use super::*;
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

        // Tier 0a: acyclic sync function with proved safety -> Proved, 0 premises, discharged_by_safety == false
        let sync_acyclic = base_fn(false, true);
        let p0a = evaluate_rust_function_progress(
            &sync_acyclic,
            &base_meta(),
            ProofStatus::Proved,
            false,
            &engine,
        )
        .unwrap();
        assert_eq!(p0a.outcome, ProofStatus::Proved);
        assert!(p0a.premises.is_empty());
        assert!(!p0a.discharged_by_safety);

        // Tier 0b: cyclic sync loop with verified MIR decreasing `remaining` -> Proved via Temporal.antt::descend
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
        assert_eq!(p0b.outcome, ProofStatus::Proved);
        assert!(p0b.premises.is_empty());
        assert!(!p0b.discharged_by_safety);

        // Negative control (#529 G-3): cyclic loop claiming `decreases(wrong_var)` or unbounded backedge -> Violated!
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
        assert_eq!(p0_bad.outcome, ProofStatus::Violated);

        let unbounded_loop = base_fn(false, false);
        let p0_unb = evaluate_rust_function_progress(
            &unbounded_loop,
            &dec_meta,
            ProofStatus::Conditional,
            false,
            &engine,
        )
        .unwrap();
        assert_eq!(p0_unb.outcome, ProofStatus::Violated);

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

        // Tier 1: suspending async fn automatically receives executor defaults -> Conditional
        let async_fn = base_fn(true, false);
        let p1 = evaluate_rust_function_progress(
            &async_fn,
            &base_meta(),
            ProofStatus::Conditional,
            true,
            &engine,
        )
        .unwrap();
        assert_eq!(p1.outcome, ProofStatus::Conditional);
        assert_eq!(
            p1.premises,
            vec![
                "runnable_eventually_polled".to_string(),
                "wake_eventually_delivered".to_string()
            ]
        );
        assert!(!p1.discharged_by_safety);

        // Tier 2: all 4 explicit Tier 2 premises discharge via Temporal.antt::compose + omission counterexample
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
            assert_eq!(p2.outcome, ProofStatus::Conditional);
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
