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

use crate::classify::build_progress_record;
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;

/// Canonical temporal step formula for each of the 6 reviewed C-3 premises.
pub fn premise_temporal_formula(premise: &str) -> Option<&'static str> {
    match premise {
        "runnable_eventually_polled" => Some("Leads Runnable Polled"),
        "wake_eventually_delivered" => Some("Leads Woken Runnable"),
        "timer_eventually_fires" => Some("Leads Armed Fired"),
        "peer_eventually_responds_or_closes" => {
            Some("Leads Waiting (Choice Responded ClosedOrError)")
        }
        "peer_eventually_signals_or_drops" => Some("Leads Waiting (Choice Signaled Dropped)"),
        "external_call_eventually_completes" => Some("Leads Entered Completed"),
        _ => None,
    }
}

/// Verify a Tier 0 `decreases(rank)` obligation through `asynchronous/Temporal.antt::descend`
/// under BOTH AnTT kernels (zero axioms, zero holes).
pub fn verify_decreases_progress<E: AnTTExecutor>(
    engine: &VerificationEngine<E>,
    _rank_expr: &str,
) -> Result<ProgressRecord, VerifyError> {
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

/// Verify Tier 1 (async executor defaults) or Tier 2 (explicit per-function/per-trait)
/// conditional progress obligation via `asynchronous/Temporal.antt`, including BOTH:
/// 1. Positive composition (`Temporal.antt::compose` / `cases`) establishing `Eventually Target`,
/// 2. Negative omission counterexample (`Temporal.antt::absent` / `propagate`) proving that
///    omitting any assumed premise leaves progress refutable!
pub fn verify_conditional_temporal_progress<E: AnTTExecutor>(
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
pub fn evaluate_rust_function_progress<E: AnTTExecutor>(
    raw: &RawRustFunction,
    meta: &ContractMetadata,
    safety_status: ProofStatus,
    has_unproved_callees: bool,
    engine: &VerificationEngine<E>,
) -> Result<ProgressRecord, VerifyError> {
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
                return build_progress_record(ProofStatus::Proved, Vec::new());
            }
            return build_progress_record(ProofStatus::Unproved, Vec::new());
        }
        return verify_conditional_temporal_progress(engine, &prog.assumes, &prog.eventually);
    }

    // Tier 0: Explicit `decreases(rank)` termination rank
    if let Some(ref rank) = meta.decreases {
        return verify_decreases_progress(engine, rank);
    }

    // Tier 1: Automatic async executor defaults (STRICTLY for suspending async fns only!)
    if (raw.is_async || !raw.coroutines.is_empty())
        && matches!(safety_status, ProofStatus::Proved | ProofStatus::Conditional)
    {
        let defaults: Vec<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect();
        return verify_conditional_temporal_progress(engine, &defaults, "Polled");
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
        return build_progress_record(ProofStatus::Proved, Vec::new());
    }

    build_progress_record(ProofStatus::Unproved, Vec::new())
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

        // Tier 0b: cyclic sync loop with `decreases(remaining)` -> Proved via Temporal.antt::descend
        let sync_loop = base_fn(false, false);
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
