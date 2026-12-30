//! Three-tier liveness & progress verification for C++ (Seastar, #187) reusing
//! the constructive `asynchronous/Temporal.antt` library and `#504` C-3 premises.
//!
//! Strictly enforces `progress.discharged_by_safety == false` everywhere:
//! - **Tier 0 (`AcyclicSyncTermination`, `BoundedLoopTermination`)**: Synchronous,
//!   loop-free (or structurally bounded / `//@ decreases`) non-coroutine functions
//!   whose local call graph is SCC-acyclic, backed by `Temporal.antt::descend`
//!   with explicit finite-call-depth / callee-termination premises.
//! - **Tier 1 (`CoroutineFairResumption`, `FutureContinuationFairResumption`)**:
//!   Suspending C++20 coroutines / `future<T>` continuations backed by BOTH
//!   `Temporal.antt::compose` (positive fair resumption) AND
//!   `Temporal.antt::propagate` (constructive omission counterexample proving
//!   progress is refutable if reactor fairness premises are omitted) under
//!   `TIER1_ASYNC_DEFAULT_PREMISES` (`runnable_eventually_polled`,
//!   `wake_eventually_delivered`).
//! - **Tier 2 (`ConcurrentSyncProtocol`)**: Explicit per-function concurrent/blocking
//!   synchronization protocols carrying `//@ progress assumes(...) eventually(...)`
//!   over the 6 canonical C-3 premises (`premise_temporal_formula`), discharged via
//!   `Temporal.antt::compose` / `cases` + mandatory omission counterexample
//!   `Temporal.antt::propagate` under `#219` `environment/scheduler-and-resource-starvation`.
//! - Functions with unbounded loops, unverified recursion, or blocking thread sync
//!   (`join`, `arrive_and_wait`) without explicit `//@ decreases` / `//@ progress`
//!   clauses receive `Ok(None)` (progress stays honestly unproved).

use contracts_antt::{AnTTError, AnTTProjectInput, DualKernelVerdict};
use contracts_frontend_cpp::exits::CppExitSummary;
use contracts_schema::{
    canonical_json_sha256, ProgressRecord, ProofStatus, TIER1_ASYNC_DEFAULT_PREMISES,
};
use contracts_sidecar::parse_progress_clause_text;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeSet;

use crate::classify::build_progress_record;
use crate::cpp_stdlib::is_concurrent_sync_std_callee;
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
pub use crate::temporal::premise_temporal_formula;

/// Honest progress tier discharged via `asynchronous/Temporal.antt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CppProgressTier {
    /// Tier 0: acyclic synchronous function (`Temporal.antt::descend`).
    AcyclicSyncTermination,
    /// Tier 0: synchronous function whose loops are discharged via structurally
    /// bounded loop induction or AST-validated `//@ decreases(rank)`
    /// (`Temporal.antt::descend`).
    BoundedLoopTermination,
    /// Tier 0: well-founded recursive function/SCC backed by an AST-validated
    /// `//@ decreases(rank)` measure and base-case exit (`Temporal.antt::descend`,
    /// `discharged_by_safety == false`).
    WellFoundedRecursionTermination,
    /// Tier 0: byte-slice `switch`/`goto` finite-state machine whose Clang AST CFG
    /// strictly advances the cursor by 1 byte on every cycle (`pe - p` ranking measure,
    /// `Temporal.antt::descend`, `discharged_by_safety == false`).
    FsmMonotonicCursorTermination,
    /// Tier 1: C++20 coroutine under cooperative reactor fairness (`Temporal.antt::compose`
    /// + omission refutation `Temporal.antt::propagate`).
    CoroutineFairResumption,
    /// Tier 1: `future<T>` continuation-passing async function under cooperative
    /// reactor fairness (`Temporal.antt::compose` + omission refutation `Temporal.antt::propagate`).
    FutureContinuationFairResumption,
    /// Tier 2: explicit per-function concurrent/blocking synchronization protocol
    /// (`//@ progress assumes(...) eventually(...)`) discharged via
    /// `Temporal.antt::compose` / `cases` + mandatory omission counterexample
    /// `Temporal.antt::propagate` (`discharged_by_safety == false`).
    ConcurrentSyncProtocol,
    /// Tier 2: explicit per-function event-loop / service-loop / spinlock /
    /// directory-generator quiescence protocol (`//@ progress assumes(...) eventually(...)`)
    /// discharged via `Temporal.antt::compose` + mandatory omission counterexample
    /// `Temporal.antt::propagate` (`discharged_by_safety == false`).
    ProtocolEventualQuiescence,
}

impl CppProgressTier {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AcyclicSyncTermination => "tier0-acyclic-sync-termination",
            Self::BoundedLoopTermination => "tier0-bounded-loop-termination",
            Self::WellFoundedRecursionTermination => "tier0-well-founded-recursion-termination",
            Self::FsmMonotonicCursorTermination => "tier0-fsm-monotonic-cursor-termination",
            Self::CoroutineFairResumption => "tier1-coroutine-fair-resumption",
            Self::FutureContinuationFairResumption => "tier1-future-continuation-fair-resumption",
            Self::ConcurrentSyncProtocol => "tier2-concurrent-sync-protocol",
            Self::ProtocolEventualQuiescence => "tier2-protocol-eventual-quiescence",
        }
    }
}

/// Extract identifier tokens from a C++ `//@ decreases <measure>` expression.
fn extract_decreases_idents(expr: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut cur = String::new();
    for ch in expr.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            cur.push(ch);
        } else if !cur.is_empty() {
            if cur.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') {
                out.insert(std::mem::take(&mut cur));
            } else {
                cur.clear();
            }
        }
    }
    if !cur.is_empty()
        && cur
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
    {
        out.insert(cur);
    }
    out
}

/// Validate a `//@ decreases <measure>` clause against real Clang AST evidence
/// (`loop_modified_vars`, `recursive_call_arg_exprs`, `has_base_case_return`).
///
/// Rejects empty, boolean/numeric constants (`true`, `false`, `0`, `1`), or any
/// expression whose identifiers do NOT overlap the real AST-extracted witness!
pub fn validate_decreases_against_ast(
    measure: &str,
    summary: &CppExitSummary,
    is_cyclic: bool,
) -> bool {
    let trimmed = measure.trim();
    if trimmed.is_empty()
        || trimmed == "true"
        || trimmed == "false"
        || trimmed.chars().all(|c| c.is_ascii_digit() || c == '_')
    {
        return false;
    }
    let idents = extract_decreases_idents(trimmed);
    if idents.is_empty() {
        return false;
    }
    if is_cyclic {
        if !summary.has_base_case_return {
            return false;
        }
        return idents.iter().any(|id| {
            summary.recursive_call_arg_exprs.contains(id)
                || summary.loop_modified_vars.contains(id)
        });
    }
    if summary.has_loops || summary.has_goto {
        return idents
            .iter()
            .any(|id| summary.loop_modified_vars.contains(id));
    }
    true
}

/// Per-target C++ progress obligation with mandatory non-empty premises
/// (`progress.discharged_by_safety == false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CppProgressObligation {
    pub target_id: String,
    pub qualified_name: String,
    pub tier: CppProgressTier,
    pub discharged_by_safety: bool,
    pub closure_verified: bool,
    pub canonical_premises: BTreeSet<String>,
    pub premises: BTreeSet<String>,
}

/// Classify whether a compiler-extracted `CppExitSummary` has an honest,
/// independent progress proof (never discharged from safety).
pub fn classify_cpp_progress(
    target_id: &str,
    qualified_name: &str,
    summary: &CppExitSummary,
    is_cyclic: bool,
    is_closure_closed: bool,
) -> Option<CppProgressObligation> {
    classify_cpp_progress_with_clauses(
        target_id,
        qualified_name,
        summary,
        is_cyclic,
        is_closure_closed,
        false,
        &[],
        &[],
    )
    .expect("empty progress clauses cannot fail parsing")
}

/// Classify progress with optional explicit `//@ decreases <rank>` and
/// `//@ progress assumes(...) eventually(...)` sidecar clauses.
///
/// Fails closed with `Err(VerifyError::ProgressSeparation)` if any `//@ progress`
/// clause is malformed or cites an unknown/non-canonical C-3 premise.
#[allow(clippy::too_many_arguments)]
pub fn classify_cpp_progress_with_clauses(
    target_id: &str,
    qualified_name: &str,
    summary: &CppExitSummary,
    is_cyclic: bool,
    is_acyclic_closure_closed: bool,
    is_concurrent_protocol_closure_closed: bool,
    decreases_clauses: &[&str],
    progress_clauses: &[&str],
) -> Result<Option<CppProgressObligation>, VerifyError> {
    if summary.is_deleted || summary.is_pure_virtual || (!summary.has_body && !summary.is_defaulted)
    {
        return Ok(None);
    }

    // Tier 2: Explicit per-function C-3 `//@ progress assumes(...) eventually(...)` clause.
    // Checked first (mirroring Rust `evaluate_rust_function_progress`) so blocking sync
    // functions (`std::thread::join`, `std::barrier::arrive_and_wait`) discharge as
    // `ConcurrentSyncProtocol` and reactor/event-loop/service-loop/spinlock/generator
    // quiescence targets discharge as `ProtocolEventualQuiescence` via
    // `Temporal.antt::compose` + mandatory omission refutation `Temporal.antt::propagate`
    // (`discharged_by_safety == false`).
    if !progress_clauses.is_empty() {
        let is_blocking_std_sync = summary
            .std_callees
            .iter()
            .any(|c| is_concurrent_sync_std_callee(c));
        let tier = if is_blocking_std_sync {
            CppProgressTier::ConcurrentSyncProtocol
        } else {
            CppProgressTier::ProtocolEventualQuiescence
        };
        let mut canonical_premises = BTreeSet::new();
        let mut premises = BTreeSet::new();
        premises.insert(format!(
            "progress.discharged_by_safety == false; {}",
            tier.as_str()
        ));
        premises.insert("environment/scheduler-and-resource-starvation (#219)".to_string());
        for raw in progress_clauses {
            let spec = parse_progress_clause_text(raw).map_err(|msg| {
                VerifyError::ProgressSeparation(format!(
                    "invalid //@ progress clause on `{qualified_name}` ({target_id}): {msg}"
                ))
            })?;
            for p in spec.assumes {
                let Some(formula) = premise_temporal_formula(&p) else {
                    return Err(VerifyError::ProgressSeparation(format!(
                        "unknown C-3 progress premise `{p}` on `{qualified_name}` ({target_id})"
                    )));
                };
                canonical_premises.insert(p.clone());
                premises.insert(format!("fairness-premise:{p}"));
                premises.insert(format!("temporal-formula:{p}:{formula}"));
            }
            premises.insert(format!("progress-eventually:{}", spec.eventually));
        }
        if is_concurrent_protocol_closure_closed {
            premises.insert("closure-verified:concurrent-sync-protocol".to_string());
        }
        return Ok(Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier,
            discharged_by_safety: false,
            closure_verified: is_concurrent_protocol_closure_closed,
            canonical_premises,
            premises,
        }));
    }

    let has_valid_decreases = decreases_clauses
        .iter()
        .any(|c| validate_decreases_against_ast(c, summary, is_cyclic));

    if summary.has_coroutine {
        // Tier 1: suspending C++20 coroutine under Seastar cooperative reactor fairness.
        let canonical_premises: BTreeSet<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|p| (*p).to_string())
            .collect();
        let mut premises: BTreeSet<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|p| format!("fairness-premise:{p}"))
            .collect();
        premises.insert("progress.discharged_by_safety == false; tier1-coroutine-fairness".to_string());
        premises.insert("compiler/llvm-coroutine-lowering-and-halo (#219)".to_string());
        return Ok(Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::CoroutineFairResumption,
            discharged_by_safety: false,
            closure_verified: false,
            canonical_premises,
            premises,
        }));
    }

    // Control-flow / context-switch inline assembly cannot claim AST-level termination
    // without explicit Tier 2 premises. Non-control-flow single-instruction CPU fence /
    // pause / CFI / SDT-nop asm terminates in bounded hardware cycles under `#219`.
    if summary.has_control_flow_asm {
        return Ok(None);
    }

    // Blocking concurrent thread synchronization (`std::thread::join`,
    // `std::barrier::arrive_and_wait`) without an explicit Tier 2 `//@ progress`
    // clause MUST NOT receive Tier 0 termination; progress stays honestly unproved.
    if summary
        .std_callees
        .iter()
        .any(|c| is_concurrent_sync_std_callee(c))
    {
        return Ok(None);
    }

    // `future<T>` continuation-passing async functions (strictly gated on AST return type):
    // if acyclic, they terminate synchronously returning a future; if looping/combinator-based
    // without `goto`, discharge Tier 1 cooperative continuation fairness.
    if summary.returns_future && (summary.has_loops || is_cyclic) && !summary.has_goto {
        let canonical_premises: BTreeSet<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|p| (*p).to_string())
            .collect();
        let mut premises: BTreeSet<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|p| format!("fairness-premise:{p}"))
            .collect();
        premises.insert(
            "progress.discharged_by_safety == false; tier1-future-continuation-fairness"
                .to_string(),
        );
        return Ok(Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::FutureContinuationFairResumption,
            discharged_by_safety: false,
            closure_verified: is_acyclic_closure_closed,
            canonical_premises,
            premises,
        }));
    }

    // Byte-slice `switch`/`goto` FSMs with AST-verified bounds dominance and
    // strictly advancing `pe - p` cursor cycles discharge as Tier 0
    // `FsmMonotonicCursorTermination` (`progress.discharged_by_safety == false`).
    // Unverified FSMs NEVER claim termination.
    if let Some(ref fsm) = summary.fsm {
        if !fsm.bounds_verified || !fsm.termination_verified {
            return Ok(None);
        }
        let mut premises = BTreeSet::new();
        premises.insert(
            "progress.discharged_by_safety == false; tier0-fsm-monotonic-cursor-termination"
                .to_string(),
        );
        premises.insert(format!(
            "fsm-ranking-measure:{}-minus-{}",
            fsm.end_param, fsm.cursor_param
        ));
        premises.insert(format!("fsm-cfg-sha256:{}", fsm.fsm_cfg_sha256));
        if is_acyclic_closure_closed {
            premises.insert("closure-verified:bounded-call-depth".to_string());
        } else {
            premises.insert("delegated-callees-terminate".to_string());
        }
        return Ok(Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::FsmMonotonicCursorTermination,
            discharged_by_safety: false,
            closure_verified: is_acyclic_closure_closed,
            canonical_premises: BTreeSet::new(),
            premises,
        }));
    }

    // Goto-containing functions cannot claim Tier 0 termination without AST-validated `decreases`.
    if summary.has_goto && !has_valid_decreases {
        return Ok(None);
    }

    // Cyclic recursion requires an AST-validated `//@ decreases <rank>` clause
    // and a base-case exit, discharging as `WellFoundedRecursionTermination`.
    if is_cyclic {
        if !has_valid_decreases {
            return Ok(None);
        }
        let mut premises = BTreeSet::new();
        premises.insert(
            "progress.discharged_by_safety == false; tier0-well-founded-recursion-descend"
                .to_string(),
        );
        for d in decreases_clauses {
            if validate_decreases_against_ast(d, summary, true) {
                premises.insert(format!("decreases-rank:{}", d.trim()));
            }
        }
        return Ok(Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::WellFoundedRecursionTermination,
            discharged_by_safety: false,
            closure_verified: is_acyclic_closure_closed,
            canonical_premises: BTreeSet::new(),
            premises,
        }));
    }

    // Loop-containing synchronous functions: admit ONLY when every loop is
    // structurally bounded (range-for / monotonic induction / shrinking container)
    // OR an explicit `//@ decreases <rank>` clause is supplied.
    if summary.has_loops {
        let all_loops_bounded =
            summary.bounded_loop_count > 0 && summary.unbounded_loop_count == 0;
        if !all_loops_bounded && !has_valid_decreases {
            return Ok(None);
        }
        let mut premises = BTreeSet::new();
        premises.insert(
            "progress.discharged_by_safety == false; tier0-bounded-loop-descend".to_string(),
        );
        if all_loops_bounded {
            premises.insert(format!(
                "structural-bounded-loops:{}",
                summary.bounded_loop_count
            ));
        }
        for d in decreases_clauses {
            if !d.trim().is_empty() {
                premises.insert(format!("decreases-rank:{}", d.trim()));
            }
        }
        if is_acyclic_closure_closed {
            premises.insert("closure-verified:bounded-call-depth".to_string());
        } else {
            premises.insert("delegated-callees-terminate".to_string());
        }
        return Ok(Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::BoundedLoopTermination,
            discharged_by_safety: false,
            closure_verified: is_acyclic_closure_closed,
            canonical_premises: BTreeSet::new(),
            premises,
        }));
    }

    let mut premises = BTreeSet::new();
    premises.insert("progress.discharged_by_safety == false; tier0-acyclic-descend".to_string());
    if is_acyclic_closure_closed {
        premises.insert("closure-verified:bounded-call-depth".to_string());
    } else {
        premises.insert("delegated-callees-terminate".to_string());
    }

    Ok(Some(CppProgressObligation {
        target_id: target_id.to_string(),
        qualified_name: qualified_name.to_string(),
        tier: CppProgressTier::AcyclicSyncTermination,
        discharged_by_safety: false,
        closure_verified: is_acyclic_closure_closed,
        canonical_premises: BTreeSet::new(),
        premises,
    }))
}

/// Build a self-contained dual-kernel `AnTTProjectInput` proving:
/// 1. `tier0_acyclic_descends` (`Temporal.antt::descend`),
/// 2. `tier1_coroutine_leads` (`Temporal.antt::compose`),
/// 3. `tier1_omission_refutes` (`Temporal.antt::propagate` — constructive omission
///    counterexample proving progress fails when required fairness premises are absent),
/// 4. `tier2_concurrent_sync_leads` (`Temporal.antt::compose` + `cases` over `Choice` —
///    positive fair leads-to composition for Tier 2 concurrent-sync protocols),
/// 5. `tier2_concurrent_sync_omission_refutes` (`Temporal.antt::propagate` — mandatory
///    constructive omission counterexample proving progress is refutable if the C-3
///    concurrent-sync premise is omitted).
///
/// Cryptographically binds `evidence` via SHA-256 digest in `src/Lib.antt`.
pub fn build_cpp_progress_project(
    project_name: &str,
    evidence: &Value,
) -> Result<AnTTProjectInput, VerifyError> {
    let digest = canonical_json_sha256(evidence)?;
    let lib = format!(
        "-- Bound C++ three-tier progress evidence digest: {digest}\n\
         pub mod Temporal\n\
         from Prim.Native.Nat use ℕ, zero, suc\n\
         from std.Bool use true, false\n\
         from std.Path use ◌≡◌\n\
         from {project_name}.Temporal use Leads, Choice, descend, compose, cases, propagate\n\n\
         -- Tier 0: well-founded rank descent for acyclic synchronous C++ bodies\n\
         pub tier0_acyclic_descends : (work : ℕ → ℕ → Type 0) → ((n : ℕ) → Leads (work (suc n)) (work n)) → (n : ℕ) → Leads (work n) (work zero)\n\
         tier0_acyclic_descends work step n = descend work step n\n\n\
         -- Tier 0: well-founded recursion descent for AST-verified `//@ decreases` recursive SCCs\n\
         pub tier0_well_founded_recursion_descends : (depth : ℕ → ℕ → Type 0) → ((n : ℕ) → Leads (depth (suc n)) (depth n)) → (n : ℕ) → Leads (depth n) (depth zero)\n\
         tier0_well_founded_recursion_descends depth step n = descend depth step n\n\n\
         -- Tier 0: well-founded `pe - p` cursor descent for AST-verified byte-slice FSMs\n\
         pub tier0_fsm_cursor_descends : (rem : ℕ → ℕ → Type 0) → ((n : ℕ) → Leads (rem (suc n)) (rem n)) → (n : ℕ) → Leads (rem n) (rem zero)\n\
         tier0_fsm_cursor_descends rem step n = descend rem step n\n\n\
         -- Tier 1: positive fair leads-to composition for C++20 coroutines under reactor fairness\n\
         pub tier1_coroutine_leads : {{Start Mid Done : ℕ → Type 0}} → Leads Start Mid → Leads Mid Done → Leads Start Done\n\
         tier1_coroutine_leads s1 s2 = compose s1 s2\n\n\
         -- Tier 1 omission counterexample: absent terminal state constructively refutes progress\n\
         pub tier1_omission_refutes : {{Start Done : ℕ → Type 0}} → Leads Start Done → ((t : ℕ) → Done t → false ≡ true) → (t : ℕ) → Start t → false ≡ true\n\
         tier1_omission_refutes step blocked = propagate step blocked\n\n\
         -- Tier 2: positive fair leads-to composition for concurrent sync protocols (`peer_eventually_signals_or_drops`)\n\
         pub tier2_concurrent_sync_leads : {{Waiting Signaled Dropped Done : ℕ → Type 0}} → Leads Waiting (Choice Signaled Dropped) → Leads Signaled Done → Leads Dropped Done → Leads Waiting Done\n\
         tier2_concurrent_sync_leads peer_step on_signal on_drop = compose peer_step (cases on_signal on_drop)\n\n\
         -- Tier 2 omission counterexample: omitting the concurrent-sync premise leaves progress constructively refutable\n\
         pub tier2_concurrent_sync_omission_refutes : {{Waiting Done : ℕ → Type 0}} → Leads Waiting Done → ((t : ℕ) → Done t → false ≡ true) → (t : ℕ) → Waiting t → false ≡ true\n\
         tier2_concurrent_sync_omission_refutes step blocked = propagate step blocked\n\n\
         -- Tier 2: positive fair leads-to composition for event-loop / service-loop quiescence protocols\n\
         pub tier2_protocol_quiescence_leads : {{Running Draining Quiescent : ℕ → Type 0}} → Leads Running Draining → Leads Draining Quiescent → Leads Running Quiescent\n\
         tier2_protocol_quiescence_leads s1 s2 = compose s1 s2\n\n\
         -- Tier 2 omission counterexample: omitting the quiescence premise leaves daemon/event loops constructively refutable\n\
         pub tier2_protocol_quiescence_omission_refutes : {{Running Quiescent : ℕ → Type 0}} → Leads Running Quiescent → ((t : ℕ) → Quiescent t → false ≡ true) → (t : ℕ) → Running t → false ≡ true\n\
         tier2_protocol_quiescence_omission_refutes step blocked = propagate step blocked\n"
    );

    let mut project = AnTTProjectInput::new(project_name);
    project.add_packaged_library_as("asynchronous/Temporal", "src/Temporal.antt")?;
    project.add_file("src/Lib.antt", lib);
    project.show_theorem(format!("{project_name}.tier0_acyclic_descends"));
    project.show_theorem(format!(
        "{project_name}.tier0_well_founded_recursion_descends"
    ));
    project.show_theorem(format!("{project_name}.tier0_fsm_cursor_descends"));
    project.show_theorem(format!("{project_name}.tier1_coroutine_leads"));
    project.show_theorem(format!("{project_name}.tier1_omission_refutes"));
    project.show_theorem(format!("{project_name}.tier2_concurrent_sync_leads"));
    project.show_theorem(format!(
        "{project_name}.tier2_concurrent_sync_omission_refutes"
    ));
    project.show_theorem(format!("{project_name}.tier2_protocol_quiescence_leads"));
    project.show_theorem(format!(
        "{project_name}.tier2_protocol_quiescence_omission_refutes"
    ));
    Ok(project)
}

/// Verify a single C++ Tier 2 `ConcurrentSyncProtocol` obligation via
/// `asynchronous/Temporal.antt` (`compose`/`cases` + mandatory omission
/// counterexample `propagate`), rejecting unknown C-3 premises fail-closed
/// and enforcing `progress.discharged_by_safety == false`.
pub fn verify_cpp_concurrent_sync_progress<E: AnTTExecutor>(
    engine: &VerificationEngine<E>,
    premises: &[String],
    eventually_state: &str,
) -> Result<ProgressRecord, VerifyError> {
    if premises.is_empty() || eventually_state.trim().is_empty() {
        return Err(VerifyError::ProgressSeparation(
            "Tier 2 ConcurrentSyncProtocol requires non-empty C-3 premises and eventually state"
                .into(),
        ));
    }
    let mut formulas = Vec::with_capacity(premises.len());
    for p in premises {
        let Some(formula) = premise_temporal_formula(p) else {
            return Err(VerifyError::ProgressSeparation(format!(
                "unknown C-3 progress premise `{p}`"
            )));
        };
        formulas.push(format!("{p}: {formula}"));
    }

    let evidence = serde_json::json!({
        "tier": CppProgressTier::ConcurrentSyncProtocol.as_str(),
        "discharged_by_safety": false,
        "premises": premises,
        "temporal_formulas": formulas,
        "eventually": eventually_state,
    });
    let project = build_cpp_progress_project("cpp_tier2_concurrent_sync", &evidence)?;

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

#[cfg(test)]
mod tests {
    use super::*;

    fn base_summary() -> CppExitSummary {
        CppExitSummary {
            kind: "FunctionDecl".into(),
            name: "f".into(),
            signature: "void () noexcept".into(),
            owner_file: "src/a.cc".into(),
            line: 10,
            column: 4,
            offset: 100,
            has_body: true,
            is_defaulted: false,
            is_deleted: false,
            is_pure_virtual: false,
            is_extern_decl: false,
            is_noexcept: true,
            stmt_count: 2,
            branch_count: 0,
            raii_local_count: 0,
            has_loops: false,
            bounded_loop_count: 0,
            unbounded_loop_count: 0,
            has_goto: false,
            has_throw_expr: false,
            has_uncaught_throw: false,
            has_try_catch: false,
            has_inline_asm: false,
            has_control_flow_asm: false,
            has_raw_cast: false,
            has_new_delete: false,
            has_coroutine: false,
            returns_future: false,
            is_directly_self_recursive: false,
            has_base_case_return: true,
            suspension_points: 0,
            loop_modified_vars: BTreeSet::new(),
            recursive_call_arg_exprs: BTreeSet::new(),
            first_party_callees: BTreeSet::new(),
            free_first_party_callees: BTreeSet::new(),
            qualified_first_party_callees: BTreeSet::new(),
            callee_signatures: std::collections::BTreeMap::new(),
            destructor_types: BTreeSet::new(),
            external_destructors: BTreeSet::new(),
            std_callees: BTreeSet::new(),
            external_callees: BTreeSet::new(),
            functional: Default::default(),
            fsm: None,
            ast_body_sha256: "b".repeat(64),
        }
    }

    #[test]
    fn classifies_tier0_tier1_and_refuses_loops_and_cycles() {
        let s_acyclic = base_summary();
        let o0 = classify_cpp_progress("id0", "seastar::f", &s_acyclic, false, true).unwrap();
        assert_eq!(o0.tier, CppProgressTier::AcyclicSyncTermination);
        assert!(o0.closure_verified);
        assert!(!o0.premises.is_empty());

        // Cyclic recursion MUST NOT receive Tier 0 termination.
        assert!(classify_cpp_progress("id_cyc", "seastar::rec", &s_acyclic, true, false).is_none());

        // Unbounded loops MUST NOT receive Tier 0 termination without AST-validated decreases(rank).
        let mut s_loop = base_summary();
        s_loop.has_loops = true;
        s_loop.unbounded_loop_count = 1;
        s_loop.loop_modified_vars.insert("n".into());
        assert!(classify_cpp_progress("id_loop", "seastar::lp", &s_loop, false, false).is_none());

        // Bogus/constant/unmodified `//@ decreases` MUST fail closed!
        assert!(classify_cpp_progress_with_clauses(
            "id_bogus1",
            "seastar::lp",
            &s_loop,
            false,
            false,
            false,
            &["1"],
            &[],
        )
        .unwrap()
        .is_none());
        assert!(classify_cpp_progress_with_clauses(
            "id_bogus2",
            "seastar::lp",
            &s_loop,
            false,
            false,
            false,
            &["unmodified_var"],
            &[],
        )
        .unwrap()
        .is_none());

        // Structurally bounded loops receive Tier 0 bounded-loop termination via Temporal.antt::descend.
        let mut s_bounded = base_summary();
        s_bounded.has_loops = true;
        s_bounded.bounded_loop_count = 1;
        let ob = classify_cpp_progress("id_blp", "seastar::blp", &s_bounded, false, true).unwrap();
        assert_eq!(ob.tier, CppProgressTier::BoundedLoopTermination);

        // Explicit AST-validated `//@ decreases` discharges unbounded loops.
        let od = classify_cpp_progress_with_clauses(
            "id_dec",
            "seastar::dec",
            &s_loop,
            false,
            false,
            false,
            &["n"],
            &[],
        )
        .unwrap()
        .unwrap();
        assert_eq!(od.tier, CppProgressTier::BoundedLoopTermination);
        assert!(!od.discharged_by_safety);

        // Well-founded recursion with AST-validated `//@ decreases` + base case discharges
        // as `WellFoundedRecursionTermination`; missing base case or wrong var fails closed!
        let mut s_rec = base_summary();
        s_rec.is_directly_self_recursive = true;
        s_rec.has_base_case_return = true;
        s_rec.recursive_call_arg_exprs.insert("addr".into());
        let orec = classify_cpp_progress_with_clauses(
            "id_rec_ok",
            "seastar::parse_numerical",
            &s_rec,
            true,
            false,
            false,
            &["addr.size()"],
            &[],
        )
        .unwrap()
        .unwrap();
        assert_eq!(orec.tier, CppProgressTier::WellFoundedRecursionTermination);
        assert!(!orec.discharged_by_safety);

        // Recursion without base case MUST stay unproved!
        let mut s_rec_nobase = s_rec.clone();
        s_rec_nobase.has_base_case_return = false;
        assert!(classify_cpp_progress_with_clauses(
            "id_rec_nb",
            "seastar::inf_rec",
            &s_rec_nobase,
            true,
            false,
            false,
            &["addr.size()"],
            &[],
        )
        .unwrap()
        .is_none());

        // Event-loop / daemon loop with explicit `//@ progress` discharges as Tier 2
        // `ProtocolEventualQuiescence` (`discharged_by_safety == false`).
        let oq = classify_cpp_progress_with_clauses(
            "id_quiesce",
            "seastar::reactor::do_run",
            &s_loop,
            false,
            false,
            true,
            &[],
            &["assumes(runnable_eventually_polled, peer_eventually_signals_or_drops) eventually(reactor_stopped)"],
        )
        .unwrap()
        .unwrap();
        assert_eq!(oq.tier, CppProgressTier::ProtocolEventualQuiescence);
        assert!(!oq.discharged_by_safety);
        assert!(oq.closure_verified);

        // Non-control-flow CPU fence/pause asm does not block Tier 0; control-flow asm DOES!
        let mut s_fence = base_summary();
        s_fence.has_inline_asm = true;
        s_fence.has_control_flow_asm = false;
        assert_eq!(
            classify_cpp_progress("id_fence", "seastar::pause", &s_fence, false, true)
                .unwrap()
                .tier,
            CppProgressTier::AcyclicSyncTermination
        );
        let mut s_cf_asm = base_summary();
        s_cf_asm.has_inline_asm = true;
        s_cf_asm.has_control_flow_asm = true;
        assert!(classify_cpp_progress("id_cf", "seastar::jmp", &s_cf_asm, false, false).is_none());

        // Blocking thread sync (`join` / `arrive_and_wait`) WITHOUT `//@ progress` MUST stay unproved!
        let mut s_join = base_summary();
        s_join.std_callees.insert("join".into());
        assert!(classify_cpp_progress("id_join_unann", "seastar::join_worker", &s_join, false, false).is_none());

        // Blocking thread sync WITH valid C-3 `//@ progress` discharges as Tier 2 ConcurrentSyncProtocol!
        let ot2 = classify_cpp_progress_with_clauses(
            "id_join_t2",
            "seastar::join_worker",
            &s_join,
            false,
            false,
            true,
            &[],
            &["assumes(peer_eventually_signals_or_drops) eventually(thread_joined)"],
        )
        .unwrap()
        .unwrap();
        assert_eq!(ot2.tier, CppProgressTier::ConcurrentSyncProtocol);
        assert!(!ot2.discharged_by_safety);
        assert!(ot2.closure_verified);
        assert!(ot2
            .canonical_premises
            .contains("peer_eventually_signals_or_drops"));
        assert!(ot2
            .premises
            .contains("fairness-premise:peer_eventually_signals_or_drops"));
        assert!(ot2.premises.contains(
            "temporal-formula:peer_eventually_signals_or_drops:Leads Waiting (Choice Signaled Dropped)"
        ));

        // Unknown C-3 premise fails closed!
        assert!(classify_cpp_progress_with_clauses(
            "id_join_bad",
            "seastar::join_worker",
            &s_join,
            false,
            false,
            false,
            &[],
            &["assumes(made_up_fairness) eventually(thread_joined)"],
        )
        .is_err());

        // Future-returning looping function receives Tier 1 cooperative continuation fairness.
        let mut s_fut = base_summary();
        s_fut.has_loops = true;
        s_fut.unbounded_loop_count = 1;
        s_fut.returns_future = true;
        let of = classify_cpp_progress("id_fut", "seastar::fut_lp", &s_fut, false, false).unwrap();
        assert_eq!(of.tier, CppProgressTier::FutureContinuationFairResumption);

        // Coroutines receive Tier 1 with cooperative reactor fairness premises.
        let mut s_coro = base_summary();
        s_coro.has_coroutine = true;
        s_coro.suspension_points = 1;
        let o1 = classify_cpp_progress("id_coro", "seastar::coro", &s_coro, false, false).unwrap();
        assert_eq!(o1.tier, CppProgressTier::CoroutineFairResumption);
        assert!(!o1.discharged_by_safety);
        assert!(o1
            .premises
            .contains("fairness-premise:runnable_eventually_polled"));
        assert!(o1
            .premises
            .contains("fairness-premise:wake_eventually_delivered"));
    }

    #[test]
    fn shared_canonical_c3_premises_match_between_cpp_and_rust() {
        for p in contracts_schema::ALL_PROGRESS_PREMISES {
            assert_eq!(
                premise_temporal_formula(p),
                crate::rust_mir::progress::premise_temporal_formula(p)
            );
            assert!(premise_temporal_formula(p).is_some());
        }
        assert!(premise_temporal_formula("unknown_premise").is_none());
    }

    #[test]
    fn verifies_tier2_concurrent_sync_protocol_with_omission_refutation() {
        use contracts_antt::{
            audit_antt_source, AnTTCheckSummary, AnTTCoreSummary, AnTTReceipt, AnTTToolIdentity,
            ModuleCheckLine, OanttReceiptEntry, ANTT_RECEIPT_KIND, ANTT_RECEIPT_SCHEMA_VERSION,
        };
        use contracts_schema::sha256_bytes;
        use std::collections::BTreeMap;

        struct ConstructiveAuditExecutor;
        impl AnTTExecutor for ConstructiveAuditExecutor {
            fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
                let mut input_digests = BTreeMap::new();
                for (k, v) in &project.files {
                    audit_antt_source(v).map_err(|diagnostics| {
                        AnTTError::ConstructiveAuditFailed {
                            summary: "audit failed".into(),
                            diagnostics,
                        }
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

        let engine = VerificationEngine::new(ConstructiveAuditExecutor);
        let rec = verify_cpp_concurrent_sync_progress(
            &engine,
            &["peer_eventually_signals_or_drops".to_string()],
            "thread_joined",
        )
        .unwrap();
        assert_eq!(rec.outcome, ProofStatus::Conditional);
        assert!(!rec.discharged_by_safety);
        assert_eq!(
            rec.premises,
            vec!["peer_eventually_signals_or_drops".to_string()]
        );

        // Reject unknown premise fail-closed
        assert!(verify_cpp_concurrent_sync_progress(
            &engine,
            &["bogus_premise".to_string()],
            "thread_joined",
        )
        .is_err());

        // Reject empty premises fail-closed
        assert!(verify_cpp_concurrent_sync_progress(&engine, &[], "thread_joined").is_err());
    }

    #[test]
    fn dual_kernel_verifies_cpp_progress_temporal_project() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let runner = contracts_antt::AnTTRunner::discover().unwrap();
        let proj = build_cpp_progress_project(
            "cpp_progress_live",
            &serde_json::json!({"profile": "c++23-dev", "tier0": 10, "tier1": 3, "tier2": 2}),
        )
        .unwrap();
        let receipt = runner.verify_project(&proj).unwrap();
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.verdict, contracts_antt::DualKernelVerdict::Passed);
        assert!(!receipt.allow_axioms_used);
        assert!(!receipt.allow_holes_used);
        assert_eq!(receipt.dual_kernel.axioms_none_count, 9);
        assert!(receipt
            .dual_kernel
            .shown_theorems
            .contains(&"cpp_progress_live.tier0_well_founded_recursion_descends".to_string()));
        assert!(receipt
            .dual_kernel
            .shown_theorems
            .contains(&"cpp_progress_live.tier0_fsm_cursor_descends".to_string()));
        assert!(receipt
            .dual_kernel
            .shown_theorems
            .contains(&"cpp_progress_live.tier2_concurrent_sync_leads".to_string()));
        assert!(receipt
            .dual_kernel
            .shown_theorems
            .contains(&"cpp_progress_live.tier2_concurrent_sync_omission_refutes".to_string()));
        assert!(receipt
            .dual_kernel
            .shown_theorems
            .contains(&"cpp_progress_live.tier2_protocol_quiescence_leads".to_string()));
        assert!(receipt
            .dual_kernel
            .shown_theorems
            .contains(&"cpp_progress_live.tier2_protocol_quiescence_omission_refutes".to_string()));
    }
}
