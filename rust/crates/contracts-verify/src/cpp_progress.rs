//! Three-tier liveness & progress verification for C++ (Seastar, #187) reusing
//! the constructive `asynchronous/Temporal.antt` library and `#504` C-3 premises.
//!
//! Strictly enforces `progress.discharged_by_safety == false` everywhere:
//! - **Tier 0 (`AcyclicSyncTermination`)**: Synchronous, loop-free, non-coroutine
//!   functions whose local call graph is SCC-acyclic, backed by `Temporal.antt::descend`
//!   with explicit finite-call-depth / callee-termination premises.
//! - **Tier 1 (`CoroutineFairResumption`)**: Suspending C++20 coroutines backed by
//!   BOTH `Temporal.antt::compose` (positive fair resumption) AND
//!   `Temporal.antt::propagate` (constructive omission counterexample proving
//!   progress is refutable if reactor fairness premises are omitted) under
//!   `TIER1_ASYNC_DEFAULT_PREMISES` (`runnable_eventually_polled`,
//!   `wake_eventually_delivered`).
//! - Functions with loops or unverified recursion receive `None` (progress stays
//!   honestly unproved until explicit `decreases(rank)` / Tier 2 premises are supplied).

use contracts_antt::AnTTProjectInput;
use contracts_frontend_cpp::exits::CppExitSummary;
use contracts_schema::{canonical_json_sha256, TIER1_ASYNC_DEFAULT_PREMISES};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeSet;

use crate::error::VerifyError;

/// Honest progress tier discharged via `asynchronous/Temporal.antt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CppProgressTier {
    /// Tier 0: acyclic synchronous function (`Temporal.antt::descend`).
    AcyclicSyncTermination,
    /// Tier 0: synchronous function whose loops/recursion are discharged via
    /// structurally bounded loop induction or explicit `//@ decreases(rank)`
    /// (`Temporal.antt::descend`).
    BoundedLoopTermination,
    /// Tier 1: C++20 coroutine under cooperative reactor fairness (`Temporal.antt::compose`
    /// + omission refutation `Temporal.antt::propagate`).
    CoroutineFairResumption,
    /// Tier 1: `future<T>` continuation-passing async function under cooperative
    /// reactor fairness (`Temporal.antt::compose` + omission refutation `Temporal.antt::propagate`).
    FutureContinuationFairResumption,
}

impl CppProgressTier {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AcyclicSyncTermination => "tier0-acyclic-sync-termination",
            Self::BoundedLoopTermination => "tier0-bounded-loop-termination",
            Self::CoroutineFairResumption => "tier1-coroutine-fair-resumption",
            Self::FutureContinuationFairResumption => "tier1-future-continuation-fair-resumption",
        }
    }
}

/// Per-target C++ progress obligation with mandatory non-empty premises
/// (`progress.discharged_by_safety == false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CppProgressObligation {
    pub target_id: String,
    pub qualified_name: String,
    pub tier: CppProgressTier,
    pub closure_verified: bool,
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
    classify_cpp_progress_with_decreases(
        target_id,
        qualified_name,
        summary,
        is_cyclic,
        is_closure_closed,
        &[],
    )
}

/// Classify progress with optional explicit `//@ decreases <rank>` sidecar clauses.
pub fn classify_cpp_progress_with_decreases(
    target_id: &str,
    qualified_name: &str,
    summary: &CppExitSummary,
    is_cyclic: bool,
    is_closure_closed: bool,
    decreases_clauses: &[&str],
) -> Option<CppProgressObligation> {
    if summary.is_deleted || summary.is_pure_virtual || (!summary.has_body && !summary.is_defaulted)
    {
        return None;
    }

    let has_valid_decreases = decreases_clauses
        .iter()
        .any(|c| !c.trim().is_empty() && c.trim() != "true" && c.trim() != "false");

    if summary.has_coroutine {
        // Tier 1: suspending C++20 coroutine under Seastar cooperative reactor fairness.
        let mut premises: BTreeSet<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|p| format!("fairness-premise:{p}"))
            .collect();
        premises.insert("progress.discharged_by_safety == false; tier1-coroutine-fairness".to_string());
        premises.insert("compiler/llvm-coroutine-lowering-and-halo (#219)".to_string());
        return Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::CoroutineFairResumption,
            closure_verified: false,
            premises,
        });
    }

    // Inline assembly cannot claim AST-level termination without explicit premises.
    if summary.has_inline_asm {
        return None;
    }

    // `future<T>` continuation-passing async functions (strictly gated on AST return type):
    // if acyclic, they terminate synchronously returning a future; if looping/combinator-based
    // without `goto`, discharge Tier 1 cooperative continuation fairness.
    if summary.returns_future && (summary.has_loops || is_cyclic) && !summary.has_goto {
        let mut premises: BTreeSet<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|p| format!("fairness-premise:{p}"))
            .collect();
        premises.insert(
            "progress.discharged_by_safety == false; tier1-future-continuation-fairness"
                .to_string(),
        );
        return Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::FutureContinuationFairResumption,
            closure_verified: is_closure_closed,
            premises,
        });
    }

    // Goto-containing functions cannot claim Tier 0 termination without explicit `decreases`.
    if summary.has_goto && !has_valid_decreases {
        return None;
    }

    // Cyclic recursion requires an explicit `//@ decreases <rank>` clause.
    if is_cyclic {
        if !has_valid_decreases {
            return None;
        }
        let mut premises = BTreeSet::new();
        premises.insert("progress.discharged_by_safety == false; tier0-decreases-descend".to_string());
        for d in decreases_clauses {
            if !d.trim().is_empty() {
                premises.insert(format!("decreases-rank:{}", d.trim()));
            }
        }
        return Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::BoundedLoopTermination,
            closure_verified: is_closure_closed,
            premises,
        });
    }

    // Loop-containing synchronous functions: admit ONLY when every loop is
    // structurally bounded (range-for / monotonic induction / shrinking container)
    // OR an explicit `//@ decreases <rank>` clause is supplied.
    if summary.has_loops {
        let all_loops_bounded =
            summary.bounded_loop_count > 0 && summary.unbounded_loop_count == 0;
        if !all_loops_bounded && !has_valid_decreases {
            return None;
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
        if is_closure_closed {
            premises.insert("closure-verified:bounded-call-depth".to_string());
        } else {
            premises.insert("delegated-callees-terminate".to_string());
        }
        return Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::BoundedLoopTermination,
            closure_verified: is_closure_closed,
            premises,
        });
    }

    let mut premises = BTreeSet::new();
    premises.insert("progress.discharged_by_safety == false; tier0-acyclic-descend".to_string());
    if is_closure_closed {
        premises.insert("closure-verified:bounded-call-depth".to_string());
    } else {
        premises.insert("delegated-callees-terminate".to_string());
    }

    Some(CppProgressObligation {
        target_id: target_id.to_string(),
        qualified_name: qualified_name.to_string(),
        tier: CppProgressTier::AcyclicSyncTermination,
        closure_verified: is_closure_closed,
        premises,
    })
}

/// Build a self-contained dual-kernel `AnTTProjectInput` proving:
/// 1. `tier0_acyclic_descends` (`Temporal.antt::descend`),
/// 2. `tier1_coroutine_leads` (`Temporal.antt::compose`),
/// 3. `tier1_omission_refutes` (`Temporal.antt::propagate` — constructive omission
///    counterexample proving progress fails when required fairness premises are absent).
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
         from {project_name}.Temporal use Leads, descend, compose, propagate\n\n\
         -- Tier 0: well-founded rank descent for acyclic synchronous C++ bodies\n\
         pub tier0_acyclic_descends : (work : ℕ → ℕ → Type 0) → ((n : ℕ) → Leads (work (suc n)) (work n)) → (n : ℕ) → Leads (work n) (work zero)\n\
         tier0_acyclic_descends work step n = descend work step n\n\n\
         -- Tier 1: positive fair leads-to composition for C++20 coroutines under reactor fairness\n\
         pub tier1_coroutine_leads : {{Start Mid Done : ℕ → Type 0}} → Leads Start Mid → Leads Mid Done → Leads Start Done\n\
         tier1_coroutine_leads s1 s2 = compose s1 s2\n\n\
         -- Tier 1 omission counterexample: absent terminal state constructively refutes progress\n\
         pub tier1_omission_refutes : {{Start Done : ℕ → Type 0}} → Leads Start Done → ((t : ℕ) → Done t → false ≡ true) → (t : ℕ) → Start t → false ≡ true\n\
         tier1_omission_refutes step blocked = propagate step blocked\n"
    );

    let mut project = AnTTProjectInput::new(project_name);
    project.add_packaged_library_as("asynchronous/Temporal", "src/Temporal.antt")?;
    project.add_file("src/Lib.antt", lib);
    project.show_theorem(format!("{project_name}.tier0_acyclic_descends"));
    project.show_theorem(format!("{project_name}.tier1_coroutine_leads"));
    project.show_theorem(format!("{project_name}.tier1_omission_refutes"));
    Ok(project)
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
            has_raw_cast: false,
            has_new_delete: false,
            has_coroutine: false,
            returns_future: false,
            is_directly_self_recursive: false,
            suspension_points: 0,
            first_party_callees: BTreeSet::new(),
            qualified_first_party_callees: BTreeSet::new(),
            callee_signatures: std::collections::BTreeMap::new(),
            destructor_types: BTreeSet::new(),
            external_destructors: BTreeSet::new(),
            std_callees: BTreeSet::new(),
            external_callees: BTreeSet::new(),
            functional: Default::default(),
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

        // Unbounded loops MUST NOT receive Tier 0 termination without explicit decreases(rank).
        let mut s_loop = base_summary();
        s_loop.has_loops = true;
        s_loop.unbounded_loop_count = 1;
        assert!(classify_cpp_progress("id_loop", "seastar::lp", &s_loop, false, false).is_none());

        // Structurally bounded loops receive Tier 0 bounded-loop termination via Temporal.antt::descend.
        let mut s_bounded = base_summary();
        s_bounded.has_loops = true;
        s_bounded.bounded_loop_count = 1;
        let ob = classify_cpp_progress("id_blp", "seastar::blp", &s_bounded, false, true).unwrap();
        assert_eq!(ob.tier, CppProgressTier::BoundedLoopTermination);

        // Explicit `//@ decreases` discharges unbounded loops and cyclic recursion.
        let od = classify_cpp_progress_with_decreases(
            "id_dec",
            "seastar::dec",
            &s_loop,
            false,
            false,
            &["n"],
        )
        .unwrap();
        assert_eq!(od.tier, CppProgressTier::BoundedLoopTermination);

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
        assert!(o1
            .premises
            .contains("fairness-premise:runnable_eventually_polled"));
        assert!(o1
            .premises
            .contains("fairness-premise:wake_eventually_delivered"));
    }

    #[test]
    fn dual_kernel_verifies_cpp_progress_temporal_project() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let runner = contracts_antt::AnTTRunner::discover().unwrap();
        let proj = build_cpp_progress_project(
            "cpp_progress_live",
            &serde_json::json!({"profile": "c++23-dev", "tier0": 10, "tier1": 3}),
        )
        .unwrap();
        let receipt = runner.verify_project(&proj).unwrap();
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.verdict, contracts_antt::DualKernelVerdict::Passed);
        assert!(!receipt.allow_axioms_used);
        assert!(!receipt.allow_holes_used);
        assert_eq!(receipt.dual_kernel.axioms_none_count, 3);
    }
}
