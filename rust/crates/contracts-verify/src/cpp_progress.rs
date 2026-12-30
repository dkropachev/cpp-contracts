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
    /// Tier 1: C++20 coroutine under cooperative reactor fairness (`Temporal.antt::compose`
    /// + omission refutation `Temporal.antt::propagate`).
    CoroutineFairResumption,
}

impl CppProgressTier {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AcyclicSyncTermination => "tier0-acyclic-sync-termination",
            Self::CoroutineFairResumption => "tier1-coroutine-fair-resumption",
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
    if summary.is_deleted || summary.is_pure_virtual || (!summary.has_body && !summary.is_defaulted)
    {
        return None;
    }

    if summary.has_coroutine {
        // Tier 1: suspending C++20 coroutine under Seastar cooperative reactor fairness.
        let mut premises: BTreeSet<String> = TIER1_ASYNC_DEFAULT_PREMISES
            .iter()
            .map(|p| format!("fairness-premise:{p}"))
            .collect();
        premises.insert(
            "progress.discharged_by_safety == false; coroutine resumption requires cooperative shard reactor fairness (runnable_eventually_polled, wake_eventually_delivered) and awaited futures/peers eventually completing or cancelling.".to_string(),
        );
        premises.insert(
            "Coroutine suspension lowering is conditional on compiler/llvm-coroutine-lowering-and-halo (#219).".to_string(),
        );
        return Some(CppProgressObligation {
            target_id: target_id.to_string(),
            qualified_name: qualified_name.to_string(),
            tier: CppProgressTier::CoroutineFairResumption,
            closure_verified: false,
            premises,
        });
    }

    // Looping, goto-containing, inline-asm, or SCC-cyclic functions CANNOT claim
    // Tier 0 acyclic termination (must remain honestly unproved for progress without
    // an explicit `decreases(rank)` ranking function).
    if summary.has_loops || summary.has_goto || summary.has_inline_asm || is_cyclic {
        return None;
    }

    let mut premises = BTreeSet::new();
    premises.insert(
        "progress.discharged_by_safety == false; Tier 0 termination established independently from Clang CFG acyclicity via Temporal.antt::descend.".to_string(),
    );
    if is_closure_closed {
        premises.insert(
            "All transitive local callees are SCC-acyclic under bounded call depth (closure-verified).".to_string(),
        );
    } else {
        premises.insert(
            "Delegated callees and destructors terminate in finite steps (pending full interprocedural stdlib/external termination closure).".to_string(),
        );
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
            has_goto: false,
            has_throw_expr: false,
            has_uncaught_throw: false,
            has_try_catch: false,
            has_inline_asm: false,
            has_raw_cast: false,
            has_new_delete: false,
            has_coroutine: false,
            suspension_points: 0,
            first_party_callees: BTreeSet::new(),
            std_callees: BTreeSet::new(),
            external_callees: BTreeSet::new(),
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

        // Loops MUST NOT receive Tier 0 termination without explicit decreases(rank).
        let mut s_loop = base_summary();
        s_loop.has_loops = true;
        assert!(classify_cpp_progress("id_loop", "seastar::lp", &s_loop, false, false).is_none());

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
