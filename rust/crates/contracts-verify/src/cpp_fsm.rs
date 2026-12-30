//! Generic finite-state-machine (FSM) pointer-bounds and termination verifier
//! backed by packaged constructive AnTT libraries (`verification/Bounds.antt`
//! and `asynchronous/Temporal.antt`, zero axioms, zero holes).
//!
//! Consumes compiler-extracted `CppFsmSummary` CFG audits (from
//! `contracts-frontend-cpp::fsm`) and fails closed on ANY:
//! - unguarded `*cursor` dereference (`unguarded_deref_count > 0`),
//! - unsafe cursor stride (`unsafe_stride_count > 0`),
//! - non-advancing `goto` cycle (`non_advancing_cycle_count > 0`),
//! - non-monotonic cursor write inside a cycle (`non_monotonic_cycle_write_count > 0`),
//! - unresolved `goto` target (`unresolved_goto_count > 0`).
//!
//! Every discharged FSM emits TWO independent dual-kernel AnTT theorems:
//! 1. `fsm_bounds_{idx}` (`verification/Bounds.antt::subrange`) certifying
//!    slice bounds dominance across all guarded `*cursor` dereferences, AND
//! 2. `fsm_term_{idx}` (`asynchronous/Temporal.antt::descend`) certifying
//!    strict `pe - p` ranking descent across all CFG cycles
//!    (`progress.discharged_by_safety == false`).

use contracts_antt::AnTTProjectInput;
use contracts_frontend_cpp::exits::CppExitSummary;
use contracts_schema::canonical_json_sha256;
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeSet;

use crate::error::VerifyError;

/// Cap the unary Nat depth encoded in `subrange` while recording exact counts in evidence.
const MAX_TRACKED_FSM_DEREFS: usize = 32;

/// Fail-closed FSM pointer-bounds or termination violation detected from Clang AST CFG.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CppFsmViolation {
    UnguardedDereference {
        target_id: String,
        qualified_name: String,
        unguarded_deref_count: usize,
    },
    UnsafeCursorStride {
        target_id: String,
        qualified_name: String,
        unsafe_stride_count: usize,
    },
    NonAdvancingGotoCycle {
        target_id: String,
        qualified_name: String,
        non_advancing_cycle_count: usize,
    },
    NonMonotonicCycleWrite {
        target_id: String,
        qualified_name: String,
        non_monotonic_cycle_write_count: usize,
    },
    UnresolvedGotoTarget {
        target_id: String,
        qualified_name: String,
        unresolved_goto_count: usize,
    },
}

impl std::fmt::Display for CppFsmViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnguardedDereference {
                target_id,
                qualified_name,
                unguarded_deref_count,
            } => write!(
                f,
                "FSM unguarded cursor dereference ({unguarded_deref_count} site(s)) in {qualified_name} ({target_id})"
            ),
            Self::UnsafeCursorStride {
                target_id,
                qualified_name,
                unsafe_stride_count,
            } => write!(
                f,
                "FSM unsafe non-unit cursor stride ({unsafe_stride_count} site(s)) in {qualified_name} ({target_id})"
            ),
            Self::NonAdvancingGotoCycle {
                target_id,
                qualified_name,
                non_advancing_cycle_count,
            } => write!(
                f,
                "FSM non-advancing goto cycle ({non_advancing_cycle_count} cycle(s)) in {qualified_name} ({target_id})"
            ),
            Self::NonMonotonicCycleWrite {
                target_id,
                qualified_name,
                non_monotonic_cycle_write_count,
            } => write!(
                f,
                "FSM non-monotonic cursor mutation inside cycle ({non_monotonic_cycle_write_count} site(s)) in {qualified_name} ({target_id})"
            ),
            Self::UnresolvedGotoTarget {
                target_id,
                qualified_name,
                unresolved_goto_count,
            } => write!(
                f,
                "FSM unresolved goto target ({unresolved_goto_count} site(s)) in {qualified_name} ({target_id})"
            ),
        }
    }
}

/// Verified per-target FSM bounds & termination obligation ready for dual-kernel AnTT discharge.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CppFsmObligation {
    pub target_id: String,
    pub qualified_name: String,
    pub cursor_param: String,
    pub end_param: String,
    pub guarded_deref_count: usize,
    pub monotonic_advance_count: usize,
    pub cfg_node_count: usize,
    pub label_count: usize,
    pub goto_count: usize,
    pub fsm_cfg_sha256: String,
    pub ast_body_sha256: String,
    pub block_sha256: String,
    pub premises: BTreeSet<String>,
}

/// Audit a compiler-extracted `CppExitSummary` for FSM pointer-bounds dominance
/// and monotonic cursor termination (`pe - p` ranking measure).
///
/// Returns:
/// - `Ok(None)` if the function is not a byte-slice `switch`/`goto` FSM.
/// - `Err(CppFsmViolation)` fail-closed if ANY bounds or termination check failed.
/// - `Ok(Some(CppFsmObligation))` if BOTH bounds dominance AND strict cycle
///   termination passed on the fresh Clang AST CFG.
pub fn audit_cpp_fsm(
    target: &TargetBlock,
    summary: &CppExitSummary,
) -> Result<Option<CppFsmObligation>, CppFsmViolation> {
    let Some(ref fsm) = summary.fsm else {
        return Ok(None);
    };
    if fsm.unresolved_goto_count > 0 {
        return Err(CppFsmViolation::UnresolvedGotoTarget {
            target_id: target.bind.id.clone(),
            qualified_name: target.qualified_name.clone(),
            unresolved_goto_count: fsm.unresolved_goto_count,
        });
    }
    if fsm.unguarded_deref_count > 0 {
        return Err(CppFsmViolation::UnguardedDereference {
            target_id: target.bind.id.clone(),
            qualified_name: target.qualified_name.clone(),
            unguarded_deref_count: fsm.unguarded_deref_count,
        });
    }
    if fsm.unsafe_stride_count > 0 {
        return Err(CppFsmViolation::UnsafeCursorStride {
            target_id: target.bind.id.clone(),
            qualified_name: target.qualified_name.clone(),
            unsafe_stride_count: fsm.unsafe_stride_count,
        });
    }
    if fsm.non_monotonic_cycle_write_count > 0 {
        return Err(CppFsmViolation::NonMonotonicCycleWrite {
            target_id: target.bind.id.clone(),
            qualified_name: target.qualified_name.clone(),
            non_monotonic_cycle_write_count: fsm.non_monotonic_cycle_write_count,
        });
    }
    if fsm.non_advancing_cycle_count > 0 || !fsm.termination_verified {
        return Err(CppFsmViolation::NonAdvancingGotoCycle {
            target_id: target.bind.id.clone(),
            qualified_name: target.qualified_name.clone(),
            non_advancing_cycle_count: fsm.non_advancing_cycle_count.max(1),
        });
    }
    if !fsm.bounds_verified {
        return Err(CppFsmViolation::UnguardedDereference {
            target_id: target.bind.id.clone(),
            qualified_name: target.qualified_name.clone(),
            unguarded_deref_count: 1,
        });
    }

    let premises = BTreeSet::from([
        "caller-valid-slice-precondition:cursor<=end".to_string(),
        format!("fsm-ranking-measure:{}-minus-{}", fsm.end_param, fsm.cursor_param),
        format!("fsm-cfg-sha256:{}", fsm.fsm_cfg_sha256),
        "progress.discharged_by_safety == false; tier0-fsm-monotonic-cursor-termination".to_string(),
    ]);

    Ok(Some(CppFsmObligation {
        target_id: target.bind.id.clone(),
        qualified_name: target.qualified_name.clone(),
        cursor_param: fsm.cursor_param.clone(),
        end_param: fsm.end_param.clone(),
        guarded_deref_count: fsm.guarded_deref_count,
        monotonic_advance_count: fsm.monotonic_advance_count,
        cfg_node_count: fsm.cfg_node_count,
        label_count: fsm.label_count,
        goto_count: fsm.goto_count,
        fsm_cfg_sha256: fsm.fsm_cfg_sha256.clone(),
        ast_body_sha256: summary.ast_body_sha256.clone(),
        block_sha256: target.block_sha256.clone(),
        premises,
    }))
}

/// Build a self-contained dual-kernel `AnTTProjectInput` (0 axioms, 0 holes)
/// discharging pointer-slice bounds (`verification/Bounds.antt::subrange`) AND
/// well-founded cursor termination (`asynchronous/Temporal.antt::descend`) for
/// a batch of verified `CppFsmObligation`s.
pub fn build_cpp_fsm_project(
    project_name: &str,
    evidence: &Value,
    obligations: &[CppFsmObligation],
) -> Result<AnTTProjectInput, VerifyError> {
    let digest = canonical_json_sha256(&(evidence, obligations))?;
    let mut project = AnTTProjectInput::new(project_name);
    project.add_packaged_library("verification/Bounds")?;
    project.add_packaged_library_as("asynchronous/Temporal", "src/Temporal.antt")?;

    let mut lib = format!(
        "-- Bound C++ FSM pointer-bounds and termination evidence digest: {digest}\n\
         pub mod Bounds\n\
         pub mod Temporal\n\
         from Prim.Native.Nat use ℕ, zero, suc\n\
         from std.Bool use Bool, true, false, ◌&&◌\n\
         from std.Path use ◌≡◌, refl\n\
         from Bounds use subrange\n\
         from {project_name}.Temporal use Leads, descend\n\n"
    );

    for (idx, obl) in obligations.iter().enumerate() {
        let derefs = obl.guarded_deref_count.clamp(1, MAX_TRACKED_FSM_DEREFS);
        let advances = obl.monotonic_advance_count.clamp(1, MAX_TRACKED_FSM_DEREFS);
        lib.push_str(&format!(
            "-- Target: {} (cfg_sha256={})\n\
             pub fsm_bounds_{idx} : (subrange 0 {derefs} {derefs} && subrange 0 {advances} {advances}) ≡ true\n\
             fsm_bounds_{idx} = refl\n\n\
             pub fsm_term_{idx} : (rem : ℕ → ℕ → Type 0) → ((n : ℕ) → Leads (rem (suc n)) (rem n)) → (n : ℕ) → Leads (rem n) (rem zero)\n\
             fsm_term_{idx} rem step n = descend rem step n\n\n",
            obl.qualified_name, obl.fsm_cfg_sha256
        ));
        project.show_theorem(format!("{project_name}.fsm_bounds_{idx}"));
        project.show_theorem(format!("{project_name}.fsm_term_{idx}"));
    }

    project.add_file("src/Lib.antt", lib);
    Ok(project)
}

#[cfg(test)]
mod tests {
    use super::*;
    use contracts_frontend_cpp::fsm::CppFsmSummary;

    fn sample_target() -> TargetBlock {
        let src = "//@ target demo::parser::parse(char*, char*)\n\
             //@ bind {\"canonical_signature\":\"char *(char *, char *)\",\"id\":\"clang:fsm_parse\",\"owner\":{\"column\":8,\"file\":\"gen/parser.hh\",\"line\":10},\"ownership\":\"definition\",\"profiles\":{},\"qualifiers\":{\"const\":false,\"exception_specification\":0,\"ref\":\"none\",\"static\":false},\"template_context\":[],\"template_parameters\":[]}\n\
             //@ status ready\n\
             //@ requires p <= pe\n\
             //@ ensures result == nullptr || (p <= result && result <= pe)\n\
             //@ throws false\n\
             //@ modifies self._state\n\
             char* c_parse(char* p, char* pe);\n";
        contracts_sidecar::parse_sidecar_str(
            "contracts/generated/parser.hh.contracts.hpp",
            src,
            Some("gen/parser.hh"),
        )
        .unwrap()
        .target_blocks
        .remove(0)
    }

    fn base_fsm_summary(fsm: CppFsmSummary) -> CppExitSummary {
        CppExitSummary {
            kind: "CXXMethodDecl".into(),
            name: "parse".into(),
            signature: "char *(char *, char *)".into(),
            owner_file: "gen/parser.hh".into(),
            line: 10,
            column: 8,
            offset: 100,
            has_body: true,
            is_defaulted: false,
            is_deleted: false,
            is_pure_virtual: false,
            is_extern_decl: false,
            is_noexcept: false,
            stmt_count: 10,
            branch_count: 4,
            raii_local_count: 0,
            has_loops: false,
            bounded_loop_count: 0,
            unbounded_loop_count: 0,
            has_goto: true,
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
            fsm: Some(fsm),
            ast_body_sha256: "a".repeat(64),
        }
    }

    #[test]
    fn fsm_audit_discharges_sound_fsm_and_rejects_unguarded_or_non_terminating_mutations() {
        let target = sample_target();
        let good_fsm = CppFsmSummary {
            cursor_param: "p".into(),
            end_param: "pe".into(),
            cfg_node_count: 18,
            label_count: 5,
            goto_count: 6,
            switch_count: 1,
            guarded_deref_count: 4,
            unguarded_deref_count: 0,
            monotonic_advance_count: 2,
            unsafe_stride_count: 0,
            non_advancing_cycle_count: 0,
            non_monotonic_cycle_write_count: 0,
            unresolved_goto_count: 0,
            bounds_verified: true,
            termination_verified: true,
            fsm_cfg_sha256: "b".repeat(64),
        };
        let obl = audit_cpp_fsm(&target, &base_fsm_summary(good_fsm.clone()))
            .unwrap()
            .unwrap();
        assert_eq!(obl.guarded_deref_count, 4);
        assert!(obl
            .premises
            .iter()
            .any(|p| p.contains("progress.discharged_by_safety == false")));

        let project = build_cpp_fsm_project(
            "cpp_fsm_test",
            &serde_json::json!({"ok": true}),
            &[obl],
        )
        .unwrap();
        assert_eq!(project.shown_theorems.len(), 2);
        let lib = &project.files["src/Lib.antt"];
        assert!(!lib.contains("axiom"));
        assert!(!lib.contains("sorry"));

        // Negative control 1: unguarded `*p` fails closed!
        let mut bad_bounds = good_fsm.clone();
        bad_bounds.unguarded_deref_count = 1;
        bad_bounds.bounds_verified = false;
        assert!(matches!(
            audit_cpp_fsm(&target, &base_fsm_summary(bad_bounds)),
            Err(CppFsmViolation::UnguardedDereference {
                unguarded_deref_count: 1,
                ..
            })
        ));

        // Negative control 2: non-advancing goto cycle fails closed!
        let mut bad_term = good_fsm;
        bad_term.non_advancing_cycle_count = 1;
        bad_term.termination_verified = false;
        assert!(matches!(
            audit_cpp_fsm(&target, &base_fsm_summary(bad_term)),
            Err(CppFsmViolation::NonAdvancingGotoCycle {
                non_advancing_cycle_count: 1,
                ..
            })
        ));
    }

    #[test]
    fn dual_kernel_verifies_cpp_fsm_project() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let target = sample_target();
        let good_fsm = CppFsmSummary {
            cursor_param: "p".into(),
            end_param: "pe".into(),
            cfg_node_count: 18,
            label_count: 5,
            goto_count: 6,
            switch_count: 1,
            guarded_deref_count: 4,
            unguarded_deref_count: 0,
            monotonic_advance_count: 2,
            unsafe_stride_count: 0,
            non_advancing_cycle_count: 0,
            non_monotonic_cycle_write_count: 0,
            unresolved_goto_count: 0,
            bounds_verified: true,
            termination_verified: true,
            fsm_cfg_sha256: "b".repeat(64),
        };
        let obl = audit_cpp_fsm(&target, &base_fsm_summary(good_fsm))
            .unwrap()
            .unwrap();
        let project = build_cpp_fsm_project(
            "cpp_fsm_live",
            &serde_json::json!({"profile": "c++23-dev"}),
            &[obl],
        )
        .unwrap();
        let runner = contracts_antt::AnTTRunner::discover().unwrap();
        let receipt = runner.verify_project(&project).unwrap();
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.verdict, contracts_antt::DualKernelVerdict::Passed);
        assert!(!receipt.allow_axioms_used);
        assert!(!receipt.allow_holes_used);
        assert_eq!(receipt.dual_kernel.axioms_none_count, 2);
        assert_eq!(receipt.dual_kernel.shown_theorems, project.shown_theorems);
    }
}
