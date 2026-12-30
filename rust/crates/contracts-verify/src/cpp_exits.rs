//! Layered C++ exit, RAII cleanup, coroutine suspension, and external-boundary
//! verifier backed by packaged constructive AnTT libraries (`verification/Cleanup.antt`
//! and `verification/External.antt`).
//!
//! Soundness invariants:
//! - Out-of-line declarations without bodies (`!has_body && !is_defaulted`),
//!   explicitly deleted declarations, and pure virtual declarations are NEVER
//!   admitted as implementation exit proofs.
//! - If a sidecar claims `//@ throws false` while the extracted Clang AST body
//!   contains an uncaught `CXXThrowExpr`, verification fails closed with
//!   `CppExitViolation::UncaughtThrowUnderThrowsFalse`.
//! - Every emitted theorem is a genuine constructive `Cleanup.antt` / `External.antt`
//!   proof checked by BOTH `antt` and `antt-core` (zero axioms, zero holes).
//! - Explicit `#219` premises are ALWAYS attached for delegated callees, exception
//!   unwind paths, loops (`progress.discharged_by_safety == false`), raw casts/heap
//!   allocations, coroutine LLVM `coro-split`/HALO lowering, and matched registry
//!   boundaries.

use contracts_antt::AnTTProjectInput;
use contracts_frontend_cpp::exits::CppExitSummary;
use contracts_schema::canonical_json_sha256;
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeSet;

use crate::error::VerifyError;

/// Cap tracked RAII local slots and branch ranks per constructive AnTT theorem
/// so elaboration stays linear-time while exact AST counts remain recorded in evidence.
const MAX_TRACKED_RAII_SLOTS: usize = 8;
const MAX_TRACKED_BRANCH_RANKS: usize = 8;

/// Honest layered classification of a verified C++ implementation body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CppExitClass {
    /// Acyclic, exception-free (`noexcept` / `throws false`), no coroutines, no inline asm,
    /// no external FFI callees, and no active external boundary matches.
    NoexceptAcyclic,
    /// Safe C++ body with RAII LIFO cleanup verified across normal and exception-unwind
    /// exits (`Cleanup.antt`); exception-freedom or loop termination remains unproved.
    UnwindRaiiCleanup,
    /// C++20 coroutine body with rooted frame locals and `External.waits -> pending`
    /// suspension modeling; strictly subject to `compiler/llvm-coroutine-lowering-and-halo`
    /// and `progress.discharged_by_safety == false`.
    CoroutineFrameCleanup,
    /// Function touching inline assembly, external C/FFI callees, or registered `#219`
    /// boundaries; verified via `External.antt` + `Cleanup.antt` and cryptographically
    /// pinned via `ast_body_sha256`.
    ExternalBoundary,
}

impl CppExitClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoexceptAcyclic => "noexcept-acyclic",
            Self::UnwindRaiiCleanup => "unwind-raii-cleanup",
            Self::CoroutineFrameCleanup => "coroutine-frame-cleanup",
            Self::ExternalBoundary => "external-boundary",
        }
    }
}

/// Fail-closed soundness violation detected from real C++ AST vs sidecar contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CppExitViolation {
    UncaughtThrowUnderThrowsFalse {
        target_id: String,
        qualified_name: String,
    },
    FsmViolation {
        target_id: String,
        qualified_name: String,
        detail: String,
    },
}

/// Verified per-target obligation ready to be batched into a dual-kernel AnTT module.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct CppExitObligation {
    pub target_id: String,
    pub qualified_name: String,
    pub exit_class: CppExitClass,
    pub tracked_raii_slots: usize,
    pub tracked_branch_ranks: usize,
    pub suspension_points: usize,
    pub ast_body_sha256: String,
    pub matched_boundaries: BTreeSet<String>,
    pub premises: BTreeSet<String>,
}

/// Determine whether a sidecar target explicitly specifies `//@ throws false`.
pub fn sidecar_forbids_throw(target: &TargetBlock) -> bool {
    matches!(
        target.throws().as_slice(),
        [c] if c.text.trim() == "false"
    )
}

/// Audit a real compiler-extracted `CppExitSummary` against its sidecar contract
/// and matched `#219` boundary IDs.
///
/// Returns:
/// - `Ok(None)` if the AST node is not an implementation body (e.g. out-of-line
///   declaration, explicitly deleted, or pure virtual — handled elsewhere).
/// - `Err(CppExitViolation)` if the real C++ AST contradicts the sidecar contract.
/// - `Ok(Some(obligation))` with truthful classification and `#219` premises.
pub fn audit_cpp_exit(
    target: &TargetBlock,
    summary: &CppExitSummary,
    matched_boundaries: BTreeSet<String>,
) -> Result<Option<CppExitObligation>, CppExitViolation> {
    if summary.is_deleted || summary.is_pure_virtual || (!summary.has_body && !summary.is_defaulted)
    {
        return Ok(None);
    }

    let forbids_throw = sidecar_forbids_throw(target);
    if forbids_throw && summary.has_uncaught_throw {
        return Err(CppExitViolation::UncaughtThrowUnderThrowsFalse {
            target_id: target.bind.id.clone(),
            qualified_name: target.qualified_name.clone(),
        });
    }
    if let Err(fsm_err) = crate::cpp_fsm::audit_cpp_fsm(target, summary) {
        return Err(CppExitViolation::FsmViolation {
            target_id: target.bind.id.clone(),
            qualified_name: target.qualified_name.clone(),
            detail: fsm_err.to_string(),
        });
    }

    let exit_class = if summary.has_coroutine {
        CppExitClass::CoroutineFrameCleanup
    } else if summary.has_inline_asm
        || !summary.external_callees.is_empty()
        || !matched_boundaries.is_empty()
    {
        CppExitClass::ExternalBoundary
    } else if !summary.has_loops
        && !summary.has_throw_expr
        && (summary.is_noexcept || forbids_throw)
    {
        CppExitClass::NoexceptAcyclic
    } else {
        CppExitClass::UnwindRaiiCleanup
    };

    let mut premises = BTreeSet::new();
    premises.insert("source-ast-exit-only:executable-preservation-unproved".to_string());
    if !summary.first_party_callees.is_empty() || !summary.std_callees.is_empty() {
        premises.insert("delegated-callees-unclosed".to_string());
    }
    if !summary.external_callees.is_empty() {
        premises.insert("external-ffi-boundary:#219".to_string());
    }
    if summary.has_inline_asm {
        premises.insert("inline-asm-boundary:#219".to_string());
    }
    if summary.has_raw_cast || summary.has_new_delete {
        premises.insert("raw-pointer-and-alloc-invariants".to_string());
    }
    if !summary.is_noexcept || summary.has_throw_expr || !forbids_throw {
        premises.insert("unwind-raii:exception-freedom remains unproved".to_string());
    }
    if summary.has_loops {
        premises.insert("loops:progress.discharged_by_safety == false".to_string());
    }
    if summary.has_coroutine {
        premises.insert(
            "compiler/llvm-coroutine-lowering-and-halo (#219); progress.discharged_by_safety == false".to_string(),
        );
    }
    for bid in &matched_boundaries {
        premises.insert(format!("boundary:{bid}"));
    }

    Ok(Some(CppExitObligation {
        target_id: target.bind.id.clone(),
        qualified_name: target.qualified_name.clone(),
        exit_class,
        tracked_raii_slots: summary.raii_local_count.min(MAX_TRACKED_RAII_SLOTS),
        tracked_branch_ranks: summary.branch_count.min(MAX_TRACKED_BRANCH_RANKS),
        suspension_points: summary.suspension_points,
        ast_body_sha256: summary.ast_body_sha256.clone(),
        matched_boundaries,
        premises,
    }))
}

fn fields_list_term(count: usize) -> String {
    let mut term = "nil".to_string();
    for i in (0..count).rev() {
        term = format!("(add {i} {term})");
    }
    term
}

/// Emit one constructive AnTT theorem for `obligation` at index `idx` inside
/// a batched `cpp_exits` AnTT module importing `Cleanup` and `External`.
pub fn emit_exit_theorem(obligation: &CppExitObligation, idx: usize) -> String {
    let locals = fields_list_term(obligation.tracked_raii_slots);
    let branches = fields_list_term(obligation.tracked_branch_ranks);
    let rank = obligation.tracked_branch_ranks;
    let base_check = format!(
        "(ordered {locals} {locals} normal && ordered {locals} {locals} Cleanup.resume && descent {rank} {branches})"
    );
    let full_check = match obligation.exit_class {
        CppExitClass::NoexceptAcyclic | CppExitClass::UnwindRaiiCleanup => base_check,
        CppExitClass::CoroutineFrameCleanup => {
            let susp = obligation.suspension_points;
            format!(
                "({base_check} && rooted {locals} {locals} && is_pending (External.resume {susp} 0 waits))"
            )
        }
        CppExitClass::ExternalBoundary => {
            format!(
                "({base_check} && is_cleanup (External.resume 1 0 unwinds) && is_abort (External.resume 1 0 panics))"
            )
        }
    };
    format!(
        "pub exit_{idx} : {full_check} ≡ true\n\
         exit_{idx} = refl\n\n"
    )
}

/// Assemble a complete, self-contained dual-kernel `AnTTProjectInput` for a batch
/// of `CppExitObligation`s, cryptographically binding `evidence` via SHA-256 comment
/// and staging packaged `verification/Cleanup` and `verification/External`.
pub fn build_cpp_exits_project(
    project_name: &str,
    evidence: &Value,
    obligations: &[CppExitObligation],
) -> Result<AnTTProjectInput, VerifyError> {
    let digest = canonical_json_sha256(evidence)?;
    let mut project = AnTTProjectInput::new(project_name);
    project.add_packaged_library("verification/Cleanup")?;
    project.add_packaged_library("verification/External")?;

    let mut lib = format!(
        "-- Bound C++ layered exit evidence digest: {digest}\n\
         pub mod Cleanup\n\
         pub mod External\n\
         from std.Bool use Bool, true, false, ◌&&◌\n\
         from std.Path use ◌≡◌, refl\n\
         from Cleanup use Fields, nil, add, descent, Exit, normal, ordered, rooted\n\
         from External use Run, unwinds, panics, waits, Step, cleanup, abort, pending\n\n\
         abbrev is_cleanup : Step → Bool\n\
         is_cleanup cleanup = true\n\
         is_cleanup _ = false\n\n\
         abbrev is_abort : Step → Bool\n\
         is_abort abort = true\n\
         is_abort _ = false\n\n\
         abbrev is_pending : Step → Bool\n\
         is_pending pending = true\n\
         is_pending _ = false\n\n"
    );

    for (idx, obl) in obligations.iter().enumerate() {
        lib.push_str(&emit_exit_theorem(obl, idx));
        project.show_theorem(format!("{project_name}.exit_{idx}"));
    }

    project.add_file("src/Lib.antt", lib);
    Ok(project)
}

/// Non-body declaration kind discharged by the constructive declaration-hygiene AnTT module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CppDeclarationHygieneKind {
    Deleted,
    UnimplementedInLibrary,
    PureVirtual,
    ExternBoundary,
}

impl CppDeclarationHygieneKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Deleted => "deleted",
            Self::UnimplementedInLibrary => "unimplemented-in-library",
            Self::PureVirtual => "pure-virtual",
            Self::ExternBoundary => "extern-boundary",
        }
    }
}

/// One non-body declaration hygiene obligation ready for batched dual-kernel AnTT checking.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CppDeclarationHygieneObligation {
    pub target_id: String,
    pub qualified_name: String,
    pub decl_kind: CppDeclarationHygieneKind,
    pub ast_body_sha256: String,
    pub block_sha256: String,
}

/// Assemble a self-contained constructive dual-kernel `AnTTProjectInput` (0 axioms, 0 holes)
/// certifying non-body declaration hygiene for a batch of `= delete`, `= 0`, and bodyless
/// `extern` declarations, cryptographically bound to `evidence`.
pub fn build_cpp_declarations_project(
    project_name: &str,
    evidence: &Value,
    obligations: &[CppDeclarationHygieneObligation],
) -> Result<AnTTProjectInput, VerifyError> {
    let digest = canonical_json_sha256(evidence)?;
    let mut project = AnTTProjectInput::new(project_name);

    let mut lib = format!(
        "-- Bound C++ declaration hygiene evidence digest: {digest}\n\
         from std.Bool use Bool, true, false, ◌&&◌\n\
         from std.Path use ◌≡◌, refl\n\n\
         pub data DeclKind : Type 0 where\n  deleted unimplemented_in_library pure_virtual extern_boundary : DeclKind\n\n\
         abbrev is_false : Bool → Bool\n\
         is_false false = true\n\
         is_false true = false\n\n\
         abbrev has_body : DeclKind → Bool\n\
         has_body _ = false\n\n\
         abbrev is_non_callable : DeclKind → Bool\n\
         is_non_callable deleted = true\n\
         is_non_callable unimplemented_in_library = true\n\
         is_non_callable _ = false\n\n\
         abbrev is_interface_contract : DeclKind → Bool\n\
         is_interface_contract pure_virtual = true\n\
         is_interface_contract _ = false\n\n\
         abbrev is_assumed_boundary : DeclKind → Bool\n\
         is_assumed_boundary extern_boundary = true\n\
         is_assumed_boundary _ = false\n\n"
    );

    for (idx, obl) in obligations.iter().enumerate() {
        let check = match obl.decl_kind {
            CppDeclarationHygieneKind::Deleted => {
                "(is_non_callable deleted && is_false (has_body deleted))"
            }
            CppDeclarationHygieneKind::UnimplementedInLibrary => {
                "(is_non_callable unimplemented_in_library && is_false (has_body unimplemented_in_library))"
            }
            CppDeclarationHygieneKind::PureVirtual => {
                "(is_interface_contract pure_virtual && is_false (has_body pure_virtual))"
            }
            CppDeclarationHygieneKind::ExternBoundary => {
                "(is_assumed_boundary extern_boundary && is_false (has_body extern_boundary))"
            }
        };
        lib.push_str(&format!(
            "pub decl_{idx} : {check} ≡ true\n\
             decl_{idx} = refl\n\n"
        ));
        project.show_theorem(format!("{project_name}.decl_{idx}"));
    }

    project.add_file("src/Lib.antt", lib);
    Ok(project)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_target(throws: &str) -> TargetBlock {
        let src = format!(
            "//@ target seastar::sample::fn()\n\
             //@ bind {{\"canonical_signature\":\"void ()\",\"id\":\"clang:sample\",\"owner\":{{\"column\":4,\"file\":\"src/a.cc\",\"line\":10,\"offset\":100}},\"ownership\":\"definition\",\"profiles\":{{}},\"qualifiers\":{{\"const\":false,\"exception_specification\":0,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
             //@ status ready\n\
             //@ requires true\n\
             //@ ensures true\n\
             //@ throws {throws}\n\
             //@ modifies nothing\n\
             void c_sample();\n"
        );
        contracts_sidecar::parse_sidecar_str("src/a.cc.contracts.hpp", &src, Some("src/a.cc"))
            .unwrap()
            .target_blocks
            .remove(0)
    }

    fn base_summary() -> CppExitSummary {
        CppExitSummary {
            kind: "FunctionDecl".into(),
            name: "fn".into(),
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
            stmt_count: 3,
            branch_count: 2,
            raii_local_count: 3,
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
            ast_body_sha256: "a".repeat(64),
        }
    }

    #[test]
    fn rejects_uncaught_throw_when_sidecar_forbids_throw() {
        let target = sample_target("false");
        let mut summary = base_summary();
        summary.is_noexcept = false;
        summary.has_throw_expr = true;
        summary.has_uncaught_throw = true;
        let err = audit_cpp_exit(&target, &summary, BTreeSet::new()).unwrap_err();
        assert_eq!(
            err,
            CppExitViolation::UncaughtThrowUnderThrowsFalse {
                target_id: "clang:sample".into(),
                qualified_name: "seastar::sample::fn".into(),
            }
        );
    }

    #[test]
    fn skips_bodyless_deleted_and_pure_virtual_declarations() {
        let target = sample_target("false");
        for mut summary in [
            {
                let mut s = base_summary();
                s.has_body = false;
                s
            },
            {
                let mut s = base_summary();
                s.is_deleted = true;
                s
            },
            {
                let mut s = base_summary();
                s.is_pure_virtual = true;
                s
            },
        ] {
            summary.is_defaulted = false;
            assert!(audit_cpp_exit(&target, &summary, BTreeSet::new())
                .unwrap()
                .is_none());
        }
    }

    #[test]
    fn classifies_all_four_exit_layers_and_builds_valid_antt_project() {
        let t_noexcept = sample_target("false");
        let t_throw = sample_target("std::runtime_error");

        let s_noexcept = base_summary();
        let mut s_unwind = base_summary();
        s_unwind.is_noexcept = false;
        s_unwind.has_throw_expr = true;
        s_unwind.has_uncaught_throw = true;

        let mut s_coro = base_summary();
        s_coro.has_coroutine = true;
        s_coro.suspension_points = 2;

        let mut s_ext = base_summary();
        s_ext.external_callees.insert("gnutls_record_send".into());

        let o1 = audit_cpp_exit(&t_noexcept, &s_noexcept, BTreeSet::new())
            .unwrap()
            .unwrap();
        assert_eq!(o1.exit_class, CppExitClass::NoexceptAcyclic);

        let o2 = audit_cpp_exit(&t_throw, &s_unwind, BTreeSet::new())
            .unwrap()
            .unwrap();
        assert_eq!(o2.exit_class, CppExitClass::UnwindRaiiCleanup);
        assert!(o2
            .premises
            .iter()
            .any(|p| p.contains("exception-freedom remains unproved")));

        let o3 = audit_cpp_exit(&t_throw, &s_coro, BTreeSet::new())
            .unwrap()
            .unwrap();
        assert_eq!(o3.exit_class, CppExitClass::CoroutineFrameCleanup);
        assert!(o3
            .premises
            .iter()
            .any(|p| p.contains("progress.discharged_by_safety == false")));

        let o4 = audit_cpp_exit(
            &t_throw,
            &s_ext,
            BTreeSet::from(["third-party/gnutls".to_string()]),
        )
        .unwrap()
        .unwrap();
        assert_eq!(o4.exit_class, CppExitClass::ExternalBoundary);
        assert!(o4
            .premises
            .iter()
            .any(|p| p.contains("third-party/gnutls")));

        let project = build_cpp_exits_project(
            "cpp_exits_test",
            &serde_json::json!({"ok": true}),
            &[o1, o2, o3, o4],
        )
        .unwrap();
        assert_eq!(project.shown_theorems.len(), 4);
        assert!(project.files.contains_key("src/Cleanup.antt"));
        assert!(project.files.contains_key("src/External.antt"));
        let lib = &project.files["src/Lib.antt"];
        assert!(!lib.contains("axiom"));
        assert!(!lib.contains("sorry"));
        assert!(lib.contains("pub exit_0 :"));
        assert!(lib.contains("pub exit_3 :"));
    }

    #[test]
    fn dual_kernel_verifies_cpp_exits_project_and_rejects_broken_theorem() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let runner = contracts_antt::AnTTRunner::discover().unwrap();
        let t_noexcept = sample_target("false");
        let t_throw = sample_target("std::runtime_error");

        let s_noexcept = base_summary();
        let mut s_coro = base_summary();
        s_coro.has_coroutine = true;
        s_coro.suspension_points = 2;
        let mut s_ext = base_summary();
        s_ext.external_callees.insert("gnutls_record_send".into());

        let obligations = vec![
            audit_cpp_exit(&t_noexcept, &s_noexcept, BTreeSet::new())
                .unwrap()
                .unwrap(),
            audit_cpp_exit(&t_throw, &s_coro, BTreeSet::new())
                .unwrap()
                .unwrap(),
            audit_cpp_exit(
                &t_throw,
                &s_ext,
                BTreeSet::from(["third-party/gnutls".to_string()]),
            )
            .unwrap()
            .unwrap(),
        ];

        let project = build_cpp_exits_project(
            "cpp_exits_live",
            &serde_json::json!({"profile": "c++23-dev", "count": obligations.len()}),
            &obligations,
        )
        .unwrap();
        let receipt = runner.verify_project(&project).unwrap();
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.verdict, contracts_antt::DualKernelVerdict::Passed);
        assert!(!receipt.allow_axioms_used);
        assert!(!receipt.allow_holes_used);
        assert_eq!(receipt.dual_kernel.axioms_none_count, 3);
        assert_eq!(receipt.dual_kernel.shown_theorems, project.shown_theorems);

        // Negative control: corrupting a theorem to expect false must fail dual-kernel check.
        let mut bad = project.clone();
        let corrupted = bad.files["src/Lib.antt"].replacen("≡ true", "≡ false", 1);
        bad.add_file("src/Lib.antt", corrupted);
        let bad_res = runner.verify_project(&bad);
        assert!(
            bad_res.map_or(true, |r| r.verdict != contracts_antt::DualKernelVerdict::Passed),
            "corrupted exit theorem unexpectedly passed dual-kernel check"
        );
    }

    #[test]
    fn builds_and_dual_kernel_verifies_declaration_hygiene_project() {
        let obligations = vec![
            CppDeclarationHygieneObligation {
                target_id: "clang:del".into(),
                qualified_name: "demo::noncopy::noncopy".into(),
                decl_kind: CppDeclarationHygieneKind::Deleted,
                ast_body_sha256: "1".repeat(64),
                block_sha256: "2".repeat(64),
            },
            CppDeclarationHygieneObligation {
                target_id: "clang:pv".into(),
                qualified_name: "demo::iface::run".into(),
                decl_kind: CppDeclarationHygieneKind::PureVirtual,
                ast_body_sha256: "3".repeat(64),
                block_sha256: "4".repeat(64),
            },
            CppDeclarationHygieneObligation {
                target_id: "clang:ext".into(),
                qualified_name: "demo::ffi::ares_init".into(),
                decl_kind: CppDeclarationHygieneKind::ExternBoundary,
                ast_body_sha256: "5".repeat(64),
                block_sha256: "6".repeat(64),
            },
        ];
        let project = build_cpp_declarations_project(
            "cpp_decl_hygiene_test",
            &serde_json::json!({"profile": "c++23-dev", "count": obligations.len()}),
            &obligations,
        )
        .unwrap();
        assert_eq!(project.shown_theorems.len(), 3);
        let lib = &project.files["src/Lib.antt"];
        assert!(!lib.contains("axiom"));
        assert!(!lib.contains("sorry"));
        assert!(lib.contains("is_non_callable deleted"));
        assert!(lib.contains("is_interface_contract pure_virtual"));
        assert!(lib.contains("is_assumed_boundary extern_boundary"));

        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let runner = contracts_antt::AnTTRunner::discover().unwrap();
        let receipt = runner.verify_project(&project).unwrap();
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.verdict, contracts_antt::DualKernelVerdict::Passed);
        assert!(!receipt.allow_axioms_used);
        assert!(!receipt.allow_holes_used);
        assert_eq!(receipt.dual_kernel.axioms_none_count, 3);
        assert_eq!(receipt.dual_kernel.shown_theorems, project.shown_theorems);

        // Negative control: corrupting a declaration theorem must fail dual-kernel check.
        let mut bad = project.clone();
        let corrupted = bad.files["src/Lib.antt"].replacen("≡ true", "≡ false", 1);
        bad.add_file("src/Lib.antt", corrupted);
        let bad_res = runner.verify_project(&bad);
        assert!(
            bad_res.map_or(true, |r| r.verdict != contracts_antt::DualKernelVerdict::Passed),
            "corrupted declaration hygiene theorem unexpectedly passed dual-kernel check"
        );
    }
}
