//! Phase 2 comprehensive positive & adversarial negative tests for `contracts-verify`:
//! - Real C++ fixtures (`tests/fixtures/{verification,lifetime,asynchronous,preservation,core_suite}/`)
//! - Real Rust fixtures (`tests/fixtures/{exits,waker,rust_workspace}/`)
//! - Shared scalar dual-traversal (`Scalar.antt` + Rattle `.rt`), freshness checks, counterexamples
//! - Finite BFS invariant + fair Büchi/lasso leads-to + omission-cycle witnesses + non-promotion guard
//! - All 4 `rust_mir` modules (`scalar`, `ownership`, `async_mir`, `concurrency`)
//! - All 3 `cpp_engines` modules (`lifetime`, `asynchronous`, `preservation`)
//! - Declarative 7-area `CORE_SEASTAR_AREAS` suites, Cargo Rust workspace suites, 6-axis invalidation
//! - Real source contract & body mutation killing (`MutationSuite::run_source_units`)
//! - Constructive AnTT audit (zero axioms, zero holes).

use contracts_antt::{
    audit_antt_source, AnTTCheckSummary, AnTTCoreSummary, AnTTError, AnTTProjectInput, AnTTReceipt,
    AnTTToolIdentity, DualKernelVerdict, ModuleCheckLine, OanttReceiptEntry, ANTT_RECEIPT_KIND,
    ANTT_RECEIPT_SCHEMA_VERSION,
};
use contracts_frontend_cpp::cpp191::adapt_ir_body_to_shared;
use contracts_frontend_cpp::ir::{extract_scalar_ir_from_file, IrFunction, MachineValue};
use contracts_frontend_rust::{
    ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, SharedContract, SharedExpr,
    SharedLanguage, SharedParameter, SharedType, SharedVerificationUnit, SourceLocation,
    SourceSpan, SHARED_IR_SCHEMA_VERSION, SHARED_IR_SEMANTICS,
};
use contracts_schema::{sha256_bytes, AnnotationStatus, ProgressRecord, ProofStatus};
use contracts_sidecar::parse_sidecar_str;
use contracts_verify::cpp_engines::{
    analyze_cpp_lifetime, assess_async_entry, build_preservation_summary,
    capture_and_inspect_clang_ast, check_cpp_ir_lifetime_execution, construct_coverage_matrix,
    emit_lifetime_antt_project, emit_loop_antt_project, emit_preservation_target,
    inspect_async_sidecar, lower_cpp_coroutine_frame, propagate_async_dependencies,
    AsyncDependencyNode, AsyncTraceSupplement, AwaitPhase, CppCoroutineAwait,
    CppCoroutineFramePlan, LifetimeEvent, LifetimeViolationKind, PreservationDomain, ShardModel,
    ShardViolationKind, StorageKind, TraceObservation,
};
use contracts_verify::rust_mir::{
    audit_unsafe_boundaries, check_atomic_orderings, check_boolean_poll_progress,
    check_callback_dispatch, check_cleanup_drop_glue, check_collection_bounds,
    check_coroutine_frame, check_exit_paths, check_external_call_discharge, check_loans,
    check_lock_ordering, check_nested_future_progress, check_origins, check_refinement_obligations,
    check_specialization_binding, check_stream_slot_interference, check_structured_value,
    check_waker_paths, lower_and_check_rust_scalar, AtomicOpSpec, AtomicOrdering,
    CallbackDispatchSpec, CoroutineFrameSpec, DropGlueSpec, ExitPathKind, ExitPathRecord,
    ExternalCallSpec, FrameLocal, LoanInterval, LoanKind, LockOrderSpec, NestedFutureSpec,
    OriginConstraint, RefinementKind, RefinementPlan, SliceBoundsSpec, SpecializationBindingSpec,
    StreamSlotSpec, StructFieldSpec, StructuredValueSpec, SuspensionPoint, UnsafeBoundarySite,
    WakerPollBranch, WakerProtocolSpec, WakerWakeSite,
};
use contracts_verify::{
    assert_no_stale_reuse, canonical_async_premises, canonical_domain_target, check_fair_leads_to,
    check_fair_leads_to_with_omissions, check_invariant, compute_invalidated_cases,
    emit_antt_project, enforce_non_promotion_guard, find_scalar_counterexample,
    generate_shared_scalar_artifacts, target_from_shared_unit, validate_core_seastar_suite,
    verify_shared_unit_fresh, verify_trace_certificate, AnTTExecutor, AsyncProgressSpec, Case,
    CaseExpectedOutcome, CaseProvenance, FairnessPremise, FiniteModel, InvalidationAxis,
    InvariantOutcome, MultiProfileOrchestrator, MutationOutcome, MutationSuite, Mutator,
    PremiseCategory, ProfileVerificationSpec, ProgressObligationKind, RustWorkspaceSuitePlan,
    SchedulingPremise, StateId, Suite, SuiteLanguage, SuiteRunner, VerificationDomain,
    VerificationEngine, VerifyError, CORE_SEASTAR_AREAS,
};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

/// Constructive-auditing mock AnTT executor for deterministic host unit tests.
struct ConstructiveAuditExecutor;

impl AnTTExecutor for ConstructiveAuditExecutor {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        let mut input_digests = BTreeMap::new();
        for (rel, content) in &project.files {
            audit_antt_source(content).map_err(|diagnostics| {
                AnTTError::ConstructiveAuditFailed {
                    summary: diagnostics
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join("; "),
                    diagnostics,
                }
            })?;
            // Reject known intentionally falsified equations used in negative suite cases:
            if content.contains(") 31) ≡ true")
                || content.contains("(guard (literal 0)")
                || content.contains("eqb (final_mem 4) 8")
            {
                return Err(AnTTError::ElaborationFailed {
                    exit_code: Some(1),
                    reason: "falsified obligation rejected".to_string(),
                    stdout: String::new(),
                    stderr: String::new(),
                });
            }
            input_digests.insert(rel.clone(), sha256_bytes(content.as_bytes()));
        }

        let mut oantt_digests = BTreeMap::new();
        oantt_digests.insert(
            format!("{}.oantt", project.project_name),
            OanttReceiptEntry {
                module: project.project_name.clone(),
                format_version: 98,
                sha256: sha256_bytes(b"ATB2PHASE2"),
                body_len: 10,
                axioms_count: 0,
                holes_count: 0,
                refused_count: 0,
            },
        );

        let mut receipt = AnTTReceipt {
            schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
            kind: ANTT_RECEIPT_KIND.to_string(),
            project_name: project.project_name.clone(),
            allow_axioms_used: false,
            allow_holes_used: false,
            native_extensions: project.native_extensions.clone(),
            input_digests,
            library_digests: BTreeMap::new(),
            oantt_digests,
            tools: AnTTToolIdentity {
                antt_version: "antt 0.0.0 (phase2-audit)".to_string(),
                antt_sha256: sha256_bytes(b"p2-antt"),
                antt_core_sha256: sha256_bytes(b"p2-antt-core"),
            },
            elaboration: AnTTCheckSummary {
                exit_code: 0,
                modules_checked: 1,
                declarations_admitted: 1,
                declarations_rejected: 0,
                declarations_with_holes: 0,
                modules: vec![ModuleCheckLine {
                    path: "src/Lib.antt".to_string(),
                    admitted: 1,
                    rejected: 0,
                    with_holes: 0,
                }],
            },
            dual_kernel: AnTTCoreSummary {
                exit_code: 0,
                saw_kernel_new: true,
                saw_kernel_proved: true,
                items_checked: 12,
                shown_theorems: project.shown_theorems.clone(),
                axioms_none_count: project.shown_theorems.len().max(1),
                terminal_passed: true,
            },
            verdict: DualKernelVerdict::Passed,
            receipt_sha256: String::new(),
        };
        receipt.receipt_sha256 = receipt.compute_sha256()?;
        Ok(receipt)
    }
}

fn make_rust_add_unit(ensures: &str) -> SharedVerificationUnit {
    let u32_ty = SharedType::integer(32, false, Some("u32".to_string()));
    let body = SharedExpr::Binary {
        operator: "+".to_string(),
        left: Box::new(SharedExpr::Parameter {
            name: "x".to_string(),
            ty: u32_ty.clone(),
        }),
        right: Box::new(SharedExpr::Literal {
            value: json!(1),
            ty: u32_ty.clone(),
        }),
        ty: u32_ty.clone(),
        domain: ExprDomain {
            arithmetic: ArithmeticDomain::Machine,
            ty: u32_ty.clone(),
            overflow: OverflowMode::Modulo2Bits,
        },
        requires: Vec::new(),
        outcomes: vec![OutcomeKind::Normal],
    };
    let loc = SourceLocation {
        file: "tests/fixtures/exits/src/lib.rs".to_string(),
        line: 1,
        column: 1,
        offset: 0,
    };
    SharedVerificationUnit {
        schema_version: SHARED_IR_SCHEMA_VERSION,
        semantics: SHARED_IR_SEMANTICS.to_string(),
        language: SharedLanguage::Rust,
        id: format!("rustc:{}", sha256_bytes(b"exits::add")),
        qualified_name: "exits::add".to_string(),
        profile: "dev".to_string(),
        source: SourceSpan {
            begin: loc.clone(),
            end: loc,
        },
        source_sha256: sha256_bytes(b"pub fn add(x: u32) -> u32 { x.wrapping_add(1) }"),
        parameters: vec![SharedParameter {
            name: "x".to_string(),
            ty: u32_ty.clone(),
            source_type: "u32".to_string(),
        }],
        return_type: u32_ty,
        body: Some(body),
        contract: SharedContract {
            annotation_status: AnnotationStatus::Ready,
            proof_status: ProofStatus::Unproved,
            requires: vec!["x < 1000".to_string()],
            ensures: vec![ensures.to_string()],
            modifies: Vec::new(),
            invariants: Vec::new(),
            progress: None,
            assumptions: Vec::new(),
        },
        lifetime_extensions: BTreeMap::new(),
        fingerprint: String::new(),
    }
    .seal()
    .unwrap()
}

fn cpp_unit_from_ir(
    ir_fn: &IrFunction,
    source_rel: &str,
    source_sha: &str,
    requires: Vec<String>,
    ensures: Vec<String>,
) -> SharedVerificationUnit {
    let body = adapt_ir_body_to_shared(ir_fn.body.as_ref().unwrap(), &ir_fn.parameters).unwrap();
    let u32_ty = SharedType::integer(32, false, Some("unsigned int".to_string()));
    let loc = SourceLocation {
        file: source_rel.to_string(),
        line: 1,
        column: 1,
        offset: 0,
    };
    SharedVerificationUnit {
        schema_version: SHARED_IR_SCHEMA_VERSION,
        semantics: SHARED_IR_SEMANTICS.to_string(),
        language: SharedLanguage::Cpp,
        id: ir_fn.id.clone(),
        qualified_name: ir_fn.qualified_name.clone(),
        profile: "cpp23-default".to_string(),
        source: SourceSpan {
            begin: loc.clone(),
            end: loc,
        },
        source_sha256: source_sha.to_string(),
        parameters: ir_fn
            .parameters
            .iter()
            .map(|p| SharedParameter {
                name: p.name.clone(),
                ty: u32_ty.clone(),
                source_type: "unsigned int".to_string(),
            })
            .collect(),
        return_type: u32_ty,
        body: Some(body),
        contract: SharedContract {
            annotation_status: AnnotationStatus::Ready,
            proof_status: ProofStatus::Unproved,
            requires,
            ensures,
            modifies: Vec::new(),
            invariants: Vec::new(),
            progress: None,
            assumptions: Vec::new(),
        },
        lifetime_extensions: BTreeMap::new(),
        fingerprint: String::new(),
    }
    .seal()
    .unwrap()
}

// ============================================================================
// 1. Real C++ Fixture Extraction + Shared Scalar Bridge + Freshness + Counterexamples
// ============================================================================

#[test]
fn real_cpp_fixture_shared_scalar_bridge_counterexamples_and_freshness() {
    let root = repo_root();
    let cases_cc = root.join("tests/fixtures/verification/src/cases.cc");
    assert!(cases_cc.is_file(), "expected real C++ fixture at {}", cases_cc.display());

    let report = extract_scalar_ir_from_file(
        Path::new("clang++"),
        cases_cc.parent().unwrap(),
        &cases_cc,
        "cpp23-default",
        &["-std=c++23".to_string()],
        Some("test-rev".to_string()),
    )
    .expect("real clang++ scalar IR extraction on verification/src/cases.cc");

    let ir_fns = &report.profiles[0].functions;
    let src_sha = sha256_bytes(&std::fs::read(&cases_cc).unwrap());

    let inc_ir = ir_fns
        .iter()
        .find(|f| f.qualified_name.contains("increment"))
        .expect("checked::increment extracted from cases.cc");
    let broken_ir = ir_fns
        .iter()
        .find(|f| f.qualified_name.contains("broken"))
        .expect("checked::broken extracted from cases.cc");

    let inc_unit = cpp_unit_from_ir(
        inc_ir,
        "tests/fixtures/verification/src/cases.cc",
        &src_sha,
        vec!["x < 1000".to_string()],
        vec!["result == x + 1".to_string()],
    );

    // Emit dual artifacts (Scalar.antt + Rattle .rt) and verify constructive audit (zero axioms/holes).
    let artifacts = generate_shared_scalar_artifacts(&inc_unit).unwrap();
    assert!(artifacts.antt_source.contains("precondition_witness"));
    let mut vacuous = inc_unit.clone();
    vacuous.contract.requires.push("x >= 1000".into());
    assert!(matches!(
        generate_shared_scalar_artifacts(&vacuous.seal().unwrap()),
        Err(VerifyError::Unsupported { .. })
    ));
    assert!(artifacts.antt_source.contains("(add 4294967296 (parameter 0) (literal 1))"));
    assert!(artifacts.rattle_source.contains("wrapping_add"));
    assert!(audit_antt_source(&artifacts.antt_source).is_ok());

    // End-to-end verification through VerificationEngine.
    let engine = VerificationEngine::new(ConstructiveAuditExecutor);
    let verdict = engine.verify_shared_unit(&inc_unit, Some(ir_fns)).unwrap();
    assert_eq!(verdict.proof_status, ProofStatus::Proved);
    assert!(verdict.freshness_verified);
    assert!(!verdict.progress.discharged_by_safety);
    assert!(verdict.counterexample.is_none());
    assert!(verdict.verify_integrity().is_ok());

    // Also verify via VerificationTarget with ObligationSpec::SharedScalarUnit!
    let target = target_from_shared_unit(inc_unit.clone(), Vec::new());
    let tv = engine.verify_target(&target).unwrap();
    assert_eq!(tv.proof_status, ProofStatus::Proved);

    // Negative fixture: `checked::broken` returns `x + 2`, violating `result == x + 1`.
    let broken_unit = cpp_unit_from_ir(
        broken_ir,
        "tests/fixtures/verification/src/cases.cc",
        &src_sha,
        vec!["x < 1000".to_string()],
        vec!["result == x + 1".to_string()],
    );
    let broken_verdict = engine.verify_shared_unit(&broken_unit, Some(ir_fns)).unwrap();
    assert_eq!(broken_verdict.proof_status, ProofStatus::Violated);
    let ce = broken_verdict
        .counterexample
        .as_ref()
        .expect("broken unit must produce concrete counterexample");
    assert_eq!(ce.observed_result, Some(ce.arguments[0] + 2));
    assert!(ce.ir_trace.is_some(), "C++ IR machine trace must be attached");
    assert_eq!(ce.ir_trace.as_ref().unwrap().proof_status, ProofStatus::Unproved);

    // Adversarial freshness test: unit changes between pre- and post-extraction -> FAIL CLOSED!
    let mut call_num = 0usize;
    let stale_err = verify_shared_unit_fresh(
        || {
            call_num += 1;
            if call_num == 1 {
                Ok(inc_unit.clone())
            } else {
                Mutator::mutate_shared_unit_body(inc_unit.clone())
            }
        },
        &ConstructiveAuditExecutor,
        Vec::new(),
        None,
    );
    assert!(matches!(stale_err, Err(VerifyError::IntegrityViolation(_))));

    // A different preview must never supply the proof target's boundaries.
    let mut preview = Some(broken_unit);
    let changed_target = engine.verify_shared_unit_fresh(
        || Ok(preview.take().unwrap_or_else(|| inc_unit.clone())),
        Some(ir_fns),
    );
    assert!(matches!(
        changed_target,
        Err(VerifyError::IntegrityViolation(message)) if message.contains("boundary preview")
    ));

    // The engine also takes a boundary preview before the two independent snapshots.
    let mut calls = 0;
    let changed = engine.verify_shared_unit_fresh(
        || {
            calls += 1;
            if calls == 3 {
                Mutator::mutate_shared_unit_body(inc_unit.clone())
            } else {
                Ok(inc_unit.clone())
            }
        },
        Some(ir_fns),
    );
    assert_eq!(calls, 3);
    assert!(matches!(changed, Err(VerifyError::IntegrityViolation(_))));
}

// ============================================================================
// 2. Finite BFS Invariant + Fair Büchi Lasso Leads-To + Omission Witnesses + Trace Transfer
// ============================================================================

#[test]
fn temporal_bfs_invariant_fair_buchi_lasso_omissions_and_non_promotion() {
    // 2a. BFS invariant violation returns shortest concrete counterexample trace.
    let mut bad_model = FiniteModel::new("unsafe_counter", StateId(0));
    bad_model.add_transition(StateId(0), "inc", StateId(1));
    bad_model.add_transition(StateId(1), "inc", StateId(2));
    bad_model.add_transition(StateId(0), "jump_bad", StateId(2));
    bad_model.mark_terminal(StateId(2));

    let inv = check_invariant(
        &bad_model,
        |s| (s == StateId(2)).then(|| "reached forbidden state s2".to_string()),
        64,
    )
    .unwrap();
    match inv {
        InvariantOutcome::Violated { trace, reason, .. } => {
            assert_eq!(trace.len(), 1, "BFS must return shortest trace of length 1");
            assert_eq!(trace[0].event, "jump_bad");
            assert!(reason.contains("s2"));
        }
        other => panic!("expected Violated, got {other:?}"),
    }

    // State budget exhaustion fails closed as Unsupported.
    let budget_res = check_invariant(&bad_model, |_| None, 2).unwrap();
    assert!(matches!(budget_res, InvariantOutcome::Unsupported { .. }));

    // 2b. Fair Büchi / lasso leads-to + omission-cycle witnesses.
    let s_idle = StateId(0);
    let s_wait = StateId(1);
    let s_ready = StateId(2);
    let s_done = StateId(3);
    let mut async_model = FiniteModel::new("future_completion", s_idle);
    async_model.add_transition(s_idle, "spawn", s_wait);
    async_model.add_transition(s_wait, "poll_pending", s_wait);
    async_model.add_transition(s_wait, "produce", s_ready);
    async_model.add_transition(s_ready, "reactor_spin", s_ready);
    async_model.add_transition(s_ready, "dispatch_ready", s_done);
    async_model.mark_terminal(s_done);
    async_model.add_fairness(FairnessPremise::new(
        "producer_fair",
        "producer eventually delivers result",
        ["produce"],
    ));
    async_model.add_fairness(FairnessPremise::new(
        "scheduler_fair",
        "reactor fairly dispatches ready continuation",
        ["dispatch_ready"],
    ));

    let om = check_fair_leads_to_with_omissions(&async_model, |s| s == s_wait, |s| s == s_done)
        .unwrap();
    assert_eq!(om.full_report.status, ProofStatus::Conditional);
    assert!(!om.full_report.progress.discharged_by_safety);
    assert!(om.full_report.lasso.is_none());
    assert!(
        om.all_premises_necessary,
        "dropping EITHER fairness premise must produce an omission-cycle lasso!"
    );
    let prod_omit = &om.omissions["producer_fair"];
    assert_eq!(prod_omit.status, ProofStatus::Violated);
    assert!(!prod_omit.lasso.as_ref().unwrap().cycle.is_empty());
    let sched_omit = &om.omissions["scheduler_fair"];
    assert_eq!(sched_omit.status, ProofStatus::Violated);
    assert!(!sched_omit.lasso.as_ref().unwrap().cycle.is_empty());

    // Dead-end transition system rejected fail-closed as Unsupported.
    let mut dead_end = FiniteModel::new("dead_end", StateId(0));
    dead_end.add_transition(StateId(0), "step", StateId(1));
    let de_rep = check_fair_leads_to(&dead_end, |s| s == StateId(0), |s| s == StateId(1), &[]).unwrap();
    assert_eq!(de_rep.status, ProofStatus::Unsupported);

    // 2c. Concrete trace simulation certificate + non-promotion guard.
    let mut abs_model = FiniteModel::new("abstract_future", StateId(0));
    abs_model.add_transition(StateId(0), "spawn", StateId(1));
    abs_model.add_transition(StateId(1), "poll_pending", StateId(1));
    abs_model.add_transition(StateId(1), "produce", StateId(1));
    abs_model.add_transition(StateId(1), "reactor_spin", StateId(1));
    abs_model.add_transition(StateId(1), "dispatch_ready", StateId(2));
    abs_model.mark_terminal(StateId(2));

    let mut alpha = BTreeMap::new();
    alpha.insert(s_idle, StateId(0));
    alpha.insert(s_wait, StateId(1));
    alpha.insert(s_ready, StateId(1));
    alpha.insert(s_done, StateId(2));

    let (cert, proj) =
        verify_trace_certificate(&async_model, &abs_model, &alpha, &ConstructiveAuditExecutor)
            .unwrap();
    assert_eq!(cert.guarantee_level, "relation-only");
    assert!(!cert.progress.discharged_by_safety);
    for src in proj.files.values() {
        assert!(audit_antt_source(src).is_ok());
    }

    // Non-promotion guard MUST reject promoting relation-only/model-only/supplemental-trace to Proved!
    let prog = ProgressRecord {
        outcome: ProofStatus::Conditional,
        discharged_by_safety: false,
        premises: vec!["fair".into()],
    };
    assert!(enforce_non_promotion_guard("relation-only", ProofStatus::Proved, &prog).is_err());
    assert!(enforce_non_promotion_guard("model-only", ProofStatus::Proved, &prog).is_err());
    assert!(enforce_non_promotion_guard("supplemental-trace", ProofStatus::Proved, &prog).is_err());
    assert!(enforce_non_promotion_guard("relation-only", ProofStatus::Conditional, &prog).is_ok());

    // 2d. Multi-profile orchestration.
    let engine = VerificationEngine::new(ConstructiveAuditExecutor);
    let mp = MultiProfileOrchestrator::run(
        "multi-profile-test",
        &[
            ProfileVerificationSpec {
                profile_id: "dev".to_string(),
                feature_flags: vec!["default".to_string()],
                targets: vec![canonical_domain_target(VerificationDomain::Scalar)],
            },
            ProfileVerificationSpec {
                profile_id: "release".to_string(),
                feature_flags: vec!["default".to_string(), "fast-path".to_string()],
                targets: vec![canonical_domain_target(VerificationDomain::Loops)],
            },
        ],
        &engine,
    )
    .unwrap();
    assert_eq!(mp.overall_status, ProofStatus::Proved);
    assert_eq!(mp.profile_receipts.len(), 2);
}

// ============================================================================
// 3. All 4 Rust MIR Modules (Positive + Adversarial Negative + Real Rust Fixtures)
// ============================================================================

#[test]
fn rust_mir_all_four_modules_positive_and_negative_controls() {
    let root = repo_root();
    let waker_rs = root.join("tests/fixtures/waker/lib.rs");
    let exits_rs = root.join("tests/fixtures/exits/src/lib.rs");
    assert!(waker_rs.is_file());
    assert!(exits_rs.is_file());

    // --- 3a. rust_mir::scalar ---
    let rust_unit = make_rust_add_unit("result == x + 1");
    let (pres_rep, rust_art) = lower_and_check_rust_scalar(&rust_unit).unwrap();
    assert!(pres_rep.lowered_to_antt && pres_rep.lowered_to_rattle);
    assert!(audit_antt_source(&rust_art.antt_source).is_ok());

    let bad_rust_unit = make_rust_add_unit("result == x + 9");
    let ce = find_scalar_counterexample(&bad_rust_unit, None).unwrap();
    assert!(ce.is_some());

    // Structured value: positive & negative (overlapping fields + tag mismatch).
    let good_struct = check_structured_value(&StructuredValueSpec {
        target_id: "rust::structured::ok".into(),
        qualified_name: "structured::ok".into(),
        source_file: "src/structured.rs".into(),
        type_name: "State".into(),
        active_tag: 1,
        required_tag: 1,
        payload_value: 42,
        fields: vec![
            StructFieldSpec { name: "tag".into(), offset_bytes: 0, size_bytes: 4, align_bytes: 4 },
            StructFieldSpec { name: "val".into(), offset_bytes: 8, size_bytes: 8, align_bytes: 8 },
        ],
    });
    assert!(good_struct.passed);
    assert!(emit_antt_project(&good_struct.target).is_ok());

    let bad_struct = check_structured_value(&StructuredValueSpec {
        target_id: "rust::structured::bad".into(),
        qualified_name: "structured::bad".into(),
        source_file: "src/structured.rs".into(),
        type_name: "State".into(),
        active_tag: 0,
        required_tag: 1,
        payload_value: 42,
        fields: vec![
            StructFieldSpec { name: "a".into(), offset_bytes: 0, size_bytes: 8, align_bytes: 4 },
            StructFieldSpec { name: "b".into(), offset_bytes: 4, size_bytes: 8, align_bytes: 4 },
        ],
    });
    assert!(!bad_struct.passed);
    assert_eq!(bad_struct.status, ProofStatus::Violated);
    assert!(bad_struct.violations.len() >= 2);

    // Collections & slice cursor bounds: positive & negative.
    let good_slice = check_collection_bounds(&SliceBoundsSpec {
        target_id: "rust::slice::ok".into(),
        qualified_name: "slice::ok".into(),
        source_file: "src/slice.rs".into(),
        buffer_capacity: 16,
        cursor_base: 4,
        written_len: 8,
        access_index: Some(11),
        collection_handle: Some((1, 7)),
    });
    assert!(good_slice.passed);
    assert_eq!(good_slice.targets.len(), 2);

    let bad_slice = check_collection_bounds(&SliceBoundsSpec {
        target_id: "rust::slice::oob".into(),
        qualified_name: "slice::oob".into(),
        source_file: "src/slice.rs".into(),
        buffer_capacity: 8,
        cursor_base: 6,
        written_len: 4,
        access_index: Some(9),
        collection_handle: None,
    });
    assert!(!bad_slice.passed);
    assert_eq!(bad_slice.status, ProofStatus::Violated);

    // --- 3b. rust_mir::ownership ---
    let good_loans = check_loans(
        "rust::loans::ok",
        "loans::split_mut",
        "src/loans.rs",
        &[
            LoanInterval { loan_id: "l1".into(), place: "buf".into(), start: 0, len: 4, kind: LoanKind::Unique, parent_loan: None, writes_through: true },
            LoanInterval { loan_id: "l2".into(), place: "buf".into(), start: 4, len: 4, kind: LoanKind::Unique, parent_loan: None, writes_through: true },
        ],
    );
    assert!(good_loans.passed);

    let bad_loans = check_loans(
        "rust::loans::alias",
        "loans::alias_mut",
        "src/loans.rs",
        &[
            LoanInterval { loan_id: "l1".into(), place: "buf".into(), start: 0, len: 6, kind: LoanKind::Unique, parent_loan: None, writes_through: true },
            LoanInterval { loan_id: "l2".into(), place: "buf".into(), start: 4, len: 4, kind: LoanKind::Shared, parent_loan: None, writes_through: true },
        ],
    );
    assert!(!bad_loans.passed);
    assert!(bad_loans.conflicts.len() >= 2);

    let bad_origins = check_origins(
        &[OriginConstraint { longer: "'local".into(), shorter: "'ret".into(), is_local_origin: true, escapes_function: true }],
        &["'local".to_string()],
    );
    assert!(!bad_origins.passed);

    let good_drop = check_cleanup_drop_glue(&DropGlueSpec {
        target_id: "rust::drop::ok".into(),
        qualified_name: "drop::ok".into(),
        source_file: "src/drop.rs".into(),
        owner_rank: 5,
        field_ranks: vec![3, 1],
        declared_locals: vec!["a".into(), "b".into()],
        observed_drop_order: vec!["b".into(), "a".into()],
    });
    assert!(good_drop.passed);

    let bad_drop = check_cleanup_drop_glue(&DropGlueSpec {
        target_id: "rust::drop::bad".into(),
        qualified_name: "drop::bad".into(),
        source_file: "src/drop.rs".into(),
        owner_rank: 3,
        field_ranks: vec![5],
        declared_locals: vec!["a".into(), "b".into()],
        observed_drop_order: vec!["a".into(), "b".into()],
    });
    assert!(!bad_drop.passed);

    // Exit paths matching `tests/fixtures/exits/src/lib.rs::decode`:
    let exits_ok = check_exit_paths(
        "exits::decode::ok",
        "exits::decode",
        "tests/fixtures/exits/src/lib.rs",
        &[
            ExitPathRecord { path_id: "normal".into(), kind: ExitPathKind::Normal, acquired_sites: vec![1, 2], released_sites: vec![2, 1], capacity: 4 },
            ExitPathRecord { path_id: "early_err".into(), kind: ExitPathKind::EarlyReturn, acquired_sites: vec![1], released_sites: vec![1], capacity: 4 },
            ExitPathRecord { path_id: "panic_unwind".into(), kind: ExitPathKind::Panic, acquired_sites: vec![1, 2], released_sites: vec![2, 1], capacity: 4 },
        ],
    );
    assert!(exits_ok.passed);

    let exits_leak = check_exit_paths(
        "exits::decode::leak",
        "exits::decode",
        "tests/fixtures/exits/src/lib.rs",
        &[ExitPathRecord { path_id: "cancel_leak".into(), kind: ExitPathKind::Cancel, acquired_sites: vec![1, 2], released_sites: vec![1], capacity: 4 }],
    );
    assert!(!exits_leak.passed);

    let unsafe_bounds = audit_unsafe_boundaries(&[UnsafeBoundarySite {
        site_id: "ffi::raw_copy".into(),
        category: "unsafe-ffi".into(),
        symbol: "libc::memcpy".into(),
        safety_invariant: "buffers are non-overlapping and valid".into(),
    }]);
    assert_eq!(unsafe_bounds.len(), 1);

    // --- 3c. rust_mir::async_mir (including real `tests/fixtures/waker/lib.rs` protocol) ---
    let frame_ok = check_coroutine_frame(&CoroutineFrameSpec {
        target_id: "async::frame::ok".into(),
        qualified_name: "waker::run".into(),
        locals: vec![FrameLocal { name: "wait".into(), live_across_await: true, is_self_referential: false, pinned: true, holds_lock_guard: false }],
        suspensions: vec![SuspensionPoint { resume_index: 0, awaited_future: "Wait".into(), live_locals: vec!["wait".into()], cancel_safe_cleanup: true }],
    })
    .unwrap();
    assert!(frame_ok.passed);
    assert!(!frame_ok.progress.discharged_by_safety);
    assert_eq!(frame_ok.progress.outcome, ProofStatus::Unproved);

    let frame_bad = check_coroutine_frame(&CoroutineFrameSpec {
        target_id: "async::frame::bad".into(),
        qualified_name: "waker::bad".into(),
        locals: vec![FrameLocal { name: "guard".into(), live_across_await: true, is_self_referential: true, pinned: false, holds_lock_guard: true }],
        suspensions: vec![SuspensionPoint { resume_index: 0, awaited_future: "Wait".into(), live_locals: vec!["guard".into()], cancel_safe_cleanup: false }],
    })
    .unwrap();
    assert!(!frame_bad.passed);
    assert!(frame_bad.violations.len() >= 3);

    // Real waker fixture (`tests/fixtures/waker/lib.rs`): `Ticket::check` + `resolve` + `shutdown`.
    let waker_ok = check_waker_paths(&WakerProtocolSpec {
        target_id: "waker::Ticket::check".into(),
        poll_branches: vec![WakerPollBranch {
            branch_id: "waiting_branch".into(),
            returns_pending: true,
            registers_or_updates_waker: true,
            under_lock_when_registering: true,
            rechecks_readiness_under_lock: true,
        }],
        wake_sites: vec![
            WakerWakeSite { site_id: "resolve".into(), transitions_to_ready: true, extracts_saved_waker: true, calls_wake: true, drops_lock_before_wake: true },
            WakerWakeSite { site_id: "shutdown".into(), transitions_to_ready: true, extracts_saved_waker: true, calls_wake: true, drops_lock_before_wake: true },
        ],
    })
    .unwrap();
    assert!(waker_ok.passed);
    assert!(!waker_ok.progress.discharged_by_safety);

    let waker_bad = check_waker_paths(&WakerProtocolSpec {
        target_id: "waker::broken".into(),
        poll_branches: vec![WakerPollBranch {
            branch_id: "lost_wakeup".into(),
            returns_pending: true,
            registers_or_updates_waker: false,
            under_lock_when_registering: false,
            rechecks_readiness_under_lock: false,
        }],
        wake_sites: vec![WakerWakeSite {
            site_id: "deadlock_wake".into(),
            transitions_to_ready: true,
            extracts_saved_waker: true,
            calls_wake: true,
            drops_lock_before_wake: false,
        }],
    })
    .unwrap();
    assert!(!waker_bad.passed);
    assert!(waker_bad.violations.len() >= 3);

    let bool_poll = check_boolean_poll_progress("waker::poll", true, true).unwrap();
    assert_eq!(bool_poll.full_report.status, ProofStatus::Conditional);
    assert!(bool_poll.all_premises_necessary);

    let nested_ok = check_nested_future_progress(&NestedFutureSpec {
        outer_name: "run".into(),
        inner_name: "Wait".into(),
        inner_can_stall: false,
    })
    .unwrap();
    assert_eq!(nested_ok.status, ProofStatus::Conditional);

    let nested_stall = check_nested_future_progress(&NestedFutureSpec {
        outer_name: "run".into(),
        inner_name: "StallWait".into(),
        inner_can_stall: true,
    })
    .unwrap();
    assert_eq!(nested_stall.status, ProofStatus::Violated);
    assert!(nested_stall.lasso.is_some());

    let refine_ok = check_refinement_obligations(&RefinementPlan {
        name: "cancel_refine".into(),
        kind: RefinementKind::Cancellation,
        premises: canonical_async_premises(),
        has_cancel_cleanup: true,
        preserves_terminal_outcomes: true,
        omission_countermodel_checked: true,
    })
    .unwrap();
    assert_eq!(refine_ok.status, ProofStatus::Conditional);
    assert!(!refine_ok.progress.discharged_by_safety);

    let refine_missing = check_refinement_obligations(&RefinementPlan {
        name: "timeout_incomplete".into(),
        kind: RefinementKind::Timeout,
        premises: vec![SchedulingPremise {
            category: PremiseCategory::Fairness,
            statement: "only fairness".into(),
            scope: "sched".into(),
        }],
        has_cancel_cleanup: false,
        preserves_terminal_outcomes: true,
        omission_countermodel_checked: false,
    })
    .unwrap();
    assert_eq!(refine_missing.status, ProofStatus::Unproved);
    assert_eq!(refine_missing.missing_categories.len(), 3);

    // --- 3d. rust_mir::concurrency ---
    assert!(check_atomic_orderings(&[AtomicOpSpec {
        site_id: "s1".into(),
        operation: "compare_exchange".into(),
        actual: AtomicOrdering::AcqRel,
        required: AtomicOrdering::Acquire,
    }])
    .passed);
    assert!(!check_atomic_orderings(&[AtomicOpSpec {
        site_id: "s2".into(),
        operation: "store".into(),
        actual: AtomicOrdering::Relaxed,
        required: AtomicOrdering::Release,
    }])
    .passed);

    let mut locks = BTreeMap::new();
    locks.insert("outer".to_string(), 0);
    locks.insert("inner".to_string(), 1);
    assert!(check_lock_ordering(&LockOrderSpec {
        target_id: "conc::lock::ok".into(),
        qualified_name: "conc::ok".into(),
        source_file: "src/conc.rs".into(),
        locks: locks.clone(),
        acquisitions: vec![("outer".into(), "inner".into())],
        ordered_atomic: true,
    })
    .passed);
    assert!(!check_lock_ordering(&LockOrderSpec {
        target_id: "conc::lock::inv".into(),
        qualified_name: "conc::inv".into(),
        source_file: "src/conc.rs".into(),
        locks,
        acquisitions: vec![("inner".into(), "outer".into())],
        ordered_atomic: true,
    })
    .passed);

    assert!(check_stream_slot_interference(&StreamSlotSpec {
        target_id: "conc::slot::ok".into(),
        qualified_name: "conc::slot".into(),
        source_file: "src/conc.rs".into(),
        actor_a_bits: BTreeSet::from([0, 1]),
        actor_b_bits: BTreeSet::from([2, 3]),
    })
    .passed);
    assert!(!check_stream_slot_interference(&StreamSlotSpec {
        target_id: "conc::slot::bad".into(),
        qualified_name: "conc::slot".into(),
        source_file: "src/conc.rs".into(),
        actor_a_bits: BTreeSet::from([0, 2]),
        actor_b_bits: BTreeSet::from([2, 3]),
    })
    .passed);

    assert!(check_callback_dispatch(&CallbackDispatchSpec {
        target_id: "conc::cb::ok".into(),
        qualified_name: "conc::cb".into(),
        source_file: "src/cb.rs".into(),
        invoked_target: 2,
        admitted_targets: vec![1, 2, 3],
    })
    .passed);
    assert!(!check_callback_dispatch(&CallbackDispatchSpec {
        target_id: "conc::cb::bad".into(),
        qualified_name: "conc::cb".into(),
        source_file: "src/cb.rs".into(),
        invoked_target: 9,
        admitted_targets: vec![1, 2, 3],
    })
    .passed);

    assert!(check_specialization_binding(&SpecializationBindingSpec {
        target_id: "conc::spec::ok".into(),
        qualified_name: "conc::spec".into(),
        source_file: "src/spec.rs".into(),
        generic_def: "Guard<T>".into(),
        concrete_type_args: vec!["u64".into()],
        releases_resources: true,
        destructor_no_unwind: true,
    })
    .passed);
    assert!(!check_specialization_binding(&SpecializationBindingSpec {
        target_id: "conc::spec::bad".into(),
        qualified_name: "conc::spec".into(),
        source_file: "src/spec.rs".into(),
        generic_def: "Guard<T>".into(),
        concrete_type_args: vec![],
        releases_resources: false,
        destructor_no_unwind: false,
    })
    .passed);

    let ext = check_external_call_discharge(&ExternalCallSpec {
        target_id: "conc::ext".into(),
        qualified_name: "conc::ext".into(),
        source_file: "src/ext.rs".into(),
        callee_symbol: "extern_c_resume".into(),
        abi_assumption: "extern callee preserves frame".into(),
        pc: 1,
        dst: 2,
        state: 3,
        work: 5,
        payload: 9,
        expected_work: 5,
    });
    assert!(ext.passed);
    assert_eq!(ext.status, ProofStatus::Conditional);
    assert!(!ext.target.active_boundaries.is_empty());
}

// ============================================================================
// 4. All 3 C++ Engines (`lifetime`, `asynchronous`, `preservation`) + Real Fixtures
// ============================================================================

#[test]
fn cpp_engines_lifetime_asynchronous_and_real_clang_preservation() {
    let root = repo_root();

    // --- 4a. cpp_engines::lifetime ---
    let good_raii = analyze_cpp_lifetime(
        "lifetime::transfer",
        "lifetime_fixture::transfer",
        "tests/fixtures/lifetime/src/cases.cc",
        &[
            LifetimeEvent::Allocate { object: "first".into(), storage: StorageKind::Automatic, owner_resource: Some("heap_0".into()) },
            LifetimeEvent::MoveTransfer { from: "first".into(), to: "second".into(), clears_source: true },
            LifetimeEvent::BorrowProject { borrower: "proj".into(), owner: "second".into(), field: "resource".into() },
            LifetimeEvent::Read { object: "proj".into() },
            LifetimeEvent::Destroy { object: "second".into() },
            LifetimeEvent::Destroy { object: "first".into() },
            LifetimeEvent::ScopeExit,
        ],
    );
    assert!(good_raii.passed);
    assert_eq!(good_raii.live_heap_resources, 0);
    let lt_proj = emit_lifetime_antt_project(&good_raii).unwrap();
    for s in lt_proj.files.values() {
        assert!(audit_antt_source(s).is_ok());
    }
    let (_, loop_proj) = emit_loop_antt_project("lt::loop", "checked::loop", "src/loop.cc", 4, 0, 3, 3).unwrap();
    for s in loop_proj.files.values() {
        assert!(audit_antt_source(s).is_ok());
    }

    // Negative lifetime scenarios matching `tests/fixtures/lifetime/src/cases.cc`:
    let bad_raii = analyze_cpp_lifetime(
        "lifetime::broken",
        "lifetime_fixture::broken",
        "tests/fixtures/lifetime/src/cases.cc",
        &[
            LifetimeEvent::Allocate { object: "a".into(), storage: StorageKind::Automatic, owner_resource: Some("h1".into()) },
            LifetimeEvent::MoveTransfer { from: "a".into(), to: "b".into(), clears_source: false },
            LifetimeEvent::Destroy { object: "b".into() },
            LifetimeEvent::Destroy { object: "a".into() }, // double delete!
            LifetimeEvent::Read { object: "a".into() },    // use after lifetime!
            LifetimeEvent::Allocate { object: "local_x".into(), storage: StorageKind::Automatic, owner_resource: Some("leaked".into()) },
            LifetimeEvent::ReturnAddressOf { object: "local_x".into() }, // dangling return!
            LifetimeEvent::ScopeExit,                                    // missing cleanup!
        ],
    );
    assert!(!bad_raii.passed);
    let kinds: BTreeSet<LifetimeViolationKind> = bad_raii.violations.iter().map(|v| v.kind).collect();
    assert!(kinds.contains(&LifetimeViolationKind::BrokenMoveOwnership));
    assert!(kinds.contains(&LifetimeViolationKind::DoubleDelete));
    assert!(kinds.contains(&LifetimeViolationKind::UseAfterLifetime));
    assert!(kinds.contains(&LifetimeViolationKind::DanglingReturn));
    assert!(kinds.contains(&LifetimeViolationKind::MissingCleanup));

    // Execute real C++ IR through `check_cpp_ir_lifetime_execution`:
    let ver_cc = root.join("tests/fixtures/verification/src/cases.cc");
    let ver_ir = extract_scalar_ir_from_file(
        Path::new("clang++"),
        ver_cc.parent().unwrap(),
        &ver_cc,
        "cpp23-default",
        &["-std=c++23".to_string()],
        None,
    )
    .unwrap();
    let id_fn = ver_ir.profiles[0]
        .functions
        .iter()
        .find(|f| f.qualified_name.contains("identity"))
        .unwrap();
    let (trace, ub) = check_cpp_ir_lifetime_execution(
        &ver_ir.profiles[0].functions,
        &id_fn.id,
        vec![MachineValue::Int { value: 42 }],
        "c++23",
    )
    .unwrap();
    assert!(ub.is_none());
    assert_eq!(trace.outcome.value, Some(MachineValue::Int { value: 42 }));

    // --- 4b. cpp_engines::asynchronous (coroutine frame + all 9 ShardModel violations + assessment) ---
    let (frame_target, frame_proj) = lower_cpp_coroutine_frame(
        &CppCoroutineFramePlan {
            target_id: "async::suspend_with_owner".into(),
            qualified_name: "coroutine_fixture::suspend_with_owner".into(),
            source_file: "tests/fixtures/asynchronous/src/coroutines.cc".into(),
            initial_state: 3,
            awaits: vec![CppCoroutineAwait {
                pc_before: 1,
                pc_after: 2,
                phase: AwaitPhase::UserAwait,
                live_guards: vec!["owner".into()],
                destroys_temporaries_on_cancel: true,
            }],
            destroys_before_start_safe: true,
            blockers: Vec::new(),
        },
        Some(AsyncProgressSpec {
            obligation: ProgressObligationKind::EventualCompletion,
            premises: canonical_async_premises(),
        }),
    )
    .unwrap();
    for s in frame_proj.files.values() {
        assert!(audit_antt_source(s).is_ok());
    }
    let engine = VerificationEngine::new(ConstructiveAuditExecutor);
    let fv = engine.verify_target(&frame_target).unwrap();
    assert_eq!(fv.proof_status, ProofStatus::Proved);
    assert_eq!(fv.progress.outcome, ProofStatus::Unproved);
    assert!(!fv.progress.discharged_by_safety);

    // ShardModel: valid transfer + all violation checks.
    let mut shards = ShardModel::new();
    shards.allocate_resource("r1", 0).unwrap();
    shards.access_resource(0, "r1").unwrap();
    shards.queue_transfer("slot0", 0, 1, "r1", true).unwrap();
    assert_eq!(
        shards.access_resource(0, "r1").unwrap_err().kind,
        ShardViolationKind::InTransitAccess
    );
    assert_eq!(
        shards.queue_transfer("slot0", 0, 1, "r1", true).unwrap_err().kind,
        ShardViolationKind::DuplicateQueue
    );
    assert_eq!(
        shards.deliver_transfer("slot0", 2).unwrap_err().kind,
        ShardViolationKind::WrongDestinationReceive
    );
    shards.deliver_transfer("slot0", 1).unwrap();
    assert_eq!(
        shards.access_resource(0, "r1").unwrap_err().kind,
        ShardViolationKind::WrongResourceShard
    );
    assert_eq!(
        shards.require_owner(0, 1, "reactor").unwrap_err().kind,
        ShardViolationKind::WrongShardAccess
    );
    assert_eq!(
        shards.queue_transfer("slot1", 1, 0, "r1", false).unwrap_err().kind,
        ShardViolationKind::MissingOwnershipTransfer
    );
    shards.release_resource(1, "r1").unwrap();
    assert_eq!(
        shards.access_resource(1, "r1").unwrap_err().kind,
        ShardViolationKind::UseAfterRelease
    );
    assert_eq!(
        shards.release_resource(1, "r1").unwrap_err().kind,
        ShardViolationKind::DoubleRelease
    );
    assert_eq!(
        shards.deliver_transfer("unknown_slot", 0).unwrap_err().kind,
        ShardViolationKind::BrokenTransfer
    );

    // Transitive dependency propagation + non-certifying trace supplement + async entry assessment.
    let mut dep_nodes = BTreeMap::new();
    dep_nodes.insert(
        "caller".to_string(),
        AsyncDependencyNode {
            target_id: "caller".into(),
            extraction_status: "extracted".into(),
            closure_status: "extracted".into(),
            dependencies: vec!["callee".into()],
            used_as_axiom: false,
        },
    );
    dep_nodes.insert(
        "callee".to_string(),
        AsyncDependencyNode {
            target_id: "callee".into(),
            extraction_status: "incomplete".into(),
            closure_status: "incomplete".into(),
            dependencies: vec![],
            used_as_axiom: false,
        },
    );
    let prop = propagate_async_dependencies("caller", &dep_nodes);
    assert_eq!(prop.effective_closure_status, "incomplete");

    let mut trace_sup = AsyncTraceSupplement::build(
        "abc123",
        vec![TraceObservation {
            profile_id: "p0".into(),
            function_id: "caller".into(),
            matches: true,
            sanitizer_clean: true,
        }],
    )
    .unwrap();
    assert!(trace_sup.validate().is_ok());

    let assessment = assess_async_entry(
        "p0",
        "caller",
        ProofStatus::Proved,
        Some(&shards),
        prop,
        Some(&trace_sup),
        None,
        false,
    )
    .unwrap();
    // Incomplete closure + shard violations MUST downgrade candidate `Proved`!
    assert_ne!(assessment.safety_status, ProofStatus::Proved);
    assert!(!assessment.progress.discharged_by_safety);

    // Attempting to make trace supplement certifying MUST fail closed!
    trace_sup.certifies_correspondence = true;
    assert!(trace_sup.validate().is_err());

    // --- 4c. cpp_engines::preservation on real `tests/fixtures/preservation/src/cases.cc` ---
    let pres_cc = root.join("tests/fixtures/preservation/src/cases.cc");
    assert!(pres_cc.is_file());
    let (ast_fns, ast_digest) = capture_and_inspect_clang_ast(
        &pres_cc,
        &["-std=c++23".to_string()],
        Some("clang++"),
    )
    .expect("real raw Clang -ast-dump=json on preservation/src/cases.cc");
    assert!(
        ast_fns.iter().any(|f| f.qualified_name == "preservation::identity"),
        "expected preservation::identity in raw Clang AST dump: {ast_fns:?}"
    );
    let pres_ir = extract_scalar_ir_from_file(
        Path::new("clang++"),
        pres_cc.parent().unwrap(),
        &pres_cc,
        "cpp23-default",
        &["-std=c++23".to_string()],
        None,
    )
    .unwrap();
    let mut summary = build_preservation_summary(
        PreservationDomain::Scalar,
        "tests/fixtures/preservation/src/cases.cc",
        &ast_fns,
        ast_digest,
        &pres_ir.profiles[0].functions,
        vec![],
    )
    .unwrap();
    assert_eq!(summary.overall_outcome, ProofStatus::Unproved);
    assert!(summary.verify_integrity().is_ok());
    assert!(summary
        .functions
        .iter()
        .any(|f| f.qualified_name == "preservation::local" && f.unsupported_reason.is_some()));

    // Constructive check for all 3 preservation AnTT emitters + coverage matrix.
    for dom in [
        PreservationDomain::Scalar,
        PreservationDomain::State,
        PreservationDomain::Loops,
    ] {
        let cov = construct_coverage_matrix(dom);
        assert!(!cov.control_flow.supported.is_empty());
        let (_, proj) = emit_preservation_target("preservation::identity", "cases.cc", dom).unwrap();
        for s in proj.files.values() {
            assert!(audit_antt_source(s).is_ok());
        }
    }

    // Tampering with PreservationSummary to promote to `Proved` MUST fail integrity check!
    summary.overall_outcome = ProofStatus::Proved;
    assert!(summary.verify_integrity().is_err());
}

// ============================================================================
// 5. Declarative Suites, 7 Core Seastar Areas, Cargo Rust Suite, 6-Axis Invalidation,
//    & Real Source Mutation Killing
// ============================================================================

#[test]
fn core_seastar_7_area_suite_6_axis_invalidation_rust_workspace_and_source_mutation() {
    let root = repo_root();

    // Inspect real adjacent Seastar core_suite sidecar (`gate.cc.contracts.hpp`)
    // AND verify strict `contracts-sidecar::parse_sidecar_str` with `//@ bind`!
    let gate_sidecar_path = root.join("tests/fixtures/core_suite/gate.cc.contracts.hpp");
    let gate_binding = inspect_async_sidecar(&gate_sidecar_path)
        .expect("real core_suite gate sidecar must parse cleanly");
    assert_eq!(gate_binding.proof_status, ProofStatus::Unproved);
    assert_eq!(gate_binding.targets.len(), 6);

    let strict_sidecar = format!(
        "//@ target core_suite::gate_enter(unsigned int)\n\
         //@ status ready\n\
         //@ bind {{\"id\":\"clang:{}\",\"owner\":{{\"file\":\"src/gate.cc\",\"line\":10}}}}\n\
         //@ requires count <= 64\n\
         //@ ensures result == count\n\
         unsigned int gate_enter(unsigned int count);\n",
        sha256_bytes(b"core_suite::gate_enter")
    );
    let parsed_strict =
        parse_sidecar_str("src/gate.cc.contracts.hpp", &strict_sidecar, Some("src/gate.cc"))
            .expect("strict bound sidecar parses cleanly");
    assert_eq!(parsed_strict.target_blocks.len(), 1);

    // Build a complete 7-area CORE_SEASTAR_AREAS declarative suite (positive + negative per area).
    let mut cases = Vec::new();
    let mut targets = BTreeMap::new();
    let mut provenances = BTreeMap::new();
    let base_sha = |tag: &str| sha256_bytes(tag.as_bytes());

    for (i, &area) in CORE_SEASTAR_AREAS.iter().enumerate() {
        let pos_id = format!("clang:{}", base_sha(&format!("pos::{area}")));
        let neg_id = format!("clang:{}", base_sha(&format!("neg::{area}")));
        cases.push(Case {
            name: format!("{area}_positive"),
            target_id: pos_id.clone(),
            profile_id: "seastar-cpp23".into(),
            areas: vec![area.to_string()],
            expected_outcome: CaseExpectedOutcome::Proved,
            external_assumptions: vec![],
            expected_failed_obligation: None,
        });
        cases.push(Case {
            name: format!("{area}_negative"),
            target_id: neg_id.clone(),
            profile_id: "seastar-cpp23".into(),
            areas: vec![area.to_string()],
            expected_outcome: CaseExpectedOutcome::Violated,
            external_assumptions: vec![],
            expected_failed_obligation: Some(format!("ob::{i}")),
        });

        let mut pos_target = canonical_domain_target(VerificationDomain::Scalar);
        pos_target.id = pos_id.clone();
        let mut neg_target = Mutator::mutate_scalar_postcondition(canonical_domain_target(
            VerificationDomain::Scalar,
        ));
        neg_target.id = neg_id.clone();

        targets.insert(("seastar-cpp23".to_string(), pos_id.clone()), pos_target);
        targets.insert(("seastar-cpp23".to_string(), neg_id.clone()), neg_target);

        for tid in [pos_id, neg_id] {
            let prov = CaseProvenance::seal(
                &tid,
                "seastar-cpp23",
                "rev-clean-001",
                false,
                base_sha("axis-source"),
                base_sha("axis-contracts"),
                base_sha("axis-deps"),
                base_sha("axis-model"),
                base_sha("axis-profile"),
                base_sha("axis-toolchain"),
                vec![],
            )
            .unwrap();
            provenances.insert(("seastar-cpp23".to_string(), tid), prov);
        }
    }

    let core_suite = Suite {
        name: "core-seastar-7-areas".into(),
        language: SuiteLanguage::Cpp,
        required_areas: CORE_SEASTAR_AREAS.iter().map(|s| (*s).to_string()).collect(),
        cases,
        progress_premises: vec!["reactor polls fairly".into()],
        scheduling_premises: canonical_async_premises(),
        require_negative_per_area: true,
    };
    assert!(validate_core_seastar_suite(&core_suite).is_ok());

    // Negative check: leaking a progress premise into case safety external_assumptions MUST fail!
    let mut leaked_suite = core_suite.clone();
    leaked_suite.cases[0].expected_outcome = CaseExpectedOutcome::Conditional;
    leaked_suite.cases[0].external_assumptions = vec!["reactor polls fairly".into()];
    assert!(matches!(leaked_suite.validate(), Err(VerifyError::Suite(_))));

    let engine = VerificationEngine::new(ConstructiveAuditExecutor);
    let report_v1 = SuiteRunner::run(&core_suite, &engine, &targets, &provenances).unwrap();
    assert!(report_v1.passed);
    assert_eq!(report_v1.area_coverage.len(), 7);
    assert!(!report_v1.progress.discharged_by_safety);
    assert!(report_v1.verify_integrity().is_ok());

    // Identical run allows reuse cleanly.
    let report_same = SuiteRunner::run(&core_suite, &engine, &targets, &provenances).unwrap();
    let same_diff = assert_no_stale_reuse(&report_v1, &report_same, None).unwrap();
    assert!(same_diff.all_valid);
    assert!(!same_diff.stale_reuse_refused);

    // 6-Axis Invalidation Test: mutate EACH of the 6 axes independently and assert exact detection!
    let first_key = (
        "seastar-cpp23".to_string(),
        core_suite.cases[0].target_id.clone(),
    );
    let axis_cases = [
        (InvalidationAxis::Source, "source"),
        (InvalidationAxis::Contracts, "contracts"),
        (InvalidationAxis::Dependencies, "dependencies"),
        (InvalidationAxis::Model, "model"),
        (InvalidationAxis::Profile, "profile"),
        (InvalidationAxis::Toolchain, "toolchain"),
    ];
    for (expected_axis, tag) in axis_cases {
        let mut mutated_provs = provenances.clone();
        let orig = mutated_provs.get(&first_key).unwrap().clone();
        let bumped = base_sha(&format!("mutated-{tag}"));
        let new_prov = CaseProvenance::seal(
            orig.target_id,
            orig.profile_id,
            orig.source_revision,
            orig.source_dirty,
            if expected_axis == InvalidationAxis::Source { bumped.clone() } else { orig.source_sha256 },
            if expected_axis == InvalidationAxis::Contracts { bumped.clone() } else { orig.contracts_sha256 },
            if expected_axis == InvalidationAxis::Dependencies { bumped.clone() } else { orig.dependencies_sha256 },
            if expected_axis == InvalidationAxis::Model { bumped.clone() } else { orig.model_sha256 },
            if expected_axis == InvalidationAxis::Profile { bumped.clone() } else { orig.profile_sha256 },
            if expected_axis == InvalidationAxis::Toolchain { bumped } else { orig.toolchain_sha256 },
            orig.external_assumptions,
        )
        .unwrap();
        mutated_provs.insert(first_key.clone(), new_prov);

        let report_v2 = SuiteRunner::run(&core_suite, &engine, &targets, &mutated_provs).unwrap();
        let diff = compute_invalidated_cases(&report_v1, &report_v2).unwrap();
        assert!(diff.stale_reuse_refused);
        assert_eq!(diff.invalidated_axes, vec![expected_axis]);
        assert!(diff.invalidated_cases.contains_key(&core_suite.cases[0].name));
        assert!(assert_no_stale_reuse(&report_v1, &report_v2, None).is_err());
        assert!(
            assert_no_stale_reuse(&report_v1, &report_v2, Some(&core_suite.cases[0].name)).is_err()
        );
    }

    // Real Cargo Rust workspace suite (`tests/fixtures/rust_workspace/Cargo.toml`)!
    let ws_manifest = root.join("tests/fixtures/rust_workspace/Cargo.toml");
    assert!(ws_manifest.is_file());
    let rust_pos_id = format!("rustc:{}", base_sha("rust_ws::pos"));
    let rust_neg_id = format!("rustc:{}", base_sha("rust_ws::neg"));
    let rust_suite = Suite {
        name: "rust-workspace-suite".into(),
        language: SuiteLanguage::Rust,
        required_areas: vec!["scalar".into()],
        cases: vec![
            Case {
                name: "rust_add_pos".into(),
                target_id: rust_pos_id.clone(),
                profile_id: "dev".into(),
                areas: vec!["scalar".into()],
                expected_outcome: CaseExpectedOutcome::Proved,
                external_assumptions: vec![],
                expected_failed_obligation: None,
            },
            Case {
                name: "rust_add_neg".into(),
                target_id: rust_neg_id.clone(),
                profile_id: "dev".into(),
                areas: vec!["scalar".into()],
                expected_outcome: CaseExpectedOutcome::Violated,
                external_assumptions: vec![],
                expected_failed_obligation: Some("ensures".into()),
            },
        ],
        progress_premises: vec![],
        scheduling_premises: vec![],
        require_negative_per_area: true,
    };
    let ws_plan = RustWorkspaceSuitePlan::from_manifest(&ws_manifest, rust_suite).unwrap();
    assert!(!ws_plan.workspace_members.is_empty());

    let mut rust_targets = BTreeMap::new();
    let mut rust_provs = BTreeMap::new();
    let mut good_u = make_rust_add_unit("result == x + 1");
    good_u.id = rust_pos_id.clone();
    good_u = good_u.seal().unwrap();
    let mut bad_u = make_rust_add_unit("result == x + 5");
    bad_u.id = rust_neg_id.clone();
    bad_u = bad_u.seal().unwrap();
    rust_targets.insert(
        ("dev".to_string(), rust_pos_id.clone()),
        target_from_shared_unit(good_u.clone(), vec![]),
    );
    rust_targets.insert(
        ("dev".to_string(), rust_neg_id.clone()),
        target_from_shared_unit(bad_u, vec![]),
    );
    for tid in [rust_pos_id, rust_neg_id] {
        let p = CaseProvenance::seal(
            &tid,
            "dev",
            "rev-rust-001",
            false,
            base_sha("r-src"),
            base_sha("r-con"),
            base_sha("r-dep"),
            base_sha("r-mod"),
            base_sha("r-pro"),
            base_sha("r-tc"),
            vec![],
        )
        .unwrap();
        rust_provs.insert(("dev".to_string(), tid), p);
    }
    let ws_report = ws_plan.run(&engine, &rust_targets, &rust_provs).unwrap();
    assert!(ws_report.passed);
    assert!(ws_report.verify_integrity().is_ok());

    // Real source contract & body mutation killing (`MutationSuite::run_source_units`)!
    let mut_report = MutationSuite::default()
        .run_source_units(&engine, &[good_u])
        .unwrap();
    assert!(mut_report.passed, "all real source mutants must be killed:\n{}", mut_report.to_human_text());
    assert_eq!(mut_report.total_count, 2);
    assert_eq!(mut_report.killed_count, 2);
    assert_eq!(mut_report.survived_count, 0);
    assert!(mut_report
        .cases
        .iter()
        .all(|c| c.outcome == MutationOutcome::Killed));
    assert!(mut_report.verify_integrity().is_ok());

    // Sanity check: ObligationSpec::SharedScalarUnit rejects non-Scalar domain mismatch!
    let mut bad_dom_target = target_from_shared_unit(make_rust_add_unit("result == x + 1"), vec![]);
    bad_dom_target.domain = VerificationDomain::Loops;
    assert!(matches!(
        emit_antt_project(&bad_dom_target),
        Err(VerifyError::IntegrityViolation(_))
    ));
}

#[test]
fn checked_precondition_witness_and_contradiction() {
    let mut unit = make_rust_add_unit("result == x + 1");
    unit.contract.requires = vec!["x > 8764".into(), "x < 8766".into()];
    let unit = unit.seal().unwrap();
    let artifacts = generate_shared_scalar_artifacts(&unit).unwrap();
    assert!(artifacts.antt_source.contains("admitted 8765"));
    assert!(artifacts
        .project
        .shown_theorems
        .iter()
        .any(|s| s == "obligations.precondition_witness"));
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
        let runner = contracts_antt::AnTTRunner::discover().unwrap();
        let receipt = runner.verify_project(&artifacts.project).unwrap();
        assert_eq!(receipt.dual_kernel.axioms_none_count, 2);
        let mut forged = artifacts.project.clone();
        let src = forged.files.get_mut("src/Lib.antt").unwrap();
        *src = src.replace("admitted 8765", "admitted 9999");
        assert!(runner.verify_project(&forged).is_err());
    }
    let mut bad = unit;
    bad.contract.requires.push("x == 0".into());
    let bad = bad.seal().unwrap();
    let result = VerificationEngine::new(ConstructiveAuditExecutor)
        .verify_shared_unit(&bad, None)
        .unwrap();
    assert_eq!(result.proof_status, ProofStatus::Unsupported);
    assert!(result.antt_receipt.is_none());
}

#[test]
fn scalar_proofs_require_the_exact_generated_theorems_and_input_files() {
    struct Stale(bool);
    impl AnTTExecutor for Stale {
        fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
            let mut old = project.clone();
            if self.0 {
                old.shown_theorems.pop();
            } else {
                old.files
                    .get_mut("src/Lib.antt")
                    .unwrap()
                    .push_str("-- stale\n");
            }
            ConstructiveAuditExecutor.execute(&old)
        }
    }
    let unit = make_rust_add_unit("result == x + 1");
    for missing in [true, false] {
        let engine = VerificationEngine::new(Stale(missing));
        assert!(matches!(
            engine.verify_shared_unit(&unit, None),
            Err(VerifyError::IntegrityViolation(_))
        ));
        let target = target_from_shared_unit(unit.clone(), Vec::new());
        assert!(matches!(
            engine.verify_target(&target),
            Err(VerifyError::IntegrityViolation(_))
        ));
    }
}

#[test]
fn independent_scalar_constraints_guide_witness_and_counterexample_search() {
    let mut unit = make_rust_add_unit("result == x + 1");
    unit.contract.requires = vec!["x == 8765".into()];
    for (i, name) in ["y", "z", "w", "v", "u"].into_iter().enumerate() {
        let mut param = unit.parameters[0].clone();
        param.name = name.into();
        unit.parameters.push(param);
        unit.contract.requires.push(format!("{name} == {}", 90 + i));
    }
    let mut unit = unit.seal().unwrap();
    let artifacts = generate_shared_scalar_artifacts(&unit).unwrap();
    assert!(artifacts.antt_source.contains("admitted 8765 90 91 92 93 94"));
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
        let runner = contracts_antt::AnTTRunner::discover().unwrap();
        runner.verify_project(&artifacts.project).unwrap();
    }
    unit.contract.ensures = vec!["result == x".into()];
    let unit = unit.seal().unwrap();
    let cex = find_scalar_counterexample(&unit, None).unwrap().unwrap();
    assert_eq!(cex.arguments, [8765, 90, 91, 92, 93, 94]);
}

#[test]
fn signed_rust_comparisons_emit_sign_bit_xor_in_program_and_contract() {
    use contracts_frontend_rust::{
        ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, SharedContract, SharedExpr,
        SharedLanguage, SharedParameter, SharedType, SharedVerificationUnit, SourceLocation,
        SourceSpan, SHARED_IR_SCHEMA_VERSION, SHARED_IR_SEMANTICS,
    };

    let i32_ty = SharedType::Integer {
        bits: 32,
        signed: true,
        source_type: Some("i32".into()),
    };
    let bool_ty = SharedType::bool_type();
    let span = SourceSpan {
        begin: SourceLocation {
            file: "src/lib.rs".into(),
            line: 1,
            column: 1,
            offset: 0,
        },
        end: SourceLocation {
            file: "src/lib.rs".into(),
            line: 3,
            column: 1,
            offset: 40,
        },
    };
    let unit = SharedVerificationUnit {
        schema_version: SHARED_IR_SCHEMA_VERSION,
        semantics: SHARED_IR_SEMANTICS.into(),
        language: SharedLanguage::Rust,
        id: format!("rustc:{}", "b".repeat(64)),
        qualified_name: "demo::less_i32".into(),
        profile: "dev".into(),
        source: span,
        source_sha256: "a".repeat(64),
        parameters: vec![
            SharedParameter {
                name: "a".into(),
                ty: i32_ty.clone(),
                source_type: "i32".into(),
            },
            SharedParameter {
                name: "b".into(),
                ty: i32_ty.clone(),
                source_type: "i32".into(),
            },
        ],
        return_type: bool_ty.clone(),
        body: Some(SharedExpr::Binary {
            operator: "<".into(),
            left: Box::new(SharedExpr::Parameter {
                name: "a".into(),
                ty: i32_ty.clone(),
            }),
            right: Box::new(SharedExpr::Parameter {
                name: "b".into(),
                ty: i32_ty,
            }),
            ty: bool_ty.clone(),
            domain: ExprDomain {
                arithmetic: ArithmeticDomain::NonArithmetic,
                ty: bool_ty,
                overflow: OverflowMode::NotApplicable,
            },
            requires: Vec::new(),
            outcomes: vec![OutcomeKind::Normal],
        }),
        contract: SharedContract {
            annotation_status: AnnotationStatus::Ready,
            proof_status: ProofStatus::Unproved,
            requires: Vec::new(),
            ensures: vec!["result == (a < b)".into()],
            modifies: Vec::new(),
            invariants: Vec::new(),
            progress: None,
            assumptions: Vec::new(),
        },
        lifetime_extensions: BTreeMap::new(),
        fingerprint: String::new(),
    }
    .seal()
    .unwrap();

    let artifacts = generate_shared_scalar_artifacts(&unit).unwrap();
    assert!(
        artifacts
            .antt_program_term
            .contains("(less (xor_bits (parameter 0) (literal 2147483648)) (xor_bits (parameter 1) (literal 2147483648)))"),
        "program term must sign-flip i32 operands: {}",
        artifacts.antt_program_term
    );
    assert!(
        artifacts
            .antt_source
            .contains("(ltb (bit_xor p0 2147483648) (bit_xor p1 2147483648))"),
        "contract postcondition must sign-flip ToMath(i32) operands: {}",
        artifacts.antt_source
    );
    assert!(
        artifacts.antt_source.contains("grind (bit_laws,"),
        "signed comparison must invoke grind with bit_laws: {}",
        artifacts.antt_source
    );
}
