use contracts_antt::{
    audit_antt_source, AnTTCheckSummary, AnTTCoreSummary, AnTTError, AnTTProjectInput, AnTTReceipt,
    AnTTToolIdentity, DualKernelVerdict, ModuleCheckLine, OanttReceiptEntry, ANTT_RECEIPT_KIND,
    ANTT_RECEIPT_SCHEMA_VERSION,
};
use contracts_boundaries::load_registry;
use contracts_schema::{sha256_bytes, AnnotationStatus, ProgressRecord, ProofStatus};
use contracts_verify::{
    builtin_suite_targets, canonical_async_premises, canonical_domain_target,
    classify_with_boundaries, emit_antt_project, validate_target_verdict, ActiveBoundary,
    AnTTExecutor, AsyncProgressReport, AsyncProgressSpec, DomainFamily, InternalDependency,
    MutationOutcome, MutationSuite, ObligationSpec, PremiseCategory, ProgressObligationKind,
    SchedulingPremise, TargetVerdict, VerificationDomain, VerificationEngine, VerificationReceipt,
    VerifyError,
};
use std::collections::BTreeMap;
use std::path::PathBuf;

/// Deterministic strict mock executor for host unit tests:
/// - Runs real `audit_antt_source` (failing closed on axioms/holes!)
/// - Rejects mutated/broken postconditions (detecting altered expected values in emitted source)
/// - Produces cryptographically valid `AnTTReceipt`s for valid constructive projects
struct StrictMockExecutor;

impl AnTTExecutor for StrictMockExecutor {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        let mut input_digests = BTreeMap::new();
        for (rel, content) in &project.files {
            audit_antt_source(content).map_err(|diagnostics| AnTTError::ConstructiveAuditFailed {
                summary: diagnostics
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; "),
                diagnostics,
            })?;
            // Simulate real AnTT type-check rejection for known mutated obligations in unit tests:
            if content.contains(") 31) ≡ true")
                || content.contains("(guard (literal 0)")
                || content.contains("eqb (final_mem 4) 8")
            {
                return Err(AnTTError::ElaborationFailed {
                    exit_code: Some(1),
                    reason: "mock type mismatch: refl does not inhabit falsified equation"
                        .to_string(),
                    stdout: "src/Lib.antt: 0 declaration(s) admitted, 1 rejected, 0 with holes"
                        .to_string(),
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
                sha256: sha256_bytes(b"ATB2MOCK"),
                body_len: 8,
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
                antt_version: "antt 0.0.0 (strict-mock)".to_string(),
                antt_sha256: sha256_bytes(b"mock-antt"),
                antt_core_sha256: sha256_bytes(b"mock-antt-core"),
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
                items_checked: 10,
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

/// Intentionally broken executor that rubber-stamps everything (negative control for MutationSuite!).
struct RubberStampExecutor;

impl AnTTExecutor for RubberStampExecutor {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        let mut oantt_digests = BTreeMap::new();
        oantt_digests.insert(
            "rubber.oantt".to_string(),
            OanttReceiptEntry {
                module: project.project_name.clone(),
                format_version: 98,
                sha256: sha256_bytes(b"ATB2RUBBER"),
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
            input_digests: BTreeMap::new(),
            library_digests: BTreeMap::new(),
            oantt_digests,
            tools: AnTTToolIdentity {
                antt_version: "rubber".to_string(),
                antt_sha256: sha256_bytes(b"r"),
                antt_core_sha256: sha256_bytes(b"rc"),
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
                items_checked: 1,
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

#[test]
fn all_22_domains_emit_constructive_antt_and_verify_with_proper_classification() {
    let targets = builtin_suite_targets("all").unwrap();
    assert_eq!(targets.len(), 22);

    // Every emitted AnTT file across all 22 domains must pass constructive subset audit!
    for target in &targets {
        let proj = emit_antt_project(target).unwrap();
        assert!(!proj.shown_theorems.is_empty());
        for (rel, src) in &proj.files {
            audit_antt_source(src).unwrap_or_else(|diags| {
                panic!(
                    "emitted file `{rel}` for domain `{}` failed constructive audit: {diags:?}",
                    target.domain
                )
            });
        }
    }

    let engine = VerificationEngine::new(StrictMockExecutor);
    let receipt = engine.verify_suite("all", "host-unit", None).unwrap();
    assert!(receipt.verify_integrity().is_ok());
    assert!(receipt.passed());
    assert_eq!(receipt.target_count, 22);
    // Overall status MUST be `Conditional` because External (#219 boundary) and AsyncConditionalProgress are conditional!
    assert_eq!(receipt.overall_status, ProofStatus::Conditional);

    for v in &receipt.verdicts {
        assert!(!v.progress.discharged_by_safety);
        if v.domain == VerificationDomain::External {
            assert_eq!(v.proof_status, ProofStatus::Conditional);
            assert!(!v.active_boundaries.is_empty());
        } else if v.domain == VerificationDomain::AsyncConditionalProgress {
            assert_eq!(v.proof_status, ProofStatus::Conditional);
            assert_eq!(v.progress.outcome, ProofStatus::Conditional);
            let ap = v.async_progress.as_ref().unwrap();
            assert!(!ap.discharged_by_safety);
            assert!(!ap.inferred_from_safety);
            assert!(ap.missing_categories.is_empty());
            assert!(ap.checked);
        } else if v.family == DomainFamily::Asynchronous {
            // Async safety proofs NEVER discharge progress!
            assert_eq!(v.proof_status, ProofStatus::Proved);
            assert_eq!(v.progress.outcome, ProofStatus::Unproved);
            let ap = v.async_progress.as_ref().unwrap();
            assert!(!ap.checked);
            assert!(!ap.discharged_by_safety);
        } else {
            assert_eq!(v.proof_status, ProofStatus::Proved);
            assert_eq!(v.progress.outcome, ProofStatus::Unproved);
        }
    }

    // Verify all output renderers produce deterministic structured output.
    assert!(receipt.to_canonical_json().unwrap().contains("receipt_sha256"));
    assert!(receipt.to_human_text().contains("contracts verify"));
    assert!(receipt.to_markdown().contains("# Contracts Verification Report"));
    let sarif = receipt.to_sarif();
    assert_eq!(sarif["version"], "2.1.0");
    assert_eq!(sarif["runs"][0]["results"].as_array().unwrap().len(), 22);

    // Tampering with receipt fails integrity verification.
    let mut tampered = receipt.clone();
    tampered.overall_status = ProofStatus::Proved;
    assert!(tampered.verify_integrity().is_err());
}

#[test]
fn boundary_registry_caps_verdict_at_conditional_and_rejects_promotion() {
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("contracts-boundaries/tests/fixtures/seastar-boundaries.toml");
    let root = fixture.parent().unwrap();
    let (registry, _) = load_registry(&fixture, root, false).unwrap();

    // Pick a source path covered by the Seastar boundary registry (`whole-file` source entry).
    let whole_file_entry = registry
        .entries
        .iter()
        .find(|e| e.sources.iter().any(|s| s.scope == "whole-file"))
        .expect("seastar registry has whole-file entries");
    let matched_path = whole_file_entry
        .sources
        .iter()
        .find(|s| s.scope == "whole-file")
        .unwrap()
        .path
        .clone();
    let mut target = canonical_domain_target(VerificationDomain::Scalar);
    target.source_file = matched_path;

    let engine = VerificationEngine::new(StrictMockExecutor)
        .with_boundaries(registry, root.to_path_buf());
    let verdict = engine.verify_target(&target).unwrap();
    assert!(!verdict.active_boundaries.is_empty());
    assert_eq!(verdict.proof_status, ProofStatus::Conditional);

    // A batch shares the registry rules, but each target still gets its own ordered matches.
    let mut pending = target.clone();
    pending.annotation_status = AnnotationStatus::Pending;
    pending.active_boundaries = verdict.active_boundaries.clone();
    pending.active_boundaries[0].reason = "explicit boundary takes precedence".into();
    let mut blocked = target.clone();
    blocked.source_file = "unrelated.cpp".into();
    blocked.internal_dependencies.push(InternalDependency {
        target_id: "internal::callee".into(),
        verified: false,
        used_as_axiom: false,
    });
    target.annotation_status = AnnotationStatus::Pending;
    let targets = [pending, blocked, target];
    let batch = engine.verify_targets("boundary", "unit", &targets).unwrap();
    assert_eq!(
        batch.verdicts[0].active_boundaries,
        targets[0].active_boundaries
    );
    assert_eq!(
        batch.verdicts[1],
        engine.verify_target(&targets[1]).unwrap()
    );
    assert_eq!(
        batch.verdicts[2].active_boundaries,
        verdict.active_boundaries
    );
    batch.verify_integrity().unwrap();

    // Explicitly verify classify_with_boundaries caps Proved -> Conditional, never upgrades Violated.
    assert_eq!(
        classify_with_boundaries(ProofStatus::Proved, &verdict.active_boundaries),
        ProofStatus::Conditional
    );
    assert_eq!(
        classify_with_boundaries(ProofStatus::Violated, &verdict.active_boundaries),
        ProofStatus::Violated
    );

    // Attempting to forge ProofStatus::Proved with active boundaries fails validation closed!
    let mut forged = verdict.clone();
    forged.proof_status = ProofStatus::Proved;
    assert!(matches!(
        validate_target_verdict(&forged),
        Err(VerifyError::BoundaryPromotionForbidden { .. })
    ));
}

#[test]
fn enforces_annotation_proof_separation_internal_axioms_and_async_progress_invariants() {
    let engine = VerificationEngine::new(StrictMockExecutor);

    // 1. AnnotationStatus::Pending NEVER reaches Proved/Conditional.
    let mut pending = canonical_domain_target(VerificationDomain::Scalar);
    pending.annotation_status = AnnotationStatus::Pending;
    let pv = engine.verify_target(&pending).unwrap();
    assert_eq!(pv.annotation_status, AnnotationStatus::Pending);
    assert_eq!(pv.proof_status, ProofStatus::Unproved);

    // 2. Internal dependency `used_as_axiom = true` rejected fail-closed.
    let mut axiom_dep = canonical_domain_target(VerificationDomain::Scalar);
    axiom_dep.internal_dependencies.push(InternalDependency {
        target_id: "internal::callee".to_string(),
        verified: false,
        used_as_axiom: true,
    });
    assert!(matches!(
        engine.verify_target(&axiom_dep),
        Err(VerifyError::InternalAxiomForbidden { .. })
    ));

    // 3. Unverified internal dependency (not marked axiom) stays Unproved.
    let mut unverified_dep = canonical_domain_target(VerificationDomain::Scalar);
    unverified_dep.internal_dependencies.push(InternalDependency {
        target_id: "internal::callee".to_string(),
        verified: false,
        used_as_axiom: false,
    });
    let uv = engine.verify_target(&unverified_dep).unwrap();
    assert_eq!(uv.proof_status, ProofStatus::Unproved);

    // 4. Async conditional progress missing a premise category stays Unproved!
    let mut partial_progress = canonical_domain_target(VerificationDomain::AsyncConditionalProgress);
    partial_progress.async_progress = Some(AsyncProgressSpec {
        obligation: ProgressObligationKind::EventualCompletion,
        premises: vec![SchedulingPremise {
            category: PremiseCategory::Fairness,
            statement: "fair polling".to_string(),
            scope: "scheduler".to_string(),
        }],
    });
    let ppv = engine.verify_target(&partial_progress).unwrap();
    assert_eq!(ppv.proof_status, ProofStatus::Unproved);
    assert_eq!(ppv.progress.outcome, ProofStatus::Unproved);
    assert!(!ppv.progress.discharged_by_safety);

    // 5. Premise leakage into safety boundary assumptions is rejected fail-closed!
    let mut leaked = canonical_domain_target(VerificationDomain::AsyncConditionalProgress);
    let first_premise = canonical_async_premises()[0].statement.clone();
    leaked.active_boundaries.push(ActiveBoundary {
        boundary_id: "leak".to_string(),
        category: "scheduler".to_string(),
        reason: "leaked".to_string(),
        assumption_text: first_premise,
    });
    assert!(matches!(
        engine.verify_target(&leaked),
        Err(VerifyError::ProgressSeparation(_))
    ));

    // 6. Direct forged verdict with `progress.discharged_by_safety = true` fails closed!
    let forged = TargetVerdict {
        unwind_path: None,
        target_id: "forged".to_string(),
        qualified_name: "forged".to_string(),
        source_file: "src/f.cc".to_string(),
        domain: VerificationDomain::Scalar,
        family: DomainFamily::Verification,
        annotation_status: AnnotationStatus::Ready,
        proof_status: ProofStatus::Proved,
        theorem_names: vec![],
        active_boundaries: vec![],
        progress: ProgressRecord {
            outcome: ProofStatus::Proved,
            discharged_by_safety: true,
            premises: vec![],
        },
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: None,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic: None,
    };
    assert!(matches!(
        validate_target_verdict(&forged),
        Err(VerifyError::SafetyCannotDischargeProgress)
    ));
}

#[test]
fn mutation_suite_kills_all_mutants_with_strict_engine_and_detects_survivors_with_broken_engine() {
    // 1. Strict engine kills all 12 negative controls -> passed == true.
    let strict_engine = VerificationEngine::new(StrictMockExecutor);
    let suite = MutationSuite::default();
    let report = suite.run(&strict_engine).unwrap();
    assert!(report.verify_integrity().is_ok());
    assert!(report.passed, "expected all mutants killed:\n{}", report.to_human_text());
    assert_eq!(report.total_count, 12);
    assert_eq!(report.killed_count, 12);
    assert_eq!(report.survived_count, 0);

    // 2. Broken rubber-stamp engine allows prover mutants to survive -> passed == false!
    let broken_engine = VerificationEngine::new(RubberStampExecutor);
    let broken_report = suite.run(&broken_engine).unwrap();
    assert!(!broken_report.passed, "rubber-stamp engine MUST fail the mutation suite!");
    assert!(broken_report.survived_count >= 5);
    assert!(broken_report
        .cases
        .iter()
        .any(|c| c.outcome == MutationOutcome::Survived));

    // 3. Deterministic seeding & allowed suites (`all`, `prover`, `invariants`) pass with valid SHA-256.
    let seeded = MutationSuite::new("all", 42, None).run(&strict_engine).unwrap();
    assert!(seeded.passed);
    assert_eq!(seeded.total_count, 12);
    assert!(seeded.verify_integrity().is_ok());

    let prover_only = MutationSuite::new("prover", 0, None).run(&strict_engine).unwrap();
    assert!(prover_only.passed);
    assert_eq!(prover_only.total_count, 5);

    let inv_only = MutationSuite::new("invariants", 0, None).run(&strict_engine).unwrap();
    assert!(inv_only.passed);
    assert_eq!(inv_only.total_count, 7);

    // 4. Unknown mutation suite name fails closed with `UnknownSuite`!
    assert!(matches!(
        MutationSuite::new("bogus-suite", 0, None).run(&strict_engine),
        Err(VerifyError::UnknownSuite(_))
    ));
}

/// Executor that always fails with a toolchain I/O error (proves MutationSuite NEVER returns false-green!).
struct BrokenToolchainExecutor;

impl AnTTExecutor for BrokenToolchainExecutor {
    fn execute(&self, _project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        Err(AnTTError::Toolchain("simulated missing antt binary".to_string()))
    }
}

/// Executor returning a syntactically valid receipt whose verdict is `Rejected`.
struct RejectedReceiptExecutor;

impl AnTTExecutor for RejectedReceiptExecutor {
    fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        let mut receipt = StrictMockExecutor.execute(project)?;
        receipt.verdict = DualKernelVerdict::Rejected;
        receipt.receipt_sha256 = receipt.compute_sha256()?;
        Ok(receipt)
    }
}

#[test]
fn corrupt_nested_receipts_are_rejected_at_each_input_boundary() {
    struct CorruptExecutor(DualKernelVerdict);

    impl AnTTExecutor for CorruptExecutor {
        fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
            let mut receipt = StrictMockExecutor.execute(project)?;
            receipt.verdict = self.0;
            receipt.tools.antt_version.push_str("-tampered");
            Ok(receipt)
        }
    }

    let target = canonical_domain_target(VerificationDomain::Scalar);
    for outcome in [
        DualKernelVerdict::Passed,
        DualKernelVerdict::Rejected,
        DualKernelVerdict::ToolError,
    ] {
        let engine = VerificationEngine::new(CorruptExecutor(outcome));
        assert!(matches!(
            engine.verify_target(&target),
            Err(VerifyError::AnTT(AnTTError::ReceiptIntegrity(_)))
        ));
    }

    let engine = VerificationEngine::new(RejectedReceiptExecutor);
    let mut batch = engine.verify_targets("one", "unit", &[target]).unwrap();
    let verdict = &mut batch.verdicts[0];
    let receipt = verdict.antt_receipt.as_mut().unwrap();
    receipt.tools.antt_version.push_str("-tampered");
    assert!(validate_target_verdict(verdict).is_err());
    assert!(VerificationReceipt::build("one", "unit", vec![verdict.clone()]).is_err());
    batch.receipt_sha256 = batch.compute_sha256().unwrap();
    assert!(batch.verify_integrity().is_err());
}

#[test]
fn review1_adversarial_soundness_broken_toolchain_deserialization_and_receipt_counters() {
    // 1. Broken toolchain MUST fail `MutationSuite::run` with Err (never false-green PASSED!).
    let broken_engine = VerificationEngine::new(BrokenToolchainExecutor);
    assert!(matches!(
        MutationSuite::new("all", 0, None).run(&broken_engine),
        Err(VerifyError::IntegrityViolation(_))
    ));
    assert!(matches!(
        MutationSuite::new("prover", 0, None).run(&broken_engine),
        Err(VerifyError::IntegrityViolation(_))
    ));

    // 2. Domain/obligation mismatch in `emit_antt_project` fails closed.
    let mut mismatched = canonical_domain_target(VerificationDomain::Scalar);
    mismatched.obligation = ObligationSpec::LoopInvariant {
        fuel: 2,
        init_counter: 0,
        limit: 1,
        expected_final: 1,
    };
    assert!(matches!(
        emit_antt_project(&mismatched),
        Err(VerifyError::IntegrityViolation(_))
    ));

    // 3. `DualKernelVerdict::Rejected` receipt MUST NOT produce `ProofStatus::Proved`.
    let rej_engine = VerificationEngine::new(RejectedReceiptExecutor);
    let scalar = canonical_domain_target(VerificationDomain::Scalar);
    let rej_verdict = rej_engine.verify_target(&scalar).unwrap();
    assert_eq!(rej_verdict.proof_status, ProofStatus::Violated);

    // 4. AsyncConditionalProgress without `async_progress` preserves `Violated` / `ToolError` (never masks as Unproved).
    let mut async_no_spec = canonical_domain_target(VerificationDomain::AsyncConditionalProgress);
    async_no_spec.async_progress = None;
    let av = rej_engine.verify_target(&async_no_spec).unwrap();
    assert_eq!(av.proof_status, ProofStatus::Violated);

    // 5. `validate_target_verdict` rejects missing `antt_receipt` on `Proved`, rejects
    //    `progress.outcome == Proved` on async targets or with premises, and permits Tier 0
    //    synchronous `Proved` termination when `discharged_by_safety == false` and `premises` is empty.
    let strict_engine = VerificationEngine::new(StrictMockExecutor);
    let mut valid_v = strict_engine.verify_target(&scalar).unwrap();
    let mut no_receipt = valid_v.clone();
    no_receipt.antt_receipt = None;
    assert!(validate_target_verdict(&no_receipt).is_err());

    let mut async_v = strict_engine
        .verify_target(&canonical_domain_target(
            VerificationDomain::AsyncConditionalProgress,
        ))
        .unwrap();
    async_v.progress.outcome = ProofStatus::Proved;
    assert!(validate_target_verdict(&async_v).is_err());

    let mut with_premise = valid_v.clone();
    with_premise.progress.outcome = ProofStatus::Proved;
    with_premise.progress.premises = vec!["runnable_eventually_polled".to_string()];
    assert!(validate_target_verdict(&with_premise).is_err());

    valid_v.progress.outcome = ProofStatus::Proved;
    assert!(validate_target_verdict(&valid_v).is_ok());

    // 6. Custom `Deserialize` fails closed on `InternalDependency { used_as_axiom: true }`,
    //    invalid `AsyncProgressReport` (e.g. `status: "proved"` or wrong `covered_categories`),
    //    and invalid `TargetVerdict` (missing receipt on proved verdict).
    let bad_dep = serde_json::json!({
        "target_id": "x",
        "verified": false,
        "used_as_axiom": true
    });
    assert!(serde_json::from_value::<InternalDependency>(bad_dep).is_err());

    let bad_ap = serde_json::json!({
        "status": "proved",
        "obligation": "eventual-completion",
        "premises": [],
        "covered_categories": [],
        "missing_categories": ["fairness", "message_delivery", "producer_completion", "cancellation_policy"],
        "checked": false,
        "discharged_by_safety": false,
        "inferred_from_safety": false,
        "safety_upgraded_by_progress_assumptions": false
    });
    assert!(serde_json::from_value::<AsyncProgressReport>(bad_ap).is_err());

    let bad_ap_cats = serde_json::json!({
        "status": "conditional",
        "obligation": "eventual-completion",
        "premises": [],
        "covered_categories": ["fairness", "message_delivery", "producer_completion", "cancellation_policy"],
        "missing_categories": [],
        "checked": true,
        "discharged_by_safety": false,
        "inferred_from_safety": false,
        "safety_upgraded_by_progress_assumptions": false
    });
    assert!(serde_json::from_value::<AsyncProgressReport>(bad_ap_cats).is_err());

    let no_receipt_json = serde_json::to_value(&no_receipt).unwrap();
    assert!(serde_json::from_value::<TargetVerdict>(no_receipt_json).is_err());

    // 7. `VerificationReceipt::verify_integrity()` rejects falsified counters even if `receipt_sha256` is recomputed!
    let mut rec = strict_engine.verify_suite("scalar", "test", None).unwrap();
    rec.proved_count = 999;
    rec.receipt_sha256 = rec.compute_sha256().unwrap();
    assert!(rec.verify_integrity().is_err());

    let mut rec_bad_manifest = strict_engine.verify_suite("scalar", "test", None).unwrap();
    rec_bad_manifest.library_manifest_sha256 = "not-hex".to_string();
    rec_bad_manifest.receipt_sha256 = rec_bad_manifest.compute_sha256().unwrap();
    assert!(rec_bad_manifest.verify_integrity().is_err());

    // 8. `MutationReport::verify_integrity()` rejects falsified `killed_count`/`passed` even with recomputed SHA-256!
    let mut mrep = MutationSuite::new("invariants", 0, None)
        .run(&strict_engine)
        .unwrap();
    mrep.cases[0].outcome = MutationOutcome::Survived;
    // Keep falsified counts (`survived_count = 0`, `passed = true`) and recompute hash -> MUST STILL FAIL!
    mrep.report_sha256 = mrep.compute_sha256().unwrap();
    assert!(mrep.verify_integrity().is_err());
}

#[test]
fn adversarial_raw_axiom_and_hole_targets_fail_closed_in_engine() {
    let engine = VerificationEngine::new(StrictMockExecutor);
    let mut bad = canonical_domain_target(VerificationDomain::Scalar);
    bad.obligation = ObligationSpec::RawAdversarial {
        source_override: "postulate evil : Type 0\n".to_string(),
        theorem_name: "obligations.evil".to_string(),
    };
    let v = engine.verify_target(&bad).unwrap();
    assert_eq!(v.proof_status, ProofStatus::ToolError);
    assert!(v.diagnostic.as_deref().unwrap_or("").contains("postulate"));
}
