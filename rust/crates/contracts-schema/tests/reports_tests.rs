use contracts_schema::reports::{
    combine_reports, downgrade_outcome, outcome_rank, validate_report_value, ReportEnvelope,
    ReportKind, ReportProvenance, COMBINED_REPORT_KIND, REPORT_SCHEMA_VERSION,
};
use contracts_schema::{BoundaryVerdict, ProgressRecord, ProofStatus, SchemaError};
use serde_json::{json, Value};

fn base_progress(premises: &[&str]) -> ProgressRecord {
    ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: premises.iter().map(|s| (*s).to_string()).collect(),
    }
}

#[allow(clippy::too_many_arguments)]
fn make_envelope_json(
    kind: ReportKind,
    rev: Option<&str>,
    outcome: BoundaryVerdict,
    completed: bool,
    succeeded: bool,
    assumptions: &[&str],
    examined: &[&str],
    unexamined: &[&str],
    payload: Value,
) -> Value {
    let mut prov = ReportProvenance::new(format!("test-{}", kind.as_str()));
    prov.source_revision = rev.map(ToString::to_string);
    prov.declared_profiles = examined
        .iter()
        .chain(unexamined.iter())
        .map(|s| (*s).to_string())
        .collect();
    prov.examined_profiles = examined.iter().map(|s| (*s).to_string()).collect();
    prov.unexamined_profiles = unexamined.iter().map(|s| (*s).to_string()).collect();
    prov.external_assumptions = assumptions.iter().map(|s| (*s).to_string()).collect();
    prov.trusted_components = vec!["antt-dual-kernel".to_string()];

    let env = ReportEnvelope {
        schema_version: REPORT_SCHEMA_VERSION,
        kind,
        source_revision: rev.map(ToString::to_string),
        provenance: prov,
        outcome,
        progress: base_progress(&["scheduler:fair"]),
        completed,
        succeeded,
        payload,
    };
    serde_json::to_value(&env).unwrap()
}

#[test]
fn all_28_report_kinds_roundtrip_and_validate() {
    assert_eq!(ReportKind::ALL.len(), 28);
    let rev = "a".repeat(40);
    for &kind in ReportKind::ALL {
        assert_eq!(ReportKind::parse(kind.as_str()), Some(kind));
        let outcome = if kind.is_proof_kind() {
            BoundaryVerdict::Proved
        } else if kind == ReportKind::AbiLinkingBoundaryAssessment {
            BoundaryVerdict::Conditional
        } else {
            BoundaryVerdict::Unproved
        };
        let payload = match kind {
            ReportKind::AbiLinkingBoundaryAssessment => json!({"unconditional_proved": false}),
            ReportKind::VerificationIr => json!({"schema_version": 1, "semantics": "cpp-contracts.ir.v1"}),
            ReportKind::VerificationReplayBundle => json!({"bundle_sha256": "1".repeat(64)}),
            ReportKind::AnnotationCoverage => json!({"proof_status": "unproved", "annotation_completeness": "complete"}),
            _ => json!({}),
        };
        let val = make_envelope_json(
            kind,
            Some(&rev),
            outcome,
            true,
            true,
            &[],
            &["c++23-dev"],
            &[],
            payload,
        );
        let parsed = validate_report_value(&val)
            .unwrap_or_else(|e| panic!("kind `{kind}` failed validation: {e}"));
        assert_eq!(parsed.kind, kind);
        assert_eq!(parsed.schema_version, 1);
        assert!(!parsed.progress.discharged_by_safety);
    }
}

#[test]
fn combine_reports_aggregates_provenance_and_applies_conservative_lattice() {
    let rev = "b".repeat(40);
    let cov = make_envelope_json(
        ReportKind::AnnotationCoverage,
        Some(&rev),
        BoundaryVerdict::Unproved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({"proof_status": "unproved"}),
    );
    let verif = make_envelope_json(
        ReportKind::CheckedVerification,
        Some(&rev),
        BoundaryVerdict::Proved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({"functions": [{"annotation_status": "ready", "outcome": "proved"}]}),
    );

    // 1. Coverage + clean Proved verification -> Proved, progress still Unproved!
    let combined = combine_reports(&[cov.clone(), verif.clone()]).unwrap();
    assert_eq!(combined.schema_version, 1);
    assert_eq!(combined.kind, COMBINED_REPORT_KIND);
    assert_eq!(combined.source_revision.as_deref(), Some(rev.as_str()));
    assert_eq!(combined.overall_outcome, BoundaryVerdict::Proved);
    assert!(combined.completed);
    assert!(combined.succeeded);
    assert!(!combined.progress.discharged_by_safety);
    assert_eq!(combined.progress.outcome, ProofStatus::Unproved);
    assert_eq!(combined.report_count, 2);

    // 2. Coverage ALONE never promotes to Proved or Conditional!
    let cov_only = combine_reports(std::slice::from_ref(&cov)).unwrap();
    assert_eq!(cov_only.overall_outcome, BoundaryVerdict::Unproved);
    assert!(!cov_only.progress.discharged_by_safety);

    // 3. Attaching AbiLinkingBoundaryAssessment(Conditional) downgrades Proved -> Conditional.
    let abi = make_envelope_json(
        ReportKind::AbiLinkingBoundaryAssessment,
        Some(&rev),
        BoundaryVerdict::Conditional,
        true,
        true,
        &["c_ares_ffi_abi"],
        &["c++23-dev"],
        &[],
        json!({"unconditional_proved": false}),
    );
    let with_abi = combine_reports(&[cov.clone(), verif.clone(), abi]).unwrap();
    assert_eq!(with_abi.overall_outcome, BoundaryVerdict::Conditional);
    assert!(with_abi
        .provenance
        .external_assumptions
        .contains(&"c_ares_ffi_abi".to_string()));

    // 4. Attaching PreservationToCodegenBridge(Unproved) downgrades Proved -> Unproved.
    let bridge = make_envelope_json(
        ReportKind::PreservationToCodegenBridge,
        Some(&rev),
        BoundaryVerdict::Unproved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    let with_bridge = combine_reports(&[verif.clone(), bridge]).unwrap();
    assert_eq!(with_bridge.overall_outcome, BoundaryVerdict::Unproved);

    // 5. Attaching PreservationEvidenceSummary(propagates_unsupported=true) downgrades to Unsupported.
    let pres = make_envelope_json(
        ReportKind::PreservationEvidenceSummary,
        Some(&rev),
        BoundaryVerdict::Unsupported,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({"propagates_unsupported": true, "unsupported_constructs": ["inline-asm"]}),
    );
    let with_pres = combine_reports(&[verif.clone(), pres]).unwrap();
    assert_eq!(with_pres.overall_outcome, BoundaryVerdict::Unsupported);

    // 6. Violated beats Unsupported; ToolError beats Violated!
    let violated = make_envelope_json(
        ReportKind::SharedVerificationReport,
        Some(&rev),
        BoundaryVerdict::Violated,
        true,
        false,
        &[],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    let tool_err = make_envelope_json(
        ReportKind::SourceProofSuite,
        Some(&rev),
        BoundaryVerdict::ToolError,
        true,
        false,
        &[],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    let with_viol = combine_reports(&[verif.clone(), violated.clone()]).unwrap();
    assert_eq!(with_viol.overall_outcome, BoundaryVerdict::Violated);
    assert!(!with_viol.succeeded);

    let with_err = combine_reports(&[verif, violated, tool_err]).unwrap();
    assert_eq!(with_err.overall_outcome, BoundaryVerdict::ToolError);
    assert!(!with_err.succeeded);

    // Lattice rank monotonicity sanity check
    assert!(outcome_rank(BoundaryVerdict::ToolError) < outcome_rank(BoundaryVerdict::Violated));
    assert!(outcome_rank(BoundaryVerdict::Violated) < outcome_rank(BoundaryVerdict::Unsupported));
    assert!(outcome_rank(BoundaryVerdict::Unsupported) < outcome_rank(BoundaryVerdict::Unproved));
    assert!(outcome_rank(BoundaryVerdict::Unproved) < outcome_rank(BoundaryVerdict::Unexamined));
    assert!(outcome_rank(BoundaryVerdict::Unexamined) < outcome_rank(BoundaryVerdict::Conditional));
    assert!(outcome_rank(BoundaryVerdict::Conditional) < outcome_rank(BoundaryVerdict::Proved));
    assert_eq!(
        downgrade_outcome(BoundaryVerdict::Proved, BoundaryVerdict::Unexamined),
        BoundaryVerdict::Unexamined
    );
}

#[test]
fn adversarial_negative_controls_fail_closed() {
    let rev_a = "a".repeat(40);
    let rev_b = "b".repeat(40);

    // 1. Reject legacy multi-version schema_version (v2, v4, v5, v6)
    for bad_ver in [0, 2, 4, 5, 6] {
        let mut ir = make_envelope_json(
            ReportKind::VerificationIr,
            Some(&rev_a),
            BoundaryVerdict::Unproved,
            true,
            true,
            &[],
            &["c++23-dev"],
            &[],
            json!({}),
        );
        ir["schema_version"] = json!(bad_ver);
        assert!(matches!(validate_report_value(&ir), Err(SchemaError::Validation(_))));
    }

    // 2. Reject mismatched cross-stage source_revision in combine_reports
    let r1 = make_envelope_json(
        ReportKind::AnnotationCoverage,
        Some(&rev_a),
        BoundaryVerdict::Unproved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    let r2 = make_envelope_json(
        ReportKind::CheckedVerification,
        Some(&rev_b),
        BoundaryVerdict::Proved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    let err = combine_reports(&[r1, r2]).unwrap_err();
    assert!(err.to_string().contains("source_revision"), "err={err}");

    // 3. Reject annotation-coverage promoting outcome to Proved or Conditional
    for promoted in [BoundaryVerdict::Proved, BoundaryVerdict::Conditional] {
        let bad_cov = make_envelope_json(
            ReportKind::AnnotationCoverage,
            Some(&rev_a),
            promoted,
            true,
            true,
            &[],
            &["c++23-dev"],
            &[],
            json!({}),
        );
        assert!(validate_report_value(&bad_cov).is_err());
    }

    // 4. Reject progress.discharged_by_safety == true (both envelope & nested payload!)
    let mut bad_prog = make_envelope_json(
        ReportKind::CheckedVerification,
        Some(&rev_a),
        BoundaryVerdict::Proved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    bad_prog["progress"]["discharged_by_safety"] = json!(true);
    assert!(validate_report_value(&bad_prog).is_err());

    let bad_nested_prog = make_envelope_json(
        ReportKind::SourceProofSuite,
        Some(&rev_a),
        BoundaryVerdict::Proved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({"progress": {"discharged_by_safety_suite": true}}),
    );
    assert!(validate_report_value(&bad_nested_prog).is_err());

    // 5. Reject differential/runtime traces certifying correspondence or promoting proof_status
    let bad_trace = make_envelope_json(
        ReportKind::SourceProofSuite,
        Some(&rev_a),
        BoundaryVerdict::Conditional,
        true,
        true,
        &["ext"],
        &["c++23-dev"],
        &[],
        json!({"differential_traces": {"certifies_correspondence": true, "proof_status": "unproved"}}),
    );
    assert!(validate_report_value(&bad_trace).is_err());

    let bad_trace_ps = make_envelope_json(
        ReportKind::AsyncSuiteAssessment,
        Some(&rev_a),
        BoundaryVerdict::Conditional,
        true,
        true,
        &["ext"],
        &["c++23-dev"],
        &[],
        json!({"trace_supplement": {"certifies_correspondence": false, "proof_status": "proved"}}),
    );
    assert!(validate_report_value(&bad_trace_ps).is_err());

    // 6. Reject empty provenance.generator
    let mut empty_prov = make_envelope_json(
        ReportKind::ContractLint,
        Some(&rev_a),
        BoundaryVerdict::Unproved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    empty_prov["provenance"]["generator"] = json!("   ");
    assert!(validate_report_value(&empty_prov).is_err());

    // 7. Reject Proved with active external assumptions or unexamined profiles
    let proved_with_assump = make_envelope_json(
        ReportKind::CheckedVerification,
        Some(&rev_a),
        BoundaryVerdict::Proved,
        true,
        true,
        &["os_fairness"],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    assert!(validate_report_value(&proved_with_assump).is_err());

    let proved_with_unexam = make_envelope_json(
        ReportKind::CheckedVerification,
        Some(&rev_a),
        BoundaryVerdict::Proved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &["c++26-release"],
        json!({}),
    );
    assert!(validate_report_value(&proved_with_unexam).is_err());

    // 8. Reject pending annotation promoted to proved inside payload
    let pending_promoted = make_envelope_json(
        ReportKind::SharedVerificationReport,
        Some(&rev_a),
        BoundaryVerdict::Conditional,
        true,
        true,
        &["a"],
        &["c++23-dev"],
        &[],
        json!({"functions": [{"annotation_status": "pending", "outcome": "proved"}]}),
    );
    assert!(validate_report_value(&pending_promoted).is_err());

    // 9. Reject incomplete report claiming succeeded=true or Proved
    let incomplete_ok = make_envelope_json(
        ReportKind::CheckedVerification,
        Some(&rev_a),
        BoundaryVerdict::Unproved,
        false,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    assert!(validate_report_value(&incomplete_ok).is_err());

    // 10. Reject empty combine_reports
    assert!(combine_reports(&[]).is_err());

    // 11. Unexamined profile across combined reports blocks Proved/Conditional
    let verif_dev = make_envelope_json(
        ReportKind::CheckedVerification,
        Some(&rev_a),
        BoundaryVerdict::Proved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &[],
        json!({}),
    );
    let cov_partial = make_envelope_json(
        ReportKind::AnnotationCoverage,
        Some(&rev_a),
        BoundaryVerdict::Unproved,
        true,
        true,
        &[],
        &["c++23-dev"],
        &["c++26-release"],
        json!({}),
    );
    let combined_partial = combine_reports(&[verif_dev, cov_partial]).unwrap();
    assert_eq!(combined_partial.overall_outcome, BoundaryVerdict::Unexamined);
    assert_eq!(
        combined_partial.provenance.unexamined_profiles,
        vec!["c++26-release".to_string()]
    );
}
