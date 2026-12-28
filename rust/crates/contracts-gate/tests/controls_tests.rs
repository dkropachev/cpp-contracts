use contracts_gate::{
    run_complete_coverage_controls, CONTROLS_REPORT_KIND, CONTROLS_SCHEMA_VERSION,
};
use contracts_schema::ProofStatus;

#[test]
fn native_complete_coverage_controls_pass_all_positive_and_negative_cases() {
    let report = run_complete_coverage_controls().expect("controls runner should not fail I/O");
    assert_eq!(report.schema_version, CONTROLS_SCHEMA_VERSION);
    assert_eq!(report.kind, CONTROLS_REPORT_KIND);
    assert!(!report.progress.discharged_by_safety);
    assert_eq!(report.progress.outcome, ProofStatus::Unproved);
    assert_eq!(report.report_sha256.len(), 64);

    let failures: Vec<_> = report
        .controls
        .iter()
        .filter(|c| !c.passed)
        .map(|c| format!("{}: {}", c.id, c.detail))
        .collect();
    assert!(
        report.passed && report.failed_controls == 0,
        "complete-coverage controls failed ({}/{}):\n{}",
        report.failed_controls,
        report.total_controls,
        failures.join("\n")
    );
    assert!(
        report.total_controls >= 11,
        "expected >= 11 control groups, got {}",
        report.total_controls
    );
    assert_eq!(report.passed_controls, report.total_controls);
}
