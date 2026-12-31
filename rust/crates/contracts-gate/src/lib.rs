//! Native Rust complete-coverage CI gate, bounded PR CI runner, and
//! consolidated table/Markdown/JSON/SARIF v2.1.0 renderers (`#296`).

pub mod ci;
pub mod controls;
pub mod error;
pub mod gate;
pub mod render;
pub mod scorecard;

pub use ci::{run_pr_ci, CiFinding, PrCiReport, PrCiRequest, CI_REPORT_KIND, CI_SCHEMA_VERSION};
pub use controls::{
    run_complete_coverage_controls, ControlCaseResult, ControlsReport, CONTROLS_REPORT_KIND,
    CONTROLS_SCHEMA_VERSION,
};
pub use error::GateError;
pub use gate::{
    evaluate_coverage_gate, load_profile_reports_file, seastar_declared_profiles,
    CoverageGateReport, CoverageGateRequest, GateAnnotationReadiness, GateBlocker,
    GateBoundaryAudit, GateImportedDependency, ProfileGateSummary, ProfileReportInput,
    ProfileReportTarget, ProfileReportsFile, GATE_REPORT_KIND, GATE_SCHEMA_VERSION,
    REQUIRED_SEASTAR_BOUNDARY_IDS, SEASTAR_DECLARED_PROFILES,
};
pub use render::{
    render_ci_human, render_ci_json, render_ci_markdown, render_ci_sarif, render_gate_json,
    render_gate_markdown, render_gate_sarif, render_gate_table,
};
pub use scorecard::{
    build_scorecard_from_reports, compare_scorecards, render_scorecard_json,
    render_scorecard_markdown, render_scorecard_table, BreadthMetrics, DepthMetrics,
    IntegrityMetrics, ProgressMetrics, ScorecardComparison, TrustMetrics, VcRefutationSummary,
    VerificationScorecard, SCORECARD_KIND, SCORECARD_SCHEMA_VERSION,
};
pub mod expectations;
