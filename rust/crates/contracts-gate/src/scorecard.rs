//! Six-axis verification coverage scorecard builder, baseline comparator,
//! and Markdown / table / JSON renderers (`docs/verification-metrics.md`).
//!
//! Language-agnostic across C++ (Seastar) and Rust (`scylla-rust-driver`)
//! verification reports. Strictly fail-closed on:
//! - `progress.discharged_by_safety == true`,
//! - `allow_axioms_used == true` or `allow_holes_used == true`,
//! - `unconditional_proved == true` under active `#219` boundaries.

mod adequacy;
pub mod rust;
pub use adequacy::ExpectationCoverage;
use crate::GateError;
use contracts_schema::{canonical_json_sha256, to_pretty_canonical_json_string};
use contracts_sidecar::{SpecProvenanceSummary, SpecRichnessSummary};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const SCORECARD_SCHEMA_VERSION: u32 = 1;
pub const SCORECARD_KIND: &str = "verification-coverage-scorecard";

/// Axis 1 — Breadth: target inventory and profile/config matrix coverage.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BreadthMetrics {
    pub total_targets: usize,
    pub implemented_definitions: usize,
    pub checked_targets: usize,
    pub missing_targets: usize,
    pub inventory_coverage_pct: f64,
    pub definition_coverage_pct: f64,
    pub declared_profiles: usize,
    pub examined_profiles: usize,
    pub unexamined_profiles: usize,
}

/// Axis 2 — Depth (Proof Pyramid L0–L4): never averages weak and strong proofs.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DepthMetrics {
    pub l0_declaration_only: usize,
    pub l1_exits: usize,
    pub l1_ownership: usize,
    pub l1_source_safety: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub l2_spec_richness: Option<SpecRichnessSummary>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub l2_concrete_implementable_pct: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub l2_provenance: Option<SpecProvenanceSummary>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub independent_spec_ratio: Option<f64>,
    pub l3_source_contracts: usize,
    #[serde(default)]
    pub l3_structural_ast_audits: usize,
    #[serde(default)]
    pub l3_semantic_vc_proved: usize,
    #[serde(default)]
    pub unlowered_clause_count: usize,
    pub l3_member_equations: usize,
    pub l3_finite_decisions: usize,
    pub l4_source_and_preservation: usize,
    pub l4_preservation_only: usize,
    pub l4_production_projections: usize,
    pub l4_matrix_pilots: usize,
    pub l4_matrix_replayed_receipts: usize,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub l4_matrix_extra_checks: BTreeMap<String, usize>,
}

/// Axis 3 — Liveness & Progress (strictly independent of safety).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProgressMetrics {
    pub discharged_by_safety: bool,
    pub tier0_and_tier1_progress_facts: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tier0_per_profile_min: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tier1_per_profile_min: Option<usize>,
    pub tier2_protocols: usize,
    pub tier2_omission_lassos: usize,
    pub tier2_antt_theorems: usize,
}

/// Axis 4 — Trust & Closure Surface.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TrustMetrics {
    pub allow_axioms_used: bool,
    pub allow_holes_used: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub closure_closed_acyclic_min: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub closure_closed_well_founded_min: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub closure_closed_concurrent_protocol_min: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub closure_ratio_pct: Option<f64>,
    pub boundary_entry_count: usize,
    pub unverified_tcb_boundaries: usize,
    pub specification_premises: usize,
    pub boundary_violation_count: usize,
    #[serde(default)]
    pub imported_verified_dependencies: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub residual_dependency_boundaries: Vec<String>,
    pub proved_pure_targets: usize,
    pub conditional_tcb_targets: usize,
    #[serde(default)]
    pub unwind_allowed_targets: usize,
    #[serde(default)]
    pub public_api_unwind_targets: usize,
    #[serde(default)]
    pub anti_masking_warning_count: usize,
    #[serde(default)]
    pub missing_error_source_count: usize,
    pub unconditional_proved: bool,
    pub overall_verdict: String,
    pub whole_project_complete: bool,
}

/// Summary of a paired `(buggy, fixed)` VC refutation benchmark (`Issue #635`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VcRefutationSummary {
    pub suite_name: String,
    pub total: usize,
    pub buggy_refuted: usize,
    pub fixed_verified: usize,
    pub vc_bug_refutation_rate: f64,
    pub fixed_pass_rate: f64,
    #[serde(default)]
    pub dual_kernel_verified_cases: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub report_fingerprint: Option<String>,
}

/// Axis 5 — Integrity & CI Sustainability.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IntegrityMetrics {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub replay_equivalent: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub warm_cache_hit_rate: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cold_elapsed_ms: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub warm_elapsed_ms: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cold_peak_memory_kib: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub warm_peak_memory_kib: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub all_timing_and_memory_budgets_passed: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vc_bug_refutation_rate: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vc_benchmark_cases_refuted: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vc_benchmark_cases_total: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vc_refutation_summary: Option<VcRefutationSummary>,
}

/// Sealed 6-axis verification coverage scorecard.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationScorecard {
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub rust_profiles: BTreeMap<String, rust::RustProfile>,
    pub expectation_coverage: ExpectationCoverage,
    pub adequacy: contracts_schema::expectations::Adequacy,
    pub schema_version: u32,
    pub kind: String,
    pub project_name: String,
    pub language: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_revision: Option<String>,
    pub breadth: BreadthMetrics,
    pub depth: DepthMetrics,
    pub progress: ProgressMetrics,
    pub trust: TrustMetrics,
    pub integrity: IntegrityMetrics,
    pub fingerprint: String,
}

/// Signed delta comparison against a baseline scorecard.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScorecardComparison {
    pub baseline_fingerprint: String,
    pub checked_targets_delta: isize,
    pub l1_exits_delta: isize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub l2_concrete_functional_delta: Option<isize>,
    pub l3_source_contracts_delta: isize,
    #[serde(default)]
    pub unlowered_clause_count_delta: isize,
    pub l4_source_and_preservation_delta: isize,
    pub l4_production_projections_delta: isize,
    pub progress_facts_delta: isize,
    pub tier2_protocols_delta: isize,
    pub tier2_omission_lassos_delta: isize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub closure_closed_acyclic_min_delta: Option<isize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub closure_closed_well_founded_min_delta: Option<isize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub closure_closed_concurrent_protocol_min_delta: Option<isize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vc_bug_refutation_rate_delta: Option<f64>,
    pub regressions: Vec<String>,
    pub passed: bool,
}

fn round1(pct: f64) -> f64 {
    (pct * 10.0).round() / 10.0
}

fn pct(num: usize, den: usize) -> f64 {
    if den == 0 {
        0.0
    } else {
        round1((num as f64 / den as f64) * 100.0)
    }
}

fn usize_at(v: &Value, path: &[&str]) -> Option<usize> {
    let mut cur = v;
    for k in path {
        cur = cur.get(*k)?;
    }
    cur.as_u64().and_then(|n| usize::try_from(n).ok())
}

// A progress violation takes precedence over axioms or holes, even in a
// later report. Only the former can end the traversal early.
fn scan_progress_discharged_by_safety(v: &Value, axioms_or_holes: &mut bool) -> bool {
    match v {
        Value::Object(map) => {
            let enabled = |key: &str| map.get(key).and_then(Value::as_bool) == Some(true);
            if enabled("discharged_by_safety") || enabled("progress_discharged_by_safety") {
                return true;
            }
            *axioms_or_holes |= enabled("allow_axioms_used") || enabled("allow_holes_used");
            map.values()
                .any(|child| scan_progress_discharged_by_safety(child, axioms_or_holes))
        }
        Value::Array(arr) => arr
            .iter()
            .any(|child| scan_progress_discharged_by_safety(child, axioms_or_holes)),
        _ => false,
    }
}

fn parse_vc_benchmark_summary(vc_benchmark: &Value) -> Result<VcRefutationSummary, GateError> {
    use contracts_schema::{is_valid_sha256_hex, ProofStatus, TheoremStrength};
    use contracts_verify::vc::{
        VcBenchmarkEngine, VcBenchmarkReport, VcBenchmarkSuite, VC_BENCHMARK_KIND,
        VC_BENCHMARK_SCHEMA_VERSION,
    };

    let mut report: VcBenchmarkReport = serde_json::from_value(vc_benchmark.clone())
        .map_err(|e| GateError::InvalidInput(format!("invalid VC benchmark report: {e}")))?;
    let invalid = |reason: &str| GateError::Integrity(format!("VC benchmark rejected: {reason}"));
    let fingerprint = std::mem::take(&mut report.fingerprint);
    if report.schema_version != VC_BENCHMARK_SCHEMA_VERSION
        || report.kind != VC_BENCHMARK_KIND
        || canonical_json_sha256(&report)? != fingerprint
        || report.allow_axioms_used
        || report.allow_holes_used
        || report.progress_discharged_by_safety
    {
        return Err(invalid("invalid schema, fingerprint or proof policy"));
    }

    // Axis 5 compares the same complete suite across revisions. Reject a
    // truncated or duplicated suite even if its summary was recomputed.
    let suite = VcBenchmarkSuite::standard_systems_cpp_suite();
    let total = suite.cases.len();
    if report.suite_name != suite.name || report.total != total || report.cases.len() != total {
        return Err(invalid("unexpected suite or case count"));
    }
    let mut buggy_refuted = 0;
    let mut fixed_verified = 0;
    let mut dual_kernel_verified_cases = 0;
    for (case, expected) in report.cases.iter().zip(suite.cases) {
        let liveness = case.engine == VcBenchmarkEngine::Vc8ConcurrencyLiveness;
        if case.id != expected.id
            || case.family != expected.family
            || case.engine != expected.engine
            || case.spec_provenance != expected.spec_provenance
            || case.buggy_symbol != expected.buggy_symbol
            || case.fixed_symbol != expected.fixed_symbol
            || case.fixed_progress_discharged_by_safety == Some(true)
        {
            return Err(invalid("unexpected case identity or progress policy"));
        }
        if case.buggy_refuted {
            if case.buggy_status != ProofStatus::Violated
                || !case.buggy_model_verified
                || case.buggy_counterexamples.is_empty()
                || case.buggy_counterexamples.iter().any(|c| c.cfg_path.is_empty())
                || (liveness && !case.buggy_lasso_present)
            {
                return Err(invalid("missing counterexample evidence"));
            }
            buggy_refuted += 1;
        }
        if case.fixed_antt_dual_kernel_passed {
            if case.fixed_antt_theorem_count == 0
                || case.fixed_antt_axioms_none_count != case.fixed_antt_theorem_count
                || !case.fixed_antt_receipt_sha256.as_deref().is_some_and(is_valid_sha256_hex)
            {
                return Err(invalid("missing dual-kernel evidence"));
            }
            dual_kernel_verified_cases += 1;
        }
        if case.fixed_verified {
            let status = if liveness { ProofStatus::Conditional } else { ProofStatus::Proved };
            if !case.fixed_antt_dual_kernel_passed
                || case.fixed_theorem_strength != Some(TheoremStrength::SemanticVcProved)
                || case.fixed_status != status
                || (liveness && case.fixed_progress_discharged_by_safety != Some(false))
            {
                return Err(invalid("fixed case lacks the required proof"));
            }
            fixed_verified += 1;
        }
    }
    let refute_rate = buggy_refuted as f64 / total as f64;
    let fixed_rate = fixed_verified as f64 / total as f64;
    if report.buggy_refuted != buggy_refuted
        || report.fixed_verified != fixed_verified
        || report.dual_kernel_verified_cases != dual_kernel_verified_cases
        || report.vc_bug_refutation_rate != refute_rate
        || report.fixed_pass_rate != fixed_rate
    {
        return Err(invalid("summary disagrees with case evidence"));
    }
    Ok(VcRefutationSummary {
        suite_name: report.suite_name,
        total,
        buggy_refuted,
        fixed_verified,
        vc_bug_refutation_rate: (refute_rate * 10_000.0).round() / 10_000.0,
        fixed_pass_rate: (fixed_rate * 10_000.0).round() / 10_000.0,
        dual_kernel_verified_cases,
        report_fingerprint: Some(fingerprint),
    })
}

fn attach_vc_refutation_summary(
    integrity: &mut IntegrityMetrics,
    summary: Option<VcRefutationSummary>,
) {
    if let Some(s) = summary {
        integrity.vc_bug_refutation_rate = Some(s.vc_bug_refutation_rate);
        integrity.vc_benchmark_cases_refuted = Some(s.buggy_refuted);
        integrity.vc_benchmark_cases_total = Some(s.total);
        integrity.vc_refutation_summary = Some(s);
    }
}

/// Build a canonical 6-axis `VerificationScorecard` from a verification JSON
/// report (`cpp-full-verification-report`, `coverage-gate-report`,
/// or generic/Rust verification report), optional M2 matrix JSON report,
/// optional VC refutation benchmark JSON report (`vc-refutation-benchmark-report`),
/// and optional live L2 `SpecRichnessSummary`.
pub fn build_scorecard_from_reports(
    verify: &Value,
    matrix: Option<&Value>,
    vc_benchmark: Option<&Value>,
    spec_richness: Option<SpecRichnessSummary>,
    project_name: Option<String>,
    language: Option<String>,
) -> Result<VerificationScorecard, GateError> {
    if !verify.is_object() {
        return Err(GateError::InvalidInput(
            "verify report must be a JSON object".into(),
        ));
    }
    if let Some(m) = matrix {
        if !m.is_object() {
            return Err(GateError::InvalidInput(
                "matrix report must be a JSON object".into(),
            ));
        }
    }

    // Fail-closed soundness checks across verify, matrix, and vc_benchmark reports.
    let mut axioms_or_holes = false;
    if scan_progress_discharged_by_safety(verify, &mut axioms_or_holes)
        || matrix.is_some_and(|m| scan_progress_discharged_by_safety(m, &mut axioms_or_holes))
        || vc_benchmark
            .is_some_and(|b| scan_progress_discharged_by_safety(b, &mut axioms_or_holes))
    {
        return Err(GateError::Integrity(
            "scorecard rejected: report violated progress.discharged_by_safety == false".into(),
        ));
    }
    if axioms_or_holes {
        return Err(GateError::Integrity(
            "scorecard rejected: report used axioms or holes (must be 0/0)".into(),
        ));
    }

    let effective_vc_benchmark = vc_benchmark.or_else(|| verify.get("vc_benchmark"));
    let vc_refutation_summary = match effective_vc_benchmark {
        Some(b) => Some(parse_vc_benchmark_summary(b)?),
        None => None,
    };

    // Native Rust `VerificationReceipt` (`contracts-verification-report`) or
    // multi-profile / dep / budget `rust-verification-bundle`.
    if matches!(
        verify.get("kind").and_then(Value::as_str),
        Some("contracts-verification-report" | "rust-verification-bundle")
    ) {
        let rust_profiles = rust::collect(&rust_source_reports(verify)?)?;
        let mut card = aggregate_rust_metrics(
            verify,
            matrix,
            vc_refutation_summary,
            Some(rust::specifications(&rust_profiles)),
            project_name,
            language,
        )?;
        card.rust_profiles = rust_profiles;
        card.fingerprint = canonical_json_sha256(&card)?;
        return Ok(card);
    }

    let gate = verify.get("gate_report").unwrap_or(verify);
    let scoped = verify.get("scoped_obligations");
    let ev_cov = scoped.and_then(|s| s.get("evidence_coverage"));
    let by_kind = scoped.and_then(|s| s.get("by_kind"));

    let checked_targets = scoped
        .and_then(|s| usize_at(s, &["checked_targets"]))
        .or_else(|| {
            verify.get("targets").and_then(Value::as_array).map(|arr| {
                arr.iter()
                    .filter(|t| {
                        matches!(
                            t.get("outcome").and_then(Value::as_str),
                            Some(
                                "proved"
                                    | "conditional"
                                    | "non-callable"
                                    | "interface-contract"
                                    | "assumed-boundary"
                            )
                        )
                    })
                    .count()
            })
        })
        .unwrap_or(0);
    let missing_targets = scoped
        .and_then(|s| usize_at(s, &["missing_targets"]))
        .or_else(|| {
            verify.get("targets").and_then(Value::as_array).map(|arr| {
                arr.len().saturating_sub(checked_targets)
            })
        })
        .unwrap_or(0);
    let total_targets = if checked_targets + missing_targets > 0 {
        checked_targets + missing_targets
    } else {
        usize_at(gate, &["annotation_readiness", "expanded_profile_target_entries"]).unwrap_or(0)
    };

    let declared_profiles = gate
        .get("declared_profiles")
        .and_then(Value::as_array)
        .map(Vec::len)
        .or_else(|| gate.get("profiles").and_then(Value::as_array).map(Vec::len))
        .or_else(|| {
            verify
                .get("profiles")
                .and_then(Value::as_object)
                .map(|m| m.len())
        })
        .unwrap_or(0);
    let unexamined_profiles = gate
        .get("unexamined_profiles")
        .and_then(Value::as_array)
        .map(Vec::len)
        .unwrap_or(0);
    let examined_profiles = declared_profiles.saturating_sub(unexamined_profiles);

    // Axis 2: Depth L0–L4
    // Keep L0 (`l0_declaration_only`) strictly disjoint from executable L1/L3/L4 counts
    // so `non-callable`, `interface-contract`, and `assumed-boundary` NEVER inflate
    // executable proof counts.
    let l0_declaration_only = ev_cov
        .and_then(|c| usize_at(c, &["declaration_only"]))
        .or_else(|| by_kind.and_then(|k| usize_at(k, &["declaration"])))
        .or_else(|| {
            verify.get("targets").and_then(Value::as_array).map(|arr| {
                arr.iter()
                    .filter(|t| {
                        matches!(
                            t.get("outcome").and_then(Value::as_str),
                            Some("non-callable" | "interface-contract" | "assumed-boundary")
                        )
                    })
                    .count()
            })
        })
        .unwrap_or(0);
    let l1_exits = by_kind
        .and_then(|k| usize_at(k, &["exit"]))
        .unwrap_or(0);
    let l1_ownership = by_kind
        .and_then(|k| usize_at(k, &["ownership"]))
        .unwrap_or(0);
    let l1_source_safety = by_kind
        .and_then(|k| usize_at(k, &["source-safety"]))
        .unwrap_or(0);
    let mut subreport_unlowered = 0usize;
    let mut subreport_structural_ast_audits = 0usize;
    let mut subreport_semantic_vc_proved = 0usize;
    if let Some(exit_reports) = verify.get("exit_reports").and_then(Value::as_object) {
        for report in exit_reports.values() {
            subreport_unlowered +=
                usize_at(report, &["evidence", "functional_summary", "unlowered_clause_count"])
                    .unwrap_or(0);
            subreport_structural_ast_audits += usize_at(
                report,
                &[
                    "evidence",
                    "functional_summary",
                    "structural_ast_audit_count",
                ],
            )
            .unwrap_or(0);
            subreport_semantic_vc_proved += usize_at(
                report,
                &[
                    "evidence",
                    "functional_summary",
                    "semantic_vc_proved_count",
                ],
            )
            .unwrap_or(0);
        }
    }
    if let Some(gen_reports) = verify.get("generated_reports").and_then(Value::as_object) {
        for report in gen_reports.values() {
            subreport_unlowered +=
                usize_at(report, &["evidence", "unlowered_clause_count"]).unwrap_or(0);
            subreport_structural_ast_audits += usize_at(
                report,
                &["evidence", "functional_structural_ast_audit_count"],
            )
            .unwrap_or(0);
            subreport_semantic_vc_proved += usize_at(
                report,
                &["evidence", "functional_semantic_vc_proved_count"],
            )
            .unwrap_or(0);
        }
    }
    if let Some(arr) = verify.get("targets").and_then(Value::as_array) {
        for t in arr {
            let unl = usize_at(t, &["unlowered_clause_count"]).unwrap_or(0);
            subreport_unlowered += unl;
            let outcome = t
                .get("outcome")
                .or_else(|| t.get("verdict"))
                .and_then(Value::as_str);
            if unl > 0 && matches!(outcome, Some("proved" | "conditional")) {
                return Err(GateError::Integrity(
                    "scorecard rejected: target with unlowered_clause_count > 0 cannot claim discharged verdict"
                        .into(),
                ));
            }
            match t.get("theorem_strength").and_then(Value::as_str) {
                Some("structural-ast-audit") => subreport_structural_ast_audits += 1,
                Some("semantic-vc-proved") => subreport_semantic_vc_proved += 1,
                _ => {}
            }
        }
    }
    let explicit_unlowered = usize_at(verify, &["unlowered_clause_count"])
        .or_else(|| usize_at(gate, &["unlowered_clause_count"]));
    if let Some(top) = explicit_unlowered {
        if top < subreport_unlowered {
            return Err(GateError::Integrity(format!(
                "scorecard rejected: top-level unlowered_clause_count ({top}) is less than subreport total ({subreport_unlowered})"
            )));
        }
    }
    let unlowered_clause_count = explicit_unlowered.unwrap_or(subreport_unlowered);
    let l3_structural_ast_audits = usize_at(verify, &["structural_ast_audit_count"])
        .or_else(|| usize_at(gate, &["structural_ast_audit_count"]))
        .unwrap_or(subreport_structural_ast_audits);
    let l3_semantic_vc_proved = usize_at(verify, &["semantic_vc_proved_count"])
        .or_else(|| usize_at(gate, &["semantic_vc_proved_count"]))
        .unwrap_or(subreport_semantic_vc_proved);

    let l3_source_contracts = by_kind
        .and_then(|k| usize_at(k, &["source-contract"]))
        .or_else(|| {
            let so = ev_cov.and_then(|c| usize_at(c, &["source_only"])).unwrap_or(0);
            let sp = ev_cov
                .and_then(|c| usize_at(c, &["source_and_preservation"]))
                .unwrap_or(0);
            (so + sp > 0).then_some(so + sp)
        })
        .unwrap_or(0);
    let l3_member_equations = by_kind
        .and_then(|k| usize_at(k, &["member-equation"]))
        .unwrap_or(0);
    let l3_finite_decisions = by_kind
        .and_then(|k| usize_at(k, &["finite-decision"]))
        .unwrap_or(0);
    let l4_source_and_preservation = ev_cov
        .and_then(|c| usize_at(c, &["source_and_preservation"]))
        .unwrap_or(0);
    let l4_preservation_only = ev_cov
        .and_then(|c| usize_at(c, &["preservation_only"]))
        .unwrap_or(0);
    let l4_production_projections = verify
        .get("production_projections")
        .and_then(Value::as_array)
        .map(Vec::len)
        .unwrap_or(0);

    let (l4_matrix_pilots, l4_matrix_replayed_receipts, l4_matrix_extra_checks) =
        if let Some(m) = matrix {
            let pilots = m
                .get("pilot_runs")
                .and_then(Value::as_array)
                .map(Vec::len)
                .unwrap_or(0);
            let replayed = m
                .get("replayed_receipts")
                .and_then(Value::as_array)
                .map(Vec::len)
                .unwrap_or(0);
            let mut extra = BTreeMap::new();
            for (field, label) in [
                ("bitfield_getter_checks", "bitfield_getter_profiles"),
                ("frame_header_method_checks", "frame_header_method_profiles"),
                ("bitops_and_byteorder_checks", "bitops_and_byteorder_profiles"),
            ] {
                if let Some(obj) = m.get(field).and_then(Value::as_object) {
                    if !obj.is_empty() {
                        extra.insert(label.to_string(), obj.len());
                    }
                }
            }
            (pilots, replayed, extra)
        } else {
            (0, 0, BTreeMap::new())
        };

    // Axis 3: Progress (Tier 0, Tier 1, Tier 2)
    let tier0_and_tier1_progress_facts = by_kind
        .and_then(|k| usize_at(k, &["progress"]))
        .unwrap_or(0);
    let mut tier0_per_profile_min: Option<usize> = None;
    let mut tier1_per_profile_min: Option<usize> = None;
    let mut closure_closed_acyclic_min: Option<usize> = None;
    let mut closure_closed_well_founded_min: Option<usize> = None;
    let mut closure_closed_concurrent_protocol_min: Option<usize> = None;
    let mut closure_ratio_min: Option<f64> = None;
    if let Some(exit_reports) = verify.get("exit_reports").and_then(Value::as_object) {
        for report in exit_reports.values() {
            if let Some(t0) = usize_at(report, &["evidence", "progress_summary", "tier0_count"]) {
                tier0_per_profile_min = Some(tier0_per_profile_min.map_or(t0, |m| m.min(t0)));
            }
            if let Some(t1) = usize_at(report, &["evidence", "progress_summary", "tier1_count"]) {
                tier1_per_profile_min = Some(tier1_per_profile_min.map_or(t1, |m| m.min(t1)));
            }
            let closed_well_founded = usize_at(
                report,
                &[
                    "evidence",
                    "closure_summary",
                    "closed_well_founded_recursive_count",
                ],
            );
            if let Some(wf) = closed_well_founded {
                closure_closed_well_founded_min =
                    Some(closure_closed_well_founded_min.map_or(wf, |m| m.min(wf)));
            }
            let closed_concurrent = usize_at(
                report,
                &[
                    "evidence",
                    "closure_summary",
                    "closed_concurrent_protocol_count",
                ],
            );
            if let Some(cc) = closed_concurrent {
                closure_closed_concurrent_protocol_min = Some(
                    closure_closed_concurrent_protocol_min.map_or(cc, |m| m.min(cc)),
                );
            }
            if let Some(closed) =
                usize_at(report, &["evidence", "closure_summary", "closed_acyclic_count"])
            {
                closure_closed_acyclic_min =
                    Some(closure_closed_acyclic_min.map_or(closed, |m| m.min(closed)));
                if let Some(vc) = usize_at(report, &["evidence", "verified_count"]) {
                    let r = pct(
                        closed
                            + closed_well_founded.unwrap_or(0)
                            + closed_concurrent.unwrap_or(0),
                        vc,
                    );
                    closure_ratio_min = Some(closure_ratio_min.map_or(r, |m| m.min(r)));
                }
            }
        }
    }
    let closure_closed_well_founded_min = closure_closed_well_founded_min.filter(|&c| c > 0);
    let closure_closed_concurrent_protocol_min =
        closure_closed_concurrent_protocol_min.filter(|&c| c > 0);

    let tier2_protocols = usize_at(verify, &["protocol_progress", "protocol_count"]).unwrap_or(0);
    let tier2_omission_lassos =
        usize_at(verify, &["protocol_progress", "omission_counterexample_total"]).unwrap_or(0);
    let tier2_antt_theorems = usize_at(
        verify,
        &[
            "protocol_progress",
            "antt_receipt",
            "dual_kernel",
            "axioms_none_count",
        ],
    )
    .unwrap_or(0);

    // Axis 4: Trust & Boundaries
    let explicit_entry_count = usize_at(gate, &["boundary_audit", "entry_count"])
        .or_else(|| usize_at(verify, &["boundary_entry_count"]));
    let explicit_unverified_tcb = usize_at(gate, &["boundary_audit", "unverified_tcb_boundaries"])
        .or_else(|| usize_at(verify, &["unverified_tcb_boundaries"]));
    let explicit_spec_premises = usize_at(gate, &["boundary_audit", "specification_premises"])
        .or_else(|| usize_at(verify, &["specification_premises"]));

    if let (Some(total), Some(tcb), Some(premises)) = (
        explicit_entry_count,
        explicit_unverified_tcb,
        explicit_spec_premises,
    ) {
        if tcb + premises != total {
            return Err(GateError::Integrity(format!(
                "scorecard rejected: unverified_tcb_boundaries ({tcb}) + specification_premises ({premises}) != boundary_entry_count ({total})"
            )));
        }
    }

    let boundary_entry_count = explicit_entry_count.unwrap_or_else(|| {
        explicit_unverified_tcb.unwrap_or(0) + explicit_spec_premises.unwrap_or(0)
    });
    // Fail-closed: if a report supplies boundary_entry_count without explicit class counts,
    // conservatively classify every entry as unverified-tcb.
    let unverified_tcb_boundaries = explicit_unverified_tcb.unwrap_or_else(|| {
        boundary_entry_count.saturating_sub(explicit_spec_premises.unwrap_or(0))
    });
    let specification_premises = explicit_spec_premises
        .unwrap_or_else(|| boundary_entry_count.saturating_sub(unverified_tcb_boundaries));
    let boundary_violation_count = usize_at(gate, &["boundary_audit", "violation_count"]).unwrap_or(0);
    let imported_verified_dependencies = gate
        .get("imported_dependencies")
        .or_else(|| verify.get("imported_dependencies"))
        .and_then(Value::as_array)
        .map(Vec::len)
        .unwrap_or(0);
    let mut residual_dependency_boundaries: Vec<String> = gate
        .get("residual_dependency_boundaries")
        .or_else(|| verify.get("residual_dependency_boundaries"))
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(Value::as_str)
                .map(ToString::to_string)
                .collect()
        })
        .unwrap_or_default();
    residual_dependency_boundaries.sort();
    residual_dependency_boundaries.dedup();

    // Reject forged per-target `proved` verdict carrying assumptions or matched boundaries.
    if let Some(arr) = verify.get("targets").and_then(Value::as_array) {
        for t in arr {
            let outcome = t
                .get("outcome")
                .or_else(|| t.get("verdict"))
                .and_then(Value::as_str);
            if outcome == Some("proved") {
                let has_assump = t
                    .get("assumptions")
                    .and_then(Value::as_array)
                    .is_some_and(|a| !a.is_empty());
                let has_bounds = t
                    .get("matched_boundaries")
                    .and_then(Value::as_array)
                    .is_some_and(|b| !b.is_empty());
                if has_assump || has_bounds {
                    return Err(GateError::Integrity(
                        "scorecard rejected: target claiming `proved` cannot carry assumptions or matched boundaries".into(),
                    ));
                }
            }
        }
    }

    let proved_pure_targets = usize_at(gate, &["proved_pure_targets"])
        .or_else(|| usize_at(verify, &["proved_pure_targets"]))
        .or_else(|| {
            gate.get("profiles").and_then(Value::as_array).map(|arr| {
                arr.iter()
                    .map(|p| {
                        usize_at(p, &["proved_pure_targets"])
                            .or_else(|| usize_at(p, &["verdict_counts", "proved"]))
                            .unwrap_or(0)
                    })
                    .sum()
            })
        })
        .or_else(|| {
            verify.get("targets").and_then(Value::as_array).map(|arr| {
                arr.iter()
                    .filter(|t| {
                        t.get("outcome")
                            .or_else(|| t.get("verdict"))
                            .and_then(Value::as_str)
                            == Some("proved")
                    })
                    .count()
            })
        })
        .unwrap_or(0);
    let conditional_tcb_targets = usize_at(gate, &["conditional_tcb_targets"])
        .or_else(|| usize_at(verify, &["conditional_tcb_targets"]))
        .or_else(|| {
            gate.get("profiles").and_then(Value::as_array).map(|arr| {
                arr.iter()
                    .map(|p| {
                        usize_at(p, &["conditional_tcb_targets"])
                            .or_else(|| usize_at(p, &["verdict_counts", "conditional"]))
                            .unwrap_or(0)
                    })
                    .sum()
            })
        })
        .or_else(|| {
            verify.get("targets").and_then(Value::as_array).map(|arr| {
                arr.iter()
                    .filter(|t| {
                        t.get("outcome")
                            .or_else(|| t.get("verdict"))
                            .and_then(Value::as_str)
                            == Some("conditional")
                    })
                    .count()
            })
        })
        .unwrap_or(0);

    let unconditional_proved = verify
        .get("unconditional_proved")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let has_assumed_boundary = verify
        .get("targets")
        .and_then(Value::as_array)
        .is_some_and(|arr| {
            arr.iter().any(|t| {
                t.get("outcome")
                    .or_else(|| t.get("verdict"))
                    .and_then(Value::as_str)
                    == Some("assumed-boundary")
            })
        })
        || gate
            .get("profiles")
            .and_then(Value::as_array)
            .is_some_and(|arr| {
                arr.iter()
                    .any(|p| usize_at(p, &["verdict_counts", "assumed-boundary"]).unwrap_or(0) > 0)
            });
    let has_external_assumptions = verify
        .get("targets")
        .and_then(Value::as_array)
        .is_some_and(|arr| {
            arr.iter().any(|t| {
                t.get("assumptions")
                    .and_then(Value::as_array)
                    .is_some_and(|a| !a.is_empty())
            })
        });
    if unconditional_proved
        && (unverified_tcb_boundaries > 0
            || !residual_dependency_boundaries.is_empty()
            || has_assumed_boundary
            || conditional_tcb_targets > 0
            || has_external_assumptions)
    {
        return Err(GateError::Integrity(
            "scorecard rejected: unconditional_proved == true under active unverified-tcb boundaries, residual dependency boundaries, conditional targets, external assumptions, or assumed-boundary targets".into(),
        ));
    }
    let overall_verdict = verify
        .get("overall_verdict")
        .and_then(Value::as_str)
        .unwrap_or("unproved")
        .to_string();
    let whole_project_complete = verify
        .get("whole_project_complete")
        .and_then(Value::as_bool)
        .unwrap_or(false);

    // Axis 5: Integrity & Budgets
    let replay_equivalent = verify
        .get("equivalence")
        .and_then(|e| e.get("equivalent"))
        .and_then(Value::as_bool);
    let budget = gate.get("budget");
    let warm_cache_hit_rate = budget
        .and_then(|b| b.get("summary"))
        .and_then(|s| s.get("warm_cache_hit_rate"))
        .and_then(Value::as_f64);
    let cold_elapsed_ms = verify
        .get("clean_elapsed_ms")
        .and_then(Value::as_f64)
        .or_else(|| {
            budget
                .and_then(|b| b.get("summary"))
                .and_then(|s| s.get("cold_elapsed_ms"))
                .and_then(Value::as_f64)
        });
    let warm_elapsed_ms = verify
        .get("warm_elapsed_ms")
        .and_then(Value::as_f64)
        .or_else(|| {
            budget
                .and_then(|b| b.get("summary"))
                .and_then(|s| s.get("warm_elapsed_ms"))
                .and_then(Value::as_f64)
        });

    let mut cold_peak_memory_kib = None;
    let mut warm_peak_memory_kib = None;
    let mut all_tm_ok: Option<bool> = None;
    if let Some(checks) = budget.and_then(|b| b.get("checks")).and_then(Value::as_array) {
        let mut ok = true;
        let mut saw_tm = false;
        for c in checks {
            let phase = c.get("phase").and_then(Value::as_str).unwrap_or_default();
            let metric = c.get("metric").and_then(Value::as_str).unwrap_or_default();
            let passed = c.get("passed").and_then(Value::as_bool).unwrap_or(false);
            if matches!(metric, "elapsed_ms" | "peak_memory_kib") {
                saw_tm = true;
                ok &= passed;
            }
            if metric == "peak_memory_kib" {
                let obs = c
                    .get("observed")
                    .and_then(Value::as_str)
                    .and_then(|s| s.parse::<u64>().ok());
                if phase == "cold" {
                    cold_peak_memory_kib = obs;
                } else if phase == "warm" {
                    warm_peak_memory_kib = obs;
                }
            }
        }
        if saw_tm {
            all_tm_ok = Some(ok);
        }
    }

    let inferred_name = project_name
        .or_else(|| {
            verify
                .get("project_name")
                .and_then(Value::as_str)
                .map(ToString::to_string)
        })
        .unwrap_or_else(|| {
            if verify
                .get("kind")
                .and_then(Value::as_str)
                .is_some_and(|k| k.starts_with("cpp-"))
            {
                "cpp".to_string()
            } else {
                "unknown".to_string()
            }
        });
    let inferred_lang = language.unwrap_or_else(|| {
        if verify
            .get("kind")
            .and_then(Value::as_str)
            .is_some_and(|k| k.starts_with("cpp-"))
        {
            "cpp".to_string()
        } else {
            "unknown".to_string()
        }
    });
    let source_revision = verify
        .get("source_revision")
        .and_then(Value::as_str)
        .map(ToString::to_string);

    let implemented_definitions = total_targets.saturating_sub(l0_declaration_only);
    let checked_definitions = checked_targets.saturating_sub(l0_declaration_only);

    let (adequacy, expectation_coverage) = adequacy::reconcile(gate)?;
    let mut card = VerificationScorecard {
        rust_profiles: BTreeMap::new(),
        adequacy,
        expectation_coverage,
        schema_version: SCORECARD_SCHEMA_VERSION,
        kind: SCORECARD_KIND.to_string(),
        project_name: inferred_name,
        language: inferred_lang,
        source_revision,
        breadth: BreadthMetrics {
            total_targets,
            implemented_definitions,
            checked_targets,
            missing_targets,
            inventory_coverage_pct: pct(checked_targets, total_targets),
            definition_coverage_pct: pct(checked_definitions, implemented_definitions),
            declared_profiles,
            examined_profiles,
            unexamined_profiles,
        },
        depth: DepthMetrics {
            l0_declaration_only,
            l1_exits,
            l1_ownership,
            l1_source_safety,
            l2_concrete_implementable_pct: spec_richness
                .as_ref()
                .map(SpecRichnessSummary::concrete_implementable_pct),
            l2_provenance: spec_richness.as_ref().map(|sr| sr.provenance.clone()),
            independent_spec_ratio: spec_richness
                .as_ref()
                .map(SpecRichnessSummary::independent_spec_ratio),
            l2_spec_richness: spec_richness,
            l3_source_contracts,
            l3_structural_ast_audits,
            l3_semantic_vc_proved,
            unlowered_clause_count,
            l3_member_equations,
            l3_finite_decisions,
            l4_source_and_preservation,
            l4_preservation_only,
            l4_production_projections,
            l4_matrix_pilots,
            l4_matrix_replayed_receipts,
            l4_matrix_extra_checks,
        },
        progress: ProgressMetrics {
            discharged_by_safety: false,
            tier0_and_tier1_progress_facts,
            tier0_per_profile_min,
            tier1_per_profile_min,
            tier2_protocols,
            tier2_omission_lassos,
            tier2_antt_theorems,
        },
        trust: TrustMetrics {
            allow_axioms_used: false,
            allow_holes_used: false,
            closure_closed_acyclic_min,
            closure_closed_well_founded_min,
            closure_closed_concurrent_protocol_min,
            closure_ratio_pct: closure_ratio_min,
            boundary_entry_count,
            unverified_tcb_boundaries,
            specification_premises,
            boundary_violation_count,
            imported_verified_dependencies,
            residual_dependency_boundaries,
            proved_pure_targets,
            conditional_tcb_targets,
            unwind_allowed_targets: usize_at(gate, &["unwind_allowed_count"]).unwrap_or(0),
            public_api_unwind_targets: usize_at(gate, &["public_api_unwind_count"]).unwrap_or(0),
            anti_masking_warning_count: usize_at(gate, &["anti_masking_warning_count"]).unwrap_or(0),
            missing_error_source_count: 0,
            unconditional_proved,
            overall_verdict,
            whole_project_complete,
        },
        integrity: {
            let mut im = IntegrityMetrics {
                replay_equivalent,
                warm_cache_hit_rate,
                cold_elapsed_ms,
                warm_elapsed_ms,
                cold_peak_memory_kib,
                warm_peak_memory_kib,
                all_timing_and_memory_budgets_passed: all_tm_ok,
                vc_bug_refutation_rate: None,
                vc_benchmark_cases_refuted: None,
                vc_benchmark_cases_total: None,
                vc_refutation_summary: None,
            };
            attach_vc_refutation_summary(&mut im, vc_refutation_summary);
            im
        },
        fingerprint: String::new(),
    };
    card.fingerprint = canonical_json_sha256(&card)?;
    Ok(card)
}

fn is_default_async_progress_premise(premise: &str) -> bool {
    matches!(
        premise,
        "runnable_eventually_polled" | "wake_eventually_delivered"
    )
}

fn parse_rust_m2_matrix(
    matrix: &Value,
) -> Result<(usize, usize, BTreeMap<String, usize>), GateError> {
    let receipts: Vec<&Value> = match matrix.get("kind").and_then(Value::as_str) {
        Some("rust-m2-artifact-accounting-receipt") => vec![matrix],
        Some("rust-m2-matrix-bundle") => matrix
            .get("receipts")
            .and_then(Value::as_array)
            .ok_or_else(|| {
                GateError::InvalidInput("rust-m2-matrix-bundle missing `receipts` array".into())
            })?
            .iter()
            .collect(),
        _ => return Ok((0, 0, BTreeMap::new())),
    };

    let mut packages = BTreeSet::new();
    let mut candidate_ceiling_per_profile_min = 0usize;
    let mut candidate_ceiling_total = 0usize;
    let mut passing_receipts = 0usize;
    let mut llvm_ir = 0usize;
    let mut rlib_members = 0usize;
    let mut lsda_tables = 0usize;
    let mut x86_fns = 0usize;
    let mut unproved_341 = 0usize;
    let mut unwind_leaves = 0usize;
    let mut bounded_loops = 0usize;
    let mut coroutine_frames = 0usize;
    let mut crates = 0usize;

    for r in receipts {
        if r.get("kind").and_then(Value::as_str) != Some("rust-m2-artifact-accounting-receipt") {
            return Err(GateError::InvalidInput(
                "matrix bundle entry is not a `rust-m2-artifact-accounting-receipt`".into(),
            ));
        }
        let cert_verdict = r
            .get("antt_receipt")
            .and_then(|a| a.get("verdict"))
            .and_then(Value::as_str);
        if cert_verdict != Some("passed") {
            return Err(GateError::Integrity(format!(
                "Rust M2 receipt `{}` did not pass dual-kernel certification (verdict={cert_verdict:?})",
                r.get("package").and_then(Value::as_str).unwrap_or("<unknown>")
            )));
        }
        crates += 1;
        passing_receipts += 1;
        let package = r["package"].as_str().unwrap_or_default();
        if package.is_empty() || !packages.insert(package) {
            return Err(GateError::Integrity(
                "missing or duplicate Rust artifact package".into(),
            ));
        }
        let total_leaves = usize_at(r, &["total_candidate_ceiling"]).unwrap_or(0);
        candidate_ceiling_total += total_leaves;
        let mut crate_min_leaves: Option<usize> = None;
        let mut profiles = BTreeSet::new();
        let mut sum = 0usize;
        let mut unproved = 0usize;
        let invalid =
            || GateError::Integrity(format!("invalid Rust artifact accounting for {package}"));
        for p in r["profiles"].as_array().ok_or_else(invalid)? {
            let id = p["profile"].as_str().ok_or_else(invalid)?;
            let ceiling = usize_at(p, &["candidate_ceiling"]).ok_or_else(invalid)?;
            let count = usize_at(p, &["total_mir_functions"]).ok_or_else(invalid)?;
            if id.is_empty()
                || !profiles.insert(id)
                || ceiling > count
                || usize_at(p, &["executable_unproved_341"]) != Some(count)
            {
                return Err(invalid());
            }
            sum = sum.checked_add(ceiling).ok_or_else(invalid)?;
            unproved = unproved.checked_add(count).ok_or_else(invalid)?;
            crate_min_leaves = Some(crate_min_leaves.map_or(ceiling, |m| m.min(ceiling)));
            unwind_leaves += usize_at(p, &["eligible_acyclic_unwind_leaves"]).unwrap_or(0);
            bounded_loops += usize_at(p, &["eligible_bounded_loops"]).unwrap_or(0);
            coroutine_frames += usize_at(p, &["eligible_coroutine_frames"]).unwrap_or(0);
        }
        if sum != total_leaves || usize_at(r, &["total_unproved_341"]) != Some(unproved) {
            return Err(invalid());
        }
        candidate_ceiling_per_profile_min += crate_min_leaves.ok_or_else(invalid)?;
        llvm_ir += usize_at(r, &["total_llvm_ir_files"]).unwrap_or(0);
        rlib_members += usize_at(r, &["total_rlib_members"]).unwrap_or(0);
        lsda_tables += usize_at(r, &["total_lsda_tables"]).unwrap_or(0);
        x86_fns += usize_at(r, &["total_x86_decoded_functions"]).unwrap_or(0);
        unproved_341 += usize_at(r, &["total_unproved_341"]).unwrap_or(0);
    }

    let mut extra = BTreeMap::new();
    extra.insert("rust_m2_crates".to_string(), crates);
    extra.insert("rust_m2_llvm_ir_files".to_string(), llvm_ir);
    extra.insert("rust_m2_rlib_members".to_string(), rlib_members);
    extra.insert("rust_m2_lsda_tables".to_string(), lsda_tables);
    extra.insert("rust_m2_x86_decoded_functions".to_string(), x86_fns);
    extra.insert(
        "rust_m2_total_candidate_ceiling".to_string(),
        candidate_ceiling_total,
    );
    extra.insert("rust_m2_unproved_341".to_string(), unproved_341);
    if unwind_leaves > 0 {
        extra.insert("rust_m2_acyclic_unwind_leaves".to_string(), unwind_leaves);
    }
    if bounded_loops > 0 {
        extra.insert("rust_m2_bounded_loops".to_string(), bounded_loops);
    }
    if coroutine_frames > 0 {
        extra.insert("rust_m2_coroutine_frames".to_string(), coroutine_frames);
    }
    // Preserve coverage tracking separately. Aggregate observations cannot
    // identify any source function with a checked translation.
    extra.insert(
        "rust_m2_candidate_ceiling_per_profile_min".into(),
        candidate_ceiling_per_profile_min,
    );
    Ok((0, passing_receipts, extra))
}

struct SingleRustReportStats {
    suite: Option<String>,
    source_revision: Option<String>,
    overall_status: String,
    target_count: usize,
    proved_count: usize,
    conditional_count: usize,
    l1_exits: usize,
    l1_ownership: usize,
    l1_source_safety: usize,
    l3_source_contracts: usize,
    l3_structural_ast_audits: usize,
    l3_semantic_vc_proved: usize,
    unlowered_clause_count: usize,
    tier0_proved: usize,
    tier1_conditional: usize,
    tier2_explicit: usize,
    tier2_omission_lassos: usize,
    tier2_antt_theorems: usize,
    progress_violated: usize,
    unwind_allowed_targets: usize,
    public_api_unwind_targets: usize,
    anti_masking_warning_count: usize,
    missing_error_source_count: usize,
}

fn inspect_single_rust_report(
    report: &Value,
    boundary_classes: &BTreeMap<String, String>,
    boundary_ids: &mut BTreeMap<String, bool>,
) -> Result<SingleRustReportStats, GateError> {
    let target_count = usize_at(report, &["target_count"]).ok_or_else(|| {
        GateError::InvalidInput("contracts-verification-report missing `target_count`".into())
    })?;
    let mut proved_count = usize_at(report, &["proved_count"]).unwrap_or(0);
    let mut conditional_count = usize_at(report, &["conditional_count"]).unwrap_or(0);
    let unsupported_count = usize_at(report, &["unsupported_count"]).unwrap_or(0);
    let unproved_count = usize_at(report, &["unproved_count"]).unwrap_or(0);
    let violated_count = usize_at(report, &["violated_count"]).unwrap_or(0);
    let tool_error_count = usize_at(report, &["tool_error_count"]).unwrap_or(0);

    let sum_counts = proved_count
        + conditional_count
        + unsupported_count
        + unproved_count
        + violated_count
        + tool_error_count;
    if sum_counts != target_count {
        return Err(GateError::Integrity(format!(
            "scorecard rejected: Rust verification report counts sum ({sum_counts}) != target_count ({target_count})"
        )));
    }

    let verdicts = report
        .get("verdicts")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            GateError::InvalidInput("contracts-verification-report missing `verdicts` array".into())
        })?;
    if verdicts.len() != target_count {
        return Err(GateError::Integrity(format!(
            "scorecard rejected: verdicts.len() ({}) != target_count ({target_count})",
            verdicts.len()
        )));
    }

    let mut l1_exits = 0usize;
    let mut l1_ownership = 0usize;
    let mut l1_source_safety = 0usize;
    let mut l3_source_contracts = 0usize;
    let mut l3_structural_ast_audits = 0usize;
    let mut l3_semantic_vc_proved = 0usize;
    let mut unlowered_clause_count = 0usize;
    let mut tier0_proved = 0usize;
    let mut tier1_conditional = 0usize;
    let mut tier2_explicit = 0usize;
    let mut tier2_omission_lassos = 0usize;
    let mut tier2_antt_theorems = 0usize;
    let mut progress_violated = 0usize;
    let mut unwind_allowed_targets = 0usize;
    let mut public_api_unwind_targets = 0usize;
    let mut anti_masking_warning_count = 0usize;
    let mut missing_error_source_count = 0usize;

    for v in verdicts {
        let status = v.get("proof_status").and_then(Value::as_str).unwrap_or("");
        let active_bounds = v
            .get("active_boundaries")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        if status == "proved" && !active_bounds.is_empty() {
            return Err(GateError::Integrity(
                "scorecard rejected: Rust target claiming `proved` cannot carry active_boundaries"
                    .into(),
            ));
        }

        let target_unlowered = usize_at(v, &["unlowered_clause_count"]).unwrap_or(0);
        unlowered_clause_count += target_unlowered;
        if target_unlowered > 0 && matches!(status, "proved" | "conditional") {
            return Err(GateError::Integrity(
                "scorecard rejected: target with unlowered_clause_count > 0 cannot claim `proved` or `conditional`"
                    .into(),
            ));
        }
        if matches!(status, "proved" | "conditional") {
            match v.get("theorem_strength").and_then(Value::as_str) {
                Some("structural-ast-audit") => l3_structural_ast_audits += 1,
                Some("semantic-vc-proved") => l3_semantic_vc_proved += 1,
                _ => {}
            }
        }

        for b in active_bounds {
            if let Some(bid) = b.get("boundary_id").and_then(Value::as_str) {
                if bid == "mir-exits-unwind-cleanup-only" {
                    unwind_allowed_targets += 1;
                } else if bid == "public-api-unwind-cleanup-only" {
                    public_api_unwind_targets += 1;
                } else if bid == "anti-masking-warning" {
                    anti_masking_warning_count += 1;
                }
                let is_spec = boundary_classes
                    .get(bid)
                    .map(|c| matches!(c.as_str(), "specification_premise" | "specification-premise"))
                    .unwrap_or_else(|| {
                        matches!(
                            b.get("boundary_class")
                                .or_else(|| b.get("category"))
                                .and_then(Value::as_str),
                            Some("specification_premise" | "specification-premise")
                        )
                    });
                boundary_ids
                    .entry(bid.to_string())
                    .and_modify(|v| *v &= is_spec)
                    .or_insert(is_spec);
            }
        }
        if let Some(diag) = v.get("diagnostic").and_then(Value::as_str) {
            if diag.contains("[anti-masking-warning:") {
                anti_masking_warning_count += 1;
            }
            if diag.contains("[missing-error-source:") || diag.contains("Error::source() returns None") {
                missing_error_source_count += 1;
            }
        }

        let theorems: Vec<&str> = v
            .get("theorem_names")
            .and_then(Value::as_array)
            .map(|arr| arr.iter().filter_map(Value::as_str).collect())
            .unwrap_or_default();

        let is_checked = matches!(status, "proved" | "conditional");
        if is_checked {
            let domain = v.get("domain").and_then(Value::as_str).unwrap_or("");
            if theorems.iter().any(|name| rust::supporting_lemma(name).is_some()) {
                if theorems.iter().any(|name| rust::proves_exits(name)) {
                    l1_exits += 1;
                } else {
                    // A checked library law alone gives no source coverage.
                    let count = if status == "proved" { &mut proved_count } else { &mut conditional_count };
                    *count = count.checked_sub(1).ok_or_else(|| GateError::Integrity(
                        "Rust verdicts disagree with checked source counts".into()
                    ))?;
                }
            } else if matches!(domain, "scalar" | "structured" | "collections" | "specialization") {
                l3_source_contracts += 1;
            } else if domain == "exits" {
                l1_exits += 1;
            } else if matches!(domain, "async-frame-lifetime" | "lifetime") {
                l1_ownership += 1;
            } else if matches!(domain, "memory" | "interference" | "safety") {
                l1_source_safety += 1;
            }
        }

        if let Some(prog) = v.get("progress") {
            let outcome = prog.get("outcome").and_then(Value::as_str).unwrap_or("");
            match outcome {
                "proved" => tier0_proved += 1,
                "conditional" => {
                    let premises: Vec<&str> = prog
                        .get("premises")
                        .and_then(Value::as_array)
                        .map(|arr| arr.iter().filter_map(Value::as_str).collect())
                        .unwrap_or_default();
                    if !premises.is_empty()
                        && premises.iter().all(|p| is_default_async_progress_premise(p))
                    {
                        tier1_conditional += 1;
                    } else if !premises.is_empty() {
                        tier2_explicit += 1;
                        let prog_thm_count = theorems
                            .iter()
                            .filter(|t| {
                                matches!(
                                    **t,
                                    "obligations.progress_leads_ok"
                                        | "obligations.omission_refutes_progress"
                                        | "obligations.async_protocol_refinement_ok"
                                )
                            })
                            .count();
                        tier2_antt_theorems += prog_thm_count;
                        if theorems.contains(&"obligations.omission_refutes_progress") {
                            tier2_omission_lassos += 1;
                        }
                    } else {
                        tier1_conditional += 1;
                    }
                }
                "violated" => progress_violated += 1,
                _ => {}
            }
        }
    }

    if let Some(top_unlowered) = usize_at(report, &["unlowered_clause_count"]) {
        if top_unlowered != unlowered_clause_count {
            return Err(GateError::Integrity(format!(
                "scorecard rejected: unlowered_clause_count ({top_unlowered}) disagrees with verdicts sum ({unlowered_clause_count})"
            )));
        }
    }

    Ok(SingleRustReportStats {
        suite: report
            .get("suite")
            .and_then(Value::as_str)
            .map(ToString::to_string),
        source_revision: report
            .get("source_revision")
            .and_then(Value::as_str)
            .map(ToString::to_string),
        overall_status: report
            .get("overall_status")
            .and_then(Value::as_str)
            .unwrap_or("unproved")
            .to_string(),
        target_count,
        proved_count,
        conditional_count,
        l1_exits,
        l1_ownership,
        l1_source_safety,
        l3_source_contracts,
        l3_structural_ast_audits,
        l3_semantic_vc_proved,
        unlowered_clause_count,
        tier0_proved,
        tier1_conditional,
        tier2_explicit,
        tier2_omission_lassos,
        tier2_antt_theorems,
        progress_violated,
        unwind_allowed_targets,
        public_api_unwind_targets,
        anti_masking_warning_count,
        missing_error_source_count,
    })
}

fn parse_rust_dep_reports(
    dep_reports: &[Value],
) -> Result<(usize, Vec<String>), GateError> {
    let mut crate_stats: BTreeMap<String, (usize, usize)> = BTreeMap::new(); // crate -> (verified, unverified_or_unsup)
    for rpt in dep_reports {
        if rpt.get("kind").and_then(Value::as_str) != Some("contracts-verification-report") {
            return Err(GateError::InvalidInput(
                "dep-verify report must have kind `contracts-verification-report`".into(),
            ));
        }
        let violated = usize_at(rpt, &["violated_count"]).unwrap_or(0);
        let unproved = usize_at(rpt, &["unproved_count"]).unwrap_or(0);
        let tool_err = usize_at(rpt, &["tool_error_count"]).unwrap_or(0);
        if violated > 0 || unproved > 0 || tool_err > 0 {
            return Err(GateError::Integrity(format!(
                "scorecard rejected: --dep-verify report has violated={violated}, unproved={unproved}, tool_error={tool_err}"
            )));
        }
        let suite = rpt.get("suite").and_then(Value::as_str).unwrap_or("");
        let primary_crate = suite
            .strip_prefix("rust-source:")
            .and_then(|s| s.split(':').next())
            .map(|s| s.replace('-', "_"));
        if let Some(verdicts) = rpt.get("verdicts").and_then(Value::as_array) {
            for v in verdicts {
                let qn = v.get("qualified_name").and_then(Value::as_str).unwrap_or("");
                let Some(krate) = qn.split("::").next().filter(|s| !s.is_empty()) else {
                    continue;
                };
                if primary_crate.as_deref() == Some(krate) {
                    continue;
                }
                let status = v.get("proof_status").and_then(Value::as_str).unwrap_or("");
                let entry = crate_stats.entry(krate.to_string()).or_insert((0, 0));
                if matches!(status, "proved" | "conditional") {
                    entry.0 += 1;
                } else {
                    entry.1 += 1;
                }
            }
        }
    }
    let mut imported_verified = 0usize;
    let mut residual = Vec::new();
    for (krate, (verified, unverified)) in crate_stats {
        if verified > 0 && unverified == 0 {
            imported_verified += 1;
        } else if unverified > 0 {
            residual.push(format!("{krate} ({unverified} unsupported)"));
        }
    }
    Ok((imported_verified, residual))
}

fn parse_rust_budget_reports(budgets: &[Value]) -> IntegrityMetrics {
    let mut hit_rate_sum = 0.0f64;
    let mut hit_rate_cnt = 0usize;
    let mut max_cold_ms: Option<f64> = None;
    let mut max_warm_ms: Option<f64> = None;
    let mut max_cold_kib: Option<u64> = None;
    let mut max_warm_kib: Option<u64> = None;
    let mut saw_tm = false;
    let mut all_tm_ok = true;

    for b in budgets {
        if let Some(summary) = b.get("summary") {
            if let Some(r) = summary
                .get("warm_cache_hit_rate")
                .or_else(|| summary.get("incremental_cache_hit_rate"))
                .and_then(Value::as_f64)
            {
                hit_rate_sum += r;
                hit_rate_cnt += 1;
            }
            if let Some(ms) = summary.get("cold_elapsed_ms").and_then(Value::as_f64) {
                max_cold_ms = Some(max_cold_ms.map_or(ms, |cur| cur.max(ms)));
            }
            if let Some(ms) = summary
                .get("warm_elapsed_ms")
                .or_else(|| summary.get("incremental_elapsed_ms"))
                .and_then(Value::as_f64)
            {
                max_warm_ms = Some(max_warm_ms.map_or(ms, |cur| cur.max(ms)));
            }
            if let Some(kib) = summary.get("cold_peak_memory_kib").and_then(Value::as_u64) {
                max_cold_kib = Some(max_cold_kib.map_or(kib, |cur| cur.max(kib)));
            }
            if let Some(kib) = summary
                .get("warm_peak_memory_kib")
                .or_else(|| summary.get("incremental_peak_memory_kib"))
                .and_then(Value::as_u64)
            {
                max_warm_kib = Some(max_warm_kib.map_or(kib, |cur| cur.max(kib)));
            }
        }
        if let Some(checks) = b.get("checks").and_then(Value::as_array) {
            for c in checks {
                let phase = c.get("phase").and_then(Value::as_str).unwrap_or_default();
                let metric = c.get("metric").and_then(Value::as_str).unwrap_or_default();
                let passed = c.get("passed").and_then(Value::as_bool).unwrap_or(false);
                if matches!(metric, "elapsed_ms" | "peak_memory_kib") {
                    saw_tm = true;
                    all_tm_ok &= passed;
                }
                if metric == "peak_memory_kib" {
                    if let Some(obs) = c
                        .get("observed")
                        .and_then(Value::as_str)
                        .and_then(|s| s.parse::<u64>().ok())
                    {
                        if phase == "cold" {
                            max_cold_kib = Some(max_cold_kib.map_or(obs, |cur| cur.max(obs)));
                        } else {
                            max_warm_kib = Some(max_warm_kib.map_or(obs, |cur| cur.max(obs)));
                        }
                    }
                }
            }
        }
    }

    IntegrityMetrics {
        replay_equivalent: None,
        warm_cache_hit_rate: (hit_rate_cnt > 0).then(|| {
            ((hit_rate_sum / hit_rate_cnt as f64) * 1000.0).round() / 1000.0
        }),
        cold_elapsed_ms: max_cold_ms,
        warm_elapsed_ms: max_warm_ms,
        cold_peak_memory_kib: max_cold_kib,
        warm_peak_memory_kib: max_warm_kib,
        all_timing_and_memory_budgets_passed: saw_tm.then_some(all_tm_ok),
        vc_bug_refutation_rate: None,
        vc_benchmark_cases_refuted: None,
        vc_benchmark_cases_total: None,
        vc_refutation_summary: None,
    }
}

fn rust_source_reports(verify: &Value) -> Result<Vec<&Value>, GateError> {
    if verify["kind"] != "rust-verification-bundle" {
        return Ok(vec![verify]);
    }
    let reports = verify["reports"]
        .as_array()
        .filter(|v| !v.is_empty())
        .ok_or_else(|| GateError::InvalidInput("Rust bundle requires source reports".into()))?;
    Ok(reports.iter().collect())
}

fn aggregate_rust_metrics(
    verify: &Value,
    matrix: Option<&Value>,
    vc_refutation_summary: Option<VcRefutationSummary>,
    spec_richness: Option<SpecRichnessSummary>,
    project_name: Option<String>,
    language: Option<String>,
) -> Result<VerificationScorecard, GateError> {
    let reports = rust_source_reports(verify)?;
    let (dep_reports, budgets, boundary_classes): (
        &[Value],
        &[Value],
        BTreeMap<String, String>,
    ) = if verify["kind"] == "rust-verification-bundle" {
        let deps = verify
            .get("dep_reports")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let buds = verify
            .get("budgets")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let mut bclasses = BTreeMap::new();
        if let Some(obj) = verify.get("boundary_classes").and_then(Value::as_object) {
            for (k, v) in obj {
                if let Some(s) = v.as_str() {
                    bclasses.insert(k.clone(), s.to_string());
                }
            }
        }
        (deps, buds, bclasses)
    } else {
        (&[][..], &[][..], BTreeMap::new())
    };

    let mut boundary_ids: BTreeMap<String, bool> = BTreeMap::new();
    let mut stats_list = Vec::with_capacity(reports.len());
    for rpt in &reports {
        stats_list.push(inspect_single_rust_report(
            rpt,
            &boundary_classes,
            &mut boundary_ids,
        )?);
    }

    // Each profile-target pair contributes exactly once, including to the
    // specification denominator. Per-profile regressions are checked separately.
    let target_count: usize = stats_list.iter().map(|s| s.target_count).sum();
    let proved_count: usize = stats_list.iter().map(|s| s.proved_count).sum();
    let conditional_count: usize = stats_list.iter().map(|s| s.conditional_count).sum();
    let checked_targets = proved_count + conditional_count;
    let missing_targets = target_count - checked_targets;
    let l1_exits = stats_list.iter().map(|s| s.l1_exits).sum();
    let l1_ownership = stats_list.iter().map(|s| s.l1_ownership).sum();
    let l1_source_safety = stats_list.iter().map(|s| s.l1_source_safety).sum();
    let l3_source_contracts = stats_list.iter().map(|s| s.l3_source_contracts).sum();
    let l3_structural_ast_audits = stats_list.iter().map(|s| s.l3_structural_ast_audits).sum();
    let l3_semantic_vc_proved = stats_list.iter().map(|s| s.l3_semantic_vc_proved).sum();
    let unlowered_clause_count = stats_list.iter().map(|s| s.unlowered_clause_count).sum();
    let tier0_and_tier1_progress_facts = stats_list.iter()
        .map(|s| s.tier0_proved + s.tier1_conditional).sum();
    let tier0_per_profile_min = stats_list.iter().map(|s| s.tier0_proved).min();
    let tier1_per_profile_min = stats_list.iter().map(|s| s.tier1_conditional).min();
    let tier2_explicit = stats_list.iter().map(|s| s.tier2_explicit).sum();
    let tier2_omission_lassos = stats_list.iter().map(|s| s.tier2_omission_lassos).sum();
    let tier2_antt_theorems = stats_list.iter().map(|s| s.tier2_antt_theorems).sum();
    let progress_violated: usize = stats_list.iter().map(|s| s.progress_violated).sum();
    let unwind_allowed_targets = stats_list.iter().map(|s| s.unwind_allowed_targets).sum();
    let public_api_unwind_targets = stats_list.iter().map(|s| s.public_api_unwind_targets).sum();
    let anti_masking_warning_count = stats_list.iter().map(|s| s.anti_masking_warning_count).sum();
    let missing_error_source_count = stats_list.iter().map(|s| s.missing_error_source_count).sum();

    let (l4_source_and_preservation, l4_matrix_replayed_receipts, l4_matrix_extra_checks) =
        if let Some(m) = matrix {
            parse_rust_m2_matrix(m)?
        } else {
            (0, 0, BTreeMap::new())
        };

    let (imported_verified_dependencies, residual_dependency_boundaries) =
        parse_rust_dep_reports(dep_reports)?;
    let mut integrity = parse_rust_budget_reports(budgets);
    attach_vc_refutation_summary(&mut integrity, vc_refutation_summary);

    // The inventory join established one distinct compiler profile per report.
    let declared_profiles = reports.len();
    let boundary_entry_count = boundary_ids.len();
    let specification_premises = boundary_ids.values().filter(|&&is_spec| is_spec).count();
    let unverified_tcb_boundaries = boundary_entry_count.saturating_sub(specification_premises);

    let overall_verdict = if progress_violated > 0
        || stats_list.iter().any(|s| s.overall_status == "violated")
    {
        "violated".to_string()
    } else if stats_list.iter().any(|s| s.overall_status == "tool-error") {
        "tool-error".to_string()
    } else if stats_list.iter().any(|s| s.overall_status == "unproved") {
        "unproved".to_string()
    } else if stats_list.iter().any(|s| s.overall_status == "unsupported") {
        "unsupported".to_string()
    } else if stats_list.iter().any(|s| s.overall_status == "conditional") {
        "conditional".to_string()
    } else {
        stats_list
            .first()
            .map(|s| s.overall_status.clone())
            .unwrap_or_else(|| "unproved".to_string())
    };
    // Native source reports contain neither independently approved
    // requirements nor executable preservation proofs.
    let whole_project_complete = false;
    let unconditional_proved = false;

    let first_suite = stats_list.first().and_then(|s| s.suite.as_deref());
    let inferred_lang = language.unwrap_or_else(|| {
        if first_suite.is_some_and(|s| s.starts_with("rust-")) {
            "rust".to_string()
        } else {
            "unknown".to_string()
        }
    });
    let inferred_name = project_name.unwrap_or_else(|| {
        first_suite.unwrap_or("rust").to_string()
    });
    let source_revision = stats_list
        .iter()
        .find_map(|s| s.source_revision.clone());

    let card = VerificationScorecard {
        rust_profiles: BTreeMap::new(),
        adequacy: Default::default(),
        expectation_coverage: Default::default(),
        schema_version: SCORECARD_SCHEMA_VERSION,
        kind: SCORECARD_KIND.to_string(),
        project_name: inferred_name,
        language: inferred_lang,
        source_revision,
        breadth: BreadthMetrics {
            total_targets: target_count,
            implemented_definitions: target_count,
            checked_targets,
            missing_targets,
            inventory_coverage_pct: pct(checked_targets, target_count),
            definition_coverage_pct: pct(checked_targets, target_count),
            declared_profiles,
            examined_profiles: declared_profiles,
            unexamined_profiles: 0,
        },
        depth: DepthMetrics {
            l0_declaration_only: 0,
            l1_exits,
            l1_ownership,
            l1_source_safety,
            l2_concrete_implementable_pct: spec_richness
                .as_ref()
                .map(SpecRichnessSummary::concrete_implementable_pct),
            l2_provenance: spec_richness.as_ref().map(|sr| sr.provenance.clone()),
            independent_spec_ratio: spec_richness
                .as_ref()
                .map(SpecRichnessSummary::independent_spec_ratio),
            l2_spec_richness: spec_richness,
            l3_source_contracts,
            l3_structural_ast_audits,
            l3_semantic_vc_proved,
            unlowered_clause_count,
            l3_member_equations: 0,
            l3_finite_decisions: 0,
            l4_source_and_preservation,
            l4_preservation_only: 0,
            l4_production_projections: 0,
            l4_matrix_pilots: 0,
            l4_matrix_replayed_receipts,
            l4_matrix_extra_checks,
        },
        progress: ProgressMetrics {
            discharged_by_safety: false,
            tier0_and_tier1_progress_facts,
            tier0_per_profile_min,
            tier1_per_profile_min,
            tier2_protocols: tier2_explicit,
            tier2_omission_lassos,
            tier2_antt_theorems,
        },
        trust: TrustMetrics {
            allow_axioms_used: false,
            allow_holes_used: false,
            closure_closed_acyclic_min: None,
            closure_closed_well_founded_min: None,
            closure_closed_concurrent_protocol_min: None,
            closure_ratio_pct: None,
            boundary_entry_count,
            unverified_tcb_boundaries,
            specification_premises,
            boundary_violation_count: 0,
            imported_verified_dependencies,
            residual_dependency_boundaries,
            proved_pure_targets: proved_count,
            conditional_tcb_targets: conditional_count,
            unwind_allowed_targets,
            public_api_unwind_targets,
            anti_masking_warning_count,
            missing_error_source_count,
            unconditional_proved,
            overall_verdict,
            whole_project_complete,
        },
        integrity,
        fingerprint: String::new(),
    };
    Ok(card)
}

/// Compare `current` against a saved `baseline` scorecard and flag any regressions.
pub fn compare_scorecards(
    current: &VerificationScorecard,
    baseline: &VerificationScorecard,
) -> ScorecardComparison {
    let diff = |a: usize, b: usize| a as isize - b as isize;
    let checked_targets_delta = diff(current.breadth.checked_targets, baseline.breadth.checked_targets);
    let l1_exits_delta = diff(current.depth.l1_exits, baseline.depth.l1_exits);
    let l2_concrete_functional_delta = match (
        &current.depth.l2_spec_richness,
        &baseline.depth.l2_spec_richness,
    ) {
        (Some(c), Some(b)) => Some(diff(c.concrete_functional, b.concrete_functional)),
        _ => None,
    };
    let l3_source_contracts_delta = diff(
        current.depth.l3_source_contracts,
        baseline.depth.l3_source_contracts,
    );
    let unlowered_clause_count_delta = diff(
        current.depth.unlowered_clause_count,
        baseline.depth.unlowered_clause_count,
    );
    let l4_source_and_preservation_delta = diff(
        current.depth.l4_source_and_preservation,
        baseline.depth.l4_source_and_preservation,
    );
    let l4_production_projections_delta = diff(
        current.depth.l4_production_projections,
        baseline.depth.l4_production_projections,
    );
    let progress_facts_delta = diff(
        current.progress.tier0_and_tier1_progress_facts,
        baseline.progress.tier0_and_tier1_progress_facts,
    );
    let tier2_protocols_delta = diff(
        current.progress.tier2_protocols,
        baseline.progress.tier2_protocols,
    );
    let tier2_omission_lassos_delta = diff(
        current.progress.tier2_omission_lassos,
        baseline.progress.tier2_omission_lassos,
    );
    let closure_closed_acyclic_min_delta = match (
        current.trust.closure_closed_acyclic_min,
        baseline.trust.closure_closed_acyclic_min,
    ) {
        (Some(c), Some(b)) => Some(diff(c, b)),
        _ => None,
    };
    let closure_closed_well_founded_min_delta = match (
        current.trust.closure_closed_well_founded_min,
        baseline.trust.closure_closed_well_founded_min,
    ) {
        (Some(c), Some(b)) => Some(diff(c, b)),
        (Some(c), None) => Some(c as isize),
        (None, Some(b)) => Some(-(b as isize)),
        (None, None) => None,
    };
    let closure_closed_concurrent_protocol_min_delta = match (
        current.trust.closure_closed_concurrent_protocol_min,
        baseline.trust.closure_closed_concurrent_protocol_min,
    ) {
        (Some(c), Some(b)) => Some(diff(c, b)),
        (Some(c), None) => Some(c as isize),
        (None, Some(b)) => Some(-(b as isize)),
        (None, None) => None,
    };

    let mut regressions = Vec::new();
    rust::compare(current, baseline, &mut regressions);
    if checked_targets_delta < 0 {
        regressions.push(format!(
            "breadth.checked_targets regressed by {checked_targets_delta}"
        ));
    }
    // A Rust target moves out of the exit-only bucket when its
    // postcondition is proved too. Preserve each profile's safety floor.
    let upgraded_exits = !baseline.rust_profiles.is_empty()
        && current.rust_profiles.keys().eq(baseline.rust_profiles.keys())
        && current.rust_profiles.values().all(|p| p.counts.safety.outstanding == 0)
        && l3_source_contracts_delta >= l1_exits_delta.saturating_neg();
    if l1_exits_delta < 0 && !upgraded_exits {
        regressions.push(format!("depth.l1_exits regressed by {l1_exits_delta}"));
    }
    if let Some(d) = l2_concrete_functional_delta {
        if d < 0 {
            regressions.push(format!("depth.l2_concrete_functional regressed by {d}"));
        }
    }
    if l3_source_contracts_delta < 0 {
        regressions.push(format!(
            "depth.l3_source_contracts regressed by {l3_source_contracts_delta}"
        ));
    }
    if unlowered_clause_count_delta > 0 {
        regressions.push(format!(
            "depth.unlowered_clause_count regressed by +{unlowered_clause_count_delta}"
        ));
    }
    let metric = "rust_m2_candidate_ceiling_per_profile_min";
    if current
        .depth
        .l4_matrix_extra_checks
        .get(metric)
        .copied()
        .unwrap_or_default()
        < baseline
            .depth
            .l4_matrix_extra_checks
            .get(metric)
            .copied()
            .unwrap_or_default()
    {
        regressions.push(format!("depth.{metric} regressed"));
    }
    if l4_source_and_preservation_delta < 0 {
        regressions.push(format!(
            "depth.l4_source_and_preservation regressed by {l4_source_and_preservation_delta}"
        ));
    }
    if l4_production_projections_delta < 0 {
        regressions.push(format!(
            "depth.l4_production_projections regressed by {l4_production_projections_delta}"
        ));
    }
    if progress_facts_delta < 0 {
        regressions.push(format!(
            "progress.tier0_and_tier1_progress_facts regressed by {progress_facts_delta}"
        ));
    }
    if tier2_protocols_delta < 0 {
        regressions.push(format!(
            "progress.tier2_protocols regressed by {tier2_protocols_delta}"
        ));
    }
    if tier2_omission_lassos_delta < 0 {
        regressions.push(format!(
            "progress.tier2_omission_lassos regressed by {tier2_omission_lassos_delta}"
        ));
    }
    let cur_closure_total = current.trust.closure_closed_acyclic_min.unwrap_or(0)
        + current.trust.closure_closed_well_founded_min.unwrap_or(0)
        + current
            .trust
            .closure_closed_concurrent_protocol_min
            .unwrap_or(0);
    let base_closure_total = baseline.trust.closure_closed_acyclic_min.unwrap_or(0)
        + baseline.trust.closure_closed_well_founded_min.unwrap_or(0)
        + baseline
            .trust
            .closure_closed_concurrent_protocol_min
            .unwrap_or(0);
    if let Some(d) = closure_closed_acyclic_min_delta {
        if d < 0 {
            regressions.push(format!("trust.closure_closed_acyclic_min regressed by {d}"));
        }
    }
    if let Some(d) = closure_closed_well_founded_min_delta {
        if d < 0 && cur_closure_total < base_closure_total {
            regressions.push(format!(
                "trust.closure_closed_well_founded_min regressed by {d}"
            ));
        }
    }
    if let Some(d) = closure_closed_concurrent_protocol_min_delta {
        if d < 0 && cur_closure_total < base_closure_total {
            regressions.push(format!(
                "trust.closure_closed_concurrent_protocol_min regressed by {d}"
            ));
        }
    }
    if baseline.integrity.replay_equivalent == Some(true)
        && current.integrity.replay_equivalent != Some(true)
    {
        regressions.push("integrity.replay_equivalent regressed from true".into());
    }
    if baseline.integrity.all_timing_and_memory_budgets_passed == Some(true)
        && current.integrity.all_timing_and_memory_budgets_passed != Some(true)
    {
        regressions.push("integrity.all_timing_and_memory_budgets_passed regressed from true".into());
    }
    let vc_bug_refutation_rate_delta = match (
        current.integrity.vc_bug_refutation_rate,
        baseline.integrity.vc_bug_refutation_rate,
    ) {
        (Some(cur), Some(base)) => {
            let delta = ((cur - base) * 10_000.0).round() / 10_000.0;
            if cur + 1e-9 < base {
                regressions.push(format!(
                    "integrity.vc_bug_refutation_rate regressed from {:.1}% to {:.1}% ({:+.1}%)",
                    base * 100.0,
                    cur * 100.0,
                    delta * 100.0,
                ));
            }
            Some(delta)
        }
        (None, Some(base)) => {
            regressions.push(format!(
                "integrity.vc_bug_refutation_rate regressed: missing in current scorecard (baseline was {:.1}%)",
                base * 100.0,
            ));
            Some(-base)
        }
        _ => None,
    };
    if let (Some(cur_sum), Some(base_sum)) = (
        &current.integrity.vc_refutation_summary,
        &baseline.integrity.vc_refutation_summary,
    ) {
        if cur_sum.fixed_pass_rate + 1e-9 < base_sum.fixed_pass_rate {
            regressions.push(format!(
                "integrity.vc_refutation_summary.fixed_pass_rate regressed from {:.1}% to {:.1}%",
                base_sum.fixed_pass_rate * 100.0,
                cur_sum.fixed_pass_rate * 100.0,
            ));
        }
    }

    let (now, prior) = (&current.adequacy, &baseline.adequacy);
    if current.expectation_coverage.regressed(&baseline.expectation_coverage)
        || now.required_mutations < prior.required_mutations
        || now.candidates < prior.candidates
        || now.candidates.saturating_sub(now.approvals)
            > prior.candidates.saturating_sub(prior.approvals)
        || now
            .required_mutations
            .saturating_sub(now.detected_mutations)
            > prior
                .required_mutations
                .saturating_sub(prior.detected_mutations)
        || now.accepted < prior.accepted
        || now.approvals < prior.approvals
        || now.stale_approvals > prior.stale_approvals
        || now.source_proved < prior.source_proved
        || now.implication_proved < prior.implication_proved
        || now.non_vacuous < prior.non_vacuous
        || now.satisfiable < prior.satisfiable
        || now.independent_evidence < prior.independent_evidence
        || now.executable_proved < prior.executable_proved
        || now.detected_mutations < prior.detected_mutations
        || now.unsupported > prior.unsupported
        || now.conflicts > prior.conflicts
    {
        regressions.push("specification adequacy regressed".into());
    }
    let passed = regressions.is_empty();
    ScorecardComparison {
        baseline_fingerprint: baseline.fingerprint.clone(),
        checked_targets_delta,
        l1_exits_delta,
        l2_concrete_functional_delta,
        l3_source_contracts_delta,
        unlowered_clause_count_delta,
        l4_source_and_preservation_delta,
        l4_production_projections_delta,
        progress_facts_delta,
        tier2_protocols_delta,
        tier2_omission_lassos_delta,
        closure_closed_acyclic_min_delta,
        closure_closed_well_founded_min_delta,
        closure_closed_concurrent_protocol_min_delta,
        vc_bug_refutation_rate_delta,
        regressions,
        passed,
    }
}

fn fmt_delta(d: isize) -> String {
    if d > 0 {
        format!("+{d}")
    } else {
        format!("{d}")
    }
}

/// Render the 6-axis scorecard as canonical JSON (including optional baseline diff).
pub fn render_scorecard_json(
    card: &VerificationScorecard,
    comparison: Option<&ScorecardComparison>,
) -> Result<String, GateError> {
    match comparison {
        Some(cmp) => Ok(to_pretty_canonical_json_string(&json!({
            "scorecard": card,
            "comparison": cmp,
        }))?),
        None => Ok(to_pretty_canonical_json_string(card)?),
    }
}

/// Render the 6-axis scorecard as a GitHub-flavored Markdown summary table
/// matching `docs/verification-metrics.md`.
pub fn render_scorecard_markdown(
    card: &VerificationScorecard,
    comparison: Option<&ScorecardComparison>,
) -> String {
    let mut out = String::new();
    let rev = card.source_revision.as_deref().unwrap_or("unpinned");
    out.push_str(&format!(
        "## Six-Axis Verification Coverage Scorecard (`{}`, `{}`)\n\n",
        card.project_name, card.language
    ));
    out.push_str(&format!(
        "- **Revision**: `{rev}` | **Overall Verdict**: `{}` | **Whole-Project Complete**: `{}` | **Unconditional Proved**: `{}`\n\n",
        card.trust.overall_verdict, card.trust.whole_project_complete, card.trust.unconditional_proved
    ));

    let total = card.breadth.total_targets;
    let defs = card.breadth.implemented_definitions;
    let l2_val = match &card.depth.l2_spec_richness {
        Some(sr) => {
            if sr.deleted_compile_time > 0 {
                format!(
                    "**{:.1}%** implementable (`{} / {}` concrete; raw `{:.1}%` of `{}`, `{}` deleted/compile-time, `{}` opaque, `{}` throws/decl, `{}` pending)",
                    sr.concrete_implementable_pct(),
                    sr.concrete_functional,
                    sr.implementable_targets(),
                    round1(sr.concrete_ratio() * 100.0),
                    sr.total_targets,
                    sr.deleted_compile_time,
                    sr.opaque_placeholder,
                    sr.throws_or_decl_only,
                    sr.pending
                )
            } else {
                format!(
                    "**{:.1}%** (`{} / {}` concrete; `{}` opaque, `{}` throws/decl, `{}` pending)",
                    round1(sr.concrete_ratio() * 100.0),
                    sr.concrete_functional,
                    sr.total_targets,
                    sr.opaque_placeholder,
                    sr.throws_or_decl_only,
                    sr.pending
                )
            }
        }
        None => "not scanned (pass `--root` with sidecars)".to_string(),
    };
    let l2_prov_val = match &card.depth.l2_provenance {
        Some(p) => format!(
            "**{:.1}%** (`{} / {}` independent: `{}` independent, `{}` rfc, `{}` bug-regression; `{}` inferred, `{}` unspecified)",
            p.independent_pct(),
            p.independent_count(),
            p.total(),
            p.independent,
            p.rfc,
            p.bug_regression,
            p.inferred,
            p.unspecified,
        ),
        None => "not scanned".to_string(),
    };
    let l3_strength_val = format!(
        "`structural-ast-audit={}`, `semantic-vc-proved={}`, `unlowered_clause_count={}`",
        card.depth.l3_structural_ast_audits,
        card.depth.l3_semantic_vc_proved,
        card.depth.unlowered_clause_count,
    );
    let l4_val = format!(
        "`{} / {}` (`{:.1}%` defs, `{:.1}%` total) source+preservation | `{}` projections | `{}` M2 pilots (`{}` replayed)",
        card.depth.l4_source_and_preservation,
        defs,
        pct(card.depth.l4_source_and_preservation, defs),
        pct(card.depth.l4_source_and_preservation, total),
        card.depth.l4_production_projections,
        card.depth.l4_matrix_pilots,
        card.depth.l4_matrix_replayed_receipts
    );
    let closure_val = {
        let mut parts = Vec::new();
        if let Some(a) = card.trust.closure_closed_acyclic_min {
            parts.push(format!("`>={a}` acyclic"));
        }
        if let Some(wf) = card.trust.closure_closed_well_founded_min.filter(|&c| c > 0) {
            parts.push(format!("`>={wf}` well-founded"));
        }
        if let Some(c) = card
            .trust
            .closure_closed_concurrent_protocol_min
            .filter(|&c| c > 0)
        {
            parts.push(format!("`>={c}` concurrent-protocol"));
        }
        match (parts.is_empty(), card.trust.closure_ratio_pct) {
            (true, _) => "n/a".to_string(),
            (false, Some(r)) if parts.len() == 1 && card.trust.closure_closed_acyclic_min.is_some() => {
                let a = card.trust.closure_closed_acyclic_min.unwrap();
                format!("**{r:.1}%** (`>={a}` closed acyclic/profile)")
            }
            (false, Some(r)) => format!("**{r:.1}%** ({} / profile)", parts.join(" + ")),
            (false, None) if parts.len() == 1 && card.trust.closure_closed_acyclic_min.is_some() => {
                let a = card.trust.closure_closed_acyclic_min.unwrap();
                format!("`>={a}` closed acyclic/profile")
            }
            (false, None) => format!("{} / profile", parts.join(" + ")),
        }
    };
    let budgets_val = format!(
        "equivalent=`{}` | cold=`{}` / `{}` | warm=`{}` / `{}` | cache_hit=`{}`",
        card.integrity
            .replay_equivalent
            .map(|b| b.to_string())
            .unwrap_or_else(|| "n/a".into()),
        card.integrity
            .cold_elapsed_ms
            .map(|ms| format!("{:.1}s", ms / 1000.0))
            .unwrap_or_else(|| "n/a".into()),
        card.integrity
            .cold_peak_memory_kib
            .map(|k| format!("{:.2} GiB", k as f64 / (1024.0 * 1024.0)))
            .unwrap_or_else(|| "n/a".into()),
        card.integrity
            .warm_elapsed_ms
            .map(|ms| format!("{:.1}s", ms / 1000.0))
            .unwrap_or_else(|| "n/a".into()),
        card.integrity
            .warm_peak_memory_kib
            .map(|k| format!("{:.2} GiB", k as f64 / (1024.0 * 1024.0)))
            .unwrap_or_else(|| "n/a".into()),
        card.integrity
            .warm_cache_hit_rate
            .map(|r| format!("{:.1}%", r * 100.0))
            .unwrap_or_else(|| "n/a".into()),
    );

    let vc_refute_val = match &card.integrity.vc_refutation_summary {
        Some(s) => format!(
            "**{:.1}%** (`{} / {}` buggy refuted, `{} / {}` fixed verified, `{}` dual-kernel AnTT)",
            s.vc_bug_refutation_rate * 100.0,
            s.buggy_refuted,
            s.total,
            s.fixed_verified,
            s.total,
            s.dual_kernel_verified_cases,
        ),
        None => match card.integrity.vc_bug_refutation_rate {
            Some(r) => format!("**{:.1}%**", r * 100.0),
            None => "not attached (pass `--vc-benchmark <path>`)".to_string(),
        },
    };

    if let Some(cmp) = comparison {
        out.push_str("| Axis | Metric | Value | Delta |\n| --- | --- | --- | --- |\n");
        out.push_str(&format!(
            "| **1. Breadth** | Inventory / Definition Coverage | **{:.1}%** (`{} / {}`, `{}/{}` profiles) | `{}` |\n",
            card.breadth.inventory_coverage_pct,
            card.breadth.checked_targets,
            total,
            card.breadth.examined_profiles,
            card.breadth.declared_profiles,
            fmt_delta(cmp.checked_targets_delta),
        ));
        out.push_str(&format!(
            "| **2. Depth (L0)** | Declaration & Hygiene | `{}` (`{:.1}%`) | — |\n",
            card.depth.l0_declaration_only,
            pct(card.depth.l0_declaration_only, total),
        ));
        out.push_str(&format!(
            "| **2. Depth (L1)** | Exit / Cleanup / Boundary (`Kind::Exit`) | **{:.1}%** defs (`{} / {}`, `{:.1}%` total) | `{}` |\n",
            pct(card.depth.l1_exits, defs),
            card.depth.l1_exits,
            defs,
            pct(card.depth.l1_exits, total),
            fmt_delta(cmp.l1_exits_delta),
        ));
        out.push_str(&format!(
            "| **2. Depth (L2)** | Concrete Spec Ratio *(anti-vanity)* | {l2_val} | `{}` |\n",
            cmp.l2_concrete_functional_delta
                .map(fmt_delta)
                .unwrap_or_else(|| "n/a".into()),
        ));
        out.push_str(&format!(
            "| **2. Depth (L2)** | Spec Provenance (`independent_spec_ratio`) | {l2_prov_val} | — |\n",
        ));
        out.push_str(&format!(
            "| **2. Depth (L3)** | Functional Source Contract (`Kind::SourceContract`) | **{:.1}%** defs (`{} / {}`, `{:.1}%` total; `{}` member-eq, `{}` decisions; {l3_strength_val}) | `{}` (`{}` unlowered) |\n",
            pct(card.depth.l3_source_contracts, defs),
            card.depth.l3_source_contracts,
            defs,
            pct(card.depth.l3_source_contracts, total),
            card.depth.l3_member_equations,
            card.depth.l3_finite_decisions,
            fmt_delta(cmp.l3_source_contracts_delta),
            fmt_delta(cmp.unlowered_clause_count_delta),
        ));
        out.push_str(&format!(
            "| **2. Depth (L4)** | Executable Preservation (M2) | {l4_val} | `{}` (`{}` proj) |\n",
            fmt_delta(cmp.l4_source_and_preservation_delta),
            fmt_delta(cmp.l4_production_projections_delta),
        ));
        out.push_str(&format!(
            "| **3. Progress** | Tier 0 + Tier 1 (`Kind::Progress`) | **{:.1}%** defs (`{} / {}`, `{:.1}%` total; `discharged_by_safety=false`) | `{}` |\n",
            pct(card.progress.tier0_and_tier1_progress_facts, defs),
            card.progress.tier0_and_tier1_progress_facts,
            defs,
            pct(card.progress.tier0_and_tier1_progress_facts, total),
            fmt_delta(cmp.progress_facts_delta),
        ));
        out.push_str(&format!(
            "| **3. Progress** | Tier 2 Protocols & Omission Refutation | `{}` protocols (`{}` lassos, `{}` AnTT theorems) | `{}` / `{}` |\n",
            card.progress.tier2_protocols,
            card.progress.tier2_omission_lassos,
            card.progress.tier2_antt_theorems,
            fmt_delta(cmp.tier2_protocols_delta),
            fmt_delta(cmp.tier2_omission_lassos_delta),
        ));
        out.push_str("| **4. Trust** | Dual-Kernel Axioms / Holes | **`0 / 0`** | `0` |\n");
        out.push_str(&format!(
            "| **4. Trust** | Interprocedural Closure Ratio | {closure_val} | `{}` |\n",
            cmp.closure_closed_acyclic_min_delta
                .map(fmt_delta)
                .unwrap_or_else(|| "n/a".into()),
        ));
        out.push_str(&format!(
            "| **4. Trust** | `#219` Boundaries | `{}` total (`{}` `unverified-tcb`, `{}` `specification-premise`; `{}` violations) | — |\n",
            card.trust.boundary_entry_count,
            card.trust.unverified_tcb_boundaries,
            card.trust.specification_premises,
            card.trust.boundary_violation_count,
        ));
        out.push_str(&format!(
            "| **4. Trust** | Per-Target Verdicts | `{}` `proved` (pure) \\| `{}` `conditional` (TCB/assumptions) | — |\n",
            card.trust.proved_pure_targets, card.trust.conditional_tcb_targets,
        ));
        if card.trust.unwind_allowed_targets > 0 || card.trust.public_api_unwind_targets > 0 {
            out.push_str(&format!(
                "| **4. Trust** | Unwind-Allowed Targets | `{}` `exits(unwind)` \\| `{}` public-API unwind | — |\n",
                card.trust.unwind_allowed_targets,
                card.trust.public_api_unwind_targets,
            ));
        }
        if card.trust.anti_masking_warning_count > 0 || card.trust.missing_error_source_count > 0 {
            out.push_str(&format!(
                "| **4. Trust** | Audit Warnings | `{}` anti-masking \\| `{}` missing `Error::source()` | — |\n",
                card.trust.anti_masking_warning_count,
                card.trust.missing_error_source_count,
            ));
        }
        out.push_str(&format!(
            "| **5. Integrity** | Replay Equivalence & CI Budgets | {budgets_val} | — |\n",
        ));
        out.push_str(&format!(
            "| **5. Integrity** | VC Bug Refutation Rate (`vc_bug_refutation_rate`) | {vc_refute_val} | `{}` |\n",
            cmp.vc_bug_refutation_rate_delta
                .map(|d| format!("{:+.1}%", d * 100.0))
                .unwrap_or_else(|| "n/a".into()),
        ));
        if !cmp.regressions.is_empty() {
            out.push_str("\n### Regressions Detected\n");
            for r in &cmp.regressions {
                out.push_str(&format!("- {r}\n"));
            }
        }
    } else {
        out.push_str("| Axis | Metric | Value |\n| --- | --- | --- |\n");
        out.push_str(&format!(
            "| **1. Breadth** | Inventory / Definition Coverage | **{:.1}%** (`{} / {}`, `{}/{}` profiles) |\n",
            card.breadth.inventory_coverage_pct,
            card.breadth.checked_targets,
            total,
            card.breadth.examined_profiles,
            card.breadth.declared_profiles,
        ));
        out.push_str(&format!(
            "| **2. Depth (L0)** | Declaration & Hygiene | `{}` (`{:.1}%`) |\n",
            card.depth.l0_declaration_only,
            pct(card.depth.l0_declaration_only, total),
        ));
        out.push_str(&format!(
            "| **2. Depth (L1)** | Exit / Cleanup / Boundary (`Kind::Exit`) | **{:.1}%** defs (`{} / {}`, `{:.1}%` total) |\n",
            pct(card.depth.l1_exits, defs),
            card.depth.l1_exits,
            defs,
            pct(card.depth.l1_exits, total),
        ));
        out.push_str(&format!(
            "| **2. Depth (L2)** | Concrete Spec Ratio *(anti-vanity)* | {l2_val} |\n",
        ));
        out.push_str(&format!(
            "| **2. Depth (L2)** | Spec Provenance (`independent_spec_ratio`) | {l2_prov_val} |\n",
        ));
        out.push_str(&format!(
            "| **2. Depth (L3)** | Functional Source Contract (`Kind::SourceContract`) | **{:.1}%** defs (`{} / {}`, `{:.1}%` total; `{}` member-eq, `{}` decisions; {l3_strength_val}) |\n",
            pct(card.depth.l3_source_contracts, defs),
            card.depth.l3_source_contracts,
            defs,
            pct(card.depth.l3_source_contracts, total),
            card.depth.l3_member_equations,
            card.depth.l3_finite_decisions,
        ));
        out.push_str(&format!(
            "| **2. Depth (L4)** | Executable Preservation (M2) | {l4_val} |\n",
        ));
        out.push_str(&format!(
            "| **3. Progress** | Tier 0 + Tier 1 (`Kind::Progress`) | **{:.1}%** defs (`{} / {}`, `{:.1}%` total; `discharged_by_safety=false`) |\n",
            pct(card.progress.tier0_and_tier1_progress_facts, defs),
            card.progress.tier0_and_tier1_progress_facts,
            defs,
            pct(card.progress.tier0_and_tier1_progress_facts, total),
        ));
        out.push_str(&format!(
            "| **3. Progress** | Tier 2 Protocols & Omission Refutation | `{}` protocols (`{}` lassos, `{}` AnTT theorems) |\n",
            card.progress.tier2_protocols,
            card.progress.tier2_omission_lassos,
            card.progress.tier2_antt_theorems,
        ));
        out.push_str("| **4. Trust** | Dual-Kernel Axioms / Holes | **`0 / 0`** |\n");
        out.push_str(&format!(
            "| **4. Trust** | Interprocedural Closure Ratio | {closure_val} |\n",
        ));
        out.push_str(&format!(
            "| **4. Trust** | `#219` Boundaries | `{}` total (`{}` `unverified-tcb`, `{}` `specification-premise`; `{}` violations) |\n",
            card.trust.boundary_entry_count,
            card.trust.unverified_tcb_boundaries,
            card.trust.specification_premises,
            card.trust.boundary_violation_count,
        ));
        out.push_str(&format!(
            "| **4. Trust** | Per-Target Verdicts | `{}` `proved` (pure) \\| `{}` `conditional` (TCB/assumptions) |\n",
            card.trust.proved_pure_targets, card.trust.conditional_tcb_targets,
        ));
        if card.trust.unwind_allowed_targets > 0 || card.trust.public_api_unwind_targets > 0 {
            out.push_str(&format!(
                "| **4. Trust** | Unwind-Allowed Targets | `{}` `exits(unwind)` \\| `{}` public-API unwind |\n",
                card.trust.unwind_allowed_targets,
                card.trust.public_api_unwind_targets,
            ));
        }
        if card.trust.anti_masking_warning_count > 0 || card.trust.missing_error_source_count > 0 {
            out.push_str(&format!(
                "| **4. Trust** | Audit Warnings | `{}` anti-masking \\| `{}` missing `Error::source()` |\n",
                card.trust.anti_masking_warning_count,
                card.trust.missing_error_source_count,
            ));
        }
        out.push_str(&format!(
            "| **5. Integrity** | Replay Equivalence & CI Budgets | {budgets_val} |\n",
        ));
        out.push_str(&format!(
            "| **5. Integrity** | VC Bug Refutation Rate (`vc_bug_refutation_rate`) | {vc_refute_val} |\n",
        ));
    }
    out.push_str(&format!(
        "\n### Axis 6 — Specification adequacy\n\n{}\n\n{}\n",
        card.expectation_coverage.summary(&card.adequacy),
        json!(card.adequacy)
    ));
    for gap in &card.expectation_coverage.gaps {
        out.push_str(&format!("- {}\n", gap.replace('\n', " ")));
    }
    out.push_str(&rust::render(card));
    out
}

/// Render the 6-axis scorecard as a concise terminal table.
pub fn render_scorecard_table(
    card: &VerificationScorecard,
    comparison: Option<&ScorecardComparison>,
) -> String {
    let total = card.breadth.total_targets;
    let defs = card.breadth.implemented_definitions;
    let mut lines = vec![
        format!(
            "Verification Scorecard: {} ({}) rev={} verdict={} complete={}",
            card.project_name,
            card.language,
            card.source_revision.as_deref().unwrap_or("unpinned"),
            card.trust.overall_verdict,
            card.trust.whole_project_complete
        ),
        format!(
            "  1. Breadth     : {:5.1}% ({}/{}) defs={:.1}% ({} impl) profiles={}/{}",
            card.breadth.inventory_coverage_pct,
            card.breadth.checked_targets,
            total,
            card.breadth.definition_coverage_pct,
            defs,
            card.breadth.examined_profiles,
            card.breadth.declared_profiles,
        ),
        format!(
            "  2. Depth L0    : {:5.1}% ({}/{}) declarations",
            pct(card.depth.l0_declaration_only, total),
            card.depth.l0_declaration_only,
            total,
        ),
        format!(
            "  2. Depth L1    : {:5.1}% defs ({}/{}, {:.1}% total) exits/cleanup/boundaries",
            pct(card.depth.l1_exits, defs),
            card.depth.l1_exits,
            defs,
            pct(card.depth.l1_exits, total),
        ),
        match &card.depth.l2_spec_richness {
            Some(sr) => {
                if sr.deleted_compile_time > 0 {
                    format!(
                        "  2. Depth L2    : {:5.1}% impl ({}/{}; {:.1}% raw of {}, {} deleted/ct, {} opaque, {} throws/decl, {} pending)",
                        sr.concrete_implementable_pct(),
                        sr.concrete_functional,
                        sr.implementable_targets(),
                        round1(sr.concrete_ratio() * 100.0),
                        sr.total_targets,
                        sr.deleted_compile_time,
                        sr.opaque_placeholder,
                        sr.throws_or_decl_only,
                        sr.pending,
                    )
                } else {
                    format!(
                        "  2. Depth L2    : {:5.1}% ({}/{}) concrete specs ({} opaque, {} throws/decl, {} pending)",
                        round1(sr.concrete_ratio() * 100.0),
                        sr.concrete_functional,
                        sr.total_targets,
                        sr.opaque_placeholder,
                        sr.throws_or_decl_only,
                        sr.pending,
                    )
                }
            }
            None => "  2. Depth L2    : n/a (pass --root to scan sidecar spec richness)".into(),
        },
        match &card.depth.l2_provenance {
            Some(p) => format!(
                "  2. Provenance  : {:5.1}% independent ({}/{}; independent={}, rfc={}, bug-regression={}, inferred={}, unspecified={})",
                p.independent_pct(),
                p.independent_count(),
                p.total(),
                p.independent,
                p.rfc,
                p.bug_regression,
                p.inferred,
                p.unspecified,
            ),
            None => "  2. Provenance  : n/a".into(),
        },
        format!(
            "  2. Depth L3    : {:5.1}% defs ({}/{}, {:.1}% total) source-contracts ({} member-eq, {} decisions; structural-ast-audit={}, semantic-vc-proved={}, unlowered_clauses={})",
            pct(card.depth.l3_source_contracts, defs),
            card.depth.l3_source_contracts,
            defs,
            pct(card.depth.l3_source_contracts, total),
            card.depth.l3_member_equations,
            card.depth.l3_finite_decisions,
            card.depth.l3_structural_ast_audits,
            card.depth.l3_semantic_vc_proved,
            card.depth.unlowered_clause_count,
        ),
        format!(
            "  2. Depth L4    : {:5.1}% defs ({}/{}, {:.1}% total) source+preservation ({} projections, {} M2 pilots)",
            pct(card.depth.l4_source_and_preservation, defs),
            card.depth.l4_source_and_preservation,
            defs,
            pct(card.depth.l4_source_and_preservation, total),
            card.depth.l4_production_projections,
            card.depth.l4_matrix_pilots,
        ),
        format!(
            "  3. Progress    : {:5.1}% defs ({}/{}, {:.1}% total) Tier 0+1 | {} Tier 2 protocols ({} lassos) | discharged_by_safety=false",
            pct(card.progress.tier0_and_tier1_progress_facts, defs),
            card.progress.tier0_and_tier1_progress_facts,
            defs,
            pct(card.progress.tier0_and_tier1_progress_facts, total),
            card.progress.tier2_protocols,
            card.progress.tier2_omission_lassos,
        ),
        format!(
            "  4. Trust       : axioms/holes=0/0 | closure={} | boundaries={} (unverified-tcb={}, spec-premises={}, violations={}) | targets: proved={}, conditional={}",
            {
                let mut parts = Vec::new();
                if let Some(a) = card.trust.closure_closed_acyclic_min {
                    parts.push(format!("{a} acyclic"));
                }
                if let Some(wf) = card.trust.closure_closed_well_founded_min.filter(|&c| c > 0) {
                    parts.push(format!("{wf} well-founded"));
                }
                if let Some(c) = card
                    .trust
                    .closure_closed_concurrent_protocol_min
                    .filter(|&c| c > 0)
                {
                    parts.push(format!("{c} concurrent-protocol"));
                }
                match (card.trust.closure_ratio_pct, parts.len()) {
                    (Some(r), n) if n > 1 => format!("{r:.1}% ({})", parts.join(" + ")),
                    (Some(r), _) => format!("{r:.1}%"),
                    (None, n) if n > 0 => parts.join(" + "),
                    _ => "n/a".into(),
                }
            },
            card.trust.boundary_entry_count,
            card.trust.unverified_tcb_boundaries,
            card.trust.specification_premises,
            card.trust.boundary_violation_count,
            card.trust.proved_pure_targets,
            card.trust.conditional_tcb_targets,
        ),
        format!(
            "  5. Integrity   : replay_eq={} | cold_ms={} | warm_ms={} | warm_rss_kib={}",
            card.integrity
                .replay_equivalent
                .map(|b| b.to_string())
                .unwrap_or_else(|| "n/a".into()),
            card.integrity
                .cold_elapsed_ms
                .map(|v| format!("{v:.0}"))
                .unwrap_or_else(|| "n/a".into()),
            card.integrity
                .warm_elapsed_ms
                .map(|v| format!("{v:.0}"))
                .unwrap_or_else(|| "n/a".into()),
            card.integrity
                .warm_peak_memory_kib
                .map(|v| v.to_string())
                .unwrap_or_else(|| "n/a".into()),
        ),
        match &card.integrity.vc_refutation_summary {
            Some(s) => format!(
                "  5. VC Refute   : {:5.1}% ({}/{} buggy refuted, {}/{} fixed verified, {} dual-kernel AnTT)",
                s.vc_bug_refutation_rate * 100.0,
                s.buggy_refuted,
                s.total,
                s.fixed_verified,
                s.total,
                s.dual_kernel_verified_cases,
            ),
            None => match card.integrity.vc_bug_refutation_rate {
                Some(r) => format!("  5. VC Refute   : {:5.1}%", r * 100.0),
                None => "  5. VC Refute   : n/a (pass --vc-benchmark <path>)".into(),
            },
        },
    ];
    if let Some(cmp) = comparison {
        lines.push(format!(
            "  Baseline Delta : checked={} L1={} L3={} L4={} progress={} regressions={}",
            fmt_delta(cmp.checked_targets_delta),
            fmt_delta(cmp.l1_exits_delta),
            fmt_delta(cmp.l3_source_contracts_delta),
            fmt_delta(cmp.l4_source_and_preservation_delta),
            fmt_delta(cmp.progress_facts_delta),
            cmp.regressions.len(),
        ));
        for r in &cmp.regressions {
            lines.push(format!("    REGRESSION: {r}"));
        }
    }
    lines.push(format!("  6. Adequacy     {}", card.expectation_coverage.summary(&card.adequacy)));
    lines.push(format!("                  {}", json!(card.adequacy)));
    for gap in &card.expectation_coverage.gaps {
        lines.push(format!("    Gap    {gap}"));
    }
    lines.join("\n") + "\n" + &rust::render(card)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_verify_json() -> Value {
        json!({
            "schema_version": 10,
            "kind": "cpp-full-verification-report",
            "project_name": "seastar",
            "source_revision": "6419a882f00ef9fb5d15ddeca3bde2bbcd3ff1c5",
            "overall_verdict": "unproved",
            "unconditional_proved": false,
            "whole_project_complete": false,
            "progress": { "discharged_by_safety": false, "outcome": "unproved", "premises": ["p"] },
            "clean_elapsed_ms": 9586.4,
            "warm_elapsed_ms": 25344.0,
            "equivalence": { "equivalent": true, "mismatches": [] },
            "production_projections": [{}],
            "scoped_obligations": {
                "checked_targets": 50206,
                "missing_targets": 3530,
                "evidence_coverage": {
                    "declaration_only": 2568,
                    "no_scoped_evidence": 3530,
                    "partial": 45994,
                    "preservation_only": 0,
                    "source_and_preservation": 0,
                    "source_only": 1644
                },
                "by_kind": {
                    "declaration": 2568,
                    "exit": 42666,
                    "finite-decision": 42,
                    "member-equation": 4804,
                    "ownership": 84,
                    "progress": 21906,
                    "source-contract": 1644,
                    "source-safety": 42
                }
            },
            "exit_reports": {
                "c++23-dev": {
                    "evidence": {
                        "verified_count": 7155,
                        "closure_summary": { "closed_acyclic_count": 1327 },
                        "progress_summary": {
                            "discharged_by_safety": false,
                            "tier0_count": 3592,
                            "tier1_count": 76
                        }
                    }
                }
            },
            "protocol_progress": {
                "progress_discharged_by_safety": false,
                "protocol_count": 5,
                "omission_counterexample_total": 9,
                "antt_receipt": {
                    "allow_axioms_used": false,
                    "allow_holes_used": false,
                    "dual_kernel": { "axioms_none_count": 10 }
                }
            },
            "gate_report": {
                "declared_profiles": ["c++23-debug","c++23-dev","c++23-release","c++26-debug","c++26-dev","c++26-release"],
                "unexamined_profiles": [],
                "boundary_audit": { "entry_count": 27, "violation_count": 0 },
                "budget": {
                    "summary": { "warm_cache_hit_rate": 0.0 },
                    "checks": [
                        { "phase": "cold", "metric": "elapsed_ms", "observed": "9586.4", "passed": true },
                        { "phase": "cold", "metric": "peak_memory_kib", "observed": "3874068", "passed": true },
                        { "phase": "warm", "metric": "elapsed_ms", "observed": "25344.0", "passed": true },
                        { "phase": "warm", "metric": "peak_memory_kib", "observed": "3903892", "passed": true }
                    ]
                }
            }
        })
    }

    #[test]
    fn scorecard_checks_nested_markers_in_both_reports_with_progress_priority() {
        let verify = json!({"nested": [{"allow_holes_used": true}]});
        let matrix = json!({"allow_axioms_used": [{"progress_discharged_by_safety": true}]});
        let err =
            build_scorecard_from_reports(&verify, Some(&matrix), None, None, None, None)
                .unwrap_err();
        assert!(matches!(err, GateError::Integrity(msg) if msg.contains("discharged_by_safety")));

        let clean = json!({"allow_holes_used": "true", "discharged_by_safety": [true]});
        for (v, m) in [(&verify, &clean), (&clean, &verify)] {
            let err =
                build_scorecard_from_reports(v, Some(m), None, None, None, None).unwrap_err();
            assert!(matches!(err, GateError::Integrity(msg) if msg.contains("axioms or holes")));
        }
        build_scorecard_from_reports(&clean, Some(&clean), None, None, None, None).unwrap();
    }

    #[test]
    fn builds_renders_diffs_and_enforces_soundness_fail_closed() {
        let verify = sample_verify_json();
        let matrix = json!({
            "schema_version": 6,
            "pilot_runs": [{}, {}],
            "replayed_receipts": ["a", "b"],
            "bitops_and_byteorder_checks": { "c++23-dev": {} }
        });
        let richness = SpecRichnessSummary {
            total_targets: 9069,
            concrete_functional: 737,
            opaque_placeholder: 8200,
            deleted_compile_time: 100,
            throws_or_decl_only: 32,
            pending: 0,
            provenance: SpecProvenanceSummary::default(),
        };
        let card = build_scorecard_from_reports(
            &verify,
            Some(&matrix),
            None,
            Some(richness),
            None,
            None,
        )
        .unwrap();
        assert_eq!(card.breadth.checked_targets, 50206);
        assert_eq!(card.breadth.total_targets, 53736);
        assert_eq!(card.breadth.implemented_definitions, 51168);
        assert_eq!(card.breadth.definition_coverage_pct, 93.1);
        assert_eq!(card.depth.l1_exits, 42666);
        assert_eq!(card.depth.l3_source_contracts, 1644);
        assert_eq!(card.depth.l4_matrix_pilots, 2);
        assert_eq!(card.progress.tier2_protocols, 5);
        assert_eq!(card.progress.tier2_omission_lassos, 9);
        assert_eq!(card.integrity.all_timing_and_memory_budgets_passed, Some(true));
        assert!(!card.fingerprint.is_empty());

        let md = render_scorecard_markdown(&card, None);
        assert!(md.contains("1. Breadth"));
        assert!(md.contains("2. Depth (L2)"));
        assert!(md.contains("0 / 0"));

        let mut approved = card.clone();
        approved.adequacy.candidates = 1;
        approved.adequacy.approvals = 1;
        approved.adequacy.detected_mutations = 1;
        approved.adequacy.required_mutations = 1;
        let mut uncovered = approved.clone();
        uncovered.adequacy.required_mutations += 1;
        assert!(!compare_scorecards(&uncovered, &approved).passed);
        let mut pending = approved.clone();
        pending.adequacy.candidates += 1;
        assert!(!compare_scorecards(&pending, &approved).passed);

        // Baseline regression detection
        let mut worse = card.clone();
        worse.depth.l3_source_contracts -= 10;
        let cmp = compare_scorecards(&worse, &card);
        assert!(!cmp.passed);
        assert_eq!(cmp.l3_source_contracts_delta, -10);
        assert!(cmp
            .regressions
            .iter()
            .any(|r| r.contains("l3_source_contracts")));

        // Negative control 1: discharged_by_safety == true MUST fail closed
        let mut bad_safety = verify.clone();
        bad_safety["progress"]["discharged_by_safety"] = json!(true);
        assert!(build_scorecard_from_reports(&bad_safety, None, None, None, None, None).is_err());

        // Negative control 2: allow_axioms_used == true MUST fail closed
        let mut bad_axiom = verify.clone();
        bad_axiom["protocol_progress"]["antt_receipt"]["allow_axioms_used"] = json!(true);
        assert!(build_scorecard_from_reports(&bad_axiom, None, None, None, None, None).is_err());

        // Negative control 3: unconditional_proved == true under boundaries MUST fail closed
        let mut bad_promo = verify.clone();
        bad_promo["unconditional_proved"] = json!(true);
        assert!(build_scorecard_from_reports(&bad_promo, None, None, None, None, None).is_err());

        // Declaration verdicts (L0) stay strictly disjoint from executable L1/L3/L4 counts
        // and assumed-boundary rejects unconditional_proved == true even with 0 registry entries.
        let bundle_only = json!({
            "overall_verdict": "conditional",
            "unconditional_proved": false,
            "whole_project_complete": true,
            "progress": { "discharged_by_safety": false, "outcome": "unproved", "premises": [] },
            "profiles": { "c++23-dev": {} },
            "targets": [
                { "outcome": "conditional" },
                { "outcome": "non-callable" },
                { "outcome": "interface-contract" },
                { "outcome": "assumed-boundary" }
            ]
        });
        let bcard =
            build_scorecard_from_reports(&bundle_only, None, None, None, None, None).unwrap();
        assert_eq!(bcard.breadth.total_targets, 4);
        assert_eq!(bcard.breadth.checked_targets, 4);
        assert_eq!(bcard.depth.l0_declaration_only, 3);
        assert_eq!(bcard.depth.l1_exits, 0);
        assert_eq!(bcard.depth.l3_source_contracts, 0);
        assert_eq!(bcard.depth.l4_source_and_preservation, 0);

        let mut bad_assumed = bundle_only;
        bad_assumed["unconditional_proved"] = json!(true);
        assert!(
            build_scorecard_from_reports(&bad_assumed, None, None, None, None, None).is_err()
        );

        // Three-tier closure rendering (`acyclic + well-founded + concurrent-protocol`, zero conflation)
        let mut two_tier = verify.clone();
        two_tier["exit_reports"]["c++23-dev"]["evidence"]["closure_summary"] = json!({
            "closed_acyclic_count": 7000,
            "closed_well_founded_recursive_count": 5,
            "closed_concurrent_protocol_count": 15,
        });
        let card2 =
            build_scorecard_from_reports(&two_tier, None, None, None, None, None).unwrap();
        assert_eq!(card2.trust.closure_closed_acyclic_min, Some(7000));
        assert_eq!(card2.trust.closure_closed_well_founded_min, Some(5));
        assert_eq!(card2.trust.closure_closed_concurrent_protocol_min, Some(15));
        assert_eq!(card2.trust.closure_ratio_pct, Some(98.1));
        let md2 = render_scorecard_markdown(&card2, None);
        assert!(md2.contains(
            "`>=7000` acyclic + `>=5` well-founded + `>=15` concurrent-protocol / profile"
        ));
        let tbl2 = render_scorecard_table(&card2, None);
        assert!(tbl2.contains("98.1% (7000 acyclic + 5 well-founded + 15 concurrent-protocol)"));

        // When optional tiers are 0, their fields are omitted (`None`).
        assert_eq!(card.trust.closure_closed_well_founded_min, None);
        assert_eq!(card.trust.closure_closed_concurrent_protocol_min, None);

        // WS-0: Distinguish unverified-tcb vs specification-premise and report per-target Proved vs Conditional.
        let mut ws0_verify = verify.clone();
        ws0_verify["gate_report"]["boundary_audit"] = json!({
            "entry_count": 27,
            "unverified_tcb_boundaries": 22,
            "specification_premises": 5,
            "violation_count": 0
        });
        ws0_verify["gate_report"]["proved_pure_targets"] = json!(120);
        ws0_verify["gate_report"]["conditional_tcb_targets"] = json!(45);
        let ws0_card =
            build_scorecard_from_reports(&ws0_verify, None, None, None, None, None).unwrap();
        assert_eq!(ws0_card.trust.boundary_entry_count, 27);
        assert_eq!(ws0_card.trust.unverified_tcb_boundaries, 22);
        assert_eq!(ws0_card.trust.specification_premises, 5);
        assert_eq!(ws0_card.trust.proved_pure_targets, 120);
        assert_eq!(ws0_card.trust.conditional_tcb_targets, 45);
        assert!(!ws0_card.trust.unconditional_proved);

        let ws0_md = render_scorecard_markdown(&ws0_card, None);
        assert!(ws0_md.contains("`22` `unverified-tcb`, `5` `specification-premise`"));
        assert!(ws0_md.contains("`120` `proved` (pure)"));
        assert!(ws0_md.contains("`45` `conditional` (TCB/assumptions)"));
        let ws0_tbl = render_scorecard_table(&ws0_card, None);
        assert!(ws0_tbl.contains("unverified-tcb=22, spec-premises=5"));
        assert!(ws0_tbl.contains("targets: proved=120, conditional=45"));

        // Negative control: unconditional_proved=true with unverified_tcb_boundaries > 0 fails closed.
        let mut ws0_bad_uncond = ws0_verify.clone();
        ws0_bad_uncond["unconditional_proved"] = json!(true);
        assert!(
            build_scorecard_from_reports(&ws0_bad_uncond, None, None, None, None, None).is_err()
        );

        // Negative control: inconsistent boundary class counts fail closed.
        let mut ws0_bad_sum = ws0_verify.clone();
        ws0_bad_sum["gate_report"]["boundary_audit"]["unverified_tcb_boundaries"] = json!(10);
        assert!(build_scorecard_from_reports(&ws0_bad_sum, None, None, None, None, None).is_err());

        // Negative control: target claiming `proved` with matched_boundaries or assumptions fails closed.
        let bad_target_proved = json!({
            "overall_verdict": "conditional",
            "unconditional_proved": false,
            "whole_project_complete": true,
            "progress": { "discharged_by_safety": false, "outcome": "unproved", "premises": [] },
            "profiles": { "c++23-dev": {} },
            "targets": [
                {
                    "outcome": "proved",
                    "matched_boundaries": ["ffi/secret"],
                    "assumptions": ["secret_abi_contract"]
                }
            ]
        });
        assert!(
            build_scorecard_from_reports(&bad_target_proved, None, None, None, None, None).is_err()
        );

        // Positive control: 0 unverified_tcb_boundaries + 5 specification_premises + all targets pure Proved
        // allows honest unconditional_proved = true.
        let pure_with_unused_premises = json!({
            "overall_verdict": "proved",
            "unconditional_proved": true,
            "whole_project_complete": true,
            "progress": { "discharged_by_safety": false, "outcome": "unproved", "premises": [] },
            "gate_report": {
                "declared_profiles": ["c++23-dev"],
                "unexamined_profiles": [],
                "proved_pure_targets": 10,
                "conditional_tcb_targets": 0,
                "boundary_audit": {
                    "entry_count": 5,
                    "unverified_tcb_boundaries": 0,
                    "specification_premises": 5,
                    "violation_count": 0
                }
            }
        });
        let pure_card =
            build_scorecard_from_reports(&pure_with_unused_premises, None, None, None, None, None)
                .unwrap();
        assert!(pure_card.trust.unconditional_proved);
        assert_eq!(pure_card.trust.unverified_tcb_boundaries, 0);
        assert_eq!(pure_card.trust.specification_premises, 5);
        assert_eq!(pure_card.trust.proved_pure_targets, 10);
        assert_eq!(pure_card.trust.conditional_tcb_targets, 0);
    }

    #[test]
    fn rust_summary_metrics_and_artifact_counts_cannot_certify_a_project() {
        let rust_verify = json!({
            "schema_version": 1,
            "kind": "contracts-verification-report",
            "suite": "rust-source:2packages",
            "profile": "rust-dev:2cells",
            "overall_status": "conditional",
            "target_count": 4,
            "proved_count": 2,
            "conditional_count": 2,
            "unsupported_count": 0,
            "unproved_count": 0,
            "violated_count": 0,
            "tool_error_count": 0,
            "verdicts": [
                {
                    "domain": "scalar",
                    "proof_status": "proved",
                    "active_boundaries": [],
                    "theorem_names": ["obligations.source_contract"],
                    "progress": { "outcome": "proved", "discharged_by_safety": false, "premises": [] }
                },
                {
                    "domain": "exits",
                    "proof_status": "proved",
                    "active_boundaries": [],
                    "theorem_names": ["obligations.exits_panic_free_ok"],
                    "progress": { "outcome": "unproved", "discharged_by_safety": false, "premises": [] }
                },
                {
                    "domain": "async-frame-lifetime",
                    "proof_status": "conditional",
                    "active_boundaries": [
                        { "boundary_id": "runtime/tokio", "category": "runtime" }
                    ],
                    "theorem_names": ["obligations.coroutine_frame_safety_ok"],
                    "progress": {
                        "outcome": "conditional",
                        "discharged_by_safety": false,
                        "premises": ["runnable_eventually_polled", "wake_eventually_delivered"]
                    }
                },
                {
                    "domain": "exits",
                    "proof_status": "conditional",
                    "active_boundaries": [
                        { "boundary_id": "third_party/codec", "category": "third_party" }
                    ],
                    "theorem_names": ["obligations.exits_unwind_safe_ok"],
                    "progress": {
                        "outcome": "conditional",
                        "discharged_by_safety": false,
                        "premises": ["runnable_eventually_polled", "connection_drains_eventually"]
                    }
                }
            ]
        });

        let m2_bundle = json!({
            "kind": "rust-m2-matrix-bundle",
            "receipts": [
                {
                    "schema_version": 1,
                    "kind": "rust-m2-artifact-accounting-receipt",
                    "package": "demo-core",
                    "profiles": [
                        { "profile": "rust-dev", "candidate_ceiling": 15, "total_mir_functions": 17, "executable_unproved_341": 17 },
                        { "profile": "rust-release", "candidate_ceiling": 15, "total_mir_functions": 18, "executable_unproved_341": 18 }
                    ],
                    "total_llvm_ir_files": 4,
                    "total_rlib_members": 4,
                    "total_lsda_tables": 12,
                    "total_x86_decoded_functions": 80,
                    "total_candidate_ceiling": 30,
                    "total_unproved_341": 35,
                    "progress_discharged_by_safety": false,
                    "antt_receipt": {
                        "verdict": "passed",
                        "allow_axioms_used": false,
                        "allow_holes_used": false
                    }
                }
            ]
        });

        let richness = SpecRichnessSummary {
            total_targets: 4,
            concrete_functional: 2,
            opaque_placeholder: 1,
            deleted_compile_time: 0,
            throws_or_decl_only: 1,
            pending: 0,
            provenance: SpecProvenanceSummary::default(),
        };

        // Summary rows can test arithmetic, but cannot earn proof credit.
        assert!(build_scorecard_from_reports(&rust_verify, None, None, None, None, None).is_err());
        let card = aggregate_rust_metrics(
            &rust_verify,
            Some(&m2_bundle),
            None,
            Some(richness),
            Some("demo-driver".into()),
            Some("rust".into()),
        )
        .expect("aggregate source and artifact counts");

        assert_eq!(card.language, "rust");
        assert_eq!(card.breadth.total_targets, 4);
        assert_eq!(card.breadth.checked_targets, 4);
        assert_eq!(card.breadth.missing_targets, 0);
        assert_eq!(card.breadth.declared_profiles, 1);
        assert_eq!(card.depth.l1_exits, 2);
        assert_eq!(card.depth.l1_ownership, 1);
        assert_eq!(card.depth.l3_source_contracts, 1);
        assert_eq!(card.depth.l4_source_and_preservation, 0);
        assert_eq!(
            card.depth
                .l4_matrix_extra_checks
                .get("rust_m2_candidate_ceiling_per_profile_min"),
            Some(&15)
        );
        let mut fewer = card.clone();
        fewer
            .depth
            .l4_matrix_extra_checks
            .remove("rust_m2_candidate_ceiling_per_profile_min");
        assert!(!compare_scorecards(&fewer, &card).passed);
        assert_eq!(card.depth.l4_matrix_replayed_receipts, 1);
        assert_eq!(card.depth.l4_matrix_extra_checks.get("rust_m2_total_candidate_ceiling"), Some(&30));
        assert_eq!(card.depth.l4_matrix_extra_checks.get("rust_m2_x86_decoded_functions"), Some(&80));
        assert_eq!(card.progress.tier0_per_profile_min, Some(1));
        assert_eq!(card.progress.tier1_per_profile_min, Some(1));
        assert_eq!(card.progress.tier0_and_tier1_progress_facts, 2);
        assert_eq!(card.progress.tier2_protocols, 1);
        assert_eq!(card.trust.proved_pure_targets, 2);
        assert_eq!(card.trust.conditional_tcb_targets, 2);
        assert_eq!(card.trust.boundary_entry_count, 2);
        assert!(!card.trust.whole_project_complete);
        assert!(!card.trust.unconditional_proved);
        assert_eq!(card.trust.overall_verdict, "conditional");

        // Negative control 1: forged `proved` with active_boundaries must fail closed.
        let mut forged_proved = rust_verify.clone();
        forged_proved["verdicts"][0]["active_boundaries"] =
            json!([{ "boundary_id": "ffi/secret", "category": "third_party" }]);
        assert!(aggregate_rust_metrics(&forged_proved, None, None, None, None, None).is_err());

        // Negative control 2: count mismatch must fail closed.
        let mut bad_counts = rust_verify.clone();
        bad_counts["proved_count"] = json!(99);
        assert!(aggregate_rust_metrics(&bad_counts, None, None, None, None, None).is_err());

        // Negative control 3: failed M2 certificate must fail closed.
        let mut bad_m2 = m2_bundle.clone();
        bad_m2["receipts"][0]["antt_receipt"]["verdict"] = json!("failed");
        assert!(
            aggregate_rust_metrics(&rust_verify, Some(&bad_m2), None, None, None, None)
                .is_err()
        );
    }

    #[test]
    fn rust_verification_bundle_aggregates_profiles_deps_budgets_ws0_and_tier2_theorems() {
        let mk_report = |profile: &str| {
            json!({
                "schema_version": 1,
                "kind": "contracts-verification-report",
                "suite": "rust-source:demo",
                "profile": profile,
                "overall_status": "conditional",
                "target_count": 2,
                "proved_count": 1,
                "conditional_count": 1,
                "unsupported_count": 0,
                "unproved_count": 0,
                "violated_count": 0,
                "tool_error_count": 0,
                "verdicts": [
                    {
                        "qualified_name": "demo::pure_fn",
                        "domain": "scalar",
                        "proof_status": "proved",
                        "active_boundaries": [],
                        "theorem_names": ["obligations.source_contract"],
                        "progress": { "outcome": "proved", "discharged_by_safety": false, "premises": [] }
                    },
                    {
                        "qualified_name": "demo::async_req",
                        "domain": "exits",
                        "proof_status": "conditional",
                        "active_boundaries": [
                            { "boundary_id": "progress/request", "category": "impossibility" },
                            { "boundary_id": "ffi/tls", "category": "ffi" }
                        ],
                        "theorem_names": [
                            "obligations.exits_panic_free_ok",
                            "obligations.progress_leads_ok",
                            "obligations.omission_refutes_progress"
                        ],
                        "progress": {
                            "outcome": "conditional",
                            "discharged_by_safety": false,
                            "premises": ["runnable_eventually_polled", "peer_response_or_error"]
                        }
                    }
                ]
            })
        };
        let dep_report = json!({
            "schema_version": 1,
            "kind": "contracts-verification-report",
            "suite": "rust-source:demo",
            "profile": "rust-dev",
            "overall_status": "conditional",
            "target_count": 3,
            "proved_count": 2,
            "conditional_count": 1,
            "unsupported_count": 0,
            "unproved_count": 0,
            "violated_count": 0,
            "tool_error_count": 0,
            "verdicts": [
                { "qualified_name": "demo::entry", "proof_status": "conditional" },
                { "qualified_name": "pure_dep::f1", "proof_status": "proved" },
                { "qualified_name": "pure_dep::f2", "proof_status": "proved" }
            ]
        });
        let budget = json!({
            "summary": {
                "incremental_elapsed_ms": 12000.0,
                "incremental_peak_memory_kib": 524288,
                "incremental_cache_hit_rate": 0.92
            },
            "checks": [
                { "phase": "incremental", "metric": "elapsed_ms", "observed": "12000", "passed": true },
                { "phase": "incremental", "metric": "peak_memory_kib", "observed": "524288", "passed": true }
            ]
        });
        let bundle = json!({
            "kind": "rust-verification-bundle",
            "reports": [mk_report("rust-dev:cargo-check"), mk_report("rust-release:cargo-check")],
            "dep_reports": [dep_report],
            "budgets": [budget],
            "boundary_classes": {
                "progress/request": "specification-premise",
                "ffi/tls": "unverified-tcb"
            }
        });
        let card = aggregate_rust_metrics(
            &bundle,
            None,
            None,
            None,
            Some("demo".into()),
            Some("rust".into()),
        )
        .unwrap();
        assert_eq!(card.breadth.declared_profiles, 2);
        assert_eq!(card.breadth.examined_profiles, 2);
        assert_eq!(card.trust.boundary_entry_count, 2);
        assert_eq!(card.trust.specification_premises, 1);
        assert_eq!(card.trust.unverified_tcb_boundaries, 1);
        assert_eq!(card.trust.imported_verified_dependencies, 1);
        assert_eq!(card.progress.tier2_protocols, 2);
        assert_eq!(card.progress.tier2_omission_lassos, 2);
        assert_eq!(card.progress.tier2_antt_theorems, 4);
        assert_eq!(card.integrity.warm_cache_hit_rate, Some(0.92));
        assert_eq!(card.integrity.warm_elapsed_ms, Some(12000.0));
        assert_eq!(card.integrity.warm_peak_memory_kib, Some(524288));
        assert_eq!(card.integrity.all_timing_and_memory_budgets_passed, Some(true));
    }

    #[test]
    fn rust_breadth_counts_each_target_in_unequal_profiles_once() {
        // Arithmetic only. These summary rows cannot create a scorecard
        // through the verification entry point.
        let report = |size: usize| {
            let mut rows = vec![json!({"proof_status": "proved"}), json!({"proof_status": "conditional"})];
            rows.resize(size, json!({"proof_status": "unsupported"}));
            json!({
                "target_count": size, "proved_count": 1, "conditional_count": 1,
                "unsupported_count": size - 2, "verdicts": rows
            })
        };
        let bundle = json!({"kind": "rust-verification-bundle", "reports": [report(2), report(3)]});
        let specs = SpecRichnessSummary { total_targets: 5, pending: 5, ..Default::default() };
        let card = aggregate_rust_metrics(&bundle, None, None, Some(specs), None, None).unwrap();
        assert_eq!(card.breadth.total_targets, 5);
        assert_eq!(card.breadth.checked_targets, 4);
        assert_eq!(card.breadth.missing_targets, 1);
        assert_eq!(card.breadth.inventory_coverage_pct, 80.0);
        assert_eq!(card.breadth.definition_coverage_pct, 80.0);
        assert_eq!(card.depth.l2_spec_richness.unwrap().total_targets, 5);
        assert_eq!(card.trust.proved_pure_targets, 2);
        assert_eq!(card.trust.conditional_tcb_targets, 2);
    }

    #[test]
    fn scorecard_tracks_unlowered_clauses_theorem_strength_and_independent_spec_ratio() {
        let mut verify = sample_verify_json();
        verify["exit_reports"]["c++23-dev"]["evidence"]["functional_summary"] = json!({
            "verified_count": 100,
            "structural_ast_audit_count": 95,
            "semantic_vc_proved_count": 5,
            "unverified_target_count": 2,
            "unlowered_clause_count": 4,
            "family_counts": {},
            "unverified_targets": []
        });
        let richness = SpecRichnessSummary {
            total_targets: 4,
            concrete_functional: 4,
            opaque_placeholder: 0,
            deleted_compile_time: 0,
            throws_or_decl_only: 0,
            pending: 0,
            provenance: SpecProvenanceSummary {
                inferred: 1,
                independent: 1,
                rfc: 1,
                bug_regression: 1,
                unspecified: 0,
            },
        };
        let card =
            build_scorecard_from_reports(&verify, None, None, Some(richness), None, None).unwrap();
        assert_eq!(card.depth.unlowered_clause_count, 4);
        assert_eq!(card.depth.l3_structural_ast_audits, 95);
        assert_eq!(card.depth.l3_semantic_vc_proved, 5);
        assert_eq!(card.depth.independent_spec_ratio, Some(0.75));
        assert_eq!(card.depth.l2_provenance.as_ref().unwrap().rfc, 1);
        assert_eq!(card.depth.l2_provenance.as_ref().unwrap().bug_regression, 1);

        let md = render_scorecard_markdown(&card, None);
        assert!(md.contains("independent_spec_ratio"));
        assert!(md.contains("**75.0%** (`3 / 4` independent"));
        assert!(md.contains("`structural-ast-audit=95`, `semantic-vc-proved=5`, `unlowered_clause_count=4`"));

        let tbl = render_scorecard_table(&card, None);
        assert!(tbl.contains("75.0% independent (3/4"));
        assert!(tbl.contains("structural-ast-audit=95, semantic-vc-proved=5, unlowered_clauses=4"));

        // Increasing unlowered_clause_count relative to baseline MUST trigger regression!
        let mut regressed = card.clone();
        regressed.depth.unlowered_clause_count = 6;
        let cmp = compare_scorecards(&regressed, &card);
        assert!(!cmp.passed);
        assert_eq!(cmp.unlowered_clause_count_delta, 2);
        assert!(cmp
            .regressions
            .iter()
            .any(|r| r.contains("unlowered_clause_count regressed by +2")));

        // Negative control 1: top-level unlowered_clause_count underreporting subreports fails closed!
        let mut forged_low = verify.clone();
        forged_low["unlowered_clause_count"] = json!(1);
        assert!(build_scorecard_from_reports(&forged_low, None, None, None, None, None).is_err());

        // Negative control 2: target claiming discharged verdict with unlowered_clause_count > 0 fails closed!
        let forged_target = json!({
            "overall_verdict": "conditional",
            "unconditional_proved": false,
            "whole_project_complete": false,
            "progress": { "discharged_by_safety": false, "outcome": "unproved", "premises": [] },
            "profiles": { "c++23-dev": {} },
            "targets": [
                { "outcome": "conditional", "unlowered_clause_count": 2 }
            ]
        });
        assert!(
            build_scorecard_from_reports(&forged_target, None, None, None, None, None).is_err()
        );
    }

    #[test]
    fn scorecard_tracks_vc_bug_refutation_rate_gates_regressions_and_fails_closed() {
        let verify = sample_verify_json();
        assert!(parse_vc_benchmark_summary(&json!({"total":16,"buggy_refuted":16,"fixed_verified":16})).is_err());
        fn reseal(v: &mut Value) {
            v["fingerprint"] = json!("");
            v["fingerprint"] = json!(canonical_json_sha256(v).unwrap());
        }
        use contracts_verify::vc::{discover_clang_driver, VcBenchmarkSuite};
        let Ok(runner) = contracts_antt::AnTTRunner::discover() else {
            assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
            return;
        };
        let report = VcBenchmarkSuite::standard_systems_cpp_suite()
            .run(&discover_clang_driver().unwrap(), Some(&runner))
            .unwrap();
        let vc_bench = serde_json::to_value(report).unwrap();
        for (field, value) in [
            ("buggy_model_verified", json!(false)),
            ("buggy_counterexamples", json!([])),
            ("fixed_antt_receipt_sha256", json!("")),
            ("fixed_antt_axioms_none_count", json!(0)),
            ("fixed_progress_discharged_by_safety", json!(true)),
        ] {
            let mut altered = vc_bench.clone();
            altered["cases"][0][field] = value;
            reseal(&mut altered);
            assert!(parse_vc_benchmark_summary(&altered).is_err(), "{field}");
        }
        let mut duplicate = vc_bench.clone();
        duplicate["cases"][0] = vc_bench["cases"][1].clone();
        reseal(&mut duplicate);
        assert!(parse_vc_benchmark_summary(&duplicate).is_err());
        let mut stale = vc_bench.clone();
        stale["cases"][0]["diagnostic"] = json!("changed");
        assert!(parse_vc_benchmark_summary(&stale).is_err());

        let card =
            build_scorecard_from_reports(&verify, None, Some(&vc_bench), None, None, None).unwrap();
        assert_eq!(card.integrity.vc_bug_refutation_rate, Some(1.0));
        assert_eq!(card.integrity.vc_benchmark_cases_refuted, Some(16));
        assert_eq!(card.integrity.vc_benchmark_cases_total, Some(16));
        let sum = card.integrity.vc_refutation_summary.as_ref().unwrap();
        assert_eq!(sum.fixed_pass_rate, 1.0);
        assert_eq!(sum.dual_kernel_verified_cases, 16);

        let md = render_scorecard_markdown(&card, None);
        assert!(md.contains("VC Bug Refutation Rate (`vc_bug_refutation_rate`)"));
        assert!(md.contains("**100.0%** (`16 / 16` buggy refuted, `16 / 16` fixed verified, `16` dual-kernel AnTT)"));

        let tbl = render_scorecard_table(&card, None);
        assert!(tbl.contains("5. VC Refute   : 100.0% (16/16 buggy refuted, 16/16 fixed verified, 16 dual-kernel AnTT)"));

        let json_str = render_scorecard_json(&card, None).unwrap();
        assert!(json_str.contains("\"vc_bug_refutation_rate\": 1.0"));

        // Regression check: dropping vc_bug_refutation_rate MUST fail baseline comparison!
        let mut dropped_bench = vc_bench.clone();
        dropped_bench["buggy_refuted"] = json!(15);
        dropped_bench["vc_bug_refutation_rate"] = json!(15.0 / 16.0);
        dropped_bench["cases"][0]["buggy_refuted"] = json!(false);
        reseal(&mut dropped_bench);
        let regressed = build_scorecard_from_reports(
            &verify,
            None,
            Some(&dropped_bench),
            None,
            None,
            None,
        )
        .unwrap();
        let cmp = compare_scorecards(&regressed, &card);
        assert!(!cmp.passed);
        assert!(cmp.vc_bug_refutation_rate_delta.unwrap() < 0.0);
        assert!(cmp
            .regressions
            .iter()
            .any(|r| r.contains("vc_bug_refutation_rate regressed")));
        let md_cmp = render_scorecard_markdown(&regressed, Some(&cmp));
        assert!(md_cmp.contains("`-6.2%`") || md_cmp.contains("`-6.3%`"));

        // Regression check: omitting benchmark when baseline had one MUST fail!
        let missing_bench =
            build_scorecard_from_reports(&verify, None, None, None, None, None).unwrap();
        let cmp_missing = compare_scorecards(&missing_bench, &card);
        assert!(!cmp_missing.passed);
        assert!(cmp_missing
            .regressions
            .iter()
            .any(|r| r.contains("vc_bug_refutation_rate regressed: missing")));

        // Negative control 1: forged vc_bug_refutation_rate disagrees with buggy_refuted/total.
        let mut forged_rate = vc_bench.clone();
        forged_rate["buggy_refuted"] = json!(8);
        forged_rate["vc_bug_refutation_rate"] = json!(1.0);
        reseal(&mut forged_rate);
        assert!(
            build_scorecard_from_reports(&verify, None, Some(&forged_rate), None, None, None)
                .is_err()
        );

        // Negative control 2: benchmark with allow_axioms_used == true fails closed.
        let mut bad_axioms = vc_bench.clone();
        bad_axioms["allow_axioms_used"] = json!(true);
        assert!(
            build_scorecard_from_reports(&verify, None, Some(&bad_axioms), None, None, None)
                .is_err()
        );

        // Negative control 3: case claiming buggy_refuted=true without buggy_model_verified=true fails closed.
        let forged_case = json!({
            "schema_version": 1,
            "kind": "vc-refutation-benchmark-report",
            "suite_name": "forged",
            "total": 1,
            "buggy_refuted": 1,
            "fixed_verified": 1,
            "vc_bug_refutation_rate": 1.0,
            "fixed_pass_rate": 1.0,
            "allow_axioms_used": false,
            "allow_holes_used": false,
            "progress_discharged_by_safety": false,
            "cases": [
                { "id": "x", "buggy_refuted": true, "buggy_model_verified": false, "fixed_verified": true }
            ]
        });
        assert!(
            build_scorecard_from_reports(&verify, None, Some(&forged_case), None, None, None)
                .is_err()
        );
    }

    #[test]
    fn scorecard_surfaces_separate_unwind_public_api_anti_masking_and_error_source_metrics() {
        let rust_report = json!({
            "schema_version": 1,
            "kind": "contracts-verification-report",
            "suite": "rust-source:demo",
            "profile": "rust-dev",
            "overall_status": "conditional",
            "target_count": 3,
            "proved_count": 1,
            "conditional_count": 2,
            "unsupported_count": 0,
            "unproved_count": 0,
            "violated_count": 0,
            "tool_error_count": 0,
            "verdicts": [
                {
                    "target_id": "t1",
                    "qualified_name": "demo::pure_with_warn",
                    "source_file": "src/lib.rs",
                    "domain": "exits",
                    "family": "verification",
                    "annotation_status": "ready",
                    "proof_status": "proved",
                    "theorem_names": ["obligations.exits_panic_free_ok"],
                    "active_boundaries": [],
                    "progress": { "outcome": "proved", "discharged_by_safety": false, "premises": [] },
                    "diagnostic": "ok [anti-masking-warning: bb2 discards None] [missing-error-source: MyErr::Io]"
                },
                {
                    "target_id": "t2",
                    "qualified_name": "demo::pub_panicking",
                    "source_file": "src/lib.rs",
                    "domain": "exits",
                    "family": "verification",
                    "annotation_status": "ready",
                    "proof_status": "conditional",
                    "theorem_names": ["obligations.exits_unwind_safe_ok"],
                    "active_boundaries": [
                        { "boundary_id": "mir-exits-unwind-cleanup-only", "category": "third_party", "reason": "unwind", "assumption_text": "unwind" },
                        { "boundary_id": "public-api-unwind-cleanup-only", "category": "third_party", "reason": "pub-unwind", "assumption_text": "pub unwind" }
                    ],
                    "progress": { "outcome": "unproved", "discharged_by_safety": false, "premises": [] }
                },
                {
                    "target_id": "t3",
                    "qualified_name": "demo::priv_panicking",
                    "source_file": "src/lib.rs",
                    "domain": "exits",
                    "family": "verification",
                    "annotation_status": "ready",
                    "proof_status": "conditional",
                    "theorem_names": ["obligations.exits_unwind_safe_ok"],
                    "active_boundaries": [
                        { "boundary_id": "mir-exits-unwind-cleanup-only", "category": "third_party", "reason": "unwind", "assumption_text": "unwind" }
                    ],
                    "progress": { "outcome": "unproved", "discharged_by_safety": false, "premises": [] }
                }
            ]
        });

        let card = aggregate_rust_metrics(
            &rust_report,
            None,
            None,
            None,
            Some("demo".into()),
            Some("rust".into()),
        )
        .unwrap();
        assert_eq!(card.trust.proved_pure_targets, 1);
        assert_eq!(card.trust.conditional_tcb_targets, 2);
        assert_eq!(card.trust.unwind_allowed_targets, 2);
        assert_eq!(card.trust.public_api_unwind_targets, 1);
        assert_eq!(card.trust.anti_masking_warning_count, 1);
        assert_eq!(card.trust.missing_error_source_count, 1);

        let md = render_scorecard_markdown(&card, None);
        assert!(md.contains("`2` `exits(unwind)`"));
        assert!(md.contains("`1` public-API unwind"));
        assert!(md.contains("Audit Warnings"));
    }
}
