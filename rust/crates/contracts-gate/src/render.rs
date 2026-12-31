//! Consolidated multi-profile gate & PR CI renderers (`table`, `markdown`, `json`, `sarif` v2.1.0).

use contracts_schema::to_pretty_canonical_json_string;
use serde_json::json;
use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::ci::PrCiReport;
use crate::error::GateError;
use crate::gate::CoverageGateReport;

/// Render `CoverageGateReport` as a clean ASCII table.
pub fn render_gate_table(report: &CoverageGateReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "+----------------------------+------------------------------------------------------+"
    );
    let _ = writeln!(
        out,
        "| Field                      | Value                                                |"
    );
    let _ = writeln!(
        out,
        "+----------------------------+------------------------------------------------------+"
    );
    let _ = writeln!(out, "| Gate Status                | {:<52} |", report.status);
    let _ = writeln!(out, "| Exit Code                  | {:<52} |", report.exit_code);
    let _ = writeln!(
        out,
        "| Overall Verdict            | {:<52} |",
        report.overall_verdict.to_string()
    );
    let _ = writeln!(
        out,
        "| Whole-Project Complete     | {:<52} |",
        report.whole_project_complete
    );
    let _ = writeln!(
        out,
        "| Unconditional Proved       | {:<52} |",
        report.unconditional_proved
    );
    let _ = writeln!(
        out,
        "| Progress Discharged/Safety | {:<52} |",
        report.progress.discharged_by_safety
    );
    let _ = writeln!(
        out,
        "| Live Sidecars              | {:<52} |",
        format!(
            "{} files ({} ready / {} pending, proved=0)",
            report.annotation_readiness.sidecar_files,
            report.annotation_readiness.ready,
            report.annotation_readiness.pending
        )
    );
    let _ = writeln!(
        out,
        "| Expanded Profile Entries   | {:<52} |",
        format!(
            "{} ({} duplicates)",
            report.annotation_readiness.expanded_profile_target_entries,
            report.annotation_readiness.duplicate_entries
        )
    );
    let _ = writeln!(
        out,
        "| Per-Target Verdicts        | {:<52} |",
        format!(
            "{} proved (pure), {} conditional (TCB/assumptions)",
            report.proved_pure_targets, report.conditional_tcb_targets
        )
    );
    if report.unwind_allowed_count > 0 || report.public_api_unwind_count > 0 {
        let _ = writeln!(
            out,
            "| Unwind-Allowed Targets     | {:<52} |",
            format!(
                "{} total ({} public API)",
                report.unwind_allowed_count, report.public_api_unwind_count
            )
        );
    }
    if report.anti_masking_warning_count > 0 {
        let _ = writeln!(
            out,
            "| Anti-Masking Warnings      | {:<52} |",
            report.anti_masking_warning_count
        );
    }
    let _ = writeln!(
        out,
        "| #219 Boundary Audit        | {:<52} |",
        format!(
            "{} ({} tcb / {} premises, {} violations)",
            if report.boundary_audit.passed {
                "passed"
            } else {
                "failed"
            },
            report.boundary_audit.unverified_tcb_boundaries,
            report.boundary_audit.specification_premises,
            report.boundary_audit.violation_count
        )
    );
    if !report.imported_dependencies.is_empty() || !report.residual_dependency_boundaries.is_empty() {
        let _ = writeln!(
            out,
            "| Verified Dependencies      | {:<52} |",
            format!(
                "{} imported ({} residual boundary IDs)",
                report.imported_dependencies.len(),
                report.residual_dependency_boundaries.len()
            )
        );
    }
    let _ = writeln!(
        out,
        "+----------------------------+------------------------------------------------------+"
    );

    let _ = writeln!(out, "\nProfiles ({}):", report.profiles.len());
    let _ = writeln!(
        out,
        "  {:<18} {:<12} {:>8} {:>8} {:>8} {:>8}",
        "Profile", "Status", "Expected", "Checked", "Missing", "Pending"
    );
    for p in &report.profiles {
        let _ = writeln!(
            out,
            "  {:<18} {:<12} {:>8} {:>8} {:>8} {:>8}",
            p.profile_id,
            p.status,
            p.live_expected_targets,
            p.checked_targets,
            p.missing_live_targets,
            p.pending_targets
        );
    }

    if !report.blockers.is_empty() {
        let _ = writeln!(out, "\nBlockers ({}):", report.blockers.len());
        for b in &report.blockers {
            let _ = writeln!(
                out,
                "  - [{}] ({}) {}",
                b.severity.to_uppercase(),
                b.code,
                b.message
            );
        }
    }
    out
}

/// Render `CoverageGateReport` as GitHub-flavored Markdown.
pub fn render_gate_markdown(report: &CoverageGateReport) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Complete-Coverage CI Gate Report\n");
    let _ = writeln!(
        out,
        "> Annotation readiness (`ready`/`pending`) is strictly separate from proof verdicts; \
         safety verification NEVER discharges progress (`progress.discharged_by_safety = false`).\n"
    );
    let _ = writeln!(out, "| Metric | Value |");
    let _ = writeln!(out, "| --- | --- |");
    let _ = writeln!(out, "| Status | `{}` |", report.status);
    let _ = writeln!(out, "| Exit Code | `{}` |", report.exit_code);
    let _ = writeln!(out, "| Overall Verdict | `{}` |", report.overall_verdict);
    let _ = writeln!(
        out,
        "| Whole-Project Complete | `{}` |",
        report.whole_project_complete
    );
    let _ = writeln!(
        out,
        "| Unconditional Proved | `{}` |",
        report.unconditional_proved
    );
    let _ = writeln!(
        out,
        "| Progress Discharged By Safety | `{}` |",
        report.progress.discharged_by_safety
    );
    let _ = writeln!(
        out,
        "| Live Sidecar Readiness | `{} files`, `ready={}`, `pending={}`, `proved=0` (`proof_status=unproved`) |",
        report.annotation_readiness.sidecar_files,
        report.annotation_readiness.ready,
        report.annotation_readiness.pending
    );
    let _ = writeln!(
        out,
        "| Expanded Profile Entries | `{}` (`duplicates={}`) |",
        report.annotation_readiness.expanded_profile_target_entries,
        report.annotation_readiness.duplicate_entries
    );
    let _ = writeln!(
        out,
        "| Per-Target Verdicts | `proved_pure={}`, `conditional_tcb={}` |",
        report.proved_pure_targets, report.conditional_tcb_targets
    );
    let _ = writeln!(
        out,
        "| `#219` Boundary Audit | `passed={}`, `entries={}` (`unverified_tcb={}`, `specification_premises={}`), `violations={}`, `sha256={}` |\n",
        report.boundary_audit.passed,
        report.boundary_audit.entry_count,
        report.boundary_audit.unverified_tcb_boundaries,
        report.boundary_audit.specification_premises,
        report.boundary_audit.violation_count,
        report.boundary_audit.registry_sha256
    );

    let _ = writeln!(out, "## Per-Profile Coverage & Verification\n");
    let _ = writeln!(
        out,
        "| Profile | Status | Expected | Ready | Pending | Checked | Missing | Unobserved Files |"
    );
    let _ = writeln!(out, "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |");
    for p in &report.profiles {
        let _ = writeln!(
            out,
            "| `{}` | `{}` | {} | {} | {} | {} | {} | {} |",
            p.profile_id,
            p.status,
            p.live_expected_targets,
            p.ready_targets,
            p.pending_targets,
            p.checked_targets,
            p.missing_live_targets,
            p.unobserved_source_files.len()
        );
    }

    if !report.blockers.is_empty() {
        let _ = writeln!(out, "\n## Blockers ({})\n", report.blockers.len());
        let _ = writeln!(out, "| Severity | Code | Profile | Target | Message |");
        let _ = writeln!(out, "| --- | --- | --- | --- | --- |");
        for b in &report.blockers {
            let _ = writeln!(
                out,
                "| `{}` | `{}` | `{}` | `{}` | {} |",
                b.severity,
                b.code,
                b.profile_id.as_deref().unwrap_or("-"),
                b.target_id.as_deref().unwrap_or("-"),
                b.message
            );
        }
    }
    out
}

/// Render `CoverageGateReport` as canonical pretty-printed JSON.
pub fn render_gate_json(report: &CoverageGateReport) -> Result<String, GateError> {
    Ok(to_pretty_canonical_json_string(report)?)
}

/// Render `CoverageGateReport` as strict SARIF v2.1.0.
pub fn render_gate_sarif(report: &CoverageGateReport) -> Result<String, GateError> {
    let mut rules = Vec::new();
    let mut seen_rules = BTreeSet::new();
    let mut results = Vec::new();

    for b in &report.blockers {
        if seen_rules.insert(b.code.clone()) {
            rules.push(json!({
                "id": b.code,
                "shortDescription": { "text": format!("Coverage gate rule `{}`", b.code) },
            }));
        }
        let level = if b.severity == "incomplete" {
            "warning"
        } else {
            "error"
        };
        results.push(json!({
            "ruleId": b.code,
            "level": level,
            "message": { "text": b.message },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {
                        "uri": b.profile_id.as_deref().unwrap_or("contracts.toml")
                    }
                }
            }],
            "properties": {
                "exit_class": b.exit_class,
                "profile_id": b.profile_id,
                "target_id": b.target_id,
                "boundary_id": b.boundary_id,
            }
        }));
    }

    let sarif = json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "contracts-gate",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/dkropachev/cpp-contracts",
                    "rules": rules,
                }
            },
            "properties": {
                "status": report.status,
                "exit_code": report.exit_code,
                "overall_verdict": report.overall_verdict.to_string(),
                "whole_project_complete": report.whole_project_complete,
                "unconditional_proved": report.unconditional_proved,
                "proved_pure_targets": report.proved_pure_targets,
                "conditional_tcb_targets": report.conditional_tcb_targets,
                "unverified_tcb_boundaries": report.boundary_audit.unverified_tcb_boundaries,
                "specification_premises": report.boundary_audit.specification_premises,
                "imported_dependencies": report.imported_dependencies.len(),
                "residual_dependency_boundaries": report.residual_dependency_boundaries,
                "progress_discharged_by_safety": report.progress.discharged_by_safety,
                "report_sha256": report.report_sha256,
            },
            "results": results,
        }]
    });

    Ok(to_pretty_canonical_json_string(&sarif)?)
}

/// Render `PrCiReport` as human-readable text.
pub fn render_ci_human(report: &PrCiReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "PR CI Verification Summary: {} (exit={})",
        report.status.to_uppercase(),
        report.exit_code
    );
    if let Some(ref base) = report.base_ref {
        let _ = writeln!(out, "  Base ref:           {base}");
    }
    let _ = writeln!(out, "  Changed files:      {}", report.changed_files.len());
    let _ = writeln!(out, "  Widened sources:    {}", report.widened_sources.len());
    let _ = writeln!(
        out,
        "  Sidecar hygiene:    {} ({} files, {} errors, {} warnings)",
        if report.lint_report.passed() {
            "passed"
        } else {
            "failed"
        },
        report.lint_report.files_checked,
        report.lint_report.error_count,
        report.lint_report.warning_count
    );
    if let Some(ref diff) = report.boundary_diff {
        let _ = writeln!(
            out,
            "  #219 boundary diff: {} ({} regressions)",
            diff.status, diff.regression_count
        );
    }
    if let Some(ref telem) = report.incremental_telemetry {
        let _ = writeln!(
            out,
            "  Incremental cache:  hits={}, misses={}, hit_rate={:.2}%, elapsed={:.2}ms, peak_rss={} KiB",
            telem.cache_hits,
            telem.cache_misses,
            telem.hit_rate * 100.0,
            telem.elapsed_ms,
            telem.peak_memory_kib
        );
    }
    if let Some(ref budget) = report.budget_evaluation {
        let _ = writeln!(
            out,
            "  Budget check:       {} ({} violations)",
            budget.status,
            budget.violations.len()
        );
    }
    if !report.findings.is_empty() {
        let _ = writeln!(out, "\nFindings ({}):", report.findings.len());
        for f in &report.findings {
            let _ = writeln!(
                out,
                "  - [{}] ({}) {}:{}: {}",
                f.level.to_uppercase(),
                f.rule_id,
                f.file,
                f.line,
                f.message
            );
        }
    }
    out
}

/// Render `PrCiReport` as GitHub-flavored Markdown.
pub fn render_ci_markdown(report: &PrCiReport) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Contracts PR CI Verification Report\n");
    let _ = writeln!(out, "| Metric | Value |");
    let _ = writeln!(out, "| --- | --- |");
    let _ = writeln!(out, "| Status | `{}` (exit `{}`) |", report.status, report.exit_code);
    if let Some(ref base) = report.base_ref {
        let _ = writeln!(out, "| Base Ref | `{base}` |");
    }
    let _ = writeln!(out, "| Changed Files | `{}` |", report.changed_files.len());
    let _ = writeln!(out, "| Widened Sources | `{}` |", report.widened_sources.len());
    let _ = writeln!(
        out,
        "| Sidecar Hygiene | `passed={}`, `errors={}`, `warnings={}` |",
        report.lint_report.passed(), report.lint_report.error_count, report.lint_report.warning_count
    );
    if let Some(ref diff) = report.boundary_diff {
        let _ = writeln!(
            out,
            "| `#219` Boundary Diff | `status={}`, `regressions={}` |",
            diff.status, diff.regression_count
        );
    }
    if let Some(ref telem) = report.incremental_telemetry {
        let _ = writeln!(
            out,
            "| Incremental Telemetry | `hits={}`, `misses={}`, `hit_rate={:.4}`, `elapsed_ms={:.2}`, `peak_memory_kib={}` |",
            telem.cache_hits,
            telem.cache_misses,
            telem.hit_rate,
            telem.elapsed_ms,
            telem.peak_memory_kib
        );
    }
    if let Some(ref budget) = report.budget_evaluation {
        let _ = writeln!(
            out,
            "| Budget Check | `status={}`, `violations={}` |",
            budget.status,
            budget.violations.len()
        );
    }
    let _ = writeln!(
        out,
        "| Progress Discharged By Safety | `{}` |\n",
        report.progress.discharged_by_safety
    );

    if !report.findings.is_empty() {
        let _ = writeln!(out, "## Findings ({})\n", report.findings.len());
        let _ = writeln!(out, "| Level | Rule | Location | Message |");
        let _ = writeln!(out, "| --- | --- | --- | --- |");
        for f in &report.findings {
            let _ = writeln!(
                out,
                "| `{}` | `{}` | `{}:{}` | {} |",
                f.level, f.rule_id, f.file, f.line, f.message
            );
        }
    }
    out
}

/// Render `PrCiReport` as canonical pretty-printed JSON.
pub fn render_ci_json(report: &PrCiReport) -> Result<String, GateError> {
    Ok(to_pretty_canonical_json_string(report)?)
}

/// Render `PrCiReport` as strict SARIF v2.1.0.
pub fn render_ci_sarif(report: &PrCiReport) -> Result<String, GateError> {
    let mut rules = Vec::new();
    let mut seen_rules = BTreeSet::new();
    let mut results = Vec::new();

    for f in &report.findings {
        if seen_rules.insert(f.rule_id.clone()) {
            rules.push(json!({
                "id": f.rule_id,
                "shortDescription": { "text": format!("PR CI rule `{}`", f.rule_id) },
            }));
        }
        results.push(json!({
            "ruleId": f.rule_id,
            "level": f.level,
            "message": { "text": f.message },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": f.file },
                    "region": { "startLine": f.line.max(1) }
                }
            }]
        }));
    }

    let sarif = json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "contracts-ci",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/dkropachev/cpp-contracts",
                    "rules": rules,
                }
            },
            "properties": {
                "status": report.status,
                "exit_code": report.exit_code,
                "changed_files": report.changed_files.len(),
                "widened_sources": report.widened_sources.len(),
                "progress_discharged_by_safety": report.progress.discharged_by_safety,
            },
            "results": results,
        }]
    });

    Ok(to_pretty_canonical_json_string(&sarif)?)
}
