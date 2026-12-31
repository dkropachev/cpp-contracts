//! `contracts report [--run <dir>] [--combine <paths...>] [--require-completed]
//! [--require-success] [--format human|table|markdown|json|sarif]`.
//!
//! Validates `run.json` `terminal_seal`, artifact SHA-256 digests, and native
//! `schema_version = 1` report envelopes fail-closed (exiting `2` on unsealed,
//! interrupted, tool-error, symlinked, schema-invalid, or tampered inputs;
//! exiting `1` when `--require-completed` or `--require-success` is violated).

use contracts_schema::canonical::into_pretty_canonical_json_string;
use contracts_schema::reports::{
    validate_report_value, CombinedReport, ReportBatch, ReportEnvelope, ReportKind,
    ReportProvenance,
};
use contracts_schema::{
    read_regular_to_string, to_pretty_canonical_json_string, validate_run_seal, BoundaryVerdict,
    ExitCode, ProgressRecord, ProofStatus, RunState, ValidatedRun,
};
use serde::Serialize;
use serde_json::{json, Value};
use std::borrow::Cow;
use std::io::Write;

use crate::cli::{Cli, OutputFormat, ReportArgs};

#[derive(Serialize)]
struct ReportFinding<'a> {
    artifact: &'a str,
    rule_id: Cow<'a, str>,
    level: &'a str,
    target: &'a str,
    verdict: &'a str,
    message: Cow<'a, str>,
}

fn is_envelope_candidate(val: &Value) -> bool {
    let Some(obj) = val.as_object() else {
        return false;
    };
    obj.get("kind")
        .and_then(Value::as_str)
        .and_then(ReportKind::parse)
        .is_some()
        && obj.contains_key("provenance")
        && obj.contains_key("outcome")
        && obj.contains_key("progress")
}

fn has_illegal_soundness_flags(val: &Value) -> Result<(), String> {
    match val {
        Value::Object(map) => {
            for k in ["discharged_by_safety", "progress_discharged_by_safety"] {
                if map.get(k).and_then(Value::as_bool) == Some(true) {
                    return Err(format!("report violated `{k} == false`"));
                }
            }
            for k in ["allow_axioms_used", "allow_holes_used"] {
                if map.get(k).and_then(Value::as_bool) == Some(true) {
                    return Err(format!("report violated `{k} == false`"));
                }
            }
            for child in map.values() {
                has_illegal_soundness_flags(child)?;
            }
            Ok(())
        }
        Value::Array(arr) => {
            for child in arr {
                has_illegal_soundness_flags(child)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn parse_boundary_verdict(s: &str) -> BoundaryVerdict {
    match s {
        "proved" => BoundaryVerdict::Proved,
        "conditional" => BoundaryVerdict::Conditional,
        "violated" => BoundaryVerdict::Violated,
        "unsupported" => BoundaryVerdict::Unsupported,
        "tool-error" => BoundaryVerdict::ToolError,
        _ => BoundaryVerdict::Unproved,
    }
}

/// Normalize standalone native Rust `contracts-verification-report` and
/// `rust-m2-executable-assurance-receipt` JSON artifacts into validated
/// `schema_version = 1` `ReportEnvelope` values for `contracts report --combine`.
/// All other inputs pass through untouched to fail-closed `ReportBatch` validation.
fn normalize_report_for_combine(val: Value) -> Result<Value, String> {
    let kind = val.get("kind").and_then(Value::as_str);
    match kind {
        Some("contracts-verification-report") => {
            if val.get("schema_version").and_then(Value::as_u64) != Some(1) {
                return Err("contracts-verification-report requires schema_version=1".into());
            }
            has_illegal_soundness_flags(&val)?;
            let target_count = val
                .get("target_count")
                .and_then(Value::as_u64)
                .ok_or("contracts-verification-report missing `target_count`")?;
            let proved = val.get("proved_count").and_then(Value::as_u64).unwrap_or(0);
            let conditional = val
                .get("conditional_count")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let unsupported = val
                .get("unsupported_count")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let unproved = val
                .get("unproved_count")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let violated = val
                .get("violated_count")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let tool_error = val
                .get("tool_error_count")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            if proved + conditional + unsupported + unproved + violated + tool_error != target_count
            {
                return Err(
                    "contracts-verification-report verdict counts do not sum to target_count"
                        .into(),
                );
            }
            let overall_str = val
                .get("overall_status")
                .and_then(Value::as_str)
                .ok_or("contracts-verification-report missing `overall_status`")?;
            let profile = val
                .get("profile")
                .and_then(Value::as_str)
                .unwrap_or("default")
                .split(':')
                .next()
                .unwrap_or("default")
                .to_string();
            let mut progress_violated = false;
            let mut has_cond_progress = false;
            let mut premises = std::collections::BTreeSet::new();
            if let Some(verdicts) = val.get("verdicts").and_then(Value::as_array) {
                if verdicts.len() as u64 != target_count {
                    return Err(
                        "contracts-verification-report verdicts.len() != target_count".into(),
                    );
                }
                for v in verdicts {
                    if let Some(p) = v.get("progress") {
                        match p.get("outcome").and_then(Value::as_str) {
                            Some("violated") => progress_violated = true,
                            Some("conditional") => {
                                has_cond_progress = true;
                                if let Some(arr) = p.get("premises").and_then(Value::as_array) {
                                    for item in arr.iter().filter_map(Value::as_str) {
                                        premises.insert(item.to_string());
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            let outcome = if progress_violated {
                BoundaryVerdict::Violated
            } else {
                parse_boundary_verdict(overall_str)
            };
            let progress = if progress_violated {
                ProgressRecord {
                    outcome: ProofStatus::Violated,
                    discharged_by_safety: false,
                    premises: Vec::new(),
                }
            } else if has_cond_progress {
                ProgressRecord {
                    outcome: ProofStatus::Conditional,
                    discharged_by_safety: false,
                    premises: premises.into_iter().collect(),
                }
            } else {
                ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: Vec::new(),
                }
            };
            let succeeded = target_count > 0
                && unsupported == 0
                && unproved == 0
                && violated == 0
                && tool_error == 0
                && !progress_violated;
            let mut prov = ReportProvenance::new("contracts-verify");
            if !profile.trim().is_empty() {
                prov.declared_profiles.push(profile.clone());
                prov.examined_profiles.push(profile);
            }
            let rev = val
                .get("source_revision")
                .and_then(Value::as_str)
                .map(ToString::to_string);
            prov.source_revision = rev.clone();
            let payload = json!({
                "suite": val.get("suite").cloned().unwrap_or(Value::Null),
                "profile": val.get("profile").cloned().unwrap_or(Value::Null),
                "receipt_sha256": val.get("receipt_sha256").cloned().unwrap_or(Value::Null),
                "target_count": target_count,
                "proved_count": proved,
                "conditional_count": conditional,
                "unsupported_count": unsupported,
                "unproved_count": unproved,
                "violated_count": violated,
                "tool_error_count": tool_error,
                "unlowered_clause_count": val.get("unlowered_clause_count").cloned().unwrap_or(json!(0)),
                "structural_ast_audit_count": val.get("structural_ast_audit_count").cloned().unwrap_or(json!(0)),
                "semantic_vc_proved_count": val.get("semantic_vc_proved_count").cloned().unwrap_or(json!(0)),
            });
            let env = ReportEnvelope::new(
                ReportKind::RustProofSuite,
                rev,
                prov,
                outcome,
                progress,
                true,
                succeeded,
                payload,
            )
            .map_err(|e| e.to_string())?;
            serde_json::to_value(env).map_err(|e| e.to_string())
        }
        Some("rust-m2-executable-assurance-receipt") => {
            if val.get("schema_version").and_then(Value::as_u64) != Some(1) {
                return Err(
                    "rust-m2-executable-assurance-receipt requires schema_version=1".into(),
                );
            }
            has_illegal_soundness_flags(&val)?;
            let cert_verdict = val
                .get("antt_receipt")
                .and_then(|a| a.get("verdict"))
                .and_then(Value::as_str);
            let passed = cert_verdict == Some("passed");
            let outcome = if passed {
                BoundaryVerdict::Conditional
            } else {
                BoundaryVerdict::Violated
            };
            let mut prov = ReportProvenance::new("contracts-exec-rust");
            if let Some(profs) = val.get("profiles").and_then(Value::as_array) {
                for p in profs {
                    if let Some(id) = p
                        .get("profile")
                        .or_else(|| p.get("id"))
                        .and_then(Value::as_str)
                    {
                        prov.declared_profiles.push(id.to_string());
                        prov.examined_profiles.push(id.to_string());
                    }
                }
            }
            let payload = json!({
                "package": val.get("package").cloned().unwrap_or(Value::Null),
                "receipt_sha256": val.get("receipt_sha256").cloned().unwrap_or(Value::Null),
                "total_llvm_ir_files": val.get("total_llvm_ir_files").cloned().unwrap_or(json!(0)),
                "total_rlib_members": val.get("total_rlib_members").cloned().unwrap_or(json!(0)),
                "total_lsda_tables": val.get("total_lsda_tables").cloned().unwrap_or(json!(0)),
                "total_x86_decoded_functions": val.get("total_x86_decoded_functions").cloned().unwrap_or(json!(0)),
                "total_leaf_conditional": val.get("total_leaf_conditional").cloned().unwrap_or(json!(0)),
                "total_unproved_341": val.get("total_unproved_341").cloned().unwrap_or(json!(0)),
                "antt_verdict": cert_verdict,
            });
            let env = ReportEnvelope::new(
                ReportKind::PreservationEvidenceSummary,
                None,
                prov,
                outcome,
                ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: Vec::new(),
                },
                true,
                passed,
                payload,
            )
            .map_err(|e| e.to_string())?;
            serde_json::to_value(env).map_err(|e| e.to_string())
        }
        _ => Ok(val),
    }
}

fn extract_findings(run: &ValidatedRun) -> Vec<ReportFinding<'_>> {
    let mut findings = Vec::new();
    for (artifact_name, val) in &run.artifacts {
        if let Some(violations) = val.get("violations").and_then(Value::as_array) {
            for v in violations {
                let code = v
                    .get("code")
                    .and_then(Value::as_str)
                    .unwrap_or("policy-violation");
                let message = v
                    .get("message")
                    .and_then(Value::as_str)
                    .unwrap_or("policy violation");
                let target = v
                    .get("target")
                    .or_else(|| v.get("boundary_id"))
                    .and_then(Value::as_str)
                    .unwrap_or("-");
                findings.push(ReportFinding {
                    artifact: artifact_name,
                    rule_id: Cow::Borrowed(code),
                    level: "error",
                    target,
                    verdict: "violated",
                    message: Cow::Borrowed(message),
                });
            }
        }
        if let Some(exit_reports) = val.get("exit_reports").and_then(Value::as_object) {
            for prof_report in exit_reports.values() {
                if let Some(unverified) = prof_report
                    .get("evidence")
                    .and_then(|e| e.get("functional_summary"))
                    .and_then(|fs| fs.get("unverified_targets"))
                    .and_then(Value::as_array)
                {
                    for u in unverified {
                        let target = u
                            .get("qualified_name")
                            .or_else(|| u.get("target_id"))
                            .and_then(Value::as_str)
                            .unwrap_or("unknown");
                        let diag = u
                            .get("diagnostic")
                            .and_then(Value::as_str)
                            .unwrap_or("unlowered contract clause(s)");
                        findings.push(ReportFinding {
                            artifact: artifact_name,
                            rule_id: Cow::Borrowed("contracts.verify.unlowered-clause"),
                            level: "warning",
                            target,
                            verdict: "unsupported",
                            message: Cow::Borrowed(diag),
                        });
                    }
                }
            }
        }
        if let Some(targets) = val.get("targets").and_then(Value::as_array) {
            for t in targets {
                let name = t
                    .get("target")
                    .or_else(|| t.get("name"))
                    .and_then(Value::as_str)
                    .unwrap_or("unknown");
                let verdict = t
                    .get("verdict")
                    .and_then(Value::as_str)
                    .unwrap_or("unproved");
                let level = match verdict {
                    "violated" | "tool-error" => "error",
                    "unsupported" | "unproved" | "unexamined" => "warning",
                    _ => "note",
                };
                findings.push(ReportFinding {
                    artifact: artifact_name,
                    rule_id: Cow::Owned(format!("target-verdict/{verdict}")),
                    level,
                    target: name,
                    verdict,
                    message: Cow::Owned(format!("Target `{name}` recorded verdict `{verdict}`")),
                });
            }
        }
    }
    findings
}

pub fn run<W1: Write, W2: Write>(
    _cli: &Cli,
    args: &ReportArgs,
    fmt: OutputFormat,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    if args.run.is_none() && args.combine.is_empty() {
        let _ = writeln!(
            err,
            "contracts report: requires `--run <dir>` and/or `--combine <paths...>`"
        );
        return ExitCode::ToolOrIntegrityError;
    }

    let require_completed = args.require_completed || args.require_success;

    let mut batch =
        (!args.combine.is_empty()).then(|| ReportBatch::with_capacity(args.combine.len()));

    // Validate optional sealed run directory first.
    let validated_run = if let Some(ref run_dir) = args.run {
        let mut validated = match validate_run_seal(run_dir) {
            Ok(v) => v,
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts report: fail-closed run seal verification failed for `{}`: {e}",
                    run_dir.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        };
        // Validate any embedded native ReportEnvelope artifacts fail-closed.
        for (name, val) in &mut validated.artifacts {
            if is_envelope_candidate(val) {
                let result = match &mut batch {
                    // Combined output only needs the checked envelopes. Run-only
                    // output still renders the original sealed artifacts.
                    Some(batch) => batch.push(Cow::Owned(val.take())),
                    None => validate_report_value(val).map(drop),
                };
                if let Err(e) = result {
                    let _ = writeln!(
                        err,
                        "contracts report: invalid native report envelope in `{name}`: {e}"
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
        if require_completed && validated.manifest.state != RunState::Completed {
            let _ = writeln!(
                err,
                "contracts report: run `{}` is not completed (state={})",
                run_dir.display(),
                validated.manifest.state
            );
            return ExitCode::GateFailed;
        }
        if args.require_success && validated.manifest.exit_code != Some(0) {
            let _ = writeln!(
                err,
                "contracts report: run `{}` did not succeed (exit_code={:?})",
                run_dir.display(),
                validated.manifest.exit_code
            );
            return ExitCode::GateFailed;
        }
        Some(validated)
    } else {
        None
    };

    if let Some(mut batch) = batch {
        // The batch owns the checked envelopes. Release the original artifacts.
        drop(validated_run);
        for path in &args.combine {
            let text = match read_regular_to_string(path) {
                Ok(t) => t,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts report: failed to read report `{}`: {e}",
                        path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let val: Value = match serde_json::from_str(&text) {
                Ok(v) => v,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts report: invalid JSON in `{}`: {e}",
                        path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let val = match normalize_report_for_combine(val) {
                Ok(v) => v,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts report: fail-closed report validation failed for `{}`: {e}",
                        path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            if let Err(e) = batch.push(Cow::Owned(val)) {
                let _ = writeln!(
                    err,
                    "contracts report: fail-closed report validation failed for `{}`: {e}",
                    path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        }

        let combined = match batch.finish() {
            Ok(c) => c,
            Err(e) => {
                let _ = writeln!(err, "contracts report: combine_reports failed: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        };

        let gate_failed = (require_completed && !combined.completed)
            || (args.require_success && (!combined.completed || !combined.succeeded));

        match fmt {
            OutputFormat::Human | OutputFormat::Table => render_combined_table(&combined, out),
            OutputFormat::Markdown => render_combined_markdown(&combined, out),
            OutputFormat::Json => render_combined_json(&combined, out),
            OutputFormat::Sarif => render_combined_sarif(&combined, out),
        }

        if gate_failed {
            let _ = writeln!(
                err,
                "contracts report: combined report failed completion/success gate (completed={}, succeeded={}, outcome={})",
                combined.completed, combined.succeeded, combined.overall_outcome
            );
            return ExitCode::GateFailed;
        }
        return ExitCode::Pass;
    }

    let validated = validated_run.expect("run is present when combine is empty");
    let findings = extract_findings(&validated);

    match fmt {
        OutputFormat::Human | OutputFormat::Table => render_table(&validated, &findings, out),
        OutputFormat::Markdown => render_markdown(&validated, &findings, out),
        OutputFormat::Json => render_json(&validated, &findings, out),
        OutputFormat::Sarif => render_sarif(&validated, &findings, out),
    }

    ExitCode::Pass
}

fn render_combined_table<W: Write>(combined: &CombinedReport, out: &mut W) {
    let rev = combined.source_revision.as_deref().unwrap_or("<none>");
    let _ = writeln!(
        out,
        "+-------------------+------------------------------------------------------------------+"
    );
    let _ = writeln!(
        out,
        "| Field             | Value                                                            |"
    );
    let _ = writeln!(
        out,
        "+-------------------+------------------------------------------------------------------+"
    );
    let _ = writeln!(out, "| Kind              | {:<64} |", combined.kind);
    let _ = writeln!(
        out,
        "| Overall Outcome   | {:<64} |",
        combined.overall_outcome.to_string()
    );
    let _ = writeln!(
        out,
        "| Completed         | {:<64} |",
        combined.completed.to_string()
    );
    let _ = writeln!(
        out,
        "| Succeeded         | {:<64} |",
        combined.succeeded.to_string()
    );
    let _ = writeln!(out, "| Source Revision   | {:<64} |", rev);
    let _ = writeln!(
        out,
        "| Progress          | {:<64} |",
        format!(
            "{} (discharged_by_safety={})",
            combined.progress.outcome, combined.progress.discharged_by_safety
        )
    );
    let _ = writeln!(out, "| Report SHA-256    | {:<64} |", combined.report_sha256);
    let _ = writeln!(
        out,
        "+-------------------+------------------------------------------------------------------+"
    );
    let _ = writeln!(out, "\nCombined Reports ({}):", combined.report_count);
    for env in &combined.reports {
        let _ = writeln!(
            out,
            "  - {:<36} outcome={} completed={} succeeded={} generator={}",
            env.kind.as_str(),
            env.outcome,
            env.completed,
            env.succeeded,
            env.provenance.generator
        );
    }
}

fn render_combined_markdown<W: Write>(combined: &CombinedReport, out: &mut W) {
    let rev = combined.source_revision.as_deref().unwrap_or("<none>");
    let _ = writeln!(out, "# Combined Contract Verification Report\n");
    let _ = writeln!(out, "| Field | Value |");
    let _ = writeln!(out, "| --- | --- |");
    let _ = writeln!(out, "| Overall Outcome | `{}` |", combined.overall_outcome);
    let _ = writeln!(out, "| Completed | `{}` |", combined.completed);
    let _ = writeln!(out, "| Succeeded | `{}` |", combined.succeeded);
    let _ = writeln!(out, "| Source Revision | `{rev}` |");
    let _ = writeln!(
        out,
        "| Progress | `{}` (`discharged_by_safety={}`) |",
        combined.progress.outcome, combined.progress.discharged_by_safety
    );
    let _ = writeln!(out, "| Report SHA-256 | `{}` |\n", combined.report_sha256);
    let _ = writeln!(out, "## Stages\n");
    let _ = writeln!(out, "| Kind | Outcome | Completed | Succeeded | Generator |");
    let _ = writeln!(out, "| --- | --- | --- | --- | --- |");
    for env in &combined.reports {
        let _ = writeln!(
            out,
            "| `{}` | `{}` | `{}` | `{}` | `{}` |",
            env.kind, env.outcome, env.completed, env.succeeded, env.provenance.generator
        );
    }
}

fn render_combined_json<W: Write>(combined: &CombinedReport, out: &mut W) {
    if let Ok(s) = to_pretty_canonical_json_string(combined) {
        let _ = write!(out, "{s}");
    }
}

fn render_combined_sarif<W: Write>(combined: &CombinedReport, out: &mut W) {
    let mut results = Vec::with_capacity(combined.reports.len());
    for env in &combined.reports {
        let level = match env.outcome.as_str() {
            "violated" | "tool-error" => "error",
            "unsupported" | "unproved" | "unexamined" => "warning",
            _ => "note",
        };
        results.push(json!({
            "ruleId": format!("report/{}", env.kind.as_str()),
            "level": level,
            "message": {
                "text": format!(
                    "Stage `{}` completed={} succeeded={} outcome={}",
                    env.kind, env.completed, env.succeeded, env.outcome
                )
            },
            "properties": {
                "kind": env.kind.as_str(),
                "outcome": env.outcome.as_str(),
                "completed": env.completed,
                "succeeded": env.succeeded,
            }
        }));
    }
    let mut sarif = json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "contracts-report",
                    "version": env!("CARGO_PKG_VERSION"),
                }
            },
            "properties": {
                "overall_outcome": combined.overall_outcome.as_str(),
                "completed": combined.completed,
                "succeeded": combined.succeeded,
                "report_sha256": combined.report_sha256,
            },
            "results": [],
        }]
    });
    sarif["runs"][0]["results"] = Value::Array(results);
    write_json_value(sarif, out);
}

fn render_table<W: Write>(run: &ValidatedRun, findings: &[ReportFinding<'_>], out: &mut W) {
    let seal = run.manifest.terminal_seal.as_deref().unwrap_or("<missing>");
    let _ = writeln!(out, "+------------------+------------------------------------------------------------------+");
    let _ = writeln!(out, "| Field            | Value                                                            |");
    let _ = writeln!(out, "+------------------+------------------------------------------------------------------+");
    let _ = writeln!(out, "| Command          | {:<64} |", run.manifest.command);
    let _ = writeln!(out, "| State            | {:<64} |", run.manifest.state.to_string());
    let _ = writeln!(
        out,
        "| Exit Code        | {:<64} |",
        run.manifest
            .exit_code
            .map(|c| c.to_string())
            .unwrap_or_else(|| "-".to_string())
    );
    let _ = writeln!(out, "| Started          | {:<64} |", run.manifest.started);
    let _ = writeln!(
        out,
        "| Finished         | {:<64} |",
        run.manifest.finished.as_deref().unwrap_or("-")
    );
    let _ = writeln!(out, "| Source Root      | {:<64} |", run.manifest.source_root);
    let _ = writeln!(out, "| Terminal Seal    | {:<64} |", seal);
    let _ = writeln!(out, "+------------------+------------------------------------------------------------------+");
    let _ = writeln!(out, "\nVerified Artifacts ({}):", run.manifest.artifacts.len());
    for (name, digest) in &run.manifest.artifacts {
        let _ = writeln!(out, "  - {name:<32} sha256:{digest}");
    }
    if !findings.is_empty() {
        let _ = writeln!(out, "\nFindings ({}):", findings.len());
        for f in findings {
            let _ = writeln!(
                out,
                "  - [{}] ({}) {}: {}",
                f.level.to_uppercase(),
                f.rule_id,
                f.target,
                f.message
            );
        }
    }
}

fn render_markdown<W: Write>(run: &ValidatedRun, findings: &[ReportFinding<'_>], out: &mut W) {
    let seal = run.manifest.terminal_seal.as_deref().unwrap_or("<missing>");
    let _ = writeln!(out, "# Contracts Verification Run Report\n");
    let _ = writeln!(out, "| Field | Value |");
    let _ = writeln!(out, "| --- | --- |");
    let _ = writeln!(out, "| Command | `{}` |", run.manifest.command);
    let _ = writeln!(out, "| State | `{}` |", run.manifest.state);
    let _ = writeln!(
        out,
        "| Exit Code | `{}` |",
        run.manifest
            .exit_code
            .map(|c| c.to_string())
            .unwrap_or_else(|| "-".to_string())
    );
    let _ = writeln!(out, "| Started | `{}` |", run.manifest.started);
    let _ = writeln!(
        out,
        "| Finished | `{}` |",
        run.manifest.finished.as_deref().unwrap_or("-")
    );
    let _ = writeln!(out, "| Terminal Seal | `{seal}` |\n");

    let _ = writeln!(out, "## Verified Artifacts\n");
    let _ = writeln!(out, "| Artifact | SHA-256 |");
    let _ = writeln!(out, "| --- | --- |");
    for (name, digest) in &run.manifest.artifacts {
        let _ = writeln!(out, "| `{name}` | `{digest}` |");
    }

    if !findings.is_empty() {
        let _ = writeln!(out, "\n## Findings\n");
        let _ = writeln!(out, "| Level | Rule | Target | Verdict | Message |");
        let _ = writeln!(out, "| --- | --- | --- | --- | --- |");
        for f in findings {
            let _ = writeln!(
                out,
                "| `{}` | `{}` | `{}` | `{}` | {} |",
                f.level, f.rule_id, f.target, f.verdict, f.message
            );
        }
    }
}

fn render_json<W: Write>(run: &ValidatedRun, findings: &[ReportFinding<'_>], out: &mut W) {
    let payload = json!({
        "schema_version": 1,
        "kind": "contracts-run-report",
        "seal_verified": true,
        "run_directory": run.directory.display().to_string(),
        "manifest": run.manifest,
        "artifact_count": run.artifacts.len(),
        "artifacts": run.artifacts,
        "findings": findings,
    });
    write_json_value(payload, out);
}

fn write_json_value<W: Write>(value: Value, out: &mut W) {
    if let Ok(s) = into_pretty_canonical_json_string(value) {
        let _ = write!(out, "{s}");
    }
}

fn render_sarif<W: Write>(run: &ValidatedRun, findings: &[ReportFinding<'_>], out: &mut W) {
    let mut rules = Vec::new();
    let mut seen_rules = std::collections::BTreeSet::new();
    let mut results = Vec::with_capacity(findings.len());

    for f in findings {
        if seen_rules.insert(f.rule_id.as_ref()) {
            rules.push(json!({
                "id": f.rule_id,
                "shortDescription": { "text": format!("Contract verification rule `{}`", f.rule_id) },
            }));
        }
        results.push(json!({
            "ruleId": f.rule_id,
            "level": f.level,
            "message": { "text": f.message },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": f.artifact }
                }
            }],
            "properties": {
                "target": f.target,
                "verdict": f.verdict,
            }
        }));
    }

    let mut sarif = json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "contracts",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/dkropachev/cpp-contracts",
                    "rules": [],
                }
            },
            "properties": {
                "command": run.manifest.command,
                "terminal_seal": run.manifest.terminal_seal,
                "exit_code": run.manifest.exit_code,
            },
            "results": [],
        }]
    });

    sarif["runs"][0]["tool"]["driver"]["rules"] = Value::Array(rules);
    sarif["runs"][0]["results"] = Value::Array(results);
    write_json_value(sarif, out);
}
