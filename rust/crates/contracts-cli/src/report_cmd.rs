//! `contracts report [--run <dir>] [--combine <paths...>] [--require-completed]
//! [--require-success] [--format human|table|markdown|json|sarif]`.
//!
//! Validates `run.json` `terminal_seal`, artifact SHA-256 digests, and native
//! `schema_version = 1` report envelopes fail-closed (exiting `2` on unsealed,
//! interrupted, tool-error, symlinked, schema-invalid, or tampered inputs;
//! exiting `1` when `--require-completed` or `--require-success` is violated).

use contracts_schema::reports::{
    validate_report_value, CombinedReport, ReportBatch, ReportEnvelope, ReportKind,
    ReportProvenance, REPORT_SCHEMA_VERSION,
};
use contracts_schema::{
    read_regular_to_string, to_pretty_canonical_json_string, validate_run_seal, BoundaryVerdict,
    ExitCode, ProgressRecord, ProofStatus, RunManifest, RunState, ValidatedRun,
};
use serde::Serialize;
use serde_json::{json, Value};
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::io::Write;

use crate::cli::{Cli, OutputFormat, ReportArgs};

#[derive(Serialize)]
struct ReportFinding<'a> {
    // Keep fields in canonical alphabetical key order for direct JSON streaming.
    artifact: &'a str,
    level: &'a str,
    message: Cow<'a, str>,
    rule_id: Cow<'a, str>,
    target: &'a str,
    verdict: &'a str,
}

enum CombineInput {
    Envelope(Box<ReportEnvelope>),
    Raw(Value),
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
/// `rust-m2-artifact-accounting-receipt` JSON artifacts directly into
/// `schema_version = 1` `ReportEnvelope` values for `contracts report --combine`
/// without round-tripping through `serde_json::Value` or double-validating.
/// All other inputs pass through untouched to fail-closed `ReportBatch` validation.
fn normalize_report_for_combine(mut val: Value) -> Result<CombineInput, String> {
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
            let overall_verdict = {
                let overall_str = val
                    .get("overall_status")
                    .and_then(Value::as_str)
                    .ok_or("contracts-verification-report missing `overall_status`")?;
                parse_boundary_verdict(overall_str)
            };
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
                overall_verdict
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
            let obj = val.as_object_mut().expect("object checked via kind");
            let rev = obj
                .remove("source_revision")
                .and_then(|v| match v {
                    Value::String(s) => Some(s),
                    _ => None,
                });
            prov.source_revision = rev.clone();
            let payload = json!({
                "suite": obj.remove("suite").unwrap_or(Value::Null),
                "profile": obj.remove("profile").unwrap_or(Value::Null),
                "receipt_sha256": obj.remove("receipt_sha256").unwrap_or(Value::Null),
                "target_count": target_count,
                "proved_count": proved,
                "conditional_count": conditional,
                "unsupported_count": unsupported,
                "unproved_count": unproved,
                "violated_count": violated,
                "tool_error_count": tool_error,
                "unlowered_clause_count": obj.remove("unlowered_clause_count").unwrap_or_else(|| json!(0)),
                "structural_ast_audit_count": obj.remove("structural_ast_audit_count").unwrap_or_else(|| json!(0)),
                "semantic_vc_proved_count": obj.remove("semantic_vc_proved_count").unwrap_or_else(|| json!(0)),
            });
            Ok(CombineInput::Envelope(Box::new(ReportEnvelope {
                schema_version: REPORT_SCHEMA_VERSION,
                kind: ReportKind::RustProofSuite,
                source_revision: rev,
                provenance: prov,
                outcome,
                progress,
                completed: true,
                succeeded,
                payload,
            })))
        }
        Some("rust-m2-artifact-accounting-receipt") => {
            if val.get("schema_version").and_then(Value::as_u64) != Some(1) {
                return Err(
                    "rust-m2-artifact-accounting-receipt requires schema_version=1".into(),
                );
            }
            has_illegal_soundness_flags(&val)?;
            crate::exec_cmd::validate_rust_accounting(&val)?;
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
            let obj = val.as_object_mut().expect("object checked via kind");
            let cert_verdict = obj
                .get("antt_receipt")
                .and_then(|a| a.get("verdict"))
                .and_then(Value::as_str)
                .map(str::to_owned);
            let passed = cert_verdict.as_deref() == Some("passed");
            let outcome = if passed {
                BoundaryVerdict::Unproved
            } else {
                BoundaryVerdict::Violated
            };
            let payload = json!({
                "package": obj.remove("package").unwrap_or(Value::Null),
                "receipt_sha256": obj.remove("receipt_sha256").unwrap_or(Value::Null),
                "total_llvm_ir_files": obj.remove("total_llvm_ir_files").unwrap_or_else(|| json!(0)),
                "total_rlib_members": obj.remove("total_rlib_members").unwrap_or_else(|| json!(0)),
                "total_lsda_tables": obj.remove("total_lsda_tables").unwrap_or_else(|| json!(0)),
                "total_x86_decoded_functions": obj.remove("total_x86_decoded_functions").unwrap_or_else(|| json!(0)),
                "total_candidate_ceiling": obj.remove("total_candidate_ceiling").unwrap_or_else(|| json!(0)),
                "total_unproved_341": obj.remove("total_unproved_341").unwrap_or_else(|| json!(0)),
                "antt_verdict": cert_verdict,
            });
            Ok(CombineInput::Envelope(Box::new(ReportEnvelope {
                schema_version: REPORT_SCHEMA_VERSION,
                kind: ReportKind::PreservationEvidenceSummary,
                source_revision: None,
                provenance: prov,
                outcome,
                progress: ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: Vec::new(),
                },
                completed: true,
                // Success refers to the accounting run. The executable
                // outcome above stays unproved even with a valid receipt.
                succeeded: passed,
                payload,
            })))
        }
        _ => Ok(CombineInput::Raw(val)),
    }
}

fn target_verdict_rule_id(verdict: &str) -> Cow<'static, str> {
    match verdict {
        "proved" => Cow::Borrowed("target-verdict/proved"),
        "conditional" => Cow::Borrowed("target-verdict/conditional"),
        "violated" => Cow::Borrowed("target-verdict/violated"),
        "unsupported" => Cow::Borrowed("target-verdict/unsupported"),
        "unproved" => Cow::Borrowed("target-verdict/unproved"),
        "unexamined" => Cow::Borrowed("target-verdict/unexamined"),
        "tool-error" => Cow::Borrowed("target-verdict/tool-error"),
        "non-callable" => Cow::Borrowed("target-verdict/non-callable"),
        "interface-contract" => Cow::Borrowed("target-verdict/interface-contract"),
        "assumed-boundary" => Cow::Borrowed("target-verdict/assumed-boundary"),
        other => Cow::Owned(format!("target-verdict/{other}")),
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
        for key in ["exit_reports", "generated_reports", "profiles"] {
            let Some(profiles) = val.get(key).and_then(Value::as_object) else {
                continue;
            };
            for report in profiles.values() {
                let evidence = &report["evidence"];
                let unverified = if key == "exit_reports" {
                    &evidence["functional_summary"]["unverified_targets"]
                } else {
                    &evidence["unverified_functional_targets"]
                };
                for target in unverified.as_array().into_iter().flatten() {
                    let verdict = target["proof_status"].as_str().unwrap_or("unsupported");
                    let (rule_id, level) = match verdict {
                        "violated" => ("contracts.verify.functional-refutation", "error"),
                        "tool-error" => ("contracts.verify.functional-tool-error", "error"),
                        _ => ("contracts.verify.unlowered-clause", "warning"),
                    };
                    findings.push(ReportFinding {
                        artifact: artifact_name,
                        rule_id: Cow::Borrowed(rule_id),
                        level,
                        target: target["qualified_name"]
                            .as_str()
                            .or_else(|| target["target_id"].as_str())
                            .unwrap_or("unknown"),
                        verdict,
                        message: Cow::Borrowed(
                            target["diagnostic"]
                                .as_str()
                                .unwrap_or("unlowered contract clause(s)"),
                        ),
                    });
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
                    rule_id: target_verdict_rule_id(verdict),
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
            let normalized = match normalize_report_for_combine(val) {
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
            let push_result = match normalized {
                CombineInput::Envelope(env) => batch.push_envelope(*env),
                CombineInput::Raw(raw) => batch.push(Cow::Owned(raw)),
            };
            if let Err(e) = push_result {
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

    let mut validated = validated_run.expect("run is present when combine is empty");

    match fmt {
        OutputFormat::Human | OutputFormat::Table => {
            let findings = extract_findings(&validated);
            render_table(&validated, &findings, out);
        }
        OutputFormat::Markdown => {
            let findings = extract_findings(&validated);
            render_markdown(&validated, &findings, out);
        }
        OutputFormat::Json => render_json(&mut validated, out),
        OutputFormat::Sarif => {
            let findings = extract_findings(&validated);
            render_sarif(&validated, &findings, out);
        }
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
        combined.overall_outcome.as_str()
    );
    let _ = writeln!(
        out,
        "| Completed         | {:<64} |",
        if combined.completed { "true" } else { "false" }
    );
    let _ = writeln!(
        out,
        "| Succeeded         | {:<64} |",
        if combined.succeeded { "true" } else { "false" }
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

fn write_canonical_pretty_json<T: Serialize, W: Write>(value: &T, out: &mut W) {
    if serde_json::to_writer_pretty(&mut *out, value).is_ok() {
        let _ = out.write_all(b"\n");
    }
}

#[derive(Serialize)]
struct SarifText<'a> {
    text: Cow<'a, str>,
}

#[derive(Serialize)]
struct CombinedSarifResultProps {
    completed: bool,
    kind: &'static str,
    outcome: &'static str,
    succeeded: bool,
}

#[derive(Serialize)]
struct CombinedSarifResult<'a> {
    level: &'static str,
    message: SarifText<'a>,
    properties: CombinedSarifResultProps,
    #[serde(rename = "ruleId")]
    rule_id: String,
}

#[derive(Serialize)]
struct CombinedSarifDriver {
    name: &'static str,
    version: &'static str,
}

#[derive(Serialize)]
struct CombinedSarifTool {
    driver: CombinedSarifDriver,
}

#[derive(Serialize)]
struct CombinedSarifRunProps<'a> {
    completed: bool,
    overall_outcome: &'static str,
    report_sha256: &'a str,
    succeeded: bool,
}

#[derive(Serialize)]
struct CombinedSarifRun<'a> {
    properties: CombinedSarifRunProps<'a>,
    results: Vec<CombinedSarifResult<'a>>,
    tool: CombinedSarifTool,
}

#[derive(Serialize)]
struct CombinedSarif<'a> {
    #[serde(rename = "$schema")]
    schema: &'static str,
    runs: [CombinedSarifRun<'a>; 1],
    version: &'static str,
}

fn render_combined_sarif<W: Write>(combined: &CombinedReport, out: &mut W) {
    let mut results = Vec::with_capacity(combined.reports.len());
    for env in &combined.reports {
        let level = match env.outcome.as_str() {
            "violated" | "tool-error" => "error",
            "unsupported" | "unproved" | "unexamined" => "warning",
            _ => "note",
        };
        results.push(CombinedSarifResult {
            level,
            message: SarifText {
                text: Cow::Owned(format!(
                    "Stage `{}` completed={} succeeded={} outcome={}",
                    env.kind, env.completed, env.succeeded, env.outcome
                )),
            },
            properties: CombinedSarifResultProps {
                completed: env.completed,
                kind: env.kind.as_str(),
                outcome: env.outcome.as_str(),
                succeeded: env.succeeded,
            },
            rule_id: format!("report/{}", env.kind.as_str()),
        });
    }
    let sarif = CombinedSarif {
        schema: "https://json.schemastore.org/sarif-2.1.0.json",
        runs: [CombinedSarifRun {
            properties: CombinedSarifRunProps {
                completed: combined.completed,
                overall_outcome: combined.overall_outcome.as_str(),
                report_sha256: &combined.report_sha256,
                succeeded: combined.succeeded,
            },
            results,
            tool: CombinedSarifTool {
                driver: CombinedSarifDriver {
                    name: "contracts-report",
                    version: env!("CARGO_PKG_VERSION"),
                },
            },
        }],
        version: "2.1.0",
    };
    write_canonical_pretty_json(&sarif, out);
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

#[derive(Serialize)]
struct RunReportJson<'a> {
    // Keep fields in exact canonical alphabetical key order for direct JSON streaming.
    artifact_count: usize,
    artifacts: &'a BTreeMap<String, Value>,
    findings: &'a [ReportFinding<'a>],
    kind: &'static str,
    manifest: &'a RunManifest,
    run_directory: Cow<'a, str>,
    schema_version: u32,
    seal_verified: bool,
}

fn render_json<W: Write>(run: &mut ValidatedRun, out: &mut W) {
    for val in run.artifacts.values_mut() {
        val.sort_all_objects();
    }
    let findings = extract_findings(run);
    let payload = RunReportJson {
        artifact_count: run.artifacts.len(),
        artifacts: &run.artifacts,
        findings: &findings,
        kind: "contracts-run-report",
        manifest: &run.manifest,
        run_directory: run.directory.to_string_lossy(),
        schema_version: 1,
        seal_verified: true,
    };
    write_canonical_pretty_json(&payload, out);
}

#[derive(Serialize)]
struct SarifRule<'a> {
    id: &'a str,
    #[serde(rename = "shortDescription")]
    short_description: SarifText<'a>,
}

#[derive(Serialize)]
struct SarifArtifactLocation<'a> {
    uri: &'a str,
}

#[derive(Serialize)]
struct SarifPhysicalLocation<'a> {
    #[serde(rename = "artifactLocation")]
    artifact_location: SarifArtifactLocation<'a>,
}

#[derive(Serialize)]
struct SarifLocation<'a> {
    #[serde(rename = "physicalLocation")]
    physical_location: SarifPhysicalLocation<'a>,
}

#[derive(Serialize)]
struct RunSarifResultProps<'a> {
    target: &'a str,
    verdict: &'a str,
}

#[derive(Serialize)]
struct RunSarifResult<'a> {
    level: &'a str,
    locations: [SarifLocation<'a>; 1],
    message: SarifText<'a>,
    properties: RunSarifResultProps<'a>,
    #[serde(rename = "ruleId")]
    rule_id: &'a str,
}

#[derive(Serialize)]
struct RunSarifDriver<'a> {
    #[serde(rename = "informationUri")]
    information_uri: &'static str,
    name: &'static str,
    rules: Vec<SarifRule<'a>>,
    version: &'static str,
}

#[derive(Serialize)]
struct RunSarifTool<'a> {
    driver: RunSarifDriver<'a>,
}

#[derive(Serialize)]
struct RunSarifProps<'a> {
    command: &'a str,
    exit_code: Option<i32>,
    terminal_seal: Option<&'a str>,
}

#[derive(Serialize)]
struct RunSarifRun<'a> {
    properties: RunSarifProps<'a>,
    results: Vec<RunSarifResult<'a>>,
    tool: RunSarifTool<'a>,
}

#[derive(Serialize)]
struct RunSarif<'a> {
    #[serde(rename = "$schema")]
    schema: &'static str,
    runs: [RunSarifRun<'a>; 1],
    version: &'static str,
}

fn render_sarif<W: Write>(run: &ValidatedRun, findings: &[ReportFinding<'_>], out: &mut W) {
    let mut rules = Vec::new();
    let mut seen_rules = std::collections::BTreeSet::new();
    let mut results = Vec::with_capacity(findings.len());

    for f in findings {
        if seen_rules.insert(f.rule_id.as_ref()) {
            rules.push(SarifRule {
                id: f.rule_id.as_ref(),
                short_description: SarifText {
                    text: Cow::Owned(format!("Contract verification rule `{}`", f.rule_id)),
                },
            });
        }
        results.push(RunSarifResult {
            level: f.level,
            locations: [SarifLocation {
                physical_location: SarifPhysicalLocation {
                    artifact_location: SarifArtifactLocation { uri: f.artifact },
                },
            }],
            message: SarifText {
                text: Cow::Borrowed(f.message.as_ref()),
            },
            properties: RunSarifResultProps {
                target: f.target,
                verdict: f.verdict,
            },
            rule_id: f.rule_id.as_ref(),
        });
    }

    let sarif = RunSarif {
        schema: "https://json.schemastore.org/sarif-2.1.0.json",
        runs: [RunSarifRun {
            properties: RunSarifProps {
                command: &run.manifest.command,
                exit_code: run.manifest.exit_code,
                terminal_seal: run.manifest.terminal_seal.as_deref(),
            },
            results,
            tool: RunSarifTool {
                driver: RunSarifDriver {
                    information_uri: "https://github.com/dkropachev/cpp-contracts",
                    name: "contracts",
                    rules,
                    version: env!("CARGO_PKG_VERSION"),
                },
            },
        }],
        version: "2.1.0",
    };
    write_canonical_pretty_json(&sarif, out);
}

#[cfg(test)]
mod tests {
    use super::*;
    use contracts_schema::canonical::into_pretty_canonical_json_string;
    use contracts_schema::{validate_run_seal, RunManager};

    #[test]
    fn direct_json_and_sarif_renderers_match_canonical_json_byte_for_byte() {
        let tmp = tempfile::tempdir().unwrap();
        let mut mgr = RunManager::create_fresh(tmp.path(), "verify").unwrap();
        mgr.add_artifact(
            "verification.json",
            &json!({
                "z_key": 1,
                "a_key": 2,
                "targets": [
                    {"name": "demo::ok", "verdict": "proved"},
                    {"name": "demo::bad", "verdict": "violated"}
                ],
                "violations": [
                    {"code": "policy-x", "target": "demo::bad", "message": "failed policy"}
                ]
            }),
        )
        .unwrap();
        mgr.finish(ExitCode::GateFailed).unwrap();

        let mut validated = validate_run_seal(mgr.directory()).unwrap();
        let mut json_buf = Vec::new();
        render_json(&mut validated, &mut json_buf);
        let json_str = String::from_utf8(json_buf).unwrap();
        let parsed: Value = serde_json::from_str(&json_str).unwrap();
        assert_eq!(json_str, into_pretty_canonical_json_string(parsed).unwrap());

        let findings = extract_findings(&validated);
        assert!(matches!(
            findings[1].rule_id,
            Cow::Borrowed("target-verdict/proved")
        ));
        let mut sarif_buf = Vec::new();
        render_sarif(&validated, &findings, &mut sarif_buf);
        let sarif_str = String::from_utf8(sarif_buf).unwrap();
        let parsed_sarif: Value = serde_json::from_str(&sarif_str).unwrap();
        assert_eq!(
            sarif_str,
            into_pretty_canonical_json_string(parsed_sarif).unwrap()
        );
    }

    #[test]
    fn normalize_and_combined_sarif_validate_once_and_emit_canonical_output() {
        let verification_report = json!({
            "schema_version": 1,
            "kind": "contracts-verification-report",
            "suite": "rust-source:demo",
            "profile": "rust-dev:1cells",
            "overall_status": "conditional",
            "target_count": 1,
            "proved_count": 0,
            "conditional_count": 1,
            "unsupported_count": 0,
            "unproved_count": 0,
            "violated_count": 0,
            "tool_error_count": 0,
            "verdicts": [
                {
                    "id": "demo::f",
                    "status": "conditional",
                    "progress": {
                        "outcome": "conditional",
                        "discharged_by_safety": false,
                        "premises": ["scheduler_fair"]
                    }
                }
            ]
        });
        let CombineInput::Envelope(env) =
            normalize_report_for_combine(verification_report).unwrap()
        else {
            panic!("expected direct ReportEnvelope without Value round-trip");
        };
        let mut batch = ReportBatch::with_capacity(1);
        batch.push_envelope(*env).unwrap();
        let combined = batch.finish().unwrap();

        let mut sarif_buf = Vec::new();
        render_combined_sarif(&combined, &mut sarif_buf);
        let sarif_str = String::from_utf8(sarif_buf).unwrap();
        let parsed: Value = serde_json::from_str(&sarif_str).unwrap();
        assert_eq!(
            sarif_str,
            into_pretty_canonical_json_string(parsed).unwrap()
        );
    }
}
