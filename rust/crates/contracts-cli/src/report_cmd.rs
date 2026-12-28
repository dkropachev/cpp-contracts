//! `contracts report --run <dir> [--format human|table|markdown|json|sarif]`.
//!
//! Validates `run.json` `terminal_seal` and every artifact SHA-256 digest
//! fail-closed (exiting `2` on unsealed, interrupted, tool-error, symlinked,
//! or tampered runs).

use contracts_schema::{
    to_pretty_canonical_json_string, validate_run_seal, ExitCode, ValidatedRun,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::io::Write;

use crate::cli::{Cli, OutputFormat, ReportArgs};

#[derive(Debug, Clone, Serialize, Deserialize)]
struct ReportFinding {
    artifact: String,
    rule_id: String,
    level: String,
    target: String,
    verdict: String,
    message: String,
}

fn extract_findings(run: &ValidatedRun) -> Vec<ReportFinding> {
    let mut findings = Vec::new();
    for (artifact_name, val) in &run.artifacts {
        if let Some(violations) = val.get("violations").and_then(Value::as_array) {
            for v in violations {
                let code = v
                    .get("code")
                    .and_then(Value::as_str)
                    .unwrap_or("policy-violation")
                    .to_string();
                let message = v
                    .get("message")
                    .and_then(Value::as_str)
                    .unwrap_or("policy violation")
                    .to_string();
                let target = v
                    .get("target")
                    .or_else(|| v.get("boundary_id"))
                    .and_then(Value::as_str)
                    .unwrap_or("-")
                    .to_string();
                findings.push(ReportFinding {
                    artifact: artifact_name.clone(),
                    rule_id: code,
                    level: "error".to_string(),
                    target,
                    verdict: "violated".to_string(),
                    message,
                });
            }
        }
        if let Some(targets) = val.get("targets").and_then(Value::as_array) {
            for t in targets {
                let name = t
                    .get("target")
                    .or_else(|| t.get("name"))
                    .and_then(Value::as_str)
                    .unwrap_or("unknown")
                    .to_string();
                let verdict = t
                    .get("verdict")
                    .and_then(Value::as_str)
                    .unwrap_or("unproved")
                    .to_string();
                let level = match verdict.as_str() {
                    "violated" | "tool-error" => "error",
                    "unsupported" | "unproved" | "unexamined" => "warning",
                    _ => "note",
                };
                findings.push(ReportFinding {
                    artifact: artifact_name.clone(),
                    rule_id: format!("target-verdict/{verdict}"),
                    level: level.to_string(),
                    target: name.clone(),
                    verdict: verdict.clone(),
                    message: format!("Target `{name}` recorded verdict `{verdict}`"),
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
    let validated = match validate_run_seal(&args.run) {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(
                err,
                "contracts report: fail-closed run seal verification failed for `{}`: {e}",
                args.run.display()
            );
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let findings = extract_findings(&validated);

    match fmt {
        OutputFormat::Human | OutputFormat::Table => render_table(&validated, &findings, out),
        OutputFormat::Markdown => render_markdown(&validated, &findings, out),
        OutputFormat::Json => render_json(&validated, &findings, out),
        OutputFormat::Sarif => render_sarif(&validated, &findings, out),
    }

    ExitCode::Pass
}

fn render_table<W: Write>(run: &ValidatedRun, findings: &[ReportFinding], out: &mut W) {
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

fn render_markdown<W: Write>(run: &ValidatedRun, findings: &[ReportFinding], out: &mut W) {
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

fn render_json<W: Write>(run: &ValidatedRun, findings: &[ReportFinding], out: &mut W) {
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
    if let Ok(s) = to_pretty_canonical_json_string(&payload) {
        let _ = write!(out, "{s}");
    }
}

fn render_sarif<W: Write>(run: &ValidatedRun, findings: &[ReportFinding], out: &mut W) {
    let mut rules = Vec::new();
    let mut seen_rules = std::collections::BTreeSet::new();
    let mut results = Vec::new();

    for f in findings {
        if seen_rules.insert(f.rule_id.clone()) {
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

    let sarif = json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "contracts",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/dkropachev/cpp-contracts",
                    "rules": rules,
                }
            },
            "properties": {
                "command": run.manifest.command,
                "terminal_seal": run.manifest.terminal_seal,
                "exit_code": run.manifest.exit_code,
            },
            "results": results,
        }]
    });

    if let Ok(s) = to_pretty_canonical_json_string(&sarif) {
        let _ = write!(out, "{s}");
    }
}
