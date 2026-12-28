//! `contracts boundaries validate|audit|diff|convert`.

use contracts_boundaries::{
    convert_json_to_toml, diff_registries, evaluate_report, load_registry, BoundaryError,
    DiffReport, EvaluationReport, ValidationSummary,
};
use contracts_schema::{
    atomic_write_text, discover_config, load_config, read_regular_to_string,
    to_pretty_canonical_json_string, ExitCode,
};
use serde_json::{json, Value};
use std::io::Write;
use std::path::{Path, PathBuf};

use crate::cli::{BoundariesArgs, BoundariesCommand, Cli, OutputFormat};
use crate::resolve_root;

fn resolve_registry_path(
    cli: &Cli,
    explicit: Option<&Path>,
    root: &Path,
) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        return Ok(p.to_path_buf());
    }
    let cfg_path = match &cli.config {
        Some(p) => Some(p.clone()),
        None => match discover_config(root) {
            Ok(found) => Some(found),
            Err(contracts_schema::SchemaError::ConfigNotFound { .. }) => None,
            Err(e) => {
                return Err(format!("failed to discover contracts.toml: {e}"));
            }
        },
    };
    if let Some(cfg_path) = cfg_path {
        let cfg = load_config(&cfg_path)
            .map_err(|e| format!("failed to load `{}`: {e}", cfg_path.display()))?;
        let base = cfg_path.parent().unwrap_or(root);
        return Ok(base.join(&cfg.boundaries.registry));
    }
    Ok(root.join("contracts/boundaries.toml"))
}

fn boundary_error_exit(err: &BoundaryError) -> ExitCode {
    match err {
        BoundaryError::PolicyFailed { .. } => ExitCode::GateFailed,
        _ => ExitCode::ToolOrIntegrityError,
    }
}

fn write_error<W1: Write, W2: Write>(
    fmt: OutputFormat,
    err: &BoundaryError,
    out: &mut W1,
    err_sink: &mut W2,
) {
    if fmt == OutputFormat::Json {
        let payload = json!({
            "status": "failed",
            "error": err.to_string(),
            "violations": err.violations(),
        });
        if let Ok(s) = to_pretty_canonical_json_string(&payload) {
            let _ = write!(out, "{s}");
        }
    } else {
        let _ = writeln!(err_sink, "error: {err}");
        for v in err.violations() {
            let _ = writeln!(
                err_sink,
                "  - [{}] {}{}{}",
                v.code,
                v.boundary_id
                    .as_deref()
                    .map(|b| format!("({b}) "))
                    .unwrap_or_default(),
                v.target
                    .as_deref()
                    .map(|t| format!("target={t}: "))
                    .unwrap_or_default(),
                v.message
            );
        }
    }
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &BoundariesArgs,
    out: &mut W1,
    err_sink: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err_sink, "contracts boundaries: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    match &args.command {
        BoundariesCommand::Validate {
            registry,
            no_path_check,
        } => {
            let reg_path = match resolve_registry_path(cli, registry.as_deref(), &root) {
                Ok(p) => p,
                Err(msg) => {
                    let _ = writeln!(err_sink, "contracts boundaries validate: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            match load_registry(&reg_path, &root, !no_path_check) {
                Ok((_reg, summary)) => {
                    render_validation_summary(cli.format, &summary, out);
                    ExitCode::Pass
                }
                Err(e) => {
                    write_error(cli.format, &e, out, err_sink);
                    boundary_error_exit(&e)
                }
            }
        }

        BoundariesCommand::Audit {
            registry,
            report,
            no_path_check,
        } => {
            let reg_path = match resolve_registry_path(cli, registry.as_deref(), &root) {
                Ok(p) => p,
                Err(msg) => {
                    let _ = writeln!(err_sink, "contracts boundaries audit: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let (reg, _summary) = match load_registry(&reg_path, &root, !no_path_check) {
                Ok(res) => res,
                Err(e) => {
                    write_error(cli.format, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            let report_text = match read_regular_to_string(report) {
                Ok(t) => t,
                Err(e) => {
                    let _ = writeln!(
                        err_sink,
                        "contracts boundaries audit: failed to read report `{}`: {e}",
                        report.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let report_val: Value = match serde_json::from_str(&report_text) {
                Ok(v) => v,
                Err(e) => {
                    let _ = writeln!(
                        err_sink,
                        "contracts boundaries audit: invalid report JSON `{}`: {e}",
                        report.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };

            match evaluate_report(&reg, &report_val, &root, false) {
                Ok(eval) => {
                    render_evaluation_report(cli.format, &eval, out);
                    if eval.passed() {
                        ExitCode::Pass
                    } else {
                        ExitCode::GateFailed
                    }
                }
                Err(e) => {
                    write_error(cli.format, &e, out, err_sink);
                    boundary_error_exit(&e)
                }
            }
        }

        BoundariesCommand::Diff {
            base,
            head,
            no_path_check,
        } => {
            let (base_reg, _) = match load_registry(base, &root, !no_path_check) {
                Ok(r) => r,
                Err(e) => {
                    write_error(cli.format, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            let (head_reg, _) = match load_registry(head, &root, !no_path_check) {
                Ok(r) => r,
                Err(e) => {
                    write_error(cli.format, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            let diff = diff_registries(&base_reg, &head_reg);
            render_diff_report(cli.format, &diff, out);
            if diff.passed() {
                ExitCode::Pass
            } else {
                ExitCode::GateFailed
            }
        }

        BoundariesCommand::Convert {
            input,
            output,
            no_path_check,
        } => match convert_json_to_toml(input, &root, !no_path_check) {
            Ok(toml_text) => {
                if let Err(e) = atomic_write_text(output, &toml_text) {
                    let _ = writeln!(
                        err_sink,
                        "contracts boundaries convert: failed to write `{}`: {e}",
                        output.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
                if !cli.quiet {
                    let _ = writeln!(
                        out,
                        "Converted `{}` -> `{}`",
                        input.display(),
                        output.display()
                    );
                }
                ExitCode::Pass
            }
            Err(e) => {
                write_error(cli.format, &e, out, err_sink);
                boundary_error_exit(&e)
            }
        },
    }
}

fn render_validation_summary<W: Write>(fmt: OutputFormat, summary: &ValidationSummary, out: &mut W) {
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(summary) {
                let _ = write!(out, "{s}");
            }
        }
        OutputFormat::Markdown => {
            let _ = writeln!(out, "## Boundary Registry Validation: PASSED\n");
            let _ = writeln!(out, "| Field | Value |");
            let _ = writeln!(out, "| --- | --- |");
            let _ = writeln!(out, "| Kind | `{}` |", summary.kind);
            let _ = writeln!(out, "| Schema Version | `{}` |", summary.schema_version);
            let _ = writeln!(out, "| Categories | `{}` |", summary.category_count);
            let _ = writeln!(out, "| Entries | `{}` |", summary.entry_count);
            let _ = writeln!(out, "| Registry SHA-256 | `{}` |", summary.registry_sha256);
        }
        _ => {
            let _ = writeln!(
                out,
                "Boundary registry PASSED ({} entries across {} categories, kind={}, sha256={})",
                summary.entry_count,
                summary.category_count,
                summary.kind,
                &summary.registry_sha256[..16]
            );
        }
    }
}

fn render_evaluation_report<W: Write>(fmt: OutputFormat, eval: &EvaluationReport, out: &mut W) {
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(eval) {
                let _ = write!(out, "{s}");
            }
        }
        OutputFormat::Sarif => {
            let results: Vec<Value> = eval
                .violations
                .iter()
                .map(|v| {
                    json!({
                        "ruleId": v.code,
                        "level": "error",
                        "message": { "text": v.message },
                    })
                })
                .collect();
            let sarif = json!({
                "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
                "version": "2.1.0",
                "runs": [{
                    "tool": {
                        "driver": {
                            "name": "contracts-boundaries",
                            "version": env!("CARGO_PKG_VERSION"),
                        }
                    },
                    "results": results,
                }]
            });
            if let Ok(s) = to_pretty_canonical_json_string(&sarif) {
                let _ = write!(out, "{s}");
            }
        }
        OutputFormat::Markdown => {
            let _ = writeln!(
                out,
                "## Boundary Policy Audit: {}\n",
                eval.status.to_uppercase()
            );
            let _ = writeln!(
                out,
                "- Registry entries: `{}`\n- Checked targets: `{}`\n- Violations: `{}`\n",
                eval.registry_entry_count, eval.checked_target_count, eval.violation_count
            );
            if !eval.violations.is_empty() {
                let _ = writeln!(out, "| Code | Boundary | Target | Message |");
                let _ = writeln!(out, "| --- | --- | --- | --- |");
                for v in &eval.violations {
                    let _ = writeln!(
                        out,
                        "| `{}` | `{}` | `{}` | {} |",
                        v.code,
                        v.boundary_id.as_deref().unwrap_or("-"),
                        v.target.as_deref().unwrap_or("-"),
                        v.message
                    );
                }
            }
        }
        _ => {
            let _ = writeln!(
                out,
                "Boundary audit {}: {} entries, {} target(s), {} violation(s)",
                eval.status.to_uppercase(),
                eval.registry_entry_count,
                eval.checked_target_count,
                eval.violation_count
            );
            for v in &eval.violations {
                let _ = writeln!(
                    out,
                    "  - [{}] {}{}{}",
                    v.code,
                    v.boundary_id
                        .as_deref()
                        .map(|b| format!("({b}) "))
                        .unwrap_or_default(),
                    v.target
                        .as_deref()
                        .map(|t| format!("target={t}: "))
                        .unwrap_or_default(),
                    v.message
                );
            }
        }
    }
}

fn render_diff_report<W: Write>(fmt: OutputFormat, diff: &DiffReport, out: &mut W) {
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(diff) {
                let _ = write!(out, "{s}");
            }
        }
        OutputFormat::Markdown => {
            let _ = writeln!(
                out,
                "## Boundary Registry Diff: {}\n",
                diff.status.to_uppercase()
            );
            let _ = writeln!(
                out,
                "- Base entries: `{}`\n- Head entries: `{}`\n- Added: `{}`\n- Dropped: `{}`\n- Regressions: `{}`\n",
                diff.base_entry_count,
                diff.head_entry_count,
                diff.added_boundaries.len(),
                diff.dropped_boundaries.len(),
                diff.regression_count
            );
            if !diff.regressions.is_empty() {
                let _ = writeln!(out, "| Code | Boundary | Message |");
                let _ = writeln!(out, "| --- | --- | --- |");
                for r in &diff.regressions {
                    let _ = writeln!(
                        out,
                        "| `{}` | `{}` | {} |",
                        r.code,
                        r.boundary_id.as_deref().unwrap_or("-"),
                        r.message
                    );
                }
            }
        }
        _ => {
            let _ = writeln!(
                out,
                "Boundary diff {}: base={} head={} added={} dropped={} regressions={}",
                diff.status.to_uppercase(),
                diff.base_entry_count,
                diff.head_entry_count,
                diff.added_boundaries.len(),
                diff.dropped_boundaries.len(),
                diff.regression_count
            );
            for r in &diff.regressions {
                let _ = writeln!(
                    out,
                    "  - [{}] {}{}",
                    r.code,
                    r.boundary_id
                        .as_deref()
                        .map(|b| format!("({b}) "))
                        .unwrap_or_default(),
                    r.message
                );
            }
        }
    }
}
