//! Live CLI handler for `contracts scorecard` (5-axis verification coverage
//! scorecard, `docs/verification-metrics.md`).

use contracts_gate::{
    build_scorecard_from_reports, compare_scorecards, render_scorecard_json,
    render_scorecard_markdown, render_scorecard_table, VerificationScorecard,
};
use contracts_schema::{
    atomic_write_text, discover_config, load_config, read_regular_to_string, ContractsConfig,
    ExitCode, SchemaError,
};
use contracts_sidecar::{
    scanner::scan_files, summarize_spec_richness, ScanOptions, SpecRichnessSummary,
};
use serde_json::Value;
use std::io::Write;
use std::path::Path;

use crate::cli::{Cli, OutputFormat, ScorecardArgs};
use crate::resolve_root;

fn try_load_optional_config(cli: &Cli, root: &Path) -> Result<Option<ContractsConfig>, String> {
    if let Some(ref explicit) = cli.config {
        let cfg = load_config(explicit)
            .map_err(|e| format!("failed to load config `{}`: {e}", explicit.display()))?;
        return Ok(Some(cfg));
    }
    match discover_config(root) {
        Ok(path) => {
            let cfg = load_config(&path)
                .map_err(|e| format!("failed to load config `{}`: {e}", path.display()))?;
            Ok(Some(cfg))
        }
        Err(SchemaError::ConfigNotFound { .. }) => Ok(None),
        Err(e) => Err(format!("config discovery failed: {e}")),
    }
}

fn scan_repo_spec_richness(
    root: &Path,
    cfg: Option<&ContractsConfig>,
) -> Result<Option<SpecRichnessSummary>, String> {
    let Some(c) = cfg else {
        return Ok(None);
    };
    let sidecars = scan_files(
        root,
        &ScanOptions {
            source_roots: c.project.source_roots.clone(),
            exclude_prefixes: c.project.exclude_prefixes.clone(),
            paths: Vec::new(),
        },
    )
    .map_err(|e| format!("failed to scan sidecars for L2 spec richness: {e}"))?;
    if sidecars.is_empty() {
        return Ok(None);
    }
    Ok(Some(summarize_spec_richness(&sidecars)))
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &ScorecardArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let verify_raw = match read_regular_to_string(&args.verify) {
        Ok(s) => s,
        Err(e) => {
            let _ = writeln!(
                err,
                "contracts scorecard: failed to read verify report `{}`: {e}",
                args.verify.display()
            );
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let verify_val: Value = match serde_json::from_str(&verify_raw) {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: invalid verify JSON: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let matrix_val: Option<Value> = match &args.matrix {
        Some(path) => {
            let raw = match read_regular_to_string(path) {
                Ok(s) => s,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts scorecard: failed to read matrix report `{}`: {e}",
                        path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            match serde_json::from_str(&raw) {
                Ok(v) => Some(v),
                Err(e) => {
                    let _ = writeln!(err, "contracts scorecard: invalid matrix JSON: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
        None => None,
    };

    let mut project_name = args.project.clone();
    let mut language = args.lang.clone();
    let mut spec_richness = None;

    if !args.no_sidecar_scan {
        if let Ok(root) = resolve_root(cli) {
            match try_load_optional_config(cli, &root) {
                Ok(Some(cfg)) => {
                    if project_name.is_none() {
                        project_name = Some(cfg.project.name.clone());
                    }
                    if language.is_none() {
                        language = Some(cfg.project.language.to_string());
                    }
                    match scan_repo_spec_richness(&root, Some(&cfg)) {
                        Ok(sr) => spec_richness = sr,
                        Err(e) => {
                            let _ = writeln!(err, "contracts scorecard: {e}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                    }
                }
                Ok(None) => {}
                Err(e) => {
                    let _ = writeln!(err, "contracts scorecard: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
    }

    let card = match build_scorecard_from_reports(
        &verify_val,
        matrix_val.as_ref(),
        spec_richness,
        project_name,
        language,
    ) {
        Ok(c) => c,
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let comparison = match &args.baseline {
        Some(path) => {
            let raw = match read_regular_to_string(path) {
                Ok(s) => s,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts scorecard: failed to read baseline `{}`: {e}",
                        path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let base: VerificationScorecard = match serde_json::from_str::<Value>(&raw) {
                Ok(mut val) => {
                    let inner = val.get_mut("scorecard").map(Value::take).unwrap_or(val);
                    match serde_json::from_value(inner) {
                        Ok(b) => b,
                        Err(e) => {
                            let _ = writeln!(
                                err,
                                "contracts scorecard: invalid baseline scorecard JSON: {e}"
                            );
                            return ExitCode::ToolOrIntegrityError;
                        }
                    }
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts scorecard: invalid baseline JSON: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            Some(compare_scorecards(&card, &base))
        }
        None => None,
    };

    let fmt = args.format.unwrap_or(cli.format);
    let rendered = match fmt {
        OutputFormat::Json => match render_scorecard_json(&card, comparison.as_ref()) {
            Ok(s) => s,
            Err(e) => {
                let _ = writeln!(err, "contracts scorecard: JSON serialization failed: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
        OutputFormat::Markdown => render_scorecard_markdown(&card, comparison.as_ref()),
        OutputFormat::Human | OutputFormat::Table => {
            render_scorecard_table(&card, comparison.as_ref())
        }
        OutputFormat::Sarif => {
            let _ = writeln!(
                err,
                "contracts scorecard: sarif format is not supported (use markdown, json, or table)"
            );
            return ExitCode::ToolOrIntegrityError;
        }
    };

    if let Some(ref dest) = args.output {
        if let Err(e) = atomic_write_text(dest, &rendered) {
            let _ = writeln!(
                err,
                "contracts scorecard: failed to write `{}`: {e}",
                dest.display()
            );
            return ExitCode::ToolOrIntegrityError;
        }
    }
    if let Err(e) = write!(out, "{rendered}") {
        let _ = writeln!(err, "contracts scorecard: write failed: {e}");
        return ExitCode::ToolOrIntegrityError;
    }

    if args.fail_on_regression {
        if let Some(ref cmp) = comparison {
            if !cmp.passed {
                return ExitCode::GateFailed;
            }
        } else {
            let _ = writeln!(
                err,
                "contracts scorecard: --fail-on-regression requires --baseline"
            );
            return ExitCode::ToolOrIntegrityError;
        }
    }

    ExitCode::Pass
}
