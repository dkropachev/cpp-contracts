//! Live CLI handlers for `contracts ci` and `contracts gate` (`#296`).

use contracts_gate::{
    evaluate_coverage_gate, load_profile_reports_file, render_ci_human, render_ci_json,
    render_ci_markdown, render_ci_sarif, render_gate_json, render_gate_markdown,
    render_gate_sarif, render_gate_table, run_pr_ci, CoverageGateRequest, PrCiRequest,
};
use contracts_incremental::{
    evaluate_budgets, load_replay_bundle, BudgetThresholds, PhaseTelemetry,
};
use contracts_schema::{
    atomic_write_text, discover_config, load_config, read_regular_to_string, ContractsConfig,
    ExitCode, SchemaError,
};
use serde_json::Value;
use std::io::Write;
use std::path::Path;

use crate::cli::{CiArgs, Cli, GateArgs, OutputFormat};
use crate::resolve_root;

fn try_load_optional_config(
    cli: &Cli,
    root: &Path,
) -> Result<Option<ContractsConfig>, String> {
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

pub fn run_ci<W1: Write, W2: Write>(
    cli: &Cli,
    args: &CiArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts ci: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let cfg = match try_load_optional_config(cli, &root) {
        Ok(c) => c,
        Err(e) => {
            let _ = writeln!(err, "contracts ci: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let mut req = PrCiRequest::for_repo(root);
    req.base_ref = args.base.clone();
    req.head_ref = args.head.clone();
    req.strict_hygiene = args.strict_hygiene;
    req.fail_on_pending = args.fail_on_pending;
    req.budget_check = args.budget_check;
    req.validate_boundary_paths = !args.no_path_check;

    if let Some(ref c) = cfg {
        req.source_roots = c.project.source_roots.clone();
        req.exclude_prefixes = c.project.exclude_prefixes.clone();
        req.boundary_registry_relpath = Some(c.boundaries.registry.clone());
        if let Some(ref b) = c.budgets {
            match BudgetThresholds::from_config(b) {
                Ok(t) => req.budget_thresholds = Some(t),
                Err(e) => {
                    let _ = writeln!(err, "contracts ci: invalid [budgets] config: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
        if args.profile.is_none() && !c.profiles.is_empty() {
            if let Some(first) = c.profiles.keys().next() {
                req.profile_ids = vec![first.clone()];
            }
        }
    }
    if let Some(ref pid) = args.profile {
        req.profile_ids = vec![pid.clone()];
    }

    let report = match run_pr_ci(&req) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts ci error: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    // Optional SARIF output file written atomically (refusing symlinks).
    if let Some(ref sarif_path) = args.sarif {
        match render_ci_sarif(&report) {
            Ok(sarif_text) => {
                if let Err(e) = atomic_write_text(sarif_path, &sarif_text) {
                    let _ = writeln!(
                        err,
                        "contracts ci: failed to write SARIF `{}`: {e}",
                        sarif_path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            }
            Err(e) => {
                let _ = writeln!(err, "contracts ci: failed to render SARIF: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    }

    let fmt = args.format.unwrap_or(cli.format);
    match fmt {
        OutputFormat::Human | OutputFormat::Table => {
            let _ = write!(out, "{}", render_ci_human(&report));
        }
        OutputFormat::Markdown => {
            let _ = write!(out, "{}", render_ci_markdown(&report));
        }
        OutputFormat::Json => match render_ci_json(&report) {
            Ok(s) => {
                let _ = write!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts ci: JSON render error: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
        OutputFormat::Sarif => match render_ci_sarif(&report) {
            Ok(s) => {
                let _ = write!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts ci: SARIF render error: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
    }

    report.exit()
}

pub fn run_gate<W1: Write, W2: Write>(
    cli: &Cli,
    args: &GateArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts gate: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let cfg = match try_load_optional_config(cli, &root) {
        Ok(c) => c,
        Err(e) => {
            let _ = writeln!(err, "contracts gate: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let mut req = CoverageGateRequest::for_repo(root.clone());
    let _ = args.all_profiles;
    req.require_all_profiles = true;
    req.clean_reference_bundle = args.clean_reference.clone();
    req.incremental_bundle = args.incremental.clone();
    req.validate_boundary_paths = !args.no_path_check;

    let mut budget_thresholds = BudgetThresholds::default();
    if let Some(ref c) = cfg {
        req.declared_profiles = c.profiles.clone();
        req.source_roots = c.project.source_roots.clone();
        req.exclude_prefixes = c.project.exclude_prefixes.clone();
        req.boundary_registry_path = Some(root.join(&c.boundaries.registry));
        req.require_canonical_boundaries = c.boundaries.require_canonical;
        if let Some(ref b) = c.budgets {
            match BudgetThresholds::from_config(b) {
                Ok(t) => budget_thresholds = t,
                Err(e) => {
                    let _ = writeln!(err, "contracts gate: invalid [budgets] config: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
    }

    if let Some(ref explicit_reg) = args.boundary_registry {
        req.boundary_registry_path = Some(explicit_reg.clone());
    }

    if let Some(ref report_path) = args.boundary_report {
        let raw = match read_regular_to_string(report_path) {
            Ok(s) => s,
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts gate: failed to read boundary report `{}`: {e}",
                    report_path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        };
        let val: Value = match serde_json::from_str(&raw) {
            Ok(v) => v,
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts gate: invalid boundary report JSON `{}`: {e}",
                    report_path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        };
        req.boundary_report = Some(val);
    }

    if let Some(ref pr_path) = args.profile_reports {
        match load_profile_reports_file(pr_path) {
            Ok(parsed) => {
                req.top_level_source_revision = parsed.source_revision;
                req.profile_reports = Some(parsed.profiles);
            }
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts gate: failed to load profile_reports `{}`: {e}",
                    pr_path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        }
    }

    if args.budget_check {
        // Evaluate telemetry from clean/incremental replay bundles when provided.
        let clean_telem: Option<PhaseTelemetry> = args
            .clean_reference
            .as_deref()
            .and_then(|p| load_replay_bundle(p).ok())
            .and_then(|(_, _, m)| m.telemetry);
        let inc_telem: Option<PhaseTelemetry> = args
            .incremental
            .as_deref()
            .and_then(|p| load_replay_bundle(p).ok())
            .and_then(|(_, _, m)| m.telemetry);
        if let Some(ref cold) = clean_telem {
            match evaluate_budgets(cold, None, inc_telem.as_ref(), &budget_thresholds) {
                Ok(ev) => req.budget_evaluation = Some(ev),
                Err(e) => {
                    let _ = writeln!(err, "contracts gate: budget evaluation error: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        } else if let Some(ref inc) = inc_telem {
            match evaluate_budgets(inc, None, None, &budget_thresholds) {
                Ok(ev) => req.budget_evaluation = Some(ev),
                Err(e) => {
                    let _ = writeln!(err, "contracts gate: budget evaluation error: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
    }

    let report = match evaluate_coverage_gate(&req) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts gate integrity/tool error: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let fmt = args.format.unwrap_or(cli.format);
    match fmt {
        OutputFormat::Human | OutputFormat::Table => {
            let _ = write!(out, "{}", render_gate_table(&report));
        }
        OutputFormat::Markdown => {
            let _ = write!(out, "{}", render_gate_markdown(&report));
        }
        OutputFormat::Json => match render_gate_json(&report) {
            Ok(s) => {
                let _ = write!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts gate: JSON render error: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
        OutputFormat::Sarif => match render_gate_sarif(&report) {
            Ok(s) => {
                let _ = write!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts gate: SARIF render error: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
    }

    report.exit()
}
