//! Live Wave 2 CLI commands: `contracts backlog`, `contracts lint`, and `contracts scaffold`.

use contracts_boundaries::{load_registry, BoundaryRegistry};
use contracts_schema::{
    discover_config, load_config, to_pretty_canonical_json_string, ExitCode, SchemaError,
};
use contracts_sidecar::{
    discover_lint_inputs, lint_with_context, render_lint_human, render_lint_json,
    render_lint_markdown, render_lint_sarif, scaffold_from_inventory_file, scan_repository,
    BacklogReport, LintDiagnostic, LintOptions, LintSeverity, ParsedSidecarOutcome, ScanOptions,
    ScaffoldOptions, ScaffoldReport, SidecarError, DEFAULT_EXCLUDE_PREFIXES, DEFAULT_SOURCE_ROOTS,
};
use std::io::Write;
use std::path::{Path, PathBuf};

use crate::cli::{BacklogArgs, Cli, LintArgs, OutputFormat, ScaffoldArgs};
use crate::{resolve_contracts_root, resolve_root};

struct ResolvedProjectScan {
    repo_root: PathBuf,
    contracts_dir: Option<PathBuf>,
    source_roots: Vec<String>,
    exclude_prefixes: Vec<String>,
    configured_boundary_registry: Option<PathBuf>,
}

fn resolve_project_scan(cli: &Cli) -> Result<ResolvedProjectScan, String> {
    let root = resolve_root(cli)?;
    let contracts_root = resolve_contracts_root(cli, &root);
    let cfg_path = match &cli.config {
        Some(p) => Some(p.clone()),
        None => match discover_config(&contracts_root).or_else(|_| discover_config(&root)) {
            Ok(found) => Some(found),
            Err(SchemaError::ConfigNotFound { .. }) => None,
            Err(e) => return Err(format!("failed to discover contracts.toml: {e}")),
        },
    };

    if let Some(cfg_path) = cfg_path {
        let cfg = load_config(&cfg_path)
            .map_err(|e| format!("failed to load `{}`: {e}", cfg_path.display()))?;
        let base = cfg_path.parent().unwrap_or(&contracts_root).to_path_buf();
        let reg = base.join(&cfg.boundaries.registry);
        return Ok(ResolvedProjectScan {
            repo_root: if cli.root.is_some() || cli.contracts_dir.is_some() {
                root
            } else {
                base
            },
            contracts_dir: cli.contracts_dir.clone(),
            source_roots: cfg.project.source_roots,
            exclude_prefixes: cfg.project.exclude_prefixes,
            configured_boundary_registry: Some(reg),
        });
    }

    Ok(ResolvedProjectScan {
        repo_root: root,
        contracts_dir: cli.contracts_dir.clone(),
        source_roots: DEFAULT_SOURCE_ROOTS.iter().map(|s| (*s).to_string()).collect(),
        exclude_prefixes: DEFAULT_EXCLUDE_PREFIXES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        configured_boundary_registry: None,
    })
}

fn load_optional_boundaries(
    explicit: Option<&Path>,
    configured: Option<&Path>,
    repo_root: &Path,
) -> Result<Option<BoundaryRegistry>, String> {
    if let Some(path) = explicit {
        let (reg, _) = load_registry(path, repo_root, false)
            .map_err(|e| format!("failed to load boundary registry `{}`: {e}", path.display()))?;
        return Ok(Some(reg));
    }
    if let Some(path) = configured {
        if path.exists() || std::fs::symlink_metadata(path).is_ok() {
            let (reg, _) = load_registry(path, repo_root, false).map_err(|e| {
                format!(
                    "failed to load configured boundary registry `{}`: {e}",
                    path.display()
                )
            })?;
            return Ok(Some(reg));
        }
    }
    for rel in [
        "contracts/boundaries.toml",
        "contracts/boundaries/impossible-and-trusted.json",
    ] {
        let cand = repo_root.join(rel);
        if std::fs::symlink_metadata(&cand).is_ok() {
            let (reg, _) = load_registry(&cand, repo_root, false).map_err(|e| {
                format!(
                    "failed to load repository boundary registry `{}`: {e}",
                    cand.display()
                )
            })?;
            return Ok(Some(reg));
        }
    }
    Ok(None)
}

pub fn run_backlog<W1: Write, W2: Write>(
    cli: &Cli,
    args: &BacklogArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let resolved = match resolve_project_scan(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts backlog: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let opts = ScanOptions {
        source_roots: resolved.source_roots,
        exclude_prefixes: resolved.exclude_prefixes,
        paths: args.paths.clone(),
        sidecar_root: resolved.contracts_dir,
    };

    let report = match scan_repository(&resolved.repo_root, &opts) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts backlog: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let fmt = args.format.unwrap_or(cli.format);
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(&report) {
                let _ = write!(out, "{s}");
            }
        }
        OutputFormat::Markdown => render_backlog_markdown(&report, args, out),
        OutputFormat::Human | OutputFormat::Table | OutputFormat::Sarif => {
            render_backlog_human(&report, args, out);
        }
    }

    if args.fail_on_pending && report.pending > 0 {
        ExitCode::GateFailed
    } else {
        ExitCode::Pass
    }
}

fn render_backlog_human<W: Write>(report: &BacklogReport, args: &BacklogArgs, out: &mut W) {
    let _ = writeln!(out, "Sidecar Annotation Backlog");
    let _ = writeln!(
        out,
        "  Sidecar files      : {} ({} with targets, {} @type blocks)",
        report.sidecar_files, report.sidecars_with_targets, report.type_blocks
    );
    let _ = writeln!(
        out,
        "  Annotation Readiness: ready={} / total={} (pending={})",
        report.ready, report.total_targets, report.pending
    );
    let _ = writeln!(
        out,
        "  Proof Status       : {} (proved={}; readiness is NOT proof)",
        report.proof_status, report.proved
    );

    if args.by_subsystem {
        let _ = writeln!(out, "\nBy Subsystem:");
        let _ = writeln!(
            out,
            "  {:<18} {:>7} {:>7} {:>8} {:>8} {:>8} {:>7}",
            "Subsystem", "Files", "Types", "Targets", "Ready", "Pending", "Proved"
        );
        for (name, sub) in &report.subsystems {
            let _ = writeln!(
                out,
                "  {:<18} {:>7} {:>7} {:>8} {:>8} {:>8} {:>7}",
                name,
                sub.sidecar_files,
                sub.type_blocks,
                sub.total_targets,
                sub.ready,
                sub.pending,
                sub.proved
            );
        }
    }

    if args.pending {
        if report.pending_targets.is_empty() {
            let _ = writeln!(out, "\nPending Targets: none");
        } else {
            let _ = writeln!(out, "\nPending Targets ({}):", report.pending_targets.len());
            for pt in &report.pending_targets {
                let _ = writeln!(
                    out,
                    "  {}:{}  {}  [{}]",
                    pt.source_file, pt.line, pt.qualified_name, pt.subsystem
                );
            }
        }
    }
}

fn render_backlog_markdown<W: Write>(report: &BacklogReport, args: &BacklogArgs, out: &mut W) {
    let _ = writeln!(out, "# Sidecar Annotation Backlog\n");
    let _ = writeln!(out, "| Metric | Value |");
    let _ = writeln!(out, "| --- | --- |");
    let _ = writeln!(
        out,
        "| Sidecar Files | `{}` (`{}` with targets, `{}` `@type` blocks) |",
        report.sidecar_files, report.sidecars_with_targets, report.type_blocks
    );
    let _ = writeln!(
        out,
        "| Annotation Readiness | `ready={}`, `pending={}`, `total={}` |",
        report.ready, report.pending, report.total_targets
    );
    let _ = writeln!(
        out,
        "| Proof Status | `{}` (`proved={}`) |",
        report.proof_status, report.proved
    );

    if args.by_subsystem && !report.subsystems.is_empty() {
        let _ = writeln!(out, "\n## By Subsystem\n");
        let _ = writeln!(
            out,
            "| Subsystem | Files | Type Blocks | Targets | Ready | Pending | Proved |"
        );
        let _ = writeln!(out, "| --- | ---: | ---: | ---: | ---: | ---: | ---: |");
        for (name, sub) in &report.subsystems {
            let _ = writeln!(
                out,
                "| `{}` | {} | {} | {} | {} | {} | {} |",
                name,
                sub.sidecar_files,
                sub.type_blocks,
                sub.total_targets,
                sub.ready,
                sub.pending,
                sub.proved
            );
        }
    }

    if args.pending && !report.pending_targets.is_empty() {
        let _ = writeln!(out, "\n## Pending Targets\n");
        let _ = writeln!(out, "| Location | Qualified Name | Subsystem |");
        let _ = writeln!(out, "| --- | --- | --- |");
        for pt in &report.pending_targets {
            let _ = writeln!(
                out,
                "| `{}:{}` | `{}` | `{}` |",
                pt.source_file, pt.line, pt.qualified_name, pt.subsystem
            );
        }
    }
}

pub fn run_lint<W1: Write, W2: Write>(
    cli: &Cli,
    args: &LintArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let resolved = match resolve_project_scan(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts lint: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let boundaries = match load_optional_boundaries(
        args.boundaries.as_deref(),
        resolved.configured_boundary_registry.as_deref(),
        &resolved.repo_root,
    ) {
        Ok(b) => b,
        Err(msg) => {
            let _ = writeln!(err, "contracts lint: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let scan_opts = ScanOptions {
        source_roots: resolved.source_roots,
        exclude_prefixes: resolved.exclude_prefixes,
        paths: args.paths.clone(),
        sidecar_root: resolved.contracts_dir,
    };

    let (outcomes, context) = match discover_lint_inputs(&resolved.repo_root, &scan_opts) {
        Ok(o) => o,
        Err(e) => {
            let _ = writeln!(err, "contracts lint: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let mut sidecars = Vec::new();
    let mut parse_diags = Vec::new();
    for outcome in outcomes {
        match outcome {
            ParsedSidecarOutcome::Parsed(sc) => sidecars.push(sc),
            ParsedSidecarOutcome::ParseError {
                relpath,
                line,
                message,
            } => {
                parse_diags.push(LintDiagnostic {
                    severity: LintSeverity::Error,
                    rule_id: "parse/sidecar-syntax".to_string(),
                    file: relpath,
                    line,
                    target_id: None,
                    target_selector: None,
                    message,
                });
            }
        }
    }

    let lint_opts = LintOptions {
        strict_hygiene: args.strict_hygiene,
        fail_on_pending: args.fail_on_pending,
    };
    let report = lint_with_context(&sidecars, &context, parse_diags, boundaries.as_ref(), &lint_opts);

    let fmt = args.format.unwrap_or(cli.format);
    match fmt {
        OutputFormat::Human | OutputFormat::Table => {
            let _ = write!(out, "{}", render_lint_human(&report));
        }
        OutputFormat::Markdown => {
            let _ = write!(out, "{}", render_lint_markdown(&report));
        }
        OutputFormat::Json => match render_lint_json(&report) {
            Ok(s) => {
                let _ = write!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts lint: failed to render JSON: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
        OutputFormat::Sarif => match render_lint_sarif(&report) {
            Ok(s) => {
                let _ = write!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts lint: failed to render SARIF: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
    }

    if report.passed() {
        ExitCode::Pass
    } else {
        ExitCode::GateFailed
    }
}

pub fn run_scaffold<W1: Write, W2: Write>(
    cli: &Cli,
    args: &ScaffoldArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let resolved = match resolve_project_scan(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts scaffold: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let opts = ScaffoldOptions {
        check_only: args.check,
        exclude_prefixes: resolved.exclude_prefixes,
    };

    let report = match scaffold_from_inventory_file(&resolved.repo_root, &args.from_inventory, &opts)
    {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts scaffold: {e}");
            return match e {
                SidecarError::Parse { .. } | SidecarError::Preservation { .. } => {
                    ExitCode::GateFailed
                }
                _ => ExitCode::ToolOrIntegrityError,
            };
        }
    };

    let fmt = args.format.unwrap_or(cli.format);
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(&report) {
                let _ = write!(out, "{s}");
            }
        }
        OutputFormat::Markdown => render_scaffold_markdown(&report, out),
        OutputFormat::Human | OutputFormat::Table | OutputFormat::Sarif => {
            render_scaffold_human(&report, out);
        }
    }

    if args.check && report.out_of_date {
        ExitCode::GateFailed
    } else {
        ExitCode::Pass
    }
}

fn render_scaffold_human<W: Write>(report: &ScaffoldReport, out: &mut W) {
    let mode = if report.check_only { "check" } else { "apply" };
    let _ = writeln!(
        out,
        "Scaffold ({mode}) {}: created={}, updated={}, unchanged={}, added_targets={}, added_types={}, preserved_ready={}",
        report.status.to_uppercase(),
        report.created_files.len(),
        report.updated_files.len(),
        report.unchanged_files.len(),
        report.added_targets,
        report.added_types,
        report.preserved_ready_targets,
    );
    for f in &report.created_files {
        let _ = writeln!(out, "  + create {f}");
    }
    for f in &report.updated_files {
        let _ = writeln!(out, "  ~ update {f}");
    }
}

fn render_scaffold_markdown<W: Write>(report: &ScaffoldReport, out: &mut W) {
    let _ = writeln!(
        out,
        "# Sidecar Scaffold ({}): {}\n",
        if report.check_only { "check" } else { "apply" },
        report.status.to_uppercase()
    );
    let _ = writeln!(out, "| Metric | Value |\n| --- | --- |");
    let _ = writeln!(out, "| Created Files | `{}` |", report.created_files.len());
    let _ = writeln!(out, "| Updated Files | `{}` |", report.updated_files.len());
    let _ = writeln!(
        out,
        "| Unchanged Files | `{}` |",
        report.unchanged_files.len()
    );
    let _ = writeln!(out, "| Added Targets | `{}` |", report.added_targets);
    let _ = writeln!(out, "| Added Types | `{}` |", report.added_types);
    let _ = writeln!(
        out,
        "| Preserved Ready Targets | `{}` |",
        report.preserved_ready_targets
    );
}
