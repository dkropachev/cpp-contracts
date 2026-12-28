//! Live Wave 3 CLI command: `contracts check`.
//!
//! Developer fast path:
//! 1. Discovers `contracts.toml` fail-closed.
//! 2. Resolves target paths (and/or `--changed-since <ref>` via `git diff --name-only`).
//! 3. Runs live `contracts-sidecar` parser + hygiene linter (`--strict-hygiene`, `--fail-on-pending`).
//! 4. Computes transitive `#include` closure (`contracts_sidecar::includes`).
//! 5. Validates `contracts-boundaries` registry when configured or present.
//! 6. Runs live `libclang` parse check when both compilation database and `libclang.so`
//!    are available.
//! 7. Emits compiler-style diagnostics (`human`), `json`, `markdown`, or SARIF v2.1.0 (`sarif`)
//!    with deterministic exit codes (`0` pass, `1` gate failed, `2` tool/integrity error).

use contracts_boundaries::{load_registry, BoundaryError, BoundaryRegistry};
use contracts_frontend_cpp::{load_compile_commands, LibClang, ProfileSpec, ScopeFilter};
use contracts_schema::{
    discover_config, load_config, reject_symlink_ancestors, to_pretty_canonical_json_string,
    ContractsConfig, ExitCode, ProofStatus, SchemaError,
};
use contracts_sidecar::{
    discover_and_parse_parallel, lint_sidecars, trace_transitive_includes_many, LintDiagnostic,
    LintOptions, LintSeverity, ParsedSidecarOutcome, ScanOptions, SidecarError,
    DEFAULT_EXCLUDE_PREFIXES, DEFAULT_INCLUDE_DIRS, DEFAULT_SOURCE_ROOTS,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::cli::{CheckArgs, Cli, OutputFormat};
use crate::resolve_root;

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CheckDiagnostic {
    severity: String,
    rule_id: String,
    file: String,
    line: usize,
    column: usize,
    message: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CheckReport {
    schema_version: u32,
    kind: String,
    status: String,
    proof_status: ProofStatus,
    checked_sidecars: usize,
    checked_includes: usize,
    boundaries_checked: bool,
    libclang_checked_tus: usize,
    error_count: usize,
    warning_count: usize,
    diagnostics: Vec<CheckDiagnostic>,
}

fn is_valid_git_ref_arg(git_ref: &str) -> bool {
    !git_ref.trim().is_empty()
        && !git_ref.starts_with('-')
        && !git_ref
            .chars()
            .any(|c| c.is_whitespace() || c.is_control() || c == '\0')
}

fn resolve_changed_since_files(
    repo_root: &Path,
    git_ref: &str,
) -> Result<Vec<PathBuf>, String> {
    if !is_valid_git_ref_arg(git_ref) {
        return Err(format!(
            "invalid --changed-since git ref {git_ref:?} (must be non-empty, not start with `-`, and contain no whitespace/control chars)"
        ));
    }
    let output = Command::new("git")
        .args(["--no-optional-locks", "-C"])
        .arg(repo_root)
        .args(["diff", "--name-only", git_ref, "--"])
        .output()
        .map_err(|e| format!("failed to invoke git diff: {e}"))?;

    if !output.status.success() {
        return Err(format!(
            "git diff --name-only `{git_ref}` failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }

    let mut resolved = BTreeSet::new();
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        let rel = line.trim();
        if rel.is_empty() {
            continue;
        }
        let full = repo_root.join(rel);
        // Skip deleted files gracefully; check regular files and reject symlinks.
        if let Ok(meta) = std::fs::symlink_metadata(&full) {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "changed file `{}` is a symlink (rejected fail-closed)",
                    full.display()
                ));
            }
            if meta.file_type().is_file() {
                resolved.insert(full.clone());
                // If a source file changed, also inspect its adjacent `.contracts.hpp` sidecar
                // via symlink_metadata so broken or live symlinked sidecars fail closed!
                if !rel.ends_with(".contracts.hpp") {
                    let sidecar = repo_root.join(format!("{rel}.contracts.hpp"));
                    if let Ok(sc_meta) = std::fs::symlink_metadata(&sidecar) {
                        if sc_meta.file_type().is_symlink() {
                            return Err(format!(
                                "adjacent sidecar `{}` is a symlink (rejected fail-closed)",
                                sidecar.display()
                            ));
                        }
                        if sc_meta.file_type().is_file() {
                            resolved.insert(sidecar);
                        }
                    }
                }
            }
        }
    }
    Ok(resolved.into_iter().collect())
}

enum BoundaryLoadOutcome {
    None,
    Loaded(Box<BoundaryRegistry>),
    PolicyFailure(String),
    IntegrityFailure(String),
}

fn load_optional_boundaries(
    cfg: Option<&ContractsConfig>,
    repo_root: &Path,
) -> BoundaryLoadOutcome {
    let try_load = |path: &Path| -> BoundaryLoadOutcome {
        match load_registry(path, repo_root, true) {
            Ok((reg, _)) => BoundaryLoadOutcome::Loaded(Box::new(reg)),
            Err(BoundaryError::Schema(se)) => BoundaryLoadOutcome::IntegrityFailure(format!(
                "boundary registry `{}` integrity error: {se}",
                path.display()
            )),
            Err(e) => BoundaryLoadOutcome::PolicyFailure(format!(
                "boundary registry `{}` validation failed: {e}",
                path.display()
            )),
        }
    };

    if let Some(c) = cfg {
        let path = repo_root.join(&c.boundaries.registry);
        if std::fs::symlink_metadata(&path).is_ok() {
            return try_load(&path);
        }
    }
    for rel in [
        "contracts/boundaries.toml",
        "contracts/boundaries/impossible-and-trusted.json",
    ] {
        let cand = repo_root.join(rel);
        if std::fs::symlink_metadata(&cand).is_ok() {
            return try_load(&cand);
        }
    }
    BoundaryLoadOutcome::None
}

fn is_cpp_source_file(path: &Path) -> bool {
    let s = path.to_string_lossy();
    if s.ends_with(".contracts.hpp") {
        return false;
    }
    matches!(
        path.extension().and_then(|e| e.to_str()),
        Some("hh" | "hpp" | "h" | "hxx" | "cc" | "cpp" | "cxx" | "C")
    )
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &CheckArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let fmt = args.format.unwrap_or(cli.format);
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts check: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    if let Err(e) = reject_symlink_ancestors(&root, None) {
        let _ = writeln!(err, "contracts check: invalid root: {e}");
        return ExitCode::ToolOrIntegrityError;
    }

    let (cfg_path, cfg) = match &cli.config {
        Some(p) => match load_config(p) {
            Ok(c) => (Some(p.clone()), Some(c)),
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts check: failed to load `{}`: {e}",
                    p.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        },
        None => match discover_config(&root) {
            Ok(found) => match load_config(&found) {
                Ok(c) => (Some(found), Some(c)),
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts check: failed to load `{}`: {e}",
                        found.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            },
            Err(SchemaError::ConfigNotFound { .. }) => (None, None),
            Err(e) => {
                let _ = writeln!(err, "contracts check: config discovery failed: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
    };

    let repo_root = if cli.root.is_some() {
        root
    } else if let Some(ref cp) = cfg_path {
        cp.parent().unwrap_or(&root).to_path_buf()
    } else {
        root
    };

    let source_roots = cfg
        .as_ref()
        .map(|c| c.project.source_roots.clone())
        .unwrap_or_else(|| DEFAULT_SOURCE_ROOTS.iter().map(|s| (*s).to_string()).collect());
    let exclude_prefixes = cfg
        .as_ref()
        .map(|c| c.project.exclude_prefixes.clone())
        .unwrap_or_else(|| {
            DEFAULT_EXCLUDE_PREFIXES
                .iter()
                .map(|s| (*s).to_string())
                .collect()
        });

    // Fail closed if an explicit --profile is not declared in contracts.toml.
    if let (Some(ref chosen), Some(ref c)) = (&args.profile, &cfg) {
        if !c.profiles.contains_key(chosen) {
            let _ = writeln!(
                err,
                "contracts check: unknown profile `{chosen}` (declared: {:?})",
                c.profiles.keys().collect::<Vec<_>>()
            );
            return ExitCode::ToolOrIntegrityError;
        }
    }

    // 1. Validate explicit PATHS fail-closed (must exist and never be symlinks),
    // then combine with --changed-since if provided.
    let mut target_paths = Vec::with_capacity(args.paths.len());
    for p in &args.paths {
        let full = if p.is_absolute() {
            p.clone()
        } else {
            repo_root.join(p)
        };
        if let Err(e) = reject_symlink_ancestors(&full, None) {
            let _ = writeln!(err, "contracts check: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
        match std::fs::symlink_metadata(&full) {
            Ok(meta) if meta.file_type().is_symlink() => {
                let _ = writeln!(
                    err,
                    "contracts check: target path `{}` is a symlink (rejected fail-closed)",
                    full.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
            Ok(_) => target_paths.push(full),
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts check: explicit target path `{}` does not exist or is inaccessible: {e}",
                    full.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        }
    }
    if let Some(ref git_ref) = args.changed_since {
        match resolve_changed_since_files(&repo_root, git_ref) {
            Ok(changed) => target_paths.extend(changed),
            Err(msg) => {
                let _ = writeln!(err, "contracts check: {msg}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    }

    let mut diagnostics: Vec<CheckDiagnostic> = Vec::new();
    let mut boundaries_checked = false;

    // 2. Validate boundary registry if configured or present.
    let boundary_registry = match load_optional_boundaries(cfg.as_ref(), &repo_root) {
        BoundaryLoadOutcome::Loaded(reg) => {
            boundaries_checked = true;
            Some(*reg)
        }
        BoundaryLoadOutcome::None => None,
        BoundaryLoadOutcome::IntegrityFailure(msg) => {
            let _ = writeln!(err, "contracts check: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
        BoundaryLoadOutcome::PolicyFailure(msg) => {
            diagnostics.push(CheckDiagnostic {
                severity: "error".to_string(),
                rule_id: "boundaries/registry-invalid".to_string(),
                file: cfg
                    .as_ref()
                    .map(|c| c.boundaries.registry.clone())
                    .unwrap_or_else(|| "contracts/boundaries.toml".to_string()),
                line: 1,
                column: 1,
                message: msg,
            });
            None
        }
    };

    // 3. Run live contracts-sidecar parser + hygiene linter.
    let mut checked_sidecars = 0usize;
    let skip_sidecar_scan = args.changed_since.is_some() && target_paths.is_empty();
    let mut cpp_sources_for_includes: BTreeSet<PathBuf> = BTreeSet::new();

    if !skip_sidecar_scan {
        let sidecar_paths: Vec<PathBuf> = if target_paths.is_empty() {
            Vec::new()
        } else {
            let mut filtered = Vec::new();
            for p in &target_paths {
                let full = if p.is_absolute() {
                    p.clone()
                } else {
                    repo_root.join(p)
                };
                if let Err(e) = reject_symlink_ancestors(&full, None) {
                    let _ = writeln!(err, "contracts check: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
                if is_cpp_source_file(&full) && full.is_file() {
                    cpp_sources_for_includes.insert(full.clone());
                }
                if full.is_dir()
                    || full.to_string_lossy().ends_with(".contracts.hpp")
                    || full.with_file_name(format!(
                        "{}.contracts.hpp",
                        full.file_name().unwrap_or_default().to_string_lossy()
                    ))
                    .is_file()
                {
                    filtered.push(full);
                }
            }
            filtered
        };

        let should_scan = target_paths.is_empty() || !sidecar_paths.is_empty();
        if should_scan {
            let scan_opts = ScanOptions {
                source_roots: source_roots.clone(),
                exclude_prefixes: exclude_prefixes.clone(),
                paths: sidecar_paths,
            };

            let outcomes = match discover_and_parse_parallel(&repo_root, &scan_opts) {
                Ok(o) => o,
                Err(e) if e.is_integrity_error() => {
                    let _ = writeln!(err, "contracts check: filesystem integrity error: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts check: sidecar discovery failed: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };

            let mut parsed_files = Vec::new();
            let mut parse_diagnostics = Vec::new();
            for outcome in outcomes {
                checked_sidecars += 1;
                match outcome {
                    ParsedSidecarOutcome::Parsed(sf) => {
                        let adjacent = repo_root.join(&sf.source_relpath);
                        if adjacent.is_file() {
                            cpp_sources_for_includes.insert(adjacent);
                        }
                        parsed_files.push(sf);
                    }
                    ParsedSidecarOutcome::ParseError {
                        relpath,
                        line,
                        message,
                    } => {
                        parse_diagnostics.push(LintDiagnostic {
                            severity: LintSeverity::Error,
                            rule_id: "sidecar/parse-error".to_string(),
                            file: relpath,
                            line: line.max(1),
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
            let lint_report = lint_sidecars(
                &parsed_files,
                parse_diagnostics,
                boundary_registry.as_ref(),
                &lint_opts,
            );
            for d in lint_report.diagnostics {
                diagnostics.push(from_lint_diagnostic(d));
            }
        }
    }

    // 4. Transitive #include closure for resolved C++ sources.
    let mut checked_includes = 0usize;
    if !cpp_sources_for_includes.is_empty() {
        let include_dirs: Vec<String> = DEFAULT_INCLUDE_DIRS
            .iter()
            .map(|s| (*s).to_string())
            .collect();
        let canonical_root =
            std::fs::canonicalize(&repo_root).unwrap_or_else(|_| repo_root.clone());
        let src_rels: Vec<String> = cpp_sources_for_includes
            .iter()
            .filter_map(|p| {
                let canon = std::fs::canonicalize(p).unwrap_or_else(|_| p.clone());
                canon
                    .strip_prefix(&canonical_root)
                    .or_else(|_| p.strip_prefix(&repo_root))
                    .ok()
                    .map(|r| r.to_string_lossy().replace('\\', "/"))
            })
            .collect();
        if !src_rels.is_empty() {
            match trace_transitive_includes_many(&repo_root, &src_rels, &include_dirs) {
                Ok(res) => {
                    checked_includes = res.headers.len();
                }
                Err(SidecarError::Schema(se)) => {
                    let _ = writeln!(err, "contracts check: include closure integrity error: {se}");
                    return ExitCode::ToolOrIntegrityError;
                }
                Err(e) => {
                    diagnostics.push(CheckDiagnostic {
                        severity: "warning".to_string(),
                        rule_id: "includes/closure-incomplete".to_string(),
                        file: src_rels[0].clone(),
                        line: 1,
                        column: 1,
                        message: format!("transitive #include closure warning: {e}"),
                    });
                }
            }
        }
    }

    // 5. Live libclang parse check:
    // - Explicit `--compilation-database` or `--libclang` MUST succeed fail-closed (exit 2 if missing/invalid).
    // - Otherwise, run automatically when both configured compile_commands and host libclang.so exist.
    let mut libclang_checked_tus = 0usize;
    let explicit_cc = args.compilation_database.is_some();
    let explicit_libclang = args.libclang.is_some();

    if explicit_libclang {
        if let Err(e) = LibClang::load(args.libclang.as_deref()) {
            let _ = writeln!(err, "contracts check: failed to load explicit --libclang: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    }

    let cc_candidate = args.compilation_database.clone().or_else(|| {
        cfg.as_ref().and_then(|c| {
            let prof = args
                .profile
                .as_ref()
                .and_then(|id| c.profiles.get(id))
                .or_else(|| c.profiles.values().next());
            prof.and_then(|p| p.compile_commands.as_ref().map(|rel| repo_root.join(rel)))
        })
    });

    if let Some(ref db_path) = cc_candidate {
        let db_present = match std::fs::symlink_metadata(db_path) {
            Ok(meta) if meta.file_type().is_symlink() => {
                let _ = writeln!(
                    err,
                    "contracts check: compilation database `{}` is a symlink (rejected fail-closed)",
                    db_path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
            Ok(meta) if meta.file_type().is_file() => true,
            Ok(_) => {
                let _ = writeln!(
                    err,
                    "contracts check: compilation database `{}` is not a regular file",
                    db_path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
            Err(_) if explicit_cc => {
                let _ = writeln!(
                    err,
                    "contracts check: explicit --compilation-database `{}` does not exist",
                    db_path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
            Err(_) => false,
        };

        let should_run_libclang = db_present
            && (explicit_cc
                || explicit_libclang
                || LibClang::find_library_path(args.libclang.as_deref()).is_some());

        if should_run_libclang {
            let clang = match LibClang::load(args.libclang.as_deref()) {
                Ok(c) => c,
                Err(e) => {
                    let _ = writeln!(err, "contracts check: failed to load libclang: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let scope = match ScopeFilter::new(&repo_root, source_roots, exclude_prefixes) {
                Ok(s) => s,
                Err(e) => {
                    let _ = writeln!(err, "contracts check: invalid source scope: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let db = match load_compile_commands(db_path, &scope) {
                Ok(d) => d,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts check: invalid compile_commands `{}`: {e}",
                        db_path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };

            let profile_id = args
                .profile
                .clone()
                .or_else(|| {
                    cfg.as_ref()
                        .and_then(|c| c.profiles.keys().next().cloned())
                })
                .unwrap_or_else(|| "c++23-dev".to_string());
            let (dialect, mode) = cfg
                .as_ref()
                .and_then(|c| c.profiles.get(&profile_id))
                .map(|p| {
                    (
                        p.std.clone().unwrap_or_else(|| "c++23".to_string()),
                        p.mode.clone().unwrap_or_else(|| "dev".to_string()),
                    )
                })
                .unwrap_or_else(|| ("c++23".to_string(), "dev".to_string()));
            let spec = ProfileSpec::new(
                profile_id,
                dialect,
                mode.clone(),
                ProfileSpec::default_mode_flags(&mode),
            );

            let filter_set: BTreeSet<PathBuf> = target_paths
                .iter()
                .map(|p| {
                    let abs = if p.is_absolute() {
                        p.clone()
                    } else {
                        repo_root.join(p)
                    };
                    std::fs::canonicalize(&abs).unwrap_or(abs)
                })
                .collect();

            for entry in db.selected_entries(true) {
                if !filter_set.is_empty() {
                    let entry_canon = std::fs::canonicalize(&entry.file)
                        .unwrap_or_else(|_| entry.file.clone());
                    if !filter_set.contains(&entry_canon) {
                        continue;
                    }
                }
                match clang.extract_translation_unit(entry, &spec, &scope) {
                    Ok(tu) => {
                        libclang_checked_tus += 1;
                        for diag in tu.diagnostics {
                            if diag.severity >= 3 {
                                let (file, line, col) = diag
                                    .location
                                    .map(|l| (l.file, l.line as usize, l.column as usize))
                                    .unwrap_or_else(|| (tu.file.clone(), 1, 1));
                                diagnostics.push(CheckDiagnostic {
                                    severity: "error".to_string(),
                                    rule_id: "libclang/parse-diagnostic".to_string(),
                                    file,
                                    line,
                                    column: col,
                                    message: diag.message,
                                });
                            }
                        }
                    }
                    Err(e) => {
                        diagnostics.push(CheckDiagnostic {
                            severity: "error".to_string(),
                            rule_id: "libclang/parse-error".to_string(),
                            file: entry
                                .rel_path
                                .clone()
                                .unwrap_or_else(|| entry.file.display().to_string()),
                            line: 1,
                            column: 1,
                            message: e.to_string(),
                        });
                    }
                }
            }
        }
    }

    diagnostics.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.column.cmp(&b.column))
            .then_with(|| a.rule_id.cmp(&b.rule_id))
            .then_with(|| a.message.cmp(&b.message))
    });

    let error_count = diagnostics.iter().filter(|d| d.severity == "error").count();
    let warning_count = diagnostics
        .iter()
        .filter(|d| d.severity == "warning")
        .count();
    let passed = error_count == 0 && (!args.strict_hygiene || warning_count == 0);

    let report = CheckReport {
        schema_version: 1,
        kind: "contracts-check".to_string(),
        status: if passed {
            "pass".to_string()
        } else {
            "failed".to_string()
        },
        proof_status: ProofStatus::Unproved,
        checked_sidecars,
        checked_includes,
        boundaries_checked,
        libclang_checked_tus,
        error_count,
        warning_count,
        diagnostics,
    };

    render_check_report(&report, fmt, out, err);

    if passed {
        ExitCode::Pass
    } else {
        ExitCode::GateFailed
    }
}

fn from_lint_diagnostic(d: LintDiagnostic) -> CheckDiagnostic {
    let severity = match d.severity {
        LintSeverity::Error => "error",
        LintSeverity::Warning => "warning",
        LintSeverity::Note => "note",
    }
    .to_string();
    CheckDiagnostic {
        severity,
        rule_id: d.rule_id,
        file: d.file,
        line: d.line,
        column: 1,
        message: d.message,
    }
}

fn render_check_report<W1: Write, W2: Write>(
    report: &CheckReport,
    fmt: OutputFormat,
    out: &mut W1,
    err: &mut W2,
) {
    match fmt {
        OutputFormat::Json => match to_pretty_canonical_json_string(report) {
            Ok(s) => {
                let _ = write!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts check: JSON render failed: {e}");
            }
        },
        OutputFormat::Sarif => {
            let sarif = build_check_sarif(report);
            match to_pretty_canonical_json_string(&sarif) {
                Ok(s) => {
                    let _ = write!(out, "{s}");
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts check: SARIF render failed: {e}");
                }
            }
        }
        OutputFormat::Markdown => {
            let _ = writeln!(out, "# Contracts Check Report\n");
            let _ = writeln!(
                out,
                "- **Status**: `{}` (proof_status: `{}`)",
                report.status, report.proof_status
            );
            let _ = writeln!(
                out,
                "- **Checked**: {} sidecars, {} transitive includes, boundaries={}, libclang TUs={}",
                report.checked_sidecars,
                report.checked_includes,
                report.boundaries_checked,
                report.libclang_checked_tus
            );
            let _ = writeln!(
                out,
                "- **Diagnostics**: {} errors, {} warnings\n",
                report.error_count, report.warning_count
            );
            if !report.diagnostics.is_empty() {
                let _ = writeln!(out, "| Severity | Rule | Location | Message |");
                let _ = writeln!(out, "| --- | --- | --- | --- |");
                for d in &report.diagnostics {
                    let _ = writeln!(
                        out,
                        "| `{}` | `{}` | `{}:{}:{}` | {} |",
                        d.severity, d.rule_id, d.file, d.line, d.column, d.message
                    );
                }
            }
        }
        OutputFormat::Human | OutputFormat::Table => {
            for d in &report.diagnostics {
                let _ = writeln!(
                    out,
                    "{}:{}:{}: {}[{}]: {}",
                    d.file, d.line, d.column, d.severity, d.rule_id, d.message
                );
            }
            let _ = writeln!(
                out,
                "contracts check: {} (sidecars={}, includes={}, boundaries={}, libclang_tus={}, errors={}, warnings={}, proof_status={})",
                report.status,
                report.checked_sidecars,
                report.checked_includes,
                report.boundaries_checked,
                report.libclang_checked_tus,
                report.error_count,
                report.warning_count,
                report.proof_status
            );
        }
    }
}

fn build_check_sarif(report: &CheckReport) -> Value {
    let mut rules_seen = BTreeSet::new();
    let mut rules = Vec::new();
    let mut results = Vec::new();

    for d in &report.diagnostics {
        if rules_seen.insert(d.rule_id.clone()) {
            rules.push(json!({
                "id": d.rule_id,
                "name": d.rule_id,
                "shortDescription": { "text": d.rule_id },
            }));
        }
        let level = if d.severity == "error" {
            "error"
        } else {
            "warning"
        };
        results.push(json!({
            "ruleId": d.rule_id,
            "level": level,
            "message": { "text": d.message },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": d.file },
                    "region": {
                        "startLine": d.line.max(1),
                        "startColumn": d.column.max(1)
                    }
                }
            }]
        }));
    }

    json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "contracts check",
                    "version": env!("CARGO_PKG_VERSION"),
                    "rules": rules
                }
            },
            "results": results
        }]
    })
}
