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
use contracts_frontend_cpp::coverage_policy::{
    check_coverage_against_baseline, is_valid_git_sha, load_trusted_baseline, AnnotationBaseline,
    BaselineFunctionEntry, CiBaselineEvidence, CoverageCheckReport, CoverageProfileSummary,
    CoverageScope, CoverageSnapshot,
};
use contracts_frontend_cpp::libclang::SourceLoc;
use contracts_frontend_cpp::session::{validate_session_receipt, SessionReceipt};
use contracts_frontend_cpp::{load_compile_commands, LibClang, ProfileSpec, ScopeFilter};
use contracts_schema::{
    canonical_json_sha256, discover_config, is_normalized_relpath, load_config,
    reject_symlink_ancestors, sha256_file, strict_contained_path, to_pretty_canonical_json_string,
    ContractsConfig, ExitCode, ProofStatus, SchemaError,
};
use contracts_sidecar::{
    discover_and_parse_parallel, discover_lint_inputs, lint_with_context, trace_transitive_includes_many, LintDiagnostic,
    LintOptions, LintSeverity, ParsedSidecarOutcome, ScanOptions, SidecarError, SidecarFile,
    DEFAULT_EXCLUDE_PREFIXES, DEFAULT_INCLUDE_DIRS, DEFAULT_SOURCE_ROOTS,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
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

#[derive(Debug, Serialize)]
struct CheckReport {
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    protocols: BTreeMap<String, crate::protocol_cmd::ProtocolReport>,
    schema_version: u32,
    kind: String,
    status: String,
    proof_status: ProofStatus,
    checked_sidecars: usize,
    checked_includes: usize,
    boundaries_checked: bool,
    libclang_checked_tus: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    baseline_evidence: Option<CiBaselineEvidence>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    baseline_coverage: Option<CoverageCheckReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    session_receipt_sha256: Option<String>,
    error_count: usize,
    warning_count: usize,
    diagnostics: Vec<CheckDiagnostic>,
}

/// Parse `--trusted-baseline <40-hex-git-sha>:<repo-rel-path>` strictly.
pub fn parse_trusted_baseline_spec(raw: &str) -> Result<(&str, &str), String> {
    let Some((rev, path)) = raw.split_once(':') else {
        return Err(format!(
            "invalid --trusted-baseline value {raw:?}: expected `<40-hex-git-sha>:<repo-relative-path>`"
        ));
    };
    if !is_valid_git_sha(rev) {
        return Err(format!(
            "invalid --trusted-baseline git SHA {rev:?}: must be a full 40-character lowercase hex commit SHA"
        ));
    }
    if path.is_empty() || !is_normalized_relpath(path) {
        return Err(format!(
            "invalid --trusted-baseline path {path:?}: must be a normalized repository-relative POSIX path"
        ));
    }
    Ok((rev, path))
}

/// Compute a deterministic `input_fingerprint` for a sidecar target entry used by
/// `build_sidecar_coverage_snapshot` and `contracts check --trusted-baseline`.
pub fn compute_sidecar_target_input_fingerprint(
    profile_id: &str,
    target_id: &str,
    source_fingerprint: &str,
    dependency_fingerprint: &str,
    block_sha256: &str,
    toolchain_fingerprint: &str,
) -> Result<String, SchemaError> {
    canonical_json_sha256(&json!({
        "profile_id": profile_id,
        "target_id": target_id,
        "source_fingerprint": source_fingerprint,
        "dependency_fingerprint": dependency_fingerprint,
        "block_sha256": block_sha256,
        "toolchain_fingerprint": toolchain_fingerprint,
    }))
}

/// Build a deterministic `CoverageSnapshot` from live parsed sidecars on disk
/// suitable for zero-regression comparison against an immutable `AnnotationBaseline`.
#[allow(clippy::too_many_arguments)]
pub fn build_sidecar_coverage_snapshot(
    repo_root: &Path,
    parsed_files: &[SidecarFile],
    declared_profiles: &[String],
    examined_profiles: &[String],
    unexamined_profiles: &[String],
    scope: &CoverageScope,
    toolchain_fingerprint: &str,
    source_revision: Option<String>,
    source_dirty: bool,
) -> Result<CoverageSnapshot, String> {
    let examined_set: BTreeSet<&str> = examined_profiles.iter().map(String::as_str).collect();
    let mut source_files_set: BTreeSet<String> = BTreeSet::new();
    let mut functions: Vec<BaselineFunctionEntry> = Vec::new();
    let mut fn_count_by_profile: std::collections::BTreeMap<String, usize> =
        std::collections::BTreeMap::new();
    let mut observed_by_profile: std::collections::BTreeMap<String, BTreeSet<String>> =
        std::collections::BTreeMap::new();

    for sf in parsed_files {
        source_files_set.insert(sf.source_relpath.clone());
        let src_full = strict_contained_path(repo_root, &sf.source_relpath)
            .map_err(|e| format!("source path `{}` failed safety check: {e}", sf.source_relpath))?;
        let src_sha = sha256_file(&src_full)
            .map_err(|e| format!("failed to hash `{}`: {e}", sf.source_relpath))?;
        let sc_full = strict_contained_path(repo_root, &sf.relpath)
            .map_err(|e| format!("sidecar path `{}` failed safety check: {e}", sf.relpath))?;
        let sc_sha = sha256_file(&sc_full)
            .map_err(|e| format!("failed to hash `{}`: {e}", sf.relpath))?;

        for tgt in &sf.target_blocks {
            let active_profiles: Vec<&String> = if tgt.effective_profiles.is_empty() {
                examined_profiles.iter().collect()
            } else {
                examined_profiles
                    .iter()
                    .filter(|pid| tgt.effective_profiles.iter().any(|ep| ep == *pid))
                    .collect()
            };

            for pid in active_profiles {
                let input_fp = compute_sidecar_target_input_fingerprint(
                    pid,
                    &tgt.bind.id,
                    &src_sha,
                    &sc_sha,
                    &tgt.block_sha256,
                    toolchain_fingerprint,
                )
                .map_err(|e| format!("failed to compute input_fingerprint: {e}"))?;

                *fn_count_by_profile.entry(pid.clone()).or_insert(0) += 1;
                observed_by_profile
                    .entry(pid.clone())
                    .or_default()
                    .insert(sf.source_relpath.clone());

                functions.push(BaselineFunctionEntry {
                    target_id: tgt.bind.id.clone(),
                    profile_id: pid.clone(),
                    name: tgt.qualified_name.clone(),
                    source: SourceLoc {
                        file: sf.source_relpath.clone(),
                        line: tgt.bind.owner.line as u32,
                        column: tgt.bind.owner.column.unwrap_or(1) as u32,
                        offset: tgt.bind.owner.offset.unwrap_or(0) as u32,
                    },
                    classification: "definition".to_string(),
                    annotation_status: tgt.status,
                    input_fingerprint: input_fp,
                    source_fingerprint: src_sha.clone(),
                    dependency_fingerprint: sc_sha.clone(),
                });
            }
        }
    }

    functions.sort_by(|a, b| {
        a.profile_id
            .cmp(&b.profile_id)
            .then_with(|| a.target_id.cmp(&b.target_id))
    });

    let source_files: Vec<String> = source_files_set.into_iter().collect();
    let mut profiles = Vec::with_capacity(declared_profiles.len());
    for pid in declared_profiles {
        let is_examined = examined_set.contains(pid.as_str());
        let observed = observed_by_profile.get(pid);
        let unobserved: Vec<String> = if is_examined {
            source_files
                .iter()
                .filter(|f| observed.is_none_or(|set| !set.contains(*f)))
                .cloned()
                .collect()
        } else {
            source_files.clone()
        };
        profiles.push(CoverageProfileSummary {
            id: pid.clone(),
            status: if is_examined {
                "inventoried".to_string()
            } else {
                "unexamined".to_string()
            },
            reason: if is_examined {
                None
            } else {
                Some("not examined".to_string())
            },
            input_fingerprint: None,
            function_count: fn_count_by_profile.get(pid).copied().unwrap_or(0),
            unobserved_source_files: unobserved,
        });
    }

    Ok(CoverageSnapshot {
        source_revision,
        source_dirty,
        scope: scope.clone(),
        declared_profiles: declared_profiles.to_vec(),
        examined_profiles: examined_profiles.to_vec(),
        unexamined_profiles: unexamined_profiles.to_vec(),
        profiles,
        source_files,
        functions,
        toolchain_fingerprint: toolchain_fingerprint.to_string(),
    })
}

fn evaluate_trusted_baseline_against_sidecars(
    repo_root: &Path,
    parsed_files: &[SidecarFile],
    baseline: &AnnotationBaseline,
) -> Result<CoverageCheckReport, String> {
    let snapshot = build_sidecar_coverage_snapshot(
        repo_root,
        parsed_files,
        &baseline.declared_profiles,
        &baseline.examined_profiles,
        &baseline.unexamined_profiles,
        &baseline.scope,
        &baseline.toolchain_fingerprint,
        Some(baseline.source_revision.clone()),
        false,
    )?;
    check_coverage_against_baseline(&snapshot, baseline)
        .map_err(|e| format!("baseline zero-regression comparison failed: {e}"))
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
    let mut all_parsed_for_baseline: Vec<SidecarFile> = Vec::new();
    let mut scanned_full_repo = false;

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
            scanned_full_repo = sidecar_paths.is_empty();
            let scan_opts = ScanOptions {
                source_roots: source_roots.clone(),
                exclude_prefixes: exclude_prefixes.clone(),
                paths: sidecar_paths,
                sidecar_root: cli.contracts_dir.clone(),
            };

            let (outcomes, context) = match discover_lint_inputs(&repo_root, &scan_opts) {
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
            let lint_report = lint_with_context(
                &parsed_files,
                &context,
                parse_diagnostics,
                boundary_registry.as_ref(),
                &lint_opts,
            );
            for d in lint_report.diagnostics {
                diagnostics.push(from_lint_diagnostic(d));
            }
            if scanned_full_repo {
                all_parsed_for_baseline = parsed_files;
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
    // - When `--changed-since` selected zero files (`skip_sidecar_scan`), never fall back to parsing every TU.
    let mut libclang_checked_tus = 0usize;
    let explicit_cc = args.compilation_database.is_some();
    let explicit_libclang = args.libclang.is_some();
    let empty_changed_selection = args.changed_since.is_some() && target_paths.is_empty();

    let mut loaded_clang = if explicit_libclang {
        match LibClang::load(args.libclang.as_deref()) {
            Ok(c) => Some(c),
            Err(e) => {
                let _ = writeln!(err, "contracts check: failed to load explicit --libclang: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    } else {
        None
    };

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

        let should_validate_db = db_present
            && (explicit_cc
                || (!empty_changed_selection
                    && (explicit_libclang
                        || LibClang::find_library_path(args.libclang.as_deref()).is_some())));

        if should_validate_db {
            let scope = match ScopeFilter::new(
                &repo_root,
                source_roots.clone(),
                exclude_prefixes.clone(),
            ) {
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

            if !empty_changed_selection {
                let clang = match loaded_clang.take() {
                    Some(c) => c,
                    None => match LibClang::load(args.libclang.as_deref()) {
                        Ok(c) => c,
                        Err(e) => {
                            let _ = writeln!(err, "contracts check: failed to load libclang: {e}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                    },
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
                    match clang.check_translation_unit_diagnostics(entry, &spec, &scope) {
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
    }

    // 6. Optional AnnotationSession pinning verification (`--session-dir`).
    let mut session_receipt_sha256: Option<String> = None;
    if let Some(ref session_dir) = args.session_dir {
        let resolved_session = if session_dir.is_absolute() {
            session_dir.clone()
        } else {
            repo_root.join(session_dir)
        };
        let receipt: SessionReceipt =
            match validate_session_receipt(&resolved_session, Some(&repo_root)) {
                Ok(r) => r,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts check: AnnotationSession pinning verification failed for `{}`: {e}",
                        resolved_session.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
        session_receipt_sha256 = Some(receipt.receipt_sha256);
    }

    // 7. Optional immutable Git `--trusted-baseline <git-sha>:<path>` zero-regression check.
    let mut baseline_evidence: Option<CiBaselineEvidence> = None;
    let mut baseline_coverage: Option<CoverageCheckReport> = None;
    if let Some(ref spec) = args.trusted_baseline {
        let (base_rev, base_path) = match parse_trusted_baseline_spec(spec) {
            Ok(pair) => pair,
            Err(msg) => {
                let _ = writeln!(err, "contracts check: {msg}");
                return ExitCode::ToolOrIntegrityError;
            }
        };
        let (baseline, evidence) = match load_trusted_baseline(&repo_root, base_rev, base_path) {
            Ok(pair) => pair,
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts check: failed to load immutable trusted baseline `{spec}`: {e}"
                );
                return ExitCode::ToolOrIntegrityError;
            }
        };

        // Ensure we evaluate the full in-scope sidecar set against the immutable baseline.
        if !scanned_full_repo {
            let full_scan_opts = ScanOptions {
                source_roots: if baseline.scope.include_prefixes.is_empty() {
                    source_roots.clone()
                } else {
                    baseline.scope.include_prefixes.clone()
                },
                exclude_prefixes: if baseline.scope.exclude_prefixes.is_empty() {
                    exclude_prefixes.clone()
                } else {
                    baseline.scope.exclude_prefixes.clone()
                },
                paths: Vec::new(),
                sidecar_root: cli.contracts_dir.clone(),
            };
            let full_outcomes = match discover_and_parse_parallel(&repo_root, &full_scan_opts) {
                Ok(o) => o,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts check: failed to scan sidecars for trusted baseline check: {e}"
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            for outcome in full_outcomes {
                if let ParsedSidecarOutcome::Parsed(sf) = outcome {
                    all_parsed_for_baseline.push(sf);
                }
            }
        }

        let cov_report = match evaluate_trusted_baseline_against_sidecars(
            &repo_root,
            &all_parsed_for_baseline,
            &baseline,
        ) {
            Ok(r) => r,
            Err(msg) => {
                let _ = writeln!(err, "contracts check: {msg}");
                return ExitCode::ToolOrIntegrityError;
            }
        };
        for d in &cov_report.diagnostics {
            diagnostics.push(CheckDiagnostic {
                severity: "error".to_string(),
                rule_id: format!("baseline/{}", d.code),
                file: d
                    .file
                    .clone()
                    .unwrap_or_else(|| evidence.path.clone()),
                line: 1,
                column: 1,
                message: d.message.clone(),
            });
        }
        baseline_evidence = Some(evidence);
        baseline_coverage = Some(cov_report);
    }

    // Explicit models are checked even if the changed-file filter selected
    // no sidecars. Their findings cannot change the source proof status.
    let mut protocols = BTreeMap::new();
    let mut checked = BTreeSet::new();
    for (model, build) in args
        .protocols
        .iter()
        .map(|p| (p, false))
        .chain(args.protocol_builds.iter().map(|p| (p, true)))
    {
        let file = model.display().to_string();
        if !checked.insert((model, build)) {
            continue;
        }
        let report = match crate::protocol_cmd::check(&repo_root, model, build) {
            Ok(report) => report,
            Err(message) => {
                let _ = writeln!(err, "contracts check: {file}: {message}");
                return ExitCode::ToolOrIntegrityError;
            }
        };
        for (kind, entries) in [
            ("service", &report.model.services),
            ("claim", &report.model.claims),
            ("build", &report.builds),
        ] {
            for (name, finding) in entries {
                if finding.outcome != ProofStatus::Conditional {
                    diagnostics.push(CheckDiagnostic {
                        severity: "error".into(),
                        rule_id: format!("protocol/{kind}"),
                        file: file.clone(),
                        line: 1,
                        column: 1,
                        message: format!(
                            "{name} ({}) {}",
                            finding.outcome,
                            finding.diagnostic.as_deref().unwrap_or_default()
                        ),
                    });
                }
            }
        }
        protocols.insert(file, report);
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
    let baseline_ok = baseline_coverage.as_ref().is_none_or(|c| c.passed);
    let passed = error_count == 0 && baseline_ok && (!args.strict_hygiene || warning_count == 0);

    let report = CheckReport {
        protocols,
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
        baseline_evidence,
        baseline_coverage,
        session_receipt_sha256,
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
    if !report.protocols.is_empty() && !matches!(fmt, OutputFormat::Json | OutputFormat::Sarif) {
        let _ = writeln!(
            out,
            "Checked {} protocol model(s) separately from source proofs.",
            report.protocols.len()
        );
    }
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
