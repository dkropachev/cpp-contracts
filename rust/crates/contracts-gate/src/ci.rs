//! Bounded PR CI runner (`run_pr_ci`).
//!
//! Connects:
//! 1. Git-diff changed files since `--base <ref>` (or explicit `changed_files_override`),
//! 2. Transitive `#include` widening (`contracts_incremental::select_affected_by_changed_files`),
//! 3. Sidecar hygiene linting (`contracts_sidecar::lint_sidecars`),
//! 4. `#219` boundary diffing (`contracts_boundaries::diff_registries`),
//! 5. Incremental cache check & measured telemetry + optional budget evaluation.

use contracts_boundaries::{
    diff_registries, load_registry, parse_registry_toml, DiffReport,
};
use contracts_incremental::{
    evaluate_budgets, peak_rss_kib, run_source_contracts_ci,
    select_affected_by_changed_files, BudgetEvaluation, BudgetThresholds, IncrementalPassConfig,
    PhaseTelemetry, ProofScope, ToolchainIdentity, DEFAULT_PROGRESS_PREMISES,
};
use contracts_schema::{
    reject_symlink_ancestors, sha256_bytes, strict_contained_path, ExitCode, ProgressRecord,
    ProofStatus,
};
use contracts_sidecar::{
    discover_sidecars, lint_sidecars, lint_with_context, parse_lint_inputs_from_discovered,
    LintDiagnostic, LintOptions, LintReport, LintSeverity, ParsedSidecarOutcome, ScanOptions,
    DEFAULT_EXCLUDE_PREFIXES, DEFAULT_SOURCE_ROOTS,
};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crate::error::GateError;

/// Schema version for PR CI reports.
pub const CI_SCHEMA_VERSION: u32 = 1;

/// Kind identifier for PR CI reports.
pub const CI_REPORT_KIND: &str = "contracts-pr-ci-report";

/// Structured finding emitted by `run_pr_ci`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CiFinding {
    pub rule_id: String,
    pub level: String,
    pub file: String,
    pub line: usize,
    pub message: String,
}

/// Request parameters for `run_pr_ci`.
#[derive(Debug, Clone)]
pub struct PrCiRequest {
    pub repo_root: PathBuf,
    pub contracts_dir: Option<PathBuf>,
    pub base_ref: Option<String>,
    pub head_ref: Option<String>,
    /// Optional explicit changed files (repo-relative POSIX paths) used instead of `git diff`.
    pub changed_files_override: Option<Vec<String>>,
    pub source_roots: Vec<String>,
    pub exclude_prefixes: Vec<String>,
    pub boundary_registry_relpath: Option<String>,
    pub base_boundary_registry_path: Option<PathBuf>,
    pub validate_boundary_paths: bool,
    pub strict_hygiene: bool,
    pub fail_on_pending: bool,
    pub budget_check: bool,
    pub budget_thresholds: Option<BudgetThresholds>,
    pub cache_dir: Option<PathBuf>,
    /// Disable persistent CI cache reuse and run with an isolated ephemeral cache.
    pub no_cache: bool,
    pub profile_ids: Vec<String>,
    pub max_workers: usize,
}

impl PrCiRequest {
    pub fn for_repo(repo_root: PathBuf) -> Self {
        Self {
            repo_root,
            contracts_dir: None,
            base_ref: None,
            head_ref: None,
            changed_files_override: None,
            source_roots: DEFAULT_SOURCE_ROOTS.iter().map(|s| (*s).to_string()).collect(),
            exclude_prefixes: DEFAULT_EXCLUDE_PREFIXES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            boundary_registry_relpath: None,
            base_boundary_registry_path: None,
            validate_boundary_paths: true,
            strict_hygiene: false,
            fail_on_pending: false,
            budget_check: false,
            budget_thresholds: None,
            cache_dir: None,
            no_cache: false,
            profile_ids: vec!["c++23-dev".to_string()],
            max_workers: 2,
        }
    }
}

/// Consolidated bounded PR CI report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PrCiReport {
    pub schema_version: u32,
    pub kind: String,
    pub status: String,
    pub exit_code: i32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_ref: Option<String>,
    pub changed_files: Vec<String>,
    pub widened_sources: Vec<String>,
    pub lint_report: LintReport,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary_diff: Option<DiffReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub incremental_telemetry: Option<PhaseTelemetry>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub budget_evaluation: Option<BudgetEvaluation>,
    pub progress: ProgressRecord,
    pub findings: Vec<CiFinding>,
}

impl PrCiReport {
    pub fn exit(&self) -> ExitCode {
        ExitCode::from_i32(self.exit_code).unwrap_or(ExitCode::ToolOrIntegrityError)
    }
}

fn validate_git_ref(raw: &str, label: &str) -> Result<String, GateError> {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.starts_with('-')
        || trimmed.contains('\0')
        || trimmed.chars().any(char::is_whitespace)
    {
        return Err(GateError::InvalidInput(format!(
            "unsafe git ref for {label}: {raw:?}"
        )));
    }
    Ok(trimmed.to_string())
}

fn verify_git_ref_exists(repo_root: &Path, safe_ref: &str, label: &str) -> Result<(), GateError> {
    let output = Command::new("git")
        .args([
            "--no-optional-locks",
            "-C",
            &repo_root.display().to_string(),
            "rev-parse",
            "--verify",
            &format!("{safe_ref}^{{commit}}"),
        ])
        .output()
        .map_err(|source| GateError::Io {
            path: repo_root.to_path_buf(),
            source,
        })?;
    if !output.status.success() {
        return Err(GateError::InvalidInput(format!(
            "git {label} ref `{safe_ref}` could not be resolved: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    Ok(())
}

fn git_changed_files(
    repo_root: &Path,
    base_ref: &str,
    head_ref: Option<&str>,
) -> Result<Vec<String>, GateError> {
    let safe_base = validate_git_ref(base_ref, "--base")?;
    verify_git_ref_exists(repo_root, &safe_base, "--base")?;
    let rev_spec = if let Some(h) = head_ref {
        let safe_head = validate_git_ref(h, "--head")?;
        verify_git_ref_exists(repo_root, &safe_head, "--head")?;
        format!("{safe_base}...{safe_head}")
    } else {
        safe_base
    };

    let output = Command::new("git")
        .args([
            "--no-optional-locks",
            "-C",
            &repo_root.display().to_string(),
            "diff",
            "--name-only",
            "--no-renames",
            "-z",
            &rev_spec,
            "--",
        ])
        .output()
        .map_err(|source| GateError::Io {
            path: repo_root.to_path_buf(),
            source,
        })?;
    if !output.status.success() {
        return Err(GateError::InvalidInput(format!(
            "git diff failed (status {:?}): {}",
            output.status.code(),
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }

    let mut files = Vec::new();
    for raw_entry in output.stdout.split(|b| *b == 0) {
        if raw_entry.is_empty() {
            continue;
        }
        let path_str = std::str::from_utf8(raw_entry).map_err(|e| {
            GateError::Integrity(format!(
                "git diff produced non-UTF-8 path (rejected fail-closed): {e}"
            ))
        })?;
        if !path_str.is_empty() {
            files.push(path_str.replace('\\', "/"));
        }
    }
    files.sort();
    files.dedup();
    Ok(files)
}

fn load_git_blob(repo_root: &Path, git_ref: &str, relpath: &str) -> Result<Option<String>, GateError> {
    let safe_ref = validate_git_ref(git_ref, "--base")?;
    verify_git_ref_exists(repo_root, &safe_ref, "--base")?;

    // Check whether the path exists in the base tree via `git ls-tree` so missing path at
    // base_ref is cleanly distinguished from corrupt git repo / execution errors.
    let ls_out = Command::new("git")
        .args([
            "--no-optional-locks",
            "-C",
            &repo_root.display().to_string(),
            "ls-tree",
            "--name-only",
            "-z",
            &safe_ref,
            "--",
            relpath,
        ])
        .output()
        .map_err(|source| GateError::Io {
            path: repo_root.to_path_buf(),
            source,
        })?;
    if !ls_out.status.success() {
        return Err(GateError::InvalidInput(format!(
            "git ls-tree failed for `{safe_ref}` -- `{relpath}`: {}",
            String::from_utf8_lossy(&ls_out.stderr).trim()
        )));
    }
    if ls_out.stdout.is_empty() {
        return Ok(None);
    }

    let spec = format!("{safe_ref}:{relpath}");
    let output = Command::new("git")
        .args([
            "--no-optional-locks",
            "-C",
            &repo_root.display().to_string(),
            "show",
            &spec,
        ])
        .output()
        .map_err(|source| GateError::Io {
            path: repo_root.to_path_buf(),
            source,
        })?;
    if !output.status.success() {
        return Err(GateError::InvalidInput(format!(
            "git show `{spec}` failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    String::from_utf8(output.stdout)
        .map(Some)
        .map_err(|e| GateError::Integrity(format!("base boundary registry `{spec}` is not UTF-8: {e}")))
}

fn discover_boundary_registry_relpath(repo_root: &Path, explicit: Option<&str>) -> Option<String> {
    if let Some(rel) = explicit {
        return Some(rel.to_string());
    }
    for rel in [
        "contracts/boundaries.toml",
        "contracts/boundaries/impossible-and-trusted.json",
    ] {
        // Use symlink_metadata so symlinked default registries are discovered and rejected fail-closed!
        if fs::symlink_metadata(repo_root.join(rel)).is_ok() {
            return Some(rel.to_string());
        }
    }
    None
}

fn dir_is_writable(dir: &Path) -> bool {
    if fs::create_dir_all(dir).is_err() {
        return false;
    }
    let probe = dir.join(format!(".contracts-ci-probe-{}", std::process::id()));
    if fs::write(&probe, b"ok").is_ok() {
        let _ = fs::remove_file(&probe);
        true
    } else {
        false
    }
}

fn default_ci_cache_repo_key(repo_root: &Path, contracts_dir: Option<&Path>) -> Result<String, GateError> {
    let canon_repo = fs::canonicalize(repo_root).map_err(|source| GateError::Io {
        path: repo_root.to_path_buf(),
        source,
    })?;
    let canon_contracts = match contracts_dir {
        Some(dir) => Some(fs::canonicalize(dir).map_err(|source| GateError::Io {
            path: dir.to_path_buf(),
            source,
        })?),
        None => None,
    };
    let mut key_material = canon_repo.to_string_lossy().into_owned();
    key_material.push('\0');
    if let Some(ref c) = canon_contracts {
        key_material.push_str(&c.to_string_lossy());
    }
    Ok(sha256_bytes(key_material.as_bytes())[..32].to_string())
}

fn resolve_ci_cache_dir(
    req: &PrCiRequest,
) -> Result<(PathBuf, Option<tempfile::TempDir>), GateError> {
    if req.no_cache {
        let tmp = tempfile::TempDir::new().map_err(|source| GateError::Io {
            path: req.repo_root.clone(),
            source,
        })?;
        return Ok((tmp.path().join("cache"), Some(tmp)));
    }
    if let Some(ref explicit) = req.cache_dir {
        return Ok((explicit.clone(), None));
    }

    let repo_key = default_ci_cache_repo_key(&req.repo_root, req.contracts_dir.as_deref())?;

    if let Ok(env_dir) = std::env::var("CPP_CONTRACTS_CACHE_DIR") {
        let trimmed = env_dir.trim();
        if !trimmed.is_empty() {
            let candidate = PathBuf::from(trimmed).join("ci").join(&repo_key);
            reject_symlink_ancestors(&candidate, None)?;
            return Ok((candidate, None));
        }
    }

    let mut candidates = Vec::new();
    if let Ok(xdg) = std::env::var("XDG_CACHE_HOME") {
        let trimmed = xdg.trim();
        if !trimmed.is_empty() {
            candidates.push(PathBuf::from(trimmed).join("cpp-contracts/ci").join(&repo_key));
        }
    } else if let Ok(home) = std::env::var("HOME") {
        let trimmed = home.trim();
        if !trimmed.is_empty() {
            candidates.push(
                PathBuf::from(trimmed)
                    .join(".cache/cpp-contracts/ci")
                    .join(&repo_key),
            );
        }
    }
    candidates.push(
        std::env::temp_dir()
            .join("cpp-contracts-ci-cache")
            .join(&repo_key),
    );

    for candidate in candidates {
        if reject_symlink_ancestors(&candidate, None).is_ok() && dir_is_writable(&candidate) {
            return Ok((candidate, None));
        }
    }

    let tmp = tempfile::TempDir::new().map_err(|source| GateError::Io {
        path: req.repo_root.clone(),
        source,
    })?;
    Ok((tmp.path().join("cache"), Some(tmp)))
}

/// Run bounded PR CI lane: git diff -> transitive `#include` widening ->
/// sidecar hygiene -> `#219` boundary diff -> incremental check -> optional budget check.
pub fn run_pr_ci(req: &PrCiRequest) -> Result<PrCiReport, GateError> {
    let t_start = Instant::now();

    reject_symlink_ancestors(&req.repo_root, None)?;
    let root_meta = fs::symlink_metadata(&req.repo_root).map_err(|source| GateError::Io {
        path: req.repo_root.clone(),
        source,
    })?;
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return Err(GateError::Integrity(format!(
            "repository root `{}` must be a regular non-symlink directory",
            req.repo_root.display()
        )));
    }

    // 1. Discover all in-scope sidecars & their adjacent sources.
    let scan_opts = ScanOptions {
        source_roots: req.source_roots.clone(),
        exclude_prefixes: req.exclude_prefixes.clone(),
        paths: Vec::new(),
        sidecar_root: req.contracts_dir.clone(),
    };
    let discovered = discover_sidecars(&req.repo_root, &scan_opts)?;
    let all_sources: Vec<String> = discovered
        .iter()
        .filter_map(|(sc_rel, _)| sc_rel.strip_suffix(".contracts.hpp").map(ToString::to_string))
        .collect();

    // 2. Determine changed files (override or git diff).
    let changed_files = if let Some(ref override_files) = req.changed_files_override {
        let mut f = override_files.clone();
        f.sort();
        f.dedup();
        f
    } else if let Some(ref base) = req.base_ref {
        git_changed_files(&req.repo_root, base, req.head_ref.as_deref())?
    } else {
        // Default: check all discovered sources when neither --base nor override is supplied.
        all_sources.clone()
    };

    // 3. Conservative transitive #include widening over all in-scope sources.
    let widened_set = select_affected_by_changed_files(
        &req.repo_root,
        &all_sources,
        &changed_files,
        &req.source_roots,
    )?;
    let widened_sources: Vec<String> = widened_set.into_iter().collect();

    // 4. Boundary registry validation and optional diff against base.
    let contracts_root = req.contracts_dir.as_deref().unwrap_or(&req.repo_root);
    let reg_rel = discover_boundary_registry_relpath(
        contracts_root,
        req.boundary_registry_relpath.as_deref(),
    );
    let mut loaded_registry = None;
    let mut boundary_diff: Option<DiffReport> = None;
    let mut findings: Vec<CiFinding> = Vec::new();

    if let Some(ref rel) = reg_rel {
        let head_path = strict_contained_path(contracts_root, rel)?;
        let (head_reg, _) = load_registry(&head_path, &req.repo_root, req.validate_boundary_paths)?;

        if let Some(ref base_path) = req.base_boundary_registry_path {
            reject_symlink_ancestors(base_path, None)?;
            let (base_reg, _) = load_registry(base_path, &req.repo_root, false)?;
            let diff = diff_registries(&base_reg, &head_reg);
            if !diff.passed() {
                for r in &diff.regressions {
                    findings.push(CiFinding {
                        rule_id: format!("boundary-diff/{}", r.code),
                        level: "error".to_string(),
                        file: rel.clone(),
                        line: 1,
                        message: r.message.clone(),
                    });
                }
            }
            boundary_diff = Some(diff);
        } else if let Some(ref base_ref) = req.base_ref {
            if let Some(base_text) = load_git_blob(&req.repo_root, base_ref, rel)? {
                let base_reg = parse_registry_toml(&base_text)?;
                let diff = diff_registries(&base_reg, &head_reg);
                if !diff.passed() {
                    for r in &diff.regressions {
                        findings.push(CiFinding {
                            rule_id: format!("boundary-diff/{}", r.code),
                            level: "error".to_string(),
                            file: rel.clone(),
                            line: 1,
                            message: r.message.clone(),
                        });
                    }
                }
                boundary_diff = Some(diff);
            }
        }
        loaded_registry = Some(head_reg);
    }

    // 5. Run sidecar hygiene linter over all widened sidecars, reusing the
    //    already-discovered sidecar list instead of repeating the source-root walk.
    let selected_sidecars: BTreeSet<String> = widened_sources
        .iter()
        .map(|s| format!("{s}.contracts.hpp"))
        .collect();
    let lint_opts = LintOptions {
        strict_hygiene: req.strict_hygiene,
        fail_on_pending: req.fail_on_pending,
    };
    let lint_report = if selected_sidecars.is_empty() {
        lint_sidecars(&[], Vec::new(), loaded_registry.as_ref(), &lint_opts)
    } else {
        let (outcomes, context) =
            parse_lint_inputs_from_discovered(&discovered, &selected_sidecars)?;
        let mut parsed_sidecars = Vec::new();
        let mut parse_diags = Vec::new();
        for outcome in outcomes {
            match outcome {
                ParsedSidecarOutcome::Parsed(sc) => parsed_sidecars.push(sc),
                ParsedSidecarOutcome::ParseError {
                    relpath,
                    line,
                    message,
                } => {
                    parse_diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "syntax/parse-error".to_string(),
                        file: relpath,
                        line,
                        target_id: None,
                        target_selector: None,
                        message,
                    });
                }
            }
        }
        lint_with_context(
            &parsed_sidecars,
            &context,
            parse_diags,
            loaded_registry.as_ref(),
            &lint_opts,
        )
    };

    for diag in &lint_report.diagnostics {
        findings.push(CiFinding {
            rule_id: diag.rule_id.clone(),
            level: match diag.severity {
                LintSeverity::Error => "error".to_string(),
                LintSeverity::Warning => "warning".to_string(),
                LintSeverity::Note => "note".to_string(),
            },
            file: diag.file.clone(),
            line: diag.line,
            message: diag.message.clone(),
        });
    }

    // 6. Run incremental cache check & telemetry when widened sources & boundary registry exist,
    //    skipping if sidecar parse errors were already recorded so PR CI emits structured
    //    PrCiReport + SARIF with exit 1 instead of crashing with exit 2.
    let has_parse_errors = lint_report
        .diagnostics
        .iter()
        .any(|d| d.rule_id == "syntax/parse-error");
    let mut incremental_telemetry: Option<PhaseTelemetry> = None;
    let mut budget_evaluation: Option<BudgetEvaluation> = None;

    if !widened_sources.is_empty() && !has_parse_errors {
        if let Some(ref rel) = reg_rel {
            let (cache_dir, _ephemeral_cache_guard) = resolve_ci_cache_dir(req)?;

            let mut profiles_map = BTreeMap::new();
            let pids = if req.profile_ids.is_empty() {
                vec!["c++23-dev".to_string()]
            } else {
                req.profile_ids.clone()
            };
            for pid in &pids {
                profiles_map.insert(
                    pid.clone(),
                    json!({ "profile_id": pid, "ci": true }),
                );
            }

            let inc_cfg = IncrementalPassConfig {
                repo_root: req.repo_root.clone(),
                contracts_dir: req.contracts_dir.clone(),
                cache_dir,
                bundle_out_dir: PathBuf::new(),
                selected_sources: widened_sources.clone(),
                include_dirs: req.source_roots.clone(),
                profiles: profiles_map,
                boundary_registry_relpath: rel.clone(),
                validate_boundary_paths: req.validate_boundary_paths,
                strategy: "async".to_string(),
                proof_scope: ProofScope::SourceContracts,
                toolchain: ToolchainIdentity {
                    image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
                    lock_file: "contracts/toolchain.lock".to_string(),
                    lock_sha256: sha256_bytes(b"ci-native-rust"),
                    antt_kernel: "both".to_string(),
                    allow_axioms: false,
                    allow_holes: false,
                    toolkit_digest: sha256_bytes(env!("CARGO_PKG_VERSION").as_bytes()),
                },
                source_revision: None,
                source_dirty: false,
                progress_premises: DEFAULT_PROGRESS_PREMISES
                    .iter()
                    .map(|s| (*s).to_string())
                    .collect(),
                incomplete_closure_targets: Default::default(),
            };

            let workers = req.max_workers.max(1);
            let telemetry = run_source_contracts_ci(&inc_cfg, workers)?;

            if req.budget_check {
                let thresholds = req
                    .budget_thresholds
                    .clone()
                    .unwrap_or_default();
                let eval = if telemetry.cache_hits == 0 {
                    evaluate_budgets(&telemetry, None, None, &thresholds)?
                } else {
                    // When cache is warm, construct a valid synthetic cold reference
                    // using measured elapsed and evaluate this pass as incremental/warm.
                    let synthetic_cold = PhaseTelemetry::from_measured(
                        telemetry.elapsed_ms,
                        telemetry.peak_memory_kib,
                        0,
                        (telemetry.cache_hits + telemetry.cache_misses).max(1),
                        false,
                    )?;
                    evaluate_budgets(&synthetic_cold, None, Some(&telemetry), &thresholds)?
                };
                if !eval.passed {
                    for v in &eval.violations {
                        findings.push(CiFinding {
                            rule_id: "budget-violation".to_string(),
                            level: "error".to_string(),
                            file: "contracts.toml".to_string(),
                            line: 1,
                            message: v.clone(),
                        });
                    }
                }
                budget_evaluation = Some(eval);
            }
            incremental_telemetry = Some(telemetry);
        } else if req.budget_check {
            let elapsed_ms = t_start.elapsed().as_secs_f64() * 1000.0;
            let telem = PhaseTelemetry::from_measured(
                elapsed_ms,
                peak_rss_kib(),
                0,
                widened_sources.len() as u64,
                false,
            )?;
            let thresholds = req.budget_thresholds.clone().unwrap_or_default();
            let eval = evaluate_budgets(&telem, None, None, &thresholds)?;
            if !eval.passed {
                for v in &eval.violations {
                    findings.push(CiFinding {
                        rule_id: "budget-violation".to_string(),
                        level: "error".to_string(),
                        file: "contracts.toml".to_string(),
                        line: 1,
                        message: v.clone(),
                    });
                }
            }
            incremental_telemetry = Some(telem);
            budget_evaluation = Some(eval);
        }
    }

    let boundary_ok = boundary_diff.as_ref().is_none_or(DiffReport::passed);
    let budget_ok = budget_evaluation.as_ref().is_none_or(|b| b.passed);
    let passed = lint_report.passed() && boundary_ok && budget_ok;

    Ok(PrCiReport {
        schema_version: CI_SCHEMA_VERSION,
        kind: CI_REPORT_KIND.to_string(),
        status: if passed { "passed" } else { "failed" }.to_string(),
        exit_code: if passed {
            ExitCode::Pass.as_i32()
        } else {
            ExitCode::GateFailed.as_i32()
        },
        base_ref: req.base_ref.clone(),
        changed_files,
        widened_sources,
        lint_report,
        boundary_diff,
        incremental_telemetry,
        budget_evaluation,
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: vec![
                "PR CI hygiene and incremental checks never discharge scheduler fairness or liveness"
                    .to_string(),
            ],
        },
        findings,
    })
}
