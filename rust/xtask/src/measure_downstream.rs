//! Native Rust downstream CI wall-time, peak RSS, and incremental cache
//! telemetry measurer replacing `scripts/measure_downstream_ci.py`.

use chrono::Utc;
use clap::{Args, ValueEnum};
use contracts_schema::{
    atomic_write_json, load_config, open_regular_no_symlink, read_regular_to_string,
    to_pretty_canonical_json_string, ProjectLanguage,
};
use serde::{Deserialize, Serialize};
use std::io::Write;
use std::path::{Path, PathBuf};

use crate::{
    find_on_path, guard_no_forbidden_flags, resolve_repo_root, run_command_measured,
    validate_existing_dir, validate_output_file_path, XtaskError,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DownstreamLang {
    Auto,
    Cpp,
    Rust,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProofScope {
    None,
    SourceContracts,
    Full,
}

#[derive(Debug, Args)]
pub struct MeasureDownstreamArgs {
    /// Path to downstream C++ or Rust repository checkout
    #[arg(long)]
    pub repo: PathBuf,

    /// Downstream language (`auto`, `cpp`, or `rust`)
    #[arg(long, value_enum, default_value_t = DownstreamLang::Auto)]
    pub lang: DownstreamLang,

    /// Number of warm measurement iterations (>= 1)
    #[arg(long, default_value_t = 1)]
    pub iterations: usize,

    /// Optional proof scope to measure (`none`, `source-contracts`, `full`)
    #[arg(long, value_enum, default_value_t = ProofScope::None)]
    pub proof_scope: ProofScope,

    /// Optional explicit path to native `contracts` binary for verification measurement phases
    #[arg(long)]
    pub contracts_bin: Option<PathBuf>,

    /// Optional incremental verification report JSON to extract cache hit/miss telemetry from
    #[arg(long)]
    pub cache_report: Option<PathBuf>,

    /// Optional output path for canonical JSON telemetry report
    #[arg(long)]
    pub output: Option<PathBuf>,

    /// Validate repo and emit measurement plan without executing build/test commands
    #[arg(long)]
    pub dry_run: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PhaseMeasurement {
    pub phase: String,
    pub command: Vec<String>,
    pub wall_seconds: f64,
    pub elapsed_ms: u64,
    pub peak_rss_kib: u64,
    pub exit_code: Option<i32>,
    pub status: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CacheTelemetry {
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub total_targets: u64,
    pub hit_rate: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DownstreamReport {
    pub schema_version: u32,
    pub kind: String,
    pub observed_at: String,
    pub repo: String,
    pub repo_revision: Option<String>,
    pub language: String,
    pub proof_scope: ProofScope,
    pub dry_run: bool,
    pub status: String,
    pub phases: Vec<PhaseMeasurement>,
    pub peak_rss_kib: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cache_telemetry: Option<CacheTelemetry>,
    pub progress_discharged_by_safety: bool,
    pub limits: Vec<String>,
}

/// Detect whether a downstream repository is C++ or Rust.
pub fn detect_language(repo: &Path, requested: DownstreamLang) -> Result<ProjectLanguage, XtaskError> {
    match requested {
        DownstreamLang::Cpp => return Ok(ProjectLanguage::Cpp),
        DownstreamLang::Rust => return Ok(ProjectLanguage::Rust),
        DownstreamLang::Auto => {}
    }

    let contracts_toml = repo.join("contracts.toml");
    if contracts_toml.is_file() {
        let cfg = load_config(&contracts_toml).map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "failed to parse `{}`: {e}",
                contracts_toml.display()
            ))
        })?;
        return Ok(cfg.project.language);
    }

    if repo.join("Cargo.toml").is_file() {
        return Ok(ProjectLanguage::Rust);
    }
    if repo.join("CMakeLists.txt").is_file()
        || repo.join("scripts/build_and_test.sh").is_file()
        || repo.join("compile_commands.json").is_file()
    {
        return Ok(ProjectLanguage::Cpp);
    }

    Err(XtaskError::IntegrityOrTool(format!(
        "could not auto-detect downstream language in `{}` (expected contracts.toml, Cargo.toml, or CMakeLists.txt); pass --lang cpp|rust",
        repo.display()
    )))
}

/// Extract cache hit/miss telemetry from an incremental verification report JSON.
pub fn parse_cache_telemetry(path: &Path) -> Result<CacheTelemetry, XtaskError> {
    let text = read_regular_to_string(path).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to read cache report `{}`: {e}",
            path.display()
        ))
    })?;
    let val: serde_json::Value = serde_json::from_str(&text).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to parse cache report JSON `{}`: {e}",
            path.display()
        ))
    })?;

    let container = val.get("incremental").unwrap_or(&val);
    let hits = container
        .get("cache_hits")
        .or_else(|| container.get("hits"))
        .and_then(serde_json::Value::as_u64)
        .ok_or_else(|| {
            XtaskError::IntegrityOrTool(
                "cache report JSON missing numeric `cache_hits`/`hits` field".to_string(),
            )
        })?;
    let misses = container
        .get("cache_misses")
        .or_else(|| container.get("misses"))
        .and_then(serde_json::Value::as_u64)
        .ok_or_else(|| {
            XtaskError::IntegrityOrTool(
                "cache report JSON missing numeric `cache_misses`/`misses` field".to_string(),
            )
        })?;
    let total = hits.saturating_add(misses);
    let hit_rate = if total == 0 {
        0.0
    } else {
        hits as f64 / total as f64
    };
    Ok(CacheTelemetry {
        cache_hits: hits,
        cache_misses: misses,
        total_targets: total,
        hit_rate,
    })
}

fn repo_git_revision(repo: &Path) -> Option<String> {
    run_command_measured(
        "git",
        &[
            "--no-optional-locks".to_string(),
            "-C".to_string(),
            repo.display().to_string(),
            "rev-parse".to_string(),
            "HEAD".to_string(),
        ],
        None,
        &[],
        None,
    )
    .ok()
    .filter(|c| c.exit_code == 0)
    .map(|c| c.stdout.trim().to_string())
}

pub struct MeasurementCommand {
    pub phase: String,
    pub program: String,
    pub args: Vec<String>,
    pub envs: Vec<(String, String)>,
}

fn resolve_contracts_invocation(
    explicit_bin: Option<&Path>,
) -> Result<(String, Vec<String>), XtaskError> {
    if let Some(bin) = explicit_bin {
        open_regular_no_symlink(bin).map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "invalid --contracts-bin `{}`: {e}",
                bin.display()
            ))
        })?;
        return Ok((bin.display().to_string(), Vec::new()));
    }

    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            let sibling = dir.join("contracts");
            if sibling.is_file() {
                return Ok((sibling.display().to_string(), Vec::new()));
            }
        }
    }

    if let Some(found) = find_on_path("contracts") {
        return Ok((found.display().to_string(), Vec::new()));
    }

    if let Ok(root) = resolve_repo_root(None) {
        let manifest = root.join("rust/Cargo.toml");
        if manifest.is_file() {
            return Ok((
                "cargo".to_string(),
                vec![
                    "run".to_string(),
                    "--manifest-path".to_string(),
                    manifest.display().to_string(),
                    "-p".to_string(),
                    "contracts-cli".to_string(),
                    "--locked".to_string(),
                    "--".to_string(),
                ],
            ));
        }
    }

    Err(XtaskError::IntegrityOrTool(
        "proof measurement requires a native `contracts` binary (pass --contracts-bin or build contracts-cli)".to_string(),
    ))
}

pub fn build_measurement_commands(
    repo: &Path,
    lang: ProjectLanguage,
    target_dir: &Path,
    iterations: usize,
    proof_scope: ProofScope,
    contracts_bin: Option<&Path>,
) -> Result<Vec<MeasurementCommand>, XtaskError> {
    let mut cmds = Vec::new();
    match lang {
        ProjectLanguage::Rust => {
            let manifest = repo.join("Cargo.toml");
            if !manifest.is_file() {
                return Err(XtaskError::IntegrityOrTool(format!(
                    "Rust downstream repository `{}` missing Cargo.toml",
                    repo.display()
                )));
            }
            let base_args = vec![
                "test".to_string(),
                "--manifest-path".to_string(),
                manifest.display().to_string(),
                "--target-dir".to_string(),
                target_dir.display().to_string(),
            ];
            guard_no_forbidden_flags(&base_args)?;
            cmds.push(MeasurementCommand {
                phase: "cold-build-test".to_string(),
                program: "cargo".to_string(),
                args: base_args.clone(),
                envs: vec![],
            });
            for idx in 1..=iterations {
                cmds.push(MeasurementCommand {
                    phase: format!("warm-build-test-{idx}"),
                    program: "cargo".to_string(),
                    args: base_args.clone(),
                    envs: vec![],
                });
            }
        }
        ProjectLanguage::Cpp => {
            let build_script = repo.join("scripts/build_and_test.sh");
            if build_script.is_file() {
                let args = vec![build_script.display().to_string()];
                guard_no_forbidden_flags(&args)?;
                let envs = vec![("BUILD_DIR".to_string(), target_dir.display().to_string())];
                cmds.push(MeasurementCommand {
                    phase: "cold-build-test".to_string(),
                    program: "bash".to_string(),
                    args: args.clone(),
                    envs: envs.clone(),
                });
                for idx in 1..=iterations {
                    cmds.push(MeasurementCommand {
                        phase: format!("warm-build-test-{idx}"),
                        program: "bash".to_string(),
                        args: args.clone(),
                        envs: envs.clone(),
                    });
                }
            } else if repo.join("CMakeLists.txt").is_file() {
                let configure_args = vec![
                    "-S".to_string(),
                    repo.display().to_string(),
                    "-B".to_string(),
                    target_dir.display().to_string(),
                    "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON".to_string(),
                ];
                let build_args = vec!["--build".to_string(), target_dir.display().to_string()];
                guard_no_forbidden_flags(&configure_args)?;
                guard_no_forbidden_flags(&build_args)?;
                cmds.push(MeasurementCommand {
                    phase: "cmake-configure".to_string(),
                    program: "cmake".to_string(),
                    args: configure_args,
                    envs: vec![],
                });
                cmds.push(MeasurementCommand {
                    phase: "cold-build".to_string(),
                    program: "cmake".to_string(),
                    args: build_args.clone(),
                    envs: vec![],
                });
                for idx in 1..=iterations {
                    cmds.push(MeasurementCommand {
                        phase: format!("warm-build-{idx}"),
                        program: "cmake".to_string(),
                        args: build_args.clone(),
                        envs: vec![],
                    });
                }
            } else {
                return Err(XtaskError::IntegrityOrTool(format!(
                    "C++ downstream repository `{}` missing scripts/build_and_test.sh and CMakeLists.txt",
                    repo.display()
                )));
            }
        }
    }

    if proof_scope != ProofScope::None {
        let (prog, prefix) = resolve_contracts_invocation(contracts_bin)?;
        let push_contracts =
            |cmds: &mut Vec<MeasurementCommand>, phase: &str, subargs: &[&str]| -> Result<(), XtaskError> {
                let mut full_args = prefix.clone();
                full_args.extend([
                    "--root".to_string(),
                    repo.display().to_string(),
                    "--container".to_string(),
                    "never".to_string(),
                ]);
                for a in subargs {
                    full_args.push((*a).to_string());
                }
                guard_no_forbidden_flags(&full_args)?;
                cmds.push(MeasurementCommand {
                    phase: phase.to_string(),
                    program: prog.clone(),
                    args: full_args,
                    envs: vec![],
                });
                Ok(())
            };

        push_contracts(&mut cmds, "contracts-lint", &["lint", "--format", "json"])?;
        if repo.join("contracts/boundaries.toml").is_file() {
            push_contracts(
                &mut cmds,
                "contracts-boundaries-validate",
                &["boundaries", "validate"],
            )?;
        }
        push_contracts(
            &mut cmds,
            "contracts-verify-scalar",
            &["verify", "--suite", "scalar", "--json"],
        )?;

        if proof_scope == ProofScope::Full {
            let repo_kind = match lang {
                ProjectLanguage::Cpp => "seastar",
                ProjectLanguage::Rust => "rust-driver",
            };
            push_contracts(
                &mut cmds,
                "contracts-exec-matrix",
                &["exec", "matrix", "--repo", repo_kind, "--eval-only", "--json"],
            )?;
            push_contracts(
                &mut cmds,
                "contracts-gate",
                &["gate", "--all-profiles", "--format", "json"],
            )?;
        }
    }

    Ok(cmds)
}

pub fn run<W1: Write, W2: Write>(
    args: &MeasureDownstreamArgs,
    out: &mut W1,
    err: &mut W2,
) -> Result<(), XtaskError> {
    if args.iterations == 0 {
        return Err(XtaskError::IntegrityOrTool(
            "--iterations must be >= 1".to_string(),
        ));
    }
    if let Some(ref output_path) = args.output {
        validate_output_file_path(output_path, "output path")?;
    }

    let repo = validate_existing_dir(&args.repo, "downstream repo")?;
    let lang = detect_language(&repo, args.lang)?;
    let revision = repo_git_revision(&repo);
    let cache_telemetry = match &args.cache_report {
        Some(p) => Some(parse_cache_telemetry(p)?),
        None => None,
    };

    let tmp_target = tempfile::tempdir().map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to create temporary build directory: {e}"))
    })?;
    let commands = build_measurement_commands(
        &repo,
        lang,
        tmp_target.path(),
        args.iterations,
        args.proof_scope,
        args.contracts_bin.as_deref(),
    )?;

    let mut phases = Vec::with_capacity(commands.len());
    let mut overall_peak_rss: u64 = 0;
    let mut all_passed = true;

    for MeasurementCommand {
        phase,
        program,
        args: cmd_args,
        envs,
    } in commands
    {
        let mut full_cmd = vec![program.clone()];
        full_cmd.extend(cmd_args.iter().cloned());

        if args.dry_run {
            phases.push(PhaseMeasurement {
                phase,
                command: full_cmd,
                wall_seconds: 0.0,
                elapsed_ms: 0,
                peak_rss_kib: 0,
                exit_code: None,
                status: "planned".to_string(),
            });
            continue;
        }

        let env_refs: Vec<(&str, &str)> = envs
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        let cap = run_command_measured(&program, &cmd_args, Some(&repo), &env_refs, None)?;
        overall_peak_rss = overall_peak_rss.max(cap.peak_rss_kib);
        let passed = cap.exit_code == 0;
        phases.push(PhaseMeasurement {
            phase,
            command: full_cmd,
            wall_seconds: (cap.elapsed_ms as f64) / 1000.0,
            elapsed_ms: cap.elapsed_ms,
            peak_rss_kib: cap.peak_rss_kib,
            exit_code: Some(cap.exit_code),
            status: if passed { "passed" } else { "failed" }.to_string(),
        });
        if !passed {
            all_passed = false;
            break;
        }
    }

    let status = if args.dry_run {
        "planned"
    } else if all_passed {
        "passed"
    } else {
        "failed"
    };

    let report = DownstreamReport {
        schema_version: 1,
        kind: "downstream-ci-measurements".to_string(),
        observed_at: Utc::now().to_rfc3339(),
        repo: repo.display().to_string(),
        repo_revision: revision,
        language: lang.to_string(),
        proof_scope: args.proof_scope,
        dry_run: args.dry_run,
        status: status.to_string(),
        phases,
        peak_rss_kib: overall_peak_rss,
        cache_telemetry,
        progress_discharged_by_safety: false,
        limits: vec![
            "wall-clock timing and RSS measurements depend on host load and do not establish formal proof verdicts"
                .to_string(),
        ],
    };

    if let Some(ref output_path) = args.output {
        atomic_write_json(output_path, &report).map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "failed to write downstream telemetry `{}`: {e}",
                output_path.display()
            ))
        })?;
    }

    let rendered = to_pretty_canonical_json_string(&report)
        .map_err(|e| XtaskError::IntegrityOrTool(format!("JSON serialization failed: {e}")))?;

    if all_passed {
        let _ = write!(out, "{rendered}");
        Ok(())
    } else {
        let _ = write!(err, "{rendered}");
        Err(XtaskError::CheckFailed(format!(
            "downstream CI measurement failed for `{}`",
            repo.display()
        )))
    }
}
