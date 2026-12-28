//! Native Rust CI orchestration (`xtask ci source|proof|rust|all`) replacing
//! `scripts/ci.py` and `scripts/run_proof_ci.py`.

use chrono::Utc;
use clap::{Args, ValueEnum};
use contracts_schema::{atomic_write_json, to_pretty_canonical_json_string};
use serde::{Deserialize, Serialize};
use std::io::Write;
use std::path::{Path, PathBuf};

use crate::toolchain::{load_and_validate_lock, validate_immutable_image_ref};
use crate::{
    detect_in_container, find_on_path, guard_no_forbidden_flags, resolve_repo_root,
    run_command_measured, validate_output_dir_path, XtaskError,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CiLane {
    Source,
    Proof,
    Rust,
    All,
}

impl CiLane {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Proof => "proof",
            Self::Rust => "rust",
            Self::All => "all",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProofSelection {
    Bounded,
    CliPositive,
    ClosedCalls,
    CliViolation,
    SourceFreshness,
    Codegen,
    ToolFreshness,
    PreservationExceptional,
}

impl ProofSelection {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Bounded => "bounded",
            Self::CliPositive => "cli-positive",
            Self::ClosedCalls => "closed-calls",
            Self::CliViolation => "cli-violation",
            Self::SourceFreshness => "source-freshness",
            Self::Codegen => "codegen",
            Self::ToolFreshness => "tool-freshness",
            Self::PreservationExceptional => "preservation-exceptional",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum RuntimeChoice {
    Auto,
    Docker,
    Podman,
}

#[derive(Debug, Args)]
pub struct CiArgs {
    /// CI lane to execute (`source`, `proof`, `rust`, or `all`)
    #[arg(value_enum)]
    pub lane: CiLane,

    /// Repository root directory (auto-discovered if omitted)
    #[arg(long)]
    pub root: Option<PathBuf>,

    /// Output directory for deterministic JSON CI reports (defaults to build/ci/<lane>)
    #[arg(long)]
    pub output: Option<PathBuf>,

    /// Proof shard selection when lane is `proof` or `all`
    #[arg(long, value_enum, default_value_t = ProofSelection::Bounded)]
    pub proof_selection: ProofSelection,

    /// Immutable pinned container image (`...@sha256:<64-hex>`) for container-backed proof execution
    #[arg(long)]
    pub image: Option<String>,

    /// Container runtime (`auto`, `docker`, or `podman`)
    #[arg(long, value_enum, default_value_t = RuntimeChoice::Auto)]
    pub container_runtime: RuntimeChoice,

    /// Require real AnTT/Clang proof tools (`ANTT_REQUIRE_REAL_TOOLS=1`)
    #[arg(long)]
    pub require_real_tools: bool,

    /// Pass `--offline` to Cargo invocations
    #[arg(long)]
    pub offline: bool,

    /// Emit deterministic execution plan and JSON report without executing commands
    #[arg(long)]
    pub dry_run: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlannedStep {
    pub name: String,
    pub program: String,
    pub args: Vec<String>,
    pub envs: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StepOutcome {
    pub name: String,
    pub command: Vec<String>,
    pub status: String,
    pub exit_code: Option<i32>,
    pub elapsed_ms: u64,
    pub peak_rss_kib: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error_snippet: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CiReport {
    pub schema_version: u32,
    pub kind: String,
    pub observed_at: String,
    pub lane: CiLane,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proof_selection: Option<ProofSelection>,
    pub dry_run: bool,
    pub status: String,
    pub source_revision: Option<String>,
    pub source_dirty: Option<bool>,
    pub toolchain_lock_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub image: Option<String>,
    pub steps: Vec<StepOutcome>,
    pub progress_discharged_by_safety: bool,
    pub limits: Vec<String>,
}

fn cargo_step(
    name: &str,
    subargs: &[&str],
    offline: bool,
    envs: &[(&str, &str)],
) -> Result<PlannedStep, XtaskError> {
    let mut args: Vec<String> = subargs.iter().map(|s| (*s).to_string()).collect();
    if offline && !args.iter().any(|a| a == "--offline") {
        // Insert --offline before `--` separator if present.
        if let Some(pos) = args.iter().position(|a| a == "--") {
            args.insert(pos, "--offline".to_string());
        } else {
            args.push("--offline".to_string());
        }
    }
    guard_no_forbidden_flags(&args)?;
    Ok(PlannedStep {
        name: name.to_string(),
        program: "cargo".to_string(),
        args,
        envs: envs
            .iter()
            .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
            .collect(),
    })
}

/// Container `PATH` preserving `/opt/rattle/rattle/build` and
/// `/opt/rattle/rattle/build/cargo/release` alongside host Cargo binaries.
pub const CONTAINER_PATH_WITH_HOST_CARGO: &str =
    "/host-cargo/bin:/opt/rattle/rattle/build:/opt/rattle/rattle/build/cargo/release:/usr/local/bin:/usr/bin:/bin";

/// Container `PATH` when using the image's embedded Rust toolchain.
pub const CONTAINER_PATH_DEFAULT: &str =
    "/opt/rust/cargo/bin:/opt/rattle/rattle/build:/opt/rattle/rattle/build/cargo/release:/usr/local/bin:/usr/bin:/bin";

/// Isolated Cargo target directory inside proof containers so host and
/// container build artifacts never collide.
pub const CONTAINER_CARGO_TARGET_DIR: &str = "/workspace/rust/target-container";

fn wrap_in_container(
    runtime: &str,
    image: &str,
    repo_root: &Path,
    step: &PlannedStep,
) -> Result<PlannedStep, XtaskError> {
    validate_immutable_image_ref(image)?;
    if repo_root == Path::new("/") {
        return Err(XtaskError::IntegrityOrTool(
            "refusing to bind-mount filesystem root `/` into proof container".to_string(),
        ));
    }
    let root_str = repo_root.to_string_lossy();
    if root_str.contains(':') || root_str.contains('\0') {
        return Err(XtaskError::IntegrityOrTool(format!(
            "repository root `{}` contains forbidden container bind-mount characters",
            repo_root.display()
        )));
    }

    let mut args = vec![
        "run".to_string(),
        "--rm".to_string(),
        "--network".to_string(),
        "none".to_string(),
        "--cap-drop".to_string(),
        "ALL".to_string(),
        "--security-opt".to_string(),
        "no-new-privileges".to_string(),
    ];
    if runtime == "podman" {
        args.push("--userns=keep-id".to_string());
    } else if runtime == "docker" {
        #[cfg(unix)]
        {
            let uid = unsafe { libc::geteuid() };
            let gid = unsafe { libc::getegid() };
            args.push("--user".to_string());
            args.push(format!("{uid}:{gid}"));
        }
    }
    args.extend([
        "-v".to_string(),
        format!("{root_str}:/workspace:rw"),
        "-w".to_string(),
        "/workspace".to_string(),
        "-e".to_string(),
        "HOME=/tmp".to_string(),
        "-e".to_string(),
        "CPP_CONTRACTS_IN_CONTAINER=1".to_string(),
        "-e".to_string(),
        "LIBCLANG_LIBRARY=/usr/local/lib64/libclang.so".to_string(),
    ]);
    // Mount host Cargo/Rustup caches read-only so `--network none` container
    // invocations reuse pre-fetched workspace crates and toolchains cleanly,
    // while isolating CARGO_TARGET_DIR and preserving Rattle's PATH entries.
    let mut mounted_host_cargo = false;
    if step.program == "cargo" {
        args.push("-e".to_string());
        args.push(format!("CARGO_TARGET_DIR={CONTAINER_CARGO_TARGET_DIR}"));
        let home_dir = std::env::var_os("HOME").map(PathBuf::from);
        let cargo_home = std::env::var_os("CARGO_HOME")
            .map(PathBuf::from)
            .or_else(|| home_dir.as_ref().map(|h| h.join(".cargo")));
        let rustup_home = std::env::var_os("RUSTUP_HOME")
            .map(PathBuf::from)
            .or_else(|| home_dir.as_ref().map(|h| h.join(".rustup")));
        if let Some(ch) = cargo_home.filter(|p| p.is_dir()) {
            let ch_str = ch.to_string_lossy();
            if !ch_str.contains(':') && !ch_str.contains('\0') {
                args.push("-v".to_string());
                args.push(format!("{ch_str}:/host-cargo:ro"));
                args.push("-e".to_string());
                args.push("CARGO_HOME=/host-cargo".to_string());
                args.push("-e".to_string());
                args.push("CARGO_NET_OFFLINE=true".to_string());
                mounted_host_cargo = true;
            }
        }
        if let Some(rh) = rustup_home.filter(|p| p.is_dir()) {
            let rh_str = rh.to_string_lossy();
            if !rh_str.contains(':') && !rh_str.contains('\0') {
                args.push("-v".to_string());
                args.push(format!("{rh_str}:/host-rustup:ro"));
                args.push("-e".to_string());
                args.push("RUSTUP_HOME=/host-rustup".to_string());
            }
        }
    }
    args.push("-e".to_string());
    args.push(format!(
        "PATH={}",
        if mounted_host_cargo {
            CONTAINER_PATH_WITH_HOST_CARGO
        } else {
            CONTAINER_PATH_DEFAULT
        }
    ));
    for (k, v) in &step.envs {
        args.push("-e".to_string());
        args.push(format!("{k}={v}"));
    }
    args.push(image.to_string());
    args.push(step.program.clone());
    args.extend(step.args.iter().cloned());
    guard_no_forbidden_flags(&args)?;

    Ok(PlannedStep {
        name: step.name.clone(),
        program: runtime.to_string(),
        args,
        envs: Vec::new(),
    })
}

/// Build the exact deterministic step list for a given CI lane.
pub fn build_ci_plan(
    lane: CiLane,
    selection: ProofSelection,
    repo_root: &Path,
    image: Option<&str>,
    runtime_choice: RuntimeChoice,
    require_real_tools: bool,
    offline: bool,
) -> Result<Vec<PlannedStep>, XtaskError> {
    let mut steps = Vec::new();

    if matches!(lane, CiLane::Source | CiLane::All) {
        steps.push(cargo_step(
            "source-clippy",
            &[
                "clippy",
                "--manifest-path",
                "rust/Cargo.toml",
                "--workspace",
                "--all-targets",
                "--locked",
                "--",
                "-D",
                "warnings",
            ],
            offline,
            &[],
        )?);
        steps.push(cargo_step(
            "source-workspace-tests",
            &[
                "test",
                "--manifest-path",
                "rust/Cargo.toml",
                "--workspace",
                "--locked",
            ],
            offline,
            &[],
        )?);
        steps.push(cargo_step(
            "source-exec-matrix-eval",
            &[
                "run",
                "--manifest-path",
                "rust/Cargo.toml",
                "-p",
                "contracts-cli",
                "--locked",
                "--",
                "exec",
                "matrix",
                "--eval-only",
                "--json",
            ],
            offline,
            &[],
        )?);
        if repo_root.join("contracts/boundaries.toml").is_file() {
            steps.push(cargo_step(
                "source-boundaries-validate",
                &[
                    "run",
                    "--manifest-path",
                    "rust/Cargo.toml",
                    "-p",
                    "contracts-cli",
                    "--locked",
                    "--",
                    "boundaries",
                    "validate",
                ],
                offline,
                &[],
            )?);
        }
    }

    if matches!(lane, CiLane::Rust | CiLane::All) {
        steps.push(cargo_step(
            "rust-macros-test",
            &[
                "test",
                "--manifest-path",
                "rust/contracts-macros/Cargo.toml",
                "--locked",
            ],
            offline,
            &[],
        )?);
        steps.push(cargo_step(
            "rust-cargo-contracts-build",
            &[
                "build",
                "--manifest-path",
                "rust/cargo-contracts/Cargo.toml",
                "--locked",
            ],
            offline,
            &[],
        )?);
        steps.push(cargo_step(
            "rust-scylla-fmt",
            &[
                "fmt",
                "--manifest-path",
                "rust/Cargo.toml",
                "-p",
                "contracts-scylla",
                "--check",
            ],
            false,
            &[],
        )?);
        if lane == CiLane::Rust {
            steps.push(cargo_step(
                "rust-workspace-clippy",
                &[
                    "clippy",
                    "--manifest-path",
                    "rust/Cargo.toml",
                    "--workspace",
                    "--all-targets",
                    "--locked",
                    "--",
                    "-D",
                    "warnings",
                ],
                offline,
                &[],
            )?);
            steps.push(cargo_step(
                "rust-workspace-tests",
                &[
                    "test",
                    "--manifest-path",
                    "rust/Cargo.toml",
                    "--workspace",
                    "--locked",
                ],
                offline,
                &[],
            )?);
        }
        if repo_root.join("examples/downstream-rust/Cargo.toml").is_file() {
            steps.push(cargo_step(
                "rust-downstream-example",
                &[
                    "test",
                    "--manifest-path",
                    "examples/downstream-rust/Cargo.toml",
                ],
                offline,
                &[],
            )?);
        }
    }

    if matches!(lane, CiLane::Proof | CiLane::All) {
        let env_pairs: Vec<(&str, &str)> = if require_real_tools {
            vec![("ANTT_REQUIRE_REAL_TOOLS", "1")]
        } else {
            vec![]
        };

        let mut proof_steps = Vec::new();
        match selection {
            ProofSelection::CliPositive => {
                proof_steps.push(cargo_step(
                    "proof-cli-positive-crates",
                    &[
                        "test",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "--locked",
                        "-p",
                        "contracts-verify",
                        "-p",
                        "contracts-cli",
                    ],
                    offline,
                    &env_pairs,
                )?);
                proof_steps.push(cargo_step(
                    "proof-cli-verify",
                    &[
                        "run",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "-p",
                        "contracts-cli",
                        "--locked",
                        "--",
                        "--container",
                        "never",
                        "verify",
                        "--suite",
                        "all",
                        "--json",
                    ],
                    offline,
                    &env_pairs,
                )?);
            }
            ProofSelection::ClosedCalls => {
                proof_steps.push(cargo_step(
                    "proof-closed-calls-antt-verify",
                    &[
                        "test",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "--locked",
                        "-p",
                        "contracts-antt",
                        "-p",
                        "contracts-verify",
                    ],
                    offline,
                    &env_pairs,
                )?);
            }
            ProofSelection::CliViolation => {
                proof_steps.push(cargo_step(
                    "proof-cli-violation-mutate",
                    &[
                        "run",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "-p",
                        "contracts-cli",
                        "--locked",
                        "--",
                        "--container",
                        "never",
                        "mutate",
                        "--suite",
                        "all",
                        "--json",
                    ],
                    offline,
                    &env_pairs,
                )?);
                proof_steps.push(cargo_step(
                    "proof-cli-violation-exec",
                    &[
                        "test",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "--locked",
                        "-p",
                        "contracts-exec",
                    ],
                    offline,
                    &env_pairs,
                )?);
            }
            ProofSelection::SourceFreshness => {
                proof_steps.push(cargo_step(
                    "proof-source-freshness",
                    &[
                        "test",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "--locked",
                        "-p",
                        "contracts-frontend-cpp",
                        "-p",
                        "contracts-incremental",
                        "-p",
                        "contracts-gate",
                    ],
                    offline,
                    &env_pairs,
                )?);
            }
            ProofSelection::Codegen => {
                proof_steps.push(cargo_step(
                    "proof-codegen-exec-tests",
                    &[
                        "test",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "--locked",
                        "-p",
                        "contracts-exec",
                    ],
                    offline,
                    &env_pairs,
                )?);
                proof_steps.push(cargo_step(
                    "proof-codegen-exec-ir",
                    &[
                        "run",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "-p",
                        "contracts-cli",
                        "--locked",
                        "--",
                        "--container",
                        "never",
                        "exec",
                        "ir",
                        "--json",
                    ],
                    offline,
                    &env_pairs,
                )?);
                proof_steps.push(cargo_step(
                    "proof-codegen-exec-x86",
                    &[
                        "run",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "-p",
                        "contracts-cli",
                        "--locked",
                        "--",
                        "--container",
                        "never",
                        "exec",
                        "x86",
                        "--json",
                    ],
                    offline,
                    &env_pairs,
                )?);
                proof_steps.push(cargo_step(
                    "proof-codegen-exec-conc",
                    &[
                        "run",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "-p",
                        "contracts-cli",
                        "--locked",
                        "--",
                        "--container",
                        "never",
                        "exec",
                        "conc",
                        "--json",
                    ],
                    offline,
                    &env_pairs,
                )?);
                proof_steps.push(cargo_step(
                    "proof-codegen-exec-matrix",
                    &[
                        "run",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "-p",
                        "contracts-cli",
                        "--locked",
                        "--",
                        "--container",
                        "never",
                        "exec",
                        "matrix",
                        "--json",
                    ],
                    offline,
                    &env_pairs,
                )?);
            }
            ProofSelection::ToolFreshness => {
                proof_steps.push(cargo_step(
                    "proof-tool-freshness",
                    &[
                        "test",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "--locked",
                        "-p",
                        "contracts-antt",
                        "-p",
                        "contracts-verify",
                        "-p",
                        "contracts-exec",
                    ],
                    offline,
                    &env_pairs,
                )?);
            }
            ProofSelection::PreservationExceptional => {
                proof_steps.push(cargo_step(
                    "proof-preservation-exceptional",
                    &[
                        "test",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "--locked",
                        "-p",
                        "contracts-verify",
                        "-p",
                        "contracts-antt",
                    ],
                    offline,
                    &env_pairs,
                )?);
            }
            ProofSelection::Bounded => {
                proof_steps.push(cargo_step(
                    "proof-bounded-crates",
                    &[
                        "test",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "--locked",
                        "-p",
                        "contracts-frontend-cpp",
                        "-p",
                        "contracts-antt",
                        "-p",
                        "contracts-verify",
                        "-p",
                        "contracts-exec",
                    ],
                    offline,
                    &env_pairs,
                )?);
                proof_steps.push(cargo_step(
                    "proof-bounded-verify",
                    &[
                        "run",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "-p",
                        "contracts-cli",
                        "--locked",
                        "--",
                        "--container",
                        "never",
                        "verify",
                        "--suite",
                        "all",
                        "--json",
                    ],
                    offline,
                    &env_pairs,
                )?);
                proof_steps.push(cargo_step(
                    "proof-bounded-mutate",
                    &[
                        "run",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "-p",
                        "contracts-cli",
                        "--locked",
                        "--",
                        "--container",
                        "never",
                        "mutate",
                        "--suite",
                        "all",
                        "--json",
                    ],
                    offline,
                    &env_pairs,
                )?);
                proof_steps.push(cargo_step(
                    "proof-bounded-exec-matrix",
                    &[
                        "run",
                        "--manifest-path",
                        "rust/Cargo.toml",
                        "-p",
                        "contracts-cli",
                        "--locked",
                        "--",
                        "--container",
                        "never",
                        "exec",
                        "matrix",
                        "--json",
                    ],
                    offline,
                    &env_pairs,
                )?);
            }
        }

        if let Some(img) = image {
            validate_immutable_image_ref(img)?;
            if !detect_in_container() {
                let runtime = match runtime_choice {
                    RuntimeChoice::Docker => "docker",
                    RuntimeChoice::Podman => "podman",
                    RuntimeChoice::Auto => {
                        if find_on_path("docker").is_some() {
                            "docker"
                        } else if find_on_path("podman").is_some() {
                            "podman"
                        } else {
                            "docker"
                        }
                    }
                };
                for ps in proof_steps {
                    steps.push(wrap_in_container(runtime, img, repo_root, &ps)?);
                }
            } else {
                steps.extend(proof_steps);
            }
        } else {
            steps.extend(proof_steps);
        }
    }

    Ok(steps)
}

fn git_head_and_dirty(root: &Path) -> (Option<String>, Option<bool>) {
    let rev = run_command_measured(
        "git",
        &[
            "--no-optional-locks".to_string(),
            "-C".to_string(),
            root.display().to_string(),
            "rev-parse".to_string(),
            "HEAD".to_string(),
        ],
        None,
        &[],
        None,
    )
    .ok()
    .filter(|c| c.exit_code == 0)
    .map(|c| c.stdout.trim().to_string());

    let dirty = run_command_measured(
        "git",
        &[
            "--no-optional-locks".to_string(),
            "-C".to_string(),
            root.display().to_string(),
            "status".to_string(),
            "--porcelain".to_string(),
        ],
        None,
        &[],
        None,
    )
    .ok()
    .filter(|c| c.exit_code == 0)
    .map(|c| !c.stdout.trim().is_empty());

    (rev, dirty)
}

/// Permanent zero-Python repository guard: rejects any tracked `.py` file
/// under the repository root and any live `python3` / `PYTHONPATH` /
/// `PYTHONDONTWRITEBYTECODE` invocation in `environment/` or `.github/`.
pub fn check_zero_python_repository(repo_root: &Path) -> Result<(), XtaskError> {
    let tracked = run_command_measured(
        "git",
        &[
            "--no-optional-locks".to_string(),
            "-C".to_string(),
            repo_root.display().to_string(),
            "ls-files".to_string(),
            "*.py".to_string(),
        ],
        None,
        &[],
        None,
    )?;
    if tracked.exit_code == 0 {
        let py_files: Vec<&str> = tracked
            .stdout
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .collect();
        if !py_files.is_empty() {
            return Err(XtaskError::CheckFailed(format!(
                "zero-Python guard failed: tracked Python files found: {}",
                py_files.join(", ")
            )));
        }
    }

    for subdir in ["environment/publication", ".github/workflows"] {
        let dir = repo_root.join(subdir);
        if !dir.is_dir() {
            continue;
        }
        let entries = std::fs::read_dir(&dir).map_err(|e| {
            XtaskError::IntegrityOrTool(format!("failed to read `{}`: {e}", dir.display()))
        })?;
        for entry in entries {
            let path = entry
                .map_err(|e| XtaskError::IntegrityOrTool(e.to_string()))?
                .path();
            if !path.is_file() {
                continue;
            }
            let text = std::fs::read_to_string(&path).map_err(|e| {
                XtaskError::IntegrityOrTool(format!("failed to read `{}`: {e}", path.display()))
            })?;
            for needle in ["python3", "PYTHONPATH", "PYTHONDONTWRITEBYTECODE", "publish_toolchain.py"] {
                if text.contains(needle) {
                    return Err(XtaskError::CheckFailed(format!(
                        "zero-Python guard failed: `{}` contains forbidden reference `{needle}`",
                        path.display()
                    )));
                }
            }
        }
    }

    Ok(())
}

pub fn run<W1: Write, W2: Write>(
    args: &CiArgs,
    out: &mut W1,
    err: &mut W2,
) -> Result<(), XtaskError> {
    let root = resolve_repo_root(args.root.as_deref())?;
    if !args.dry_run {
        check_zero_python_repository(&root)?;
    }
    let output_dir = args
        .output
        .clone()
        .unwrap_or_else(|| root.join("build/ci").join(args.lane.as_str()));
    validate_output_dir_path(&output_dir, "output directory")?;

    let lock_path = root.join("environment/toolchain.lock.json");
    let (_lock, lock_sha256, _raw) = load_and_validate_lock(&lock_path)?;

    if let Some(ref img) = args.image {
        validate_immutable_image_ref(img)?;
    }

    let plan = build_ci_plan(
        args.lane,
        args.proof_selection,
        &root,
        args.image.as_deref(),
        args.container_runtime,
        args.require_real_tools,
        args.offline,
    )?;

    let (source_revision, source_dirty) = git_head_and_dirty(&root);
    let mut outcomes = Vec::with_capacity(plan.len());
    let mut all_passed = true;

    for step in &plan {
        let mut full_cmd = vec![step.program.clone()];
        full_cmd.extend(step.args.iter().cloned());

        if args.dry_run {
            outcomes.push(StepOutcome {
                name: step.name.clone(),
                command: full_cmd,
                status: "planned".to_string(),
                exit_code: None,
                elapsed_ms: 0,
                peak_rss_kib: 0,
                error_snippet: None,
            });
            continue;
        }

        let env_refs: Vec<(&str, &str)> = step
            .envs
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        let cap = run_command_measured(&step.program, &step.args, Some(&root), &env_refs, None)?;
        let passed = cap.exit_code == 0;
        let error_snippet = if passed {
            None
        } else {
            let combined = if !cap.stderr.trim().is_empty() {
                cap.stderr.trim()
            } else {
                cap.stdout.trim()
            };
            Some(combined.chars().take(400).collect())
        };
        outcomes.push(StepOutcome {
            name: step.name.clone(),
            command: full_cmd,
            status: if passed { "passed" } else { "failed" }.to_string(),
            exit_code: Some(cap.exit_code),
            elapsed_ms: cap.elapsed_ms,
            peak_rss_kib: cap.peak_rss_kib,
            error_snippet,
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

    let report = CiReport {
        schema_version: 1,
        kind: "xtask-ci-report".to_string(),
        observed_at: Utc::now().to_rfc3339(),
        lane: args.lane,
        proof_selection: if matches!(args.lane, CiLane::Proof | CiLane::All) {
            Some(args.proof_selection)
        } else {
            None
        },
        dry_run: args.dry_run,
        status: status.to_string(),
        source_revision,
        source_dirty,
        toolchain_lock_sha256: lock_sha256,
        image: args.image.clone(),
        steps: outcomes,
        progress_discharged_by_safety: false,
        limits: vec![
            "CI test execution is not itself a whole-project source or executable proof verdict"
                .to_string(),
            "safety verdicts do not discharge conditional progress obligations".to_string(),
        ],
    };

    let report_path = output_dir.join("ci-report.json");
    atomic_write_json(&report_path, &report).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to write CI report `{}`: {e}",
            report_path.display()
        ))
    })?;

    let rendered = to_pretty_canonical_json_string(&report)
        .map_err(|e| XtaskError::IntegrityOrTool(format!("JSON serialization failed: {e}")))?;

    if all_passed {
        let _ = write!(out, "{rendered}");
        Ok(())
    } else {
        let _ = write!(err, "{rendered}");
        Err(XtaskError::CheckFailed(format!(
            "CI lane `{}` failed; see `{}`",
            args.lane.as_str(),
            report_path.display()
        )))
    }
}
