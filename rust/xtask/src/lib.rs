//! Native Rust `xtask` CI, toolchain, resource preflight, and downstream
//! telemetry automation replacing all legacy `scripts/*.py` helpers.
//!
//! Integrity invariants enforced fail-closed across every subcommand:
//! - Strict `contracts_schema::fs_safe` symlink and path-traversal rejection.
//! - Zero shell interpolation (`Command::new` with discrete argv only).
//! - Forbidden-flag guard rejecting `--allow-axioms` and `--allow-holes`.
//! - Deterministic exit codes: `0` pass, `1` check/gate failure,
//!   `2` config/integrity/tool error.

pub mod ci;
pub mod measure_downstream;
pub mod proof_resources;
pub mod publication;
pub mod toolchain;

use clap::{Parser, Subcommand};
use contracts_schema::{reject_symlink_ancestors, ExitCode};
use std::ffi::OsString;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;
use thiserror::Error;

/// Canonical xtask error taxonomy mapping cleanly to exit codes `1` and `2`.
#[derive(Debug, Error)]
pub enum XtaskError {
    /// A valid check ran to completion and failed a gate/threshold/policy (`exit 1`).
    #[error("{0}")]
    CheckFailed(String),

    /// A configuration, integrity, symlink, traversal, forbidden-flag, or tool error (`exit 2`).
    #[error("{0}")]
    IntegrityOrTool(String),
}

impl XtaskError {
    pub const fn exit_code(&self) -> ExitCode {
        match self {
            Self::CheckFailed(_) => ExitCode::GateFailed,
            Self::IntegrityOrTool(_) => ExitCode::ToolOrIntegrityError,
        }
    }
}

/// Top-level `xtask` CLI parser.
#[derive(Debug, Parser)]
#[command(
    name = "xtask",
    version,
    about = "Native Rust CI, toolchain, proof-resource, and downstream telemetry automation"
)]
pub struct Cli {
    #[command(subcommand)]
    pub command: Commands,
}

#[derive(Debug, Subcommand)]
pub enum Commands {
    /// Orchestrate host and pinned-container CI lanes (source, proof, rust, all)
    Ci(ci::CiArgs),

    /// Inspect Linux host or container CPU, memory, cgroup, kernel, and disk limits
    ProofResources(proof_resources::ProofResourcesArgs),

    /// Verify, inspect, or publish the locked toolchain image and lockfile
    Toolchain(toolchain::ToolchainArgs),

    /// Measure cold/warm downstream C++ or Rust CI wall time, peak RSS, and cache reuse
    MeasureDownstream(measure_downstream::MeasureDownstreamArgs),
}

/// Execute `xtask` with arbitrary `argv` and injectable stdout/stderr streams.
pub fn run_with_io<I, T, W1, W2>(args: I, out: &mut W1, err: &mut W2) -> ExitCode
where
    I: IntoIterator<Item = T>,
    T: Into<OsString> + Clone,
    W1: Write,
    W2: Write,
{
    let raw_args: Vec<OsString> = args.into_iter().map(Into::into).collect();
    let arg_strs: Vec<String> = raw_args
        .iter()
        .map(|s| s.to_string_lossy().into_owned())
        .collect();
    if let Err(e) = guard_no_forbidden_flags(&arg_strs) {
        let _ = writeln!(err, "xtask integrity error: {e}");
        return ExitCode::ToolOrIntegrityError;
    }

    let parsed = match Cli::try_parse_from(&raw_args) {
        Ok(cli) => cli,
        Err(clap_err) => {
            let is_help_or_version = matches!(
                clap_err.kind(),
                clap::error::ErrorKind::DisplayHelp | clap::error::ErrorKind::DisplayVersion
            );
            if is_help_or_version {
                let _ = write!(out, "{clap_err}");
                return ExitCode::Pass;
            }
            let _ = write!(err, "{clap_err}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let result = match parsed.command {
        Commands::Ci(cmd) => ci::run(&cmd, out, err),
        Commands::ProofResources(cmd) => proof_resources::run(&cmd, out, err),
        Commands::Toolchain(cmd) => toolchain::run(&cmd, out, err),
        Commands::MeasureDownstream(cmd) => measure_downstream::run(&cmd, out, err),
    };

    match result {
        Ok(()) => ExitCode::Pass,
        Err(e) => {
            let _ = writeln!(err, "xtask error: {e}");
            e.exit_code()
        }
    }
}

/// Execute `xtask` against process stdout/stderr.
pub fn run_cli<I, T>(args: I) -> ExitCode
where
    I: IntoIterator<Item = T>,
    T: Into<OsString> + Clone,
{
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    run_with_io(args, &mut stdout, &mut stderr)
}

/// Forbidden proof-weakening flags that MUST NEVER appear in any `xtask` CLI
/// invocation, subprocess argument vector, workflow file, or config.
pub const FORBIDDEN_FLAGS: &[&str] = &["--allow-axioms", "--allow-holes"];

/// Reject any argument vector containing `--allow-axioms` or `--allow-holes`
/// (exact flag, `=value` form, or embedded token) or NUL bytes.
pub fn guard_no_forbidden_flags(args: &[String]) -> Result<(), XtaskError> {
    for arg in args {
        if arg.contains('\0') {
            return Err(XtaskError::IntegrityOrTool(
                "subprocess argument must not contain NUL bytes".to_string(),
            ));
        }
        let lower = arg.to_ascii_lowercase();
        for forbidden in FORBIDDEN_FLAGS {
            if lower == *forbidden
                || lower.starts_with(&format!("{forbidden}="))
                || lower.contains(forbidden)
            {
                return Err(XtaskError::IntegrityOrTool(format!(
                    "forbidden verification-weakening flag `{forbidden}` is strictly prohibited"
                )));
            }
        }
    }
    Ok(())
}

/// Scan arbitrary file content (e.g. Dockerfile, workflow YAML, lockfile) for
/// forbidden verification-weakening flags.
pub fn scan_text_for_forbidden_flags(text: &str, source_label: &str) -> Result<(), XtaskError> {
    let lower = text.to_ascii_lowercase();
    for forbidden in FORBIDDEN_FLAGS {
        if lower.contains(forbidden) {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{source_label} contains forbidden verification-weakening flag `{forbidden}`"
            )));
        }
    }
    Ok(())
}

/// Validate that a directory path exists, is a real directory, and has no
/// symlink ancestors or `..` traversal components.
pub fn validate_existing_dir(path: &Path, label: &str) -> Result<PathBuf, XtaskError> {
    reject_symlink_ancestors(path, None)
        .map_err(|e| XtaskError::IntegrityOrTool(format!("invalid {label}: {e}")))?;
    let meta = fs::symlink_metadata(path).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "{label} `{}` is not accessible: {e}",
            path.display()
        ))
    })?;
    if meta.file_type().is_symlink() {
        return Err(XtaskError::IntegrityOrTool(format!(
            "{label} `{}` must not be a symlink",
            path.display()
        )));
    }
    if !meta.file_type().is_dir() {
        return Err(XtaskError::IntegrityOrTool(format!(
            "{label} `{}` is not a directory",
            path.display()
        )));
    }
    fs::canonicalize(path).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to resolve {label} `{}`: {e}",
            path.display()
        ))
    })
}

/// Validate a target output file path (which may not exist yet), rejecting
/// symlink ancestors, `..` traversal components, and symlink/directory targets.
pub fn validate_output_file_path(path: &Path, label: &str) -> Result<(), XtaskError> {
    reject_symlink_ancestors(path, None)
        .map_err(|e| XtaskError::IntegrityOrTool(format!("invalid {label}: {e}")))?;
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{label} `{}` must not be a symlink",
                path.display()
            )));
        }
        if meta.file_type().is_dir() {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{label} `{}` must not be a directory",
                path.display()
            )));
        }
    }
    Ok(())
}

/// Validate a target output directory path (which may not exist yet), rejecting
/// symlink ancestors, `..` traversal components, and non-directory targets.
pub fn validate_output_dir_path(path: &Path, label: &str) -> Result<(), XtaskError> {
    reject_symlink_ancestors(path, None)
        .map_err(|e| XtaskError::IntegrityOrTool(format!("invalid {label}: {e}")))?;
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{label} `{}` must not be a symlink",
                path.display()
            )));
        }
        if !meta.file_type().is_dir() {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{label} `{}` exists and is not a directory",
                path.display()
            )));
        }
    }
    Ok(())
}

/// Discover the repository root directory from an optional `--root` flag or CWD.
pub fn resolve_repo_root(explicit: Option<&Path>) -> Result<PathBuf, XtaskError> {
    if let Some(p) = explicit {
        return validate_existing_dir(p, "repository root");
    }
    let cwd = std::env::current_dir()
        .map_err(|e| XtaskError::IntegrityOrTool(format!("failed to determine CWD: {e}")))?;
    let mut cur = validate_existing_dir(&cwd, "current directory")?;
    loop {
        if cur.join("rust/Cargo.toml").is_file() && cur.join("environment/toolchain.lock.json").is_file() {
            return Ok(cur);
        }
        match cur.parent() {
            Some(parent) if parent != cur => cur = parent.to_path_buf(),
            _ => return validate_existing_dir(&cwd, "current directory"),
        }
    }
}

/// Captured subprocess execution outcome with wall-clock timing and peak RSS.
#[derive(Debug, Clone)]
pub struct CommandCapture {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub elapsed_ms: u64,
    pub peak_rss_kib: u64,
}

/// Execute an external binary directly (never via a shell) after verifying
/// `guard_no_forbidden_flags`, measuring wall-clock latency and (on Linux)
/// exact child peak RSS via `libc::wait4`.
pub fn run_command_measured(
    program: &str,
    args: &[String],
    cwd: Option<&Path>,
    envs: &[(&str, &str)],
    stdin_bytes: Option<&[u8]>,
) -> Result<CommandCapture, XtaskError> {
    if program.is_empty() || program.contains('\0') {
        return Err(XtaskError::IntegrityOrTool(
            "invalid empty or NUL-containing program name".to_string(),
        ));
    }
    guard_no_forbidden_flags(args)?;

    let mut cmd = Command::new(program);
    cmd.args(args)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if stdin_bytes.is_some() {
        cmd.stdin(Stdio::piped());
    } else {
        cmd.stdin(Stdio::null());
    }
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    for (k, v) in envs {
        cmd.env(k, v);
    }

    let started = Instant::now();
    let mut child = cmd.spawn().map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to spawn `{program}`: {e}"))
    })?;

    if let Some(bytes) = stdin_bytes {
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(bytes).map_err(|e| {
                XtaskError::IntegrityOrTool(format!("failed writing stdin to `{program}`: {e}"))
            })?;
        }
    }

    // Drain stdout and stderr concurrently to avoid pipe deadlocks on large outputs.
    let mut child_stdout = child.stdout.take();
    let mut child_stderr = child.stderr.take();
    let out_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut s) = child_stdout {
            let _ = io::Read::read_to_end(s, &mut buf);
        }
        buf
    });
    let err_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut s) = child_stderr {
            let _ = io::Read::read_to_end(s, &mut buf);
        }
        buf
    });

    let (exit_code, peak_rss_kib) = wait_child_with_rusage(&mut child, program)?;
    let elapsed_ms = started.elapsed().as_millis().min(u64::MAX as u128) as u64;

    let stdout_bytes = out_handle.join().unwrap_or_default();
    let stderr_bytes = err_handle.join().unwrap_or_default();

    Ok(CommandCapture {
        exit_code,
        stdout: String::from_utf8_lossy(&stdout_bytes).into_owned(),
        stderr: String::from_utf8_lossy(&stderr_bytes).into_owned(),
        elapsed_ms,
        peak_rss_kib,
    })
}

#[cfg(target_os = "linux")]
fn wait_child_with_rusage(
    child: &mut std::process::Child,
    program: &str,
) -> Result<(i32, u64), XtaskError> {
    let pid = child.id() as libc::pid_t;
    let mut status: libc::c_int = 0;
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    loop {
        let rc = unsafe { libc::wait4(pid, &mut status, 0, &mut usage) };
        if rc == pid {
            break;
        }
        let err = io::Error::last_os_error();
        if err.kind() == io::ErrorKind::Interrupted {
            continue;
        }
        return Err(XtaskError::IntegrityOrTool(format!(
            "wait4 failed for `{program}` (pid {pid}): {err}"
        )));
    }
    let exit_code = if libc::WIFEXITED(status) {
        libc::WEXITSTATUS(status)
    } else if libc::WIFSIGNALED(status) {
        128 + libc::WTERMSIG(status)
    } else {
        2
    };
    let peak_rss_kib = if usage.ru_maxrss > 0 {
        usage.ru_maxrss as u64
    } else {
        0
    };
    Ok((exit_code, peak_rss_kib))
}

#[cfg(not(target_os = "linux"))]
fn wait_child_with_rusage(
    child: &mut std::process::Child,
    program: &str,
) -> Result<(i32, u64), XtaskError> {
    let status = child.wait().map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed waiting for `{program}`: {e}"))
    })?;
    Ok((status.code().unwrap_or(2), 0))
}

/// Detect whether the current process is executing inside a container.
pub fn detect_in_container() -> bool {
    if std::env::var("CPP_CONTRACTS_IN_CONTAINER")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false)
    {
        return true;
    }
    Path::new("/.dockerenv").exists() || Path::new("/run/.containerenv").exists()
}

/// Find the first available executable on `PATH`.
pub fn find_on_path(binary: &str) -> Option<PathBuf> {
    if binary.contains('/') {
        let p = PathBuf::from(binary);
        return p.is_file().then_some(p);
    }
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(binary);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}
