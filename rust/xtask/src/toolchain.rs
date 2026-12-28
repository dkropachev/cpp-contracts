//! Native Rust accepted-toolchain lockfile, container image verification, and
//! publication automation replacing `scripts/check_toolchain_image.py`,
//! `scripts/publish_toolchain.py`, and `scripts/environment.py`.

use chrono::Utc;
use clap::{ArgGroup, Args, Subcommand};
use contracts_schema::{
    atomic_write_json, is_safe_container_image, read_regular_bytes, read_regular_to_string,
    sha256_bytes, sha256_file, to_pretty_canonical_json_string,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use crate::{
    find_on_path, resolve_repo_root, run_command_measured, scan_text_for_forbidden_flags,
    validate_existing_dir, validate_output_file_path, XtaskError,
};

pub const DEFAULT_DESTINATION: &str = "ghcr.io/dkropachev/cpp-contracts-toolchain";
pub const ACCEPTED_MANIFEST_DIGEST: &str =
    "sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e";
pub const ACCEPTED_CONFIG_ID: &str =
    "sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d";
pub const ACCEPTED_LOCK_SHA256: &str =
    "3dc01e39609ed624352dac6c73b427b646636acd61dcd4ef2fc2196e701ea2e9";
pub const INSTALLED_LOCK_PATH: &str = "/opt/cpp-contracts/toolchain.lock.json";
pub const INSTALLED_RATTLE_ROOT: &str = "/opt/rattle";

#[derive(Debug, Args)]
pub struct ToolchainArgs {
    #[command(subcommand)]
    pub command: ToolchainCommand,
}

#[derive(Debug, Subcommand)]
pub enum ToolchainCommand {
    /// Verify lockfile integrity, immutable @sha256 image digest, tool versions, and zero forbidden flags
    Check(ToolchainCheckArgs),

    /// Build, verify, and optionally publish the accepted toolchain image and lockfile receipt
    Publish(ToolchainPublishArgs),

    /// Compute and print deterministic lockfile and Dockerfile build identity
    Identity(ToolchainIdentityArgs),

    /// Run inside the isolated publication container to supervise the ephemeral Actions runner
    PublishWorker,

    /// Run inside the isolated publication container as the Actions job-start guard hook
    PublishGuard {
        /// Optional path to expected publication state JSON (defaults to /tmp/publication-expected.json)
        #[arg(long)]
        state: Option<PathBuf>,
    },

    /// Emit publication transport container UID and binary SHA-256 self-test receipt
    PublishSelftest,
}

#[derive(Debug, Args)]
pub struct ToolchainCheckArgs {
    /// Path to environment/toolchain.lock.json
    #[arg(long)]
    pub lock: Option<PathBuf>,

    /// Pinned immutable image reference (<registry>/<repo>@sha256:<64-hex>)
    #[arg(long)]
    pub image: Option<String>,

    /// Verified manifest digest (sha256:<64-hex>) resolved against the default GHCR repository
    #[arg(long)]
    pub manifest_digest: Option<String>,

    /// Expected container image config ID (sha256:<64-hex>)
    #[arg(long)]
    pub expected_config: Option<String>,

    /// Optional reviewed 40-hex commit SHA to bind into the receipt
    #[arg(long)]
    pub revision: Option<String>,

    /// Require exact match against the reviewed accepted toolchain publication digests
    #[arg(long)]
    pub strict_accepted: bool,

    /// Pull/inspect the pinned image and probe tool versions inside a hardened network-isolated container
    #[arg(long, conflicts_with = "probe_local")]
    pub probe_container: bool,

    /// Probe the current local/in-container toolchain binaries and installed lockfile directly
    #[arg(long, conflicts_with = "probe_container")]
    pub probe_local: bool,

    /// Optional directory of workflow/config files to scan for forbidden flags (--allow-axioms / --allow-holes)
    #[arg(long)]
    pub check_workflows: Option<PathBuf>,

    /// Optional output path for canonical JSON verification receipt
    #[arg(long)]
    pub output: Option<PathBuf>,
}

#[derive(Debug, Args)]
#[command(group(
    ArgGroup::new("publish_mode")
        .required(true)
        .args(["dry_run", "push"])
))]
pub struct ToolchainPublishArgs {
    /// Validate inputs and emit exact deterministic build/publish plan without pushing
    #[arg(long)]
    pub dry_run: bool,

    /// Execute image build/push and verify the immutable @sha256 manifest digest
    #[arg(long)]
    pub push: bool,

    /// Path to environment/toolchain.lock.json
    #[arg(long)]
    pub lock: Option<PathBuf>,

    /// Path to environment/Dockerfile
    #[arg(long)]
    pub dockerfile: Option<PathBuf>,

    /// Destination OCI repository (defaults to ghcr.io/dkropachev/cpp-contracts-toolchain)
    #[arg(long, default_value = DEFAULT_DESTINATION)]
    pub destination: String,

    /// Registry username for authenticated --push login (password always read from PACKAGE_TOKEN env var)
    #[arg(long, default_value = "dkropachev")]
    pub username: String,

    /// Optional reviewed 40-hex commit SHA
    #[arg(long)]
    pub revision: Option<String>,

    /// Optional pre-exported docker-archive tar path to publish with skopeo
    #[arg(long)]
    pub archive: Option<PathBuf>,

    /// Optional lockfile path to update atomically with verified publication metadata on --push
    #[arg(long)]
    pub update_lock: Option<PathBuf>,

    /// Optional output path for canonical JSON publication receipt
    #[arg(long)]
    pub output: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub struct ToolchainIdentityArgs {
    /// Path to environment/toolchain.lock.json
    #[arg(long)]
    pub lock: Option<PathBuf>,

    /// Path to environment/Dockerfile
    #[arg(long)]
    pub dockerfile: Option<PathBuf>,
}

/// Strict schema for `environment/toolchain.lock.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ToolchainLock {
    pub schema_version: u32,
    pub platform: String,
    pub base_image: String,
    pub clang_version: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub python_version: Option<String>,
    pub rattle: GitPin,
    pub antt: AnttPin,
    pub rust_toolchain: String,
    pub rustup: DownloadPin,
    pub bazel: BazelPin,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GitPin {
    pub repository: String,
    pub revision: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnttPin {
    pub repository: String,
    pub revision: String,
    pub subdirectory: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DownloadPin {
    pub url: String,
    pub sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BazelPin {
    pub version: String,
    pub url: String,
    pub sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolVersionCheck {
    pub tool: String,
    pub command: Vec<String>,
    pub exit_code: i32,
    pub expected_exit_code: i32,
    pub expected_marker: String,
    pub matched: bool,
    pub observed_snippet: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LocalProbeReport {
    pub status: String,
    pub installed_lock_sha256: String,
    pub lock_matches: bool,
    pub rattle_revision: Option<String>,
    pub tool_checks: Vec<ToolVersionCheck>,
    pub cxx23_syntax_passed: bool,
    pub failures: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolchainCheckReport {
    pub schema_version: u32,
    pub kind: String,
    pub observed_at: String,
    pub status: String,
    pub lock_path: String,
    pub lock_sha256: String,
    pub platform: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub image: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expected_config: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub observed_config: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub revision: Option<String>,
    pub strict_accepted: bool,
    pub forbidden_flags_checked: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub workflows_scanned: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub probe: Option<LocalProbeReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
    pub failures: Vec<String>,
    pub limits: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolchainPublishReport {
    pub schema_version: u32,
    pub kind: String,
    pub observed_at: String,
    pub mode: String,
    pub status: String,
    pub lock_path: String,
    pub lock_sha256: String,
    pub dockerfile_path: String,
    pub dockerfile_sha256: String,
    pub build_digest: String,
    pub local_tag: String,
    pub destination: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub revision: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub archive_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub immutable_image: Option<String>,
    pub build_argv: Vec<String>,
    pub push_argv: Vec<String>,
    pub limits: Vec<String>,
}

fn sha256_prefixed_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^sha256:[0-9a-f]{64}$").expect("valid regex"))
}

fn hex64_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[0-9a-f]{64}$").expect("valid regex"))
}

fn hex40_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[0-9a-f]{40}$").expect("valid regex"))
}

fn immutable_image_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^[a-z0-9][a-z0-9._/-]*@sha256:[0-9a-f]{64}$").expect("valid regex")
    })
}

fn destination_repo_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[a-z0-9][a-z0-9._/-]*$").expect("valid regex"))
}

/// Validate a `sha256:<64-lowercase-hex>` digest string.
pub fn validate_sha256_digest(digest: &str, label: &str) -> Result<(), XtaskError> {
    if !sha256_prefixed_re().is_match(digest) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "{label} `{digest}` must match `sha256:<64 lowercase hex digits>`"
        )));
    }
    Ok(())
}

/// Validate a 40-char lowercase Git commit SHA.
pub fn validate_commit_sha(sha: &str, label: &str) -> Result<(), XtaskError> {
    if !hex40_re().is_match(sha) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "{label} `{sha}` must be a 40-character lowercase hex commit SHA"
        )));
    }
    Ok(())
}

/// Validate an immutable container image reference pinned by `@sha256:<64-hex>`.
/// Rejects mutable tags (e.g. `:latest`), bare names, leading `-`, whitespace,
/// uppercase hex, or short digests.
pub fn validate_immutable_image_ref(image: &str) -> Result<(), XtaskError> {
    if !is_safe_container_image(image) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "image reference `{image}` failed safety check (must not start with `-` or contain whitespace/control chars)"
        )));
    }
    if !immutable_image_re().is_match(image) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "image reference `{image}` must be pinned by immutable `@sha256:<64-hex>` digest (mutable tags are forbidden)"
        )));
    }
    Ok(())
}

/// Load and strictly validate `environment/toolchain.lock.json` (refusing symlinks).
pub fn load_and_validate_lock(path: &Path) -> Result<(ToolchainLock, String, Vec<u8>), XtaskError> {
    let raw = read_regular_bytes(path).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to read toolchain lockfile `{}`: {e}",
            path.display()
        ))
    })?;
    let text = std::str::from_utf8(&raw).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "toolchain lockfile `{}` is not valid UTF-8: {e}",
            path.display()
        ))
    })?;
    scan_text_for_forbidden_flags(text, "toolchain.lock.json")?;
    let lock: ToolchainLock = serde_json::from_str(text).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to parse toolchain lockfile `{}`: {e}",
            path.display()
        ))
    })?;
    validate_lock(&lock)?;
    let digest = sha256_bytes(&raw);
    Ok((lock, digest, raw))
}

/// Semantic fail-closed validation of `ToolchainLock`.
pub fn validate_lock(lock: &ToolchainLock) -> Result<(), XtaskError> {
    if lock.schema_version != 1 {
        return Err(XtaskError::IntegrityOrTool(format!(
            "unsupported toolchain lock schema_version {} (expected 1)",
            lock.schema_version
        )));
    }
    if lock.platform != "linux/amd64" {
        return Err(XtaskError::IntegrityOrTool(format!(
            "unsupported toolchain platform `{}` (expected `linux/amd64`)",
            lock.platform
        )));
    }
    validate_immutable_image_ref(&lock.base_image)?;
    if lock.clang_version.trim().is_empty() {
        return Err(XtaskError::IntegrityOrTool(
            "toolchain lock `clang_version` must be non-empty".to_string(),
        ));
    }
    if lock.rust_toolchain.trim().is_empty() {
        return Err(XtaskError::IntegrityOrTool(
            "toolchain lock `rust_toolchain` must be non-empty".to_string(),
        ));
    }
    validate_commit_sha(&lock.rattle.revision, "rattle.revision")?;
    validate_commit_sha(&lock.antt.revision, "antt.revision")?;
    if lock.rattle.revision != lock.antt.revision {
        return Err(XtaskError::IntegrityOrTool(format!(
            "rattle.revision (`{}`) and antt.revision (`{}`) must match",
            lock.rattle.revision, lock.antt.revision
        )));
    }
    if !hex64_re().is_match(&lock.rustup.sha256) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "rustup.sha256 `{}` must be a 64-char lowercase SHA-256 hex digest",
            lock.rustup.sha256
        )));
    }
    if !hex64_re().is_match(&lock.bazel.sha256) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "bazel.sha256 `{}` must be a 64-char lowercase SHA-256 hex digest",
            lock.bazel.sha256
        )));
    }
    if lock.bazel.version.trim().is_empty() {
        return Err(XtaskError::IntegrityOrTool(
            "toolchain lock `bazel.version` must be non-empty".to_string(),
        ));
    }
    Ok(())
}

/// Compute deterministic build digest `sha256(lock_bytes || b"\0" || dockerfile_bytes)`.
pub fn compute_build_digest(lock_bytes: &[u8], dockerfile_bytes: &[u8]) -> String {
    let mut combined = Vec::with_capacity(lock_bytes.len() + 1 + dockerfile_bytes.len());
    combined.extend_from_slice(lock_bytes);
    combined.push(0);
    combined.extend_from_slice(dockerfile_bytes);
    sha256_bytes(&combined)
}

fn python3_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\bpython3\b").expect("valid regex"))
}

fn tracked_toolchain_image_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r#"(ghcr\.io/dkropachev/cpp-contracts-toolchain|scylladb/scylla-toolchain)([^\s'"`\\)]*)"#,
        )
        .expect("valid regex")
    })
}

/// Extract the registry host component from a validated OCI repository string
/// (e.g. `ghcr.io/dkropachev/cpp-contracts-toolchain` -> `ghcr.io`).
pub fn extract_registry_host(destination: &str) -> Result<String, XtaskError> {
    if !destination_repo_re().is_match(destination) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "invalid destination repository `{destination}`"
        )));
    }
    let host = destination.split('/').next().unwrap_or("");
    if host.is_empty() || (!host.contains('.') && !host.contains(':')) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "destination repository `{destination}` must include an explicit registry host (e.g. `ghcr.io/...`)"
        )));
    }
    Ok(host.to_string())
}

/// Read non-empty `PACKAGE_TOKEN` from the environment, failing closed on missing/empty token.
pub fn require_package_token() -> Result<String, XtaskError> {
    match std::env::var("PACKAGE_TOKEN") {
        Ok(val) if !val.trim().is_empty() => Ok(val),
        _ => Err(XtaskError::IntegrityOrTool(
            "PACKAGE_TOKEN environment variable must be set and non-empty for `--push`".to_string(),
        )),
    }
}

/// Scan workflow YAML text for forbidden flags (`--allow-axioms`/`--allow-holes`),
/// `python3` invocations, and any unpinned toolchain image references.
pub fn scan_workflow_text(text: &str, source_label: &str) -> Result<(), XtaskError> {
    scan_text_for_forbidden_flags(text, source_label)?;
    if python3_re().is_match(text) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "{source_label} contains forbidden `python3` invocation (workflows must be native Rust)"
        )));
    }
    for cap in tracked_toolchain_image_re().captures_iter(text) {
        let repo = &cap[1];
        let suffix = &cap[2];
        let Some(digest) = suffix.strip_prefix('@') else {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{source_label} contains unpinned toolchain image reference `{repo}{suffix}` (must be pinned by `@sha256:<64-hex>`)"
            )));
        };
        if !sha256_prefixed_re().is_match(digest) {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{source_label} contains invalid toolchain image digest `{repo}{suffix}` (must be pinned by `@sha256:<64-hex>`)"
            )));
        }
    }
    Ok(())
}

/// Scan a directory of workflow YAML files (refusing symlinks) for forbidden flags,
/// `python3` invocations, and unpinned mutable toolchain image tags.
pub fn scan_workflows_dir(dir: &Path) -> Result<usize, XtaskError> {
    let canonical = validate_existing_dir(dir, "workflows directory")?;
    let mut entries: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(&canonical).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to list workflows directory `{}`: {e}",
            canonical.display()
        ))
    })? {
        let entry = entry.map_err(|e| {
            XtaskError::IntegrityOrTool(format!("failed reading workflow dir entry: {e}"))
        })?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "failed to stat workflow entry `{}`: {e}",
                path.display()
            ))
        })?;
        if meta.file_type().is_symlink() {
            return Err(XtaskError::IntegrityOrTool(format!(
                "workflow entry `{}` must not be a symlink",
                path.display()
            )));
        }
        if meta.file_type().is_file() {
            let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
            if ext == "yml" || ext == "yaml" {
                entries.push(path);
            }
        }
    }
    entries.sort();
    for path in &entries {
        let text = read_regular_to_string(path).map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "failed to read workflow `{}`: {e}",
                path.display()
            ))
        })?;
        scan_workflow_text(&text, &path.display().to_string())?;
    }
    Ok(entries.len())
}

/// Probe local/in-container toolchain binaries and installed lockfile.
pub fn run_local_probe(lock: &ToolchainLock, expected_lock_sha: &str) -> Result<LocalProbeReport, XtaskError> {
    let mut failures = Vec::new();

    let installed_lock_path = Path::new(INSTALLED_LOCK_PATH);
    let installed_lock_sha256 = sha256_file(installed_lock_path).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to read installed lockfile `{INSTALLED_LOCK_PATH}`: {e}"
        ))
    })?;
    let lock_matches = installed_lock_sha256 == expected_lock_sha;
    if !lock_matches {
        failures.push(format!(
            "installed lock SHA-256 `{installed_lock_sha256}` differs from expected `{expected_lock_sha}`"
        ));
    }

    let rattle_revision = match run_command_measured(
        "git",
        &[
            "-c".to_string(),
            format!("safe.directory={INSTALLED_RATTLE_ROOT}"),
            "-C".to_string(),
            INSTALLED_RATTLE_ROOT.to_string(),
            "rev-parse".to_string(),
            "HEAD".to_string(),
        ],
        None,
        &[],
        None,
    ) {
        Ok(cap) if cap.exit_code == 0 => {
            let rev = cap.stdout.trim().to_string();
            if rev != lock.rattle.revision {
                failures.push(format!(
                    "installed Rattle revision `{rev}` differs from locked `{}`",
                    lock.rattle.revision
                ));
            }
            Some(rev)
        }
        Ok(cap) => {
            failures.push(format!(
                "failed to query installed Rattle git revision (exit {})",
                cap.exit_code
            ));
            None
        }
        Err(e) => {
            failures.push(format!("failed to execute git for Rattle revision: {e}"));
            None
        }
    };

    let clang_marker = format!("clang version {} ", lock.clang_version);
    let bazel_marker = format!("bazel {}", lock.bazel.version);
    let specs: Vec<(&str, Vec<&str>, i32, String)> = vec![
        ("clang++", vec!["--version"], 0, clang_marker),
        ("bazel", vec!["--version"], 0, bazel_marker),
        ("rattle", vec!["--help"], 0, "usage: rattle ".to_string()),
        ("antt", vec!["--help"], 0, "usage: antt ".to_string()),
        ("antt-core", vec!["--help"], 2, "antt-core: usage:".to_string()),
    ];

    let mut tool_checks = Vec::with_capacity(specs.len());
    for (tool, args, expected_exit, marker) in specs {
        let owned_args: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
        let cap = run_command_measured(tool, &owned_args, None, &[], None)?;
        let combined = format!("{}\n{}", cap.stdout, cap.stderr);
        let matched = cap.exit_code == expected_exit && combined.contains(&marker);
        if !matched {
            failures.push(format!(
                "tool `{tool}` probe failed: exit {} (expected {}), marker `{marker}` missing or mismatched",
                cap.exit_code, expected_exit
            ));
        }
        let snippet = combined
            .lines()
            .find(|l| !l.trim().is_empty())
            .unwrap_or("")
            .chars()
            .take(160)
            .collect();
        let mut full_cmd = vec![tool.to_string()];
        full_cmd.extend(owned_args);
        tool_checks.push(ToolVersionCheck {
            tool: tool.to_string(),
            command: full_cmd,
            exit_code: cap.exit_code,
            expected_exit_code: expected_exit,
            expected_marker: marker,
            matched,
            observed_snippet: snippet,
        });
    }

    let cxx23_cap = run_command_measured(
        "clang++",
        &[
            "-std=c++23".to_string(),
            "-x".to_string(),
            "c++".to_string(),
            "-fsyntax-only".to_string(),
            "-".to_string(),
        ],
        None,
        &[],
        Some(b"int identity(int n) { return n; }\n"),
    )?;
    let cxx23_syntax_passed = cxx23_cap.exit_code == 0;
    if !cxx23_syntax_passed {
        failures.push(format!(
            "clang++ -std=c++23 syntax preflight failed (exit {})",
            cxx23_cap.exit_code
        ));
    }

    Ok(LocalProbeReport {
        status: if failures.is_empty() {
            "passed".to_string()
        } else {
            "failed".to_string()
        },
        installed_lock_sha256,
        lock_matches,
        rattle_revision,
        tool_checks,
        cxx23_syntax_passed,
        failures,
    })
}

fn select_container_runtime() -> Result<&'static str, XtaskError> {
    if find_on_path("docker").is_some() {
        Ok("docker")
    } else if find_on_path("podman").is_some() {
        Ok("podman")
    } else {
        Err(XtaskError::IntegrityOrTool(
            "neither `docker` nor `podman` was found on PATH".to_string(),
        ))
    }
}

/// Pull (optionally authenticating via `PACKAGE_TOKEN`), inspect image metadata,
/// and run a hardened network-isolated probe inside the pinned container image
/// without invoking Python.
fn probe_container_image(
    runtime: &str,
    image: &str,
    expected_config: Option<&str>,
    lock: &ToolchainLock,
    expected_lock_sha: &str,
) -> Result<(String, LocalProbeReport), XtaskError> {
    validate_immutable_image_ref(image)?;

    // Pull image using isolated temporary auth config when non-empty PACKAGE_TOKEN is provided;
    // an empty or unset PACKAGE_TOKEN falls through cleanly to anonymous pull.
    let package_token = std::env::var("PACKAGE_TOKEN")
        .ok()
        .filter(|t| !t.trim().is_empty());
    if let Some(token) = package_token {
        let auth_dir = tempfile::tempdir().map_err(|e| {
            XtaskError::IntegrityOrTool(format!("failed to create temp auth dir: {e}"))
        })?;
        let config_flag = auth_dir.path().display().to_string();
        let login_args = vec![
            "--config".to_string(),
            config_flag.clone(),
            "login".to_string(),
            "ghcr.io".to_string(),
            "--username".to_string(),
            "dkropachev".to_string(),
            "--password-stdin".to_string(),
        ];
        let login = run_command_measured(
            runtime,
            &login_args,
            None,
            &[],
            Some(format!("{token}\n").as_bytes()),
        )?;
        if login.exit_code != 0 {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{runtime} login to ghcr.io failed (exit {})",
                login.exit_code
            )));
        }
        let pull_args = vec![
            "--config".to_string(),
            config_flag,
            "pull".to_string(),
            image.to_string(),
        ];
        let pull = run_command_measured(runtime, &pull_args, None, &[], None)?;
        if pull.exit_code != 0 {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{runtime} pull `{image}` failed (exit {})",
                pull.exit_code
            )));
        }
    } else {
        let pull_args = vec!["pull".to_string(), image.to_string()];
        let pull = run_command_measured(runtime, &pull_args, None, &[], None)?;
        if pull.exit_code != 0 {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{runtime} pull `{image}` failed (exit {})",
                pull.exit_code
            )));
        }
    }

    let inspect_cap = run_command_measured(
        runtime,
        &[
            "image".to_string(),
            "inspect".to_string(),
            image.to_string(),
        ],
        None,
        &[],
        None,
    )?;
    if inspect_cap.exit_code != 0 {
        return Err(XtaskError::IntegrityOrTool(format!(
            "{runtime} image inspect `{image}` failed (exit {})",
            inspect_cap.exit_code
        )));
    }
    let rows: Vec<serde_json::Value> = serde_json::from_str(&inspect_cap.stdout).map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to parse image inspect JSON: {e}"))
    })?;
    if rows.len() != 1 {
        return Err(XtaskError::IntegrityOrTool(format!(
            "expected exactly 1 inspected image row, got {}",
            rows.len()
        )));
    }
    let row = &rows[0];
    let observed_id = row["Id"]
        .as_str()
        .ok_or_else(|| XtaskError::IntegrityOrTool("image inspect missing Id".to_string()))?
        .to_string();
    let os = row["Os"].as_str().unwrap_or("");
    let arch = row["Architecture"].as_str().unwrap_or("");
    if os != "linux" || arch != "amd64" {
        return Err(XtaskError::CheckFailed(format!(
            "pulled image platform `{os}/{arch}` differs from required `linux/amd64`"
        )));
    }
    if let Some(exp) = expected_config {
        if observed_id != exp {
            return Err(XtaskError::CheckFailed(format!(
                "pulled image config `{observed_id}` differs from expected `{exp}`"
            )));
        }
    }

    // Run hardened, network-isolated container probes for lockfile & tool versions
    // without requiring Python inside the container.
    let run_in_container = |cmd_args: &[&str], stdin_data: Option<&[u8]>| -> Result<crate::CommandCapture, XtaskError> {
        let mut argv = vec![
            "run".to_string(),
            "--rm".to_string(),
            "--network".to_string(),
            "none".to_string(),
            "--cap-drop".to_string(),
            "ALL".to_string(),
            "--security-opt".to_string(),
            "no-new-privileges".to_string(),
            "--cpus".to_string(),
            "2".to_string(),
            "--memory".to_string(),
            "4g".to_string(),
            "--pids-limit".to_string(),
            "256".to_string(),
            "--workdir".to_string(),
            "/tmp".to_string(),
            "--env".to_string(),
            "HOME=/tmp".to_string(),
        ];
        if stdin_data.is_some() {
            argv.push("-i".to_string());
        }
        argv.push(image.to_string());
        for a in cmd_args {
            argv.push((*a).to_string());
        }
        run_command_measured(runtime, &argv, None, &[], stdin_data)
    };

    let mut failures = Vec::new();
    let lock_cap = run_in_container(&["cat", INSTALLED_LOCK_PATH], None)?;
    let installed_lock_sha256 = if lock_cap.exit_code == 0 {
        sha256_bytes(lock_cap.stdout.as_bytes())
    } else {
        failures.push(format!(
            "failed to read `{INSTALLED_LOCK_PATH}` inside container (exit {})",
            lock_cap.exit_code
        ));
        String::new()
    };
    let lock_matches = installed_lock_sha256 == expected_lock_sha;
    if !lock_matches && !installed_lock_sha256.is_empty() {
        failures.push(format!(
            "container lock SHA-256 `{installed_lock_sha256}` differs from expected `{expected_lock_sha}`"
        ));
    }

    let git_cap = run_in_container(
        &[
            "git",
            "-c",
            "safe.directory=/opt/rattle",
            "-C",
            INSTALLED_RATTLE_ROOT,
            "rev-parse",
            "HEAD",
        ],
        None,
    )?;
    let rattle_revision = if git_cap.exit_code == 0 {
        let rev = git_cap.stdout.trim().to_string();
        if rev != lock.rattle.revision {
            failures.push(format!(
                "container Rattle revision `{rev}` differs from locked `{}`",
                lock.rattle.revision
            ));
        }
        Some(rev)
    } else {
        failures.push(format!(
            "failed to inspect Rattle revision in container (exit {})",
            git_cap.exit_code
        ));
        None
    };

    let clang_marker = format!("clang version {} ", lock.clang_version);
    let bazel_marker = format!("bazel {}", lock.bazel.version);
    let specs: Vec<(&str, Vec<&str>, i32, String)> = vec![
        ("clang++", vec!["clang++", "--version"], 0, clang_marker),
        ("bazel", vec!["bazel", "--version"], 0, bazel_marker),
        ("rattle", vec!["rattle", "--help"], 0, "usage: rattle ".to_string()),
        ("antt", vec!["antt", "--help"], 0, "usage: antt ".to_string()),
        ("antt-core", vec!["antt-core", "--help"], 2, "antt-core: usage:".to_string()),
    ];
    let mut tool_checks = Vec::with_capacity(specs.len());
    for (tool, cmd, expected_exit, marker) in specs {
        let cap = run_in_container(&cmd, None)?;
        let combined = format!("{}\n{}", cap.stdout, cap.stderr);
        let matched = cap.exit_code == expected_exit && combined.contains(&marker);
        if !matched {
            failures.push(format!(
                "container tool `{tool}` check failed: exit {} (expected {}), marker `{marker}`",
                cap.exit_code, expected_exit
            ));
        }
        let snippet = combined
            .lines()
            .find(|l| !l.trim().is_empty())
            .unwrap_or("")
            .chars()
            .take(160)
            .collect();
        tool_checks.push(ToolVersionCheck {
            tool: tool.to_string(),
            command: cmd.iter().map(|s| (*s).to_string()).collect(),
            exit_code: cap.exit_code,
            expected_exit_code: expected_exit,
            expected_marker: marker,
            matched,
            observed_snippet: snippet,
        });
    }

    let cxx23_cap = run_in_container(
        &["clang++", "-std=c++23", "-x", "c++", "-fsyntax-only", "-"],
        Some(b"int identity(int n) { return n; }\n"),
    )?;
    let cxx23_syntax_passed = cxx23_cap.exit_code == 0;
    if !cxx23_syntax_passed {
        failures.push(format!(
            "container clang++ -std=c++23 syntax preflight failed (exit {})",
            cxx23_cap.exit_code
        ));
    }

    let probe = LocalProbeReport {
        status: if failures.is_empty() {
            "passed".to_string()
        } else {
            "failed".to_string()
        },
        installed_lock_sha256,
        lock_matches,
        rattle_revision,
        tool_checks,
        cxx23_syntax_passed,
        failures,
    };
    Ok((observed_id, probe))
}

fn run_check<W1: Write, W2: Write>(
    args: &ToolchainCheckArgs,
    out: &mut W1,
    err: &mut W2,
) -> Result<(), XtaskError> {
    if let Some(ref output_path) = args.output {
        validate_output_file_path(output_path, "output path")?;
    }

    let root = resolve_repo_root(None)?;
    let lock_path = args
        .lock
        .clone()
        .unwrap_or_else(|| root.join("environment/toolchain.lock.json"));

    let (lock, lock_sha256, _raw) = load_and_validate_lock(&lock_path)?;

    let resolved_image: Option<String> = match (&args.image, &args.manifest_digest) {
        (Some(img), Some(dig)) => {
            validate_immutable_image_ref(img)?;
            validate_sha256_digest(dig, "manifest-digest")?;
            let expected_suffix = format!("@{dig}");
            if !img.ends_with(&expected_suffix) {
                return Err(XtaskError::IntegrityOrTool(format!(
                    "--image `{img}` does not match --manifest-digest `{dig}`"
                )));
            }
            Some(img.clone())
        }
        (Some(img), None) => {
            validate_immutable_image_ref(img)?;
            Some(img.clone())
        }
        (None, Some(dig)) => {
            validate_sha256_digest(dig, "manifest-digest")?;
            Some(format!("{DEFAULT_DESTINATION}@{dig}"))
        }
        (None, None) => None,
    };

    if let Some(ref rev) = args.revision {
        validate_commit_sha(rev, "revision")?;
    }

    let expected_config = match &args.expected_config {
        Some(cfg) => {
            validate_sha256_digest(cfg, "expected-config")?;
            Some(cfg.clone())
        }
        None if args.strict_accepted => Some(ACCEPTED_CONFIG_ID.to_string()),
        None => None,
    };

    let mut failures = Vec::new();
    if args.strict_accepted {
        if lock_sha256 != ACCEPTED_LOCK_SHA256 {
            failures.push(format!(
                "lockfile SHA-256 `{lock_sha256}` differs from accepted `{ACCEPTED_LOCK_SHA256}`"
            ));
        }
        if let Some(ref img) = resolved_image {
            let expected_img = format!("{DEFAULT_DESTINATION}@{ACCEPTED_MANIFEST_DIGEST}");
            if img != &expected_img {
                failures.push(format!(
                    "image `{img}` differs from reviewed accepted publication `{expected_img}`"
                ));
            }
        }
    }

    let mut probe_err: Option<XtaskError> = None;
    let workflows_scanned = if let Some(ref wf_dir) = args.check_workflows {
        match scan_workflows_dir(wf_dir) {
            Ok(n) => Some(n),
            Err(e) => {
                probe_err = Some(e);
                None
            }
        }
    } else {
        None
    };

    let mut observed_config = None;
    let mut probe = None;
    if probe_err.is_none() && args.probe_local {
        match run_local_probe(&lock, &lock_sha256) {
            Ok(local) => {
                if local.status != "passed" {
                    failures.extend(local.failures.clone());
                }
                probe = Some(local);
            }
            Err(e) => {
                probe_err = Some(e);
            }
        }
    } else if probe_err.is_none() && args.probe_container {
        match resolved_image.as_deref().ok_or_else(|| {
            XtaskError::IntegrityOrTool(
                "--probe-container requires --image or --manifest-digest".to_string(),
            )
        }) {
            Ok(img) => match select_container_runtime().and_then(|runtime| {
                probe_container_image(runtime, img, expected_config.as_deref(), &lock, &lock_sha256)
            }) {
                Ok((cfg_id, container_probe)) => {
                    observed_config = Some(cfg_id);
                    if container_probe.status != "passed" {
                        failures.extend(container_probe.failures.clone());
                    }
                    probe = Some(container_probe);
                }
                Err(e) => {
                    probe_err = Some(e);
                }
            },
            Err(e) => {
                probe_err = Some(e);
            }
        }
    }

    let (status, diagnostic) = match &probe_err {
        Some(XtaskError::CheckFailed(msg)) => {
            failures.push(msg.clone());
            ("failed".to_string(), Some(msg.clone()))
        }
        Some(XtaskError::IntegrityOrTool(msg)) => ("tool-error".to_string(), Some(msg.clone())),
        None => {
            if failures.is_empty() {
                ("verified".to_string(), None)
            } else {
                ("failed".to_string(), None)
            }
        }
    };

    let report = ToolchainCheckReport {
        schema_version: 1,
        kind: "xtask-toolchain-check".to_string(),
        observed_at: Utc::now().to_rfc3339(),
        status: status.clone(),
        lock_path: lock_path.display().to_string(),
        lock_sha256,
        platform: lock.platform,
        image: resolved_image,
        expected_config,
        observed_config,
        revision: args.revision.clone(),
        strict_accepted: args.strict_accepted,
        forbidden_flags_checked: true,
        workflows_scanned,
        probe,
        diagnostic,
        failures: failures.clone(),
        limits: vec![
            "toolchain identity and runtime preflight do not establish source-linked or executable proof verdicts"
                .to_string(),
        ],
    };

    if let Some(ref output_path) = args.output {
        atomic_write_json(output_path, &report).map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "failed to write toolchain check receipt `{}`: {e}",
                output_path.display()
            ))
        })?;
    }

    let rendered = to_pretty_canonical_json_string(&report)
        .map_err(|e| XtaskError::IntegrityOrTool(format!("JSON serialization failed: {e}")))?;

    if let Some(err_val) = probe_err {
        let _ = write!(err, "{rendered}");
        return Err(err_val);
    }

    if status == "verified" {
        let _ = write!(out, "{rendered}");
        Ok(())
    } else {
        let _ = write!(err, "{rendered}");
        Err(XtaskError::CheckFailed(format!(
            "toolchain check failed: {}",
            failures.join("; ")
        )))
    }
}

/// Build the exact `docker build` argument list from `ToolchainLock`,
/// explicitly passing `-f <dockerfile_path>` so custom `--dockerfile` paths
/// are always honored.
pub fn build_docker_build_argv(
    lock: &ToolchainLock,
    local_tag: &str,
    dockerfile_path: &Path,
    context_dir: &Path,
) -> Vec<String> {
    let build_args: BTreeMap<&str, &str> = BTreeMap::from([
        ("BASE_IMAGE", lock.base_image.as_str()),
        ("RUSTUP_URL", lock.rustup.url.as_str()),
        ("RUSTUP_SHA256", lock.rustup.sha256.as_str()),
        ("RUST_TOOLCHAIN", lock.rust_toolchain.as_str()),
        ("BAZEL_URL", lock.bazel.url.as_str()),
        ("BAZEL_SHA256", lock.bazel.sha256.as_str()),
        ("RATTLE_REPOSITORY", lock.rattle.repository.as_str()),
        ("RATTLE_REVISION", lock.rattle.revision.as_str()),
    ]);
    let mut argv = vec![
        "docker".to_string(),
        "build".to_string(),
        "--platform".to_string(),
        lock.platform.clone(),
        "--progress".to_string(),
        "plain".to_string(),
        "-f".to_string(),
        dockerfile_path.display().to_string(),
        "--tag".to_string(),
        local_tag.to_string(),
    ];
    for (k, v) in build_args {
        argv.push("--build-arg".to_string());
        argv.push(format!("{k}={v}"));
    }
    argv.push(context_dir.display().to_string());
    argv
}

fn run_publish<W1: Write, W2: Write>(
    args: &ToolchainPublishArgs,
    out: &mut W1,
    _err: &mut W2,
) -> Result<(), XtaskError> {
    let registry_host = extract_registry_host(&args.destination)?;
    if args.username.trim().is_empty()
        || args.username.contains(':')
        || args.username.contains('\0')
        || args.username.chars().any(char::is_whitespace)
    {
        return Err(XtaskError::IntegrityOrTool(format!(
            "invalid registry username `{}`",
            args.username
        )));
    }
    if let Some(ref rev) = args.revision {
        validate_commit_sha(rev, "revision")?;
    }
    if let Some(ref output_path) = args.output {
        validate_output_file_path(output_path, "output path")?;
    }
    if let Some(ref update_path) = args.update_lock {
        validate_output_file_path(update_path, "update-lock path")?;
    }

    let root = resolve_repo_root(None)?;
    let lock_path = args
        .lock
        .clone()
        .unwrap_or_else(|| root.join("environment/toolchain.lock.json"));
    let dockerfile_path = args
        .dockerfile
        .clone()
        .unwrap_or_else(|| root.join("environment/Dockerfile"));

    let (lock, lock_sha256, lock_bytes) = load_and_validate_lock(&lock_path)?;
    let dockerfile_bytes = read_regular_bytes(&dockerfile_path).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to read Dockerfile `{}`: {e}",
            dockerfile_path.display()
        ))
    })?;
    let dockerfile_text = std::str::from_utf8(&dockerfile_bytes).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "Dockerfile `{}` is not valid UTF-8: {e}",
            dockerfile_path.display()
        ))
    })?;
    scan_text_for_forbidden_flags(dockerfile_text, "Dockerfile")?;
    let dockerfile_sha256 = sha256_bytes(&dockerfile_bytes);

    let archive_sha256 = if let Some(ref archive_path) = args.archive {
        Some(sha256_file(archive_path).map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "failed to hash archive `{}`: {e}",
                archive_path.display()
            ))
        })?)
    } else {
        None
    };

    let build_digest = compute_build_digest(&lock_bytes, &dockerfile_bytes);
    let local_tag = format!("cpp-contracts-toolchain:{}", &build_digest[..16]);
    let context_dir = dockerfile_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("environment"));
    let build_argv = build_docker_build_argv(&lock, &local_tag, &dockerfile_path, context_dir);
    let remote_tag = format!("{}:accepted-{}", args.destination, &build_digest[..16]);
    let push_argv = if let Some(ref archive_path) = args.archive {
        vec![
            "skopeo".to_string(),
            "copy".to_string(),
            "--authfile".to_string(),
            "<isolated-temp-config>/config.json".to_string(),
            format!("docker-archive:{}", archive_path.display()),
            format!("docker://{remote_tag}"),
        ]
    } else {
        vec![
            "docker".to_string(),
            "--config".to_string(),
            "<isolated-temp-config>".to_string(),
            "push".to_string(),
            remote_tag.clone(),
        ]
    };

    let mut immutable_image = None;
    let status = if args.dry_run {
        "planned".to_string()
    } else {
        // Real --push path: require non-empty PACKAGE_TOKEN and authenticate via
        // an isolated temporary Docker config (never passing credentials in argv).
        let token = require_package_token()?;
        let runtime = select_container_runtime()?;
        let auth_dir = tempfile::tempdir().map_err(|e| {
            XtaskError::IntegrityOrTool(format!("failed to create temp auth dir: {e}"))
        })?;
        let config_flag = auth_dir.path().display().to_string();
        let login_args = vec![
            "--config".to_string(),
            config_flag.clone(),
            "login".to_string(),
            registry_host,
            "--username".to_string(),
            args.username.clone(),
            "--password-stdin".to_string(),
        ];
        let login_cap = run_command_measured(
            runtime,
            &login_args,
            None,
            &[],
            Some(format!("{token}\n").as_bytes()),
        )?;
        if login_cap.exit_code != 0 {
            return Err(XtaskError::IntegrityOrTool(format!(
                "{runtime} login failed (exit {})",
                login_cap.exit_code
            )));
        }

        if let Some(ref archive_path) = args.archive {
            let authfile = auth_dir.path().join("config.json");
            let digest_dir = tempfile::tempdir().map_err(|e| {
                XtaskError::IntegrityOrTool(format!("failed to create temp digest dir: {e}"))
            })?;
            let digest_file = digest_dir.path().join("manifest-digest");
            let skopeo_args = vec![
                "copy".to_string(),
                "--authfile".to_string(),
                authfile.display().to_string(),
                "--digestfile".to_string(),
                digest_file.display().to_string(),
                format!("docker-archive:{}", archive_path.display()),
                format!("docker://{remote_tag}"),
            ];
            let copy_cap = run_command_measured("skopeo", &skopeo_args, None, &[], None)?;
            if copy_cap.exit_code != 0 {
                return Err(XtaskError::CheckFailed(format!(
                    "skopeo copy failed (exit {}): {}",
                    copy_cap.exit_code,
                    copy_cap.stderr.trim()
                )));
            }
            let digest = read_regular_to_string(&digest_file)
                .map_err(|e| XtaskError::IntegrityOrTool(format!("failed to read digestfile: {e}")))?
                .trim()
                .to_string();
            validate_sha256_digest(&digest, "published manifest digest")?;
            immutable_image = Some(format!("{}@{digest}", args.destination));
        } else {
            let build_cap = run_command_measured(runtime, &build_argv[1..], None, &[], None)?;
            if build_cap.exit_code != 0 {
                return Err(XtaskError::CheckFailed(format!(
                    "toolchain image build failed (exit {}): {}",
                    build_cap.exit_code,
                    build_cap.stderr.trim()
                )));
            }
            let tag_cap = run_command_measured(
                runtime,
                &[
                    "tag".to_string(),
                    local_tag.clone(),
                    remote_tag.clone(),
                ],
                None,
                &[],
                None,
            )?;
            if tag_cap.exit_code != 0 {
                return Err(XtaskError::CheckFailed(format!(
                    "failed to tag `{local_tag}` as `{remote_tag}` (exit {})",
                    tag_cap.exit_code
                )));
            }
            let push_cap = run_command_measured(
                runtime,
                &[
                    "--config".to_string(),
                    config_flag,
                    "push".to_string(),
                    remote_tag.clone(),
                ],
                None,
                &[],
                None,
            )?;
            if push_cap.exit_code != 0 {
                return Err(XtaskError::CheckFailed(format!(
                    "failed to push `{remote_tag}` (exit {}): {}",
                    push_cap.exit_code,
                    push_cap.stderr.trim()
                )));
            }
            let inspect_cap = run_command_measured(
                runtime,
                &[
                    "image".to_string(),
                    "inspect".to_string(),
                    remote_tag,
                    "--format".to_string(),
                    "{{index .RepoDigests 0}}".to_string(),
                ],
                None,
                &[],
                None,
            )?;
            if inspect_cap.exit_code != 0 {
                return Err(XtaskError::IntegrityOrTool(format!(
                    "{runtime} image inspect failed after push (exit {}): {}",
                    inspect_cap.exit_code,
                    inspect_cap.stderr.trim()
                )));
            }
            let observed = inspect_cap.stdout.trim().to_string();
            validate_immutable_image_ref(&observed)?;
            immutable_image = Some(observed);
        }

        if let Some(ref update_path) = args.update_lock {
            atomic_write_json(update_path, &lock).map_err(|e| {
                XtaskError::IntegrityOrTool(format!(
                    "failed to write updated lockfile `{}`: {e}",
                    update_path.display()
                ))
            })?;
        }
        "published".to_string()
    };

    let report = ToolchainPublishReport {
        schema_version: 1,
        kind: "xtask-toolchain-publish".to_string(),
        observed_at: Utc::now().to_rfc3339(),
        mode: if args.dry_run {
            "dry-run".to_string()
        } else {
            "push".to_string()
        },
        status,
        lock_path: lock_path.display().to_string(),
        lock_sha256,
        dockerfile_path: dockerfile_path.display().to_string(),
        dockerfile_sha256,
        build_digest,
        local_tag,
        destination: args.destination.clone(),
        revision: args.revision.clone(),
        archive_sha256,
        immutable_image,
        build_argv,
        push_argv,
        limits: vec![
            "toolchain publication identity is not a source-linked or executable proof verdict"
                .to_string(),
        ],
    };

    if let Some(ref output_path) = args.output {
        atomic_write_json(output_path, &report).map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "failed to write publication receipt `{}`: {e}",
                output_path.display()
            ))
        })?;
    }

    let rendered = to_pretty_canonical_json_string(&report)
        .map_err(|e| XtaskError::IntegrityOrTool(format!("JSON serialization failed: {e}")))?;
    let _ = write!(out, "{rendered}");
    Ok(())
}

fn run_identity<W1: Write>(
    args: &ToolchainIdentityArgs,
    out: &mut W1,
) -> Result<(), XtaskError> {
    let root = resolve_repo_root(None)?;
    let lock_path = args
        .lock
        .clone()
        .unwrap_or_else(|| root.join("environment/toolchain.lock.json"));
    let dockerfile_path = args
        .dockerfile
        .clone()
        .unwrap_or_else(|| root.join("environment/Dockerfile"));

    let (lock, lock_sha256, lock_bytes) = load_and_validate_lock(&lock_path)?;
    let dockerfile_bytes = read_regular_bytes(&dockerfile_path).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to read Dockerfile `{}`: {e}",
            dockerfile_path.display()
        ))
    })?;
    let build_digest = compute_build_digest(&lock_bytes, &dockerfile_bytes);
    let local_image = format!("cpp-contracts-toolchain:{}", &build_digest[..16]);

    let payload = serde_json::json!({
        "schema_version": 1,
        "kind": "xtask-toolchain-identity",
        "lock_sha256": lock_sha256,
        "build_digest": build_digest,
        "image": local_image,
        "toolchain": lock,
    });
    let rendered = to_pretty_canonical_json_string(&payload)
        .map_err(|e| XtaskError::IntegrityOrTool(format!("JSON serialization failed: {e}")))?;
    let _ = write!(out, "{rendered}");
    Ok(())
}

pub fn run<W1: Write, W2: Write>(
    args: &ToolchainArgs,
    out: &mut W1,
    err: &mut W2,
) -> Result<(), XtaskError> {
    match &args.command {
        ToolchainCommand::Check(cmd) => run_check(cmd, out, err),
        ToolchainCommand::Publish(cmd) => run_publish(cmd, out, err),
        ToolchainCommand::Identity(cmd) => run_identity(cmd, out),
        ToolchainCommand::PublishWorker => crate::publication::run_worker(),
        ToolchainCommand::PublishGuard { state } => {
            crate::publication::run_guard(state.as_deref())
        }
        ToolchainCommand::PublishSelftest => crate::publication::run_selftest(out),
    }
}
