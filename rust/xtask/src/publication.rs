//! Native Rust publication transport worker, job-start guard, and self-test.
//!
//! Replaces the retired `scripts/publish_toolchain.py` `_worker`, `_guard`,
//! and `_selftest` entrypoints used inside `environment/publication/`.

use contracts_schema::{atomic_write_json, read_regular_to_string, sha256_file, to_pretty_canonical_json_string};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use crate::XtaskError;

pub const PUBLICATION_REPOSITORY: &str = "dkropachev/cpp-contracts";
pub const PUBLICATION_ACTOR: &str = "dkropachev";
pub const PUBLICATION_WORKFLOW: &str = "publish-accepted-toolchain.yml";
pub const DEFAULT_EXPECTED_STATE_PATH: &str = "/tmp/publication-expected.json";
pub const DEFAULT_REJECTED_MARKER_PATH: &str = "/tmp/publication-guard-rejected";
pub const DEFAULT_RUNNER_RECEIPT_PATH: &str = "/receipts/runner.json";
pub const DEFAULT_RUNNER_CONFIG_PATH: &str = "/opt/actions-runner/.runner";
pub const LISTENER_TIMEOUT_SECS: u64 = 12_000;

/// Expected dispatch state written by `publish-worker` and enforced by `publish-guard`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublicationExpectedState {
    pub nonce: String,
    pub revision: String,
    #[serde(rename = "ref")]
    pub git_ref: String,
    pub run_id: serde_json::Value,
    #[serde(default)]
    pub archive_sha256: Option<String>,
    #[serde(default)]
    pub accepted_image: Option<serde_json::Value>,
}

/// Request delivered on stdin to `publish-worker`.
#[derive(Debug, Clone, Deserialize)]
struct WorkerRequest {
    state: PublicationExpectedState,
    registration_token: String,
}

/// Official GitHub Actions runner `.runner` identity payload.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunnerIdentity {
    pub id: i64,
    pub name: String,
}

fn run_id_string(v: &serde_json::Value) -> Result<String, XtaskError> {
    match v {
        serde_json::Value::String(s) if !s.trim().is_empty() => Ok(s.clone()),
        serde_json::Value::Number(n) => Ok(n.to_string()),
        _ => Err(XtaskError::IntegrityOrTool(
            "expected publication state must contain a non-empty string or numeric `run_id`"
                .to_string(),
        )),
    }
}

/// Validate job environment variables against the expected reviewed publication dispatch.
pub fn validate_guard_env(
    expected: &PublicationExpectedState,
    environment: &BTreeMap<String, String>,
) -> Result<(), XtaskError> {
    let expected_run_id = run_id_string(&expected.run_id)?;
    let expected_workflow_ref = format!(
        "{PUBLICATION_REPOSITORY}/.github/workflows/{PUBLICATION_WORKFLOW}@{}",
        expected.git_ref
    );
    let required = [
        ("GITHUB_REPOSITORY", PUBLICATION_REPOSITORY.to_string()),
        ("GITHUB_ACTOR", PUBLICATION_ACTOR.to_string()),
        ("GITHUB_TRIGGERING_ACTOR", PUBLICATION_ACTOR.to_string()),
        ("GITHUB_EVENT_NAME", "workflow_dispatch".to_string()),
        ("GITHUB_SHA", expected.revision.clone()),
        ("GITHUB_REF", expected.git_ref.clone()),
        ("GITHUB_RUN_ID", expected_run_id),
        ("GITHUB_WORKFLOW_REF", expected_workflow_ref),
    ];
    for (key, want) in required {
        match environment.get(key) {
            Some(got) if got == &want => {}
            Some(got) => {
                return Err(XtaskError::IntegrityOrTool(format!(
                    "publication guard rejected dispatch: `{key}` mismatch (got `{got}`, expected `{want}`)"
                )));
            }
            None => {
                return Err(XtaskError::IntegrityOrTool(format!(
                    "publication guard rejected dispatch: missing required environment variable `{key}`"
                )));
            }
        }
    }
    Ok(())
}

/// Parse official Actions runner `.runner` file (stripping optional UTF-8 BOM).
pub fn parse_runner_identity(path: &Path) -> Result<RunnerIdentity, XtaskError> {
    let raw = read_regular_to_string(path).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to read runner identity `{}`: {e}",
            path.display()
        ))
    })?;
    let trimmed = raw.strip_prefix('\u{feff}').unwrap_or(&raw);
    let value: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
        XtaskError::IntegrityOrTool(format!("invalid runner identity JSON: {e}"))
    })?;
    let id = value
        .get("agentId")
        .and_then(|v| v.as_i64())
        .filter(|&id| id > 0)
        .ok_or_else(|| {
            XtaskError::IntegrityOrTool("invalid official runner agentId".to_string())
        })?;
    let name = value
        .get("agentName")
        .and_then(|v| v.as_str())
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            XtaskError::IntegrityOrTool("invalid official runner agentName".to_string())
        })?
        .to_string();
    Ok(RunnerIdentity { id, name })
}

/// Execute `xtask toolchain publish-guard`: verify current process env against expected state file.
pub fn run_guard(state_path: Option<&Path>) -> Result<(), XtaskError> {
    let path = state_path.unwrap_or_else(|| Path::new(DEFAULT_EXPECTED_STATE_PATH));
    let raw = read_regular_to_string(path).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to read expected publication state `{}`: {e}",
            path.display()
        ))
    })?;
    let expected: PublicationExpectedState = serde_json::from_str(&raw).map_err(|e| {
        XtaskError::IntegrityOrTool(format!("invalid expected publication state JSON: {e}"))
    })?;
    let current_env: BTreeMap<String, String> = env::vars().collect();
    validate_guard_env(&expected, &current_env)
}

/// Execute `xtask toolchain publish-selftest`: emit UID and current executable SHA-256.
pub fn run_selftest<W: Write>(out: &mut W) -> Result<(), XtaskError> {
    let exe = env::current_exe().map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to resolve current executable: {e}"))
    })?;
    let helper_sha256 = sha256_file(&exe).map_err(|e| {
        XtaskError::IntegrityOrTool(format!(
            "failed to hash current executable `{}`: {e}",
            exe.display()
        ))
    })?;
    #[cfg(unix)]
    let uid = unsafe { libc::getuid() };
    #[cfg(not(unix))]
    let uid = 0u32;

    let payload = serde_json::json!({
        "uid": uid,
        "helper_sha256": helper_sha256,
    });
    let rendered = to_pretty_canonical_json_string(&payload)
        .map_err(|e| XtaskError::IntegrityOrTool(format!("JSON serialization failed: {e}")))?;
    let _ = write!(out, "{rendered}");
    Ok(())
}

/// Execute `xtask toolchain publish-worker`: read worker request on stdin, configure ephemeral
/// Actions runner with `guard.sh` job-start hook, record runner identity, and supervise listener.
pub fn run_worker() -> Result<(), XtaskError> {
    let mut stdin_buf = String::new();
    io::stdin().read_to_string(&mut stdin_buf).map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to read worker request from stdin: {e}"))
    })?;
    let request: WorkerRequest = serde_json::from_str(&stdin_buf).map_err(|e| {
        XtaskError::IntegrityOrTool(format!("invalid worker request JSON: {e}"))
    })?;

    let state_path = PathBuf::from(DEFAULT_EXPECTED_STATE_PATH);
    atomic_write_json(&state_path, &request.state).map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to write expected state: {e}"))
    })?;

    let config_status = Command::new("/opt/actions-runner/config.sh")
        .args([
            "--unattended",
            "--url",
            &format!("https://github.com/{PUBLICATION_REPOSITORY}"),
            "--name",
            &request.state.nonce,
            "--labels",
            &request.state.nonce,
            "--no-default-labels",
            "--ephemeral",
            "--disableupdate",
        ])
        .env("ACTIONS_RUNNER_INPUT_TOKEN", &request.registration_token)
        .env("ACTIONS_RUNNER_HOOK_JOB_STARTED", "/publication/guard.sh")
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|e| XtaskError::IntegrityOrTool(format!("failed to invoke config.sh: {e}")))?;
    if !config_status.success() {
        return Err(XtaskError::IntegrityOrTool(format!(
            "runner config.sh failed with status {config_status}"
        )));
    }

    let identity = parse_runner_identity(Path::new(DEFAULT_RUNNER_CONFIG_PATH))?;
    let receipt_path = Path::new(DEFAULT_RUNNER_RECEIPT_PATH);
    if let Some(parent) = receipt_path.parent() {
        fs::create_dir_all(parent).map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "failed to create receipt directory `{}`: {e}",
                parent.display()
            ))
        })?;
    }
    atomic_write_json(receipt_path, &identity).map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to write runner identity receipt: {e}"))
    })?;

    // Supervise `/opt/actions-runner/run.sh` in its own process group, killing the group
    // immediately if `/tmp/publication-guard-rejected` appears or LISTENER_TIMEOUT_SECS expires.
    let mut cmd = Command::new("/opt/actions-runner/run.sh");
    cmd.env_remove("ACTIONS_RUNNER_INPUT_TOKEN")
        .env("ACTIONS_RUNNER_HOOK_JOB_STARTED", "/publication/guard.sh")
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());

    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        unsafe {
            cmd.pre_exec(|| {
                if libc::setsid() == -1 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }

    let mut child = cmd
        .spawn()
        .map_err(|e| XtaskError::IntegrityOrTool(format!("failed to spawn run.sh: {e}")))?;
    let pid = child.id() as libc::pid_t;
    let deadline = Instant::now() + Duration::from_secs(LISTENER_TIMEOUT_SECS);
    let rejected_marker = Path::new(DEFAULT_REJECTED_MARKER_PATH);

    loop {
        if rejected_marker.exists() {
            #[cfg(unix)]
            unsafe {
                libc::kill(-pid, libc::SIGKILL);
            }
            let _ = child.wait();
            return Err(XtaskError::IntegrityOrTool(
                "publication guard rejected dispatch; runner process group terminated".to_string(),
            ));
        }
        if Instant::now() >= deadline {
            #[cfg(unix)]
            unsafe {
                libc::kill(-pid, libc::SIGKILL);
            }
            let _ = child.wait();
            return Err(XtaskError::IntegrityOrTool(
                "publication runner listener timed out".to_string(),
            ));
        }
        if let Some(status) = child.try_wait().map_err(|e| {
            XtaskError::IntegrityOrTool(format!("failed to poll runner listener: {e}"))
        })? {
            if !status.success() {
                return Err(XtaskError::IntegrityOrTool(format!(
                    "runner listener exited with status {status}"
                )));
            }
            return Ok(());
        }
        thread::sleep(Duration::from_millis(200));
    }
}
