//! Fresh immutable run directory manager (`build/contracts/runs/<timestamp>-<shortid>/`)
//! and fail-closed `run.json` `terminal_seal` verification.

use chrono::Utc;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::canonical::{canonical_json_sha256, is_valid_sha256_hex};
use crate::error::SchemaError;
use crate::exit_code::ExitCode;
use crate::fs_safe::{
    atomic_write_json, atomic_write_text, read_regular_bytes, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, sha256_file,
};

/// Schema version for `run.json`.
pub const RUN_SCHEMA_VERSION: u32 = 1;

/// Manifest kind identifier for `run.json`.
pub const RUN_KIND: &str = "contract-run";

/// Filename of the run manifest inside each run directory.
pub const RUN_MANIFEST_FILENAME: &str = "run.json";

static RUN_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Lifecycle state of a contract verification run.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum RunState {
    Running,
    Completed,
    Interrupted,
    ToolError,
}

impl std::fmt::Display for RunState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Running => f.write_str("running"),
            Self::Completed => f.write_str("completed"),
            Self::Interrupted => f.write_str("interrupted"),
            Self::ToolError => f.write_str("tool-error"),
        }
    }
}

/// On-disk `run.json` manifest schema (`#[serde(deny_unknown_fields)]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunManifest {
    // Keep fields in canonical key order for direct serialization in RunManager::save.
    pub artifacts: BTreeMap<String, String>,
    pub command: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exit_code: Option<i32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub finished: Option<String>,
    pub kind: String,
    pub schema_version: u32,
    pub source_root: String,
    pub started: String,
    pub state: RunState,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub terminal_seal: Option<String>,
}

#[derive(Serialize)]
struct TerminalSealPayload<'a> {
    artifacts: &'a BTreeMap<String, String>,
    command: &'a str,
    diagnostic: Option<&'a str>,
    exit_code: Option<i32>,
    finished: Option<&'a str>,
    source_root: &'a str,
    started: &'a str,
    state: RunState,
}

/// Compute the deterministic SHA-256 `terminal_seal` binding command, source root,
/// timestamps, state, diagnostic, exit code, and every artifact SHA-256 digest.
pub fn compute_terminal_seal(manifest: &RunManifest) -> Result<String, SchemaError> {
    let payload = TerminalSealPayload {
        artifacts: &manifest.artifacts,
        command: &manifest.command,
        diagnostic: manifest.diagnostic.as_deref(),
        exit_code: manifest.exit_code,
        finished: manifest.finished.as_deref(),
        source_root: &manifest.source_root,
        started: &manifest.started,
        state: manifest.state,
    };
    canonical_json_sha256(&payload)
}

fn is_valid_artifact_filename(name: &str) -> bool {
    !name.is_empty()
        && name != RUN_MANIFEST_FILENAME
        && name.ends_with(".json")
        && !name.contains('/')
        && !name.contains('\\')
        && !name.contains('\0')
        && name != "."
        && name != ".."
        && Path::new(name).file_name().and_then(|n| n.to_str()) == Some(name)
}

fn ensure_non_symlink_dir(dir: &Path) -> Result<(), SchemaError> {
    reject_symlink_ancestors(dir, None)?;
    if let Ok(meta) = fs::symlink_metadata(dir) {
        if meta.file_type().is_symlink() {
            return Err(SchemaError::SymlinkRejected {
                path: dir.to_path_buf(),
            });
        }
        if !meta.file_type().is_dir() {
            return Err(SchemaError::InvalidRun(format!(
                "expected directory at `{}`",
                dir.display()
            )));
        }
        return Ok(());
    }
    fs::create_dir_all(dir).map_err(|source| SchemaError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    reject_symlink_ancestors(dir, None)?;
    Ok(())
}

/// Manages a fresh immutable run directory from `running` to terminal seal.
#[derive(Debug)]
pub struct RunManager {
    directory: PathBuf,
    manifest: RunManifest,
}

impl RunManager {
    /// Create a fresh run directory at `<source_root>/build/contracts/runs/<timestamp>-<shortid>/`.
    ///
    /// Refuses symlinked `source_root` or `build/` hierarchy and never reuses an
    /// existing directory.
    pub fn create_fresh(
        source_root: &Path,
        command: impl Into<String>,
    ) -> Result<Self, SchemaError> {
        reject_symlink_ancestors(source_root, None)?;
        let root_meta = fs::symlink_metadata(source_root).map_err(|source| SchemaError::Io {
            path: source_root.to_path_buf(),
            source,
        })?;
        if !root_meta.file_type().is_dir() {
            return Err(SchemaError::InvalidRun(format!(
                "source root `{}` is not a directory",
                source_root.display()
            )));
        }
        let canonical_root = fs::canonicalize(source_root).map_err(|source| SchemaError::Io {
            path: source_root.to_path_buf(),
            source,
        })?;

        let now = Utc::now();
        let ts = now.format("%Y%m%dT%H%M%SZ").to_string();
        let seq = RUN_COUNTER.fetch_add(1, Ordering::Relaxed);
        let seed = format!(
            "{}:{}:{}:{}",
            ts,
            now.timestamp_subsec_nanos(),
            std::process::id(),
            seq
        );
        let short_id = &sha256_bytes(seed.as_bytes())[..8];
        let run_dir = canonical_root
            .join("build")
            .join("contracts")
            .join("runs")
            .join(format!("{ts}-{short_id}"));
        Self::create_at(&run_dir, &canonical_root, command)
    }

    /// Create a fresh run directory at an explicit path strictly beneath `<source_root>/build/`.
    pub fn create_at(
        run_dir: &Path,
        source_root: &Path,
        command: impl Into<String>,
    ) -> Result<Self, SchemaError> {
        reject_symlink_ancestors(source_root, None)?;
        let root_meta = fs::symlink_metadata(source_root).map_err(|source| SchemaError::Io {
            path: source_root.to_path_buf(),
            source,
        })?;
        if !root_meta.file_type().is_dir() {
            return Err(SchemaError::InvalidRun(format!(
                "source root `{}` is not a directory",
                source_root.display()
            )));
        }

        let build_dir = source_root.join("build");
        if let Ok(meta) = fs::symlink_metadata(&build_dir) {
            if meta.file_type().is_symlink() {
                return Err(SchemaError::SymlinkRejected { path: build_dir });
            }
            if !meta.file_type().is_dir() {
                return Err(SchemaError::InvalidRun(format!(
                    "`{}` exists and is not a directory",
                    build_dir.display()
                )));
            }
        }

        reject_symlink_ancestors(run_dir, None)?;
        let canonical_root = fs::canonicalize(source_root).map_err(|source| SchemaError::Io {
            path: source_root.to_path_buf(),
            source,
        })?;
        let canonical_build = canonical_root.join("build");

        // Resolve run_dir cleanly without double-joining when both source_root and run_dir are relative.
        let normalized_run_dir = if run_dir.is_absolute() {
            run_dir.to_path_buf()
        } else if let Ok(stripped) = run_dir.strip_prefix(source_root) {
            canonical_root.join(stripped)
        } else {
            canonical_root.join(run_dir)
        };
        reject_symlink_ancestors(&normalized_run_dir, None)?;
        if normalized_run_dir == canonical_build
            || !normalized_run_dir.starts_with(&canonical_build)
        {
            return Err(SchemaError::InvalidRun(format!(
                "run directory `{}` must be strictly beneath `{}`",
                normalized_run_dir.display(),
                canonical_build.display()
            )));
        }

        if let Some(parent) = normalized_run_dir.parent() {
            ensure_non_symlink_dir(parent)?;
        }
        // Fail closed if directory already exists (atomic mkdir).
        if fs::symlink_metadata(&normalized_run_dir).is_ok() {
            return Err(SchemaError::InvalidRun(format!(
                "run directory `{}` already exists; runs require a fresh directory",
                normalized_run_dir.display()
            )));
        }
        fs::create_dir(&normalized_run_dir).map_err(|source| SchemaError::Io {
            path: normalized_run_dir.clone(),
            source,
        })?;

        let manifest = RunManifest {
            schema_version: RUN_SCHEMA_VERSION,
            kind: RUN_KIND.to_string(),
            command: command.into(),
            source_root: canonical_root.display().to_string(),
            state: RunState::Running,
            started: Utc::now().to_rfc3339(),
            finished: None,
            exit_code: None,
            diagnostic: None,
            artifacts: BTreeMap::new(),
            terminal_seal: None,
        };

        let mgr = Self {
            directory: normalized_run_dir,
            manifest,
        };
        mgr.save()?;
        Ok(mgr)
    }

    /// Return the path to the run directory.
    pub fn directory(&self) -> &Path {
        &self.directory
    }

    /// Return a reference to the current manifest.
    pub fn manifest(&self) -> &RunManifest {
        &self.manifest
    }

    fn save(&self) -> Result<(), SchemaError> {
        // RunManifest and its artifacts map already serialize in sorted order.
        // Avoid copying every prior artifact into a Value on each checkpoint.
        let mut text = serde_json::to_string_pretty(&self.manifest)?;
        text.push('\n');
        atomic_write_text(&self.directory.join(RUN_MANIFEST_FILENAME), &text)
    }

    /// Write a JSON artifact into the run directory, record its SHA-256 digest,
    /// and persist `run.json` atomically.
    pub fn add_artifact<T: Serialize + ?Sized>(
        &mut self,
        name: &str,
        value: &T,
    ) -> Result<PathBuf, SchemaError> {
        if self.manifest.state != RunState::Running {
            return Err(SchemaError::InvalidRun(
                "cannot add artifacts after run termination".to_string(),
            ));
        }
        if !is_valid_artifact_filename(name) {
            return Err(SchemaError::InvalidRun(format!(
                "invalid run artifact filename `{name}` (must be a local `.json` filename other than `run.json`)"
            )));
        }
        let target = self.directory.join(name);
        if fs::symlink_metadata(&target).is_ok() {
            return Err(SchemaError::InvalidRun(format!(
                "artifact `{name}` already exists in run directory"
            )));
        }
        atomic_write_json(&target, value)?;
        let digest = sha256_file(&target)?;
        self.manifest.artifacts.insert(name.to_string(), digest);
        self.save()?;
        Ok(target)
    }

    /// Atomically seal the run as `completed` with a cryptographic `terminal_seal`.
    pub fn finish(&mut self, exit_code: ExitCode) -> Result<(), SchemaError> {
        if self.manifest.state != RunState::Running {
            return Err(SchemaError::InvalidRun(
                "cannot finish a run that is no longer in `running` state".to_string(),
            ));
        }
        if !matches!(
            exit_code,
            ExitCode::Pass | ExitCode::GateFailed | ExitCode::ToolOrIntegrityError
        ) {
            return Err(SchemaError::InvalidRun(format!(
                "completed run exit_code must be 0, 1, or 2 (got {})",
                exit_code.as_i32()
            )));
        }
        if self.manifest.artifacts.is_empty() {
            return Err(SchemaError::InvalidRun(
                "cannot seal a completed run with zero artifacts".to_string(),
            ));
        }
        self.manifest.state = RunState::Completed;
        self.manifest.exit_code = Some(exit_code.as_i32());
        self.manifest.finished = Some(Utc::now().to_rfc3339());
        self.manifest.diagnostic = None;
        self.manifest.terminal_seal = Some(compute_terminal_seal(&self.manifest)?);
        self.save()
    }

    /// Record an `interrupted` or `tool-error` terminal state WITHOUT a `terminal_seal`.
    pub fn fail(
        &mut self,
        diagnostic: impl Into<String>,
        interrupted: bool,
    ) -> Result<(), SchemaError> {
        self.manifest.terminal_seal = None;
        self.manifest.state = if interrupted {
            RunState::Interrupted
        } else {
            RunState::ToolError
        };
        self.manifest.exit_code = Some(if interrupted {
            ExitCode::Interrupted.as_i32()
        } else {
            ExitCode::ToolOrIntegrityError.as_i32()
        });
        self.manifest.diagnostic = Some(diagnostic.into());
        self.manifest.finished = Some(Utc::now().to_rfc3339());
        self.save()
    }
}

/// Verified, sealed run loaded from disk.
#[derive(Debug, Clone)]
pub struct ValidatedRun {
    pub directory: PathBuf,
    pub manifest: RunManifest,
    pub artifacts: BTreeMap<String, Value>,
}

/// Load and parse `run.json` without requiring `completed` state (still refusing symlinks).
pub fn load_run_manifest(run_dir: &Path) -> Result<RunManifest, SchemaError> {
    reject_symlink_ancestors(run_dir, None)?;
    let dir_meta = fs::symlink_metadata(run_dir).map_err(|source| SchemaError::Io {
        path: run_dir.to_path_buf(),
        source,
    })?;
    if !dir_meta.file_type().is_dir() {
        return Err(SchemaError::InvalidRun(format!(
            "run path `{}` is not a directory",
            run_dir.display()
        )));
    }
    let manifest_path = run_dir.join(RUN_MANIFEST_FILENAME);
    let text = read_regular_to_string(&manifest_path)?;
    let manifest: RunManifest = serde_json::from_str(&text)?;
    if manifest.schema_version != RUN_SCHEMA_VERSION || manifest.kind != RUN_KIND {
        return Err(SchemaError::InvalidRun(format!(
            "requires schema_version={} and kind={:?}",
            RUN_SCHEMA_VERSION, RUN_KIND
        )));
    }
    Ok(manifest)
}

/// Validate a sealed completed run fail-closed, verifying:
/// 1. No symlinks in `run_dir`, `run.json`, or any artifact.
/// 2. `state == completed`, valid `exit_code` (`0`/`1`/`2`), non-empty `finished`,
///    and at least one artifact.
/// 3. Exact cryptographic match of `terminal_seal`.
/// 4. Exact SHA-256 match and valid JSON object structure for every listed artifact.
pub fn validate_run_seal(run_dir: &Path) -> Result<ValidatedRun, SchemaError> {
    validate_run_seal_with_bytes(run_dir, |_| false).map(|(run, _)| run)
}

/// Original bytes of sealed artifacts, keyed by the exact artifact filename.
pub type RunArtifactBytes = BTreeMap<String, Vec<u8>>;

/// Validate the entire run as in [`validate_run_seal`]. When `retain_bytes`
/// selects the sealed manifest, also return the exact buffers hashed and
/// parsed during validation. No artifact data is returned on failure.
pub fn validate_run_seal_with_bytes(
    run_dir: &Path,
    retain_bytes: impl FnOnce(&RunManifest) -> bool,
) -> Result<(ValidatedRun, RunArtifactBytes), SchemaError> {
    let manifest = load_run_manifest(run_dir)?;

    match manifest.state {
        RunState::Running => {
            return Err(SchemaError::RunSealMismatch(
                "run is still in `running` state (unsealed/incomplete)".to_string(),
            ));
        }
        RunState::Interrupted => {
            return Err(SchemaError::RunSealMismatch(
                "run was `interrupted` and cannot be presented as a sealed completed run"
                    .to_string(),
            ));
        }
        RunState::ToolError => {
            return Err(SchemaError::RunSealMismatch(
                "run terminated with `tool-error` and cannot be presented as a sealed completed run"
                    .to_string(),
            ));
        }
        RunState::Completed => {}
    }

    match manifest.exit_code {
        Some(0..=2) => {}
        other => {
            return Err(SchemaError::RunSealMismatch(format!(
                "completed run has invalid exit_code: {other:?}"
            )));
        }
    }

    if manifest.diagnostic.is_some() {
        return Err(SchemaError::RunSealMismatch(
            "completed run must not carry a `diagnostic` error field".to_string(),
        ));
    }

    if manifest
        .finished
        .as_deref()
        .map(str::trim)
        .unwrap_or("")
        .is_empty()
    {
        return Err(SchemaError::RunSealMismatch(
            "completed run lacks a `finished` timestamp".to_string(),
        ));
    }

    if manifest.artifacts.is_empty() {
        return Err(SchemaError::RunSealMismatch(
            "completed run contains no artifacts".to_string(),
        ));
    }

    let seal = manifest.terminal_seal.as_deref().ok_or_else(|| {
        SchemaError::RunSealMismatch("completed run is missing `terminal_seal`".to_string())
    })?;
    if !is_valid_sha256_hex(seal) {
        return Err(SchemaError::RunSealMismatch(
            "completed run `terminal_seal` is not a valid 64-hex SHA-256 digest".to_string(),
        ));
    }
    let expected_seal = compute_terminal_seal(&manifest)?;
    if seal != expected_seal {
        return Err(SchemaError::RunSealMismatch(format!(
            "terminal_seal mismatch: manifest has `{seal}`, expected `{expected_seal}`"
        )));
    }

    let retain_bytes = retain_bytes(&manifest);
    let mut raw = BTreeMap::new();
    let mut artifacts = BTreeMap::new();
    for (name, expected_digest) in &manifest.artifacts {
        if !is_valid_artifact_filename(name) {
            return Err(SchemaError::RunSealMismatch(format!(
                "invalid artifact filename `{name}` in run manifest"
            )));
        }
        if !is_valid_sha256_hex(expected_digest) {
            return Err(SchemaError::RunSealMismatch(format!(
                "artifact `{name}` has invalid SHA-256 digest `{expected_digest}`"
            )));
        }
        let artifact_path = run_dir.join(name);
        // Single read: hash and parse from the exact same bytes (no double-open TOCTOU).
        let bytes = read_regular_bytes(&artifact_path)?;
        let actual_digest = sha256_bytes(&bytes);
        if actual_digest != *expected_digest {
            return Err(SchemaError::RunSealMismatch(format!(
                "artifact `{name}` digest mismatch: expected `{expected_digest}`, got `{actual_digest}`"
            )));
        }
        let parsed: Value = serde_json::from_slice(&bytes)?;
        if !parsed.is_object() {
            return Err(SchemaError::RunSealMismatch(format!(
                "artifact `{name}` must be a JSON object"
            )));
        }
        if retain_bytes {
            raw.insert(name.clone(), bytes);
        }
        artifacts.insert(name.clone(), parsed);
    }

    let run = ValidatedRun {
        directory: run_dir.to_path_buf(),
        manifest,
        artifacts,
    };
    Ok((run, raw))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::to_pretty_canonical_json_string;

    #[test]
    fn every_manifest_checkpoint_matches_canonical_bytes() {
        let root = tempfile::tempdir().unwrap();
        let check = |run: &RunManager| {
            let expected = to_pretty_canonical_json_string(run.manifest()).unwrap();
            let actual = fs::read(run.directory().join(RUN_MANIFEST_FILENAME)).unwrap();
            assert_eq!(actual, expected.as_bytes());
            assert_eq!(load_run_manifest(run.directory()).unwrap(), *run.manifest());
        };

        let mut run = RunManager::create_fresh(root.path(), "inventory \"π\"").unwrap();
        check(&run);
        for name in ["z.json", "β.json", "a.json"] {
            run.add_artifact(name, &serde_json::json!({"name":name}))
                .unwrap();
            check(&run);
        }
        run.finish(ExitCode::Pass).unwrap();
        check(&run);
        validate_run_seal(run.directory()).unwrap();

        for interrupted in [false, true] {
            let mut run = RunManager::create_fresh(root.path(), "inventory").unwrap();
            run.fail("failed\n\"π\"\\", interrupted).unwrap();
            check(&run);
        }
    }
}
