//! Fail-closed dual-kernel `antt` + `antt-core --kernel both` staged runner
//! and deterministic replayable `AnTTReceipt`.

use contracts_schema::{
    atomic_write_text, canonical_json_sha256, is_normalized_relpath, is_valid_sha256_hex,
    reject_symlink_ancestors, sha256_bytes, sha256_file, to_pretty_canonical_json_string,
};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};
use tempfile::TempDir;

use crate::auditor::require_constructive_source;
use crate::error::AnTTError;
use crate::library::find_library;
use crate::oantt::{inspect_oantt_cache_dir, is_safe_module_name};
use crate::parser::{
    parse_antt_check_output, parse_antt_core_output, validate_no_forbidden_flags,
    AnTTCheckSummary, AnTTCoreSummary,
};

/// Schema version for `AnTTReceipt`.
pub const ANTT_RECEIPT_SCHEMA_VERSION: u32 = 1;

/// Receipt kind identifier.
pub const ANTT_RECEIPT_KIND: &str = "antt-dual-kernel-receipt";

#[derive(Debug, Clone)]
struct CachedToolIdentity {
    antt_bin: PathBuf,
    antt_core_bin: PathBuf,
    identity: AnTTToolIdentity,
}

/// Resolved host or container AnTT toolchain binaries and standard library root.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnTTToolchain {
    pub antt_bin: PathBuf,
    pub antt_core_bin: PathBuf,
    pub antt_root: PathBuf,
    pub jobs: usize,
    pub timeout_secs: u64,
    #[serde(skip, default)]
    probed_identity: Arc<OnceLock<CachedToolIdentity>>,
}

impl PartialEq for AnTTToolchain {
    fn eq(&self, other: &Self) -> bool {
        self.antt_bin == other.antt_bin
            && self.antt_core_bin == other.antt_core_bin
            && self.antt_root == other.antt_root
            && self.jobs == other.jobs
            && self.timeout_secs == other.timeout_secs
    }
}

impl Eq for AnTTToolchain {}

fn find_on_path(bin: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

impl AnTTToolchain {
    /// Discover `antt`, `antt-core`, and `antt_root` from environment variables,
    /// `PATH`, or standard container locations (`/opt/rattle/...`).
    pub fn discover() -> Result<Self, AnTTError> {
        let antt_bin = std::env::var_os("ANTT_BIN")
            .map(PathBuf::from)
            .or_else(|| find_on_path("antt"))
            .or_else(|| {
                let p = PathBuf::from("/opt/rattle/rattle/build/cargo/release/antt");
                p.is_file().then_some(p)
            })
            .ok_or_else(|| {
                AnTTError::Toolchain(
                    "unable to locate `antt` binary (set ANTT_BIN or run inside toolchain container)"
                        .to_string(),
                )
            })?;

        let antt_core_bin = std::env::var_os("ANTT_CORE_BIN")
            .map(PathBuf::from)
            .or_else(|| find_on_path("antt-core"))
            .or_else(|| {
                let p = PathBuf::from("/usr/local/bin/antt-core");
                p.is_file().then_some(p)
            })
            .ok_or_else(|| {
                AnTTError::Toolchain(
                    "unable to locate `antt-core` binary (set ANTT_CORE_BIN or run inside toolchain container)"
                        .to_string(),
                )
            })?;

        let antt_root = std::env::var_os("ANTT_ROOT")
            .map(PathBuf::from)
            .or_else(|| {
                let p = PathBuf::from("/opt/rattle/antt");
                p.is_dir().then_some(p)
            })
            .ok_or_else(|| {
                AnTTError::Toolchain(
                    "unable to locate `antt` standard library root (set ANTT_ROOT or run inside toolchain container)"
                        .to_string(),
                )
            })?;

        Ok(Self {
            antt_bin,
            antt_core_bin,
            antt_root,
            jobs: 1,
            timeout_secs: 300,
            probed_identity: Arc::new(OnceLock::new()),
        })
    }

    /// Construct an explicit toolchain configuration (useful for tests or explicit CLI flags).
    pub fn explicit(antt_bin: PathBuf, antt_core_bin: PathBuf, antt_root: PathBuf) -> Self {
        Self {
            antt_bin,
            antt_core_bin,
            antt_root,
            jobs: 1,
            timeout_secs: 300,
            probed_identity: Arc::new(OnceLock::new()),
        }
    }

    /// Hash `antt` and `antt-core` and probe `antt --version`, caching the validated
    /// identity once per `AnTTToolchain` instance while verifying the binary paths
    /// have not been mutated since probing.
    pub fn probe_tool_identity(&self) -> Result<AnTTToolIdentity, AnTTError> {
        if let Some(cached) = self.probed_identity.get() {
            if cached.antt_bin == self.antt_bin && cached.antt_core_bin == self.antt_core_bin {
                return Ok(cached.identity.clone());
            }
        }

        let antt_sha256 = sha256_file(&self.antt_bin)?;
        let antt_core_sha256 = sha256_file(&self.antt_core_bin)?;

        let out = Command::new(&self.antt_bin)
            .arg("--version")
            .env("TERM", "dumb")
            .output()
            .map_err(|source| AnTTError::Io {
                path: self.antt_bin.clone(),
                source,
            })?;
        let ver_text = String::from_utf8_lossy(&out.stdout);
        let antt_version = ver_text
            .lines()
            .find(|l| !l.trim().is_empty())
            .map(|l| l.trim().to_string())
            .unwrap_or_else(|| "unknown".to_string());

        let identity = AnTTToolIdentity {
            antt_version,
            antt_sha256,
            antt_core_sha256,
        };
        let _ = self.probed_identity.set(CachedToolIdentity {
            antt_bin: self.antt_bin.clone(),
            antt_core_bin: self.antt_core_bin.clone(),
            identity: identity.clone(),
        });
        Ok(identity)
    }

    /// Return the path to `<antt_root>/lib`.
    pub fn std_lib_dir(&self) -> PathBuf {
        self.antt_root.join("lib")
    }

    /// Canonical manifest staged for this exact project and mount configuration.
    pub fn project_manifest(&self, input: &AnTTProjectInput) -> Result<String, AnTTError> {
        let mut mounts = BTreeMap::new();
        mounts.insert(
            "std".to_string(),
            self.std_lib_dir().display().to_string(),
        );
        mounts.insert(
            "native".to_string(),
            self.native_lib_dir().display().to_string(),
        );
        for (name, path) in &input.extra_mounts {
            mounts.insert(name.clone(), path.display().to_string());
        }

        let mut project_json_obj = serde_json::Map::new();
        project_json_obj.insert(
            "name".to_string(),
            serde_json::Value::String(input.project_name.clone()),
        );
        project_json_obj.insert(
            "src".to_string(),
            serde_json::Value::String("src".to_string()),
        );
        if !input.native_extensions.is_empty() {
            project_json_obj.insert(
                "native-extensions".to_string(),
                serde_json::Value::Array(
                    input
                        .native_extensions
                        .iter()
                        .map(|s| serde_json::Value::String(s.clone()))
                        .collect(),
                ),
            );
        }
        project_json_obj.insert(
            "mounts".to_string(),
            serde_json::to_value(&mounts)?,
        );
        Ok(to_pretty_canonical_json_string(&project_json_obj)?)
    }

    /// Return the path to `<antt_root>/lib/native`.
    pub fn native_lib_dir(&self) -> PathBuf {
        self.antt_root.join("lib").join("native")
    }
}

/// Specification of a self-contained AnTT verification project to stage and verify.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnTTProjectInput {
    pub project_name: String,
    /// Project-relative paths beneath `src/`, e.g. `"src/Scalar.antt"`, `"src/Lib.antt"`.
    pub files: BTreeMap<String, String>,
    /// Packaged library IDs included in `files` (for SHA-256 pinning in the receipt).
    pub packaged_libraries: Vec<String>,
    /// Fully qualified theorem names to display & check for `axioms: none` via `--show`.
    pub shown_theorems: Vec<String>,
    /// Native extensions enabled (typically `["nat"]`).
    pub native_extensions: Vec<String>,
    /// Optional additional library mounts beyond `std` and `native`.
    pub extra_mounts: BTreeMap<String, PathBuf>,
}

impl AnTTProjectInput {
    /// Construct a new project input with default `["nat"]` native extension.
    pub fn new(project_name: impl Into<String>) -> Self {
        Self {
            project_name: project_name.into(),
            files: BTreeMap::new(),
            packaged_libraries: Vec::new(),
            shown_theorems: Vec::new(),
            native_extensions: vec!["nat".to_string()],
            extra_mounts: BTreeMap::new(),
        }
    }

    /// Insert an `.antt` file at a project-relative path (e.g. `"src/Lib.antt"`).
    pub fn add_file(&mut self, rel_path: impl Into<String>, content: impl Into<String>) -> &mut Self {
        self.files.insert(rel_path.into(), content.into());
        self
    }

    /// Include a packaged `.antt` library verbatim under `src/<ModuleName>.antt`.
    pub fn add_packaged_library(&mut self, library_id: &str) -> Result<&mut Self, AnTTError> {
        let lib = find_library(library_id).ok_or_else(|| {
            AnTTError::LibraryError(format!("unknown packaged library `{library_id}`"))
        })?;
        let rel = format!("src/{}.antt", lib.module_name);
        self.files.insert(rel, lib.content.to_string());
        if !self.packaged_libraries.iter().any(|id| id == library_id) {
            self.packaged_libraries.push(library_id.to_string());
        }
        Ok(self)
    }

    /// Include a packaged `.antt` library under a custom filename beneath `src/` (e.g., `ScalarLifetime.antt`).
    pub fn add_packaged_library_as(
        &mut self,
        library_id: &str,
        rel_path: impl Into<String>,
    ) -> Result<&mut Self, AnTTError> {
        let lib = find_library(library_id).ok_or_else(|| {
            AnTTError::LibraryError(format!("unknown packaged library `{library_id}`"))
        })?;
        self.files.insert(rel_path.into(), lib.content.to_string());
        if !self.packaged_libraries.iter().any(|id| id == library_id) {
            self.packaged_libraries.push(library_id.to_string());
        }
        Ok(self)
    }

    /// Content hashes of the packaged libraries identified by the project.
    pub fn library_digests(&self) -> Result<BTreeMap<String, String>, AnTTError> {
        let mut library_digests = BTreeMap::new();
        for lib_id in &self.packaged_libraries {
            let lib = find_library(lib_id).ok_or_else(|| {
                AnTTError::LibraryError(format!(
                    "unknown packaged library `{lib_id}` in AnTTProjectInput"
                ))
            })?;
            library_digests.insert(lib_id.clone(), sha256_bytes(lib.content.as_bytes()));
        }
        Ok(library_digests)
    }

    /// Add a fully qualified theorem name to inspect via `antt-core --show`.
    pub fn show_theorem(&mut self, theorem: impl Into<String>) -> &mut Self {
        self.shown_theorems.push(theorem.into());
        self
    }
}

/// Cryptographic identity of the invoked `antt` and `antt-core` binaries.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnTTToolIdentity {
    pub antt_version: String,
    pub antt_sha256: String,
    pub antt_core_sha256: String,
}

/// Per-`.oantt` artifact digest and axiom/hole count recorded in `AnTTReceipt`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OanttReceiptEntry {
    pub module: String,
    pub format_version: u32,
    pub sha256: String,
    pub body_len: usize,
    pub axioms_count: usize,
    pub holes_count: usize,
    pub refused_count: usize,
}

/// Terminal dual-kernel verdict recorded in `AnTTReceipt`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DualKernelVerdict {
    Passed,
    Rejected,
    ToolError,
}

/// Deterministic, canonical JSON receipt produced by `AnTTRunner::verify_project`.
///
/// Custom `Deserialize` fails closed if `allow_axioms_used: true` or `allow_holes_used: true`
/// appears on the wire.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AnTTReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub project_name: String,
    pub allow_axioms_used: bool,
    pub allow_holes_used: bool,
    pub native_extensions: Vec<String>,
    pub input_digests: BTreeMap<String, String>,
    pub library_digests: BTreeMap<String, String>,
    pub oantt_digests: BTreeMap<String, OanttReceiptEntry>,
    pub tools: AnTTToolIdentity,
    pub elaboration: AnTTCheckSummary,
    pub dual_kernel: AnTTCoreSummary,
    pub verdict: DualKernelVerdict,
    pub receipt_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AnTTReceiptWire {
    schema_version: u32,
    kind: String,
    project_name: String,
    allow_axioms_used: bool,
    allow_holes_used: bool,
    native_extensions: Vec<String>,
    input_digests: BTreeMap<String, String>,
    library_digests: BTreeMap<String, String>,
    oantt_digests: BTreeMap<String, OanttReceiptEntry>,
    tools: AnTTToolIdentity,
    elaboration: AnTTCheckSummary,
    dual_kernel: AnTTCoreSummary,
    verdict: DualKernelVerdict,
    receipt_sha256: String,
}

impl<'de> Deserialize<'de> for AnTTReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = AnTTReceiptWire::deserialize(deserializer)?;
        if raw.allow_axioms_used {
            return Err(serde::de::Error::custom(
                "AnTTReceipt.allow_axioms_used must strictly be false",
            ));
        }
        if raw.allow_holes_used {
            return Err(serde::de::Error::custom(
                "AnTTReceipt.allow_holes_used must strictly be false",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            kind: raw.kind,
            project_name: raw.project_name,
            allow_axioms_used: raw.allow_axioms_used,
            allow_holes_used: raw.allow_holes_used,
            native_extensions: raw.native_extensions,
            input_digests: raw.input_digests,
            library_digests: raw.library_digests,
            oantt_digests: raw.oantt_digests,
            tools: raw.tools,
            elaboration: raw.elaboration,
            dual_kernel: raw.dual_kernel,
            verdict: raw.verdict,
            receipt_sha256: raw.receipt_sha256,
        })
    }
}

#[derive(Serialize)]
struct ReceiptSealPayload<'a> {
    allow_axioms_used: bool,
    allow_holes_used: bool,
    dual_kernel: &'a AnTTCoreSummary,
    elaboration: &'a AnTTCheckSummary,
    input_digests: &'a BTreeMap<String, String>,
    kind: &'a str,
    library_digests: &'a BTreeMap<String, String>,
    native_extensions: &'a [String],
    oantt_digests: &'a BTreeMap<String, OanttReceiptEntry>,
    project_name: &'a str,
    schema_version: u32,
    tools: &'a AnTTToolIdentity,
    verdict: DualKernelVerdict,
}

impl AnTTReceipt {
    /// Compute the deterministic canonical SHA-256 of the receipt payload.
    pub fn compute_sha256(&self) -> Result<String, AnTTError> {
        let payload = ReceiptSealPayload {
            allow_axioms_used: self.allow_axioms_used,
            allow_holes_used: self.allow_holes_used,
            dual_kernel: &self.dual_kernel,
            elaboration: &self.elaboration,
            input_digests: &self.input_digests,
            kind: &self.kind,
            library_digests: &self.library_digests,
            native_extensions: &self.native_extensions,
            oantt_digests: &self.oantt_digests,
            project_name: &self.project_name,
            schema_version: self.schema_version,
            tools: &self.tools,
            verdict: self.verdict,
        };
        Ok(canonical_json_sha256(&payload)?)
    }

    /// Re-validate every fail-closed invariant of a deserialized or produced `AnTTReceipt`.
    pub fn verify_integrity(&self) -> Result<(), AnTTError> {
        self.validate_header()?;
        let expected = self.compute_sha256()?;
        if self.receipt_sha256 != expected {
            return Err(AnTTError::ReceiptIntegrity(format!(
                "receipt_sha256 mismatch: expected `{expected}`, got `{}`",
                self.receipt_sha256
            )));
        }
        self.validate_payload()
    }

    // Only a freshly produced receipt can use its just-computed seal.
    fn seal(mut self) -> Result<Self, AnTTError> {
        self.receipt_sha256 = self.compute_sha256()?;
        self.validate_header()?;
        self.validate_payload()?;
        Ok(self)
    }

    fn validate_header(&self) -> Result<(), AnTTError> {
        if self.schema_version != ANTT_RECEIPT_SCHEMA_VERSION || self.kind != ANTT_RECEIPT_KIND {
            return Err(AnTTError::ReceiptIntegrity(
                "invalid AnTTReceipt schema_version or kind".to_string(),
            ));
        }
        if self.allow_axioms_used {
            return Err(AnTTError::ReceiptIntegrity(
                "allow_axioms_used must strictly be false".to_string(),
            ));
        }
        if self.allow_holes_used {
            return Err(AnTTError::ReceiptIntegrity(
                "allow_holes_used must strictly be false".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.receipt_sha256) {
            return Err(AnTTError::ReceiptIntegrity(
                "receipt_sha256 is not a valid lowercase 64-hex SHA-256 digest".to_string(),
            ));
        }
        Ok(())
    }

    fn validate_payload(&self) -> Result<(), AnTTError> {
        if !is_valid_sha256_hex(&self.tools.antt_sha256)
            || !is_valid_sha256_hex(&self.tools.antt_core_sha256)
        {
            return Err(AnTTError::ReceiptIntegrity(
                "tools.antt_sha256 and tools.antt_core_sha256 must be valid lowercase 64-hex SHA-256 digests"
                    .to_string(),
            ));
        }
        for (path, digest) in &self.input_digests {
            if !is_valid_sha256_hex(digest) {
                return Err(AnTTError::ReceiptIntegrity(format!(
                    "input_digests[`{path}`] is not a valid SHA-256 hex digest"
                )));
            }
        }
        for (lib_id, digest) in &self.library_digests {
            if !is_valid_sha256_hex(digest) {
                return Err(AnTTError::ReceiptIntegrity(format!(
                    "library_digests[`{lib_id}`] is not a valid SHA-256 hex digest"
                )));
            }
        }
        for (name, entry) in &self.oantt_digests {
            if !is_valid_sha256_hex(&entry.sha256) {
                return Err(AnTTError::ReceiptIntegrity(format!(
                    "oantt_digests[`{name}`].sha256 is not a valid SHA-256 hex digest"
                )));
            }
        }

        if self.verdict == DualKernelVerdict::Passed {
            if self.elaboration.modules_checked == 0
                || self.elaboration.declarations_admitted == 0
                || self.elaboration.declarations_rejected != 0
                || self.elaboration.declarations_with_holes != 0
                || self.elaboration.exit_code != 0
            {
                return Err(AnTTError::ReceiptIntegrity(
                    "passed receipt requires modules_checked > 0, declarations_admitted > 0, 0 rejected, 0 holes, exit 0"
                        .to_string(),
                ));
            }
            if self.elaboration.modules.len() != self.elaboration.modules_checked {
                return Err(AnTTError::ReceiptIntegrity(format!(
                    "elaboration.modules length ({}) disagrees with modules_checked ({})",
                    self.elaboration.modules.len(),
                    self.elaboration.modules_checked
                )));
            }
            let mut sum_admitted = 0u64;
            for m in &self.elaboration.modules {
                if m.rejected != 0 || m.with_holes != 0 {
                    return Err(AnTTError::ReceiptIntegrity(format!(
                        "elaboration module `{}` has non-zero rejected ({}) or holes ({})",
                        m.path, m.rejected, m.with_holes
                    )));
                }
                sum_admitted = sum_admitted.saturating_add(m.admitted);
            }
            if sum_admitted != self.elaboration.declarations_admitted {
                return Err(AnTTError::ReceiptIntegrity(format!(
                    "elaboration.declarations_admitted ({}) disagrees with sum of module counts ({sum_admitted})",
                    self.elaboration.declarations_admitted
                )));
            }
            if !self.dual_kernel.saw_kernel_new
                || !self.dual_kernel.saw_kernel_proved
                || !self.dual_kernel.terminal_passed
                || self.dual_kernel.items_checked == 0
                || self.dual_kernel.exit_code != 0
            {
                return Err(AnTTError::ReceiptIntegrity(
                    "passed receipt lacks both kernels, items_checked > 0, exit 0, or terminal `passed`"
                        .to_string(),
                ));
            }
            if !self.dual_kernel.shown_theorems.is_empty()
                && self.dual_kernel.axioms_none_count < self.dual_kernel.shown_theorems.len()
            {
                return Err(AnTTError::ReceiptIntegrity(
                    "passed receipt lacks `axioms: none` for all shown theorems".to_string(),
                ));
            }
            if self.oantt_digests.is_empty() {
                return Err(AnTTError::ReceiptIntegrity(
                    "passed receipt contains zero inspected .oantt artifacts".to_string(),
                ));
            }
            for (name, entry) in &self.oantt_digests {
                if entry.axioms_count != 0 || entry.holes_count != 0 || entry.refused_count != 0 {
                    return Err(AnTTError::ReceiptIntegrity(format!(
                        "passed receipt .oantt `{name}` has non-zero axioms/holes/refused counts"
                    )));
                }
            }
        }
        Ok(())
    }

    /// Render the receipt as deterministic pretty canonical JSON.
    pub fn to_canonical_json(&self) -> Result<String, AnTTError> {
        Ok(to_pretty_canonical_json_string(self)?)
    }
}

/// Captured subprocess execution result.
#[derive(Debug, Clone)]
pub struct IsolatedProcessOutput {
    pub exit_code: Option<i32>,
    pub stdout: String,
    pub stderr: String,
    pub timed_out: bool,
}

pub(crate) type ProcessOutput = IsolatedProcessOutput;

/// Enable Linux `PR_SET_CHILD_SUBREAPER` on the current process so orphaned
/// descendant processes spawned by proof tools or Bazel are reparented here
/// rather than escaping to PID 1. No-op on non-Linux targets.
pub fn enable_child_subreaper() -> Result<(), AnTTError> {
    #[cfg(target_os = "linux")]
    {
        // SAFETY: `prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0)` is a documented
        // Linux syscall taking only integer arguments and returning 0 or -1.
        let rc = unsafe { libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) };
        if rc != 0 {
            return Err(AnTTError::Toolchain(format!(
                "prctl(PR_SET_CHILD_SUBREAPER) failed: {}",
                std::io::Error::last_os_error()
            )));
        }
    }
    Ok(())
}

#[cfg(unix)]
fn terminate_process_group(child: &mut std::process::Child) {
    let pid = child.id() as libc::pid_t;
    if pid > 0 {
        // SAFETY: Child was placed into its own session/process group via
        // `setsid()` in `pre_exec`, so `pgid == pid`. Sending `SIGKILL` to
        // that process group terminates the child and all of its descendants.
        unsafe {
            let _ = libc::killpg(pid, libc::SIGKILL);
        }
    }
    let _ = child.kill();
}

#[cfg(not(unix))]
fn terminate_process_group(child: &mut std::process::Child) {
    let _ = child.kill();
}

fn decode_output(bytes: Vec<u8>) -> String {
    match String::from_utf8_lossy(&bytes) {
        Cow::Borrowed(text) if std::ptr::eq(text.as_bytes(), bytes.as_slice()) => {
            // SAFETY: The entire unchanged allocation is the byte slice of a valid str.
            unsafe { String::from_utf8_unchecked(bytes) }
        }
        decoded => decoded.into_owned(),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WaitState {
    Running,
    Exited,
    TimedOut,
}

enum WaitOutcome {
    Exited(Option<i32>),
    TimedOut,
}

#[cfg(target_os = "linux")]
fn try_wait_pidfd(
    child: &mut std::process::Child,
    program: &Path,
    timeout: Duration,
) -> Option<Result<WaitOutcome, AnTTError>> {
    let pid = child.id() as libc::pid_t;
    if pid <= 0 {
        return None;
    }
    // SAFETY: `pidfd_open(pid, 0)` is a Linux syscall returning a new fd or -1.
    let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0 as libc::c_uint) } as libc::c_int;
    if fd < 0 {
        return None;
    }
    struct OwnedFd(libc::c_int);
    impl Drop for OwnedFd {
        fn drop(&mut self) {
            // SAFETY: `self.0` is an owned file descriptor returned by `pidfd_open`.
            unsafe {
                let _ = libc::close(self.0);
            }
        }
    }
    let _fd_guard = OwnedFd(fd);

    let deadline = Instant::now() + timeout;
    loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let timeout_ms: libc::c_int = if remaining.is_zero() {
            0
        } else {
            remaining.as_millis().clamp(1, i32::MAX as u128) as libc::c_int
        };
        let mut pfd = libc::pollfd {
            fd,
            events: libc::POLLIN,
            revents: 0,
        };
        // SAFETY: `pfd` points to a valid `pollfd` struct.
        let rc = unsafe { libc::poll(&mut pfd, 1, timeout_ms) };
        if rc > 0 {
            return Some(match child.wait() {
                Ok(status) => Ok(WaitOutcome::Exited(status.code())),
                Err(source) => {
                    terminate_process_group(child);
                    let _ = child.wait();
                    Err(AnTTError::Io {
                        path: program.to_path_buf(),
                        source,
                    })
                }
            });
        }
        if rc == 0 {
            if Instant::now() >= deadline {
                terminate_process_group(child);
                let _ = child.wait();
                return Some(Ok(WaitOutcome::TimedOut));
            }
            continue;
        }
        let err = std::io::Error::last_os_error();
        if err.kind() == std::io::ErrorKind::Interrupted {
            continue;
        }
        return None;
    }
}

#[cfg(unix)]
fn wait_with_watchdog(
    child: &mut std::process::Child,
    program: &Path,
    timeout: Duration,
) -> Result<WaitOutcome, AnTTError> {
    let pid = child.id() as libc::pid_t;
    let state = Arc::new((Mutex::new(WaitState::Running), Condvar::new()));
    let watchdog_state = Arc::clone(&state);
    let deadline = Instant::now() + timeout;

    let watchdog = std::thread::spawn(move || {
        let (lock, cvar) = &*watchdog_state;
        let mut guard = lock.lock().unwrap_or_else(|e| e.into_inner());
        while *guard == WaitState::Running {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                *guard = WaitState::TimedOut;
                if pid > 0 {
                    // SAFETY: Child was placed into its own session/process group via
                    // `setsid()`, so `pgid == pid`.
                    unsafe {
                        let _ = libc::killpg(pid, libc::SIGKILL);
                        let _ = libc::kill(pid, libc::SIGKILL);
                    }
                }
                break;
            }
            let (next_guard, _) = cvar
                .wait_timeout(guard, remaining)
                .unwrap_or_else(|e| e.into_inner());
            guard = next_guard;
        }
    });

    let wait_res = child.wait();
    let timed_out = {
        let (lock, cvar) = &*state;
        let mut guard = lock.lock().unwrap_or_else(|e| e.into_inner());
        let was_timed_out = *guard == WaitState::TimedOut;
        if *guard == WaitState::Running {
            *guard = WaitState::Exited;
            cvar.notify_one();
        }
        was_timed_out
    };
    let _ = watchdog.join();

    if timed_out {
        terminate_process_group(child);
        return Ok(WaitOutcome::TimedOut);
    }
    match wait_res {
        Ok(status) => Ok(WaitOutcome::Exited(status.code())),
        Err(source) => {
            terminate_process_group(child);
            let _ = child.wait();
            Err(AnTTError::Io {
                path: program.to_path_buf(),
                source,
            })
        }
    }
}

#[cfg(not(unix))]
fn wait_with_watchdog(
    child: &mut std::process::Child,
    program: &Path,
    timeout: Duration,
) -> Result<WaitOutcome, AnTTError> {
    let deadline = Instant::now() + timeout;
    loop {
        match child.try_wait() {
            Ok(Some(status)) => return Ok(WaitOutcome::Exited(status.code())),
            Ok(None) => {
                if Instant::now() >= deadline {
                    terminate_process_group(child);
                    let _ = child.wait();
                    return Ok(WaitOutcome::TimedOut);
                }
                std::thread::sleep(Duration::from_millis(1));
            }
            Err(source) => {
                terminate_process_group(child);
                let _ = child.wait();
                return Err(AnTTError::Io {
                    path: program.to_path_buf(),
                    source,
                });
            }
        }
    }
}

fn wait_child_with_timeout(
    child: &mut std::process::Child,
    program: &Path,
    timeout: Duration,
) -> Result<WaitOutcome, AnTTError> {
    #[cfg(target_os = "linux")]
    if let Some(res) = try_wait_pidfd(child, program, timeout) {
        return res;
    }
    wait_with_watchdog(child, program, timeout)
}

/// Execute an external command without a shell inside its own Unix session /
/// process group (`setsid`), enforcing a strict timeout and killing the entire
/// process group (`SIGKILL`) on timeout, error, or post-exit orphan cleanup.
pub fn run_command_isolated(
    program: &Path,
    args: &[String],
    cwd: &Path,
    env_overrides: &[(&str, String)],
    strip_antt_env: bool,
    timeout: Duration,
) -> Result<IsolatedProcessOutput, AnTTError> {
    let mut cmd = Command::new(program);
    if strip_antt_env {
        // Strip all inherited ANTT_* env vars so external cache/override state can never leak in.
        for (k, _) in std::env::vars() {
            if k.starts_with("ANTT_") {
                cmd.env_remove(&k);
            }
        }
    }
    cmd.args(args)
        .current_dir(cwd)
        .env("TERM", "dumb")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (k, v) in env_overrides {
        cmd.env(k, v);
    }

    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        // SAFETY: `libc::setsid()` is async-signal-safe per POSIX and places
        // the child in a dedicated session + process group (`pgid == pid`).
        unsafe {
            cmd.pre_exec(|| {
                if libc::setsid() == -1 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }

    let mut child = cmd.spawn().map_err(|source| AnTTError::Io {
        path: program.to_path_buf(),
        source,
    })?;

    // Drain stdout/stderr on dedicated threads so large outputs never deadlock the pipe.
    let mut child_stdout = child.stdout.take();
    let mut child_stderr = child.stderr.take();
    let stdout_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut out) = child_stdout {
            let _ = out.read_to_end(&mut buf);
        }
        buf
    });
    let stderr_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut err) = child_stderr {
            let _ = err.read_to_end(&mut buf);
        }
        buf
    });

    let (exit_code, timed_out) = match wait_child_with_timeout(&mut child, program, timeout)? {
        WaitOutcome::Exited(code) => (code, false),
        WaitOutcome::TimedOut => (None, true),
    };

    // Best-effort cleanup of any surviving descendant processes in the child's
    // session/process group so background helpers cannot leak or keep pipes open.
    #[cfg(unix)]
    {
        let pid = child.id() as libc::pid_t;
        if pid > 0 {
            // SAFETY: `pid` was the session leader created by `setsid()`.
            unsafe {
                let _ = libc::killpg(pid, libc::SIGKILL);
            }
        }
    }

    let stdout_bytes = stdout_handle.join().unwrap_or_default();
    let stderr_bytes = stderr_handle.join().unwrap_or_default();

    Ok(IsolatedProcessOutput {
        exit_code,
        stdout: decode_output(stdout_bytes),
        stderr: decode_output(stderr_bytes),
        timed_out,
    })
}

/// Execute an AnTT binary without a shell, rejecting forbidden CLI flags and
/// enforcing process-group isolation + strict timeout.
pub(crate) fn run_process_with_timeout(
    program: &Path,
    args: &[String],
    cwd: &Path,
    env_overrides: &[(&str, String)],
    timeout: Duration,
) -> Result<ProcessOutput, AnTTError> {
    validate_no_forbidden_flags(args)?;
    run_command_isolated(program, args, cwd, env_overrides, true, timeout)
}

// The map lock protects lookup only. No subprocess runs under either shared lock.
#[derive(Debug, Default)]
struct ProjectCache {
    slots: Mutex<HashMap<AnTTProjectInput, Arc<Mutex<Option<AnTTReceipt>>>>>,
    #[cfg(unix)]
    tools: Mutex<Option<FixedTools>>,
}

// The caller fixes both executables for the run. Catch accidental replacement
// or in-place edits before reusing their digests and before publishing a check.
#[cfg(unix)]
#[derive(Debug, PartialEq, Eq)]
struct ToolStamp {
    device: u64,
    inode: u64,
    size: u64,
    modified: (i64, i64),
    changed: (i64, i64),
}

#[cfg(unix)]
impl ToolStamp {
    fn read(path: &Path) -> Result<Self, AnTTError> {
        use std::os::unix::fs::MetadataExt;
        let meta = contracts_schema::open_regular_no_symlink(path)?
            .metadata()
            .map_err(|source| AnTTError::Io {
                path: path.to_owned(),
                source,
            })?;
        Ok(Self {
            device: meta.dev(),
            inode: meta.ino(),
            size: meta.len(),
            modified: (meta.mtime(), meta.mtime_nsec()),
            changed: (meta.ctime(), meta.ctime_nsec()),
        })
    }
}

#[cfg(unix)]
#[derive(Debug)]
struct FixedTools {
    stamps: [ToolStamp; 2],
    digests: (String, String),
}

#[cfg(unix)]
impl FixedTools {
    fn stamps(tc: &AnTTToolchain) -> Result<[ToolStamp; 2], AnTTError> {
        Ok([
            ToolStamp::read(&tc.antt_bin)?,
            ToolStamp::read(&tc.antt_core_bin)?,
        ])
    }

    fn check(&self, tc: &AnTTToolchain) -> Result<(), AnTTError> {
        if self.stamps != Self::stamps(tc)? {
            return Err(AnTTError::Toolchain(
                "AnTT executable changed during cached verification".into(),
            ));
        }
        Ok(())
    }
}

/// Fail-closed dual-kernel `antt` + `antt-core --kernel both` runner.
#[derive(Debug, Clone)]
pub struct AnTTRunner {
    toolchain: AnTTToolchain,
    projects: Option<Arc<ProjectCache>>,
}

impl AnTTRunner {
    pub fn new(toolchain: AnTTToolchain) -> Self {
        Self {
            toolchain,
            projects: None,
        }
    }

    /// Share successful checks of identical projects within one invocation.
    /// The caller must keep the toolchain and its standard libraries fixed.
    /// On Unix this also shares binary digests for absolute tool paths across
    /// unmounted projects. Each new check still runs its own version probe.
    pub fn with_project_cache(mut self) -> Self {
        self.projects = Some(Arc::default());
        self
    }

    pub fn discover() -> Result<Self, AnTTError> {
        Ok(Self::new(AnTTToolchain::discover()?))
    }

    pub fn toolchain(&self) -> &AnTTToolchain {
        &self.toolchain
    }

    fn binary_digests(&self, cache: Option<&ProjectCache>) -> Result<(String, String), AnTTError> {
        let tc = &self.toolchain;
        let hash = || -> Result<_, AnTTError> {
            Ok((sha256_file(&tc.antt_bin)?, sha256_file(&tc.antt_core_bin)?))
        };
        #[cfg(unix)]
        if let Some(cache) = cache {
            let mut tools = cache.tools.lock().expect("tool cache poisoned");
            if let Some(fixed) = tools.as_ref() {
                fixed.check(tc)?;
                return Ok(fixed.digests.clone());
            }
            let fixed = FixedTools {
                stamps: FixedTools::stamps(tc)?,
                digests: hash()?,
            };
            fixed.check(tc)?;
            return Ok(tools.insert(fixed).digests.clone());
        }
        #[cfg(not(unix))]
        let _ = cache;
        hash()
    }

    fn probe_tool_identity(
        &self,
        cache: Option<&ProjectCache>,
    ) -> Result<AnTTToolIdentity, AnTTError> {
        let (antt_sha256, antt_core_sha256) = self.binary_digests(cache)?;

        let out = Command::new(&self.toolchain.antt_bin)
            .arg("--version")
            .env("TERM", "dumb")
            .output()
            .map_err(|source| AnTTError::Io {
                path: self.toolchain.antt_bin.clone(),
                source,
            })?;
        let ver_text = String::from_utf8_lossy(&out.stdout);
        let antt_version = ver_text
            .lines()
            .find(|l| !l.trim().is_empty())
            .map(|l| l.trim().to_string())
            .unwrap_or_else(|| "unknown".to_string());

        Ok(AnTTToolIdentity {
            antt_version,
            antt_sha256,
            antt_core_sha256,
        })
    }

    /// Stage, audit, elaborate (`antt check`), inspect `.oantt` artifacts, and
    /// dual-kernel verify (`antt-core --kernel both`) an `AnTTProjectInput`.
    ///
    /// NEVER passes `--allow-axioms` or `--allow-holes`. Fails closed on any
    /// constructive violation, corrupt `.oantt`, axiom/hole detection, or missing
    /// dual-kernel transcript token.
    pub fn verify_project(&self, input: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
        // Extra mounts point to mutable files outside the project input.
        let Some(projects) = self
            .projects
            .as_ref()
            .filter(|_| input.extra_mounts.is_empty())
        else {
            return self.check_project(input, None);
        };
        let slot = {
            let mut slots = projects.slots.lock().expect("project cache poisoned");
            if let Some(slot) = slots.get(input) {
                Arc::clone(slot)
            } else {
                slots.entry(input.clone()).or_default().clone()
            }
        };
        let mut cached = slot.lock().expect("project check poisoned");
        if let Some(receipt) = cached.as_ref() {
            return Ok(receipt.clone());
        }
        // Relative paths may resolve differently in a staged working directory.
        let tc = &self.toolchain;
        let tool_cache = (tc.antt_bin.is_absolute() && tc.antt_core_bin.is_absolute())
            .then_some(projects.as_ref());
        let receipt = self.check_project(input, tool_cache)?;
        #[cfg(unix)]
        if let Some(cache) = tool_cache {
            let tools = cache.tools.lock().expect("tool cache poisoned");
            tools.as_ref().expect("probed tool digests").check(tc)?;
        }
        *cached = Some(receipt.clone());
        Ok(receipt)
    }

    fn check_project(
        &self,
        input: &AnTTProjectInput,
        tool_cache: Option<&ProjectCache>,
    ) -> Result<AnTTReceipt, AnTTError> {
        validate_project_name(&input.project_name)?;
        if input.files.is_empty() {
            return Err(AnTTError::Toolchain(
                "AnTTProjectInput must contain at least one `.antt` file".to_string(),
            ));
        }

        // 1. Validate shown_theorems, extra_mounts, packaged_libraries, and constructive source purity.
        for thm in &input.shown_theorems {
            validate_shown_theorem_name(thm)?;
        }
        for (mount_name, mount_path) in &input.extra_mounts {
            if mount_name == "std" || mount_name == "native" {
                return Err(AnTTError::Toolchain(format!(
                    "extra_mounts cannot override reserved mount `{mount_name}`"
                )));
            }
            validate_project_name(mount_name)?;
            reject_symlink_ancestors(mount_path, None)?;
            let meta = fs::symlink_metadata(mount_path).map_err(|source| AnTTError::Io {
                path: mount_path.clone(),
                source,
            })?;
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(AnTTError::Toolchain(format!(
                    "extra mount `{mount_name}` path `{}` must be a regular non-symlink directory",
                    mount_path.display()
                )));
            }
        }
        let library_digests = input.library_digests()?;

        for (rel, content) in &input.files {
            if !is_normalized_relpath(rel) || !rel.starts_with("src/") || !rel.ends_with(".antt") {
                return Err(AnTTError::Toolchain(format!(
                    "project file path `{rel}` must be a normalized `src/*.antt` relative path"
                )));
            }
            require_constructive_source(rel, content)?;
        }

        // 2. Build deterministic staging directory with private `proof-cache/`.
        let staging = TempDir::new().map_err(|source| AnTTError::Io {
            path: std::env::temp_dir(),
            source,
        })?;
        let proj_dir = staging.path().join("project");
        let cache_dir = staging.path().join("proof-cache");
        fs::create_dir_all(proj_dir.join("src")).map_err(|source| AnTTError::Io {
            path: proj_dir.join("src"),
            source,
        })?;
        fs::create_dir_all(&cache_dir).map_err(|source| AnTTError::Io {
            path: cache_dir.clone(),
            source,
        })?;
        reject_symlink_ancestors(&proj_dir, None)?;
        reject_symlink_ancestors(&cache_dir, None)?;

        let project_json_text = self.toolchain.project_manifest(input)?;
        let project_json_path = proj_dir.join("antt-project.json");
        atomic_write_text(&project_json_path, &project_json_text)?;

        let mut input_digests = BTreeMap::new();
        input_digests.insert(
            "antt-project.json".to_string(),
            sha256_bytes(project_json_text.as_bytes()),
        );
        for (rel, content) in &input.files {
            let dest = proj_dir.join(rel);
            atomic_write_text(&dest, content)?;
            let digest = sha256_file(&dest)?;
            input_digests.insert(rel.clone(), digest);
        }

        let tools = self.probe_tool_identity(tool_cache)?;
        let timeout = Duration::from_secs(self.toolchain.timeout_secs.max(1));
        let jobs = self.toolchain.jobs.max(1).to_string();

        // 3. Run `antt check -j <jobs> src` with private `ANTT_CACHE_DIR`.
        let antt_args = vec![
            "check".to_string(),
            "-j".to_string(),
            jobs.clone(),
            "src".to_string(),
        ];
        let check_out = run_process_with_timeout(
            &self.toolchain.antt_bin,
            &antt_args,
            &proj_dir,
            &[("ANTT_CACHE_DIR", cache_dir.display().to_string())],
            timeout,
        )?;
        if check_out.timed_out {
            return Err(AnTTError::ElaborationFailed {
                exit_code: None,
                reason: format!("antt check timed out after {}s", self.toolchain.timeout_secs),
                stdout: check_out.stdout,
                stderr: check_out.stderr,
            });
        }
        let elaboration =
            parse_antt_check_output(check_out.exit_code, &check_out.stdout, &check_out.stderr)?;

        // 4. Inspect EVERY `.oantt` artifact in `proof-cache/` fail-closed.
        let cache_inspection = inspect_oantt_cache_dir(&cache_dir)?;
        let mut oantt_digests = BTreeMap::new();
        for (rel, info) in cache_inspection.modules {
            oantt_digests.insert(
                rel,
                OanttReceiptEntry {
                    module: info.module,
                    format_version: info.format_version,
                    sha256: info.file_sha256,
                    body_len: info.body_len,
                    axioms_count: info.axioms.len(),
                    holes_count: info.holes.len(),
                    refused_count: info.refused.len(),
                },
            );
        }

        // 5. Run `antt-core --kernel both` (ZERO --allow-axioms, ZERO --allow-holes).
        let mut core_args = vec![
            "--kernel".to_string(),
            "both".to_string(),
            "-j".to_string(),
            jobs,
        ];
        if !input.native_extensions.is_empty() {
            core_args.push("--allow-native-ext".to_string());
            core_args.push(input.native_extensions.join(","));
        }
        for thm in &input.shown_theorems {
            core_args.push("--show".to_string());
            core_args.push(thm.clone());
        }
        core_args.push(cache_dir.display().to_string());

        let core_out = run_process_with_timeout(
            &self.toolchain.antt_core_bin,
            &core_args,
            &proj_dir,
            &[],
            timeout,
        )?;
        if core_out.timed_out {
            return Err(AnTTError::DualKernelFailed {
                exit_code: None,
                reason: format!(
                    "antt-core --kernel both timed out after {}s",
                    self.toolchain.timeout_secs
                ),
                stdout: core_out.stdout,
                stderr: core_out.stderr,
            });
        }
        let require_axioms_none = !input.shown_theorems.is_empty();
        let dual_kernel = parse_antt_core_output(
            core_out.exit_code,
            &core_out.stdout,
            &core_out.stderr,
            &input.shown_theorems,
            require_axioms_none,
        )?;

        // 6. Verify input files did not change during verification.
        for (rel, expected_sha) in &input_digests {
            let actual_sha = sha256_file(&proj_dir.join(rel))?;
            if actual_sha != *expected_sha {
                return Err(AnTTError::ReceiptIntegrity(format!(
                    "staged input `{rel}` changed during verification"
                )));
            }
        }

        AnTTReceipt {
            schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
            kind: ANTT_RECEIPT_KIND.to_string(),
            project_name: input.project_name.clone(),
            allow_axioms_used: false,
            allow_holes_used: false,
            native_extensions: input.native_extensions.clone(),
            input_digests,
            library_digests,
            oantt_digests,
            tools,
            elaboration,
            dual_kernel,
            verdict: DualKernelVerdict::Passed,
            receipt_sha256: String::new(),
        }
        .seal()
    }
}

fn validate_shown_theorem_name(thm: &str) -> Result<(), AnTTError> {
    if thm.is_empty()
        || thm.starts_with('-')
        || thm.chars().any(|c| c.is_whitespace() || c.is_control())
        || !is_safe_module_name(thm)
    {
        return Err(AnTTError::Toolchain(format!(
            "invalid shown_theorem identifier `{thm}` (must be non-empty dotted identifier without leading `-`, whitespace, or control chars)"
        )));
    }
    Ok(())
}

fn validate_project_name(name: &str) -> Result<(), AnTTError> {
    if name.is_empty()
        || !name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
        || name.starts_with(|c: char| c.is_ascii_digit())
    {
        return Err(AnTTError::Toolchain(format!(
            "invalid AnTT project name `{name}` (must be a non-empty ASCII identifier)"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn output_reuses_valid_bytes_and_decodes_the_entire_invalid_stream() {
        let bytes = "α theorem\n".as_bytes().to_vec();
        let ptr = bytes.as_ptr();
        let output = decode_output(bytes);
        assert_eq!(output, "α theorem\n");
        assert_eq!(output.as_ptr(), ptr);

        let invalid = b"prefix\xffmiddle\xc2\xa2suffix\xe2\x82";
        assert_eq!(
            decode_output(invalid.to_vec()),
            String::from_utf8_lossy(invalid)
        );
        assert_eq!(decode_output(Vec::new()), "");
    }

    #[cfg(unix)]
    #[test]
    fn probe_tool_identity_caches_per_toolchain_and_reprobes_on_path_change() {
        use std::os::unix::fs::PermissionsExt;

        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        let trace = root.join("version.trace");
        let antt_a = root.join("antt-a");
        let antt_b = root.join("antt-b");
        let antt_core = root.join("antt-core");

        fs::write(
            &antt_a,
            format!(
                "#!/bin/sh\necho hit-a >> \"{}\"\necho \"antt 0.1.0-alpha\"\n",
                trace.display()
            ),
        )
        .unwrap();
        fs::write(
            &antt_b,
            format!(
                "#!/bin/sh\necho hit-b >> \"{}\"\necho \"antt 0.2.0-beta\"\n",
                trace.display()
            ),
        )
        .unwrap();
        fs::write(&antt_core, "#!/bin/sh\nexit 0\n").unwrap();
        for bin in [&antt_a, &antt_b, &antt_core] {
            fs::set_permissions(bin, fs::Permissions::from_mode(0o755)).unwrap();
        }

        let probe_no_etxtbsy = |tc: &AnTTToolchain| -> AnTTToolIdentity {
            for _ in 0..5 {
                match tc.probe_tool_identity() {
                    Ok(id) => return id,
                    Err(AnTTError::Io { source, .. })
                        if source.raw_os_error() == Some(libc::ETXTBSY) =>
                    {
                        std::thread::sleep(Duration::from_millis(10));
                    }
                    Err(e) => panic!("unexpected probe_tool_identity error: {e}"),
                }
            }
            tc.probe_tool_identity().unwrap()
        };

        // Transient error (missing binary) must NOT be cached.
        // Hard-link the already-closed executable and retry transient ETXTBSY from
        // sibling test threads forking simultaneously.
        let missing = root.join("missing-antt");
        let tc_missing = AnTTToolchain::explicit(missing.clone(), antt_core.clone(), root.to_path_buf());
        assert!(tc_missing.probe_tool_identity().is_err());
        fs::hard_link(&antt_a, &missing).unwrap();
        let recovered = probe_no_etxtbsy(&tc_missing);
        assert_eq!(recovered.antt_version, "antt 0.1.0-alpha");
        let _ = fs::remove_file(&trace);

        let mut tc = AnTTToolchain::explicit(antt_a.clone(), antt_core.clone(), root.to_path_buf());
        let first = probe_no_etxtbsy(&tc);
        assert_eq!(first.antt_version, "antt 0.1.0-alpha");
        assert_eq!(first.antt_sha256, sha256_file(&antt_a).unwrap());
        assert_eq!(first.antt_core_sha256, sha256_file(&antt_core).unwrap());

        // Subsequent probes on the same instance and clones reuse the cached identity
        // without re-spawning `antt --version`.
        let tc_clone = tc.clone();
        assert_eq!(tc, tc_clone);
        let runner = AnTTRunner::new(tc_clone);
        for _ in 0..4 {
            assert_eq!(tc.probe_tool_identity().unwrap(), first);
            assert_eq!(runner.toolchain().probe_tool_identity().unwrap(), first);
        }
        assert_eq!(fs::read_to_string(&trace).unwrap(), "hit-a\n");

        // Mutating `antt_bin` invalidates the cached path check and re-probes.
        tc.antt_bin = antt_b.clone();
        let second = probe_no_etxtbsy(&tc);
        assert_eq!(second.antt_version, "antt 0.2.0-beta");
        assert_eq!(second.antt_sha256, sha256_file(&antt_b).unwrap());
        assert_ne!(second.antt_sha256, first.antt_sha256);
        assert_eq!(fs::read_to_string(&trace).unwrap(), "hit-a\nhit-b\n");
    }

    #[cfg(unix)]
    #[test]
    fn run_command_isolated_and_watchdog_wait_directly_and_enforce_timeout() {
        let tmp = TempDir::new().unwrap();
        let out = run_command_isolated(
            Path::new("/bin/sh"),
            &["-c".to_string(), "echo hello; echo warn >&2".to_string()],
            tmp.path(),
            &[],
            false,
            Duration::from_secs(5),
        )
        .unwrap();
        assert!(!out.timed_out);
        assert_eq!(out.exit_code, Some(0));
        assert_eq!(out.stdout, "hello\n");
        assert_eq!(out.stderr, "warn\n");

        let t0 = Instant::now();
        let timed = run_command_isolated(
            Path::new("/bin/sh"),
            &["-c".to_string(), "sleep 30".to_string()],
            tmp.path(),
            &[],
            false,
            Duration::from_millis(80),
        )
        .unwrap();
        assert!(timed.timed_out);
        assert_eq!(timed.exit_code, None);
        assert!(
            t0.elapsed() < Duration::from_secs(3),
            "timeout kill took unexpectedly long: {:?}",
            t0.elapsed()
        );

        // Directly verify the condvar watchdog fallback path on both fast exit and timeout.
        let mut fast_child = Command::new("/bin/sh")
            .args(["-c", "exit 7"])
            .spawn()
            .unwrap();
        match wait_with_watchdog(&mut fast_child, Path::new("/bin/sh"), Duration::from_secs(5))
            .unwrap()
        {
            WaitOutcome::Exited(code) => assert_eq!(code, Some(7)),
            WaitOutcome::TimedOut => panic!("fast child unexpectedly timed out"),
        }

        let mut slow_child = Command::new("/bin/sh")
            .args(["-c", "sleep 30"])
            .spawn()
            .unwrap();
        match wait_with_watchdog(
            &mut slow_child,
            Path::new("/bin/sh"),
            Duration::from_millis(60),
        )
        .unwrap()
        {
            WaitOutcome::TimedOut => {}
            WaitOutcome::Exited(code) => panic!("slow child unexpectedly exited: {code:?}"),
        }
    }
}
