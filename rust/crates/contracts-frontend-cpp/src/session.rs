//! Sealed multi-profile `AnnotationSession` (`bootstrap`, `check`, `seal`,
//! `validate_session_receipt`).
//!
//! Guarantees fail-closed:
//! - Binds every capture receipt SHA-256, durable inventory manifest SHA-256,
//!   observed source file SHA-256, and tracked sidecar SHA-256.
//! - Rejects mid-run source, sidecar, or durable inventory mutations.
//! - Enforces strictly `0` error diagnostics, `0` unobserved source files, and
//!   `0` unexamined profiles before bootstrapping or validating a sealed session.
//! - Emits deterministic `initial-backlog.json` compatible with
//!   `contracts-sidecar::scaffold_from_inventory_file`, strictly separating
//!   `annotation_status: "pending"` from `proof_status: "unproved"`.

use contracts_schema::{
    atomic_write_json, canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string,
    reject_symlink_ancestors, sha256_file, strict_contained_path, AnnotationStatus, ProofStatus,
};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::durable::CombinedDurableInventory;
use crate::error::CppFrontendError;
use crate::native_replay::PinnedFileSet;

/// Schema version for `SessionReceipt`.
pub const SESSION_SCHEMA_VERSION: u32 = 1;

/// Kind identifier for `SessionReceipt`.
pub const SESSION_KIND: &str = "sealed-annotation-session";

/// Filename for the sealed session receipt inside `session_dir`.
pub const SESSION_RECEIPT_FILENAME: &str = "session-receipt.json";

/// Filename for the emitted deterministic scaffold-compatible backlog JSON.
pub const INITIAL_BACKLOG_FILENAME: &str = "initial-backlog.json";

/// Lifecycle state of an `AnnotationSession`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SessionState {
    Active,
    Sealed,
}

/// Cryptographic receipt binding a single durable TU capture chunk.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaptureReceiptBinding {
    pub profile_id: String,
    pub context_id: String,
    pub file: String,
    pub chunk_rel_path: String,
    pub compressed_sha256: String,
    pub uncompressed_sha256: String,
}

/// Result of calling `AnnotationSession::check`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SessionCheckResult {
    pub checked_sources: usize,
    pub checked_sidecars: usize,
    pub checked_captures: usize,
    pub inventory_manifest_sha256: String,
    pub intact: bool,
}

/// Sealed session receipt persisted to `session-receipt.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SessionReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub state: SessionState,
    pub source_root: String,
    pub inventory_dir: String,
    pub inventory_manifest_sha256: String,
    pub diagnostic_errors: usize,
    pub unobserved_source_files: usize,
    pub unexamined_profiles: usize,
    pub capture_receipts: Vec<CaptureReceiptBinding>,
    /// Map from repo-relative source path -> SHA-256 captured at bootstrap.
    pub source_file_digests: BTreeMap<String, String>,
    /// Map from repo-relative sidecar path -> SHA-256 captured at bootstrap.
    pub sidecar_file_digests: BTreeMap<String, String>,
    /// Always `AnnotationStatus::Pending` for freshly bootstrapped targets.
    pub initial_annotation_status: AnnotationStatus,
    /// Always `ProofStatus::Unproved` — sessions NEVER forge proof verdicts.
    pub proof_status: ProofStatus,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub initial_backlog_sha256: Option<String>,
    pub receipt_sha256: String,
}

#[derive(Serialize)]
struct ReceiptSealPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    state: SessionState,
    source_root: &'a str,
    inventory_dir: &'a str,
    inventory_manifest_sha256: &'a str,
    diagnostic_errors: usize,
    unobserved_source_files: usize,
    unexamined_profiles: usize,
    capture_receipts: &'a [CaptureReceiptBinding],
    source_file_digests: &'a BTreeMap<String, String>,
    sidecar_file_digests: &'a BTreeMap<String, String>,
    initial_annotation_status: AnnotationStatus,
    proof_status: ProofStatus,
    initial_backlog_sha256: &'a Option<String>,
}

/// Active multi-profile `AnnotationSession` holding cryptographic snapshots and
/// held-open `O_NOFOLLOW` (`st_nlink == 1`) file descriptors for every observed
/// source file and tracked sidecar.
#[derive(Debug)]
pub struct AnnotationSession {
    inventory: CombinedDurableInventory,
    source_root: PathBuf,
    output_dir: PathBuf,
    capture_receipts: Vec<CaptureReceiptBinding>,
    source_file_digests: BTreeMap<String, String>,
    sidecar_file_digests: BTreeMap<String, String>,
    pinned_files: PinnedFileSet,
}

impl AnnotationSession {
    /// Bootstrap a new `AnnotationSession` from a durable multi-profile inventory.
    ///
    /// Fails closed if:
    /// - Any path is a symlink or escapes `source_root`.
    /// - Durable inventory integrity verification fails.
    /// - Any profile has status != `"inventoried"` (`unexamined_profiles > 0` or failed).
    /// - Any profile has `error_diagnostic_count > 0`.
    /// - Any profile has `unobserved_source_files` non-empty.
    pub fn bootstrap(
        inventory_dir: &Path,
        output_dir: &Path,
        source_root: &Path,
        tracked_sidecars: &[String],
    ) -> Result<Self, CppFrontendError> {
        reject_symlink_ancestors(source_root, None)?;
        reject_symlink_ancestors(output_dir, None)?;
        if !output_dir.exists() {
            std::fs::create_dir_all(output_dir).map_err(|source| CppFrontendError::Io {
                path: output_dir.to_path_buf(),
                source,
            })?;
        }
        reject_symlink_ancestors(output_dir, None)?;

        let inventory = CombinedDurableInventory::open(inventory_dir)?;
        inventory.verify_aggregate_archives()?;
        let manifest = inventory.manifest();

        if manifest.profiles.is_empty() {
            return Err(CppFrontendError::Session(
                "cannot bootstrap AnnotationSession on empty profile inventory".to_string(),
            ));
        }

        let mut total_diag_errors = 0usize;
        let mut total_unobserved = 0usize;
        let mut total_unexamined = manifest.unexamined_profiles.len();
        let mut capture_receipts = Vec::new();
        let mut source_file_digests = BTreeMap::new();
        let mut pinned_files = PinnedFileSet::new();

        // stream_tu_chunks looks up the first matching ID. Reject duplicates
        // so each manifest entry has its own verified stream before publication.
        let mut profile_ids = BTreeSet::new();
        for prof in &manifest.profiles {
            if !profile_ids.insert(prof.id.as_str()) {
                return Err(CppFrontendError::Session(format!(
                    "duplicate profile `{}` in annotation inventory",
                    prof.id
                )));
            }
            if prof.status == "unexamined" {
                total_unexamined += 1;
            }
            if prof.status != "inventoried" {
                return Err(CppFrontendError::Session(format!(
                    "profile `{}` has non-inventoried status `{}` (expected 0 unexamined/failed profiles)",
                    prof.id, prof.status
                )));
            }
            total_diag_errors += prof.error_diagnostic_count;
            total_unobserved += prof.unobserved_source_files.len();

            if prof.error_diagnostic_count > 0 {
                return Err(CppFrontendError::Session(format!(
                    "profile `{}` has {} diagnostic error(s) (expected 0)",
                    prof.id, prof.error_diagnostic_count
                )));
            }
            if !prof.unobserved_source_files.is_empty() {
                return Err(CppFrontendError::Session(format!(
                    "profile `{}` has {} unobserved source file(s): {:?} (expected 0)",
                    prof.id,
                    prof.unobserved_source_files.len(),
                    prof.unobserved_source_files
                )));
            }

            for chunk in &prof.tu_chunks {
                capture_receipts.push(CaptureReceiptBinding {
                    profile_id: prof.id.clone(),
                    context_id: chunk.context_id.clone(),
                    file: chunk.file.clone(),
                    chunk_rel_path: chunk.rel_path.clone(),
                    compressed_sha256: chunk.compressed_sha256.clone(),
                    uncompressed_sha256: chunk.uncompressed_sha256.clone(),
                });
            }

            // Stream each TU chunk to snapshot every repo-relative dependency file on disk.
            // Skip ONLY external/system absolute paths; propagate symlink, traversal,
            // missing-file, and non-regular errors fail-closed on every repo-relative path!
            for tu_res in inventory.stream_tu_chunks(&prof.id)? {
                let tu = tu_res?;
                if tu.status != "parsed" {
                    continue;
                }
                for dep in &tu.dependencies {
                    if Path::new(&dep.path).is_absolute() {
                        continue;
                    }
                    let full = strict_contained_path(source_root, &dep.path)?;
                    let abs_full = if full.is_absolute() {
                        full
                    } else {
                        std::env::current_dir()
                            .map_err(|source| CppFrontendError::Io {
                                path: full.clone(),
                                source,
                            })?
                            .join(&full)
                    };
                    let pinned = pinned_files.pin(format!("src:{}", dep.path), &abs_full)?;
                    let disk_sha = pinned.sha256().to_string();
                    if disk_sha != dep.sha256 {
                        return Err(CppFrontendError::Session(format!(
                            "source file `{}` on disk differs from captured TU buffer (captured {}, disk {})",
                            dep.path, dep.sha256, disk_sha
                        )));
                    }
                    if let Some(prev) =
                        source_file_digests.insert(dep.path.clone(), disk_sha.clone())
                    {
                        if prev != disk_sha {
                            return Err(CppFrontendError::Session(format!(
                                "source file `{}` mutated across profiles during session bootstrap",
                                dep.path
                            )));
                        }
                    }
                }
            }
        }

        if total_diag_errors != 0 || total_unobserved != 0 || total_unexamined != 0 {
            return Err(CppFrontendError::Session(format!(
                "session invariants violated: diagnostics={total_diag_errors}, unobserved={total_unobserved}, unexamined={total_unexamined}"
            )));
        }

        // Snapshot and FD-pin every tracked sidecar file (`O_NOFOLLOW`, `st_nlink == 1`).
        let mut sidecar_file_digests = BTreeMap::new();
        for rel in tracked_sidecars {
            let full = strict_contained_path(source_root, rel)?;
            let abs_full = if full.is_absolute() {
                full
            } else {
                std::env::current_dir()
                    .map_err(|source| CppFrontendError::Io {
                        path: full.clone(),
                        source,
                    })?
                    .join(&full)
            };
            let pinned = pinned_files.pin(format!("sidecar:{rel}"), &abs_full)?;
            sidecar_file_digests.insert(rel.clone(), pinned.sha256().to_string());
        }

        let session = Self {
            inventory,
            source_root: source_root.to_path_buf(),
            output_dir: output_dir.to_path_buf(),
            capture_receipts,
            source_file_digests,
            sidecar_file_digests,
            pinned_files,
        };

        // Write initial `active` (unsealed) receipt so interrupted sessions fail closed.
        let active_receipt = session.build_receipt(SessionState::Active, None)?;
        let receipt_path = strict_contained_path(output_dir, SESSION_RECEIPT_FILENAME)?;
        atomic_write_json(&receipt_path, &active_receipt)?;

        Ok(session)
    }

    /// Number of held-open `O_NOFOLLOW` pinned file descriptors owned by this session.
    pub fn pinned_file_count(&self) -> usize {
        self.pinned_files.len()
    }

    /// Re-verify every held-open pinned FD (`O_NOFOLLOW`, `st_nlink == 1`),
    /// bound source file, sidecar file, and durable inventory chunk on disk,
    /// rejecting any mid-run mutation or replacement fail-closed.
    pub fn check(&self) -> Result<SessionCheckResult, CppFrontendError> {
        // 0. Verify every held-open FD inode/link-count/directory-entry binding first.
        self.pinned_files.verify_all().map_err(|e| {
            CppFrontendError::Session(format!("pinned FD integrity check failed: {e}"))
        })?;

        // 1. Re-open and verify durable inventory manifest & chunks.
        let current_inv = CombinedDurableInventory::open(self.inventory.dir())?;
        if current_inv.manifest().manifest_sha256 != self.inventory.manifest().manifest_sha256 {
            return Err(CppFrontendError::Session(
                "durable inventory manifest mutated during active AnnotationSession".to_string(),
            ));
        }
        current_inv.verify_integrity()?;

        // 2. Verify every tracked source file against bootstrap digest.
        for (rel, expected) in &self.source_file_digests {
            let full = strict_contained_path(&self.source_root, rel)?;
            let actual = sha256_file(&full)?;
            if &actual != expected {
                return Err(CppFrontendError::Session(format!(
                    "mid-run source mutation detected in `{rel}` (expected {expected}, actual {actual})"
                )));
            }
        }

        // 3. Verify every tracked sidecar file against bootstrap digest.
        for (rel, expected) in &self.sidecar_file_digests {
            let full = strict_contained_path(&self.source_root, rel)?;
            let actual = sha256_file(&full)?;
            if &actual != expected {
                return Err(CppFrontendError::Session(format!(
                    "mid-run sidecar mutation detected in `{rel}` (expected {expected}, actual {actual})"
                )));
            }
        }

        Ok(SessionCheckResult {
            checked_sources: self.source_file_digests.len(),
            checked_sidecars: self.sidecar_file_digests.len(),
            checked_captures: self.capture_receipts.len(),
            inventory_manifest_sha256: self.inventory.manifest().manifest_sha256.clone(),
            intact: true,
        })
    }

    /// Verify session integrity one final time, emit deterministic scaffold-compatible
    /// `initial-backlog.json`, and atomically seal `session-receipt.json`.
    pub fn seal(self) -> Result<SessionReceipt, CppFrontendError> {
        let _ = self.check()?;

        // Emit deterministic `initial-backlog.json` compatible with `contracts-sidecar::scaffold`.
        let mut backlog = self.inventory.to_scaffold_inventory_json()?;
        if let Some(obj) = backlog.as_object_mut() {
            obj.insert(
                "annotation_status".to_string(),
                json!(AnnotationStatus::Pending),
            );
            obj.insert("proof_status".to_string(), json!(ProofStatus::Unproved));
            obj.insert(
                "session_inventory_manifest_sha256".to_string(),
                json!(self.inventory.manifest().manifest_sha256),
            );
        }

        let backlog_path = strict_contained_path(&self.output_dir, INITIAL_BACKLOG_FILENAME)?;
        atomic_write_json(&backlog_path, &backlog)?;
        let backlog_sha256 = sha256_file(&backlog_path)?;

        let sealed = self.build_receipt(SessionState::Sealed, Some(backlog_sha256))?;
        let receipt_path = strict_contained_path(&self.output_dir, SESSION_RECEIPT_FILENAME)?;
        atomic_write_json(&receipt_path, &sealed)?;

        Ok(sealed)
    }

    fn build_receipt(
        &self,
        state: SessionState,
        initial_backlog_sha256: Option<String>,
    ) -> Result<SessionReceipt, CppFrontendError> {
        let source_root = self.source_root.to_string_lossy().into_owned();
        let inventory_dir = self.inventory.dir().to_string_lossy().into_owned();
        let inventory_manifest_sha256 = self.inventory.manifest().manifest_sha256.clone();

        let receipt_sha256 = canonical_json_sha256(&ReceiptSealPayload {
            schema_version: SESSION_SCHEMA_VERSION,
            kind: SESSION_KIND,
            state,
            source_root: &source_root,
            inventory_dir: &inventory_dir,
            inventory_manifest_sha256: &inventory_manifest_sha256,
            diagnostic_errors: 0,
            unobserved_source_files: 0,
            unexamined_profiles: 0,
            capture_receipts: &self.capture_receipts,
            source_file_digests: &self.source_file_digests,
            sidecar_file_digests: &self.sidecar_file_digests,
            initial_annotation_status: AnnotationStatus::Pending,
            proof_status: ProofStatus::Unproved,
            initial_backlog_sha256: &initial_backlog_sha256,
        })?;

        Ok(SessionReceipt {
            schema_version: SESSION_SCHEMA_VERSION,
            kind: SESSION_KIND.to_string(),
            state,
            source_root,
            inventory_dir,
            inventory_manifest_sha256,
            diagnostic_errors: 0,
            unobserved_source_files: 0,
            unexamined_profiles: 0,
            capture_receipts: self.capture_receipts.clone(),
            source_file_digests: self.source_file_digests.clone(),
            sidecar_file_digests: self.sidecar_file_digests.clone(),
            initial_annotation_status: AnnotationStatus::Pending,
            proof_status: ProofStatus::Unproved,
            initial_backlog_sha256,
            receipt_sha256,
        })
    }
}

/// Validate a persisted `session-receipt.json` fail-closed.
///
/// Checks:
/// - Symlink-free directory and files via `contracts_schema::fs_safe`.
/// - `state == SessionState::Sealed` (rejects interrupted/active sessions).
/// - `diagnostic_errors == 0`, `unobserved_source_files == 0`, `unexamined_profiles == 0`.
/// - `proof_status == ProofStatus::Unproved` and `initial_annotation_status == AnnotationStatus::Pending`.
/// - Exact `receipt_sha256` cryptographic seal.
/// - Exact `initial-backlog.json` on-disk SHA-256 match.
/// - When `verify_live_files_root` is `Some(root)`, re-hashes every bound source file,
///   sidecar file, and the durable inventory manifest to catch post-seal tampering.
pub fn validate_session_receipt(
    session_dir: &Path,
    verify_live_files_root: Option<&Path>,
) -> Result<SessionReceipt, CppFrontendError> {
    reject_symlink_ancestors(session_dir, None)?;
    let receipt_path = strict_contained_path(session_dir, SESSION_RECEIPT_FILENAME)?;
    let raw = read_regular_to_string(&receipt_path)?;
    let receipt: SessionReceipt = serde_json::from_str(&raw)?;

    if receipt.schema_version != SESSION_SCHEMA_VERSION {
        return Err(CppFrontendError::Session(format!(
            "unsupported session receipt schema_version {}",
            receipt.schema_version
        )));
    }
    if receipt.kind != SESSION_KIND {
        return Err(CppFrontendError::Session(format!(
            "unexpected session receipt kind {:?}",
            receipt.kind
        )));
    }
    if receipt.state != SessionState::Sealed {
        return Err(CppFrontendError::Session(format!(
            "session receipt is not sealed (state={:?})",
            receipt.state
        )));
    }
    if receipt.diagnostic_errors != 0
        || receipt.unobserved_source_files != 0
        || receipt.unexamined_profiles != 0
    {
        return Err(CppFrontendError::Session(format!(
            "session receipt violates zero-gap invariant (diagnostics={}, unobserved={}, unexamined={})",
            receipt.diagnostic_errors, receipt.unobserved_source_files, receipt.unexamined_profiles
        )));
    }
    if receipt.proof_status != ProofStatus::Unproved {
        return Err(CppFrontendError::Session(format!(
            "session receipt cannot claim proof_status={}",
            receipt.proof_status
        )));
    }
    if receipt.initial_annotation_status != AnnotationStatus::Pending {
        return Err(CppFrontendError::Session(format!(
            "session receipt must have initial_annotation_status=pending (got {})",
            receipt.initial_annotation_status
        )));
    }
    if receipt.capture_receipts.is_empty() {
        return Err(CppFrontendError::Session(
            "sealed session receipt must bind at least one capture receipt".to_string(),
        ));
    }
    if !is_valid_sha256_hex(&receipt.inventory_manifest_sha256)
        || !is_valid_sha256_hex(&receipt.receipt_sha256)
    {
        return Err(CppFrontendError::Session(
            "session receipt contains invalid SHA-256 hex digest".to_string(),
        ));
    }

    let expected_seal = canonical_json_sha256(&ReceiptSealPayload {
        schema_version: receipt.schema_version,
        kind: &receipt.kind,
        state: receipt.state,
        source_root: &receipt.source_root,
        inventory_dir: &receipt.inventory_dir,
        inventory_manifest_sha256: &receipt.inventory_manifest_sha256,
        diagnostic_errors: receipt.diagnostic_errors,
        unobserved_source_files: receipt.unobserved_source_files,
        unexamined_profiles: receipt.unexamined_profiles,
        capture_receipts: &receipt.capture_receipts,
        source_file_digests: &receipt.source_file_digests,
        sidecar_file_digests: &receipt.sidecar_file_digests,
        initial_annotation_status: receipt.initial_annotation_status,
        proof_status: receipt.proof_status,
        initial_backlog_sha256: &receipt.initial_backlog_sha256,
    })?;
    if receipt.receipt_sha256 != expected_seal {
        return Err(CppFrontendError::Session(format!(
            "session receipt seal mismatch: expected {expected_seal}, found {}",
            receipt.receipt_sha256
        )));
    }

    let expected_backlog_sha = receipt.initial_backlog_sha256.as_deref().ok_or_else(|| {
        CppFrontendError::Session("sealed session receipt missing initial_backlog_sha256".to_string())
    })?;
    let backlog_path = strict_contained_path(session_dir, INITIAL_BACKLOG_FILENAME)?;
    let actual_backlog_sha = sha256_file(&backlog_path)?;
    if actual_backlog_sha != expected_backlog_sha {
        return Err(CppFrontendError::Session(format!(
            "initial-backlog.json SHA-256 mismatch: expected {expected_backlog_sha}, actual {actual_backlog_sha}"
        )));
    }

    if let Some(root) = verify_live_files_root {
        reject_symlink_ancestors(root, None)?;
        for (rel, expected) in &receipt.source_file_digests {
            let full = strict_contained_path(root, rel)?;
            let actual = sha256_file(&full)?;
            if &actual != expected {
                return Err(CppFrontendError::Session(format!(
                    "source file `{rel}` changed after session seal (expected {expected}, actual {actual})"
                )));
            }
        }
        for (rel, expected) in &receipt.sidecar_file_digests {
            let full = strict_contained_path(root, rel)?;
            let actual = sha256_file(&full)?;
            if &actual != expected {
                return Err(CppFrontendError::Session(format!(
                    "sidecar file `{rel}` changed after session seal (expected {expected}, actual {actual})"
                )));
            }
        }
        let inv_dir = Path::new(&receipt.inventory_dir);
        let inv = CombinedDurableInventory::open(inv_dir)?;
        if inv.manifest().manifest_sha256 != receipt.inventory_manifest_sha256 {
            return Err(CppFrontendError::Session(
                "durable inventory manifest changed after session seal".to_string(),
            ));
        }
        inv.verify_integrity()?;
    }

    Ok(receipt)
}
