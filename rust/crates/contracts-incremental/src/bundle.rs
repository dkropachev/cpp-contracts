//! Self-contained two-phase replay bundles (`export_replay_bundle`,
//! `inspect_replay_bundle`, `replay_bundle`, `compare_clean_and_incremental`).
//!
//! - **Phase 1 (Source & Artifact Integrity)**: verifies every bundled artifact
//!   plus optional live `--verify-against-source <dir>`, rejecting symlinks,
//!   path traversal, cross-profile swaps, tampered manifests/toolkits/headers,
//!   stage conflation, `progress.discharged_by_safety == true`, `#219` boundary
//!   non-promotion, zero-target `proved`/`conditional`, and missing check receipts.
//! - **Phase 2 (Clean vs Incremental Equivalence)**: verifies exact outcome,
//!   assumption, boundary, progress, theorem, `generated_inputs`, and target-set
//!   equivalence between clean and incremental replay bundles.

use chrono::Utc;
use contracts_boundaries::{parse_registry_toml, registry_digest, validate_registry};
use contracts_schema::{
    atomic_write_bytes, canonical_json_sha256, is_normalized_relpath, is_valid_sha256_hex,
    read_regular_bytes, read_regular_to_string, reject_symlink_ancestors, sha256_bytes,
    strict_contained_path, validate_run_seal_with_bytes, AnnotationStatus, ProgressRecord,
    ProofStatus,
};
use contracts_sidecar::trace_transitive_includes;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};

use crate::budgets::PhaseTelemetry;
use crate::cache::{
    parse_proof_input_key_hex, validate_required_check_receipts, validate_strategy, CacheKeyInputs,
    CheckReceipt, ProofScope,
};
use crate::error::IncrementalError;

/// Schema version for replay bundles (`u32`, strictly rejecting booleans).
pub const REPLAY_BUNDLE_SCHEMA_VERSION: u32 = 1;

/// Kind identifier for replay bundle manifests.
pub const REPLAY_BUNDLE_KIND: &str = "contracts-replay-bundle";

/// Kind identifier for clean-vs-incremental equivalence reports.
pub const INCREMENTAL_EQUIVALENCE_REPORT_KIND: &str = "incremental-equivalence-report";

/// Canonical filename of the manifest inside a replay bundle directory.
pub const BUNDLE_MANIFEST_FILENAME: &str = "bundle.json";

/// Toolchain identity pinned inside every replay bundle.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ToolchainIdentity {
    pub image: String,
    pub lock_file: String,
    pub lock_sha256: String,
    pub antt_kernel: String,
    pub allow_axioms: bool,
    pub allow_holes: bool,
    pub toolkit_digest: String,
}

impl ToolchainIdentity {
    pub fn validate(&self) -> Result<(), IncrementalError> {
        if self.image.trim().is_empty() {
            return Err(IncrementalError::Integrity(
                "toolchain.image must be non-empty".to_string(),
            ));
        }
        if !is_normalized_relpath(&self.lock_file) {
            return Err(IncrementalError::Integrity(format!(
                "toolchain.lock_file `{}` must be a normalized relative path",
                self.lock_file
            )));
        }
        if !is_valid_sha256_hex(&self.lock_sha256) {
            return Err(IncrementalError::Integrity(format!(
                "toolchain.lock_sha256 `{}` is not a valid 64-hex SHA-256",
                self.lock_sha256
            )));
        }
        if self.antt_kernel != "both" {
            return Err(IncrementalError::Integrity(format!(
                "toolchain.antt_kernel must be \"both\" (got {:?})",
                self.antt_kernel
            )));
        }
        if self.allow_axioms {
            return Err(IncrementalError::Integrity(
                "toolchain.allow_axioms must strictly be false".to_string(),
            ));
        }
        if self.allow_holes {
            return Err(IncrementalError::Integrity(
                "toolchain.allow_holes must strictly be false".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.toolkit_digest) {
            return Err(IncrementalError::Integrity(format!(
                "toolchain.toolkit_digest `{}` is not a valid 64-hex SHA-256",
                self.toolkit_digest
            )));
        }
        Ok(())
    }
}

/// Role of a pinned file inside a replay bundle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum BundledFileRole {
    ProjectManifest,
    Source,
    Sidecar,
    InlineSpec,
    TransitiveHeader,
    BoundaryRegistry,
    ToolchainLock,
    RunArtifact,
}

/// Pinned file record inside `bundle.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BundledFileRecord {
    pub relpath: String,
    pub bundle_relpath: String,
    pub role: BundledFileRole,
    pub sha256: String,
    pub size_bytes: u64,
}

/// Profile configuration pinned inside a replay bundle.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BundledProfileConfig {
    pub profile_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub std: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mode: Option<String>,
    pub configuration: Value,
    pub configuration_fingerprint: String,
    pub status: String,
    pub checked_targets: usize,
}

/// Per-target proof input & verdict record inside a replay bundle.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BundledTargetVerdict {
    pub profile_id: String,
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub sidecar_file: String,
    pub annotation_status: AnnotationStatus,
    pub outcome: ProofStatus,
    pub proof_input_key: String,
    pub theorem_digest: String,
    pub source_sha256: String,
    pub sidecar_sha256: String,
    pub transitive_headers_sha256: String,
    pub dependency_fingerprint: String,
    #[serde(default)]
    pub assumptions: Vec<String>,
    #[serde(default)]
    pub matched_boundaries: Vec<String>,
    pub progress: ProgressRecord,
    pub checks: BTreeMap<String, CheckReceipt>,
    #[serde(default)]
    pub generated_inputs: BTreeMap<String, Value>,
    pub cache_hit: bool,
    pub target_sha256: String,
}

#[derive(Serialize)]
struct TargetVerdictForHash<'a> {
    annotation_status: AnnotationStatus,
    assumptions: &'a [String],
    checks: &'a BTreeMap<String, CheckReceipt>,
    dependency_fingerprint: &'a str,
    generated_inputs: &'a BTreeMap<String, Value>,
    matched_boundaries: &'a [String],
    outcome: ProofStatus,
    profile_id: &'a str,
    progress: &'a ProgressRecord,
    proof_input_key: &'a str,
    qualified_name: &'a str,
    sidecar_file: &'a str,
    sidecar_sha256: &'a str,
    source_file: &'a str,
    source_sha256: &'a str,
    target_id: &'a str,
    theorem_digest: &'a str,
    transitive_headers_sha256: &'a str,
}

impl BundledTargetVerdict {
    /// Compute canonical SHA-256 over target verdict fields (excluding `target_sha256`
    /// and ephemeral `cache_hit` flag so cold and warm target digests match!).
    pub fn compute_target_sha256(&self) -> Result<String, IncrementalError> {
        let payload = TargetVerdictForHash {
            annotation_status: self.annotation_status,
            assumptions: &self.assumptions,
            checks: &self.checks,
            dependency_fingerprint: &self.dependency_fingerprint,
            generated_inputs: &self.generated_inputs,
            matched_boundaries: &self.matched_boundaries,
            outcome: self.outcome,
            profile_id: &self.profile_id,
            progress: &self.progress,
            proof_input_key: &self.proof_input_key,
            qualified_name: &self.qualified_name,
            sidecar_file: &self.sidecar_file,
            sidecar_sha256: &self.sidecar_sha256,
            source_file: &self.source_file,
            source_sha256: &self.source_sha256,
            target_id: &self.target_id,
            theorem_digest: &self.theorem_digest,
            transitive_headers_sha256: &self.transitive_headers_sha256,
        };
        Ok(canonical_json_sha256(&payload)?)
    }
}

/// Complete self-contained replay bundle manifest (`bundle.json`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BundleManifest {
    pub schema_version: u32,
    pub kind: String,
    pub created_at: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_revision: Option<String>,
    #[serde(default)]
    pub source_dirty: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub project_manifest_path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub project_manifest_sha256: Option<String>,
    pub proof_scope: ProofScope,
    pub strategy: String,
    pub toolchain: ToolchainIdentity,
    pub boundary_registry_path: String,
    pub boundary_registry_sha256: String,
    pub boundary_entry_count: usize,
    pub profiles: BTreeMap<String, BundledProfileConfig>,
    pub files: BTreeMap<String, BundledFileRecord>,
    pub targets: Vec<BundledTargetVerdict>,
    pub overall_verdict: ProofStatus,
    pub progress: ProgressRecord,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub telemetry: Option<PhaseTelemetry>,
    pub bundle_sha256: String,
}

fn write_canonical_json<T: Serialize + ?Sized, W: Write>(
    writer: &mut W,
    value: &T,
) -> Result<(), IncrementalError> {
    let mut v = serde_json::to_value(value)?;
    v.sort_all_objects();
    serde_json::to_writer(writer, &v)?;
    Ok(())
}

fn stream_write_manifest_atomic(
    path: &Path,
    manifest: &BundleManifest,
) -> Result<(), IncrementalError> {
    reject_symlink_ancestors(path, None)?;
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            return Err(IncrementalError::Integrity(format!(
                "refusing to overwrite symlink `{}`",
                path.display()
            )));
        }
    }
    let parent = path.parent().ok_or_else(|| {
        IncrementalError::Integrity(format!("manifest path `{}` has no parent", path.display()))
    })?;
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("bundle.json");
    let tmp_path = parent.join(format!(".{file_name}.tmp.{}", std::process::id()));
    let write_res = (|| -> Result<(), IncrementalError> {
        let file = fs::File::create(&tmp_path).map_err(|source| IncrementalError::Io {
            path: tmp_path.clone(),
            source,
        })?;
        let mut writer = BufWriter::with_capacity(256 * 1024, file);
        serde_json::to_writer_pretty(&mut writer, manifest)?;
        writer.write_all(b"\n").map_err(|source| IncrementalError::Io {
            path: tmp_path.clone(),
            source,
        })?;
        writer.flush().map_err(|source| IncrementalError::Io {
            path: tmp_path.clone(),
            source,
        })?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }
    fs::rename(&tmp_path, path).map_err(|source| IncrementalError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    Ok(())
}

impl BundleManifest {
    /// Compute canonical SHA-256 over the manifest body (excluding `bundle_sha256`)
    /// by streaming each target individually into SHA-256 so large 50k+ target
    /// manifests never materialize a multi-gigabyte intermediate `serde_json::Value`.
    pub fn compute_bundle_sha256(&self) -> Result<String, IncrementalError> {
        let mut digest = Sha256::new();
        let write_field =
            |d: &mut Sha256, comma: bool, key: &str| -> Result<(), IncrementalError> {
                if comma {
                    d.update(b",");
                }
                serde_json::to_writer(&mut *d, key)?;
                d.update(b":");
                Ok(())
            };
        digest.update(b"{");
        write_field(&mut digest, false, "boundary_entry_count")?;
        write_canonical_json(&mut digest, &self.boundary_entry_count)?;
        write_field(&mut digest, true, "boundary_registry_path")?;
        write_canonical_json(&mut digest, &self.boundary_registry_path)?;
        write_field(&mut digest, true, "boundary_registry_sha256")?;
        write_canonical_json(&mut digest, &self.boundary_registry_sha256)?;
        write_field(&mut digest, true, "created_at")?;
        write_canonical_json(&mut digest, &self.created_at)?;
        write_field(&mut digest, true, "files")?;
        write_canonical_json(&mut digest, &self.files)?;
        write_field(&mut digest, true, "kind")?;
        write_canonical_json(&mut digest, &self.kind)?;
        write_field(&mut digest, true, "overall_verdict")?;
        write_canonical_json(&mut digest, &self.overall_verdict)?;
        write_field(&mut digest, true, "profiles")?;
        write_canonical_json(&mut digest, &self.profiles)?;
        write_field(&mut digest, true, "progress")?;
        write_canonical_json(&mut digest, &self.progress)?;
        write_field(&mut digest, true, "project_manifest_path")?;
        write_canonical_json(&mut digest, &self.project_manifest_path)?;
        write_field(&mut digest, true, "project_manifest_sha256")?;
        write_canonical_json(&mut digest, &self.project_manifest_sha256)?;
        write_field(&mut digest, true, "proof_scope")?;
        write_canonical_json(&mut digest, &self.proof_scope)?;
        write_field(&mut digest, true, "schema_version")?;
        write_canonical_json(&mut digest, &self.schema_version)?;
        write_field(&mut digest, true, "source_dirty")?;
        write_canonical_json(&mut digest, &self.source_dirty)?;
        write_field(&mut digest, true, "source_revision")?;
        write_canonical_json(&mut digest, &self.source_revision)?;
        write_field(&mut digest, true, "strategy")?;
        write_canonical_json(&mut digest, &self.strategy)?;
        write_field(&mut digest, true, "targets")?;
        digest.update(b"[");
        for (idx, target) in self.targets.iter().enumerate() {
            if idx > 0 {
                digest.update(b",");
            }
            write_canonical_json(&mut digest, target)?;
        }
        digest.update(b"]");
        write_field(&mut digest, true, "telemetry")?;
        write_canonical_json(&mut digest, &self.telemetry)?;
        write_field(&mut digest, true, "toolchain")?;
        write_canonical_json(&mut digest, &self.toolchain)?;
        digest.update(b"}");
        Ok(hex::encode(digest.finalize()))
    }

    /// Recompute `target_sha256` for all targets and `bundle_sha256` for the manifest.
    pub fn seal(&mut self) -> Result<(), IncrementalError> {
        self.targets
            .sort_by(|a, b| (&a.profile_id, &a.target_id).cmp(&(&b.profile_id, &b.target_id)));
        for t in &mut self.targets {
            t.assumptions.sort();
            t.assumptions.dedup();
            t.matched_boundaries.sort();
            t.matched_boundaries.dedup();
            t.progress.premises.sort();
            t.progress.premises.dedup();
            t.target_sha256 = t.compute_target_sha256()?;
        }
        self.bundle_sha256 = self.compute_bundle_sha256()?;
        Ok(())
    }
}

/// Summary returned by `inspect_replay_bundle`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BundleInspection {
    pub schema_version: u32,
    pub kind: String,
    pub bundle_path: String,
    pub created_at: String,
    pub source_revision: Option<String>,
    pub proof_scope: ProofScope,
    pub strategy: String,
    pub overall_verdict: ProofStatus,
    pub progress_discharged_by_safety: bool,
    pub profile_ids: Vec<String>,
    pub target_count: usize,
    pub pinned_file_count: usize,
    pub boundary_entry_count: usize,
    pub boundary_registry_sha256: String,
    pub bundle_sha256: String,
    pub cache_hits: usize,
    pub cache_misses: usize,
    pub verdict_counts: BTreeMap<String, usize>,
}

/// Options controlling Phase 1 replay bundle verification.
#[derive(Debug, Clone, Default)]
pub struct ReplayOptions {
    /// Optional live repository directory to verify all pinned sources, sidecars,
    /// transitive `#include` headers, boundary registry, and project manifest against.
    pub verify_against_source: Option<PathBuf>,
    /// Strict mode: also requires non-empty `targets`, valid `bundle_sha256`,
    /// pinned boundary registry validation, and rejects `source_dirty == true`.
    pub strict: bool,
    /// Optional expected `toolkit_digest` to verify against.
    pub expected_toolkit_digest: Option<String>,
    /// Include search directories used when re-tracing transitive headers against
    /// `verify_against_source`.
    pub include_dirs: Vec<String>,
}

/// Result of Phase 1 replay verification (`replay_bundle`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReplayReport {
    pub schema_version: u32,
    pub kind: String,
    pub passed: bool,
    pub bundle_path: String,
    pub bundle_sha256: String,
    pub proof_scope: ProofScope,
    pub strategy: String,
    pub overall_verdict: ProofStatus,
    pub verified_files: usize,
    pub verified_targets: usize,
    pub evidence_coverage: crate::obligations::EvidenceCoverage,
    pub verified_profiles: usize,
    pub verified_against_source: bool,
    pub progress_discharged_by_safety: bool,
}

/// Individual mismatch reported by Phase 2 clean-vs-incremental equivalence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EquivalenceMismatch {
    pub field: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub profile_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_id: Option<String>,
    pub clean_value: String,
    pub incremental_value: String,
}

/// Result of Phase 2 clean-vs-incremental equivalence comparison.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EquivalenceReport {
    pub schema_version: u32,
    pub kind: String,
    pub equivalent: bool,
    pub clean_bundle_sha256: String,
    pub incremental_bundle_sha256: String,
    pub checked_profile_count: usize,
    pub checked_target_pairs: usize,
    pub mismatches: Vec<EquivalenceMismatch>,
}

fn ensure_fresh_output_dir(out_dir: &Path) -> Result<(), IncrementalError> {
    reject_symlink_ancestors(out_dir, None)?;
    if let Ok(meta) = fs::symlink_metadata(out_dir) {
        if meta.file_type().is_symlink() {
            return Err(IncrementalError::Integrity(format!(
                "refusing symlinked bundle output directory `{}`",
                out_dir.display()
            )));
        }
        if !meta.file_type().is_dir() {
            return Err(IncrementalError::Integrity(format!(
                "bundle output path `{}` exists and is not a directory",
                out_dir.display()
            )));
        }
        let mut entries = fs::read_dir(out_dir).map_err(|source| IncrementalError::Io {
            path: out_dir.to_path_buf(),
            source,
        })?;
        if entries.next().is_some() {
            return Err(IncrementalError::Integrity(format!(
                "bundle output directory `{}` must be empty or non-existent",
                out_dir.display()
            )));
        }
    } else {
        fs::create_dir_all(out_dir).map_err(|source| IncrementalError::Io {
            path: out_dir.to_path_buf(),
            source,
        })?;
        reject_symlink_ancestors(out_dir, None)?;
    }
    Ok(())
}

/// Export a self-contained replay bundle directory containing `bundle.json` and
/// every pinned file copied under `files/<relpath>`.
///
/// Refuses symlinks on `out_dir` or any source file, and verifies every file's
/// SHA-256 and size before sealing `bundle.json` atomically.
pub fn export_replay_bundle(
    mut manifest: BundleManifest,
    file_contents: &BTreeMap<String, Vec<u8>>,
    out_dir: &Path,
) -> Result<BundleManifest, IncrementalError> {
    ensure_fresh_output_dir(out_dir)?;

    let files_root = out_dir.join("files");
    fs::create_dir_all(&files_root).map_err(|source| IncrementalError::Io {
        path: files_root.clone(),
        source,
    })?;

    for (relpath, rec) in &mut manifest.files {
        if !is_normalized_relpath(relpath) || !is_normalized_relpath(&rec.bundle_relpath) {
            return Err(IncrementalError::Integrity(format!(
                "pinned file path `{relpath}` / `{}` must be a normalized relative path",
                rec.bundle_relpath
            )));
        }
        let bytes = file_contents.get(relpath).ok_or_else(|| {
            IncrementalError::Integrity(format!(
                "missing file contents for pinned bundle file `{relpath}`"
            ))
        })?;
        let digest = sha256_bytes(bytes);
        rec.sha256 = digest;
        rec.size_bytes = bytes.len() as u64;

        let dest = strict_contained_path(out_dir, &rec.bundle_relpath)?;
        atomic_write_bytes(&dest, bytes)?;
    }

    manifest.seal()?;
    let manifest_path = strict_contained_path(out_dir, BUNDLE_MANIFEST_FILENAME)?;
    stream_write_manifest_atomic(&manifest_path, &manifest)?;
    Ok(manifest)
}

// Each export captures one copy per checked source or sidecar. Keep the caller's
// path checks per verdict and never reuse a pin belonging to another role.
fn pin_report_file(
    files: &mut BTreeMap<String, BundledFileRecord>,
    contents: &mut BTreeMap<String, Vec<u8>>,
    rel: &str,
    path: &Path,
    role: BundledFileRole,
) -> Result<String, IncrementalError> {
    let existing = files.get(rel).filter(|pin| pin.role == role);
    if let Some(pin) = existing {
        // A skipped C++ row may have pinned only its source. Recheck that
        // source before pairing it with a sidecar that appeared later.
        let complete = if role == BundledFileRole::Source && !rel.ends_with(".rs") {
            let spec = format!("{rel}.contracts");
            files
                .get(&spec)
                .is_some_and(|p| p.role == BundledFileRole::Sidecar)
                && contents.contains_key(&spec)
        } else {
            true
        };
        if complete && contents.contains_key(rel) {
            return Ok(pin.sha256.clone());
        }
    }

    let bytes = read_regular_bytes(path)?;
    let sha = sha256_bytes(&bytes);
    if existing.is_some_and(|pin| pin.sha256 != sha) {
        return Err(IncrementalError::Integrity(format!(
            "source file `{rel}` changed during report export"
        )));
    }
    let record = |name: &str, role| BundledFileRecord {
        relpath: name.to_owned(),
        bundle_relpath: format!("files/{name}"),
        role,
        sha256: sha.clone(),
        size_bytes: bytes.len() as u64,
    };
    files
        .entry(rel.to_owned())
        .or_insert_with(|| record(rel, role));
    // Inline specifications always come from the same read as their source.
    if role == BundledFileRole::Source && rel.ends_with(".rs") {
        let inline = format!("inline/{rel}");
        files
            .entry(inline.clone())
            .or_insert_with(|| record(&inline, BundledFileRole::InlineSpec));
        contents.entry(inline).or_insert_with(|| bytes.clone());
    }
    contents.entry(rel.to_owned()).or_insert(bytes);
    Ok(sha)
}

/// Export a replay bundle from an existing sealed `contracts` run directory
/// (`run.json` validated via [`validate_run_seal_with_bytes`]).
///
/// - If the sealed run already contains `replay-bundle.json` (a `BundleManifest`
///   artifact), its referenced files are pinned from `source_root` (defaulting
///   to `run.manifest.source_root`) and exported into `out_dir`.
/// - Otherwise, packages each artifact from the bytes checked against the run
///   seal. Rows from a decoded verification report share one source and sidecar
///   snapshot per path and role within the export. Without a usable report the
///   bundle stays at `ProofScope::SourceContracts` with `overall_verdict = Unproved`.
pub fn export_replay_bundle_from_run(
    run_dir: &Path,
    out_dir: &Path,
    source_root_override: Option<&Path>,
) -> Result<BundleManifest, IncrementalError> {
    const EMBEDDED_BUNDLE: &str = "replay-bundle.json";
    let (mut validated, mut raw) =
        validate_run_seal_with_bytes(run_dir, |run| !run.artifacts.contains_key(EMBEDDED_BUNDLE))?;
    let source_root = match source_root_override {
        Some(p) => p.to_path_buf(),
        None => PathBuf::from(&validated.manifest.source_root),
    };
    reject_symlink_ancestors(&source_root, None)?;
    if let Ok(meta) = fs::symlink_metadata(&source_root) {
        if meta.file_type().is_symlink() {
            return Err(IncrementalError::Integrity(format!(
                "refusing symlinked source_root `{}`",
                source_root.display()
            )));
        }
    }

    // Case 1: Sealed run carries a complete `replay-bundle.json` manifest artifact.
    if let Some(bundle_val) = validated.artifacts.remove(EMBEDDED_BUNDLE) {
        let manifest: BundleManifest = serde_json::from_value(bundle_val)?;
        let mut contents = BTreeMap::new();
        for (rel, rec) in &manifest.files {
            // Strictly validate rec.bundle_relpath against run_dir BEFORE checking existence or reading!
            let candidate_run_file = strict_contained_path(run_dir, &rec.bundle_relpath)?;
            let bytes = if fs::symlink_metadata(&candidate_run_file).is_ok() {
                read_regular_bytes(&candidate_run_file)?
            } else {
                let src_file = strict_contained_path(&source_root, rel)?;
                read_regular_bytes(&src_file)?
            };
            let actual_sha = sha256_bytes(&bytes);
            if is_valid_sha256_hex(&rec.sha256) && actual_sha != rec.sha256 {
                return Err(IncrementalError::Integrity(format!(
                    "source file `{rel}` changed since run was sealed: expected `{}`, got `{actual_sha}`",
                    rec.sha256
                )));
            }
            contents.insert(rel.clone(), bytes);
        }
        return export_replay_bundle(manifest, &contents, out_dir);
    }

    // Case 2: Package sealed run artifacts into an honest `source-contracts` replay bundle.
    let mut files = BTreeMap::new();
    let mut contents = BTreeMap::new();

    for artifact_name in validated.manifest.artifacts.keys() {
        strict_contained_path(run_dir, artifact_name)?;
        let bytes = raw.remove(artifact_name).ok_or_else(|| {
            IncrementalError::Integrity(format!("missing validated artifact `{artifact_name}`"))
        })?;
        let rel = format!("run/{artifact_name}");
        let bundle_rel = format!("files/run/{artifact_name}");
        files.insert(
            rel.clone(),
            BundledFileRecord {
                relpath: rel.clone(),
                bundle_relpath: bundle_rel,
                role: BundledFileRole::RunArtifact,
                sha256: String::new(),
                size_bytes: bytes.len() as u64,
            },
        );
        contents.insert(rel, bytes);
    }

    // Pin contracts.toml and boundary registry if present in source_root.
    let mut project_manifest_path = None;
    let mut project_manifest_sha256 = None;
    let mut boundary_registry_path = "contracts/boundaries.toml".to_string();
    let mut boundary_registry_sha256 = canonical_json_sha256(&json!({}))?;
    let mut boundary_entry_count = 0usize;
    let mut toolchain = ToolchainIdentity {
        image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".to_string(),
        lock_file: "contracts/toolchain.lock".to_string(),
        lock_sha256: sha256_bytes(b"unpinned-run-export"),
        antt_kernel: "both".to_string(),
        allow_axioms: false,
        allow_holes: false,
        toolkit_digest: sha256_bytes(env!("CARGO_PKG_VERSION").as_bytes()),
    };
    let mut profiles = BTreeMap::new();

    if source_root.is_dir()
        && !fs::symlink_metadata(&source_root)
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(true)
    {
        let cfg_rel = "contracts.toml";
        if let Ok(cfg_path) = strict_contained_path(&source_root, cfg_rel) {
            if cfg_path.is_file() {
                if let Ok(cfg_bytes) = read_regular_bytes(&cfg_path) {
                    let cfg_sha = sha256_bytes(&cfg_bytes);
                    if let Ok(cfg_text) = std::str::from_utf8(&cfg_bytes) {
                        if let Ok(cfg) = contracts_schema::parse_config_str(cfg_text) {
                            project_manifest_path = Some(cfg_rel.to_string());
                            project_manifest_sha256 = Some(cfg_sha.clone());
                            files.insert(
                                cfg_rel.to_string(),
                                BundledFileRecord {
                                    relpath: cfg_rel.to_string(),
                                    bundle_relpath: format!("files/{cfg_rel}"),
                                    role: BundledFileRole::ProjectManifest,
                                    sha256: cfg_sha,
                                    size_bytes: cfg_bytes.len() as u64,
                                },
                            );
                            contents.insert(cfg_rel.to_string(), cfg_bytes.clone());

                            toolchain.image = cfg.toolchain.image.clone();
                            toolchain.lock_file = cfg.toolchain.lock_file.clone();
                            toolchain.antt_kernel = cfg.toolchain.antt_kernel.clone();
                            toolchain.allow_axioms = cfg.toolchain.allow_axioms;
                            toolchain.allow_holes = cfg.toolchain.allow_holes;
                            if let Ok(lock_path) =
                                strict_contained_path(&source_root, &cfg.toolchain.lock_file)
                            {
                                if lock_path.is_file() {
                                    if let Ok(lock_bytes) = read_regular_bytes(&lock_path) {
                                        toolchain.lock_sha256 = sha256_bytes(&lock_bytes);
                                    }
                                }
                            }

                            boundary_registry_path = cfg.boundaries.registry.clone();
                            for (pid, pcfg) in &cfg.profiles {
                                let cfg_json = serde_json::to_value(pcfg)?;
                                let mut full_cfg = json!({
                                    "profile_id": pid,
                                    "config": cfg_json,
                                });
                                if let Some(obj) = full_cfg.as_object_mut() {
                                    if let Some(s) = &pcfg.std {
                                        obj.insert("std".to_string(), json!(s));
                                    }
                                    if let Some(m) = &pcfg.mode {
                                        obj.insert("mode".to_string(), json!(m));
                                    }
                                }
                                let fp = canonical_json_sha256(&full_cfg)?;
                                profiles.insert(
                                    pid.clone(),
                                    BundledProfileConfig {
                                        profile_id: pid.clone(),
                                        std: pcfg.std.clone(),
                                        mode: pcfg.mode.clone(),
                                        configuration: full_cfg,
                                        configuration_fingerprint: fp,
                                        status: "checked".to_string(),
                                        checked_targets: 0,
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }

        // Pin boundary registry if present
        let reg_candidates = [
            boundary_registry_path.clone(),
            "contracts/boundaries.toml".to_string(),
        ];
        for cand in reg_candidates {
            if let Ok(reg_path) = strict_contained_path(&source_root, &cand) {
                if reg_path.is_file() {
                    let reg_bytes = read_regular_bytes(&reg_path)?;
                    let reg_text = String::from_utf8(reg_bytes.clone()).map_err(|e| {
                        IncrementalError::Integrity(format!(
                            "boundary registry `{cand}` is not valid UTF-8: {e}"
                        ))
                    })?;
                    let reg = parse_registry_toml(&reg_text)?;
                    validate_registry(&reg, &source_root, false)?;
                    boundary_registry_path = cand.clone();
                    boundary_registry_sha256 = registry_digest(&reg)?;
                    boundary_entry_count = reg.entries.len();
                    files.insert(
                        cand.clone(),
                        BundledFileRecord {
                            relpath: cand.clone(),
                            bundle_relpath: format!("files/{cand}"),
                            role: BundledFileRole::BoundaryRegistry,
                            sha256: sha256_bytes(&reg_bytes),
                            size_bytes: reg_bytes.len() as u64,
                        },
                    );
                    contents.insert(cand, reg_bytes);
                    break;
                }
            }
        }
    }

    let mut proof_scope = ProofScope::SourceContracts;
    let mut targets: Vec<BundledTargetVerdict> = Vec::new();
    let mut overall_verdict = ProofStatus::Unproved;

    // Populate real source-linked target verdicts when `verification-report.json` is present.
    if let Some(report_val) = validated.artifacts.remove("verification-report.json") {
        if let Ok(receipt) =
            serde_json::from_value::<contracts_verify::VerificationReceipt>(report_val)
        {
            proof_scope = ProofScope::SourceProofs;
            let report_profile = receipt.profile.clone();
            if !profiles.contains_key(&report_profile) {
                let p_cfg = json!({ "profile_id": report_profile });
                let fp = canonical_json_sha256(&p_cfg)?;
                profiles.insert(
                    report_profile.clone(),
                    BundledProfileConfig {
                        profile_id: report_profile.clone(),
                        std: None,
                        mode: None,
                        configuration: p_cfg,
                        configuration_fingerprint: fp,
                        status: "checked".to_string(),
                        checked_targets: 0,
                    },
                );
            }
            let profile_fp = profiles[&report_profile].configuration_fingerprint.clone();
            let canonical_root = fs::canonicalize(&source_root).unwrap_or_else(|_| source_root.clone());

            for v in &receipt.verdicts {
                // Normalize source_file relative to source_root.
                let sf_path = Path::new(&v.source_file);
                let rel_source = if sf_path.is_absolute() {
                    sf_path
                        .strip_prefix(&canonical_root)
                        .or_else(|_| sf_path.strip_prefix(&source_root))
                        .map(|p| p.to_string_lossy().replace('\\', "/"))
                        .unwrap_or_else(|_| v.source_file.clone())
                } else {
                    v.source_file.replace('\\', "/")
                };
                if !is_normalized_relpath(&rel_source) {
                    continue;
                }
                let Ok(src_full) = strict_contained_path(&source_root, &rel_source) else {
                    continue;
                };
                if !src_full.is_file() {
                    continue;
                }
                let src_sha = pin_report_file(
                    &mut files,
                    &mut contents,
                    &rel_source,
                    &src_full,
                    BundledFileRole::Source,
                )?;

                let (sidecar_rel, sidecar_sha) = if rel_source.ends_with(".rs") {
                    (format!("inline/{rel_source}"), src_sha.clone())
                } else {
                    let sc_cand = format!("{rel_source}.contracts");
                    let Ok(sc_full) = strict_contained_path(&source_root, &sc_cand) else {
                        continue;
                    };
                    if !sc_full.is_file() {
                        continue;
                    }
                    let sc_sha = pin_report_file(
                        &mut files,
                        &mut contents,
                        &sc_cand,
                        &sc_full,
                        BundledFileRole::Sidecar,
                    )?;
                    (sc_cand, sc_sha)
                };

                let mut generated_inputs = BTreeMap::new();
                let mut checks = BTreeMap::new();
                let mut theorem_digest = canonical_json_sha256(&v.theorem_names)?;
                if let Some(ref antt) = v.antt_receipt {
                    if antt.verify_integrity().is_ok()
                        && antt.elaboration.exit_code == 0
                        && antt.dual_kernel.terminal_passed
                        && !antt.allow_axioms_used
                        && !antt.allow_holes_used
                        && is_valid_sha256_hex(&antt.receipt_sha256)
                    {
                        if let Some(lib_sha) = antt
                            .input_digests
                            .get("src/Lib.antt")
                            .filter(|s| is_valid_sha256_hex(s))
                        {
                            theorem_digest = lib_sha.clone();
                            generated_inputs.insert("antt_lib_sha256".into(), json!(lib_sha));
                            generated_inputs.insert(
                                "antt_receipt_sha256".into(),
                                json!(antt.receipt_sha256),
                            );
                            checks.insert(
                                "source_to_model".into(),
                                CheckReceipt {
                                    status: "checked".into(),
                                    log_sha256: Some(lib_sha.clone()),
                                    selected_verdict: None,
                                    retained_artifacts: None,
                                },
                            );
                            checks.insert(
                                "source_contract".into(),
                                CheckReceipt {
                                    status: "checked".into(),
                                    log_sha256: Some(antt.receipt_sha256.clone()),
                                    selected_verdict: None,
                                    retained_artifacts: None,
                                },
                            );
                            checks.insert(
                                "source_contract_kernel".into(),
                                CheckReceipt {
                                    status: "checked".into(),
                                    log_sha256: Some(antt.receipt_sha256.clone()),
                                    selected_verdict: None,
                                    retained_artifacts: None,
                                },
                            );
                        }
                    }
                }

                let matched_boundaries: Vec<String> = v
                    .active_boundaries
                    .iter()
                    .map(|b| b.boundary_id.clone())
                    .collect();
                let transitive_headers_sha256 = sha256_bytes(b"");
                let dependency_fingerprint =
                    canonical_json_sha256(&(rel_source.as_str(), src_sha.as_str()))?;
                let proof_input_key = CacheKeyInputs {
                    profile_id: report_profile.clone(),
                    profile_configuration_fingerprint: profile_fp.clone(),
                    target_id: v.target_id.clone(),
                    qualified_name: v.qualified_name.clone(),
                    strategy: "shared".to_string(),
                    proof_scope,
                    source_sha256: src_sha.clone(),
                    sidecar_sha256: sidecar_sha.clone(),
                    transitive_headers_sha256: transitive_headers_sha256.clone(),
                    dependency_fingerprint: dependency_fingerprint.clone(),
                    boundary_registry_sha256: boundary_registry_sha256.clone(),
                    toolchain_digest: toolchain.toolkit_digest.clone(),
                    theorem_digest: theorem_digest.clone(),
                    assumptions: Vec::new(),
                    progress_premises: v.progress.premises.clone(),
                }
                .compute_key()?;

                let row = BundledTargetVerdict {
                    profile_id: report_profile.clone(),
                    target_id: v.target_id.clone(),
                    qualified_name: v.qualified_name.clone(),
                    source_file: rel_source,
                    sidecar_file: sidecar_rel,
                    annotation_status: v.annotation_status,
                    outcome: v.proof_status,
                    proof_input_key,
                    theorem_digest,
                    source_sha256: src_sha,
                    sidecar_sha256: sidecar_sha,
                    transitive_headers_sha256,
                    dependency_fingerprint,
                    assumptions: Vec::new(),
                    matched_boundaries,
                    progress: v.progress.clone(),
                    checks,
                    generated_inputs,
                    cache_hit: false,
                    target_sha256: String::new(),
                };
                if matches!(row.outcome, ProofStatus::Proved | ProofStatus::Conditional) {
                    if let Some(p) = profiles.get_mut(&report_profile) {
                        p.checked_targets += 1;
                    }
                }
                targets.push(row);
            }

            if !targets.is_empty() {
                overall_verdict = if targets.iter().any(|t| t.outcome == ProofStatus::ToolError) {
                    ProofStatus::ToolError
                } else if targets.iter().any(|t| t.outcome == ProofStatus::Violated) {
                    ProofStatus::Violated
                } else if targets.iter().any(|t| t.outcome == ProofStatus::Unsupported) {
                    ProofStatus::Unsupported
                } else if targets.iter().any(|t| t.outcome == ProofStatus::Unproved) {
                    ProofStatus::Unproved
                } else if targets.iter().any(|t| t.outcome == ProofStatus::Conditional)
                    || boundary_entry_count > 0
                {
                    ProofStatus::Conditional
                } else {
                    ProofStatus::Proved
                };
            }
        }
    }

    if profiles.is_empty() {
        let default_cfg = json!({ "profile_id": "default" });
        let fp = canonical_json_sha256(&default_cfg)?;
        profiles.insert(
            "default".to_string(),
            BundledProfileConfig {
                profile_id: "default".to_string(),
                std: None,
                mode: None,
                configuration: default_cfg,
                configuration_fingerprint: fp,
                status: "checked".to_string(),
                checked_targets: 0,
            },
        );
    }

    let manifest = BundleManifest {
        schema_version: REPLAY_BUNDLE_SCHEMA_VERSION,
        kind: REPLAY_BUNDLE_KIND.to_string(),
        created_at: Utc::now().to_rfc3339(),
        source_revision: None,
        source_dirty: false,
        project_manifest_path,
        project_manifest_sha256,
        proof_scope,
        strategy: "shared".to_string(),
        toolchain,
        boundary_registry_path,
        boundary_registry_sha256,
        boundary_entry_count,
        profiles,
        files,
        targets,
        overall_verdict,
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: Vec::new(),
        },
        telemetry: None,
        bundle_sha256: String::new(),
    };

    export_replay_bundle(manifest, &contents, out_dir)
}

/// Resolve a replay bundle path (directory containing `bundle.json` or direct
/// `bundle.json` file), rejecting symlinks at the target or any ancestor.
pub fn load_replay_bundle(
    bundle_path: &Path,
) -> Result<(PathBuf, Option<PathBuf>, BundleManifest), IncrementalError> {
    reject_symlink_ancestors(bundle_path, None)?;
    let meta = fs::symlink_metadata(bundle_path).map_err(|source| IncrementalError::Io {
        path: bundle_path.to_path_buf(),
        source,
    })?;
    if meta.file_type().is_symlink() {
        return Err(IncrementalError::Integrity(format!(
            "refusing symlinked replay bundle path `{}`",
            bundle_path.display()
        )));
    }

    let (manifest_path, bundle_dir) = if meta.file_type().is_dir() {
        let mp = strict_contained_path(bundle_path, BUNDLE_MANIFEST_FILENAME)?;
        (mp, Some(bundle_path.to_path_buf()))
    } else if meta.file_type().is_file() {
        (bundle_path.to_path_buf(), None)
    } else {
        return Err(IncrementalError::Integrity(format!(
            "replay bundle path `{}` is neither a regular file nor a directory",
            bundle_path.display()
        )));
    };

    let raw = read_regular_to_string(&manifest_path)?;
    let manifest: BundleManifest = serde_json::from_str(&raw).map_err(|e| {
        IncrementalError::Integrity(format!(
            "invalid replay bundle JSON at `{}`: {e}",
            manifest_path.display()
        ))
    })?;

    if manifest.schema_version != REPLAY_BUNDLE_SCHEMA_VERSION {
        return Err(IncrementalError::Integrity(format!(
            "unsupported replay bundle schema_version {} (expected {REPLAY_BUNDLE_SCHEMA_VERSION})",
            manifest.schema_version
        )));
    }
    if manifest.kind != REPLAY_BUNDLE_KIND {
        return Err(IncrementalError::Integrity(format!(
            "unsupported replay bundle kind {:?} (expected {REPLAY_BUNDLE_KIND:?})",
            manifest.kind
        )));
    }

    Ok((manifest_path, bundle_dir, manifest))
}

/// Inspect a replay bundle and summarize its metadata, profiles, targets, and digests.
pub fn inspect_replay_bundle(bundle_path: &Path) -> Result<BundleInspection, IncrementalError> {
    let (manifest_path, _, manifest) = load_replay_bundle(bundle_path)?;

    let mut verdict_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cache_hits = 0usize;
    let mut cache_misses = 0usize;
    for t in &manifest.targets {
        *verdict_counts.entry(t.outcome.to_string()).or_insert(0) += 1;
        if t.cache_hit {
            cache_hits += 1;
        } else {
            cache_misses += 1;
        }
    }

    Ok(BundleInspection {
        schema_version: manifest.schema_version,
        kind: manifest.kind,
        bundle_path: manifest_path.display().to_string(),
        created_at: manifest.created_at,
        source_revision: manifest.source_revision,
        proof_scope: manifest.proof_scope,
        strategy: manifest.strategy,
        overall_verdict: manifest.overall_verdict,
        progress_discharged_by_safety: manifest.progress.discharged_by_safety,
        profile_ids: manifest.profiles.keys().cloned().collect(),
        target_count: manifest.targets.len(),
        pinned_file_count: manifest.files.len(),
        boundary_entry_count: manifest.boundary_entry_count,
        boundary_registry_sha256: manifest.boundary_registry_sha256,
        bundle_sha256: manifest.bundle_sha256,
        cache_hits,
        cache_misses,
        verdict_counts,
    })
}

/// Phase 1: Verify replay bundle integrity, stage separation, `#219` boundary
/// non-promotion, cross-profile distinctness, check receipts, bundled files,
/// and optional live `--verify-against-source <dir>` consistency fail-closed.
pub fn replay_bundle(
    bundle_path: &Path,
    opts: &ReplayOptions,
) -> Result<ReplayReport, IncrementalError> {
    replay_bundle_with_manifest(bundle_path, opts).map(|(report, _)| report)
}

/// Perform the same fresh verification as [`replay_bundle`] and return the exact
/// manifest that passed all requested checks. Consumers can compare these
/// snapshots without reopening a path that may have changed during replay.
pub fn replay_bundle_with_manifest(
    bundle_path: &Path,
    opts: &ReplayOptions,
) -> Result<(ReplayReport, BundleManifest), IncrementalError> {
    let (manifest_path, bundle_dir, manifest) = load_replay_bundle(bundle_path)?;

    // 1. Recompute top-level bundle_sha256 BEFORE trusting any claims.
    if !is_valid_sha256_hex(&manifest.bundle_sha256) {
        return Err(IncrementalError::Integrity(
            "replay bundle `bundle_sha256` is not a valid 64-hex SHA-256".to_string(),
        ));
    }
    let expected_bundle_sha = manifest.compute_bundle_sha256()?;
    if manifest.bundle_sha256 != expected_bundle_sha {
        return Err(IncrementalError::Integrity(format!(
            "tampered replay bundle: bundle_sha256 `{}` != recomputed `{expected_bundle_sha}`",
            manifest.bundle_sha256
        )));
    }

    // 2. Validate strategy, toolchain, and progress separation.
    validate_strategy(&manifest.strategy)?;
    manifest.toolchain.validate()?;
    if let Some(ref expected_tk) = opts.expected_toolkit_digest {
        if manifest.toolchain.toolkit_digest != *expected_tk {
            return Err(IncrementalError::Integrity(format!(
                "tampered toolkit_digest: bundle has `{}`, expected `{expected_tk}`",
                manifest.toolchain.toolkit_digest
            )));
        }
    }
    manifest.progress.validate()?;
    if manifest.progress.outcome == ProofStatus::Proved {
        return Err(IncrementalError::Replay(
            "top-level progress.outcome cannot claim unconditional `proved`".to_string(),
        ));
    }

    if opts.strict && bundle_dir.is_none() {
        return Err(IncrementalError::Integrity(
            "strict replay requires a bundle directory containing pinned files (bare bundle.json rejected)"
                .to_string(),
        ));
    }

    if opts.strict && manifest.source_dirty {
        return Err(IncrementalError::Replay(
            "strict replay rejects bundles recorded from a dirty working tree (`source_dirty=true`)"
                .to_string(),
        ));
    }

    // 3. Validate boundary registry metadata & mandatory pinned file presence/roles.
    if !is_normalized_relpath(&manifest.boundary_registry_path) {
        return Err(IncrementalError::Integrity(format!(
            "boundary_registry_path `{}` is not a normalized relative path",
            manifest.boundary_registry_path
        )));
    }
    if !is_valid_sha256_hex(&manifest.boundary_registry_sha256) {
        return Err(IncrementalError::Integrity(
            "boundary_registry_sha256 is not a valid 64-hex SHA-256".to_string(),
        ));
    }
    let reg_rec = manifest
        .files
        .get(&manifest.boundary_registry_path)
        .ok_or_else(|| {
            IncrementalError::Integrity(format!(
                "manifest.files is missing required pinned boundary registry `{}`",
                manifest.boundary_registry_path
            ))
        })?;
    if reg_rec.role != BundledFileRole::BoundaryRegistry {
        return Err(IncrementalError::Integrity(format!(
            "pinned boundary registry `{}` has wrong role {:?} (expected BoundaryRegistry)",
            manifest.boundary_registry_path, reg_rec.role
        )));
    }

    if let Some(ref pm_path) = manifest.project_manifest_path {
        let pm_rec = manifest.files.get(pm_path).ok_or_else(|| {
            IncrementalError::Integrity(format!(
                "manifest.files is missing declared project manifest `{pm_path}`"
            ))
        })?;
        if pm_rec.role != BundledFileRole::ProjectManifest {
            return Err(IncrementalError::Integrity(format!(
                "pinned project manifest `{pm_path}` has wrong role {:?} (expected ProjectManifest)",
                pm_rec.role
            )));
        }
        if let Some(ref pm_sha) = manifest.project_manifest_sha256 {
            if pm_sha != &pm_rec.sha256 {
                return Err(IncrementalError::Integrity(format!(
                    "project_manifest_sha256 `{pm_sha}` disagrees with pinned file `{}`",
                    pm_rec.sha256
                )));
            }
        }
    }

    // 4. Verify every pinned file inside the bundle directory (if directory bundle).
    let mut verified_files_set: BTreeSet<String> = BTreeSet::new();

    for (relpath, rec) in &manifest.files {
        if relpath != &rec.relpath {
            return Err(IncrementalError::Integrity(format!(
                "pinned file map key `{relpath}` disagrees with record relpath `{}`",
                rec.relpath
            )));
        }
        if !is_normalized_relpath(relpath) || !is_normalized_relpath(&rec.bundle_relpath) {
            return Err(IncrementalError::Integrity(format!(
                "invalid pinned file path `{relpath}` / `{}`",
                rec.bundle_relpath
            )));
        }
        if !is_valid_sha256_hex(&rec.sha256) {
            return Err(IncrementalError::Integrity(format!(
                "pinned file `{relpath}` has invalid sha256 `{}`",
                rec.sha256
            )));
        }

        if let Some(ref bdir) = bundle_dir {
            let full_bundled = strict_contained_path(bdir, &rec.bundle_relpath)?;
            let bytes = read_regular_bytes(&full_bundled)?;
            let actual_sha = sha256_bytes(&bytes);
            if actual_sha != rec.sha256 {
                return Err(IncrementalError::Integrity(format!(
                    "tampered bundled file `{}`: expected `{}`, got `{actual_sha}`",
                    rec.bundle_relpath, rec.sha256
                )));
            }
            if bytes.len() as u64 != rec.size_bytes {
                return Err(IncrementalError::Integrity(format!(
                    "bundled file `{}` size mismatch: expected {}, got {}",
                    rec.bundle_relpath,
                    rec.size_bytes,
                    bytes.len()
                )));
            }

            if rec.role == BundledFileRole::BoundaryRegistry {
                let text = String::from_utf8(bytes).map_err(|e| {
                    IncrementalError::Integrity(format!(
                        "bundled boundary registry `{relpath}` is not UTF-8: {e}"
                    ))
                })?;
                let reg = parse_registry_toml(&text)?;
                validate_registry(&reg, bdir, false)?;
                let reg_sha = registry_digest(&reg)?;
                if reg_sha != manifest.boundary_registry_sha256 {
                    return Err(IncrementalError::Integrity(format!(
                        "bundled boundary registry digest `{reg_sha}` disagrees with manifest `{}`",
                        manifest.boundary_registry_sha256
                    )));
                }
                if reg.entries.len() != manifest.boundary_entry_count {
                    return Err(IncrementalError::Integrity(format!(
                        "bundled boundary registry entry count {} disagrees with manifest {}",
                        reg.entries.len(),
                        manifest.boundary_entry_count
                    )));
                }
            }
            verified_files_set.insert(relpath.clone());
        }
    }

    // 5. Optional live `--verify-against-source <dir>` verification.
    let mut verified_against_source = false;
    if let Some(ref source_root) = opts.verify_against_source {
        reject_symlink_ancestors(source_root, None)?;
        let root_meta =
            fs::symlink_metadata(source_root).map_err(|source| IncrementalError::Io {
                path: source_root.clone(),
                source,
            })?;
        if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
            return Err(IncrementalError::Integrity(format!(
                "verify-against-source root `{}` must be a regular non-symlink directory",
                source_root.display()
            )));
        }

        for (relpath, rec) in &manifest.files {
            if matches!(
                rec.role,
                BundledFileRole::RunArtifact | BundledFileRole::InlineSpec
            ) {
                continue;
            }
            let live_path = strict_contained_path(source_root, relpath)?;
            let live_bytes = read_regular_bytes(&live_path)?;
            let live_sha = sha256_bytes(&live_bytes);
            if live_sha != rec.sha256 {
                return Err(IncrementalError::Integrity(format!(
                    "live source drift detected for `{relpath}` ({:?}): bundled `{}`, live `{live_sha}`",
                    rec.role, rec.sha256
                )));
            }
            if rec.role == BundledFileRole::BoundaryRegistry {
                let text = String::from_utf8(live_bytes).map_err(|e| {
                    IncrementalError::Integrity(format!(
                        "live boundary registry `{relpath}` is not UTF-8: {e}"
                    ))
                })?;
                let reg = parse_registry_toml(&text)?;
                validate_registry(&reg, source_root, false)?;
                let reg_sha = registry_digest(&reg)?;
                if reg_sha != manifest.boundary_registry_sha256 {
                    return Err(IncrementalError::Integrity(format!(
                        "live boundary registry digest `{reg_sha}` disagrees with manifest `{}`",
                        manifest.boundary_registry_sha256
                    )));
                }
                if reg.entries.len() != manifest.boundary_entry_count {
                    return Err(IncrementalError::Integrity(format!(
                        "live boundary registry entry count {} disagrees with manifest {}",
                        reg.entries.len(),
                        manifest.boundary_entry_count
                    )));
                }
            }
            verified_files_set.insert(relpath.clone());
        }

        // Check each source independently. A shared header can change between
        // traversals, and every newly observed digest must match its pin.
        for (src_rel, source) in &manifest.files {
            if source.role != BundledFileRole::Source {
                continue;
            }
            let live = trace_transitive_includes(source_root, src_rel, &opts.include_dirs)?;
            for hdr in live.headers {
                let pin = manifest.files.get(&hdr.relpath).filter(|rec| {
                    matches!(
                        rec.role,
                        BundledFileRole::Source | BundledFileRole::TransitiveHeader
                    )
                });
                let Some(pin) = pin else {
                    return Err(IncrementalError::Integrity(format!(
                        "unpinned transitive header `{}` discovered in live source `{src_rel}`",
                        hdr.relpath
                    )));
                };
                if pin.sha256 != hdr.sha256 {
                    return Err(IncrementalError::Integrity(format!(
                        "tampered transitive header `{}`: bundled `{}`, live `{}`",
                        hdr.relpath, pin.sha256, hdr.sha256
                    )));
                }
            }
        }
        verified_against_source = true;
    }

    let verified_files = verified_files_set.len();

    // 6. Validate profiles and block cross-profile configuration swaps.
    if manifest.profiles.is_empty() {
        return Err(IncrementalError::Integrity(
            "replay bundle must declare at least one profile".to_string(),
        ));
    }
    let mut seen_cfg_fps: BTreeMap<String, String> = BTreeMap::new();
    for (pid, pcfg) in &manifest.profiles {
        if pid != &pcfg.profile_id {
            return Err(IncrementalError::Integrity(format!(
                "profile map key `{pid}` disagrees with profile_id `{}`",
                pcfg.profile_id
            )));
        }
        if !is_valid_sha256_hex(&pcfg.configuration_fingerprint) {
            return Err(IncrementalError::Integrity(format!(
                "profile `{pid}` has invalid configuration_fingerprint `{}`",
                pcfg.configuration_fingerprint
            )));
        }
        let recomputed_cfg_fp = canonical_json_sha256(&pcfg.configuration)?;
        if recomputed_cfg_fp != pcfg.configuration_fingerprint {
            return Err(IncrementalError::Integrity(format!(
                "profile `{pid}` configuration_fingerprint `{}` != recomputed `{recomputed_cfg_fp}`",
                pcfg.configuration_fingerprint
            )));
        }
        if let Some(prev_pid) =
            seen_cfg_fps.insert(pcfg.configuration_fingerprint.clone(), pid.clone())
        {
            return Err(IncrementalError::Integrity(format!(
                "cross-profile swap rejected: distinct profiles `{prev_pid}` and `{pid}` share identical configuration_fingerprint `{}`",
                pcfg.configuration_fingerprint
            )));
        }
    }

    // 7. Validate EVERY target verdict (digests, proof_input_key recomputation,
    //    mandatory pinned source/sidecar files, stage separation, #219 boundary
    //    non-promotion, progress separation, and required check receipts).
    let mut seen_pt = BTreeSet::new();
    let mut evidence_coverage = crate::obligations::EvidenceCoverage::default();
    let mut checked_by_profile: BTreeMap<String, usize> = BTreeMap::new();

    for t in &manifest.targets {
        let pcfg = manifest.profiles.get(&t.profile_id).ok_or_else(|| {
            IncrementalError::Integrity(format!(
                "target `{}` references undeclared profile `{}`",
                t.target_id, t.profile_id
            ))
        })?;
        if !seen_pt.insert((t.profile_id.clone(), t.target_id.clone())) {
            return Err(IncrementalError::Integrity(format!(
                "duplicate target verdict ({}, {}) in replay bundle",
                t.profile_id, t.target_id
            )));
        }

        // Recompute target_sha256 fail-closed.
        let recomputed_t_sha = t.compute_target_sha256()?;
        if !is_valid_sha256_hex(&t.target_sha256) || t.target_sha256 != recomputed_t_sha {
            return Err(IncrementalError::Integrity(format!(
                "tampered target verdict ({}, {}): target_sha256 `{}` != recomputed `{recomputed_t_sha}`",
                t.profile_id, t.target_id, t.target_sha256
            )));
        }

        // Validate and RECOMPUTE proof_input_key fail-closed!
        parse_proof_input_key_hex(&t.proof_input_key)?;
        let expected_key = CacheKeyInputs {
            profile_id: t.profile_id.clone(),
            profile_configuration_fingerprint: pcfg.configuration_fingerprint.clone(),
            target_id: t.target_id.clone(),
            qualified_name: t.qualified_name.clone(),
            strategy: manifest.strategy.clone(),
            proof_scope: manifest.proof_scope,
            source_sha256: t.source_sha256.clone(),
            sidecar_sha256: t.sidecar_sha256.clone(),
            transitive_headers_sha256: t.transitive_headers_sha256.clone(),
            dependency_fingerprint: t.dependency_fingerprint.clone(),
            boundary_registry_sha256: manifest.boundary_registry_sha256.clone(),
            toolchain_digest: manifest.toolchain.toolkit_digest.clone(),
            theorem_digest: t.theorem_digest.clone(),
            assumptions: t.assumptions.clone(),
            progress_premises: t.progress.premises.clone(),
        }
        .compute_key()?;
        if t.proof_input_key != expected_key {
            return Err(IncrementalError::Integrity(format!(
                "target ({}, {}) proof_input_key `{}` != recomputed `{expected_key}`",
                t.profile_id, t.target_id, t.proof_input_key
            )));
        }

        t.progress.validate()?;
        if t.progress.outcome == ProofStatus::Proved {
            return Err(IncrementalError::Replay(format!(
                "target ({}, {}) progress.outcome cannot claim unconditional `proved`",
                t.profile_id, t.target_id
            )));
        }

        // Require every target's source_file and sidecar_file to be pinned in manifest.files with exact roles & digests!
        let src_rec = manifest.files.get(&t.source_file).ok_or_else(|| {
            IncrementalError::Integrity(format!(
                "manifest.files is missing source_file `{}` referenced by target `{}`",
                t.source_file, t.target_id
            ))
        })?;
        if src_rec.role != BundledFileRole::Source {
            return Err(IncrementalError::Integrity(format!(
                "pinned source `{}` for target `{}` has wrong role {:?} (expected Source)",
                t.source_file, t.target_id, src_rec.role
            )));
        }
        if src_rec.sha256 != t.source_sha256 {
            return Err(IncrementalError::Integrity(format!(
                "target `{}` source_sha256 disagrees with pinned file `{}`",
                t.target_id, t.source_file
            )));
        }

        let sc_rec = manifest.files.get(&t.sidecar_file).ok_or_else(|| {
            IncrementalError::Integrity(format!(
                "manifest.files is missing sidecar_file `{}` referenced by target `{}`",
                t.sidecar_file, t.target_id
            ))
        })?;
        match sc_rec.role {
            BundledFileRole::Sidecar => {}
            BundledFileRole::InlineSpec if t.source_file.ends_with(".rs") => {}
            other => {
                return Err(IncrementalError::Integrity(format!(
                    "pinned sidecar `{}` for target `{}` has wrong role {:?} (expected Sidecar, or InlineSpec for Rust sources)",
                    t.sidecar_file, t.target_id, other
                )));
            }
        }
        if sc_rec.sha256 != t.sidecar_sha256 {
            return Err(IncrementalError::Integrity(format!(
                "target `{}` sidecar_sha256 disagrees with pinned file `{}`",
                t.target_id, t.sidecar_file
            )));
        }

        // Stage separation: Pending annotations NEVER claim Proved/Conditional.
        if t.annotation_status == AnnotationStatus::Pending
            && matches!(t.outcome, ProofStatus::Proved | ProofStatus::Conditional)
        {
            return Err(IncrementalError::Replay(format!(
                "stage conflation rejected: pending target `{}` claims outcome `{}`",
                t.target_id, t.outcome
            )));
        }

        // Scope separation: source-contracts NEVER claims Proved/Conditional.
        if manifest.proof_scope == ProofScope::SourceContracts
            && matches!(t.outcome, ProofStatus::Proved | ProofStatus::Conditional)
        {
            return Err(IncrementalError::Replay(format!(
                "scope conflation rejected: source-contracts target `{}` claims outcome `{}`",
                t.target_id, t.outcome
            )));
        }

        // #219 boundary non-promotion: target with assumptions or matched boundaries CANNOT claim Proved.
        if t.outcome == ProofStatus::Proved
            && (!t.assumptions.is_empty() || !t.matched_boundaries.is_empty())
        {
            return Err(IncrementalError::Replay(format!(
                "boundary non-promotion violated: target `{}` with assumptions/boundaries cannot claim unconditional `proved`",
                t.target_id
            )));
        }

        let evidence = crate::obligations::Evidence::from_row(t)?;
        evidence_coverage.record(evidence.as_ref());
        // Required check receipts for Proved/Conditional outcomes!
        if matches!(t.outcome, ProofStatus::Proved | ProofStatus::Conditional) {
            validate_required_check_receipts(&t.checks, manifest.proof_scope, t.outcome)?;
            *checked_by_profile.entry(t.profile_id.clone()).or_insert(0) += 1;
        }
    }

    // Enforce exact per-profile checked_targets accounting for EVERY profile!
    for (pid, pcfg) in &manifest.profiles {
        let actual_checked = checked_by_profile.get(pid).copied().unwrap_or(0);
        if pcfg.checked_targets != actual_checked {
            return Err(IncrementalError::Integrity(format!(
                "profile `{pid}` checked_targets ({}) disagrees with actual checked targets ({actual_checked})",
                pcfg.checked_targets
            )));
        }
    }

    // 8. Top-level overall_verdict soundness invariants.
    if manifest.proof_scope == ProofScope::SourceContracts
        && matches!(
            manifest.overall_verdict,
            ProofStatus::Proved | ProofStatus::Conditional
        )
    {
        return Err(IncrementalError::Replay(format!(
            "scope conflation rejected: source-contracts bundle cannot claim overall_verdict `{}`",
            manifest.overall_verdict
        )));
    }
    if manifest.overall_verdict == ProofStatus::Proved && manifest.boundary_entry_count > 0 {
        return Err(IncrementalError::Replay(
            "boundary non-promotion violated: overall_verdict cannot be unconditional `proved` while cataloged #219 boundaries exist"
                .to_string(),
        ));
    }
    if matches!(
        manifest.overall_verdict,
        ProofStatus::Proved | ProofStatus::Conditional
    ) {
        let total_checked: usize = checked_by_profile.values().sum();
        if total_checked == 0 || manifest.targets.is_empty() {
            return Err(IncrementalError::Replay(format!(
                "vacuous verdict rejected: overall_verdict `{}` requires checked_targets > 0",
                manifest.overall_verdict
            )));
        }
        for (pid, pcfg) in &manifest.profiles {
            let actual_checked = checked_by_profile.get(pid).copied().unwrap_or(0);
            if pcfg.checked_targets == 0 || actual_checked == 0 {
                return Err(IncrementalError::Replay(format!(
                    "vacuous profile verdict rejected: profile `{pid}` has checked_targets=0 while overall_verdict is `{}`",
                    manifest.overall_verdict
                )));
            }
        }
        // Every target MUST be Ready and passing (`Proved` or `Conditional`) for a passing overall_verdict!
        for t in &manifest.targets {
            if t.annotation_status != AnnotationStatus::Ready
                || !matches!(t.outcome, ProofStatus::Proved | ProofStatus::Conditional)
            {
                return Err(IncrementalError::Replay(format!(
                    "overall_verdict `{}` contradicted by target ({}, {}) with annotation_status=`{}` and outcome=`{}`",
                    manifest.overall_verdict,
                    t.profile_id,
                    t.target_id,
                    t.annotation_status,
                    t.outcome
                )));
            }
            if manifest.overall_verdict == ProofStatus::Proved
                && (t.outcome != ProofStatus::Proved
                    || !t.assumptions.is_empty()
                    || !t.matched_boundaries.is_empty())
            {
                return Err(IncrementalError::Replay(format!(
                    "overall_verdict `proved` contradicted by target ({}, {}) with outcome=`{}`, assumptions={}, matched_boundaries={}",
                    t.profile_id,
                    t.target_id,
                    t.outcome,
                    t.assumptions.len(),
                    t.matched_boundaries.len()
                )));
            }
        }
    }

    if opts.strict && manifest.targets.is_empty() {
        return Err(IncrementalError::Replay(
            "strict replay requires at least one verified target in bundle".to_string(),
        ));
    }

    let report = ReplayReport {
        schema_version: REPLAY_BUNDLE_SCHEMA_VERSION,
        kind: "contracts-replay-report".to_string(),
        passed: true,
        bundle_path: manifest_path.display().to_string(),
        bundle_sha256: manifest.bundle_sha256.clone(),
        proof_scope: manifest.proof_scope,
        strategy: manifest.strategy.clone(),
        overall_verdict: manifest.overall_verdict,
        verified_files,
        verified_targets: manifest.targets.len(),
        evidence_coverage,
        verified_profiles: manifest.profiles.len(),
        verified_against_source,
        progress_discharged_by_safety: manifest.progress.discharged_by_safety,
    };
    Ok((report, manifest))
}

fn target_key(target: &BundledTargetVerdict) -> (&str, &str) {
    (&target.profile_id, &target.target_id)
}

// Sealing sorts targets, so the common path needs no index. For arbitrary
// manifests, detect the first duplicate in input order before comparing.
fn ordered_targets<'a>(
    targets: &'a [BundledTargetVerdict],
    side: &str,
) -> Result<impl Iterator<Item = &'a BundledTargetVerdict>, IncrementalError> {
    let mut index = BTreeMap::new();
    let mut ordered = targets;
    if !targets
        .windows(2)
        .all(|w| target_key(&w[0]) < target_key(&w[1]))
    {
        for target in targets {
            let (pid, tid) = target_key(target);
            if index.insert((pid, tid), target).is_some() {
                return Err(IncrementalError::Integrity(format!(
                    "duplicate target ({pid}, {tid}) in {side} replay bundle"
                )));
            }
        }
        ordered = &[];
    }
    Ok(ordered.iter().chain(index.into_values()))
}

/// Phase 2: Compare a clean reference replay bundle against an incremental
/// replay bundle, verifying exact outcome, assumption, boundary, progress,
/// theorem, `generated_inputs`, profile configuration, and target-set equivalence.
pub fn compare_clean_and_incremental(
    clean: &BundleManifest,
    incremental: &BundleManifest,
) -> Result<EquivalenceReport, IncrementalError> {
    let mut mismatches = Vec::new();

    if clean.proof_scope != incremental.proof_scope {
        mismatches.push(EquivalenceMismatch {
            field: "proof_scope".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: clean.proof_scope.to_string(),
            incremental_value: incremental.proof_scope.to_string(),
        });
    }
    if clean.strategy != incremental.strategy {
        mismatches.push(EquivalenceMismatch {
            field: "strategy".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: clean.strategy.clone(),
            incremental_value: incremental.strategy.clone(),
        });
    }
    if clean.source_revision != incremental.source_revision {
        mismatches.push(EquivalenceMismatch {
            field: "source_revision".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: clean
                .source_revision
                .clone()
                .unwrap_or_else(|| "<none>".to_string()),
            incremental_value: incremental
                .source_revision
                .clone()
                .unwrap_or_else(|| "<none>".to_string()),
        });
    }
    if clean.boundary_registry_sha256 != incremental.boundary_registry_sha256 {
        mismatches.push(EquivalenceMismatch {
            field: "boundary_registry_sha256".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: clean.boundary_registry_sha256.clone(),
            incremental_value: incremental.boundary_registry_sha256.clone(),
        });
    }
    if clean.boundary_entry_count != incremental.boundary_entry_count {
        mismatches.push(EquivalenceMismatch {
            field: "boundary_entry_count".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: clean.boundary_entry_count.to_string(),
            incremental_value: incremental.boundary_entry_count.to_string(),
        });
    }
    if clean.files != incremental.files {
        mismatches.push(EquivalenceMismatch {
            field: "files".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: canonical_json_sha256(&clean.files)?,
            incremental_value: canonical_json_sha256(&incremental.files)?,
        });
    }
    if clean.toolchain.toolkit_digest != incremental.toolchain.toolkit_digest {
        mismatches.push(EquivalenceMismatch {
            field: "toolchain.toolkit_digest".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: clean.toolchain.toolkit_digest.clone(),
            incremental_value: incremental.toolchain.toolkit_digest.clone(),
        });
    }
    if clean.overall_verdict != incremental.overall_verdict {
        mismatches.push(EquivalenceMismatch {
            field: "overall_verdict".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: clean.overall_verdict.to_string(),
            incremental_value: incremental.overall_verdict.to_string(),
        });
    }
    if clean.progress != incremental.progress {
        mismatches.push(EquivalenceMismatch {
            field: "progress".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: serde_json::to_string(&clean.progress)?,
            incremental_value: serde_json::to_string(&incremental.progress)?,
        });
    }

    // Compare profile sets & per-profile configuration fingerprints.
    let all_pids: BTreeSet<&String> = clean
        .profiles
        .keys()
        .chain(incremental.profiles.keys())
        .collect();
    for pid in &all_pids {
        match (clean.profiles.get(*pid), incremental.profiles.get(*pid)) {
            (Some(cp), Some(ip)) => {
                if cp.configuration_fingerprint != ip.configuration_fingerprint {
                    mismatches.push(EquivalenceMismatch {
                        field: "profile.configuration_fingerprint".to_string(),
                        profile_id: Some((*pid).clone()),
                        target_id: None,
                        clean_value: cp.configuration_fingerprint.clone(),
                        incremental_value: ip.configuration_fingerprint.clone(),
                    });
                }
            }
            (Some(_), None) => {
                mismatches.push(EquivalenceMismatch {
                    field: "profile.presence".to_string(),
                    profile_id: Some((*pid).clone()),
                    target_id: None,
                    clean_value: "present".to_string(),
                    incremental_value: "missing".to_string(),
                });
            }
            (None, Some(_)) => {
                mismatches.push(EquivalenceMismatch {
                    field: "profile.presence".to_string(),
                    profile_id: Some((*pid).clone()),
                    target_id: None,
                    clean_value: "missing".to_string(),
                    incremental_value: "present".to_string(),
                });
            }
            (None, None) => {}
        }
    }

    let mut clean_targets = ordered_targets(&clean.targets, "clean")?.peekable();
    let mut inc_targets = ordered_targets(&incremental.targets, "incremental")?.peekable();
    let mut checked_pairs = 0usize;
    loop {
        let (ct, it) = (clean_targets.peek().copied(), inc_targets.peek().copied());
        let key = match (ct, it) {
            (Some(c), Some(i)) => target_key(c).min(target_key(i)),
            (Some(t), None) | (None, Some(t)) => target_key(t),
            (None, None) => break,
        };
        let (pid, tid) = key;
        match (
            clean_targets.next_if(|t| target_key(t) == key),
            inc_targets.next_if(|t| target_key(t) == key),
        ) {
            (Some(ct), Some(it)) => {
                checked_pairs += 1;
                if ct.annotation_status != it.annotation_status {
                    mismatches.push(EquivalenceMismatch {
                        field: "target.annotation_status".to_string(),
                        profile_id: Some(pid.to_string()),
                        target_id: Some(tid.to_string()),
                        clean_value: ct.annotation_status.to_string(),
                        incremental_value: it.annotation_status.to_string(),
                    });
                }
                if ct.outcome != it.outcome {
                    mismatches.push(EquivalenceMismatch {
                        field: "target.outcome".to_string(),
                        profile_id: Some(pid.to_string()),
                        target_id: Some(tid.to_string()),
                        clean_value: ct.outcome.to_string(),
                        incremental_value: it.outcome.to_string(),
                    });
                }
                if ct.assumptions != it.assumptions {
                    mismatches.push(EquivalenceMismatch {
                        field: "target.assumptions".to_string(),
                        profile_id: Some(pid.to_string()),
                        target_id: Some(tid.to_string()),
                        clean_value: serde_json::to_string(&ct.assumptions)?,
                        incremental_value: serde_json::to_string(&it.assumptions)?,
                    });
                }
                if ct.matched_boundaries != it.matched_boundaries {
                    mismatches.push(EquivalenceMismatch {
                        field: "target.matched_boundaries".to_string(),
                        profile_id: Some(pid.to_string()),
                        target_id: Some(tid.to_string()),
                        clean_value: serde_json::to_string(&ct.matched_boundaries)?,
                        incremental_value: serde_json::to_string(&it.matched_boundaries)?,
                    });
                }
                if ct.progress != it.progress {
                    mismatches.push(EquivalenceMismatch {
                        field: "target.progress".to_string(),
                        profile_id: Some(pid.to_string()),
                        target_id: Some(tid.to_string()),
                        clean_value: serde_json::to_string(&ct.progress)?,
                        incremental_value: serde_json::to_string(&it.progress)?,
                    });
                }
                if ct.theorem_digest != it.theorem_digest {
                    mismatches.push(EquivalenceMismatch {
                        field: "target.theorem_digest".to_string(),
                        profile_id: Some(pid.to_string()),
                        target_id: Some(tid.to_string()),
                        clean_value: ct.theorem_digest.clone(),
                        incremental_value: it.theorem_digest.clone(),
                    });
                }
                if ct.generated_inputs != it.generated_inputs {
                    mismatches.push(EquivalenceMismatch {
                        field: "target.generated_inputs".to_string(),
                        profile_id: Some(pid.to_string()),
                        target_id: Some(tid.to_string()),
                        clean_value: serde_json::to_string(&ct.generated_inputs)?,
                        incremental_value: serde_json::to_string(&it.generated_inputs)?,
                    });
                }
                if ct.checks != it.checks {
                    mismatches.push(EquivalenceMismatch {
                        field: "target.checks".to_string(),
                        profile_id: Some(pid.to_string()),
                        target_id: Some(tid.to_string()),
                        clean_value: serde_json::to_string(&ct.checks)?,
                        incremental_value: serde_json::to_string(&it.checks)?,
                    });
                }
                if ct.target_sha256 != it.target_sha256 {
                    mismatches.push(EquivalenceMismatch {
                        field: "target.target_sha256".to_string(),
                        profile_id: Some(pid.to_string()),
                        target_id: Some(tid.to_string()),
                        clean_value: ct.target_sha256.clone(),
                        incremental_value: it.target_sha256.clone(),
                    });
                }
            }
            (Some(_), None) => {
                mismatches.push(EquivalenceMismatch {
                    field: "target.presence".to_string(),
                    profile_id: Some(pid.to_string()),
                    target_id: Some(tid.to_string()),
                    clean_value: "present".to_string(),
                    incremental_value: "missing".to_string(),
                });
            }
            (None, Some(_)) => {
                mismatches.push(EquivalenceMismatch {
                    field: "target.presence".to_string(),
                    profile_id: Some(pid.to_string()),
                    target_id: Some(tid.to_string()),
                    clean_value: "missing".to_string(),
                    incremental_value: "present".to_string(),
                });
            }
            (None, None) => {}
        }
    }

    Ok(EquivalenceReport {
        schema_version: REPLAY_BUNDLE_SCHEMA_VERSION,
        kind: "contracts-equivalence-report".to_string(),
        equivalent: mismatches.is_empty(),
        clean_bundle_sha256: clean.bundle_sha256.clone(),
        incremental_bundle_sha256: incremental.bundle_sha256.clone(),
        checked_profile_count: all_pids.len(),
        checked_target_pairs: checked_pairs,
        mismatches,
    })
}

/// Sealed clean-vs-incremental equivalence report produced by
/// `verify_incremental_equivalence`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IncrementalEquivalenceReport {
    pub schema_version: u32,
    pub kind: String,
    pub equivalent: bool,
    pub clean_status: ProofStatus,
    pub incremental_status: ProofStatus,
    pub clean_bundle_sha256: String,
    pub incremental_bundle_sha256: String,
    pub clean_cache_hits: u64,
    pub incremental_cache_hits: u64,
    pub compared_profiles: usize,
    pub compared_targets: usize,
    pub coverage_match: bool,
    pub verdicts_match: bool,
    pub premises_match: bool,
    pub generated_inputs_match: bool,
    pub discrepancies: Vec<EquivalenceMismatch>,
    pub report_sha256: String,
}

#[derive(Serialize)]
struct IncrementalEquivalenceHashBody<'a> {
    clean_bundle_sha256: &'a str,
    clean_cache_hits: u64,
    clean_status: ProofStatus,
    compared_profiles: usize,
    compared_targets: usize,
    coverage_match: bool,
    discrepancies: &'a [EquivalenceMismatch],
    equivalent: bool,
    generated_inputs_match: bool,
    incremental_bundle_sha256: &'a str,
    incremental_cache_hits: u64,
    incremental_status: ProofStatus,
    kind: &'a str,
    premises_match: bool,
    schema_version: u32,
    verdicts_match: bool,
}

/// Verify clean-vs-incremental equivalence fail-closed and return a sealed
/// `IncrementalEquivalenceReport`.
///
/// Enforces:
/// 1. Both bundles have valid, untampered `bundle_sha256` digests.
/// 2. Neither bundle claims `progress.discharged_by_safety == true`.
/// 3. The `clean` reference bundle is genuinely clean (`clean_cache_hits == 0`).
/// 4. Exact coverage, verdict, assumption/boundary, progress-premise, and
///    `generated_inputs` equivalence via `compare_clean_and_incremental`.
pub fn verify_incremental_equivalence(
    clean: &BundleManifest,
    incremental: &BundleManifest,
) -> Result<IncrementalEquivalenceReport, IncrementalError> {
    // 1. Recompute cryptographic digests fail-closed on both bundles.
    let expected_clean_sha = clean.compute_bundle_sha256()?;
    if !is_valid_sha256_hex(&clean.bundle_sha256) || clean.bundle_sha256 != expected_clean_sha {
        return Err(IncrementalError::Integrity(format!(
            "clean reference bundle digest mismatch: manifest `{}` != recomputed `{expected_clean_sha}`",
            clean.bundle_sha256
        )));
    }
    let expected_inc_sha = incremental.compute_bundle_sha256()?;
    if !is_valid_sha256_hex(&incremental.bundle_sha256)
        || incremental.bundle_sha256 != expected_inc_sha
    {
        return Err(IncrementalError::Integrity(format!(
            "incremental bundle digest mismatch: manifest `{}` != recomputed `{expected_inc_sha}`",
            incremental.bundle_sha256
        )));
    }

    // 2. Enforce strict safety/progress separation on both bundles.
    clean.progress.validate()?;
    incremental.progress.validate()?;

    // 3. Reject non-clean reference bundle (clean bundle must have ZERO cache hits!).
    let clean_cache_hits = clean.targets.iter().filter(|t| t.cache_hit).count() as u64;
    if clean_cache_hits > 0 {
        return Err(IncrementalError::Integrity(format!(
            "non-clean reference bundle rejected: clean bundle recorded {clean_cache_hits} cache hit(s) (must be 0)"
        )));
    }
    let incremental_cache_hits = incremental.targets.iter().filter(|t| t.cache_hit).count() as u64;

    // 4. Compare clean vs incremental manifests across every axis.
    let eq = compare_clean_and_incremental(clean, incremental)?;

    let coverage_match = !eq.mismatches.iter().any(|m| {
        matches!(
            m.field.as_str(),
            "profile.presence"
                | "profile.configuration_fingerprint"
                | "target.presence"
                | "target.annotation_status"
                | "files"
        )
    });
    let verdicts_match = !eq.mismatches.iter().any(|m| {
        matches!(
            m.field.as_str(),
            "overall_verdict" | "target.outcome" | "target.checks" | "target.theorem_digest"
        )
    });
    let premises_match = !eq.mismatches.iter().any(|m| {
        matches!(
            m.field.as_str(),
            "progress" | "target.progress" | "target.assumptions" | "target.matched_boundaries"
        )
    });
    let generated_inputs_match = !eq
        .mismatches
        .iter()
        .any(|m| m.field == "target.generated_inputs");

    let report_sha256 = canonical_json_sha256(&IncrementalEquivalenceHashBody {
        clean_bundle_sha256: &clean.bundle_sha256,
        clean_cache_hits,
        clean_status: clean.overall_verdict,
        compared_profiles: eq.checked_profile_count,
        compared_targets: eq.checked_target_pairs,
        coverage_match,
        discrepancies: &eq.mismatches,
        equivalent: eq.equivalent,
        generated_inputs_match,
        incremental_bundle_sha256: &incremental.bundle_sha256,
        incremental_cache_hits,
        incremental_status: incremental.overall_verdict,
        kind: INCREMENTAL_EQUIVALENCE_REPORT_KIND,
        premises_match,
        schema_version: REPLAY_BUNDLE_SCHEMA_VERSION,
        verdicts_match,
    })?;

    Ok(IncrementalEquivalenceReport {
        schema_version: REPLAY_BUNDLE_SCHEMA_VERSION,
        kind: INCREMENTAL_EQUIVALENCE_REPORT_KIND.to_string(),
        equivalent: eq.equivalent,
        clean_status: clean.overall_verdict,
        incremental_status: incremental.overall_verdict,
        clean_bundle_sha256: clean.bundle_sha256.clone(),
        incremental_bundle_sha256: incremental.bundle_sha256.clone(),
        clean_cache_hits,
        incremental_cache_hits,
        compared_profiles: eq.checked_profile_count,
        compared_targets: eq.checked_target_pairs,
        coverage_match,
        verdicts_match,
        premises_match,
        generated_inputs_match,
        discrepancies: eq.mismatches,
        report_sha256,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_without_a_sidecar_must_still_match_when_the_sidecar_appears() {
        let root = tempfile::tempdir().unwrap();
        let source = root.path().join("a.hh");
        fs::write(&source, "int a();").unwrap();
        let mut files = BTreeMap::new();
        let mut contents = BTreeMap::new();
        let mut capture = || {
            pin_report_file(
                &mut files,
                &mut contents,
                "a.hh",
                &source,
                BundledFileRole::Source,
            )
        };
        capture().unwrap();
        fs::write(&source, "int b();").unwrap();
        fs::write(root.path().join("a.hh.contracts"), "// pending").unwrap();
        assert!(matches!(capture(), Err(IncrementalError::Integrity(_))));
    }
}
