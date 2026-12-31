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
    abi_signatures_compatible, atomic_write_bytes, canonical_json_sha256,
    canonicalize_abi_signature, inspect_library_artifact_bytes, is_normalized_relpath,
    is_valid_sha256_hex, open_regular_no_symlink, read_regular_bytes, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, strict_contained_path, validate_run_seal_with_bytes,
    AnnotationStatus, DependencyImportReceipt, ExportedAbiSymbol, ImportedAbiSymbol,
    PinnedLibraryArtifact, ProgressRecord, ProofStatus, VerifiedLibraryReceipt,
    DEPENDENCY_IMPORT_RECEIPT_KIND, DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION,
};
use contracts_sidecar::{parse_sidecar_str, trace_transitive_includes};
use serde::de::{IgnoredAny, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::{BufReader, BufWriter, Write};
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
    Expectation,
    ProjectManifest,
    Source,
    Sidecar,
    InlineSpec,
    TransitiveHeader,
    BoundaryRegistry,
    ToolchainLock,
    RunArtifact,
}

/// Keep review inputs in the clean and incremental snapshots. Approval
/// decisions themselves must be recomputed by the gate against trusted CI.
fn expectation_paths(root: &Path) -> Result<BTreeSet<String>, IncrementalError> {
    use contracts_schema::expectations::{Binding, MANIFEST};
    use contracts_sidecar::expectations::{inventory, review_files};
    let mut paths = BTreeSet::new();
    match fs::symlink_metadata(root.join(MANIFEST)) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(paths),
        Err(source) => return Err(IncrementalError::Io { path: root.join(MANIFEST), source }),
        Ok(_) => (),
    }
    paths.insert(MANIFEST.to_string());
    for e in inventory(root).map_err(IncrementalError::Integrity)?.expectations {
        paths.extend(review_files(&e).cloned());
        if let Binding::Function { source, sidecar, .. } = e.binding {
            paths.extend([source, sidecar]);
        }
    }
    Ok(paths)
}

pub(crate) fn pin_expectations(
    root: &Path,
    files: &mut BTreeMap<String, BundledFileRecord>,
    contents: &mut BTreeMap<String, Vec<u8>>,
) -> Result<(), IncrementalError> {
    for path in expectation_paths(root)? {
        let bytes = read_regular_bytes(&strict_contained_path(root, &path)?)?;
        if let Some(old) = contents.get(&path) {
            if old != &bytes || files[&path].role == BundledFileRole::RunArtifact {
                return Err(IncrementalError::Integrity(format!("conflicting expectation input {path}")));
            }
            continue;
        }
        files.insert(path.clone(), BundledFileRecord {
            relpath: path.clone(),
            bundle_relpath: format!("files/{path}"),
            role: BundledFileRole::Expectation,
            sha256: sha256_bytes(&bytes),
            size_bytes: bytes.len() as u64,
        });
        contents.insert(path, bytes);
    }
    Ok(())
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

impl BundledFileRecord {
    pub(crate) fn validate_paths(&self, relpath: &str) -> Result<(), IncrementalError> {
        if !is_normalized_relpath(relpath) || !is_normalized_relpath(&self.bundle_relpath) {
            return Err(IncrementalError::Integrity(format!(
                "pinned file path `{relpath}` / `{}` must be a normalized relative path",
                self.bundle_relpath
            )));
        }
        Ok(())
    }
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
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub abi_exports: Vec<ExportedAbiSymbol>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub library_artifacts: Vec<PinnedLibraryArtifact>,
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
        write_field(&mut digest, false, "abi_exports")?;
        write_canonical_json(&mut digest, &self.abi_exports)?;
        write_field(&mut digest, true, "boundary_entry_count")?;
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
        write_field(&mut digest, true, "library_artifacts")?;
        write_canonical_json(&mut digest, &self.library_artifacts)?;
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
        self.abi_exports
            .sort_by(|a, b| (&a.symbol_name, &a.linkage).cmp(&(&b.symbol_name, &b.linkage)));
        for sym in &mut self.abi_exports {
            sym.residual_boundary_ids.sort();
            sym.residual_boundary_ids.dedup();
        }
        self.library_artifacts
            .sort_by(|a, b| (&a.name, &a.path).cmp(&(&b.name, &b.path)));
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
    #[serde(default)]
    pub abi_export_count: usize,
    #[serde(default)]
    pub library_artifact_count: usize,
}

/// Options controlling compositional ABI export during `export_replay_bundle_from_run_with_options`.
#[derive(Debug, Clone, Default)]
pub struct CompositionalExportOptions {
    /// Emit `abi_exports` derived from verified targets in the sealed run.
    pub emit_abi_exports: bool,
    /// Optional explicit ABI symbol exports (overrides or supplements derived symbols).
    pub explicit_abi_exports: Vec<ExportedAbiSymbol>,
    /// Compiled library artifact paths (`.a`, `.so`, `.o`) to pin by ELF SHA-256.
    pub library_paths: Vec<PathBuf>,
    /// Default ABI linkage when deriving symbols (`"C"` if empty).
    pub default_linkage: Option<String>,
}

/// Options controlling fail-closed compositional bundle import validation.
#[derive(Debug, Clone)]
pub struct CompositionalImportOptions {
    /// Optional expected `bundle_sha256` to enforce against the bundle manifest.
    pub expected_bundle_sha256: Option<String>,
    /// Live library files (`.a`/`.so`/`.o`) to check against `library_artifacts`.
    pub verify_libraries: Vec<PathBuf>,
    /// Expected `(symbol_name, signature)` pairs to enforce against `abi_exports`.
    pub expected_symbols: Vec<(String, String)>,
    /// Optional live dependency source directory for Phase 1 `--verify-against-source`.
    pub verify_against_source: Option<PathBuf>,
    /// Enforce strict Phase 1 replay checks (default: `true`).
    pub strict: bool,
}

impl Default for CompositionalImportOptions {
    fn default() -> Self {
        Self {
            expected_bundle_sha256: None,
            verify_libraries: Vec::new(),
            expected_symbols: Vec::new(),
            verify_against_source: None,
            strict: true,
        }
    }
}

/// Options controlling Phase 1 replay bundle verification.
#[derive(Debug, Clone, Default)]
pub struct ReplayOptions {
    /// Optional live repository directory to verify all pinned sources, sidecars,
    /// transitive `#include` headers, boundary registry, and project manifest against.
    pub verify_against_source: Option<PathBuf>,
    /// Optional external `--contracts-dir` overlay holding sidecars, boundary registry,
    /// and `contracts.toml` while `verify_against_source` holds the unmodified upstream source.
    pub contracts_dir: Option<PathBuf>,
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
        rec.validate_paths(relpath)?;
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

/// Export a replay bundle from an existing sealed `contracts` run directory
/// (`run.json` validated via [`validate_run_seal_with_bytes`]).
///
/// - If the sealed run already contains `replay-bundle.json` (a `BundleManifest`
///   artifact), its referenced files are pinned from `source_root` (defaulting
///   to `run.manifest.source_root`) and exported into `out_dir`.
/// - Otherwise, packages each artifact from the bytes checked against the run
///   seal. Without a usable verification report the bundle stays at
///   `ProofScope::SourceContracts` with `overall_verdict = Unproved`.
pub fn export_replay_bundle_from_run(
    run_dir: &Path,
    out_dir: &Path,
    source_root_override: Option<&Path>,
) -> Result<BundleManifest, IncrementalError> {
    export_replay_bundle_from_run_with_options(
        run_dir,
        out_dir,
        source_root_override,
        &CompositionalExportOptions::default(),
    )
}

/// Export a replay bundle from an existing sealed run directory, optionally
/// populating compositional `abi_exports` and pinned ELF `library_artifacts`.
pub fn export_replay_bundle_from_run_with_options(
    run_dir: &Path,
    out_dir: &Path,
    source_root_override: Option<&Path>,
    export_opts: &CompositionalExportOptions,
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
        let mut manifest: BundleManifest = serde_json::from_value(bundle_val)?;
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
        apply_compositional_export_options(&mut manifest, &contents, &source_root, export_opts)?;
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

            // Cache pinned source & sidecar digests per normalized source path so
            // multi-verdict files are read and hashed once during bundle export.
            let mut cached_sources: HashMap<String, Option<(String, String, String)>> =
                HashMap::new();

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

                let cached_entry = if let Some(existing) = cached_sources.get(&rel_source) {
                    existing.clone()
                } else {
                    let loaded = (|| -> Result<Option<(String, String, String)>, IncrementalError> {
                        let Ok(src_full) = strict_contained_path(&source_root, &rel_source) else {
                            return Ok(None);
                        };
                        if !src_full.is_file() {
                            return Ok(None);
                        }
                        let src_bytes = read_regular_bytes(&src_full)?;
                        let src_sha = sha256_bytes(&src_bytes);
                        let src_len = src_bytes.len() as u64;

                        let (sidecar_rel, sidecar_sha) = if rel_source.ends_with(".rs") {
                            let inline_rel = format!("inline/{rel_source}");
                            files.entry(inline_rel.clone()).or_insert_with(|| BundledFileRecord {
                                relpath: inline_rel.clone(),
                                bundle_relpath: format!("files/{inline_rel}"),
                                role: BundledFileRole::InlineSpec,
                                sha256: src_sha.clone(),
                                size_bytes: src_len,
                            });
                            contents
                                .entry(inline_rel.clone())
                                .or_insert_with(|| src_bytes.clone());
                            (inline_rel, src_sha.clone())
                        } else {
                            let sc_candidates = [
                                format!("{rel_source}.contracts.hpp"),
                                format!("{rel_source}.contracts"),
                            ];
                            let mut found_sc = None;
                            for sc_cand in sc_candidates {
                                if let Ok(sc_full) = strict_contained_path(&source_root, &sc_cand) {
                                    if sc_full.is_file() {
                                        let sc_bytes = read_regular_bytes(&sc_full)?;
                                        let sc_sha = sha256_bytes(&sc_bytes);
                                        files.entry(sc_cand.clone()).or_insert_with(|| {
                                            BundledFileRecord {
                                                relpath: sc_cand.clone(),
                                                bundle_relpath: format!("files/{sc_cand}"),
                                                role: BundledFileRole::Sidecar,
                                                sha256: sc_sha.clone(),
                                                size_bytes: sc_bytes.len() as u64,
                                            }
                                        });
                                        contents.entry(sc_cand.clone()).or_insert(sc_bytes);
                                        found_sc = Some((sc_cand, sc_sha));
                                        break;
                                    }
                                }
                            }
                            let Some(pair) = found_sc else {
                                // Mirror previous behavior: pin the source even when no sidecar is found.
                                files.entry(rel_source.clone()).or_insert_with(|| {
                                    BundledFileRecord {
                                        relpath: rel_source.clone(),
                                        bundle_relpath: format!("files/{rel_source}"),
                                        role: BundledFileRole::Source,
                                        sha256: src_sha.clone(),
                                        size_bytes: src_len,
                                    }
                                });
                                contents.entry(rel_source.clone()).or_insert(src_bytes);
                                return Ok(None);
                            };
                            pair
                        };

                        files.entry(rel_source.clone()).or_insert_with(|| BundledFileRecord {
                            relpath: rel_source.clone(),
                            bundle_relpath: format!("files/{rel_source}"),
                            role: BundledFileRole::Source,
                            sha256: src_sha.clone(),
                            size_bytes: src_len,
                        });
                        contents.entry(rel_source.clone()).or_insert(src_bytes);

                        Ok(Some((src_sha, sidecar_rel, sidecar_sha)))
                    })()?;
                    cached_sources.insert(rel_source.clone(), loaded.clone());
                    loaded
                };

                let Some((src_sha, sidecar_rel, sidecar_sha)) = cached_entry else {
                    continue;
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
                    generator_input_sha256: None,
                    generated_output_sha256: None,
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
                if row.outcome.is_discharged() {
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
                } else if targets.iter().any(|t| {
                    matches!(
                        t.outcome,
                        ProofStatus::Conditional | ProofStatus::AssumedBoundary
                    )
                }) || boundary_entry_count > 0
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

    pin_expectations(&source_root, &mut files, &mut contents)?;
    let mut manifest = BundleManifest {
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
        abi_exports: Vec::new(),
        library_artifacts: Vec::new(),
        bundle_sha256: String::new(),
    };

    apply_compositional_export_options(&mut manifest, &contents, &source_root, export_opts)?;
    export_replay_bundle(manifest, &contents, out_dir)
}

fn pin_library_artifact_from_path(
    lib_path: &Path,
    source_root: &Path,
) -> Result<PinnedLibraryArtifact, IncrementalError> {
    reject_symlink_ancestors(lib_path, None)?;
    let bytes = read_regular_bytes(lib_path)?;
    let arch = inspect_library_artifact_bytes(&bytes)?;
    let elf_sha256 = sha256_bytes(&bytes);
    let name = lib_path
        .file_name()
        .and_then(|s| s.to_str())
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| {
            IncrementalError::Integrity(format!(
                "library path `{}` has no valid filename",
                lib_path.display()
            ))
        })?
        .to_string();
    let canonical_root = fs::canonicalize(source_root).ok();
    let canonical_lib = fs::canonicalize(lib_path).ok();
    let rel_or_name = match (canonical_root.as_deref(), canonical_lib.as_deref()) {
        (Some(root), Some(lib)) => lib
            .strip_prefix(root)
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .unwrap_or_else(|_| name.clone()),
        _ => name.clone(),
    };
    let artifact = PinnedLibraryArtifact {
        name,
        path: rel_or_name,
        elf_sha256,
        arch: arch.to_string(),
    };
    artifact.validate()?;
    Ok(artifact)
}

fn extract_target_antt_receipt_sha256(t: &BundledTargetVerdict) -> Option<String> {
    if let Some(sha) = t
        .generated_inputs
        .get("antt_receipt_sha256")
        .and_then(Value::as_str)
        .filter(|s| is_valid_sha256_hex(s))
    {
        return Some(sha.to_string());
    }
    if let Some(sha) = t
        .checks
        .get("source_contract_kernel")
        .and_then(|c| c.log_sha256.as_deref())
        .filter(|s| is_valid_sha256_hex(s))
    {
        return Some(sha.to_string());
    }
    None
}

fn apply_compositional_export_options(
    manifest: &mut BundleManifest,
    file_contents: &BTreeMap<String, Vec<u8>>,
    source_root: &Path,
    opts: &CompositionalExportOptions,
) -> Result<(), IncrementalError> {
    // 1. Pin any requested library artifacts (`.a`/`.so`/`.o`).
    for lib_path in &opts.library_paths {
        let artifact = pin_library_artifact_from_path(lib_path, source_root)?;
        if let Some(existing) = manifest
            .library_artifacts
            .iter_mut()
            .find(|a| a.name == artifact.name)
        {
            *existing = artifact;
        } else {
            manifest.library_artifacts.push(artifact);
        }
    }

    // 2. Apply explicit ABI exports if supplied.
    let mut explicit_by_key: BTreeMap<(String, String), ExportedAbiSymbol> = BTreeMap::new();
    for sym in &opts.explicit_abi_exports {
        explicit_by_key.insert((sym.symbol_name.clone(), sym.linkage.clone()), sym.clone());
    }

    // 3. When `--abi-exports` is enabled, derive source-linked `ExportedAbiSymbol`s from
    //    verified targets and their pinned `*.contracts.hpp` sidecars.
    if opts.emit_abi_exports {
        let mut parsed_sidecars = BTreeMap::new();
        for (rel, bytes) in file_contents {
            if rel.ends_with(".contracts.hpp") {
                if let Ok(text) = std::str::from_utf8(bytes) {
                    if let Ok(sc) = parse_sidecar_str(rel, text, rel.strip_suffix(".contracts.hpp"))
                    {
                        parsed_sidecars.insert(rel.clone(), sc);
                    }
                }
            }
        }

        let default_linkage = opts
            .default_linkage
            .as_deref()
            .filter(|s| matches!(*s, "C" | "C++"))
            .unwrap_or("C");

        let mut derived: BTreeMap<(String, String), ExportedAbiSymbol> = BTreeMap::new();
        for t in &manifest.targets {
            if !matches!(t.outcome, ProofStatus::Proved | ProofStatus::Conditional) {
                continue;
            }
            let Some(antt_receipt_sha256) = extract_target_antt_receipt_sha256(t) else {
                continue;
            };
            let sidecar_block = parsed_sidecars.get(&t.sidecar_file).and_then(|sc| {
                sc.target_blocks
                    .iter()
                    .find(|b| b.bind.id == t.target_id || b.qualified_name == t.qualified_name)
            });

            let signature = t
                .generated_inputs
                .get("abi_signature")
                .or_else(|| t.generated_inputs.get("canonical_signature"))
                .and_then(Value::as_str)
                .map(ToString::to_string)
                .or_else(|| sidecar_block.map(|b| b.bind.canonical_signature.clone()));
            let Some(signature) = signature else {
                return Err(IncrementalError::Integrity(format!(
                    "cannot emit ABI export for target `{}` (`{}`): missing canonical ABI signature in target metadata or pinned sidecar `{}`",
                    t.qualified_name, t.target_id, t.sidecar_file
                )));
            };

            let linkage = t
                .generated_inputs
                .get("abi_linkage")
                .and_then(Value::as_str)
                .map(ToString::to_string)
                .unwrap_or_else(|| {
                    if t.source_file.ends_with(".c") || t.source_file.ends_with(".h") {
                        "C".to_string()
                    } else {
                        default_linkage.to_string()
                    }
                });

            let requires: Vec<String> = sidecar_block
                .map(|b| b.requires().into_iter().map(|c| c.text.clone()).collect())
                .unwrap_or_default();
            let ensures: Vec<String> = sidecar_block
                .map(|b| b.ensures().into_iter().map(|c| c.text.clone()).collect())
                .unwrap_or_default();

            let mut residual_boundary_ids = t.matched_boundaries.clone();
            residual_boundary_ids.sort();
            residual_boundary_ids.dedup();

            let symbol = ExportedAbiSymbol {
                symbol_name: t.qualified_name.clone(),
                linkage: linkage.clone(),
                signature,
                verdict: t.outcome,
                requires,
                ensures,
                source_file: t.source_file.clone(),
                source_sha256: t.source_sha256.clone(),
                antt_receipt_sha256,
                residual_boundary_ids,
            };
            symbol.validate()?;
            let key = (symbol.symbol_name.clone(), symbol.linkage.clone());
            if let Some(prev) = derived.get(&key) {
                if prev.canonical_signature()? != symbol.canonical_signature()? {
                    return Err(IncrementalError::Integrity(format!(
                        "conflicting ABI signatures across profiles for symbol `{}`: `{}` vs `{}`",
                        symbol.symbol_name, prev.signature, symbol.signature
                    )));
                }
                // Merge conservatively: Conditional dominates Proved, union residual boundaries.
                let mut merged = prev.clone();
                if symbol.verdict == ProofStatus::Conditional {
                    merged.verdict = ProofStatus::Conditional;
                }
                merged
                    .residual_boundary_ids
                    .extend(symbol.residual_boundary_ids);
                merged.residual_boundary_ids.sort();
                merged.residual_boundary_ids.dedup();
                derived.insert(key, merged);
            } else {
                derived.insert(key, symbol);
            }
        }

        for (k, sym) in explicit_by_key {
            derived.insert(k, sym);
        }
        if derived.is_empty() && manifest.abi_exports.is_empty() {
            return Err(IncrementalError::Integrity(
                "--abi-exports requested, but the run contains zero verified targets with AnTT receipts"
                    .to_string(),
            ));
        }
        if !derived.is_empty() {
            manifest.abi_exports = derived.into_values().collect();
        }
    } else if !explicit_by_key.is_empty() {
        for sym in explicit_by_key.into_values() {
            manifest.abi_exports.push(sym);
        }
    }

    Ok(())
}

fn resolve_bundle_manifest_path(
    bundle_path: &Path,
) -> Result<(PathBuf, Option<PathBuf>), IncrementalError> {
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

    if meta.file_type().is_dir() {
        let mp = strict_contained_path(bundle_path, BUNDLE_MANIFEST_FILENAME)?;
        Ok((mp, Some(bundle_path.to_path_buf())))
    } else if meta.file_type().is_file() {
        Ok((bundle_path.to_path_buf(), None))
    } else {
        Err(IncrementalError::Integrity(format!(
            "replay bundle path `{}` is neither a regular file nor a directory",
            bundle_path.display()
        )))
    }
}

/// Resolve a replay bundle path (directory containing `bundle.json` or direct
/// `bundle.json` file), rejecting symlinks at the target or any ancestor.
pub fn load_replay_bundle(
    bundle_path: &Path,
) -> Result<(PathBuf, Option<PathBuf>, BundleManifest), IncrementalError> {
    let (manifest_path, bundle_dir) = resolve_bundle_manifest_path(bundle_path)?;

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

fn deserialize_sorted_map_keys<'de, D>(deserializer: D) -> Result<Vec<String>, D::Error>
where
    D: Deserializer<'de>,
{
    struct KeysVisitor;
    impl<'de> Visitor<'de> for KeysVisitor {
        type Value = Vec<String>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a JSON object mapping profile IDs to profile configs")
        }
        fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
        where
            A: MapAccess<'de>,
        {
            let mut keys = BTreeSet::new();
            while let Some((k, _)) = map.next_entry::<String, IgnoredAny>()? {
                keys.insert(k);
            }
            Ok(keys.into_iter().collect())
        }
    }
    deserializer.deserialize_map(KeysVisitor)
}

fn deserialize_map_len<'de, D>(deserializer: D) -> Result<usize, D::Error>
where
    D: Deserializer<'de>,
{
    struct LenVisitor;
    impl<'de> Visitor<'de> for LenVisitor {
        type Value = usize;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a JSON object")
        }
        fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
        where
            A: MapAccess<'de>,
        {
            let mut count = 0usize;
            while map.next_entry::<IgnoredAny, IgnoredAny>()?.is_some() {
                count += 1;
            }
            Ok(count)
        }
    }
    deserializer.deserialize_map(LenVisitor)
}

fn deserialize_seq_len<'de, D>(deserializer: D) -> Result<usize, D::Error>
where
    D: Deserializer<'de>,
{
    struct LenVisitor;
    impl<'de> Visitor<'de> for LenVisitor {
        type Value = usize;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a JSON array")
        }
        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut count = 0usize;
            while seq.next_element::<IgnoredAny>()?.is_some() {
                count += 1;
            }
            Ok(count)
        }
    }
    deserializer.deserialize_seq(LenVisitor)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct TargetInspectionItem {
    #[serde(rename = "profile_id")]
    _profile_id: IgnoredAny,
    #[serde(rename = "target_id")]
    _target_id: IgnoredAny,
    #[serde(rename = "qualified_name")]
    _qualified_name: IgnoredAny,
    #[serde(rename = "source_file")]
    _source_file: IgnoredAny,
    #[serde(rename = "sidecar_file")]
    _sidecar_file: IgnoredAny,
    #[serde(rename = "annotation_status")]
    _annotation_status: IgnoredAny,
    outcome: ProofStatus,
    #[serde(rename = "proof_input_key")]
    _proof_input_key: IgnoredAny,
    #[serde(rename = "theorem_digest")]
    _theorem_digest: IgnoredAny,
    #[serde(rename = "source_sha256")]
    _source_sha256: IgnoredAny,
    #[serde(rename = "sidecar_sha256")]
    _sidecar_sha256: IgnoredAny,
    #[serde(rename = "transitive_headers_sha256")]
    _transitive_headers_sha256: IgnoredAny,
    #[serde(rename = "dependency_fingerprint")]
    _dependency_fingerprint: IgnoredAny,
    #[serde(default, rename = "assumptions")]
    _assumptions: Option<IgnoredAny>,
    #[serde(default, rename = "matched_boundaries")]
    _matched_boundaries: Option<IgnoredAny>,
    #[serde(rename = "progress")]
    _progress: IgnoredAny,
    #[serde(rename = "checks")]
    _checks: IgnoredAny,
    #[serde(default, rename = "generated_inputs")]
    _generated_inputs: Option<IgnoredAny>,
    cache_hit: bool,
    #[serde(rename = "target_sha256")]
    _target_sha256: IgnoredAny,
}

#[derive(Default)]
struct TargetInspectionSummary {
    target_count: usize,
    cache_hits: usize,
    cache_misses: usize,
    verdict_counts: BTreeMap<String, usize>,
}

fn deserialize_target_summary<'de, D>(
    deserializer: D,
) -> Result<TargetInspectionSummary, D::Error>
where
    D: Deserializer<'de>,
{
    struct TargetsVisitor;
    impl<'de> Visitor<'de> for TargetsVisitor {
        type Value = TargetInspectionSummary;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a JSON array of target verdict records")
        }
        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut summary = TargetInspectionSummary::default();
            while let Some(item) = seq.next_element::<TargetInspectionItem>()? {
                summary.target_count += 1;
                *summary
                    .verdict_counts
                    .entry(item.outcome.to_string())
                    .or_insert(0) += 1;
                if item.cache_hit {
                    summary.cache_hits += 1;
                } else {
                    summary.cache_misses += 1;
                }
            }
            Ok(summary)
        }
    }
    deserializer.deserialize_seq(TargetsVisitor)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct BundleManifestInspectionSummary {
    schema_version: u32,
    kind: String,
    created_at: String,
    #[serde(default)]
    source_revision: Option<String>,
    #[serde(default, rename = "source_dirty")]
    _source_dirty: Option<IgnoredAny>,
    #[serde(default, rename = "project_manifest_path")]
    _project_manifest_path: Option<IgnoredAny>,
    #[serde(default, rename = "project_manifest_sha256")]
    _project_manifest_sha256: Option<IgnoredAny>,
    proof_scope: ProofScope,
    strategy: String,
    #[serde(rename = "toolchain")]
    _toolchain: IgnoredAny,
    #[serde(rename = "boundary_registry_path")]
    _boundary_registry_path: IgnoredAny,
    boundary_registry_sha256: String,
    boundary_entry_count: usize,
    #[serde(deserialize_with = "deserialize_sorted_map_keys")]
    profiles: Vec<String>,
    #[serde(deserialize_with = "deserialize_map_len")]
    files: usize,
    #[serde(deserialize_with = "deserialize_target_summary")]
    targets: TargetInspectionSummary,
    overall_verdict: ProofStatus,
    progress: ProgressRecord,
    #[serde(default, rename = "telemetry")]
    _telemetry: Option<IgnoredAny>,
    #[serde(default, deserialize_with = "deserialize_seq_len")]
    abi_exports: usize,
    #[serde(default, deserialize_with = "deserialize_seq_len")]
    library_artifacts: usize,
    bundle_sha256: String,
}

/// Inspect a replay bundle and summarize its metadata, profiles, targets, and digests
/// by streaming `bundle.json` without retaining per-target check or evidence payloads.
pub fn inspect_replay_bundle(bundle_path: &Path) -> Result<BundleInspection, IncrementalError> {
    let (manifest_path, _) = resolve_bundle_manifest_path(bundle_path)?;
    let file = open_regular_no_symlink(&manifest_path)?;
    let reader = BufReader::with_capacity(64 * 1024, file);
    let summary: BundleManifestInspectionSummary =
        serde_json::from_reader(reader).map_err(|e| {
            IncrementalError::Integrity(format!(
                "invalid replay bundle JSON at `{}`: {e}",
                manifest_path.display()
            ))
        })?;

    if summary.schema_version != REPLAY_BUNDLE_SCHEMA_VERSION {
        return Err(IncrementalError::Integrity(format!(
            "unsupported replay bundle schema_version {} (expected {REPLAY_BUNDLE_SCHEMA_VERSION})",
            summary.schema_version
        )));
    }
    if summary.kind != REPLAY_BUNDLE_KIND {
        return Err(IncrementalError::Integrity(format!(
            "unsupported replay bundle kind {:?} (expected {REPLAY_BUNDLE_KIND:?})",
            summary.kind
        )));
    }

    Ok(BundleInspection {
        schema_version: summary.schema_version,
        kind: summary.kind,
        bundle_path: manifest_path.display().to_string(),
        created_at: summary.created_at,
        source_revision: summary.source_revision,
        proof_scope: summary.proof_scope,
        strategy: summary.strategy,
        overall_verdict: summary.overall_verdict,
        progress_discharged_by_safety: summary.progress.discharged_by_safety,
        profile_ids: summary.profiles,
        target_count: summary.targets.target_count,
        pinned_file_count: summary.files,
        boundary_entry_count: summary.boundary_entry_count,
        boundary_registry_sha256: summary.boundary_registry_sha256,
        bundle_sha256: summary.bundle_sha256,
        cache_hits: summary.targets.cache_hits,
        cache_misses: summary.targets.cache_misses,
        verdict_counts: summary.targets.verdict_counts,
        abi_export_count: summary.abi_exports,
        library_artifact_count: summary.library_artifacts,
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

        for path in expectation_paths(source_root)? {
            let record = manifest.files.get(&path).ok_or_else(|| {
                IncrementalError::Integrity(format!("missing expectation input {path}"))
            })?;
            if matches!(record.role, BundledFileRole::RunArtifact | BundledFileRole::InlineSpec)
                || sha256_bytes(&read_regular_bytes(&strict_contained_path(source_root, &path)?)?) != record.sha256
            {
                return Err(IncrementalError::Integrity(format!("stale expectation input {path}")));
            }
        }
        let overlay_root = opts.contracts_dir.as_deref().unwrap_or(source_root.as_path());
        if overlay_root != source_root.as_path() {
            reject_symlink_ancestors(overlay_root, None)?;
            let ov_meta =
                fs::symlink_metadata(overlay_root).map_err(|source| IncrementalError::Io {
                    path: overlay_root.to_path_buf(),
                    source,
                })?;
            if ov_meta.file_type().is_symlink() || !ov_meta.file_type().is_dir() {
                return Err(IncrementalError::Integrity(format!(
                    "contracts overlay root `{}` must be a regular non-symlink directory",
                    overlay_root.display()
                )));
            }
        }

        for (relpath, rec) in &manifest.files {
            if matches!(
                rec.role,
                BundledFileRole::RunArtifact | BundledFileRole::InlineSpec
            ) {
                continue;
            }
            let base_dir = match rec.role {
                BundledFileRole::Sidecar
                | BundledFileRole::BoundaryRegistry
                | BundledFileRole::ProjectManifest => overlay_root,
                _ => source_root.as_path(),
            };
            let live_path = strict_contained_path(base_dir, relpath)?;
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
            generator_input_sha256: None,
            generated_output_sha256: None,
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

        // Stage separation: Pending annotations NEVER claim discharged verdicts.
        if t.annotation_status == AnnotationStatus::Pending && t.outcome.is_discharged() {
            return Err(IncrementalError::Replay(format!(
                "stage conflation rejected: pending target `{}` claims outcome `{}`",
                t.target_id, t.outcome
            )));
        }

        // Scope separation: source-contracts NEVER claims discharged verdicts.
        if manifest.proof_scope == ProofScope::SourceContracts && t.outcome.is_discharged() {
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

        // Unregistered assumed-boundary rejected fail-closed.
        if t.outcome == ProofStatus::AssumedBoundary
            && (t.assumptions.is_empty() || t.matched_boundaries.is_empty())
        {
            return Err(IncrementalError::Replay(format!(
                "unregistered assumed-boundary rejected: target `{}` requires matched #219 boundary and explicit assumptions",
                t.target_id
            )));
        }

        let evidence = crate::obligations::Evidence::from_row(t)?;
        if t.outcome.is_declaration_discharged() && evidence.is_none() {
            return Err(IncrementalError::Replay(format!(
                "forged declaration verdict rejected: target `{}` with outcome `{}` lacks bound DeclarationWitness evidence",
                t.target_id, t.outcome
            )));
        }
        evidence_coverage.record(evidence.as_ref());
        // Required check receipts for all discharged outcomes!
        if t.outcome.is_discharged() {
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
        && manifest.overall_verdict.is_discharged()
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
        // Every target MUST be Ready and discharged (`Proved`, `Conditional`, `NonCallable`,
        // `InterfaceContract`, or `#219`-backed `AssumedBoundary`) for a passing overall_verdict!
        for t in &manifest.targets {
            if t.annotation_status != AnnotationStatus::Ready || !t.outcome.is_discharged() {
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
                && (!matches!(
                    t.outcome,
                    ProofStatus::Proved
                        | ProofStatus::NonCallable
                        | ProofStatus::InterfaceContract
                ) || !t.assumptions.is_empty()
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

    // 9. Validate any embedded compositional ABI exports and pinned library artifacts.
    if !manifest.abi_exports.is_empty() || !manifest.library_artifacts.is_empty() {
        validate_embedded_compositional_metadata(&manifest)?;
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
    if clean.abi_exports != incremental.abi_exports {
        mismatches.push(EquivalenceMismatch {
            field: "abi_exports".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: canonical_json_sha256(&clean.abi_exports)?,
            incremental_value: canonical_json_sha256(&incremental.abi_exports)?,
        });
    }
    if clean.library_artifacts != incremental.library_artifacts {
        mismatches.push(EquivalenceMismatch {
            field: "library_artifacts".to_string(),
            profile_id: None,
            target_id: None,
            clean_value: canonical_json_sha256(&clean.library_artifacts)?,
            incremental_value: canonical_json_sha256(&incremental.library_artifacts)?,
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

fn validate_embedded_compositional_metadata(
    manifest: &BundleManifest,
) -> Result<(), IncrementalError> {
    let mut seen_artifacts: BTreeSet<&str> = BTreeSet::new();
    for art in &manifest.library_artifacts {
        art.validate()?;
        if !seen_artifacts.insert(art.name.as_str()) {
            return Err(IncrementalError::Integrity(format!(
                "duplicate pinned library artifact `{}` in replay bundle",
                art.name
            )));
        }
    }

    let mut seen_exports: BTreeSet<(&str, &str)> = BTreeSet::new();
    for sym in &manifest.abi_exports {
        sym.validate()?;
        if !seen_exports.insert((sym.symbol_name.as_str(), sym.linkage.as_str())) {
            return Err(IncrementalError::Integrity(format!(
                "duplicate exported ABI symbol `{}` ({}) in replay bundle",
                sym.symbol_name, sym.linkage
            )));
        }

        // Source file must be pinned in manifest.files with matching SHA-256.
        let src_rec = manifest.files.get(&sym.source_file).ok_or_else(|| {
            IncrementalError::Integrity(format!(
                "exported ABI symbol `{}` references unpinned source_file `{}`",
                sym.symbol_name, sym.source_file
            ))
        })?;
        if src_rec.sha256 != sym.source_sha256 {
            return Err(IncrementalError::Integrity(format!(
                "exported ABI symbol `{}` source_sha256 `{}` disagrees with pinned file `{}` (`{}`)",
                sym.symbol_name, sym.source_sha256, sym.source_file, src_rec.sha256
            )));
        }

        // Cross-check against backing target verdicts when targets are present.
        if !manifest.targets.is_empty() {
            let suffix = format!("::{}", sym.symbol_name);
            let matching: Vec<&BundledTargetVerdict> = manifest
                .targets
                .iter()
                .filter(|t| {
                    t.source_file == sym.source_file
                        && (t.qualified_name == sym.symbol_name
                            || t.qualified_name.ends_with(&suffix))
                })
                .collect();
            if matching.is_empty() {
                return Err(IncrementalError::Replay(format!(
                    "exported ABI symbol `{}` (`{}`) has no backing verified target in bundle",
                    sym.symbol_name, sym.source_file
                )));
            }
            let mut receipt_matched = false;
            for t in matching {
                if !matches!(t.outcome, ProofStatus::Proved | ProofStatus::Conditional) {
                    return Err(IncrementalError::Replay(format!(
                        "exported ABI symbol `{}` backed by non-verified target `{}` with outcome `{}`",
                        sym.symbol_name, t.target_id, t.outcome
                    )));
                }
                if t.outcome == ProofStatus::Conditional && sym.verdict == ProofStatus::Proved {
                    return Err(IncrementalError::Replay(format!(
                        "boundary non-promotion violated: exported ABI symbol `{}` claims `proved` while backing target `{}` is `conditional`",
                        sym.symbol_name, t.target_id
                    )));
                }
                if t.source_sha256 != sym.source_sha256 {
                    return Err(IncrementalError::Integrity(format!(
                        "exported ABI symbol `{}` source_sha256 disagrees with backing target `{}`",
                        sym.symbol_name, t.target_id
                    )));
                }
                for bid in &t.matched_boundaries {
                    if !sym.residual_boundary_ids.contains(bid) {
                        return Err(IncrementalError::Replay(format!(
                            "silent residual boundary drop rejected: exported ABI symbol `{}` omitted target boundary `{bid}`",
                            sym.symbol_name
                        )));
                    }
                }
                if extract_target_antt_receipt_sha256(t).as_deref()
                    == Some(sym.antt_receipt_sha256.as_str())
                {
                    receipt_matched = true;
                }
            }
            if !receipt_matched {
                return Err(IncrementalError::Integrity(format!(
                    "exported ABI symbol `{}` antt_receipt_sha256 `{}` does not match any backing target AnTT receipt in bundle",
                    sym.symbol_name, sym.antt_receipt_sha256
                )));
            }
        }
    }

    Ok(())
}

/// Validate a compositional proof bundle fail-closed for downstream import (`#596`).
///
/// Enforces:
/// 1. Full Phase 1 bundle integrity (`replay_bundle_with_manifest`) and optional
///    pinned `expected_bundle_sha256`.
/// 2. Non-empty, verified `abi_exports` with valid AnTT receipts, matching pinned
///    source digests, and zero silent dropping of `residual_boundary_ids`.
/// 3. Live ELF/archive SHA-256 verification against `library_artifacts` for every
///    path in `opts.verify_libraries` (1-byte tamper fails closed).
/// 4. Exact canonical ABI signature compatibility for every `(symbol, signature)`
///    in `opts.expected_symbols`.
/// 5. Mandatory residual boundary propagation: any residual boundary caps
///    `unconditional_proved = false` and `overall_verdict = Conditional`.
pub fn validate_compositional_bundle(
    bundle_path: &Path,
    opts: &CompositionalImportOptions,
) -> Result<DependencyImportReceipt, IncrementalError> {
    let replay_opts = ReplayOptions {
        verify_against_source: opts.verify_against_source.clone(),
        contracts_dir: None,
        strict: opts.strict,
        expected_toolkit_digest: None,
        include_dirs: Vec::new(),
    };
    let (report, manifest) = replay_bundle_with_manifest(bundle_path, &replay_opts)?;

    if let Some(ref expected_sha) = opts.expected_bundle_sha256 {
        if !is_valid_sha256_hex(expected_sha) {
            return Err(IncrementalError::Integrity(format!(
                "expected_bundle_sha256 `{expected_sha}` is not a valid 64-hex SHA-256"
            )));
        }
        if manifest.bundle_sha256 != *expected_sha {
            return Err(IncrementalError::Integrity(format!(
                "compositional bundle digest mismatch: expected `{expected_sha}`, got `{}`",
                manifest.bundle_sha256
            )));
        }
    }

    if manifest.abi_exports.is_empty() {
        return Err(IncrementalError::Replay(
            "compositional bundle contains zero `abi_exports`; cannot import an empty ABI surface"
                .to_string(),
        ));
    }

    // Re-run embedded compositional checks explicitly so empty/malformed metadata is impossible.
    validate_embedded_compositional_metadata(&manifest)?;

    // Verify any requested live library artifacts (`.a`/`.so`/`.o`) fail-closed!
    let mut verified_libraries: Vec<VerifiedLibraryReceipt> = manifest
        .library_artifacts
        .iter()
        .map(|a| VerifiedLibraryReceipt {
            name: a.name.clone(),
            path: a.path.clone(),
            elf_sha256: a.elf_sha256.clone(),
            arch: a.arch.clone(),
            live_verified: false,
        })
        .collect();

    if !opts.verify_libraries.is_empty() {
        if verified_libraries.is_empty() {
            return Err(IncrementalError::Integrity(
                "--verify-library requested, but compositional bundle pins zero `library_artifacts`"
                    .to_string(),
            ));
        }
        for lib_path in &opts.verify_libraries {
            reject_symlink_ancestors(lib_path, None)?;
            let bytes = read_regular_bytes(lib_path)?;
            let detected_arch = inspect_library_artifact_bytes(&bytes)?;
            let live_sha = sha256_bytes(&bytes);
            let lib_name = lib_path
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or_default();
            let lib_path_norm = lib_path.to_string_lossy().replace('\\', "/");

            let matched_idx = verified_libraries
                .iter()
                .position(|a| {
                    a.path == lib_path_norm
                        || a.name == lib_name
                        || lib_path_norm.ends_with(&format!("/{}", a.path))
                })
                .or_else(|| (verified_libraries.len() == 1).then_some(0))
                .ok_or_else(|| {
                    IncrementalError::Integrity(format!(
                        "library `{}` does not match any pinned artifact in bundle",
                        lib_path.display()
                    ))
                })?;

            let art = &mut verified_libraries[matched_idx];
            if live_sha != art.elf_sha256 {
                return Err(IncrementalError::Integrity(format!(
                    "tampered library artifact `{}`: expected ELF SHA-256 `{}`, got `{live_sha}`",
                    art.name, art.elf_sha256
                )));
            }
            if art.arch != "archive" && detected_arch != "archive" && art.arch != detected_arch {
                return Err(IncrementalError::Integrity(format!(
                    "library artifact `{}` arch mismatch: pinned `{}`, live `{detected_arch}`",
                    art.name, art.arch
                )));
            }
            art.live_verified = true;
        }
    }

    // Verify every requested expected symbol + canonical ABI signature fail-closed!
    for (exp_sym, exp_sig) in &opts.expected_symbols {
        let matched = manifest
            .abi_exports
            .iter()
            .find(|s| s.symbol_name == *exp_sym)
            .ok_or_else(|| {
                IncrementalError::Replay(format!(
                    "expected ABI symbol `{exp_sym}` is not exported by bundle `{}`",
                    report.bundle_path
                ))
            })?;
        let compatible = abi_signatures_compatible(exp_sig, &matched.signature)?;
        if !compatible {
            let exp_canon = canonicalize_abi_signature(exp_sig)?;
            let got_canon = canonicalize_abi_signature(&matched.signature)?;
            return Err(IncrementalError::Replay(format!(
                "ABI signature mismatch for symbol `{exp_sym}`: caller expects `{exp_canon}`, bundle exports `{got_canon}`"
            )));
        }
    }

    // Build verified imported symbols and propagate ALL residual boundaries fail-closed.
    let mut verified_symbols = Vec::with_capacity(manifest.abi_exports.len());
    let mut residual_set: BTreeSet<String> = BTreeSet::new();
    let mut any_conditional = false;

    for sym in &manifest.abi_exports {
        let canonical_signature = sym.canonical_signature()?;
        let composed_verdict = sym.composed_verdict()?;
        if composed_verdict == ProofStatus::Conditional {
            any_conditional = true;
        }
        for bid in &sym.residual_boundary_ids {
            residual_set.insert(bid.clone());
        }
        verified_symbols.push(ImportedAbiSymbol {
            symbol_name: sym.symbol_name.clone(),
            linkage: sym.linkage.clone(),
            signature: sym.signature.clone(),
            canonical_signature,
            exported_verdict: sym.verdict,
            composed_verdict,
            requires: sym.requires.clone(),
            ensures: sym.ensures.clone(),
            source_file: sym.source_file.clone(),
            source_sha256: sym.source_sha256.clone(),
            antt_receipt_sha256: sym.antt_receipt_sha256.clone(),
            residual_boundary_ids: sym.residual_boundary_ids.clone(),
        });
    }

    let residual_boundary_ids: Vec<String> = residual_set.into_iter().collect();
    let overall_verdict = if !residual_boundary_ids.is_empty() || any_conditional {
        ProofStatus::Conditional
    } else {
        ProofStatus::Proved
    };
    let unconditional_proved =
        overall_verdict == ProofStatus::Proved && residual_boundary_ids.is_empty();

    let mut receipt = DependencyImportReceipt {
        schema_version: DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION,
        kind: DEPENDENCY_IMPORT_RECEIPT_KIND.to_string(),
        bundle_path: report.bundle_path,
        bundle_sha256: manifest.bundle_sha256,
        imported_at: Utc::now().to_rfc3339(),
        overall_verdict,
        unconditional_proved,
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: vec![
                "imported compositional safety proof bundles never discharge caller liveness/progress"
                    .to_string(),
            ],
        },
        verified_symbols,
        verified_libraries,
        residual_boundary_ids,
        receipt_sha256: String::new(),
    };
    receipt.seal()?;
    receipt.verify_integrity()?;
    Ok(receipt)
}
