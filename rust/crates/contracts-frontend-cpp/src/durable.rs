//! Multi-profile durable inventory store (`CombinedDurableInventory`) backed by
//! gzip-compressed per-TU chunk records (`flate2`) + atomic manifest/index writes
//! via `contracts_schema::fs_safe`.
//!
//! Capabilities:
//! - Supports arbitrary dialect × mode matrices (`c++23`/`c++26` × `dev`/`debug`/`release`).
//! - Cross-profile disjoint variant merging (`#229`): identical bindings share one
//!   variant; profile-divergent signatures/qualifiers/locations produce disjoint
//!   profile-scoped variants with explicit `profile_visibility`.
//! - Git provenance (`source_revision`, `source_dirty`).
//! - Streaming chunk reads (`stream_tu_chunks`) and per-profile function reads
//!   without loading all full TU archives into RAM.
//! - Cryptographic SHA-256 verification of every chunk and manifest seal.

use contracts_schema::{
    atomic_write_bytes, atomic_write_json, canonical_json_sha256, is_valid_sha256_hex,
    read_regular_bytes, read_regular_to_string, reject_symlink_ancestors, sha256_bytes,
    strict_contained_path, to_canonical_json_string,
};
use flate2::read::GzDecoder;
use flate2::write::GzEncoder;
use flate2::Compression;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::error::CppFrontendError;
use crate::libclang::{
    ExtractedFunction, ExtractedRecord, LibClangIdentity, ProfileInventory, TuExtractionResult,
};

/// Durable inventory schema version.
pub const DURABLE_SCHEMA_VERSION: u32 = 1;

/// Durable inventory manifest kind.
pub const DURABLE_KIND: &str = "combined-durable-inventory";

/// Manifest filename inside a durable inventory directory.
pub const DURABLE_MANIFEST_FILENAME: &str = "manifest.json";

/// Hard upper bound on decompressed bytes per durable gzip artifact (64 MiB),
/// preventing unbounded memory exhaustion from malicious gzip bombs.
pub const MAX_DECOMPRESSED_BYTES: u64 = 64 * 1024 * 1024;

/// Git provenance detected for `source_root`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GitProvenance {
    pub source_revision: Option<String>,
    pub source_dirty: Option<bool>,
}

/// Detect `source_revision` (`git rev-parse HEAD`) and `source_dirty`
/// (`git status --porcelain -- .`) without mutating the repository.
pub fn detect_git_provenance(source_root: &Path) -> GitProvenance {
    let rev = Command::new("git")
        .args(["--no-optional-locks", "-C"])
        .arg(source_root)
        .args(["rev-parse", "HEAD"])
        .output();
    let source_revision = match rev {
        Ok(out) if out.status.success() => {
            let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
            if s.is_empty() { None } else { Some(s) }
        }
        _ => None,
    };

    let dirty = Command::new("git")
        .args(["--no-optional-locks", "-C"])
        .arg(source_root)
        .args(["status", "--porcelain", "--", "."])
        .output();
    let source_dirty = match dirty {
        Ok(out) if out.status.success() => Some(!String::from_utf8_lossy(&out.stdout).trim().is_empty()),
        _ => None,
    };

    GitProvenance {
        source_revision,
        source_dirty,
    }
}

/// Reference to a single compressed per-TU chunk stored on disk.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TuChunkRef {
    pub context_id: String,
    pub file: String,
    pub status: String,
    pub rel_path: String,
    pub compressed_sha256: String,
    pub uncompressed_sha256: String,
    pub compressed_bytes: u64,
}

/// Compact profile index metadata stored inside `manifest.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DurableProfileIndex {
    pub id: String,
    pub dialect: String,
    pub mode: String,
    pub status: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    pub function_count: usize,
    pub record_count: usize,
    pub error_diagnostic_count: usize,
    pub unobserved_source_files: Vec<String>,
    pub input_fingerprint: String,
    pub tu_chunks: Vec<TuChunkRef>,
    pub functions_rel_path: String,
    pub functions_compressed_sha256: String,
    pub records_rel_path: String,
    pub records_compressed_sha256: String,
}

/// Cross-profile merged function variant (`#229` disjoint variant support).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MergedFunctionVariant {
    pub id: String,
    pub variant_key: String,
    pub qualified_name: String,
    pub canonical_signature: String,
    pub profiles: Vec<String>,
    pub profile_visibility: BTreeMap<String, String>,
    pub function: ExtractedFunction,
}

/// Cross-profile merged inventory summary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MergedInventory {
    pub variants: Vec<MergedFunctionVariant>,
    pub total_unique_function_ids: usize,
    pub multi_variant_function_ids: Vec<String>,
    pub unexamined_profiles: Vec<String>,
}

/// Binding fingerprint distinguishing `#229` disjoint profile-scoped variants.
pub fn variant_binding_key(func: &ExtractedFunction) -> Result<String, CppFrontendError> {
    Ok(canonical_json_sha256(&(
        &func.id,
        &func.canonical_signature,
        &func.qualifiers,
        &func.owner,
        &func.ownership,
        &func.template_context,
        &func.template_parameters,
    ))?)
}

/// Merge multiple profiles into cross-profile disjoint variants (`#229`).
///
/// Functions with identical `(id, binding_key)` across profiles merge into a single
/// variant listing all observing profiles. Functions sharing an `id` but differing in
/// signature, qualifiers, or owner location across profiles (e.g. `c++23-debug` vs
/// `c++26-release`) produce disjoint profile-scoped variants with explicit
/// `profile_visibility`.
pub fn merge_cross_profile_variants(
    profiles: &[ProfileInventory],
) -> Result<MergedInventory, CppFrontendError> {
    let mut profile_statuses: BTreeMap<String, String> = BTreeMap::new();
    let mut unexamined_profiles = Vec::new();
    for p in profiles {
        if profile_statuses.insert(p.id.clone(), p.status.clone()).is_some() {
            return Err(CppFrontendError::Durable(format!(
                "duplicate profile `{}` in multi-profile merge",
                p.id
            )));
        }
        if p.status == "unexamined" {
            unexamined_profiles.push(p.id.clone());
        }
    }
    unexamined_profiles.sort();

    // Track which profiles observe each function id overall.
    let mut id_to_profiles: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    // Group by (id, variant_key) -> (profiles, representative function).
    let mut by_id_variant: BTreeMap<String, BTreeMap<String, (BTreeSet<String>, ExtractedFunction)>> =
        BTreeMap::new();

    for p in profiles {
        if p.status != "inventoried" {
            continue;
        }
        let mut seen_in_profile = BTreeSet::new();
        for func in &p.functions {
            if !seen_in_profile.insert(func.id.clone()) {
                return Err(CppFrontendError::Durable(format!(
                    "duplicate function id `{}` within profile `{}`",
                    func.id, p.id
                )));
            }
            let vkey = variant_binding_key(func)?;
            id_to_profiles
                .entry(func.id.clone())
                .or_default()
                .insert(p.id.clone());
            let entry = by_id_variant
                .entry(func.id.clone())
                .or_default()
                .entry(vkey)
                .or_insert_with(|| (BTreeSet::new(), func.clone()));
            entry.0.insert(p.id.clone());
        }
    }

    let mut variants = Vec::new();
    let mut multi_variant_function_ids = Vec::new();
    let total_unique_function_ids = by_id_variant.len();

    for (id, vmap) in by_id_variant {
        if vmap.len() > 1 {
            multi_variant_function_ids.push(id.clone());
        }
        let observing_any = &id_to_profiles[&id];
        for (vkey, (vprofiles, func)) in vmap {
            let mut visibility = BTreeMap::new();
            for (pid, pstatus) in &profile_statuses {
                let state = if vprofiles.contains(pid) {
                    "visible".to_string()
                } else if observing_any.contains(pid) {
                    "disjoint-variant".to_string()
                } else if pstatus == "inventoried" {
                    "absent".to_string()
                } else {
                    pstatus.clone()
                };
                visibility.insert(pid.clone(), state);
            }
            variants.push(MergedFunctionVariant {
                id: id.clone(),
                variant_key: vkey,
                qualified_name: func.qualified_name.clone(),
                canonical_signature: func.canonical_signature.clone(),
                profiles: vprofiles.into_iter().collect(),
                profile_visibility: visibility,
                function: func,
            });
        }
    }

    Ok(MergedInventory {
        variants,
        total_unique_function_ids,
        multi_variant_function_ids,
        unexamined_profiles,
    })
}

/// Top-level manifest stored in `<durable_dir>/manifest.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DurableManifest {
    pub schema_version: u32,
    pub kind: String,
    pub source_root: String,
    pub source_revision: Option<String>,
    pub source_dirty: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub toolchain: Option<LibClangIdentity>,
    pub profiles: Vec<DurableProfileIndex>,
    pub unexamined_profiles: Vec<String>,
    pub total_unique_function_ids: usize,
    pub multi_variant_function_ids: Vec<String>,
    pub merged_variants_rel_path: String,
    pub merged_variants_compressed_sha256: String,
    pub manifest_sha256: String,
}

#[derive(Serialize)]
struct ManifestSealPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    source_root: &'a str,
    source_revision: &'a Option<String>,
    source_dirty: Option<bool>,
    toolchain: &'a Option<LibClangIdentity>,
    profiles: &'a [DurableProfileIndex],
    unexamined_profiles: &'a [String],
    total_unique_function_ids: usize,
    multi_variant_function_ids: &'a [String],
    merged_variants_rel_path: &'a str,
    merged_variants_compressed_sha256: &'a str,
}

/// Disk-backed multi-profile durable inventory supporting atomic writes,
/// integrity verification, and streaming chunk iteration.
#[derive(Debug, Clone)]
pub struct CombinedDurableInventory {
    dir: PathBuf,
    manifest: DurableManifest,
}

impl CombinedDurableInventory {
    /// Persist a multi-profile inventory set atomically into `dir` using
    /// gzip-compressed per-TU chunks (`flate2`) and a sealed `manifest.json`.
    pub fn write(
        dir: &Path,
        source_root: &Path,
        toolchain: Option<LibClangIdentity>,
        profiles: &[ProfileInventory],
    ) -> Result<Self, CppFrontendError> {
        reject_symlink_ancestors(dir, None)?;
        if !dir.exists() {
            std::fs::create_dir_all(dir).map_err(|source| CppFrontendError::Io {
                path: dir.to_path_buf(),
                source,
            })?;
        }
        reject_symlink_ancestors(dir, None)?;

        let provenance = detect_git_provenance(source_root);
        let merged = merge_cross_profile_variants(profiles)?;

        let mut profile_indices = Vec::with_capacity(profiles.len());
        let mut seen_safe_dirs = BTreeSet::new();
        for prof in profiles {
            let safe_pid = sanitize_profile_dir_name(&prof.id)?;
            if !seen_safe_dirs.insert(safe_pid.clone()) {
                return Err(CppFrontendError::Durable(format!(
                    "sanitized durable directory collision for profile `{}` (`{safe_pid}`)",
                    prof.id
                )));
            }
            let mut tu_chunks = Vec::with_capacity(prof.translation_units.len());

            for tu in &prof.translation_units {
                let raw_json = to_canonical_json_string(tu)?;
                let uncompressed_sha256 = sha256_bytes(raw_json.as_bytes());
                let compressed = gzip_bytes(raw_json.as_bytes())?;
                let compressed_sha256 = sha256_bytes(&compressed);
                let rel_path = format!("chunks/{safe_pid}/{uncompressed_sha256}.json.gz");
                let target = strict_contained_path(dir, &rel_path)?;
                atomic_write_bytes(&target, &compressed)?;
                tu_chunks.push(TuChunkRef {
                    context_id: tu.context_id.clone(),
                    file: tu.file.clone(),
                    status: tu.status.clone(),
                    rel_path,
                    compressed_sha256,
                    uncompressed_sha256,
                    compressed_bytes: compressed.len() as u64,
                });
            }

            let fns_json = to_canonical_json_string(&prof.functions)?;
            let fns_gz = gzip_bytes(fns_json.as_bytes())?;
            let fns_sha = sha256_bytes(&fns_gz);
            let fns_rel = format!("functions/{safe_pid}.json.gz");
            atomic_write_bytes(&strict_contained_path(dir, &fns_rel)?, &fns_gz)?;

            let recs_json = to_canonical_json_string(&prof.records)?;
            let recs_gz = gzip_bytes(recs_json.as_bytes())?;
            let recs_sha = sha256_bytes(&recs_gz);
            let recs_rel = format!("records/{safe_pid}.json.gz");
            atomic_write_bytes(&strict_contained_path(dir, &recs_rel)?, &recs_gz)?;

            profile_indices.push(DurableProfileIndex {
                id: prof.id.clone(),
                dialect: prof.dialect.clone(),
                mode: prof.mode.clone(),
                status: prof.status.clone(),
                reason: prof.reason.clone(),
                function_count: prof.functions.len(),
                record_count: prof.records.len(),
                error_diagnostic_count: prof.error_diagnostic_count,
                unobserved_source_files: prof.unobserved_source_files.clone(),
                input_fingerprint: prof.input_fingerprint.clone(),
                tu_chunks,
                functions_rel_path: fns_rel,
                functions_compressed_sha256: fns_sha,
                records_rel_path: recs_rel,
                records_compressed_sha256: recs_sha,
            });
        }

        let merged_json = to_canonical_json_string(&merged)?;
        let merged_gz = gzip_bytes(merged_json.as_bytes())?;
        let merged_sha = sha256_bytes(&merged_gz);
        let merged_rel = "merged-variants.json.gz".to_string();
        atomic_write_bytes(&strict_contained_path(dir, &merged_rel)?, &merged_gz)?;

        let source_root_str = source_root.to_string_lossy().into_owned();
        let manifest_sha256 = canonical_json_sha256(&ManifestSealPayload {
            schema_version: DURABLE_SCHEMA_VERSION,
            kind: DURABLE_KIND,
            source_root: &source_root_str,
            source_revision: &provenance.source_revision,
            source_dirty: provenance.source_dirty,
            toolchain: &toolchain,
            profiles: &profile_indices,
            unexamined_profiles: &merged.unexamined_profiles,
            total_unique_function_ids: merged.total_unique_function_ids,
            multi_variant_function_ids: &merged.multi_variant_function_ids,
            merged_variants_rel_path: &merged_rel,
            merged_variants_compressed_sha256: &merged_sha,
        })?;

        let manifest = DurableManifest {
            schema_version: DURABLE_SCHEMA_VERSION,
            kind: DURABLE_KIND.to_string(),
            source_root: source_root_str,
            source_revision: provenance.source_revision,
            source_dirty: provenance.source_dirty,
            toolchain,
            profiles: profile_indices,
            unexamined_profiles: merged.unexamined_profiles,
            total_unique_function_ids: merged.total_unique_function_ids,
            multi_variant_function_ids: merged.multi_variant_function_ids,
            merged_variants_rel_path: merged_rel,
            merged_variants_compressed_sha256: merged_sha,
            manifest_sha256,
        };

        let manifest_path = strict_contained_path(dir, DURABLE_MANIFEST_FILENAME)?;
        atomic_write_json(&manifest_path, &manifest)?;

        Ok(Self {
            dir: dir.to_path_buf(),
            manifest,
        })
    }

    /// Open an existing durable inventory directory and validate its manifest seal
    /// fail-closed (without eagerly loading all TU chunks into RAM).
    pub fn open(dir: &Path) -> Result<Self, CppFrontendError> {
        reject_symlink_ancestors(dir, None)?;
        let manifest_path = strict_contained_path(dir, DURABLE_MANIFEST_FILENAME)?;
        let raw = read_regular_to_string(&manifest_path)?;
        let manifest: DurableManifest = serde_json::from_str(&raw)?;
        validate_manifest_seal(&manifest)?;
        Ok(Self {
            dir: dir.to_path_buf(),
            manifest,
        })
    }

    /// Return the directory containing this durable inventory.
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Return the validated manifest metadata.
    pub fn manifest(&self) -> &DurableManifest {
        &self.manifest
    }

    /// Verify every referenced chunk, function archive, record archive, and merged
    /// variant archive on disk against its recorded SHA-256 digest (rejecting symlinks
    /// and any tampered or missing artifact).
    pub fn verify_integrity(&self) -> Result<(), CppFrontendError> {
        self.verify_aggregate_archives()?;
        for prof in &self.manifest.profiles {
            for chunk in &prof.tu_chunks {
                verify_gzip_artifact(
                    &self.dir,
                    &chunk.rel_path,
                    &chunk.compressed_sha256,
                    Some(&chunk.uncompressed_sha256),
                )?;
            }
        }
        Ok(())
    }

    /// Check the manifest and non-TU archives. Callers must still verify every
    /// TU chunk, either explicitly or by exhausting each verified TU stream.
    pub(crate) fn verify_aggregate_archives(&self) -> Result<(), CppFrontendError> {
        validate_manifest_seal(&self.manifest)?;

        verify_gzip_artifact(
            &self.dir,
            &self.manifest.merged_variants_rel_path,
            &self.manifest.merged_variants_compressed_sha256,
            None,
        )?;

        for prof in &self.manifest.profiles {
            verify_gzip_artifact(
                &self.dir,
                &prof.functions_rel_path,
                &prof.functions_compressed_sha256,
                None,
            )?;
            verify_gzip_artifact(
                &self.dir,
                &prof.records_rel_path,
                &prof.records_compressed_sha256,
                None,
            )?;
        }
        Ok(())
    }

    /// Stream per-TU extraction chunks for a single profile one at a time, verifying
    /// both compressed and uncompressed SHA-256 digests on every read without loading
    /// all TU archives into RAM.
    pub fn stream_tu_chunks<'a>(
        &'a self,
        profile_id: &str,
    ) -> Result<impl Iterator<Item = Result<TuExtractionResult, CppFrontendError>> + 'a, CppFrontendError>
    {
        let prof = self
            .manifest
            .profiles
            .iter()
            .find(|p| p.id == profile_id)
            .ok_or_else(|| {
                CppFrontendError::Durable(format!(
                    "profile `{profile_id}` not found in durable inventory"
                ))
            })?;

        let dir = &self.dir;
        Ok(prof.tu_chunks.iter().map(move |chunk| {
            let uncompressed = read_verified_gzip(
                dir,
                &chunk.rel_path,
                &chunk.compressed_sha256,
                Some(&chunk.uncompressed_sha256),
            )?;
            let tu: TuExtractionResult = serde_json::from_slice(&uncompressed)?;
            Ok(tu)
        }))
    }

    /// Load a single profile's extracted functions on demand without loading other profiles.
    pub fn read_profile_functions(
        &self,
        profile_id: &str,
    ) -> Result<Vec<ExtractedFunction>, CppFrontendError> {
        let prof = self
            .manifest
            .profiles
            .iter()
            .find(|p| p.id == profile_id)
            .ok_or_else(|| {
                CppFrontendError::Durable(format!(
                    "profile `{profile_id}` not found in durable inventory"
                ))
            })?;
        let data = read_verified_gzip(
            &self.dir,
            &prof.functions_rel_path,
            &prof.functions_compressed_sha256,
            None,
        )?;
        Ok(serde_json::from_slice(&data)?)
    }

    /// Load a single profile's extracted records on demand without loading other profiles.
    pub fn read_profile_records(
        &self,
        profile_id: &str,
    ) -> Result<Vec<ExtractedRecord>, CppFrontendError> {
        let prof = self
            .manifest
            .profiles
            .iter()
            .find(|p| p.id == profile_id)
            .ok_or_else(|| {
                CppFrontendError::Durable(format!(
                    "profile `{profile_id}` not found in durable inventory"
                ))
            })?;
        let data = read_verified_gzip(
            &self.dir,
            &prof.records_rel_path,
            &prof.records_compressed_sha256,
            None,
        )?;
        Ok(serde_json::from_slice(&data)?)
    }

    /// Load the precomputed cross-profile merged variant table.
    pub fn read_merged_variants(&self) -> Result<MergedInventory, CppFrontendError> {
        let data = read_verified_gzip(
            &self.dir,
            &self.manifest.merged_variants_rel_path,
            &self.manifest.merged_variants_compressed_sha256,
            None,
        )?;
        Ok(serde_json::from_slice(&data)?)
    }

    /// Export a schema-1 `source-inventory` JSON value directly compatible with
    /// `contracts-sidecar::scaffold_from_inventory_value` (`contracts scaffold`).
    pub fn to_scaffold_inventory_json(&self) -> Result<Value, CppFrontendError> {
        let mut profiles_json = Vec::with_capacity(self.manifest.profiles.len());
        for prof in &self.manifest.profiles {
            let fns = self.read_profile_functions(&prof.id)?;
            let recs = self.read_profile_records(&prof.id)?;
            let types_json: Vec<Value> = recs
                .iter()
                .map(|r| {
                    json!({
                        "id": r.id,
                        "cpp": r.cpp,
                        "location": r.owner,
                    })
                })
                .collect();
            profiles_json.push(json!({
                "id": prof.id,
                "dialect": prof.dialect,
                "mode": prof.mode,
                "status": prof.status,
                "reason": prof.reason,
                "input_fingerprint": prof.input_fingerprint,
                "unobserved_source_files": prof.unobserved_source_files,
                "functions": fns,
                "types": types_json,
            }));
        }

        Ok(json!({
            "schema_version": 1,
            "kind": "source-inventory",
            "source_root": self.manifest.source_root,
            "source_revision": self.manifest.source_revision,
            "source_dirty": self.manifest.source_dirty,
            "manifest_sha256": self.manifest.manifest_sha256,
            "profiles": profiles_json,
        }))
    }
}

fn validate_manifest_seal(manifest: &DurableManifest) -> Result<(), CppFrontendError> {
    if manifest.schema_version != DURABLE_SCHEMA_VERSION {
        return Err(CppFrontendError::Durable(format!(
            "unsupported durable inventory schema_version {}",
            manifest.schema_version
        )));
    }
    if manifest.kind != DURABLE_KIND {
        return Err(CppFrontendError::Durable(format!(
            "unexpected durable inventory kind {:?}",
            manifest.kind
        )));
    }
    if !is_valid_sha256_hex(&manifest.manifest_sha256) {
        return Err(CppFrontendError::Durable(
            "manifest_sha256 is not a valid 64-char SHA-256 hex digest".to_string(),
        ));
    }
    let expected = canonical_json_sha256(&ManifestSealPayload {
        schema_version: manifest.schema_version,
        kind: &manifest.kind,
        source_root: &manifest.source_root,
        source_revision: &manifest.source_revision,
        source_dirty: manifest.source_dirty,
        toolchain: &manifest.toolchain,
        profiles: &manifest.profiles,
        unexamined_profiles: &manifest.unexamined_profiles,
        total_unique_function_ids: manifest.total_unique_function_ids,
        multi_variant_function_ids: &manifest.multi_variant_function_ids,
        merged_variants_rel_path: &manifest.merged_variants_rel_path,
        merged_variants_compressed_sha256: &manifest.merged_variants_compressed_sha256,
    })?;
    if manifest.manifest_sha256 != expected {
        return Err(CppFrontendError::Durable(format!(
            "durable manifest_sha256 mismatch: expected {expected}, found {}",
            manifest.manifest_sha256
        )));
    }
    Ok(())
}

/// Lossless, injective, collision-free directory name sanitizer for profile IDs.
///
/// Rejects empty strings, `.`, `..`, path separators, and NUL bytes; encodes every
/// byte outside `[A-Za-z0-9-]` losslessly and appends an 8-hex SHA-256 suffix so
/// distinct profile IDs (e.g. `c++23-dev` vs `cpp23-dev`) can never collide.
pub fn sanitize_profile_dir_name(profile_id: &str) -> Result<String, CppFrontendError> {
    if profile_id.trim().is_empty()
        || profile_id == "."
        || profile_id == ".."
        || profile_id.contains('/')
        || profile_id.contains('\\')
        || profile_id.contains("..")
        || profile_id.contains('\0')
    {
        return Err(CppFrontendError::Durable(format!(
            "invalid profile id `{profile_id}` for durable storage"
        )));
    }
    let mut encoded = String::with_capacity(profile_id.len() + 12);
    for b in profile_id.as_bytes() {
        if b.is_ascii_alphanumeric() || *b == b'-' {
            encoded.push(*b as char);
        } else {
            encoded.push_str(&format!("_{b:02x}_"));
        }
    }
    let hash = sha256_bytes(profile_id.as_bytes());
    encoded.push('-');
    encoded.push_str(&hash[..8]);
    Ok(encoded)
}

fn gzip_bytes(data: &[u8]) -> Result<Vec<u8>, CppFrontendError> {
    let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
    encoder
        .write_all(data)
        .map_err(|source| CppFrontendError::Io {
            path: PathBuf::from("<gzip-encode>"),
            source,
        })?;
    encoder.finish().map_err(|source| CppFrontendError::Io {
        path: PathBuf::from("<gzip-finish>"),
        source,
    })
}

/// Decompress a verified gzip artifact with an explicit upper byte bound,
/// failing closed on SHA-256 mismatch, truncated/corrupt gzip, or bomb overflow.
pub fn read_verified_gzip_with_limit(
    dir: &Path,
    rel_path: &str,
    expected_compressed_sha: &str,
    expected_uncompressed_sha: Option<&str>,
    max_decompressed_bytes: u64,
) -> Result<Vec<u8>, CppFrontendError> {
    let full = strict_contained_path(dir, rel_path)?;
    let compressed = read_regular_bytes(&full)?;
    let actual_compressed_sha = sha256_bytes(&compressed);
    if actual_compressed_sha != expected_compressed_sha {
        return Err(CppFrontendError::Durable(format!(
            "durable artifact `{rel_path}` compressed SHA-256 mismatch: expected {expected_compressed_sha}, actual {actual_compressed_sha}"
        )));
    }
    let mut decoder = GzDecoder::new(&compressed[..]).take(max_decompressed_bytes.saturating_add(1));
    let mut uncompressed = Vec::new();
    decoder
        .read_to_end(&mut uncompressed)
        .map_err(|source| CppFrontendError::Io { path: full, source })?;
    if uncompressed.len() as u64 > max_decompressed_bytes {
        return Err(CppFrontendError::Durable(format!(
            "durable gzip artifact `{rel_path}` exceeds maximum decompressed size limit ({max_decompressed_bytes} bytes)"
        )));
    }
    if let Some(exp_uncomp) = expected_uncompressed_sha {
        let actual_uncomp = sha256_bytes(&uncompressed);
        if actual_uncomp != exp_uncomp {
            return Err(CppFrontendError::Durable(format!(
                "durable artifact `{rel_path}` uncompressed SHA-256 mismatch: expected {exp_uncomp}, actual {actual_uncomp}"
            )));
        }
    }
    Ok(uncompressed)
}

fn read_verified_gzip(
    dir: &Path,
    rel_path: &str,
    expected_compressed_sha: &str,
    expected_uncompressed_sha: Option<&str>,
) -> Result<Vec<u8>, CppFrontendError> {
    read_verified_gzip_with_limit(
        dir,
        rel_path,
        expected_compressed_sha,
        expected_uncompressed_sha,
        MAX_DECOMPRESSED_BYTES,
    )
}

fn verify_gzip_artifact(
    dir: &Path,
    rel_path: &str,
    expected_compressed_sha: &str,
    expected_uncompressed_sha: Option<&str>,
) -> Result<(), CppFrontendError> {
    let _ = read_verified_gzip(dir, rel_path, expected_compressed_sha, expected_uncompressed_sha)?;
    Ok(())
}
