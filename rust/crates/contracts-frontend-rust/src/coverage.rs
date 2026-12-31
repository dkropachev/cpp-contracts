//! Locked dev+release workspace coverage inventory, conservative `DependencyGraph`
//! (MIR definition edges + monomorphized instance edges + `.rlib` object linkage),
//! `internal_call_sites` (including nested coroutines), scalar support/annotation
//! backlog projection, and fail-closed `validate_coverage`.
//!
//! Neither definition graphs nor monomorphized instance graphs grant proof credit:
//! `whole_driver` is ALWAYS `ProofStatus::Unproved` and `proved` counts are ALWAYS `0`.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, open_regular_no_symlink, reject_symlink_ancestors,
    sha256_bytes, sha256_file, AnnotationStatus, ProofStatus, SchemaError,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::driver::{
    ensure_driver_built, generate_random_nonce, native_frontend_identity, read_coverage_directory,
    verify_driver_toolchain_match, verify_toolchain, FrontendIdentity, PinnedDriver,
    RawRustFunction, RustExtractionReport, Translation, PINNED_NIGHTLY,
};
use crate::error::RustFrontendError;
use crate::features::{
    check_artifacts, library_command, normalize_package_id, normalize_path, resolve_units,
    CargoArtifactRecord, CargoUnitGraph, CargoUnitProfile,
};

/// Kind tag for workspace coverage reports.
pub const COVERAGE_KIND: &str = "rust-workspace-coverage";

/// Schema version for workspace coverage reports.
pub const COVERAGE_SCHEMA_VERSION: u32 = 1;

// ============================================================================
// GNU `ar` / `.rlib` Parser and Deterministic Archive Digest (`rlib.py`)
// ============================================================================

/// Parsed member offsets and GNU long-name table offsets from an ordinary `.rlib`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RlibArchiveIndex {
    pub members: BTreeMap<String, (usize, usize)>,
    pub long_name_offsets: BTreeMap<Vec<u8>, usize>,
}

/// Parse an ordinary GNU `ar` archive (`.rlib`), rejecting thin archives, malformed
/// headers/lengths, duplicate string tables, path separators, and duplicate members.
pub fn parse_rlib_members(data: &[u8]) -> Result<RlibArchiveIndex, RustFrontendError> {
    if !data.starts_with(b"!<arch>\n") {
        return Err(RustFrontendError::Coverage(
            "expected an ordinary rustc rlib GNU archive".into(),
        ));
    }
    let mut pos = 8usize;
    let mut long_names: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    let mut name_offsets: BTreeMap<Vec<u8>, usize> = BTreeMap::new();
    let mut files: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut saw_string_table = false;

    while pos < data.len() {
        if pos + 60 > data.len() {
            return Err(RustFrontendError::Coverage(
                "truncated rlib member header".into(),
            ));
        }
        let header = &data[pos..pos + 60];
        if &header[58..60] != b"`\n" {
            return Err(RustFrontendError::Coverage(
                "invalid rlib member header magic".into(),
            ));
        }
        let start = pos + 60;
        let len_str = std::str::from_utf8(&header[48..58])
            .map_err(|_| RustFrontendError::Coverage("non-UTF-8 rlib member length".into()))?
            .trim();
        let length: usize = len_str
            .parse()
            .map_err(|_| RustFrontendError::Coverage("invalid rlib member length".into()))?;
        let end = start.checked_add(length).ok_or_else(|| {
            RustFrontendError::Coverage("rlib member length overflow".into())
        })?;
        let pad = length % 2;
        pos = end.checked_add(pad).ok_or_else(|| {
            RustFrontendError::Coverage("rlib archive offset overflow".into())
        })?;
        if pos > data.len() || (pad == 1 && data[end] != b'\n') {
            return Err(RustFrontendError::Coverage(
                "invalid rlib member bounds or padding".into(),
            ));
        }

        let mut raw_name = &header[..16];
        while raw_name.last() == Some(&b' ') {
            raw_name = &raw_name[..raw_name.len() - 1];
        }
        if raw_name == b"/" {
            continue;
        }
        if raw_name == b"//" {
            if saw_string_table {
                return Err(RustFrontendError::Coverage(
                    "duplicate rlib GNU string table".into(),
                ));
            }
            saw_string_table = true;
            let table = &data[start..end];
            let mut off = 0usize;
            while off < table.len() {
                if let Some(rel_end) = table[off..].windows(2).position(|w| w == b"/\n") {
                    let entry = table[off..off + rel_end].to_vec();
                    if !entry.is_empty() && !entry.contains(&b'/') && !entry.contains(&b'\n') {
                        long_names.insert(off, entry.clone());
                        name_offsets.insert(entry, start + off);
                    }
                    off += rel_end + 2;
                } else {
                    break;
                }
            }
            continue;
        }

        let resolved_bytes = if let Some(rest) = raw_name.strip_prefix(b"/") {
            let idx_str = std::str::from_utf8(rest).map_err(|_| {
                RustFrontendError::Coverage("non-UTF-8 rlib long-name index".into())
            })?;
            let idx: usize = idx_str.parse().map_err(|_| {
                RustFrontendError::Coverage("invalid rlib long-name index".into())
            })?;
            long_names.get(&idx).cloned().ok_or_else(|| {
                RustFrontendError::Coverage(format!("missing rlib long-name entry at offset {idx}"))
            })?
        } else if let Some(stripped) = raw_name.strip_suffix(b"/") {
            stripped.to_vec()
        } else {
            raw_name.to_vec()
        };

        let key = String::from_utf8(resolved_bytes).map_err(|_| {
            RustFrontendError::Coverage("non-UTF-8 rlib member name".into())
        })?;
        if key.is_empty() || key.contains('/') || files.contains_key(&key) {
            return Err(RustFrontendError::Coverage(format!(
                "unsupported or duplicate rlib member `{key}`"
            )));
        }
        files.insert(key, (start, end));
    }

    Ok(RlibArchiveIndex {
        members: files,
        long_name_offsets: name_offsets,
    })
}

fn match_cgu_suffix_offset(name: &[u8]) -> Option<usize> {
    // Pattern: `[A-Za-z0-9_]+-[0-9a-f]{16}.[a-z0-9]{25}.([a-z0-9]{7}).rcgu.o`
    let stem = name.strip_suffix(b".rcgu.o")?;
    if stem.len() < 7 + 1 + 25 + 1 + 16 + 1 + 1 {
        return None;
    }
    let suffix_start = stem.len() - 7;
    if stem[suffix_start - 1] != b'.' {
        return None;
    }
    let suffix = &stem[suffix_start..];
    if !suffix
        .iter()
        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
    {
        return None;
    }
    let mid_end = suffix_start - 1;
    let mid_start = mid_end.checked_sub(25)?;
    if mid_start == 0 || stem[mid_start - 1] != b'.' {
        return None;
    }
    if !stem[mid_start..mid_end]
        .iter()
        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
    {
        return None;
    }
    let hash_end = mid_start - 1;
    let hash_start = hash_end.checked_sub(16)?;
    if hash_start == 0 || stem[hash_start - 1] != b'-' {
        return None;
    }
    if !stem[hash_start..hash_end]
        .iter()
        .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return None;
    }
    let prefix = &stem[..hash_start - 1];
    if prefix.is_empty()
        || !prefix
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
    {
        return None;
    }
    Some(suffix_start)
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || needle.len() > haystack.len() {
        return None;
    }
    haystack.windows(needle.len()).position(|w| w == needle)
}

/// Bind all bytes of a workspace `.rlib` except rustc's paired 7-character per-build
/// codegen-unit suffix between the GNU long-name table and `lib.rmeta-link`.
pub fn workspace_archive_digest(data: &[u8]) -> Result<String, RustFrontendError> {
    let index = parse_rlib_members(data)?;
    let files = &index.members;
    let name_offsets = &index.long_name_offsets;
    let Some(&(start, end)) = files.get("lib.rmeta-link") else {
        return Ok(sha256_bytes(data));
    };
    let meta_slice = &data[start..end];
    let mut edits = Vec::new();
    let mut suffixes: BTreeSet<&[u8]> = BTreeSet::new();

    for (name, &position) in name_offsets {
        let Some(suffix_rel) = match_cgu_suffix_offset(name) else {
            continue;
        };
        let Ok(name_str) = std::str::from_utf8(name) else {
            continue;
        };
        if !files.contains_key(name_str) || name.len() > 127 {
            continue;
        }
        let mut needle = Vec::with_capacity(1 + name.len());
        needle.push(name.len() as u8);
        needle.extend_from_slice(name);
        let Some(first) = find_subslice(meta_slice, &needle) else {
            continue;
        };
        if find_subslice(&meta_slice[first + 1..], &needle).is_some() {
            continue;
        }
        suffixes.insert(&name[suffix_rel..suffix_rel + 7]);
        edits.push(position + suffix_rel);
        edits.push(start + first + 1 + suffix_rel);
    }

    if suffixes.len() != 1 {
        return Ok(sha256_bytes(data));
    }
    let mut normalized = data.to_vec();
    for offset in edits {
        normalized[offset..offset + 7].copy_from_slice(b"_______");
    }
    Ok(sha256_bytes(&normalized))
}

// ============================================================================
// `internal_call_sites` & Scalar Support / Annotation Backlog Projection
// ============================================================================

/// A resolved internal call site from a caller to a callee, either via direct
/// MIR dependencies or inside a nested coroutine frame's promoted MIR blocks.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum InternalCallSite {
    Dependency,
    Coroutine {
        frame: String,
        block: u64,
        source: Value,
    },
}

/// Resolve all internal call sites from `caller` to `callee`, including calls
/// inside nested coroutine bodies matched by `DefPathHash` and `def_path`.
pub fn internal_call_sites(
    caller: &RawRustFunction,
    callee: &RawRustFunction,
) -> Vec<InternalCallSite> {
    let mut sites = Vec::new();
    for dep in &caller.dependencies {
        if dep.kind == "internal"
            && dep.def_hash == callee.def_hash
            && dep.crate_name == callee.crate_name
            && dep.callee_path == callee.def_path
        {
            sites.push(InternalCallSite::Dependency);
        }
    }
    for frame in &caller.coroutines {
        let Some(frame_hash) = frame.get("def_hash").and_then(Value::as_str) else {
            continue;
        };
        let Some(blocks) = frame.get("blocks").and_then(Value::as_array) else {
            continue;
        };
        for block in blocks {
            let is_cleanup = block
                .get("cleanup")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let kind = block.get("kind").and_then(Value::as_str).unwrap_or("");
            if !is_cleanup
                && matches!(kind, "call" | "poll")
                && block.get("def_hash").and_then(Value::as_str) == Some(callee.def_hash.as_str())
                && block.get("callee").and_then(Value::as_str) == Some(callee.def_path.as_str())
            {
                if let Some(block_idx) = block.get("block").and_then(Value::as_u64) {
                    sites.push(InternalCallSite::Coroutine {
                        frame: frame_hash.to_string(),
                        block: block_idx,
                        source: block.get("source").cloned().unwrap_or(Value::Null),
                    });
                }
            }
        }
    }
    sites
}

/// Scalar lowering support classification for one definition.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum BodySupport {
    Supported,
    Unsupported,
}

/// Scalar support and annotation backlog row for one compiler-selected Rust definition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScalarInventoryRow {
    pub target_id: String,
    pub qualified_name: String,
    pub def_hash: String,
    pub body_support: BodySupport,
    pub reason: Option<String>,
    pub annotation: AnnotationStatus,
    pub proof_status: ProofStatus,
    pub source_sha256: Option<String>,
    pub dependency_count: usize,
    pub coroutine_count: usize,
}

/// Aggregate scalar support and annotation backlog counts. `proved` is always 0.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScalarInventoryCounts {
    pub definitions: usize,
    pub supported: usize,
    pub unsupported: usize,
    pub pending: usize,
    pub ready: usize,
    pub proved: usize,
}

/// Projected scalar inventory and annotation backlog from a `RustExtractionReport`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScalarInventory {
    pub kind: String,
    pub schema_version: u32,
    pub profile: String,
    pub crate_name: String,
    pub counts: ScalarInventoryCounts,
    pub definitions: Vec<ScalarInventoryRow>,
    pub proof_status: ProofStatus,
    pub fingerprint: String,
}

/// Project scalar body support and annotation backlog from an extraction report
/// without a second compiler invocation.
pub fn project_scalar_inventory(
    report: &RustExtractionReport,
) -> Result<ScalarInventory, RustFrontendError> {
    if report.units.len() != report.extraction.functions.len() {
        return Err(RustFrontendError::Coverage(
            "inventory does not cover all compiler-selected functions".into(),
        ));
    }

    let mut rows = Vec::with_capacity(report.units.len());
    let mut supported = 0usize;
    let mut ready = 0usize;

    for def in &report.units {
        let raw = &report.extraction.functions[def.function_index];
        let (body_support, reason, annotation) = match &def.translation {
            Translation::Shared { unit } => {
                supported += 1;
                if unit.contract.annotation_status == AnnotationStatus::Ready {
                    ready += 1;
                }
                (BodySupport::Supported, None, unit.contract.annotation_status)
            }
            Translation::Unsupported { reason } => {
                let status = if def.annotation.is_some() {
                    // Unresolved annotation stays pending until it typechecks & lowers.
                    AnnotationStatus::Pending
                } else {
                    AnnotationStatus::Pending
                };
                (BodySupport::Unsupported, Some(reason.clone()), status)
            }
        };
        rows.push(ScalarInventoryRow {
            target_id: def.id.clone(),
            qualified_name: raw.qualified_name.clone(),
            def_hash: raw.def_hash.clone(),
            body_support,
            reason,
            annotation,
            proof_status: ProofStatus::Unproved,
            source_sha256: def.source_sha256.clone(),
            dependency_count: raw.dependencies.len(),
            coroutine_count: raw.coroutines.len(),
        });
    }

    let definitions = rows.len();
    let counts = ScalarInventoryCounts {
        definitions,
        supported,
        unsupported: definitions - supported,
        pending: definitions - ready,
        ready,
        proved: 0,
    };

    let kind = "rust-function-inventory".to_string();
    let proof_status = ProofStatus::Unproved;
    let fingerprint = canonical_json_sha256(&(
        1u32,
        &kind,
        &report.profile,
        &report.extraction.crate_name,
        &counts,
        &rows,
        proof_status,
    ))?;

    Ok(ScalarInventory {
        kind,
        schema_version: 1,
        profile: report.profile.clone(),
        crate_name: report.extraction.crate_name.clone(),
        counts,
        definitions: rows,
        proof_status,
        fingerprint,
    })
}

// ============================================================================
// Workspace Coverage Types & Conservative `DependencyGraph`
// ============================================================================

/// MIR use edge emitted by `driver/src/coverage.rs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageUseEdge {
    pub kind: String,
    pub target: Option<String>,
    pub detail: String,
}

/// Macro expansion provenance record attached to a coverage definition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageExpansion {
    #[serde(rename = "macro")]
    pub macro_id: String,
    pub kind: String,
}

/// One definition entry in a profile's coverage inventory.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageDefinition {
    /// Same compiler span as the proof extractor, including macro expansion sites.
    pub source_file: String,
    pub unit: String,
    pub name: String,
    pub kind: String,
    pub stage: String,
    pub visibility: Option<String>,
    pub implements: Option<String>,
    #[serde(default)]
    pub expansion: Vec<CoverageExpansion>,
    #[serde(default)]
    pub uses: Vec<CoverageUseEdge>,
    pub lowering_error: Option<String>,
    /// Digest of the validated contract metadata from this definition's MIR receipt.
    /// A digest records an annotation, independently of lowering and proof outcomes.
    pub annotation: Option<String>,
    /// Must be `"unsupported"` or `"unproved"`; coverage can NEVER assert `"proved"`.
    pub outcome: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rlib_artifact_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundaries: Option<Value>,
}

/// One monomorphized codegen instance emitted by rustc.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageInstance {
    pub unit: String,
    pub symbol: String,
    pub definition: String,
    pub name: String,
    pub kind: String,
    #[serde(default)]
    pub args: String,
    #[serde(default)]
    pub uses: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rlib_artifact_sha256: Option<String>,
}

/// Public re-export entry observed in coverage mode.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageReexport {
    pub unit: String,
    pub module: String,
    pub alias: String,
    pub target: String,
    pub name: String,
    pub kind: String,
}

/// Captured per-unit rustc invocation metadata for one coverage receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageInvocation {
    pub crate_hash: String,
    pub crate_name: String,
    pub target_triple: String,
    pub pointer_width: u16,
    pub opt_level: String,
    pub debug_assertions: bool,
    pub overflow_checks: bool,
    pub panic: String,
    pub features: Vec<String>,
    pub mir_stage: String,
    pub rustc_args: Vec<String>,
    pub inputs: BTreeMap<String, String>,
    pub imports: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rlib_archive_sha256: Option<String>,
}

/// Per-unit coverage counters. `proved` is always 0.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnitCoverageCounts {
    pub definitions: usize,
    pub function_bodies: usize,
    pub expanded: usize,
    pub public: usize,
    pub reachable: usize,
    pub unsupported: usize,
    pub unproved: usize,
    pub ready: usize,
    pub proved: usize,
    pub instances: usize,
    pub drop_glue: usize,
}

/// Selected workspace package target metadata.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoveragePackageTarget {
    pub package: String,
    pub version: String,
    pub kind: Vec<String>,
    pub feature_map: BTreeMap<String, Vec<String>>,
    pub manifest: String,
}

/// Computed summary fields for one `ProfileCoverage`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProfileCoverageSummary {
    pub counts: BTreeMap<String, UnitCoverageCounts>,
    pub roots: Vec<String>,
    pub reachable_nodes: usize,
    pub reachable_boundaries: usize,
    pub edges: usize,
}

/// Coverage inventory for a single Cargo profile (`"dev"` or `"release"`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProfileCoverage {
    pub id: String,
    pub status: String,
    pub command: Vec<String>,
    pub invocations: BTreeMap<String, CoverageInvocation>,
    pub artifacts: Vec<CargoArtifactRecord>,
    pub definitions: BTreeMap<String, CoverageDefinition>,
    pub instances: BTreeMap<String, CoverageInstance>,
    pub reexports: Vec<CoverageReexport>,
    #[serde(default)]
    pub declarations: BTreeMap<String, Value>,
    #[serde(default)]
    pub unsafe_impls: Vec<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unit_graph: Option<CargoUnitGraph>,
    pub counts: BTreeMap<String, UnitCoverageCounts>,
    pub roots: Vec<String>,
    pub reachable_nodes: usize,
    pub reachable_boundaries: usize,
    pub edges: usize,
}

/// Sealed workspace coverage report covering locked `dev` and `release` builds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WorkspaceCoverageReport {
    pub kind: String,
    pub schema_version: u32,
    pub source_revision: Option<String>,
    pub source_dirty: Option<bool>,
    pub cargo_inputs: BTreeMap<String, String>,
    pub compiler: String,
    pub frontend: FrontendIdentity,
    pub packages: BTreeMap<String, CoveragePackageTarget>,
    pub profiles: Vec<ProfileCoverage>,
    pub whole_driver: ProofStatus,
    pub fingerprint: String,
}

/// Conservative union of MIR definition dependencies, trait overrides, macro
/// expansions, monomorphized instance edges, and `.rlib` object linkage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencyGraph {
    pub edges: BTreeMap<String, BTreeSet<String>>,
    pub boundaries: BTreeMap<String, BTreeSet<(String, String)>>,
    pub roots: BTreeSet<String>,
    pub rlib_links: BTreeMap<String, String>,
}

impl DependencyGraph {
    /// Build a conservative `DependencyGraph` from a `ProfileCoverage`, failing closed
    /// on missing codegen instance targets or malformed `.rlib` digests.
    pub fn from_profile(profile: &ProfileCoverage) -> Result<Self, RustFrontendError> {
        let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut boundaries: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
        let mut roots: BTreeSet<String> = BTreeSet::new();
        let mut rlib_links: BTreeMap<String, String> = BTreeMap::new();
        let mut impls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

        for (unit_key, inv) in &profile.invocations {
            if let Some(ref digest) = inv.rlib_archive_sha256 {
                if !is_valid_sha256_hex(digest) {
                    return Err(RustFrontendError::Coverage(format!(
                        "invalid rlib_archive_sha256 on unit `{unit_key}`"
                    )));
                }
                rlib_links.insert(format!("unit:{unit_key}"), digest.clone());
            }
        }

        for (key, row) in &profile.definitions {
            if let Some(ref trait_item) = row.implements {
                impls
                    .entry(trait_item.clone())
                    .or_default()
                    .insert(key.clone());
            }
            if row.visibility.is_some() {
                roots.insert(key.clone());
            }
            if let Some(ref digest) = row.rlib_artifact_sha256 {
                if !is_valid_sha256_hex(digest) {
                    return Err(RustFrontendError::Coverage(format!(
                        "invalid rlib_artifact_sha256 on definition `{key}`"
                    )));
                }
                rlib_links.insert(format!("def:{key}"), digest.clone());
            }
        }

        for (trait_item, overrides) in &impls {
            if profile.definitions.contains_key(trait_item) {
                edges
                    .entry(trait_item.clone())
                    .or_default()
                    .extend(overrides.iter().cloned());
            }
        }

        for export in &profile.reexports {
            roots.insert(export.target.clone());
            if !profile.definitions.contains_key(&export.target) {
                boundaries
                    .entry(export.target.clone())
                    .or_default()
                    .insert(("reexport".to_string(), export.name.clone()));
            }
        }

        for (key, row) in &profile.definitions {
            for edge in &row.uses {
                if let Some(ref target) = edge.target {
                    if profile.definitions.contains_key(target) {
                        edges.entry(key.clone()).or_default().insert(target.clone());
                    } else {
                        boundaries
                            .entry(key.clone())
                            .or_default()
                            .insert((edge.kind.clone(), edge.detail.clone()));
                    }
                    if let Some(overrides) = impls.get(target) {
                        edges
                            .entry(key.clone())
                            .or_default()
                            .extend(overrides.iter().cloned());
                    }
                } else {
                    boundaries
                        .entry(key.clone())
                        .or_default()
                        .insert((edge.kind.clone(), edge.detail.clone()));
                }
            }
            for expansion in &row.expansion {
                if profile.definitions.contains_key(&expansion.macro_id) {
                    edges
                        .entry(key.clone())
                        .or_default()
                        .insert(expansion.macro_id.clone());
                } else {
                    boundaries
                        .entry(key.clone())
                        .or_default()
                        .insert(("expansion".to_string(), expansion.kind.clone()));
                }
            }
        }

        for (key, inst) in &profile.instances {
            for target in &inst.uses {
                if !profile.instances.contains_key(target) {
                    return Err(RustFrontendError::Coverage(format!(
                        "missing codegen dependency `{target}` of instance `{key}`"
                    )));
                }
            }
            if !inst.uses.is_empty() {
                edges
                    .entry(key.clone())
                    .or_default()
                    .extend(inst.uses.iter().cloned());
            }
            if profile.definitions.contains_key(&inst.definition) {
                edges
                    .entry(inst.definition.clone())
                    .or_default()
                    .insert(key.clone());
                edges
                    .entry(key.clone())
                    .or_default()
                    .insert(inst.definition.clone());
            } else {
                boundaries
                    .entry(key.clone())
                    .or_default()
                    .insert((inst.kind.clone(), inst.name.clone()));
            }
            if let Some(ref digest) = inst.rlib_artifact_sha256 {
                if !is_valid_sha256_hex(digest) {
                    return Err(RustFrontendError::Coverage(format!(
                        "invalid rlib_artifact_sha256 on instance `{key}`"
                    )));
                }
                rlib_links.insert(format!("inst:{key}"), digest.clone());
            }
        }

        Ok(Self {
            edges,
            boundaries,
            roots,
            rlib_links,
        })
    }

    /// Return all node IDs in the transitive closure of `starting_roots` (inclusive).
    /// Fails closed if any starting root is not in `self.roots`.
    pub fn closure(
        &self,
        starting_roots: &BTreeSet<String>,
    ) -> Result<BTreeSet<String>, RustFrontendError> {
        if !starting_roots.is_subset(&self.roots) {
            return Err(RustFrontendError::Coverage("unknown public root".into()));
        }
        let mut seen = starting_roots.clone();
        let mut pending: Vec<String> = starting_roots.iter().cloned().collect();
        while let Some(node) = pending.pop() {
            if let Some(neighbors) = self.edges.get(&node) {
                for next in neighbors {
                    if seen.insert(next.clone()) {
                        pending.push(next.clone());
                    }
                }
            }
        }
        Ok(seen)
    }
}

/// Compute per-unit counts, roots, reachable nodes/boundaries, and total edge count
/// for a `ProfileCoverage`, rejecting any attempt to assert a proof outcome.
pub fn summarize_profile(
    profile: &ProfileCoverage,
) -> Result<ProfileCoverageSummary, RustFrontendError> {
    let graph = DependencyGraph::from_profile(profile)?;
    let reached = graph.closure(&graph.roots)?;

    let mut counts: BTreeMap<String, UnitCoverageCounts> = profile
        .invocations
        .keys()
        .map(|u| (u.clone(), UnitCoverageCounts::default()))
        .collect();

    for (key, row) in &profile.definitions {
        let tally = counts.get_mut(&row.unit).ok_or_else(|| {
            RustFrontendError::Coverage(format!(
                "definition `{key}` references unknown unit `{}`",
                row.unit
            ))
        })?;
        tally.definitions += 1;
        if matches!(row.kind.as_str(), "Fn" | "AssocFn") && row.stage != "declaration" {
            tally.function_bodies += 1;
        }
        if !row.expansion.is_empty() {
            tally.expanded += 1;
        }
        if graph.roots.contains(key) {
            tally.public += 1;
        }
        if reached.contains(key) {
            tally.reachable += 1;
        }
        if row.annotation.is_some() {
            tally.ready += 1;
        }
        let expected_outcome = if row.lowering_error.is_some() {
            "unsupported"
        } else {
            "unproved"
        };
        if row.outcome != expected_outcome {
            return Err(RustFrontendError::Coverage(format!(
                "an inventory cannot assert a proof outcome (got {:?}, expected {expected_outcome:?})",
                row.outcome
            )));
        }
        if expected_outcome == "unsupported" {
            tally.unsupported += 1;
        } else {
            tally.unproved += 1;
        }
    }

    for inst in profile.instances.values() {
        let tally = counts.get_mut(&inst.unit).ok_or_else(|| {
            RustFrontendError::Coverage(format!(
                "instance `{}` references unknown unit `{}`",
                inst.symbol, inst.unit
            ))
        })?;
        tally.instances += 1;
        if inst.kind == "drop-glue" {
            tally.drop_glue += 1;
        }
    }

    let reachable_boundaries: usize = reached
        .iter()
        .map(|k| graph.boundaries.get(k).map(BTreeSet::len).unwrap_or(0))
        .sum();
    let edges: usize = graph.edges.values().map(BTreeSet::len).sum();

    Ok(ProfileCoverageSummary {
        counts,
        roots: graph.roots.into_iter().collect(),
        reachable_nodes: reached.len(),
        reachable_boundaries,
        edges,
    })
}

#[derive(Serialize)]
struct CoverageReportFpPayload<'a> {
    kind: &'a str,
    schema_version: u32,
    source_revision: &'a Option<String>,
    source_dirty: &'a Option<bool>,
    cargo_inputs: &'a BTreeMap<String, String>,
    compiler: &'a str,
    frontend: &'a FrontendIdentity,
    packages: &'a BTreeMap<String, CoveragePackageTarget>,
    profiles: &'a [ProfileCoverage],
    whole_driver: ProofStatus,
}

impl WorkspaceCoverageReport {
    pub fn compute_fingerprint(&self) -> Result<String, RustFrontendError> {
        Ok(canonical_json_sha256(&CoverageReportFpPayload {
            kind: &self.kind,
            schema_version: self.schema_version,
            source_revision: &self.source_revision,
            source_dirty: &self.source_dirty,
            cargo_inputs: &self.cargo_inputs,
            compiler: &self.compiler,
            frontend: &self.frontend,
            packages: &self.packages,
            profiles: &self.profiles,
            whole_driver: self.whole_driver,
        })?)
    }

    pub fn seal(mut self) -> Result<Self, RustFrontendError> {
        self.fingerprint = self.compute_fingerprint()?;
        validate_coverage_structure(&self)?;
        Ok(self)
    }
}

fn validate_coverage_header(report: &WorkspaceCoverageReport) -> Result<(), RustFrontendError> {
    if report.kind != COVERAGE_KIND || report.schema_version != COVERAGE_SCHEMA_VERSION {
        return Err(RustFrontendError::Coverage(
            "expected Rust workspace coverage report (schema v1)".into(),
        ));
    }
    if report.whole_driver != ProofStatus::Unproved {
        return Err(RustFrontendError::Coverage(
            "a coverage inventory cannot establish whole-driver success".into(),
        ));
    }
    let profile_ids: Vec<&str> = report.profiles.iter().map(|p| p.id.as_str()).collect();
    if profile_ids != ["dev", "release"] {
        return Err(RustFrontendError::Coverage(format!(
            "missing coverage build: expected [\"dev\", \"release\"], got {profile_ids:?}"
        )));
    }

    Ok(())
}

// Fresh extraction installs this summary. Caller-supplied reports must match it.
fn checked_profile_summary(
    profile: &ProfileCoverage,
    packages: &BTreeMap<String, CoveragePackageTarget>,
) -> Result<ProfileCoverageSummary, RustFrontendError> {
    let mut inv_counts: BTreeMap<(&str, Vec<&str>), usize> = BTreeMap::new();
    let mut inv_crates: BTreeSet<&str> = BTreeSet::new();
    for inv in profile.invocations.values() {
        let mut feats: Vec<&str> = inv.features.iter().map(String::as_str).collect();
        feats.sort();
        inv_crates.insert(inv.crate_name.as_str());
        *inv_counts
            .entry((inv.crate_name.as_str(), feats))
            .or_insert(0) += 1;
    }

    let mut art_counts: BTreeMap<(&str, Vec<&str>), usize> = BTreeMap::new();
    for art in profile.artifacts.iter().filter(|a| a.selected) {
        let mut feats: Vec<&str> = art.features.iter().map(String::as_str).collect();
        feats.sort();
        *art_counts
            .entry((art.crate_name.as_str(), feats))
            .or_insert(0) += 1;
    }

    let expected_crates = packages.keys().map(String::as_str);
    if inv_counts.is_empty()
        || inv_counts != art_counts
        || inv_crates.into_iter().ne(expected_crates)
    {
        return Err(RustFrontendError::Coverage(format!(
            "missing or mismatched compiler invocation in profile `{}`",
            profile.id
        )));
    }

    if let Some(ref graph) = profile.unit_graph {
        check_artifacts(graph, &profile.artifacts)?;
    }

    summarize_profile(profile)
}

fn validate_coverage_structure(report: &WorkspaceCoverageReport) -> Result<(), RustFrontendError> {
    validate_coverage_header(report)?;
    for profile in &report.profiles {
        let recomputed = checked_profile_summary(profile, &report.packages)?;
        if profile.counts != recomputed.counts
            || profile.roots != recomputed.roots
            || profile.reachable_nodes != recomputed.reachable_nodes
            || profile.reachable_boundaries != recomputed.reachable_boundaries
            || profile.edges != recomputed.edges
        {
            return Err(RustFrontendError::Coverage(format!(
                "inconsistent coverage summary in profile `{}`",
                profile.id
            )));
        }
    }
    Ok(())
}

/// Fail-closed validation of a `WorkspaceCoverageReport` (and optional clean rebuild replay).
pub fn validate_coverage(
    report: &WorkspaceCoverageReport,
    replay: Option<&WorkspaceCoverageReport>,
) -> Result<(), RustFrontendError> {
    validate_coverage_structure(report)?;
    let expected_fp = report.compute_fingerprint()?;
    if report.fingerprint != expected_fp {
        return Err(RustFrontendError::Coverage(
            "coverage fingerprint mismatch".into(),
        ));
    }
    if let Some(other) = replay {
        if other != report {
            return Err(RustFrontendError::Coverage(
                "coverage differs from the clean compiler replay".into(),
            ));
        }
    }
    Ok(())
}

// ============================================================================
// Live Locked Dev+Release Workspace Coverage Orchestrator
// ============================================================================

/// Configuration for running a locked dev+release workspace coverage inventory.
#[derive(Debug, Clone)]
pub struct WorkspaceCoverageConfig {
    pub manifest_path: PathBuf,
    pub verifier_root: PathBuf,
    pub packages: Vec<String>,
    pub features: Vec<String>,
    pub no_default_features: bool,
    pub toolchain: String,
    pub driver_binary: Option<PathBuf>,
    pub verify_unit_graph: bool,
    /// Cargo profile to its validated CARGO_ENCODED_RUSTFLAGS value.
    profile_flags: BTreeMap<String, Option<String>>,
}

impl WorkspaceCoverageConfig {
    pub fn new(
        manifest_path: impl Into<PathBuf>,
        verifier_root: impl Into<PathBuf>,
        packages: Vec<String>,
    ) -> Self {
        Self {
            manifest_path: manifest_path.into(),
            verifier_root: verifier_root.into(),
            packages,
            features: Vec::new(),
            no_default_features: false,
            toolchain: PINNED_NIGHTLY.to_string(),
            driver_binary: None,
            verify_unit_graph: true,
            profile_flags: BTreeMap::new(),
        }
    }

    /// A single inventory build cannot attest two different flag sets.
    pub fn set_profile_flags(
        &mut self,
        profile: &str,
        cfgs: &[String],
        rustflags: &[String],
    ) -> Result<(), RustFrontendError> {
        let flags = crate::driver::encode_cargo_rustflags(cfgs, rustflags)?;
        if !matches!(profile, "dev" | "release") {
            return Err(RustFrontendError::Coverage(format!(
                "unsupported coverage profile {profile}"
            )));
        }
        if self
            .profile_flags
            .get(profile)
            .is_some_and(|previous| previous != &flags)
        {
            return Err(RustFrontendError::Coverage(format!(
                "conflicting compiler flags for Cargo profile {profile}"
            )));
        }
        self.profile_flags.insert(profile.to_owned(), flags);
        Ok(())
    }
}

fn git_state(root: &Path) -> Result<(Option<String>, Option<bool>), RustFrontendError> {
    let safe_arg = format!("safe.directory={}", root.display());
    let rev = Command::new("git")
        .args(["-c", &safe_arg, "-C"])
        .arg(root)
        .args(["rev-parse", "HEAD"])
        .output()
        .map_err(|source| RustFrontendError::Io {
            path: PathBuf::from("git"),
            source,
        })?;
    if !rev.status.success() {
        return Ok((None, None));
    }
    let dirty = Command::new("git")
        .args(["-c", &safe_arg, "-C"])
        .arg(root)
        .args(["status", "--porcelain"])
        .output()
        .map_err(|source| RustFrontendError::Io {
            path: PathBuf::from("git"),
            source,
        })?;
    if !dirty.status.success() {
        return Err(RustFrontendError::Coverage(format!(
            "cannot determine source tree status: {}",
            String::from_utf8_lossy(&dirty.stderr).trim()
        )));
    }
    let head = String::from_utf8_lossy(&rev.stdout).trim().to_string();
    let is_dirty = !String::from_utf8_lossy(&dirty.stdout).trim().is_empty();
    Ok((Some(head), Some(is_dirty)))
}

fn lexically_normalize_path(path: &Path) -> PathBuf {
    use std::path::Component;
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn resolve_compiler_source_path(
    raw: &str,
    workspace_root: &Path,
) -> Result<PathBuf, RustFrontendError> {
    let p = Path::new(raw);
    let joined = if p.is_absolute() {
        p.to_path_buf()
    } else {
        workspace_root.join(p)
    };
    let normalized = lexically_normalize_path(&joined);
    if !p.is_absolute() && !normalized.starts_with(workspace_root) {
        return Err(RustFrontendError::Coverage(format!(
            "relative rustc source path `{raw}` escapes workspace root"
        )));
    }
    Ok(normalized)
}

fn collect_compiler_imports(
    args: &[String],
    workspace_root: &Path,
) -> Result<BTreeMap<String, String>, RustFrontendError> {
    let mut artifacts = BTreeMap::new();
    for (i, arg) in args.iter().enumerate() {
        let binding = if let Some(b) = arg.strip_prefix("--extern=") {
            b
        } else if i > 0 && args[i - 1] == "--extern" {
            arg.as_str()
        } else {
            continue;
        };
        if let Some((name, path_str)) = binding.split_once('=') {
            let p = Path::new(path_str);
            let resolved = if p.is_absolute() {
                p.to_path_buf()
            } else {
                workspace_root.join(p)
            };
            if !resolved.is_file() {
                return Err(RustFrontendError::Coverage(format!(
                    "missing compiler-selected dependency `{name}` at `{}`",
                    resolved.display()
                )));
            }
            artifacts.insert(format!("extern:{i}:{name}"), sha256_file(&resolved)?);
        }
    }
    Ok(artifacts)
}

/// Run clean locked `dev` and `release` Cargo builds with `CPP_CONTRACTS_RUST_COVERAGE=1`
/// and assemble a sealed, validated `WorkspaceCoverageReport`.
pub fn inventory_workspace_coverage(
    config: &WorkspaceCoverageConfig,
) -> Result<WorkspaceCoverageReport, RustFrontendError> {
    let _ = open_regular_no_symlink(&config.manifest_path)?;
    let manifest = fs::canonicalize(&config.manifest_path).map_err(|source| {
        RustFrontendError::Io {
            path: config.manifest_path.clone(),
            source,
        }
    })?;

    let (driver, tc_info) = match config.driver_binary {
        Some(ref bin) => {
            let tc = verify_toolchain(&config.toolchain)?;
            let pinned = PinnedDriver::locate_and_pin(bin, None)?;
            (pinned, tc)
        }
        None => {
            let driver_manifest = config.verifier_root.join("rust/driver/Cargo.toml");
            ensure_driver_built(&config.toolchain, &driver_manifest, None)?
        }
    };
    let mut base_env = verify_driver_toolchain_match(&driver, &tc_info)?;
    base_env.insert(
        "RUSTC_WRAPPER".to_string(),
        driver.path.to_string_lossy().to_string(),
    );

    let meta_out = Command::new("cargo")
        .args([
            &format!("+{}", config.toolchain),
            "metadata",
            "--no-deps",
            "--format-version",
            "1",
            "--manifest-path",
        ])
        .arg(&manifest)
        .output()
        .map_err(|source| RustFrontendError::Io {
            path: PathBuf::from("cargo"),
            source,
        })?;
    if !meta_out.status.success() {
        return Err(RustFrontendError::Coverage(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&meta_out.stderr).trim()
        )));
    }
    let meta: Value = serde_json::from_slice(&meta_out.stdout)?;
    let root = PathBuf::from(
        meta.get("workspace_root")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                RustFrontendError::Coverage("cargo metadata missing `workspace_root`".into())
            })?,
    );

    let wanted: BTreeSet<&str> = config.packages.iter().map(String::as_str).collect();
    let mut targets: BTreeMap<String, CoveragePackageTarget> = BTreeMap::new();
    let mut manifest_to_crate: BTreeMap<String, String> = BTreeMap::new();
    let meta_pkgs = meta
        .get("packages")
        .and_then(Value::as_array)
        .ok_or_else(|| RustFrontendError::Coverage("cargo metadata missing `packages`".into()))?;
    for pkg in meta_pkgs {
        let pkg_name = pkg.get("name").and_then(Value::as_str).unwrap_or("");
        if !wanted.contains(pkg_name) {
            continue;
        }
        let pkg_version = pkg.get("version").and_then(Value::as_str).unwrap_or("");
        let pkg_manifest = pkg.get("manifest_path").and_then(Value::as_str).unwrap_or("");
        let mut feature_map = BTreeMap::new();
        if let Some(fobj) = pkg.get("features").and_then(Value::as_object) {
            for (k, v) in fobj {
                let list = v
                    .as_array()
                    .map(|a| {
                        a.iter()
                            .filter_map(Value::as_str)
                            .map(ToString::to_string)
                            .collect()
                    })
                    .unwrap_or_default();
                feature_map.insert(k.clone(), list);
            }
        }
        if let Some(tarr) = pkg.get("targets").and_then(Value::as_array) {
            for t in tarr {
                let kinds: Vec<String> = t
                    .get("kind")
                    .and_then(Value::as_array)
                    .map(|a| {
                        a.iter()
                            .filter_map(Value::as_str)
                            .map(ToString::to_string)
                            .collect()
                    })
                    .unwrap_or_default();
                if !kinds
                    .iter()
                    .any(|k| matches!(k.as_str(), "lib" | "rlib" | "proc-macro"))
                {
                    continue;
                }
                let crate_name = t
                    .get("name")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .replace('-', "_");
                if targets.contains_key(&crate_name) {
                    return Err(RustFrontendError::Coverage(format!(
                        "ambiguous Cargo library `{crate_name}`"
                    )));
                }
                manifest_to_crate.insert(pkg_manifest.to_string(), crate_name.clone());
                targets.insert(
                    crate_name,
                    CoveragePackageTarget {
                        package: pkg_name.to_string(),
                        version: pkg_version.to_string(),
                        kind: kinds,
                        feature_map: feature_map.clone(),
                        manifest: pkg_manifest.to_string(),
                    },
                );
            }
        }
    }
    let selected_pkg_names: BTreeSet<&str> =
        targets.values().map(|t| t.package.as_str()).collect();
    if wanted.is_empty() || targets.len() != wanted.len() || selected_pkg_names != wanted {
        return Err(RustFrontendError::Coverage(
            "select each workspace library or proc macro exactly once".into(),
        ));
    }

    let (revision, dirty) = git_state(&root)?;
    let mut input_paths: BTreeSet<PathBuf> = BTreeSet::new();
    input_paths.insert(root.join("Cargo.toml"));
    input_paths.insert(root.join("Cargo.lock"));
    for t in targets.values() {
        input_paths.insert(PathBuf::from(&t.manifest));
    }
    let mut cargo_inputs = BTreeMap::new();
    for f in &input_paths {
        let rel = f
            .strip_prefix(&root)
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .unwrap_or_else(|_| f.to_string_lossy().into_owned());
        cargo_inputs.insert(rel, sha256_file(f)?);
    }

    let frontend = native_frontend_identity(&config.verifier_root, Some(&driver.path))?;
    let build_dir = root.join("build");
    let build_dir_existed = build_dir.exists();
    if let Ok(meta) = fs::symlink_metadata(&build_dir) {
        if meta.file_type().is_symlink() {
            return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
                path: build_dir,
            }));
        }
    }
    reject_symlink_ancestors(&build_dir, None)?;
    let work_base = build_dir.join(format!(".coverage-{}", canonical_json_sha256(&targets)?));

    let pkg_list: Vec<String> = targets.values().map(|t| t.package.clone()).collect();
    let crate_csv: String = targets.keys().cloned().collect::<Vec<_>>().join(",");
    let features: Vec<String> = config
        .features
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let mut profiles = Vec::with_capacity(2);
    for profile_name in ["dev", "release"] {
        if work_base.exists() {
            fs::remove_dir_all(&work_base).map_err(|source| RustFrontendError::Io {
                path: work_base.clone(),
                source,
            })?;
        }
        fs::create_dir_all(&work_base).map_err(|source| RustFrontendError::Io {
            path: work_base.clone(),
            source,
        })?;
        let mut profile_env = base_env.clone();
        if let Some(Some(flags)) = config.profile_flags.get(profile_name) {
            profile_env.insert("CARGO_ENCODED_RUSTFLAGS".into(), flags.clone());
        }
        let profile_res = run_single_coverage_profile(
            &root,
            &manifest,
            &work_base,
            &targets,
            &manifest_to_crate,
            &pkg_list,
            &crate_csv,
            profile_name,
            &features,
            !config.no_default_features,
            &config.toolchain,
            &profile_env,
            &tc_info.sysroot,
            config.verify_unit_graph,
        );
        let _ = fs::remove_dir_all(&work_base);
        if !build_dir_existed {
            let _ = fs::remove_dir(&build_dir);
        }
        profiles.push(profile_res?);
    }

    // Verify workspace Cargo inputs did not mutate during extraction.
    let (rev_after, dirty_after) = git_state(&root)?;
    if (revision.as_ref(), dirty) != (rev_after.as_ref(), dirty_after) {
        return Err(RustFrontendError::Coverage(
            "git state changed during coverage extraction".into(),
        ));
    }
    for (rel, digest) in &cargo_inputs {
        if sha256_file(&root.join(rel))? != *digest {
            return Err(RustFrontendError::Coverage(format!(
                "Cargo input `{rel}` changed during coverage extraction"
            )));
        }
    }

    // Relativize package manifests for deterministic reports.
    for target in targets.values_mut() {
        if let Ok(rel) = Path::new(&target.manifest).strip_prefix(&root) {
            target.manifest = rel.to_string_lossy().replace('\\', "/");
        }
    }

    let mut report = WorkspaceCoverageReport {
        kind: COVERAGE_KIND.to_string(),
        schema_version: COVERAGE_SCHEMA_VERSION,
        source_revision: revision,
        source_dirty: dirty,
        cargo_inputs,
        compiler: tc_info.raw_version,
        frontend,
        packages: targets,
        profiles,
        whole_driver: ProofStatus::Unproved,
        fingerprint: String::new(),
    };
    // Each profile was checked and summarized in run_single_coverage_profile
    // and moved here unchanged. Only the report-level checks and digest remain.
    validate_coverage_header(&report)?;
    report.fingerprint = report.compute_fingerprint()?;
    Ok(report)
}

/// Prefer the full body span for functions. The graph also inventories
/// declarations and compiler-generated nodes with only a definition span.
pub fn coverage_source_file(definition: &Value) -> Result<String, RustFrontendError> {
    let source = match definition.get("scalar").filter(|s| !s.is_null()) {
        Some(scalar) => &scalar["source"],
        None => &definition["source"],
    };
    source["begin"]["file"]
        .as_str()
        .filter(|s| !s.trim().is_empty())
        .map(str::to_owned)
        .ok_or_else(|| RustFrontendError::Coverage("missing definition source file".into()))
}

fn coverage_annotation(definition: &Value) -> Result<Option<String>, RustFrontendError> {
    let Some(scalar) = definition.get("scalar").filter(|s| !s.is_null()) else {
        return Ok(None);
    };
    let docs: Vec<String> = serde_json::from_value(scalar["contract_docs"].clone())?;
    let metadata = crate::driver::metadata(&docs)?;
    Ok(metadata.as_ref().map(canonical_json_sha256).transpose()?)
}

#[allow(clippy::too_many_arguments)]
fn run_single_coverage_profile(
    root: &Path,
    manifest: &Path,
    work_dir: &Path,
    targets: &BTreeMap<String, CoveragePackageTarget>,
    manifest_to_crate: &BTreeMap<String, String>,
    pkg_list: &[String],
    crate_csv: &str,
    profile: &str,
    features: &[String],
    defaults: bool,
    toolchain: &str,
    base_env: &BTreeMap<String, String>,
    sysroot: &Path,
    verify_unit_graph: bool,
) -> Result<ProfileCoverage, RustFrontendError> {
    let target_dir = work_dir.join("target");
    let command = library_command(
        manifest,
        &target_dir,
        pkg_list,
        profile,
        features,
        defaults,
        Some(toolchain),
    )?;
    let nonce = generate_random_nonce()?;

    let mut run_env = base_env.clone();
    run_env.insert("CARGO_INCREMENTAL".to_string(), "0".to_string());
    run_env.insert("CPP_CONTRACTS_RUST_COVERAGE".to_string(), "1".to_string());
    run_env.insert(
        "CPP_CONTRACTS_RUST_TARGET_CRATE".to_string(),
        crate_csv.to_string(),
    );
    run_env.insert(
        "CPP_CONTRACTS_RUST_EXTRACT_OUT".to_string(),
        work_dir.to_string_lossy().to_string(),
    );
    run_env.insert("CPP_CONTRACTS_RUST_EXTRACT_NONCE".to_string(), nonce.clone());

    let unit_graph = if verify_unit_graph {
        Some(resolve_units(&command, root, &run_env)?)
    } else {
        None
    };

    let mut cmd = Command::new(&command[0]);
    cmd.current_dir(root).args(&command[1..]);
    for (k, v) in &run_env {
        cmd.env(k, v);
    }
    let output = cmd.output().map_err(|source| RustFrontendError::Io {
        path: PathBuf::from(&command[0]),
        source,
    })?;
    if !output.status.success() {
        return Err(RustFrontendError::Coverage(format!(
            "{profile} coverage build failed:\n{}",
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut artifacts = Vec::new();
    let mut selected_features: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
    let mut rlib_by_crate: BTreeMap<String, Vec<(Vec<String>, String)>> = BTreeMap::new();

    for line in stdout.lines() {
        let Ok(event) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        if event.get("reason").and_then(Value::as_str) != Some("compiler-artifact") {
            continue;
        }
        let mpath = event
            .get("manifest_path")
            .and_then(Value::as_str)
            .unwrap_or("");
        let crate_opt = manifest_to_crate.get(mpath);
        let kind: Vec<String> = event
            .pointer("/target/kind")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(ToString::to_string)
                    .collect()
            })
            .unwrap_or_default();
        let target_name = event
            .pointer("/target/name")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let mut ev_features: Vec<String> = event
            .get("features")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(ToString::to_string)
                    .collect()
            })
            .unwrap_or_default();
        ev_features.sort();
        let is_selected = crate_opt.is_some_and(|c| targets[c].kind == kind);
        let ev_profile: CargoUnitProfile = serde_json::from_value(event["profile"].clone())?;
        let pkg_id = normalize_package_id(
            event.get("package_id").and_then(Value::as_str).unwrap_or(""),
            root,
        );
        artifacts.push(CargoArtifactRecord {
            selected: is_selected,
            package_id: pkg_id,
            crate_name: target_name.clone(),
            kind: kind.clone(),
            features: ev_features.clone(),
            profile: ev_profile,
        });

        let filenames: Vec<String> = event
            .get("filenames")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(ToString::to_string)
                    .collect()
            })
            .unwrap_or_default();
        for fname in &filenames {
            if fname.ends_with(".rlib") {
                rlib_by_crate
                    .entry(target_name.replace('-', "_"))
                    .or_default()
                    .push((filenames.clone(), fname.clone()));
            }
        }

        if let Some(crate_name) = crate_opt {
            if targets[crate_name].kind == kind {
                let fresh = event.get("fresh").and_then(Value::as_bool).unwrap_or(false);
                if fresh || target_name.replace('-', "_") != *crate_name {
                    return Err(RustFrontendError::Coverage(format!(
                        "expected a fresh compiler invocation for `{crate_name}`"
                    )));
                }
                selected_features
                    .entry(crate_name.clone())
                    .or_default()
                    .push(ev_features);
            }
        }
    }

    if selected_features.keys().cloned().collect::<BTreeSet<_>>()
        != targets.keys().cloned().collect::<BTreeSet<_>>()
    {
        return Err(RustFrontendError::Coverage(
            "missing selected Cargo artifact".into(),
        ));
    }

    let receipts = read_coverage_directory(work_dir, &nonce)?;
    let target_str = target_dir.to_string_lossy().to_string();
    let root_str = root.to_string_lossy().to_string();
    let sysroot_str = sysroot.to_string_lossy().to_string();
    let cargo_home = std::env::var("CARGO_HOME")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            std::env::var("HOME")
                .ok()
                .map(|h| format!("{}/.cargo", h.trim_end_matches('/')))
        })
        .unwrap_or_default();
    let mut prefixes: Vec<(&str, &str)> = vec![
        (target_str.as_str(), "<target>"),
        (root_str.as_str(), "<workspace>"),
        (sysroot_str.as_str(), "<sysroot>"),
    ];
    if !cargo_home.is_empty() {
        prefixes.push((cargo_home.as_str(), "<cargo-home>"));
    }

    let mut invocations = BTreeMap::new();
    let mut definitions = BTreeMap::new();
    let mut instances = BTreeMap::new();
    let mut reexports = Vec::new();
    let mut declarations = BTreeMap::new();
    let mut unsafe_impls = Vec::new();

    for receipt in receipts {
        let raw = &receipt.payload;
        let crate_name = &receipt.crate_name;
        let mut raw_feats: Vec<String> = raw
            .get("features")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(ToString::to_string)
                    .collect()
            })
            .unwrap_or_default();
        raw_feats.sort();

        let matched_idx = selected_features
            .get(crate_name)
            .and_then(|list| list.iter().position(|f| f == &raw_feats))
            .ok_or_else(|| {
                RustFrontendError::Coverage(format!(
                    "mismatched compiler invocation for `{crate_name}`"
                ))
            })?;
        selected_features
            .get_mut(crate_name)
            .unwrap()
            .remove(matched_idx);

        let unit = receipt.unit_key.clone();
        let raw_args: Vec<String> = raw
            .get("rustc_args")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(ToString::to_string)
                    .collect()
            })
            .unwrap_or_default();
        let imports = collect_compiler_imports(&raw_args, root)?;
        let normalized_args: Vec<String> = raw_args
            .iter()
            .map(|v| {
                if v.starts_with('/') {
                    normalize_path(v, &prefixes)
                } else if let Some((k, p)) = v.split_once('=') {
                    format!("{k}={}", normalize_path(p, &prefixes))
                } else {
                    v.clone()
                }
            })
            .collect();

        let mut inputs = BTreeMap::new();
        if let Some(sfs) = raw.get("source_files").and_then(Value::as_array) {
            for sf in sfs.iter().filter_map(Value::as_str) {
                let full = resolve_compiler_source_path(sf, root)?;
                if !full.is_file() {
                    return Err(RustFrontendError::Coverage(format!(
                        "missing rustc source input `{}`",
                        full.display()
                    )));
                }
                let hash_path = if fs::symlink_metadata(&full)
                    .map(|m| m.file_type().is_symlink())
                    .unwrap_or(false)
                {
                    let canonical = fs::canonicalize(&full).map_err(|source| {
                        RustFrontendError::Io {
                            path: full.clone(),
                            source,
                        }
                    })?;
                    if !canonical.starts_with(root) {
                        return Err(RustFrontendError::Coverage(format!(
                            "rustc source symlink `{}` escapes workspace root",
                            full.display()
                        )));
                    }
                    canonical
                } else {
                    full.clone()
                };
                let norm = normalize_path(&full.to_string_lossy(), &prefixes);
                inputs.insert(norm, sha256_file(&hash_path)?);
            }
        }

        // Bind workspace `.rlib` archive digest when a single `.rlib` matches this crate.
        let rlib_archive_sha256 = rlib_by_crate
            .get(crate_name)
            .and_then(|entries| {
                if entries.len() == 1 {
                    Some(entries[0].1.as_str())
                } else {
                    None
                }
            })
            .map(|rlib_path| {
                let bytes = contracts_schema::read_regular_bytes(Path::new(rlib_path))?;
                workspace_archive_digest(&bytes)
            })
            .transpose()?;

        let graph = &raw["coverage"];
        invocations.insert(
            unit.clone(),
            CoverageInvocation {
                crate_hash: graph
                    .get("crate_hash")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string(),
                crate_name: crate_name.clone(),
                target_triple: raw
                    .get("target_triple")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string(),
                pointer_width: raw
                    .get("pointer_width")
                    .and_then(Value::as_u64)
                    .unwrap_or(64) as u16,
                opt_level: raw
                    .get("opt_level")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string(),
                debug_assertions: raw
                    .get("debug_assertions")
                    .and_then(Value::as_bool)
                    .unwrap_or(false),
                overflow_checks: raw
                    .get("overflow_checks")
                    .and_then(Value::as_bool)
                    .unwrap_or(false),
                panic: raw
                    .get("panic")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string(),
                features: raw_feats,
                mir_stage: raw
                    .get("mir_stage")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string(),
                rustc_args: normalized_args,
                inputs,
                imports,
                rlib_archive_sha256: rlib_archive_sha256.clone(),
            },
        );

        if let Some(uimpls) = graph.get("unsafe_impls").and_then(Value::as_array) {
            for row in uimpls {
                let mut item = row.clone();
                if let Some(obj) = item.as_object_mut() {
                    obj.insert("unit".to_string(), Value::String(unit.clone()));
                }
                unsafe_impls.push(item);
            }
        }

        if let Some(rexps) = graph.get("reexports").and_then(Value::as_array) {
            for exp in rexps {
                reexports.push(CoverageReexport {
                    unit: unit.clone(),
                    module: exp
                        .get("module")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string(),
                    alias: exp
                        .get("alias")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string(),
                    target: exp
                        .get("target")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string(),
                    name: exp
                        .get("name")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string(),
                    kind: exp
                        .get("kind")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string(),
                });
            }
        }

        if let Some(decls) = graph.get("declarations").and_then(Value::as_object) {
            for (k, v) in decls {
                if declarations.contains_key(k) {
                    return Err(RustFrontendError::Coverage(format!(
                        "duplicate declaration `{k}`"
                    )));
                }
                let mut item = v.clone();
                if let Some(obj) = item.as_object_mut() {
                    obj.insert("unit".to_string(), Value::String(unit.clone()));
                }
                declarations.insert(k.clone(), item);
            }
        }

        if let Some(defs) = graph.get("definitions").and_then(Value::as_array) {
            for d in defs {
                let id = d
                    .get("id")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        RustFrontendError::Coverage("coverage definition missing `id`".into())
                    })?
                    .to_string();
                if definitions.contains_key(&id) {
                    return Err(RustFrontendError::Coverage(format!(
                        "duplicate definition `{id}`"
                    )));
                }
                let lowering_error = d
                    .get("lowering_error")
                    .and_then(Value::as_str)
                    .map(ToString::to_string);
                let outcome = if lowering_error.is_some() {
                    "unsupported"
                } else {
                    "unproved"
                }
                .to_string();
                let uses: Vec<CoverageUseEdge> = d
                    .get("uses")
                    .and_then(Value::as_array)
                    .map(|arr| {
                        arr.iter()
                            .map(|e| CoverageUseEdge {
                                kind: e
                                    .get("kind")
                                    .and_then(Value::as_str)
                                    .unwrap_or("")
                                    .to_string(),
                                target: e
                                    .get("target")
                                    .and_then(Value::as_str)
                                    .map(ToString::to_string),
                                detail: e
                                    .get("detail")
                                    .and_then(Value::as_str)
                                    .unwrap_or("")
                                    .to_string(),
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                let expansion: Vec<CoverageExpansion> = d
                    .get("expansion")
                    .and_then(Value::as_array)
                    .map(|arr| {
                        arr.iter()
                            .filter_map(|e| {
                                Some(CoverageExpansion {
                                    macro_id: e.get("macro")?.as_str()?.to_string(),
                                    kind: e.get("kind")?.as_str()?.to_string(),
                                })
                            })
                            .collect()
                    })
                    .unwrap_or_default();

                definitions.insert(
                    id,
                    CoverageDefinition {
                        source_file: coverage_source_file(d)?,
                        unit: unit.clone(),
                        name: d
                            .get("name")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string(),
                        kind: d
                            .get("kind")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string(),
                        stage: d
                            .get("stage")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string(),
                        visibility: d
                            .get("visibility")
                            .and_then(Value::as_str)
                            .map(ToString::to_string),
                        implements: d
                            .get("implements")
                            .and_then(Value::as_str)
                            .map(ToString::to_string),
                        expansion,
                        uses,
                        lowering_error,
                        annotation: coverage_annotation(d)?,
                        outcome,
                        rlib_artifact_sha256: rlib_archive_sha256.clone(),
                        boundaries: d.get("boundaries").cloned(),
                    },
                );
            }
        }

        if let Some(insts) = graph.get("instances").and_then(Value::as_object) {
            for (symbol, row) in insts {
                let key = format!("{unit}:{}", canonical_json_sha256(symbol)?);
                let mut uses: Vec<String> = row
                    .get("uses")
                    .and_then(Value::as_array)
                    .map(|arr| {
                        arr.iter()
                            .filter_map(Value::as_str)
                            .map(|s| Ok(format!("{unit}:{}", canonical_json_sha256(s)?)))
                            .collect::<Result<Vec<_>, RustFrontendError>>()
                    })
                    .transpose()?
                    .unwrap_or_default();
                uses.sort();
                instances.insert(
                    key,
                    CoverageInstance {
                        unit: unit.clone(),
                        symbol: symbol.clone(),
                        definition: row
                            .get("definition")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string(),
                        name: row
                            .get("name")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string(),
                        kind: row
                            .get("kind")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string(),
                        args: row
                            .get("args")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string(),
                        uses,
                        rlib_artifact_sha256: rlib_archive_sha256.clone(),
                    },
                );
            }
        }
    }

    if selected_features.values().any(|rem| !rem.is_empty()) {
        return Err(RustFrontendError::Coverage(
            "missing compiler invocation".into(),
        ));
    }

    let manifest_rel = manifest
        .strip_prefix(root)
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .unwrap_or_else(|_| manifest.to_string_lossy().into_owned());
    let sanitized_cmd: Vec<String> = command
        .into_iter()
        .map(|x| {
            if x == target_str {
                "<target>".to_string()
            } else if x == manifest.to_string_lossy() {
                manifest_rel.clone()
            } else {
                x
            }
        })
        .collect();

    artifacts.sort_by_cached_key(|a| canonical_json_sha256(a).unwrap_or_default());
    unsafe_impls.sort_by_cached_key(|u| canonical_json_sha256(u).unwrap_or_default());
    reexports.sort_by_cached_key(|r| canonical_json_sha256(r).unwrap_or_default());

    let mut profile_cov = ProfileCoverage {
        id: profile.to_string(),
        status: "inventoried".to_string(),
        command: sanitized_cmd,
        invocations,
        artifacts,
        definitions,
        instances,
        reexports,
        declarations,
        unsafe_impls,
        unit_graph,
        counts: BTreeMap::new(),
        roots: Vec::new(),
        reachable_nodes: 0,
        reachable_boundaries: 0,
        edges: 0,
    };
    let summary = checked_profile_summary(&profile_cov, targets)?;
    profile_cov.counts = summary.counts;
    profile_cov.roots = summary.roots;
    profile_cov.reachable_nodes = summary.reachable_nodes;
    profile_cov.reachable_boundaries = summary.reachable_boundaries;
    profile_cov.edges = summary.edges;
    Ok(profile_cov)
}
