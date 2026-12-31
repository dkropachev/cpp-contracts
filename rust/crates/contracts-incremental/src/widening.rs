//! Sound cross-header & intra-header conservative dependency widening using
//! `contracts-sidecar::includes` and `contracts-sidecar::parser`.
//!
//! Guarantees enforced fail-closed:
//! 1. **Cross-header widening**: folds EVERY transitively included selected
//!    header's `(source_sha256, sidecar_sha256)` AND ALL repo-contained
//!    non-selected transitive `#include` headers' `(relpath, sha256)` into
//!    `transitive_headers_sha256`, verifies that digest against the pinned
//!    inputs, and folds the verified `transitive_headers_sha256` into
//!    `dependency_fingerprint`.
//! 2. **Per-profile dependency computation**: computes dependencies per active
//!    profile (never overwriting Dev/Release deps with `#229` Debug-stub
//!    variants) and enforces cross-file `(target_id, profile)` disjointness
//!    across all selected sources.
//! 3. **Intra-header widening**: conservatively widens from edited class
//!    methods to same-header callers, free-function combinators (e.g.
//!    `with_gate`), lambdas, nested classes, and derived classes.
//! 4. **Zero silent internal axioms**: `used_as_axiom` is ALWAYS `false`.

use contracts_schema::{
    canonical_json_sha256, is_normalized_relpath, read_regular_bytes, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, strict_contained_path,
};
use contracts_sidecar::includes::any_transitive_include_matches;
use contracts_sidecar::{
    parse_sidecar_str, trace_transitive_includes, PinnedHeader, SidecarFile, TargetBlock,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::sync::{Arc, OnceLock};

use crate::error::IncrementalError;

/// Single internal or unresolved dependency edge for a verification target.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DependencyEdge {
    pub target_id: String,
    pub qualified_name: String,
    pub kind: String,
    pub status: String,
    pub used_as_axiom: bool,
}

/// Complete dependency closure and freshness digests for one `(profile_id, target_id)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TargetDependencyClosure {
    pub profile_id: String,
    pub target_id: String,
    pub qualified_name: String,
    pub source_relpath: String,
    pub sidecar_relpath: String,
    pub source_sha256: String,
    pub sidecar_sha256: String,
    pub preamble_sha256: String,
    pub block_sha256: String,
    pub transitive_headers_sha256: String,
    pub dependency_fingerprint: String,
    pub transitive_selected_includes: Arc<[String]>,
    pub transitive_all_headers: Arc<[PinnedHeader]>,
    pub dependencies: Vec<DependencyEdge>,
    pub closure_complete: bool,
}

fn shared_headers<T: Clone>(items: &[T]) -> Arc<[T]> {
    if items.is_empty() {
        Arc::default()
    } else {
        Arc::from(items)
    }
}

/// Per-profile forward/reverse dependency graph and target closures.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileDependencyGraph {
    pub profile_id: String,
    /// Caller `target_id` -> sorted callee `target_id`s.
    pub forward: BTreeMap<String, Vec<String>>,
    /// Callee `target_id` -> sorted caller `target_id`s.
    pub reverse: BTreeMap<String, Vec<String>>,
    /// Per-target closure keyed by `target_id`.
    pub targets: BTreeMap<String, TargetDependencyClosure>,
}

#[derive(Serialize)]
struct SelectedIncludeDigest<'a> {
    path: &'a str,
    sidecar_sha256: &'a str,
    source_sha256: &'a str,
}

#[derive(Serialize)]
struct HeaderDigest<'a> {
    path: &'a str,
    sha256: &'a str,
}

#[derive(Serialize)]
struct TransitiveHeadersPayload<'a> {
    all_headers: Vec<HeaderDigest<'a>>,
    selected: Vec<SelectedIncludeDigest<'a>>,
}

#[derive(Serialize)]
struct DependencyFingerprintPayload<'a> {
    dependencies: &'a [DependencyEdge],
    profile_id: &'a str,
    source_relpath: &'a str,
    transitive_headers_sha256: &'a str,
}

fn compute_transitive_headers_sha256<'a>(
    selected: Vec<SelectedIncludeDigest<'a>>,
    all_headers: &'a [PinnedHeader],
) -> Result<String, IncrementalError> {
    let all_headers = all_headers
        .iter()
        .map(|h| HeaderDigest {
            path: h.relpath.as_str(),
            sha256: h.sha256.as_str(),
        })
        .collect();
    Ok(canonical_json_sha256(&TransitiveHeadersPayload {
        all_headers,
        selected,
    })?)
}

/// Parsed source + sidecar pair with pinned digests and transitive includes.
#[derive(Debug, Clone)]
pub struct ParsedSourceUnit {
    pub source_relpath: String,
    pub sidecar_relpath: String,
    pub source_sha256: String,
    pub sidecar_sha256: String,
    pub source_size_bytes: u64,
    pub sidecar_size_bytes: u64,
    pub source_text: String,
    pub sidecar: SidecarFile,
    pub transitive_selected_includes: Vec<String>,
    pub transitive_all_headers: Vec<PinnedHeader>,
    pub transitive_headers_sha256: String,
}

fn dot_method_call_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\b[A-Za-z_][A-Za-z0-9_]*(?:\.|->)([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^()>;]*>)?\s*\(")
            .unwrap()
    })
}

fn ident_call_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^()>;{}\n]*>)?\s*\(").unwrap()
    })
}

fn class_inherit_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\b(?:class|struct)\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^{;]+)\{").unwrap()
    })
}

fn ident_word_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"[A-Za-z_][A-Za-z0-9_]*").unwrap())
}

fn method_short_name(qualified_name: &str) -> &str {
    let stem = qualified_name.split('(').next().unwrap_or("").trim();
    match stem.rsplit_once("::") {
        Some((_, short)) => short,
        None => stem,
    }
}

fn owner_class_prefix(qualified_name: &str) -> &str {
    let stem = qualified_name.split('(').next().unwrap_or("").trim();
    match stem.rsplit_once("::") {
        Some((prefix, _)) => prefix,
        None => "",
    }
}

fn is_namespace_only_prefix(prefix: &str) -> bool {
    matches!(
        prefix,
        "" | "seastar" | "seastar::internal" | "seastar::compat" | "seastar::memory"
    )
}

/// Extract brace-balanced C++ function body starting near byte `offset`.
fn extract_cpp_body_slice(src_text: &str, offset: usize) -> &str {
    const MAX_SCAN: usize = 16_384;
    if offset >= src_text.len() || !src_text.is_char_boundary(offset) {
        return "";
    }
    let bytes = src_text.as_bytes();
    let end_limit = (offset + MAX_SCAN).min(bytes.len());
    let mut i = offset;
    let mut depth = 0usize;
    let mut started = false;
    let mut start_idx = offset;

    while i < end_limit {
        let ch = bytes[i];
        let nxt = if i + 1 < end_limit { bytes[i + 1] } else { 0 };

        // Line comment
        if ch == b'/' && nxt == b'/' {
            i += 2;
            while i < end_limit && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment
        if ch == b'/' && nxt == b'*' {
            i += 2;
            while i + 1 < end_limit && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(end_limit);
            continue;
        }
        // C++14 numeric digit separator (e.g. `1'000'000`, `0xFF'FF`), excluding `u8'a'`.
        if ch == b'\'' {
            let is_u8_char_prefix = i >= 2
                && bytes[i - 2] == b'u'
                && bytes[i - 1] == b'8'
                && (i == 2 || !(bytes[i - 3].is_ascii_alphanumeric() || bytes[i - 3] == b'_'));
            if !is_u8_char_prefix
                && i > 0
                && i + 1 < end_limit
                && bytes[i - 1].is_ascii_hexdigit()
                && bytes[i + 1].is_ascii_hexdigit()
            {
                i += 1;
                continue;
            }
        }
        // String or char literal
        if ch == b'"' || ch == b'\'' {
            let quote = ch;
            i += 1;
            while i < end_limit {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(end_limit);
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }

        if !started {
            if ch == b';' {
                let end = i + 1;
                if src_text.is_char_boundary(end) {
                    return &src_text[offset..end];
                }
                return "";
            }
            if ch == b'{' {
                started = true;
                start_idx = i;
                depth = 1;
            }
        } else if ch == b'{' {
            depth += 1;
        } else if ch == b'}' {
            depth -= 1;
            if depth == 0 {
                let end = i + 1;
                if src_text.is_char_boundary(start_idx) && src_text.is_char_boundary(end) {
                    return &src_text[start_idx..end];
                }
                return "";
            }
        }
        i += 1;
    }

    let mut safe_end = end_limit;
    while safe_end > offset && !src_text.is_char_boundary(safe_end) {
        safe_end -= 1;
    }
    &src_text[offset..safe_end]
}

/// Map of unqualified derived class name -> set of unqualified base class names in a header.
type ClassInheritanceMap = BTreeMap<String, BTreeSet<String>>;

/// Map unqualified derived class name -> set of unqualified base class names in a header.
fn extract_class_inheritance(src_text: &str) -> ClassInheritanceMap {
    let mut inherits: ClassInheritanceMap = BTreeMap::new();
    for cap in class_inherit_re().captures_iter(src_text) {
        let cls_name = cap[1].to_string();
        let base_clause = &cap[2];
        let mut bases = BTreeSet::new();
        for part in base_clause.split(',') {
            let tokens: Vec<&str> = ident_word_re()
                .find_iter(part)
                .map(|m| m.as_str())
                .filter(|tok| {
                    !matches!(
                        *tok,
                        "public" | "private" | "protected" | "virtual" | "seastar" | "internal"
                    )
                })
                .collect();
            if let Some(last) = tokens.last() {
                bases.insert((*last).to_string());
            }
        }
        if !bases.is_empty() {
            inherits.entry(cls_name).or_default().extend(bases);
        }
    }
    inherits
}

fn contains_class_reference(searchable: &str, cls_short: &str) -> bool {
    if cls_short.is_empty() {
        return false;
    }
    let snake_suffix = format!("_{}", cls_short.to_ascii_lowercase());
    if searchable.to_ascii_lowercase().contains(&snake_suffix) {
        return true;
    }
    // Whole-word identifier match (non-alphanumeric boundaries)
    let bytes = searchable.as_bytes();
    let needle = cls_short.as_bytes();
    let mut pos = 0usize;
    while let Some(rel) = searchable[pos..].find(cls_short) {
        let start = pos + rel;
        let end = start + needle.len();
        let before_ok = start == 0 || !bytes[start - 1].is_ascii_alphanumeric();
        let after_ok = end == bytes.len() || !bytes[end].is_ascii_alphanumeric();
        if before_ok && after_ok {
            return true;
        }
        pos = start + 1;
    }
    false
}

/// Load and parse all selected source/sidecar pairs, enforce cross-file
/// `(target_id, profile)` disjointness, and trace all repo-contained transitive
/// `#include` headers fail-closed.
pub fn parse_and_pin_selected_sources(
    repo_root: &Path,
    selected_sources: &[String],
    include_dirs: &[String],
) -> Result<BTreeMap<String, ParsedSourceUnit>, IncrementalError> {
    parse_and_pin_selected_sources_with_overlay(repo_root, None, selected_sources, include_dirs)
}

/// Like [`parse_and_pin_selected_sources`], reading `*.contracts.hpp` sidecars from
/// an optional external `--contracts-dir` overlay while reading upstream source files
/// and transitive `#include` headers strictly from read-only `repo_root`.
pub fn parse_and_pin_selected_sources_with_overlay(
    repo_root: &Path,
    contracts_dir: Option<&Path>,
    selected_sources: &[String],
    include_dirs: &[String],
) -> Result<BTreeMap<String, ParsedSourceUnit>, IncrementalError> {
    reject_symlink_ancestors(repo_root, None)?;
    let root_meta = fs::symlink_metadata(repo_root).map_err(|source| IncrementalError::Io {
        path: repo_root.to_path_buf(),
        source,
    })?;
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return Err(IncrementalError::Integrity(format!(
            "repository root `{}` must be a regular non-symlink directory",
            repo_root.display()
        )));
    }
    let sidecar_root = contracts_dir.unwrap_or(repo_root);
    if sidecar_root != repo_root {
        reject_symlink_ancestors(sidecar_root, None)?;
        let sc_meta =
            fs::symlink_metadata(sidecar_root).map_err(|source| IncrementalError::Io {
                path: sidecar_root.to_path_buf(),
                source,
            })?;
        if sc_meta.file_type().is_symlink() || !sc_meta.file_type().is_dir() {
            return Err(IncrementalError::Integrity(format!(
                "contracts overlay directory `{}` must be a regular non-symlink directory",
                sidecar_root.display()
            )));
        }
    }
    if selected_sources.is_empty() {
        return Err(IncrementalError::Validation(
            "selected_sources must contain at least one source path".to_string(),
        ));
    }

    let mut selected_set = BTreeSet::new();
    for rel in selected_sources {
        if !is_normalized_relpath(rel) {
            return Err(IncrementalError::Integrity(format!(
                "source path `{rel}` must be a normalized repository-relative path"
            )));
        }
        if !selected_set.insert(rel.clone()) {
            return Err(IncrementalError::Validation(format!(
                "duplicate source path `{rel}` in selected_sources"
            )));
        }
    }

    // Track cross-file (target_id, profile) ownership:
    // None = unscoped (claims all profiles), Some(set) = profile-scoped (#229).
    let mut seen_profiles_across_files: BTreeMap<String, Option<BTreeSet<String>>> = BTreeMap::new();
    let mut seen_sidecar_by_tid: BTreeMap<String, String> = BTreeMap::new();

    // First pass: parse all selected sources & sidecars and enforce cross-file disjointness.
    struct RawParsed {
        source_relpath: String,
        sidecar_relpath: String,
        source_sha256: String,
        sidecar_sha256: String,
        source_size_bytes: u64,
        sidecar_size_bytes: u64,
        source_text: String,
        sidecar: SidecarFile,
        transitive_all_headers: Vec<PinnedHeader>,
    }

    let mut raw_map: BTreeMap<String, RawParsed> = BTreeMap::new();

    for rel in &selected_set {
        let src_path = strict_contained_path(repo_root, rel)?;
        let src_bytes = read_regular_bytes(&src_path)?;
        let src_sha = sha256_bytes(&src_bytes);
        let src_text = String::from_utf8_lossy(&src_bytes).into_owned();

        let sidecar_rel = format!("{rel}.contracts.hpp");
        let sc_path = strict_contained_path(sidecar_root, &sidecar_rel)?;
        let sc_text = read_regular_to_string(&sc_path)?;
        let sc_bytes_len = sc_text.len() as u64;
        let sc_sha = sha256_bytes(sc_text.as_bytes());
        let sidecar = parse_sidecar_str(&sidecar_rel, &sc_text, Some(rel))?;

        // Enforce cross-file (target_id, profile) disjointness across ALL selected files!
        for tgt in &sidecar.target_blocks {
            let tid = &tgt.bind.id;
            let cur_profiles: Option<BTreeSet<String>> = if tgt.effective_profiles.is_empty() {
                None
            } else {
                Some(tgt.effective_profiles.iter().cloned().collect())
            };

            if let Some(prev_profiles) = seen_profiles_across_files.get_mut(tid) {
                let prev_file = seen_sidecar_by_tid
                    .get(tid)
                    .map(String::as_str)
                    .unwrap_or("<unknown>");
                let overlaps = match (&prev_profiles, &cur_profiles) {
                    (None, _) | (_, None) => true,
                    (Some(p), Some(c)) => !p.is_disjoint(c),
                };
                if overlaps {
                    return Err(IncrementalError::Integrity(format!(
                        "{sidecar_rel}: overlapping duplicate target_id `{tid}` across files (previously bound in `{prev_file}`)"
                    )));
                }
                if let (Some(p), Some(c)) = (prev_profiles.as_mut(), &cur_profiles) {
                    p.extend(c.iter().cloned());
                }
            } else {
                seen_profiles_across_files.insert(tid.clone(), cur_profiles);
                seen_sidecar_by_tid.insert(tid.clone(), sidecar_rel.clone());
            }
        }

        // Trace ALL repo-contained transitive #include headers fail-closed.
        let inc_res = trace_transitive_includes(repo_root, rel, include_dirs)?;

        raw_map.insert(
            rel.clone(),
            RawParsed {
                source_relpath: rel.clone(),
                sidecar_relpath: sidecar_rel,
                source_sha256: src_sha,
                sidecar_sha256: sc_sha,
                source_size_bytes: src_bytes.len() as u64,
                sidecar_size_bytes: sc_bytes_len,
                source_text: src_text,
                sidecar,
                transitive_all_headers: inc_res.headers,
            },
        );
    }

    // Second pass: compute selected transitive includes and combined transitive_headers_sha256
    // folding EVERY transitively included selected header's (source_sha256, sidecar_sha256)
    // AND EVERY repo-contained transitive header's (relpath, sha256).
    let mut out = BTreeMap::new();
    for (rel, raw) in &raw_map {
        let mut selected_incs: Vec<String> = raw
            .transitive_all_headers
            .iter()
            .filter(|h| h.relpath != *rel && selected_set.contains(&h.relpath))
            .map(|h| h.relpath.clone())
            .collect();
        selected_incs.sort();
        selected_incs.dedup();

        let selected_digests: Vec<SelectedIncludeDigest<'_>> = selected_incs
            .iter()
            .map(|inc_rel| {
                let inc_raw = &raw_map[inc_rel];
                SelectedIncludeDigest {
                    path: inc_rel.as_str(),
                    sidecar_sha256: inc_raw.sidecar_sha256.as_str(),
                    source_sha256: inc_raw.source_sha256.as_str(),
                }
            })
            .collect();
        let transitive_headers_sha256 =
            compute_transitive_headers_sha256(selected_digests, &raw.transitive_all_headers)?;

        out.insert(
            rel.clone(),
            ParsedSourceUnit {
                source_relpath: raw.source_relpath.clone(),
                sidecar_relpath: raw.sidecar_relpath.clone(),
                source_sha256: raw.source_sha256.clone(),
                sidecar_sha256: raw.sidecar_sha256.clone(),
                source_size_bytes: raw.source_size_bytes,
                sidecar_size_bytes: raw.sidecar_size_bytes,
                source_text: raw.source_text.clone(),
                sidecar: raw.sidecar.clone(),
                transitive_selected_includes: selected_incs,
                transitive_all_headers: raw.transitive_all_headers.clone(),
                transitive_headers_sha256,
            },
        );
    }

    Ok(out)
}

/// Crate-private builder borrowing one verified immutable pinned-source map
/// and lazily caching per-file class inheritance across profiles within a pass.
pub(crate) struct ProfileDependencyBuilder<'a> {
    pinned_sources: &'a BTreeMap<String, ParsedSourceUnit>,
    inheritance_cache: Vec<Option<ClassInheritanceMap>>,
}

impl<'a> ProfileDependencyBuilder<'a> {
    pub(crate) fn new(
        pinned_sources: &'a BTreeMap<String, ParsedSourceUnit>,
    ) -> Result<Self, IncrementalError> {
        for (rel, unit) in pinned_sources {
            if unit.source_relpath != *rel {
                return Err(IncrementalError::Integrity(format!(
                    "pinned source key `{rel}` does not match unit.source_relpath `{}`",
                    unit.source_relpath
                )));
            }

            let mut prev_header: Option<&str> = None;
            let mut expected_selected_includes: Vec<&str> = Vec::new();
            for h in &unit.transitive_all_headers {
                if let Some(prev) = prev_header {
                    if prev >= h.relpath.as_str() {
                        return Err(IncrementalError::Integrity(format!(
                            "pinned source `{rel}` has unsorted or duplicate transitive_all_headers entry `{}`",
                            h.relpath
                        )));
                    }
                }
                prev_header = Some(h.relpath.as_str());

                if let Some(pinned_h) = pinned_sources.get(&h.relpath) {
                    if h.sha256 != pinned_h.source_sha256 {
                        return Err(IncrementalError::Integrity(format!(
                            "pinned source `{rel}` transitive_all_headers digest for `{}` (`{}`) does not match pinned source_sha256 (`{}`)",
                            h.relpath, h.sha256, pinned_h.source_sha256
                        )));
                    }
                    if h.relpath != *rel {
                        expected_selected_includes.push(h.relpath.as_str());
                    }
                }
            }

            let mut selected_digests = Vec::with_capacity(unit.transitive_selected_includes.len());
            for inc_rel in &unit.transitive_selected_includes {
                let inc_u = pinned_sources.get(inc_rel).ok_or_else(|| {
                    IncrementalError::Integrity(format!(
                        "pinned source `{rel}` references missing transitive selected include `{inc_rel}`"
                    ))
                })?;
                selected_digests.push(SelectedIncludeDigest {
                    path: inc_rel.as_str(),
                    sidecar_sha256: inc_u.sidecar_sha256.as_str(),
                    source_sha256: inc_u.source_sha256.as_str(),
                });
            }

            if !unit
                .transitive_selected_includes
                .iter()
                .map(String::as_str)
                .eq(expected_selected_includes.iter().copied())
            {
                return Err(IncrementalError::Integrity(format!(
                    "pinned source `{rel}` transitive_selected_includes does not match pinned transitive_all_headers"
                )));
            }

            let expected_headers_sha256 =
                compute_transitive_headers_sha256(selected_digests, &unit.transitive_all_headers)?;
            if unit.transitive_headers_sha256 != expected_headers_sha256 {
                return Err(IncrementalError::Integrity(format!(
                    "pinned source `{rel}` transitive_headers_sha256 mismatch: stored `{}`, expected `{expected_headers_sha256}`",
                    unit.transitive_headers_sha256
                )));
            }
        }

        let inheritance_cache = vec![None; pinned_sources.len()];
        Ok(Self {
            pinned_sources,
            inheritance_cache,
        })
    }

    /// Compute only per-target dependency closures for a single profile while
    /// lazily reusing per-file class inheritance maps across profiles of this
    /// snapshot, without building forward/reverse adjacency maps that callers
    /// like the incremental runner never read.
    pub(crate) fn build_profile_targets(
        &mut self,
        pid: &str,
        incomplete_closure_targets: &BTreeSet<String>,
    ) -> Result<BTreeMap<String, TargetDependencyClosure>, IncrementalError> {
        if pid.trim().is_empty() {
            return Err(IncrementalError::Validation(
                "profile_id must be non-empty".to_string(),
            ));
        }

        // Filter active targets per file in exact BTreeMap order of `pinned_sources`
        // so positional `file_idx` aligns 1:1 with `self.inheritance_cache`.
        let mut active_by_file: Vec<(&'a str, &'a ParsedSourceUnit, Vec<&'a TargetBlock>)> =
            Vec::with_capacity(self.pinned_sources.len());
        let mut anchor_by_file: BTreeMap<&'a str, &'a TargetBlock> = BTreeMap::new();

        for (rel, unit) in self.pinned_sources {
            let active: Vec<&TargetBlock> = unit
                .sidecar
                .target_blocks
                .iter()
                .filter(|t| {
                    t.effective_profiles.is_empty() || t.effective_profiles.iter().any(|p| p == pid)
                })
                .collect();
            if let Some(anchor) = active.iter().copied().min_by(|a, b| {
                (&a.qualified_name, &a.bind.id).cmp(&(&b.qualified_name, &b.bind.id))
            }) {
                anchor_by_file.insert(rel.as_str(), anchor);
            }
            active_by_file.push((rel.as_str(), unit, active));
        }

        let mut closures: BTreeMap<String, TargetDependencyClosure> = BTreeMap::new();

        debug_assert_eq!(active_by_file.len(), self.inheritance_cache.len());
        for ((rel, unit, active_targets), inheritance_slot) in
            active_by_file.into_iter().zip(&mut self.inheritance_cache)
        {
            if active_targets.is_empty() {
                continue;
            }

            // All active targets in this source share the same validated header lists.
            let selected = shared_headers(&unit.transitive_selected_includes);
            let headers = shared_headers(&unit.transitive_all_headers);

            // Build intra-header indices over THIS profile's active targets ONLY.
            let mut by_class_method: BTreeMap<(String, String), Vec<&TargetBlock>> =
                BTreeMap::new();
            let mut by_short_name: BTreeMap<String, Vec<&TargetBlock>> = BTreeMap::new();
            let mut methods_by_class: BTreeMap<String, Vec<&TargetBlock>> = BTreeMap::new();
            let mut short_to_full_classes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

            let mut sorted_active = active_targets.clone();
            sorted_active.sort_by(|a, b| a.bind.id.cmp(&b.bind.id));

            for t in &sorted_active {
                let owner_cls = owner_class_prefix(&t.qualified_name);
                let short_m = method_short_name(&t.qualified_name);
                by_class_method
                    .entry((owner_cls.to_string(), short_m.to_string()))
                    .or_default()
                    .push(t);
                if !short_m.is_empty()
                    && !short_m.starts_with("operator")
                    && !short_m.starts_with('~')
                {
                    by_short_name
                        .entry(short_m.to_string())
                        .or_default()
                        .push(t);
                }
                if !is_namespace_only_prefix(owner_cls)
                    && !owner_cls.contains("(lambda at ")
                    && !owner_cls.ends_with("_exception")
                {
                    methods_by_class
                        .entry(owner_cls.to_string())
                        .or_default()
                        .push(t);
                    let cls_short = owner_cls
                        .rsplit("::")
                        .next()
                        .unwrap_or("")
                        .split('<')
                        .next()
                        .unwrap_or("");
                    if !cls_short.is_empty() {
                        short_to_full_classes
                            .entry(cls_short.to_string())
                            .or_default()
                            .insert(owner_cls.to_string());
                    }
                }
            }

            for t in active_targets {
                let tid = &t.bind.id;
                let qname = &t.qualified_name;
                let owner_cls = owner_class_prefix(qname);
                let mut deps_map: BTreeMap<String, DependencyEdge> = BTreeMap::new();

                let add_dep = |map: &mut BTreeMap<String, DependencyEdge>, callee: &TargetBlock| {
                    if callee.bind.id == *tid {
                        return;
                    }
                    map.insert(
                        callee.bind.id.clone(),
                        DependencyEdge {
                            target_id: callee.bind.id.clone(),
                            qualified_name: callee.qualified_name.clone(),
                            kind: "internal".to_string(),
                            status: "extracted".to_string(),
                            used_as_axiom: false,
                        },
                    );
                };

                // 1. Cross-header anchor edge for every transitively included selected header.
                for inc_rel in &unit.transitive_selected_includes {
                    if let Some(anchor) = anchor_by_file.get(inc_rel.as_str()) {
                        add_dep(&mut deps_map, anchor);
                    }
                }

                // 2a. Intra-header contract clause method references (self.m(), g.m(), etc.).
                let clause_text: String = t
                    .clauses
                    .iter()
                    .map(|c| c.text.as_str())
                    .collect::<Vec<_>>()
                    .join(" ");
                let mut clause_methods = BTreeSet::new();
                for cap in dot_method_call_re().captures_iter(&clause_text) {
                    clause_methods.insert(cap[1].to_string());
                }
                for mname in clause_methods {
                    let matched = by_class_method
                        .get(&(owner_cls.to_string(), mname.clone()))
                        .or_else(|| by_short_name.get(&mname));
                    if let Some(callees) = matched {
                        for callee in callees {
                            add_dep(&mut deps_map, callee);
                        }
                    }
                }

                // 2b. Intra-header C++ source body call scanning (only when owner.offset is present).
                if let Some(raw_offset) = t.bind.owner.offset {
                    let body_slice = extract_cpp_body_slice(&unit.source_text, raw_offset as usize);
                    if !body_slice.is_empty() {
                        let mut idents = BTreeSet::new();
                        for cap in ident_call_re().captures_iter(body_slice) {
                            let ident = &cap[1];
                            if !matches!(
                                ident,
                                "if" | "for"
                                    | "while"
                                    | "switch"
                                    | "return"
                                    | "sizeof"
                                    | "alignof"
                                    | "decltype"
                                    | "static_assert"
                            ) {
                                idents.insert(ident.to_string());
                            }
                        }
                        for ident in idents {
                            let same_cls =
                                by_class_method.get(&(owner_cls.to_string(), ident.clone()));
                            let matched = same_cls.or_else(|| by_short_name.get(&ident));
                            if let Some(callees) = matched {
                                for callee in callees {
                                    add_dep(&mut deps_map, callee);
                                }
                            }
                        }
                    }
                }

                // 2c. Conservative intra-header domain-class widening for free functions,
                // combinators (e.g. with_gate), lambdas, nested classes, and derived classes.
                let is_free_or_lambda =
                    is_namespace_only_prefix(owner_cls) || qname.contains("(lambda at ");
                let mut referenced_classes = BTreeSet::new();
                if is_free_or_lambda {
                    let searchable =
                        format!("{qname} {} {clause_text}", t.bind.canonical_signature);
                    for (cls_short, full_classes) in &short_to_full_classes {
                        if contains_class_reference(&searchable, cls_short) {
                            referenced_classes.extend(full_classes.iter().cloned());
                        }
                    }
                } else {
                    // Nested class (e.g. seastar::gate::holder -> seastar::gate)
                    let parts: Vec<&str> = owner_cls.split("::").collect();
                    for depth in 2..parts.len() {
                        let parent_cls = parts[..depth].join("::");
                        if methods_by_class.contains_key(&parent_cls) {
                            referenced_classes.insert(parent_cls);
                        }
                    }
                    // Derived class (e.g. seastar::named_gate : public gate -> seastar::gate)
                    let own_short = owner_cls
                        .rsplit("::")
                        .next()
                        .unwrap_or("")
                        .split('<')
                        .next()
                        .unwrap_or("");
                    if !own_short.is_empty() && !short_to_full_classes.is_empty() {
                        let inheritance = inheritance_slot
                            .get_or_insert_with(|| extract_class_inheritance(&unit.source_text));
                        if let Some(bases) = inheritance.get(own_short) {
                            for base_short in bases {
                                if let Some(full_classes) = short_to_full_classes.get(base_short) {
                                    referenced_classes.extend(full_classes.iter().cloned());
                                }
                            }
                        }
                    }
                }

                for ref_cls in referenced_classes {
                    if let Some(callees) = methods_by_class.get(&ref_cls) {
                        for callee in callees {
                            add_dep(&mut deps_map, callee);
                        }
                    }
                }

                let closure_complete = !incomplete_closure_targets.contains(tid);
                let mut deps_list: Vec<DependencyEdge> = deps_map.into_values().collect();
                if !closure_complete {
                    deps_list.push(DependencyEdge {
                        target_id: String::new(),
                        qualified_name: "unresolved::external_callee".to_string(),
                        kind: "unresolved".to_string(),
                        status: "incomplete".to_string(),
                        used_as_axiom: false,
                    });
                }

                // Fold the verified transitive_headers_sha256 (covering selected
                // transitive (source, sidecar) digests + ALL repo transitive header
                // digests) + internal dependency edges into dependency_fingerprint!
                let dependency_fingerprint =
                    canonical_json_sha256(&DependencyFingerprintPayload {
                        dependencies: &deps_list,
                        profile_id: pid,
                        source_relpath: rel,
                        transitive_headers_sha256: unit.transitive_headers_sha256.as_str(),
                    })?;

                if closures.contains_key(tid) {
                    return Err(IncrementalError::Integrity(format!(
                        "duplicate active target_id `{tid}` in profile `{pid}`"
                    )));
                }
                closures.insert(
                    tid.clone(),
                    TargetDependencyClosure {
                        profile_id: pid.to_string(),
                        target_id: tid.clone(),
                        qualified_name: qname.clone(),
                        source_relpath: rel.to_string(),
                        sidecar_relpath: unit.sidecar_relpath.clone(),
                        source_sha256: unit.source_sha256.clone(),
                        sidecar_sha256: unit.sidecar_sha256.clone(),
                        preamble_sha256: unit.sidecar.preamble.preamble_sha256.clone(),
                        block_sha256: t.block_sha256.clone(),
                        transitive_headers_sha256: unit.transitive_headers_sha256.clone(),
                        dependency_fingerprint,
                        transitive_selected_includes: Arc::clone(&selected),
                        transitive_all_headers: Arc::clone(&headers),
                        dependencies: deps_list,
                        closure_complete,
                    },
                );
            }
        }

        Ok(closures)
    }

    /// Compute a single profile's dependency graph (including forward/reverse
    /// adjacency maps) while lazily reusing per-file class inheritance maps.
    pub(crate) fn build_profile(
        &mut self,
        pid: &str,
        incomplete_closure_targets: &BTreeSet<String>,
    ) -> Result<ProfileDependencyGraph, IncrementalError> {
        let targets = self.build_profile_targets(pid, incomplete_closure_targets)?;
        let mut forward: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut reverse: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

        for (tid, closure) in &targets {
            let fwd_ids: Vec<String> = closure
                .dependencies
                .iter()
                .filter(|e| !e.target_id.is_empty())
                .map(|e| e.target_id.clone())
                .collect();
            for callee_id in &fwd_ids {
                reverse
                    .entry(callee_id.clone())
                    .or_default()
                    .insert(tid.clone());
            }
            reverse.entry(tid.clone()).or_default();
            forward.insert(tid.clone(), fwd_ids);
        }

        let reverse_vec: BTreeMap<String, Vec<String>> = reverse
            .into_iter()
            .map(|(k, v)| (k, v.into_iter().collect()))
            .collect();

        Ok(ProfileDependencyGraph {
            profile_id: pid.to_string(),
            forward,
            reverse: reverse_vec,
            targets,
        })
    }
}

/// Compute per-profile dependency graphs and conservative cross-header +
/// intra-header widening closures from already-pinned sources.
pub fn compute_profile_dependencies_from_pinned(
    pinned_sources: &BTreeMap<String, ParsedSourceUnit>,
    profile_ids: &[String],
    incomplete_closure_targets: &BTreeSet<String>,
) -> Result<BTreeMap<String, ProfileDependencyGraph>, IncrementalError> {
    if profile_ids.is_empty() {
        return Err(IncrementalError::Validation(
            "at least one profile_id is required".to_string(),
        ));
    }
    let mut seen_pids = BTreeSet::new();
    for pid in profile_ids {
        if pid.trim().is_empty() {
            return Err(IncrementalError::Validation(
                "profile_id must be non-empty".to_string(),
            ));
        }
        if !seen_pids.insert(pid.clone()) {
            return Err(IncrementalError::Validation(format!(
                "duplicate profile_id `{pid}`"
            )));
        }
    }

    let mut builder = ProfileDependencyBuilder::new(pinned_sources)?;
    let mut graphs = BTreeMap::new();
    for pid in profile_ids {
        let graph = builder.build_profile(pid, incomplete_closure_targets)?;
        graphs.insert(pid.clone(), graph);
    }

    Ok(graphs)
}

/// Parse selected sources/sidecars, enforce cross-file `(target_id, profile)`
/// disjointness, trace all transitive `#include` headers, and compute per-profile
/// conservative widening graphs.
pub fn compute_profile_dependencies(
    repo_root: &Path,
    selected_sources: &[String],
    profile_ids: &[String],
    include_dirs: &[String],
    incomplete_closure_targets: &BTreeSet<String>,
) -> Result<BTreeMap<String, ProfileDependencyGraph>, IncrementalError> {
    let pinned = parse_and_pin_selected_sources(repo_root, selected_sources, include_dirs)?;
    compute_profile_dependencies_from_pinned(&pinned, profile_ids, incomplete_closure_targets)
}

/// Compute the conservative reverse-transitive closure of affected targets in
/// `graph` starting from `changed_target_ids`, including cross-header widening
/// across `transitive_selected_includes` so changing ANY target (anchor or
/// non-anchor) in an included header widens to all consumers.
pub fn select_affected_targets(
    graph: &ProfileDependencyGraph,
    changed_target_ids: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut affected = BTreeSet::new();
    let mut stack: Vec<String> = Vec::new();
    let mut changed_source_files: BTreeSet<&str> = BTreeSet::new();

    for tid in changed_target_ids {
        if let Some(closure) = graph.targets.get(tid) {
            changed_source_files.insert(closure.source_relpath.as_str());
            if affected.insert(tid.clone()) {
                stack.push(tid.clone());
            }
        }
    }

    // Cross-header widening: any target whose transitive_selected_includes contains
    // a source file owning a changed target is conservatively affected.
    if !changed_source_files.is_empty() {
        for (tid, closure) in &graph.targets {
            if closure
                .transitive_selected_includes
                .iter()
                .any(|inc| changed_source_files.contains(inc.as_str()))
                && affected.insert(tid.clone())
            {
                stack.push(tid.clone());
            }
        }
    }

    while let Some(cur) = stack.pop() {
        if let Some(callers) = graph.reverse.get(&cur) {
            for caller in callers {
                if affected.insert(caller.clone()) {
                    stack.push(caller.clone());
                }
            }
        }
    }
    affected
}

/// Given a set of changed repository-relative files (headers, sources, or
/// sidecars), conservatively return every source file in `all_sources` whose
/// own path, adjacent sidecar path, or transitive `#include` closure intersects
/// `changed_files`.
pub fn select_affected_by_changed_files(
    repo_root: &Path,
    all_sources: &[String],
    changed_files: &[String],
    include_dirs: &[String],
) -> Result<BTreeSet<String>, IncrementalError> {
    reject_symlink_ancestors(repo_root, None)?;
    let mut changed_set = BTreeSet::new();
    for raw in changed_files {
        let cleaned = raw.trim().replace('\\', "/");
        if cleaned.is_empty() {
            continue;
        }
        changed_set.insert(cleaned.clone());
        // If a sidecar changed, treat its adjacent source file as changed too.
        if let Some(base) = cleaned.strip_suffix(".contracts.hpp") {
            changed_set.insert(base.to_string());
        }
    }

    let mut affected_sources = BTreeSet::new();
    if changed_set.is_empty() {
        return Ok(affected_sources);
    }

    let changed = |path: &str| {
        changed_set.contains(path) || changed_set.contains(&format!("{path}.contracts.hpp"))
    };
    for src in all_sources {
        if changed(src) || any_transitive_include_matches(repo_root, src, include_dirs, changed)? {
            affected_sources.insert(src.clone());
        }
    }

    Ok(affected_sources)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::TempDir;

    #[test]
    fn changed_file_selection_matches_tracing_and_fails_on_later_errors() {
        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        fs::write(root.join("a.hh"), "#include \"a.hh\"\n#include \"b.hh\"\n").unwrap();
        fs::write(root.join("b.hh"), "#include \"c.hh\"\n").unwrap();
        fs::write(root.join("c.hh"), "#include \"b.hh\"\n").unwrap();
        let sources = ["a.hh".to_owned()];
        let select =
            |path: &str| select_affected_by_changed_files(root, &sources, &[path.to_owned()], &[]);

        let trace = trace_transitive_includes(root, "a.hh", &[]).unwrap();
        assert_eq!(trace.headers.len(), 2);
        for name in ["a.hh", "b.hh", "c.hh", "absent.hh"] {
            let found = any_transitive_include_matches(root, "a.hh", &[], |h| h == name).unwrap();
            assert_eq!(found, trace.headers.iter().any(|h| h.relpath == name));
        }
        for changed in [
            "b.hh",
            "c.hh.contracts.hpp",
            "c.hh.contracts.hpp.contracts.hpp",
        ] {
            assert!(select(changed).unwrap().contains("a.hh"));
        }
        assert!(select("absent.hh").unwrap().is_empty());

        // A diamond with duplicate back-edges tests the shared leaf and root only once.
        fs::write(root.join("a.hh"), "#include \"b.hh\"\n#include \"d.hh\"\n").unwrap();
        fs::write(root.join("d.hh"), "#include \"c.hh\"\n").unwrap();
        fs::write(root.join("c.hh"), "#include \"a.hh\"\n#include \"a.hh\"\n").unwrap();
        let mut tested = BTreeSet::new();
        let found = any_transitive_include_matches(root, "a.hh", &[], |path| {
            assert!(tested.insert(path.to_owned()));
            false
        })
        .unwrap();
        assert!(!found);
        assert_eq!(tested.len(), 4);
        assert!(tested.contains("a.hh"));

        // The b.hh match must not mask a traversal error in another file.
        fs::write(root.join("c.hh"), "#include \"../outside.hh\"\n").unwrap();
        let error = trace_transitive_includes(root, "a.hh", &[]).unwrap_err();
        assert_eq!(select("b.hh").unwrap_err().to_string(), error.to_string());
        assert!(select("a.hh").unwrap().contains("a.hh"));
        assert!(select("").unwrap().is_empty());
    }

    fn make_test_target(
        tid: &str,
        qname: &str,
        file: &str,
        line: usize,
        profiles: Option<&[&str]>,
        stub: &str,
    ) -> String {
        let profiles_json = match profiles {
            Some(ps) => {
                let entries: Vec<String> = ps
                    .iter()
                    .map(|p| {
                        format!(
                            "\"{p}\": {{\"source_fingerprint\": \"{}\"}}",
                            "a".repeat(64)
                        )
                    })
                    .collect();
                format!("{{{}}}", entries.join(", "))
            }
            None => "{}".to_string(),
        };
        let bind = format!(
            "{{\"id\":\"{tid}\",\"canonical_signature\":\"void ()\",\"owner\":{{\"file\":\"{file}\",\"line\":{line},\"column\":1}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{profiles_json}}}"
        );
        let mut lines = vec![
            format!("//@ target {qname}"),
            "//@ status ready".to_string(),
            format!("//@ bind {bind}"),
        ];
        if let Some(ps) = profiles {
            lines.push(format!("//@ profiles {}", ps.join(" ")));
        }
        lines.push("//@ ensures true".to_string());
        lines.push(stub.to_string());
        lines.join("\n")
    }

    #[test]
    fn lazy_inheritance_snapshot_caches_demanded_files_across_profiles_and_skips_unused() {
        let tmp = TempDir::new().unwrap();
        let repo = tmp.path();
        fs::create_dir_all(repo.join("include/demo")).unwrap();

        // File 0 (alphabetical): a_derived.hh — active in all 4 profiles (p0..p3),
        // has derived class Derived : public Base.
        let derived_src = "#include \"d_plain.hh\"\nnamespace demo {\nclass Base { public: void base_m() {} };\nclass Derived : public Base { public: void derived_m() {} };\n}\n";
        fs::write(repo.join("include/demo/a_derived.hh"), derived_src).unwrap();
        let base_tid = "clang:b000000000000000000000000000000000000000000000000000000000000001";
        let derived_tid = "clang:b000000000000000000000000000000000000000000000000000000000000002";
        fs::write(
            repo.join("include/demo/a_derived.hh.contracts.hpp"),
            format!(
                "#pragma once\n\n{}\n\n{}\n",
                make_test_target(
                    base_tid,
                    "demo::Base::base_m",
                    "include/demo/a_derived.hh",
                    3,
                    None,
                    "void base_m();",
                ),
                make_test_target(
                    derived_tid,
                    "demo::Derived::derived_m",
                    "include/demo/a_derived.hh",
                    4,
                    None,
                    "void derived_m();",
                ),
            ),
        )
        .unwrap();

        // File 1: free_only.hh — has inheritance syntax in source, but only free/lambda targets.
        let free_src = "#pragma once\nnamespace seastar {\nclass Ignored : public Other {};\ninline void free_fn() {}\n}\n";
        fs::write(repo.join("include/demo/b_free_only.hh"), free_src).unwrap();
        let free_tid = "clang:b000000000000000000000000000000000000000000000000000000000000003";
        let lambda_tid = "clang:b000000000000000000000000000000000000000000000000000000000000007";
        fs::write(
            repo.join("include/demo/b_free_only.hh.contracts.hpp"),
            format!(
                "#pragma once\n\n{}\n\n{}\n",
                make_test_target(
                    free_tid,
                    "seastar::free_fn",
                    "include/demo/b_free_only.hh",
                    4,
                    None,
                    "void free_fn();",
                ),
                make_test_target(
                    lambda_tid,
                    "demo::Outer::(lambda at include/demo/b_free_only.hh:4:1)::operator()",
                    "include/demo/b_free_only.hh",
                    4,
                    None,
                    "void lambda_op();",
                ),
            ),
        )
        .unwrap();

        // File 2: gated.hh — class method active ONLY in p2 and p3 (inactive in p0, p1).
        let gated_src = "#pragma once\nnamespace demo {\nclass GatedBase { public: void gbase() {} };\nclass GatedSub : public GatedBase { public: void gsub() {} };\n}\n";
        fs::write(repo.join("include/demo/c_gated.hh"), gated_src).unwrap();
        let gbase_tid = "clang:b000000000000000000000000000000000000000000000000000000000000004";
        let gsub_tid = "clang:b000000000000000000000000000000000000000000000000000000000000005";
        fs::write(
            repo.join("include/demo/c_gated.hh.contracts.hpp"),
            format!(
                "#pragma once\n\n{}\n\n{}\n",
                make_test_target(
                    gbase_tid,
                    "demo::GatedBase::gbase",
                    "include/demo/c_gated.hh",
                    3,
                    Some(&["p2", "p3"]),
                    "void gbase();",
                ),
                make_test_target(
                    gsub_tid,
                    "demo::GatedSub::gsub",
                    "include/demo/c_gated.hh",
                    4,
                    Some(&["p2", "p3"]),
                    "void gsub();",
                ),
            ),
        )
        .unwrap();

        // File 3: plain.hh — class with NO inheritance; empty map must still be cached as Some({}).
        let plain_src = "#pragma once\nnamespace demo {\nclass Plain { public: void m() {} };\n}\n";
        fs::write(repo.join("include/demo/d_plain.hh"), plain_src).unwrap();
        let plain_tid = "clang:b000000000000000000000000000000000000000000000000000000000000006";
        fs::write(
            repo.join("include/demo/d_plain.hh.contracts.hpp"),
            format!(
                "#pragma once\n\n{}\n",
                make_test_target(
                    plain_tid,
                    "demo::Plain::m",
                    "include/demo/d_plain.hh",
                    3,
                    None,
                    "void m();",
                ),
            ),
        )
        .unwrap();

        // File 4: exception_only.hh — only an *_exception class target, so short_to_full_classes
        // is empty and inheritance extraction is skipped even though it enters the class branch.
        let exc_src = "#pragma once\nnamespace demo {\nclass My_exception : public Other { public: void what() {} };\n}\n";
        fs::write(repo.join("include/demo/e_exception_only.hh"), exc_src).unwrap();
        let exc_tid = "clang:b000000000000000000000000000000000000000000000000000000000000008";
        fs::write(
            repo.join("include/demo/e_exception_only.hh.contracts.hpp"),
            format!(
                "#pragma once\n\n{}\n",
                make_test_target(
                    exc_tid,
                    "demo::My_exception::what",
                    "include/demo/e_exception_only.hh",
                    3,
                    None,
                    "void what();",
                ),
            ),
        )
        .unwrap();

        let selected = vec![
            "include/demo/a_derived.hh".to_string(),
            "include/demo/b_free_only.hh".to_string(),
            "include/demo/c_gated.hh".to_string(),
            "include/demo/d_plain.hh".to_string(),
            "include/demo/e_exception_only.hh".to_string(),
        ];
        let pinned =
            parse_and_pin_selected_sources(repo, &selected, &["include".to_string()]).unwrap();
        let mut builder = ProfileDependencyBuilder::new(&pinned).unwrap();
        assert_eq!(builder.inheritance_cache.len(), 5);
        assert!(builder.inheritance_cache.iter().all(Option::is_none));

        let empty = BTreeSet::new();

        // Profile p0: a_derived & d_plain populate; b_free_only, c_gated & e_exception_only stay None.
        let g0 = builder.build_profile("p0", &empty).unwrap();
        let base = &g0.targets[base_tid];
        let derived = &g0.targets[derived_tid];
        assert!(g0.targets[plain_tid].transitive_all_headers.is_empty());
        assert!(g0.targets[plain_tid]
            .transitive_selected_includes
            .is_empty());
        assert_eq!(base.transitive_all_headers.len(), 1);
        assert_eq!(base.transitive_selected_includes.len(), 1);
        assert!(Arc::ptr_eq(
            &base.transitive_all_headers,
            &derived.transitive_all_headers
        ));
        assert!(Arc::ptr_eq(
            &base.transitive_selected_includes,
            &derived.transitive_selected_includes
        ));
        let json = serde_json::to_value(&g0).unwrap();
        assert!(json["targets"][base_tid]["transitive_all_headers"].is_array());
        assert_eq!(
            serde_json::from_value::<ProfileDependencyGraph>(json).unwrap(),
            g0
        );
        assert!(g0.forward[derived_tid].contains(&base_tid.to_string()));
        assert!(!g0.forward[base_tid].contains(&derived_tid.to_string()));
        assert!(builder.inheritance_cache[0].is_some());
        assert!(builder.inheritance_cache[1].is_none());
        assert!(builder.inheritance_cache[2].is_none());
        assert_eq!(builder.inheritance_cache[3], Some(BTreeMap::new()));
        assert!(builder.inheritance_cache[4].is_none());

        let derived_bases_ptr = builder.inheritance_cache[0]
            .as_ref()
            .unwrap()
            .get("Derived")
            .unwrap() as *const BTreeSet<String>;

        // Profile p1: reuses cached slot 0 & slot 3; slots 1, 2 & 4 remain None.
        let g1 = builder.build_profile("p1", &empty).unwrap();
        assert!(g1.forward[derived_tid].contains(&base_tid.to_string()));
        assert!(!g1.forward[base_tid].contains(&derived_tid.to_string()));
        assert!(builder.inheritance_cache[1].is_none());
        assert!(builder.inheritance_cache[2].is_none());
        assert!(builder.inheritance_cache[4].is_none());
        let derived_bases_ptr_p1 = builder.inheritance_cache[0]
            .as_ref()
            .unwrap()
            .get("Derived")
            .unwrap() as *const BTreeSet<String>;
        assert_eq!(derived_bases_ptr, derived_bases_ptr_p1);

        // Profile p2: activates c_gated, populating slot 2 and widening GatedSub -> GatedBase.
        let g2 = builder.build_profile("p2", &empty).unwrap();
        assert!(g2.forward[gsub_tid].contains(&gbase_tid.to_string()));
        assert!(!g2.forward[gbase_tid].contains(&gsub_tid.to_string()));
        assert!(builder.inheritance_cache[1].is_none());
        assert!(builder.inheritance_cache[2].is_some());
        assert!(builder.inheritance_cache[4].is_none());
        let gated_bases_ptr = builder.inheritance_cache[2]
            .as_ref()
            .unwrap()
            .get("GatedSub")
            .unwrap() as *const BTreeSet<String>;

        // Profile p3: reuses slot 2 without re-extracting; b_free_only & e_exception_only still never scanned.
        let g3 = builder.build_profile("p3", &empty).unwrap();
        assert!(g3.forward[gsub_tid].contains(&gbase_tid.to_string()));
        assert!(!g3.forward[gbase_tid].contains(&gsub_tid.to_string()));
        assert!(builder.inheritance_cache[1].is_none());
        assert!(builder.inheritance_cache[4].is_none());
        let gated_bases_ptr_p3 = builder.inheritance_cache[2]
            .as_ref()
            .unwrap()
            .get("GatedSub")
            .unwrap() as *const BTreeSet<String>;
        assert_eq!(gated_bases_ptr, gated_bases_ptr_p3);

        // `build_profile_targets` must produce the exact same closures as `build_profile().targets`
        // without allocating forward/reverse adjacency indexes.
        let targets_only = builder.build_profile_targets("p2", &empty).unwrap();
        assert_eq!(targets_only, g2.targets);
        assert!(g2.reverse[gbase_tid].contains(&gsub_tid.to_string()));
    }
}
