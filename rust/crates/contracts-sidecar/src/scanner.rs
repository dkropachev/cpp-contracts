//! Parallel (`rayon`) repository sidecar scanner and annotation backlog aggregator.
//!
//! Enforces fail-closed filesystem hygiene via `contracts_schema::fs_safe`:
//! - Rejects symlinked `repo_root`, symlinked subdirectories, symlinked sidecars,
//!   and symlinked adjacent source files.
//! - Rejects orphan `*.contracts.hpp` sidecars lacking an adjacent regular source file.
//! - Strictly separates annotation readiness (`ready` / `pending`) from proof status
//!   (`proved: 0`, `proof_status: ProofStatus::Unproved`).

use contracts_schema::{
    canonical_json_sha256, is_normalized_relpath, read_regular_to_string,
    reject_symlink_ancestors, strict_contained_path, AnnotationStatus, ProofStatus,
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use crate::error::SidecarError;
use crate::parser::{parse_sidecar_str, SidecarFile};

/// Default C++ source roots when no `contracts.toml` is present.
pub const DEFAULT_SOURCE_ROOTS: &[&str] = &["include", "src"];

/// Default excluded prefixes matching Seastar test exclusions.
pub const DEFAULT_EXCLUDE_PREFIXES: &[&str] = &["include/seastar/testing", "src/testing"];

/// Configuration for repository sidecar discovery and scanning.
#[derive(Debug, Clone)]
pub struct ScanOptions {
    pub source_roots: Vec<String>,
    pub exclude_prefixes: Vec<String>,
    /// Optional explicit paths (files or directories, relative to `repo_root` or absolute).
    /// When non-empty, only sidecars matching these paths are scanned.
    pub paths: Vec<PathBuf>,
    /// Optional external contract overlay root (`--contracts-dir`). When set,
    /// `*.contracts.hpp` sidecars are discovered under `sidecar_root` while their
    /// paired upstream source files are verified read-only under `repo_root`.
    pub sidecar_root: Option<PathBuf>,
}

impl Default for ScanOptions {
    fn default() -> Self {
        Self {
            source_roots: DEFAULT_SOURCE_ROOTS.iter().map(|s| (*s).to_string()).collect(),
            exclude_prefixes: DEFAULT_EXCLUDE_PREFIXES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            paths: Vec::new(),
            sidecar_root: None,
        }
    }
}

/// Per-subsystem annotation readiness summary (never conflated with proof outcomes).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SubsystemBacklog {
    pub sidecar_files: usize,
    pub sidecars_with_targets: usize,
    pub type_blocks: usize,
    pub total_targets: usize,
    pub ready: usize,
    pub pending: usize,
    /// Always `0` — sidecar scanning never discharges proofs.
    pub proved: usize,
}

/// Per-file annotation readiness summary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FileBacklog {
    pub sidecar: String,
    pub source_file: String,
    pub subsystem: String,
    pub type_blocks: usize,
    pub total_targets: usize,
    pub ready: usize,
    pub pending: usize,
    /// Always `0`.
    pub proved: usize,
}

/// Exact record of a pending target in the annotation backlog.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PendingTarget {
    pub sidecar: String,
    pub source_file: String,
    pub line: usize,
    pub target_id: String,
    pub qualified_name: String,
    pub selector: String,
    pub subsystem: String,
    pub profiles: Vec<String>,
}

/// Complete repository sidecar backlog report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BacklogReport {
    pub schema_version: u32,
    pub kind: String,
    pub source_root: String,
    pub sidecar_files: usize,
    pub sidecars_with_targets: usize,
    pub type_blocks: usize,
    pub total_targets: usize,
    pub ready: usize,
    pub pending: usize,
    /// Always `0` — readiness is strictly disjoint from proof outcomes.
    pub proved: usize,
    /// Always `ProofStatus::Unproved`.
    pub proof_status: ProofStatus,
    pub bound_profiles: Vec<String>,
    pub subsystems: BTreeMap<String, SubsystemBacklog>,
    pub files: Vec<FileBacklog>,
    pub pending_targets: Vec<PendingTarget>,
    pub inventory_sha256: String,
}

/// Derive a subsystem bucket name from a normalized relative source path.
///
/// Mirrors `coverage_gate_integration.py::_subsystem_for_relpath`:
/// - `include/seastar/<subsys>/...` -> `<subsys>`
/// - `include/<pkg>/<subsys>/...` -> `<subsys>` if 3+ components and `parts[1] == "seastar"`,
///   else `parts[1]` (or `parts[0]`)
/// - `src/<subsys>/...` -> `<subsys>`
pub fn subsystem_for_relpath(rel_posix: &str) -> String {
    let parts: Vec<&str> = rel_posix.split('/').filter(|p| !p.is_empty()).collect();
    if parts.len() >= 3 && parts[0] == "include" && parts[1] == "seastar" {
        return parts[2].to_string();
    }
    if parts.len() >= 2 && parts[0] == "src" {
        return parts[1].to_string();
    }
    if parts.len() >= 2 && parts[0] == "include" {
        return parts[1].to_string();
    }
    parts.first().copied().unwrap_or("unknown").to_string()
}

/// Returns `true` iff `rel_posix` matches any configured exclude prefix.
pub fn is_excluded_relpath(rel_posix: &str, exclude_prefixes: &[String]) -> bool {
    for prefix in exclude_prefixes {
        let cleaned = prefix.trim_end_matches('/');
        if cleaned.is_empty() {
            continue;
        }
        if rel_posix == cleaned || rel_posix.starts_with(&format!("{cleaned}/")) {
            return true;
        }
    }
    false
}

fn verify_sidecar_and_adjacent_source(
    repo_root: &Path,
    sidecar_root: &Path,
    sidecar_rel: &str,
) -> Result<PathBuf, SidecarError> {
    if !sidecar_rel.ends_with(".contracts.hpp") {
        return Err(SidecarError::Integrity {
            path: sidecar_rel.to_string(),
            message: "expected `*.contracts.hpp` sidecar filename".to_string(),
        });
    }
    let sidecar_path = strict_contained_path(sidecar_root, sidecar_rel)?;
    let meta = fs::symlink_metadata(&sidecar_path).map_err(|e| SidecarError::Integrity {
        path: sidecar_rel.to_string(),
        message: format!("failed to stat sidecar: {e}"),
    })?;
    if meta.file_type().is_symlink() {
        return Err(SidecarError::Integrity {
            path: sidecar_rel.to_string(),
            message: "refusing symlinked sidecar file".to_string(),
        });
    }
    if !meta.file_type().is_file() {
        return Err(SidecarError::Integrity {
            path: sidecar_rel.to_string(),
            message: "sidecar path is not a regular file".to_string(),
        });
    }

    let orig_rel = &sidecar_rel[..sidecar_rel.len() - ".contracts.hpp".len()];
    if !is_normalized_relpath(orig_rel) {
        return Err(SidecarError::Integrity {
            path: sidecar_rel.to_string(),
            message: format!("derived adjacent source path `{orig_rel}` is invalid"),
        });
    }
    let orig_path = strict_contained_path(repo_root, orig_rel)?;
    let orig_meta = match fs::symlink_metadata(&orig_path) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(SidecarError::Integrity {
                path: sidecar_rel.to_string(),
                message: format!("orphan sidecar lacks adjacent source file `{orig_rel}`"),
            });
        }
        Err(e) => {
            return Err(SidecarError::Integrity {
                path: orig_rel.to_string(),
                message: format!("failed to stat adjacent source file: {e}"),
            });
        }
    };
    if orig_meta.file_type().is_symlink() {
        return Err(SidecarError::Integrity {
            path: orig_rel.to_string(),
            message: format!("refusing symlinked adjacent source file for `{sidecar_rel}`"),
        });
    }
    if !orig_meta.file_type().is_file() {
        return Err(SidecarError::Integrity {
            path: orig_rel.to_string(),
            message: format!("adjacent source for `{sidecar_rel}` is not a regular file"),
        });
    }

    Ok(sidecar_path)
}

fn walk_dir_fail_closed(
    repo_root: &Path,
    sidecar_root: &Path,
    rel_dir: &str,
    exclude_prefixes: &[String],
    out: &mut BTreeMap<String, PathBuf>,
) -> Result<(), SidecarError> {
    if is_excluded_relpath(rel_dir, exclude_prefixes) {
        return Ok(());
    }
    let dir_path = if rel_dir.is_empty() {
        sidecar_root.to_path_buf()
    } else {
        strict_contained_path(sidecar_root, rel_dir)?
    };
    let meta = fs::symlink_metadata(&dir_path).map_err(|e| SidecarError::Integrity {
        path: rel_dir.to_string(),
        message: format!("failed to stat directory: {e}"),
    })?;
    if meta.file_type().is_symlink() {
        return Err(SidecarError::Integrity {
            path: rel_dir.to_string(),
            message: "refusing symlinked directory".to_string(),
        });
    }
    if !meta.file_type().is_dir() {
        return Err(SidecarError::Integrity {
            path: rel_dir.to_string(),
            message: "expected regular directory".to_string(),
        });
    }

    let mut entries = Vec::new();
    for entry in fs::read_dir(&dir_path).map_err(|e| SidecarError::Integrity {
        path: rel_dir.to_string(),
        message: format!("failed to read directory: {e}"),
    })? {
        let entry = entry.map_err(|e| SidecarError::Integrity {
            path: rel_dir.to_string(),
            message: format!("failed to read directory entry: {e}"),
        })?;
        entries.push(entry.file_name());
    }
    entries.sort();

    for name_os in entries {
        let name = name_os.to_string_lossy();
        let child_rel = if rel_dir.is_empty() {
            name.to_string()
        } else {
            format!("{rel_dir}/{name}")
        };
        if is_excluded_relpath(&child_rel, exclude_prefixes) {
            continue;
        }
        let child_path = dir_path.join(&name_os);
        let child_meta = fs::symlink_metadata(&child_path).map_err(|e| SidecarError::Integrity {
            path: child_rel.clone(),
            message: format!("failed to stat entry: {e}"),
        })?;
        if child_meta.file_type().is_symlink() {
            // Fail closed on symlinked sidecars, symlinked directories, and broken/looping symlinks!
            if name.ends_with(".contracts.hpp") {
                return Err(SidecarError::Integrity {
                    path: child_rel,
                    message: "refusing symlinked sidecar file".to_string(),
                });
            }
            match fs::metadata(&child_path) {
                Ok(target_meta) if target_meta.is_dir() => {
                    return Err(SidecarError::Integrity {
                        path: child_rel,
                        message: "refusing symlinked directory".to_string(),
                    });
                }
                Ok(_) => {}
                Err(e) => {
                    return Err(SidecarError::Integrity {
                        path: child_rel,
                        message: format!(
                            "refusing broken or unresolvable symlink under source root: {e}"
                        ),
                    });
                }
            }
            continue;
        }
        if child_meta.file_type().is_dir() {
            walk_dir_fail_closed(repo_root, sidecar_root, &child_rel, exclude_prefixes, out)?;
        } else if name.ends_with(".contracts.hpp") {
            let verified = verify_sidecar_and_adjacent_source(repo_root, sidecar_root, &child_rel)?;
            out.insert(child_rel, verified);
        }
    }

    Ok(())
}

fn normalize_user_path_to_rel(
    repo_root: &Path,
    sidecar_root: &Path,
    input: &Path,
) -> Result<String, SidecarError> {
    let raw = if input.is_absolute() {
        let rel = input
            .strip_prefix(sidecar_root)
            .or_else(|_| input.strip_prefix(repo_root))
            .map_err(|_| SidecarError::Integrity {
                path: input.display().to_string(),
                message: format!(
                    "path escapes repository root `{}`",
                    repo_root.display()
                ),
            })?;
        rel.to_string_lossy().replace('\\', "/")
    } else {
        input.to_string_lossy().replace('\\', "/")
    };
    let trimmed = raw
        .trim_start_matches("./")
        .trim_end_matches('/')
        .to_string();
    if trimmed == "." || trimmed.is_empty() {
        return Ok(String::new());
    }
    if !is_normalized_relpath(&trimmed) {
        return Err(SidecarError::Integrity {
            path: input.display().to_string(),
            message: format!("path `{trimmed}` is not a normalized repository-relative path"),
        });
    }
    Ok(trimmed)
}

/// Discover all in-scope `*.contracts.hpp` sidecars under `repo_root` (or
/// `opts.sidecar_root` when verifying an unmodified upstream repository with an
/// external `--contracts-dir` overlay), rejecting symlinked roots, directories,
/// sidecars, adjacent sources, and orphan/detached sidecars.
pub fn discover_sidecars(
    repo_root: &Path,
    opts: &ScanOptions,
) -> Result<Vec<(String, PathBuf)>, SidecarError> {
    reject_symlink_ancestors(repo_root, None)?;
    let root_meta = fs::symlink_metadata(repo_root).map_err(|e| SidecarError::Integrity {
        path: repo_root.display().to_string(),
        message: format!("failed to stat repository root: {e}"),
    })?;
    if root_meta.file_type().is_symlink() {
        return Err(SidecarError::Integrity {
            path: repo_root.display().to_string(),
            message: "refusing symlinked repository root".to_string(),
        });
    }
    if !root_meta.file_type().is_dir() {
        return Err(SidecarError::Integrity {
            path: repo_root.display().to_string(),
            message: "repository root is not a directory".to_string(),
        });
    }

    let sidecar_root = opts.sidecar_root.as_deref().unwrap_or(repo_root);
    if sidecar_root != repo_root {
        reject_symlink_ancestors(sidecar_root, None)?;
        let overlay_meta =
            fs::symlink_metadata(sidecar_root).map_err(|e| SidecarError::Integrity {
                path: sidecar_root.display().to_string(),
                message: format!("failed to stat contracts overlay directory: {e}"),
            })?;
        if overlay_meta.file_type().is_symlink() {
            return Err(SidecarError::Integrity {
                path: sidecar_root.display().to_string(),
                message: "refusing symlinked contracts overlay directory".to_string(),
            });
        }
        if !overlay_meta.file_type().is_dir() {
            return Err(SidecarError::Integrity {
                path: sidecar_root.display().to_string(),
                message: "contracts overlay path is not a directory".to_string(),
            });
        }
    }

    let mut found = BTreeMap::new();

    if !opts.paths.is_empty() {
        for p in &opts.paths {
            let rel = normalize_user_path_to_rel(repo_root, sidecar_root, p)?;
            if rel.is_empty() {
                for root_rel in &opts.source_roots {
                    if !is_normalized_relpath(root_rel) {
                        return Err(SidecarError::Integrity {
                            path: root_rel.clone(),
                            message: "source root must be a normalized relative path".to_string(),
                        });
                    }
                    let sub_path = strict_contained_path(sidecar_root, root_rel)?;
                    if fs::symlink_metadata(&sub_path).is_ok() {
                        walk_dir_fail_closed(
                            repo_root,
                            sidecar_root,
                            root_rel,
                            &opts.exclude_prefixes,
                            &mut found,
                        )?;
                    }
                }
                continue;
            }
            let full = strict_contained_path(sidecar_root, &rel)?;
            if let Ok(meta) = fs::symlink_metadata(&full) {
                if meta.file_type().is_symlink() {
                    return Err(SidecarError::Integrity {
                        path: rel,
                        message: "refusing symlinked target path".to_string(),
                    });
                }
                if meta.file_type().is_dir() {
                    walk_dir_fail_closed(
                        repo_root,
                        sidecar_root,
                        &rel,
                        &opts.exclude_prefixes,
                        &mut found,
                    )?;
                } else if rel.ends_with(".contracts.hpp") {
                    let verified =
                        verify_sidecar_and_adjacent_source(repo_root, sidecar_root, &rel)?;
                    found.insert(rel, verified);
                } else {
                    let sidecar_rel = format!("{rel}.contracts.hpp");
                    let verified =
                        verify_sidecar_and_adjacent_source(repo_root, sidecar_root, &sidecar_rel)?;
                    found.insert(sidecar_rel, verified);
                }
            } else if !rel.ends_with(".contracts.hpp") {
                // Allow passing an upstream source file path (e.g. `io_uring/io_uring.c`)
                // and resolve its overlay sidecar `<sidecar_root>/<rel>.contracts.hpp`.
                let sidecar_rel = format!("{rel}.contracts.hpp");
                let verified =
                    verify_sidecar_and_adjacent_source(repo_root, sidecar_root, &sidecar_rel)?;
                found.insert(sidecar_rel, verified);
            } else {
                return Err(SidecarError::Integrity {
                    path: rel,
                    message: "path not found or unreadable".to_string(),
                });
            }
        }
    } else {
        for root_rel in &opts.source_roots {
            if !is_normalized_relpath(root_rel) {
                return Err(SidecarError::Integrity {
                    path: root_rel.clone(),
                    message: "source root must be a normalized relative path".to_string(),
                });
            }
            let sub_path = strict_contained_path(sidecar_root, root_rel)?;
            match fs::symlink_metadata(&sub_path) {
                Ok(m) if m.file_type().is_symlink() => {
                    return Err(SidecarError::Integrity {
                        path: root_rel.clone(),
                        message: "refusing symlinked source root".to_string(),
                    });
                }
                Ok(_) => {
                    walk_dir_fail_closed(
                        repo_root,
                        sidecar_root,
                        root_rel,
                        &opts.exclude_prefixes,
                        &mut found,
                    )?;
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => {
                    return Err(SidecarError::Integrity {
                        path: root_rel.clone(),
                        message: format!("failed to stat source root: {e}"),
                    });
                }
            }
        }
    }

    Ok(found.into_iter().collect())
}

/// Result of parsing a single discovered sidecar file.
pub enum ParsedSidecarOutcome {
    Parsed(SidecarFile),
    ParseError {
        relpath: String,
        line: usize,
        message: String,
    },
}

/// Discover and parse all sidecars in parallel using `rayon`, returning integrity
/// errors immediately (`Err`) while collecting per-file parse errors as structured
/// outcomes so `contracts lint` can report all syntax/binding diagnostics together.
pub fn discover_and_parse_parallel(
    repo_root: &Path,
    opts: &ScanOptions,
) -> Result<Vec<ParsedSidecarOutcome>, SidecarError> {
    let discovered = discover_sidecars(repo_root, opts)?;

    parse_discovered(&discovered)
}

/// Parse lint inputs from an already-discovered full sidecar list, partitioning
/// into `selected` (matching `selected_relpaths`) and `other` (context-only type
/// declarations) without repeating the full source-root filesystem walk.
pub fn parse_lint_inputs_from_discovered(
    discovered: &[(String, PathBuf)],
    selected_relpaths: &BTreeSet<String>,
) -> Result<(Vec<ParsedSidecarOutcome>, Vec<SidecarFile>), SidecarError> {
    if selected_relpaths.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }

    let mut selected = Vec::with_capacity(selected_relpaths.len());
    let mut other = Vec::with_capacity(discovered.len().saturating_sub(selected_relpaths.len()));
    for entry in discovered {
        if selected_relpaths.contains(&entry.0) {
            selected.push(entry.clone());
        } else {
            other.push(entry.clone());
        }
    }

    if selected.len() != selected_relpaths.len() {
        let missing = selected_relpaths
            .iter()
            .find(|rel| discovered.iter().all(|(drel, _)| drel != *rel))
            .cloned()
            .unwrap_or_default();
        return Err(SidecarError::Integrity {
            path: missing,
            message: "selected sidecar not found in discovered sidecar list".to_string(),
        });
    }

    let outcomes = parse_discovered(&selected)?;
    if other.is_empty() {
        return Ok((outcomes, Vec::new()));
    }

    let context = map_discovered(&other, |item| match item {
        ParsedSidecarOutcome::Parsed(mut sc) if !sc.type_blocks.is_empty() => {
            sc.target_blocks = Vec::new();
            Some(sc)
        }
        _ => None,
    })?
    .into_iter()
    .flatten()
    .collect();
    Ok((outcomes, context))
}

/// Parse selected files and collect type declarations from the other
/// configured roots. Context files are fully parsed before discarding their
/// target blocks. Only selected files contribute targets or diagnostics.
/// A malformed context file supplies no predicates. Integrity errors still
/// stop discovery, and missing declarations still fail at their use sites.
pub fn discover_lint_inputs(
    repo_root: &Path,
    opts: &ScanOptions,
) -> Result<(Vec<ParsedSidecarOutcome>, Vec<SidecarFile>), SidecarError> {
    let selected = discover_sidecars(repo_root, opts)?;
    let outcomes = parse_discovered(&selected)?;
    if opts.paths.is_empty() || selected.is_empty() {
        return Ok((outcomes, Vec::new()));
    }
    let mut all = opts.clone();
    all.paths.clear();
    let mut other = discover_sidecars(repo_root, &all)?;
    other.retain(|(rel, _)| selected.binary_search_by(|(path, _)| path.cmp(rel)).is_err());
    let context = map_discovered(&other, |item| match item {
        ParsedSidecarOutcome::Parsed(mut sc) if !sc.type_blocks.is_empty() => {
            sc.target_blocks = Vec::new();
            Some(sc)
        }
        _ => None,
    })?
    .into_iter()
    .flatten()
    .collect();
    Ok((outcomes, context))
}

fn parse_discovered(
    discovered: &[(String, PathBuf)],
) -> Result<Vec<ParsedSidecarOutcome>, SidecarError> {
    map_discovered(discovered, std::convert::identity)
}

// Rayon preserves the discovery order. Collect before propagating errors so
// an integrity failure still takes precedence over syntax diagnostics.
fn map_discovered<T: Send>(
    discovered: &[(String, PathBuf)],
    finish: impl Fn(ParsedSidecarOutcome) -> T + Sync,
) -> Result<Vec<T>, SidecarError> {
    let results: Vec<Result<T, SidecarError>> = discovered
        .par_iter()
        .map(|(rel, full_path)| {
            let text = read_regular_to_string(full_path)?;
            parse_input(rel, &text).map(&finish)
        })
        .collect();
    results.into_iter().collect()
}

fn parse_input(rel: &str, text: &str) -> Result<ParsedSidecarOutcome, SidecarError> {
    match parse_sidecar_str(rel, text, rel.strip_suffix(".contracts.hpp")) {
        Ok(parsed) => Ok(ParsedSidecarOutcome::Parsed(parsed)),
        Err(SidecarError::Parse { file, line, message }) => {
            Ok(ParsedSidecarOutcome::ParseError { relpath: file, line, message })
        }
        Err(other) => Err(other),
    }
}

/// Share the first successful parse within a batch of strict scans. Each
/// request still discovers paths, checks adjacent sources and reads every file.
#[derive(Default)]
pub struct ScanCache {
    first: OnceLock<(Vec<String>, Arc<Vec<SidecarFile>>)>,
}

impl ScanCache {
    pub fn scan_files(
        &self,
        repo_root: &Path,
        opts: &ScanOptions,
    ) -> Result<Arc<Vec<SidecarFile>>, SidecarError> {
        let discovered = discover_sidecars(repo_root, opts)?;
        let inputs: Vec<_> = discovered
            .par_iter()
            .map(|(_, path)| read_regular_to_string(path))
            .collect();
        if let Some((texts, files)) = self.first.get() {
            // The relative path also determines the expected source path.
            if files.len() == discovered.len()
                && files.iter().zip(&discovered).all(|(file, (rel, _))| file.relpath == *rel)
                && texts.iter().zip(&inputs).all(|(old, new)| new.as_ref().is_ok_and(|s| s == old))
            {
                return Ok(Arc::clone(files));
            }
        }

        // Parse the bytes we actually compared. As in scan_files, collect all
        // read and integrity errors in discovery order before syntax errors.
        let outcomes: Vec<Result<_, SidecarError>> = discovered
            .par_iter()
            .zip(inputs)
            .map(|((rel, _), input)| {
                let text = input?;
                let outcome = parse_input(rel, &text)?;
                Ok((text, outcome))
            })
            .collect();
        let mut texts = Vec::with_capacity(outcomes.len());
        let mut files = Vec::with_capacity(outcomes.len());
        for result in outcomes {
            let (text, outcome) = result?;
            texts.push(text);
            files.push(parsed(outcome));
        }
        let files = Arc::new(files.into_iter().collect::<Result<Vec<_>, _>>()?);
        // Concurrent cold scans may differ. Return our own result even if a
        // different worker was first to publish.
        let _ = self.first.set((texts, Arc::clone(&files)));
        Ok(files)
    }
}

struct FileSummary {
    file: FileBacklog,
    profiles: BTreeSet<String>,
    pending: Vec<PendingTarget>,
}

fn summarize(sc: &SidecarFile) -> FileSummary {
    let subsystem = subsystem_for_relpath(&sc.source_relpath);
    let mut profiles = BTreeSet::new();
    let mut pending = Vec::new();
    for tgt in &sc.target_blocks {
        profiles.extend(tgt.effective_profiles.iter().map(String::as_str));
        match tgt.status {
            AnnotationStatus::Ready => {}
            AnnotationStatus::Pending => pending.push(PendingTarget {
                sidecar: sc.relpath.clone(),
                source_file: sc.source_relpath.clone(),
                line: tgt.bind.owner.line,
                target_id: tgt.bind.id.clone(),
                qualified_name: tgt.qualified_name.clone(),
                selector: tgt.selector.clone(),
                subsystem: subsystem.clone(),
                profiles: tgt.effective_profiles.clone(),
            }),
        }
    }
    FileSummary {
        file: FileBacklog {
            sidecar: sc.relpath.clone(),
            source_file: sc.source_relpath.clone(),
            subsystem,
            type_blocks: sc.type_blocks.len(),
            total_targets: sc.target_blocks.len(),
            ready: sc.target_blocks.len() - pending.len(),
            pending: pending.len(),
            proved: 0,
        },
        profiles: profiles.into_iter().map(str::to_owned).collect(),
        pending,
    }
}

/// Aggregate a slice of parsed sidecars into a deterministic backlog.
pub fn aggregate_backlog(repo_root: &Path, sidecars: &[SidecarFile]) -> Result<BacklogReport, SidecarError> {
    aggregate(repo_root, sidecars.iter().map(summarize))
}

fn aggregate(
    repo_root: &Path,
    summaries: impl Iterator<Item = FileSummary>,
) -> Result<BacklogReport, SidecarError> {
    let mut ready = 0usize;
    let mut type_blocks = 0usize;
    let mut sidecars_with_targets = 0usize;
    let mut bound_profiles = BTreeSet::new();
    let mut subsystems: BTreeMap<String, SubsystemBacklog> = BTreeMap::new();
    let mut files = Vec::with_capacity(summaries.size_hint().0);
    let mut pending_targets = Vec::new();
    for summary in summaries {
        let file = summary.file;
        let has_targets = usize::from(file.total_targets != 0);
        let sub = subsystems.entry(file.subsystem.clone()).or_default();
        sub.sidecar_files += 1;
        sub.sidecars_with_targets += has_targets;
        sub.type_blocks += file.type_blocks;
        sub.ready += file.ready;
        sub.pending += file.pending;
        sub.total_targets += file.total_targets;
        sidecars_with_targets += has_targets;
        ready += file.ready;
        type_blocks += file.type_blocks;
        bound_profiles.extend(summary.profiles);
        pending_targets.extend(summary.pending);
        files.push(file);
    }
    let pending = pending_targets.len();
    let bound_profiles_vec: Vec<String> = bound_profiles.into_iter().collect();
    #[derive(Serialize)]
    struct Inventory<'a> {
        sidecar_files: usize,
        sidecars_with_targets: usize,
        type_blocks: usize,
        total_targets: usize,
        ready: usize,
        pending: usize,
        proved: usize,
        proof_status: ProofStatus,
        bound_profiles: &'a [String],
        subsystems: &'a BTreeMap<String, SubsystemBacklog>,
        pending_targets: &'a [PendingTarget],
    }
    let summary_for_hash = Inventory {
        sidecar_files: files.len(),
        sidecars_with_targets,
        type_blocks,
        total_targets: ready + pending,
        ready,
        pending,
        proved: 0,
        proof_status: ProofStatus::Unproved,
        bound_profiles: &bound_profiles_vec,
        subsystems: &subsystems,
        pending_targets: &pending_targets,
    };
    let inventory_sha256 = canonical_json_sha256(&summary_for_hash)?;

    Ok(BacklogReport {
        schema_version: 1,
        kind: "sidecar-backlog".to_string(),
        source_root: repo_root.display().to_string(),
        sidecar_files: files.len(),
        sidecars_with_targets,
        type_blocks,
        total_targets: ready + pending,
        ready,
        pending,
        proved: 0,
        proof_status: ProofStatus::Unproved,
        bound_profiles: bound_profiles_vec,
        subsystems,
        files,
        pending_targets,
        inventory_sha256,
    })
}

/// Parse all discovered files strictly, without building a backlog report.
pub fn scan_files(repo_root: &Path, opts: &ScanOptions) -> Result<Vec<SidecarFile>, SidecarError> {
    let files: Vec<SidecarFile> = discover_and_parse_parallel(repo_root, opts)?
        .into_iter()
        .map(parsed)
        .collect::<Result<Vec<_>, _>>()?;
    if opts.sidecar_root.as_deref().is_some_and(|sr| sr != repo_root) {
        verify_overlay_sidecar_bindings(repo_root, &files)?;
    }
    Ok(files)
}

/// Fail closed if any target block in an external `--contracts-dir` overlay sidecar
/// detaches from its upstream source file (missing owner file or out-of-range line/offset).
fn verify_overlay_sidecar_bindings(
    repo_root: &Path,
    sidecars: &[SidecarFile],
) -> Result<(), SidecarError> {
    let mut file_stats: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for sc in sidecars {
        for tgt in &sc.target_blocks {
            let owner_file = &tgt.bind.owner.file;
            let (line_count, byte_len) = match file_stats.get(owner_file) {
                Some(&stats) => stats,
                None => {
                    let path = strict_contained_path(repo_root, owner_file)?;
                    let content = read_regular_to_string(&path)?;
                    let stats = (content.lines().count(), content.len());
                    file_stats.insert(owner_file.clone(), stats);
                    stats
                }
            };
            if tgt.bind.owner.line == 0 || tgt.bind.owner.line > line_count {
                return Err(SidecarError::Integrity {
                    path: sc.relpath.clone(),
                    message: format!(
                        "detached overlay sidecar target `{}`: owner line {} outside `{}` ({} lines)",
                        tgt.qualified_name, tgt.bind.owner.line, owner_file, line_count
                    ),
                });
            }
            if let Some(offset) = tgt.bind.owner.offset {
                if offset >= byte_len as u64 {
                    return Err(SidecarError::Integrity {
                        path: sc.relpath.clone(),
                        message: format!(
                            "detached overlay sidecar target `{}`: owner byte offset {} outside `{}` ({} bytes)",
                            tgt.qualified_name, offset, owner_file, byte_len
                        ),
                    });
                }
            }
        }
    }
    Ok(())
}

/// Scan and parse all sidecars in parallel, failing closed on ANY integrity or parse error,
/// and return `(parsed_sidecars, backlog_report)`.
pub fn scan_and_parse(
    repo_root: &Path,
    opts: &ScanOptions,
) -> Result<(Vec<SidecarFile>, BacklogReport), SidecarError> {
    let sidecars = scan_files(repo_root, opts)?;
    let report = aggregate_backlog(repo_root, &sidecars)?;
    Ok((sidecars, report))
}

fn parsed(outcome: ParsedSidecarOutcome) -> Result<SidecarFile, SidecarError> {
    match outcome {
        ParsedSidecarOutcome::Parsed(sc) => Ok(sc),
        ParsedSidecarOutcome::ParseError { relpath, line, message } => {
            Err(SidecarError::Parse { file: relpath, line, message })
        }
    }
}

/// Validate every sidecar, retaining only the per-file summaries. The
/// parser and its allocations stay local to each worker.
pub fn scan_repository(repo_root: &Path, opts: &ScanOptions) -> Result<BacklogReport, SidecarError> {
    let discovered = discover_sidecars(repo_root, opts)?;
    let summaries = map_discovered(&discovered, |outcome| {
        parsed(outcome).map(|sc| summarize(&sc))
    })?.into_iter().collect::<Result<Vec<_>, _>>()?;
    aggregate(repo_root, summaries.into_iter())
}
