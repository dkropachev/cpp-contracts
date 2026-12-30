//! Constructive `seplogic` cache isolation and overlay builder (Issue #18, #321).
//!
//! Derives verbatim constructive subsets of the three upstream `seplogic`
//! modules that declare unused classical lemmas (`seplogic.Ra.IProd`,
//! `seplogic.Ra.Constructions.Opt`, `seplogic.Ra.Share.Defs.PosShare`), compiles
//! them with `antt check`, inspects their `.oantt` headers/bodies, verifies
//! the overlay cache with `antt-core --kernel both` (ZERO `--allow-axioms`,
//! ZERO `--allow-holes`), materializes multi-cache transitive closures without
//! mutating upstream/Bazel caches, and re-verifies isolation receipts on disk
//! fail-closed.

use contracts_schema::{
    atomic_write_text, canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string,
    reject_symlink_ancestors, sha256_file, strict_contained_path, to_pretty_canonical_json_string,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use crate::auditor::{
    derive_constructive_seplogic_module, upstream_seplogic_relpath, UPSTREAM_AXIOM_MODULES,
};
use crate::error::AnTTError;
use crate::oantt::{
    inspect_clean_oantt_file, inspect_oantt_cache_dir, inspect_oantt_file, OanttInfo,
};
use crate::parser::{
    parse_antt_check_output, parse_antt_core_output, validate_no_forbidden_flags,
};
use crate::runner::{run_process_with_timeout, AnTTToolchain};

/// Canonical kind string for a constructive `seplogic` cache isolation receipt.
pub const ISOLATION_KIND: &str = "constructive-seplogic-cache-isolation";

/// Schema version for `ConstructiveIsolationRecord`.
pub const ISOLATION_SCHEMA_VERSION: u32 = 1;

/// Classical axiom and omitted items metadata for one upstream `seplogic` module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmittedClassicalItems {
    pub axiom: String,
    pub omitted_items: Vec<String>,
}

/// Return the pinned classical axiom and omitted items for a replaced `seplogic` module.
pub fn omitted_classical_items(module_name: &str) -> Option<OmittedClassicalItems> {
    match module_name {
        "seplogic.Ra.IProd" => Some(OmittedClassicalItems {
            axiom: "Prim.Axiom.ac".to_string(),
            omitted_items: vec![
                "seplogic.Ra.IProd.le_iff".to_string(),
                "seplogic.Ra.IProd.LocalUpd-pointwise".to_string(),
                "downstream classical IProd section starting at `mod _ (Iset : IsSet I) where`"
                    .to_string(),
            ],
        }),
        "seplogic.Ra.Constructions.Opt" => Some(OmittedClassicalItems {
            axiom: "Prim.Axiom.lem".to_string(),
            omitted_items: vec![
                "seplogic.Ra.Constructions.Opt.inst_ra".to_string(),
                "seplogic.Ra.Constructions.Opt.inst_ura".to_string(),
                "seplogic.Ra.Constructions.Opt.ura".to_string(),
                "seplogic.Ra.Constructions.Opt.ucore-none".to_string(),
            ],
        }),
        "seplogic.Ra.Share.Defs.PosShare" => Some(OmittedClassicalItems {
            axiom: "Prim.Axiom.lem".to_string(),
            omitted_items: vec!["seplogic.Ra.Share.Defs.PosShare.le_iff_le".to_string()],
        }),
        _ => None,
    }
}

/// Recorded invocation metadata for an overlay elaboration or dual-kernel check.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OverlayCommandCheck {
    pub status: String,
    pub exit_code: i32,
    pub command: Vec<String>,
    pub log_path: PathBuf,
    pub log_sha256: String,
}

/// Record for one constructively derived upstream `seplogic` module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstructiveModuleRecord {
    pub module_name: String,
    pub relative_path: String,
    pub upstream_file: PathBuf,
    pub upstream_sha256: String,
    pub derived_file: PathBuf,
    pub derived_sha256: String,
    pub oantt_path: PathBuf,
    pub oantt_sha256: String,
    pub oantt_digest: String,
    pub axiom: String,
    pub omitted_items: Vec<String>,
}

/// Receipt for a dual-kernel-verified constructive `seplogic` overlay cache.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstructiveOverlayReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub allow_axioms_used: bool,
    pub allow_holes_used: bool,
    pub antt_root: PathBuf,
    pub upstream_project_file: PathBuf,
    pub upstream_project_sha256: String,
    pub derived_project_file: PathBuf,
    pub derived_project_sha256: String,
    pub overlay_cache_dir: PathBuf,
    pub modules: BTreeMap<String, ConstructiveModuleRecord>,
    pub elaboration_check: OverlayCommandCheck,
    pub overlay_kernel_check: OverlayCommandCheck,
    pub overlay_items_checked: u64,
    pub fingerprint: String,
}

/// One materialized `.oantt` file in the isolated `constructive-logic` cache.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MaterializedCacheFile {
    pub module: String,
    pub sha256: String,
    pub replaced: bool,
    pub source_file: PathBuf,
}

/// Complete receipt for multi-cache constructive `seplogic` isolation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstructiveIsolationRecord {
    pub schema_version: u32,
    pub kind: String,
    pub allow_axioms_flags_used: bool,
    pub original_logic_cache: String,
    pub constructive_logic_cache: PathBuf,
    pub effective_caches: Vec<String>,
    pub overlay: ConstructiveOverlayReceipt,
    pub logic_module_count_original: usize,
    pub logic_module_count_reachable: usize,
    pub logic_module_count_pruned: usize,
    pub replaced_modules_in_closure: Vec<String>,
    pub pruned_axiom_modules: Vec<String>,
    pub materialized_files: BTreeMap<String, MaterializedCacheFile>,
    pub isolation_fingerprint: String,
}

/// Pinned executable binary identity for on-disk verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PinnedBinaryIdentity {
    pub file: PathBuf,
    pub sha256: Option<String>,
}

impl PinnedBinaryIdentity {
    pub fn path_only(file: PathBuf) -> Self {
        Self { file, sha256: None }
    }

    pub fn pinned(file: PathBuf, sha256: String) -> Self {
        Self {
            file,
            sha256: Some(sha256),
        }
    }
}

/// Parameters for fail-closed on-disk `verify_constructive_isolation`.
#[derive(Debug, Clone)]
pub struct IsolationVerifyOptions<'a> {
    pub root: &'a Path,
    pub original_caches: &'a [PathBuf],
    /// Must be supplied from a pinned tool binding — NEVER trusted from JSON.
    pub antt_root: &'a Path,
    pub pinned_antt_core: Option<&'a PinnedBinaryIdentity>,
    pub pinned_antt: Option<&'a PinnedBinaryIdentity>,
    pub expected_antt_library: Option<&'a BTreeMap<String, String>>,
}

fn require_non_symlink_dir(path: &Path, label: &str) -> Result<PathBuf, AnTTError> {
    if path.as_os_str().is_empty() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "{label} path is missing or invalid"
        )));
    }
    let meta = fs::symlink_metadata(path).map_err(|_| {
        AnTTError::ConstructiveIsolation(format!(
            "{label} is missing or indirect: `{}`",
            path.display()
        ))
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "{label} is missing or indirect: `{}`",
            path.display()
        )));
    }
    Ok(path.to_path_buf())
}

fn require_regular_file(path: &Path, label: &str) -> Result<PathBuf, AnTTError> {
    if path.as_os_str().is_empty() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "{label} path is missing or invalid"
        )));
    }
    let meta = fs::symlink_metadata(path).map_err(|_| {
        AnTTError::ConstructiveIsolation(format!(
            "{label} is missing or not a regular file: `{}`",
            path.display()
        ))
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "{label} is missing or not a regular file: `{}`",
            path.display()
        )));
    }
    Ok(path.to_path_buf())
}

fn require_no_symlink_components(
    base: &Path,
    target: &Path,
    label: &str,
) -> Result<PathBuf, AnTTError> {
    let base_resolved = fs::canonicalize(base).map_err(|source| AnTTError::Io {
        path: base.to_path_buf(),
        source,
    })?;
    let meta = fs::symlink_metadata(target).map_err(|_| {
        AnTTError::ConstructiveIsolation(format!("{label} does not exist: `{}`", target.display()))
    })?;
    if meta.file_type().is_symlink() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "{label} must not redirect through a symlink: `{}`",
            target.display()
        )));
    }

    let resolved = fs::canonicalize(target).map_err(|_| {
        AnTTError::ConstructiveIsolation(format!(
            "{label} escapes `{}`: `{}`",
            base.display(),
            target.display()
        ))
    })?;
    let rel = match target.strip_prefix(base) {
        Ok(r) => r.to_path_buf(),
        Err(_) => resolved
            .strip_prefix(&base_resolved)
            .map_err(|_| {
                AnTTError::ConstructiveIsolation(format!(
                    "{label} escapes `{}`: `{}`",
                    base.display(),
                    target.display()
                ))
            })?
            .to_path_buf(),
    };

    let mut current = base.to_path_buf();
    for part in rel.components() {
        current.push(part);
        let cmeta = fs::symlink_metadata(&current).map_err(|_| {
            AnTTError::ConstructiveIsolation(format!(
                "{label} missing path component: `{}`",
                current.display()
            ))
        })?;
        if cmeta.file_type().is_symlink() {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "{label} traverses symlink component: `{}`",
                current.display()
            )));
        }
    }
    if !resolved.starts_with(&base_resolved) {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "{label} escapes `{}`: `{}`",
            base_resolved.display(),
            target.display()
        )));
    }
    Ok(resolved)
}

/// Walk a cache directory with `followlinks=false` collecting `(rel_posix, path)` for
/// every `.oantt` file, skipping regular `records/` subdirectories and failing closed
/// on any symlinked directory (including symlinked `records/`) or symlinked `.oantt`.
fn iter_oantt_files(directory: &Path) -> Result<Vec<(PathBuf, PathBuf)>, AnTTError> {
    let base = require_non_symlink_dir(directory, "cache directory")?;
    let mut entries = Vec::new();
    let mut stack = vec![base.clone()];
    while let Some(dir) = stack.pop() {
        let mut children: Vec<_> = fs::read_dir(&dir)
            .map_err(|source| AnTTError::Io {
                path: dir.clone(),
                source,
            })?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|source| AnTTError::Io {
                path: dir.clone(),
                source,
            })?;
        children.sort_by_key(|e| e.file_name());

        for entry in children {
            let path = entry.path();
            let meta = fs::symlink_metadata(&path).map_err(|source| AnTTError::Io {
                path: path.clone(),
                source,
            })?;
            let name = entry.file_name();
            if meta.file_type().is_symlink() {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "cache directory must not contain symlinked entry: `{}`",
                    path.display()
                )));
            }
            if meta.file_type().is_dir() {
                if name == "records" {
                    continue;
                }
                stack.push(path);
            } else if path.extension().and_then(|s| s.to_str()) == Some("oantt") {
                if !meta.file_type().is_file() {
                    return Err(AnTTError::ConstructiveIsolation(format!(
                        "cache entry is not a regular file: `{}`",
                        path.display()
                    )));
                }
                let rel = path
                    .strip_prefix(&base)
                    .map_err(|_| {
                        AnTTError::ConstructiveIsolation(format!(
                            "cache entry escaped base: `{}`",
                            path.display()
                        ))
                    })?
                    .to_path_buf();
                entries.push((rel, path));
            }
        }
    }
    entries.sort_by_key(|a| path_to_posix(&a.0));
    Ok(entries)
}

fn path_to_posix(path: &Path) -> String {
    path.components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

/// Return `true` if any cache in `caches` (relative to `root` or absolute) contains
/// any of the three pinned classical `seplogic` modules.
///
/// Fails closed on symlinked cache directories, symlinked subdirectories (including
/// `records/`), or non-regular `.oantt` entries.
pub fn has_upstream_axiom_modules(root: &Path, caches: &[PathBuf]) -> Result<bool, AnTTError> {
    if caches.is_empty() {
        return Ok(false);
    }
    let target_names: BTreeSet<String> = UPSTREAM_AXIOM_MODULES
        .iter()
        .map(|m| format!("{m}.oantt"))
        .collect();
    let target_mods: BTreeSet<&str> = UPSTREAM_AXIOM_MODULES.iter().copied().collect();

    for rel_cache in caches {
        let cache_dir = if rel_cache.is_absolute() {
            rel_cache.clone()
        } else {
            root.join(rel_cache)
        };
        match fs::symlink_metadata(&cache_dir) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(AnTTError::ConstructiveIsolation(format!(
                        "cache directory must not redirect through a symlink: `{}`",
                        cache_dir.display()
                    )));
                }
                if !meta.file_type().is_dir() {
                    return Err(AnTTError::ConstructiveIsolation(format!(
                        "cache path is not a directory: `{}`",
                        cache_dir.display()
                    )));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(source) => {
                return Err(AnTTError::Io {
                    path: cache_dir,
                    source,
                });
            }
        }

        for (_, fpath) in iter_oantt_files(&cache_dir)? {
            let fname = fpath
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or_default();
            if target_names.contains(fname) {
                return Ok(true);
            }
            if fname.starts_with("seplogic.") {
                let info = inspect_oantt_file(&fpath)?;
                if target_mods.contains(info.module.as_str()) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

fn canonical_seplogic_project_json(
    upstream_project_path: &Path,
    canonical_antt_root: &Path,
) -> Result<String, AnTTError> {
    let raw_proj: serde_json::Value =
        serde_json::from_str(&read_regular_to_string(upstream_project_path)?)?;
    let mut proj_map = raw_proj.as_object().cloned().ok_or_else(|| {
        AnTTError::ConstructiveIsolation(
            "upstream seplogic antt-project.json must be a JSON object".to_string(),
        )
    })?;
    if proj_map.get("name").and_then(|v| v.as_str()) != Some("seplogic") {
        return Err(AnTTError::ConstructiveIsolation(
            "unexpected upstream seplogic antt-project.json name".to_string(),
        ));
    }
    proj_map.remove("axioms");
    let lib_dir = fs::canonicalize(canonical_antt_root.join("lib")).map_err(|source| {
        AnTTError::Io {
            path: canonical_antt_root.join("lib"),
            source,
        }
    })?;
    let collections_dir = fs::canonicalize(canonical_antt_root.join("port").join("collections"))
        .map_err(|source| AnTTError::Io {
            path: canonical_antt_root.join("port").join("collections"),
            source,
        })?;
    let mut mounts = serde_json::Map::new();
    mounts.insert(
        "std".to_string(),
        serde_json::Value::String(lib_dir.display().to_string()),
    );
    mounts.insert(
        "collections".to_string(),
        serde_json::Value::String(collections_dir.display().to_string()),
    );
    proj_map.insert("mounts".to_string(), serde_json::Value::Object(mounts));
    Ok(to_pretty_canonical_json_string(&proj_map)?)
}

fn copy_seplogic_tree_contained(
    src: &Path,
    dst: &Path,
    canonical_antt_root: &Path,
) -> Result<(), AnTTError> {
    fs::create_dir_all(dst).map_err(|source| AnTTError::Io {
        path: dst.to_path_buf(),
        source,
    })?;
    for entry in fs::read_dir(src).map_err(|source| AnTTError::Io {
        path: src.to_path_buf(),
        source,
    })? {
        let entry = entry.map_err(|source| AnTTError::Io {
            path: src.to_path_buf(),
            source,
        })?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|source| AnTTError::Io {
            path: path.clone(),
            source,
        })?;
        let target = dst.join(entry.file_name());
        if meta.file_type().is_symlink() {
            // Upstream pinned `antt/port/seplogic` may contain internal symlinks to regular
            // files strictly inside `antt_root`. Verify containment fail-closed and materialize
            // as a regular non-symlink file.
            let resolved = fs::canonicalize(&path).map_err(|_| {
                AnTTError::ConstructiveIsolation(format!(
                    "broken symlink in upstream seplogic tree: `{}`",
                    path.display()
                ))
            })?;
            if !resolved.starts_with(canonical_antt_root) || !resolved.is_file() {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "escaping or non-regular symlink in upstream seplogic tree: `{}` -> `{}`",
                    path.display(),
                    resolved.display()
                )));
            }
            fs::copy(&resolved, &target).map_err(|source| AnTTError::Io {
                path: target,
                source,
            })?;
        } else if meta.file_type().is_dir() {
            copy_seplogic_tree_contained(&path, &target, canonical_antt_root)?;
        } else if meta.file_type().is_file() {
            fs::copy(&path, &target).map_err(|source| AnTTError::Io {
                path: target,
                source,
            })?;
        }
    }
    Ok(())
}

fn take_overlay_module(
    cache: &Path,
    module: &str,
    inspected: &mut BTreeMap<String, OanttInfo>,
) -> Result<(PathBuf, OanttInfo), AnTTError> {
    let filename = format!("{module}.oantt");
    let path = cache.join(&filename);
    // A file can change while the cache walk inspects other entries. Stream its
    // live hash before reusing the parsed header and cleanliness checks.
    let live_sha256 = sha256_file(&path)?;
    let info = inspected
        .remove(&filename)
        .ok_or_else(|| AnTTError::InvalidOantt {
            path: path.clone(),
            reason: "required constructive artifact absent from cache inspection".into(),
        })?;
    if live_sha256 != info.file_sha256 {
        return Err(AnTTError::InvalidOantt {
            path,
            reason: "constructive artifact changed during cache inspection".into(),
        });
    }
    if info.module != module || info.is_part {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "compiled constructive artifact header mismatch for `{module}`"
        )));
    }
    Ok((path, info))
}

/// Build and dual-kernel-verify the constructive `seplogic` overlay cache in `output_dir`.
///
/// Requires `output_dir` to not already exist (fresh directory).
pub fn build_constructive_seplogic_overlay(
    toolchain: &AnTTToolchain,
    output_dir: &Path,
) -> Result<ConstructiveOverlayReceipt, AnTTError> {
    reject_symlink_ancestors(&toolchain.antt_root, None)?;
    reject_symlink_ancestors(output_dir, None)?;
    if fs::symlink_metadata(output_dir).is_ok() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "output directory `{}` already exists; overlay requires a fresh directory",
            output_dir.display()
        )));
    }

    let canonical_antt_root =
        fs::canonicalize(&toolchain.antt_root).map_err(|source| AnTTError::Io {
            path: toolchain.antt_root.clone(),
            source,
        })?;
    let upstream_sep = canonical_antt_root.join("port").join("seplogic");
    if !upstream_sep.is_dir() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "pinned upstream seplogic directory missing: `{}`",
            upstream_sep.display()
        )));
    }

    fs::create_dir_all(output_dir).map_err(|source| AnTTError::Io {
        path: output_dir.to_path_buf(),
        source,
    })?;
    let canonical_output_dir = fs::canonicalize(output_dir).map_err(|source| AnTTError::Io {
        path: output_dir.to_path_buf(),
        source,
    })?;
    let seplogic_src = canonical_output_dir.join("seplogic-src");
    copy_seplogic_tree_contained(&upstream_sep, &seplogic_src, &canonical_antt_root)?;

    // Rewrite `antt-project.json` removing any `axioms` field and pointing mounts to pinned libs.
    let upstream_proj_path = require_regular_file(
        &upstream_sep.join("antt-project.json"),
        "upstream seplogic antt-project.json",
    )?;
    let upstream_project_sha256 = sha256_file(&upstream_proj_path)?;
    let derived_proj_text =
        canonical_seplogic_project_json(&upstream_proj_path, &canonical_antt_root)?;
    let derived_proj_path = seplogic_src.join("antt-project.json");
    atomic_write_text(&derived_proj_path, &derived_proj_text)?;
    let derived_project_sha256 = sha256_file(&derived_proj_path)?;

    // Derive verbatim constructive subsets of the 3 upstream classical modules.
    let mut derived_meta = BTreeMap::new();
    for module_name in UPSTREAM_AXIOM_MODULES {
        let rel = upstream_seplogic_relpath(module_name).ok_or_else(|| {
            AnTTError::ConstructiveIsolation(format!("missing relpath for `{module_name}`"))
        })?;
        let upstream_file = require_regular_file(&upstream_sep.join(rel), module_name)?;
        let upstream_text = read_regular_to_string(&upstream_file)?;
        let upstream_sha = sha256_file(&upstream_file)?;
        let derived_text = derive_constructive_seplogic_module(module_name, &upstream_text)?;
        let derived_file = seplogic_src.join(rel);
        atomic_write_text(&derived_file, &derived_text)?;
        let derived_sha = sha256_file(&derived_file)?;
        let omitted = omitted_classical_items(module_name).ok_or_else(|| {
            AnTTError::ConstructiveIsolation(format!(
                "missing omitted classical items metadata for `{module_name}`"
            ))
        })?;
        derived_meta.insert(
            module_name.to_string(),
            (
                rel.to_string(),
                upstream_file,
                upstream_sha,
                derived_file,
                derived_sha,
                omitted,
            ),
        );
    }

    let overlay_cache = canonical_output_dir.join("overlay-cache");
    fs::create_dir_all(&overlay_cache).map_err(|source| AnTTError::Io {
        path: overlay_cache.clone(),
        source,
    })?;

    // Minimal driver importing all three constructive modules.
    let driver_dir = canonical_output_dir.join("driver");
    fs::create_dir_all(driver_dir.join("src")).map_err(|source| AnTTError::Io {
        path: driver_dir.join("src"),
        source,
    })?;
    let driver_proj = serde_json::json!({
        "name": "ConstructiveSeplogicDriver",
        "mounts": {
            "seplogic": seplogic_src.display().to_string(),
            "std": fs::canonicalize(canonical_antt_root.join("lib")).map_err(|source| AnTTError::Io {
                path: canonical_antt_root.join("lib"),
                source,
            })?.display().to_string(),
            "collections": fs::canonicalize(canonical_antt_root.join("port").join("collections")).map_err(|source| AnTTError::Io {
                path: canonical_antt_root.join("port").join("collections"),
                source,
            })?.display().to_string(),
        }
    });
    atomic_write_text(
        &driver_dir.join("antt-project.json"),
        &to_pretty_canonical_json_string(&driver_proj)?,
    )?;
    let driver_src = driver_dir.join("src").join("Lib.antt");
    atomic_write_text(
        &driver_src,
        "use seplogic.Ra.IProd\n\
         use seplogic.Ra.Constructions.Opt\n\
         use seplogic.Ra.Share\n\
         from std.Bool use true\n\
         from std.Path use refl, ◌≡◌\n\
         pub overlay_driver_ok : true ≡ true\n\
         overlay_driver_ok = refl\n",
    )?;

    let timeout = Duration::from_secs(toolchain.timeout_secs.max(1));
    let jobs = toolchain.jobs.max(1).to_string();
    let canonical_antt_bin =
        fs::canonicalize(&toolchain.antt_bin).map_err(|source| AnTTError::Io {
            path: toolchain.antt_bin.clone(),
            source,
        })?;
    let canonical_core_bin =
        fs::canonicalize(&toolchain.antt_core_bin).map_err(|source| AnTTError::Io {
            path: toolchain.antt_core_bin.clone(),
            source,
        })?;

    // Compile overlay via `antt check` (zero --allow-axioms, zero --allow-holes).
    let elab_args = vec![
        "check".to_string(),
        "-j".to_string(),
        jobs.clone(),
        "src".to_string(),
    ];
    let elab_out = run_process_with_timeout(
        &canonical_antt_bin,
        &elab_args,
        &driver_dir,
        &[("ANTT_CACHE_DIR", overlay_cache.display().to_string())],
        timeout,
    )?;
    if elab_out.timed_out {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive seplogic elaboration timed out".to_string(),
        ));
    }
    parse_antt_check_output(elab_out.exit_code, &elab_out.stdout, &elab_out.stderr)?;
    let elab_log_path = canonical_output_dir.join("antt-check-constructive-seplogic.log");
    let elab_log_text = format!("{}{}", elab_out.stdout, elab_out.stderr);
    atomic_write_text(&elab_log_path, &elab_log_text)?;
    let elab_log_sha256 = sha256_file(&elab_log_path)?;
    let mut elab_full_cmd = vec![canonical_antt_bin.display().to_string()];
    elab_full_cmd.extend(elab_args);
    let elaboration_check = OverlayCommandCheck {
        status: "checked".to_string(),
        exit_code: elab_out.exit_code.unwrap_or(0),
        command: elab_full_cmd,
        log_path: elab_log_path,
        log_sha256: elab_log_sha256,
    };

    // Inspect EVERY `.oantt` in `overlay_cache` and verify the 3 derived modules.
    let mut inspected = inspect_oantt_cache_dir(&overlay_cache)?.modules;
    let mut modules = BTreeMap::new();
    for module_name in UPSTREAM_AXIOM_MODULES {
        let (oantt_path, info) = take_overlay_module(&overlay_cache, module_name, &mut inspected)?;
        let (rel, upstream_file, upstream_sha, derived_file, derived_sha, omitted) =
            derived_meta.remove(module_name).unwrap();
        modules.insert(
            module_name.to_string(),
            ConstructiveModuleRecord {
                module_name: module_name.to_string(),
                relative_path: rel,
                upstream_file,
                upstream_sha256: upstream_sha,
                derived_file,
                derived_sha256: derived_sha,
                oantt_path,
                oantt_sha256: info.file_sha256,
                oantt_digest: info.digest,
                axiom: omitted.axiom,
                omitted_items: omitted.omitted_items,
            },
        );
    }

    // Verify the ENTIRE overlay cache with `antt-core --kernel both` (ZERO --allow-axioms!).
    let core_args = vec![
        "--kernel".to_string(),
        "both".to_string(),
        "-j".to_string(),
        jobs,
        "--allow-native-ext".to_string(),
        "nat,list,char,string".to_string(),
        overlay_cache.display().to_string(),
    ];
    let core_out = run_process_with_timeout(
        &canonical_core_bin,
        &core_args,
        &canonical_output_dir,
        &[],
        timeout,
    )?;
    if core_out.timed_out {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive seplogic overlay dual-kernel check timed out".to_string(),
        ));
    }
    let core_summary = parse_antt_core_output(
        core_out.exit_code,
        &core_out.stdout,
        &core_out.stderr,
        &[],
        false,
    )?;
    let core_log_path = canonical_output_dir.join("overlay-antt-core.log");
    let core_log_text = if core_out.stderr.is_empty() {
        core_out.stdout.clone()
    } else {
        format!("{}{}", core_out.stdout, core_out.stderr)
    };
    atomic_write_text(&core_log_path, &core_log_text)?;
    let core_log_sha256 = sha256_file(&core_log_path)?;
    let mut core_full_cmd = vec![canonical_core_bin.display().to_string()];
    core_full_cmd.extend(core_args);
    let overlay_kernel_check = OverlayCommandCheck {
        status: "checked".to_string(),
        exit_code: core_out.exit_code.unwrap_or(0),
        command: core_full_cmd,
        log_path: core_log_path,
        log_sha256: core_log_sha256,
    };

    let mut receipt = ConstructiveOverlayReceipt {
        schema_version: 1,
        kind: "constructive-seplogic-overlay".to_string(),
        allow_axioms_used: false,
        allow_holes_used: false,
        antt_root: canonical_antt_root,
        upstream_project_file: upstream_proj_path,
        upstream_project_sha256,
        derived_project_file: derived_proj_path,
        derived_project_sha256,
        overlay_cache_dir: overlay_cache,
        modules,
        elaboration_check,
        overlay_kernel_check,
        overlay_items_checked: core_summary.items_checked,
        fingerprint: String::new(),
    };
    receipt.fingerprint = receipt.compute_fingerprint()?;
    Ok(receipt)
}

#[derive(Serialize)]
struct OverlayFingerprintPayload<'a> {
    allow_axioms_used: bool,
    allow_holes_used: bool,
    antt_root: &'a Path,
    derived_project_file: &'a Path,
    derived_project_sha256: &'a str,
    elaboration_check: &'a OverlayCommandCheck,
    kind: &'a str,
    modules: &'a BTreeMap<String, ConstructiveModuleRecord>,
    overlay_cache_dir: &'a Path,
    overlay_items_checked: u64,
    overlay_kernel_check: &'a OverlayCommandCheck,
    schema_version: u32,
    upstream_project_file: &'a Path,
    upstream_project_sha256: &'a str,
}

impl ConstructiveOverlayReceipt {
    pub fn compute_fingerprint(&self) -> Result<String, AnTTError> {
        let payload = OverlayFingerprintPayload {
            allow_axioms_used: self.allow_axioms_used,
            allow_holes_used: self.allow_holes_used,
            antt_root: &self.antt_root,
            derived_project_file: &self.derived_project_file,
            derived_project_sha256: &self.derived_project_sha256,
            elaboration_check: &self.elaboration_check,
            kind: &self.kind,
            modules: &self.modules,
            overlay_cache_dir: &self.overlay_cache_dir,
            overlay_items_checked: self.overlay_items_checked,
            overlay_kernel_check: &self.overlay_kernel_check,
            schema_version: self.schema_version,
            upstream_project_file: &self.upstream_project_file,
            upstream_project_sha256: &self.upstream_project_sha256,
        };
        Ok(canonical_json_sha256(&payload)?)
    }

    pub fn verify_integrity(&self) -> Result<(), AnTTError> {
        if self.schema_version != 1 || self.kind != "constructive-seplogic-overlay" {
            return Err(AnTTError::ConstructiveIsolation(
                "invalid constructive overlay receipt schema_version or kind".to_string(),
            ));
        }
        if self.allow_axioms_used || self.allow_holes_used {
            return Err(AnTTError::ConstructiveIsolation(
                "constructive overlay receipt must never allow axioms or holes".to_string(),
            ));
        }
        if self.overlay_items_checked == 0 {
            return Err(AnTTError::ConstructiveIsolation(
                "constructive overlay receipt has 0 items checked".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.upstream_project_sha256)
            || !is_valid_sha256_hex(&self.derived_project_sha256)
            || !is_valid_sha256_hex(&self.elaboration_check.log_sha256)
            || !is_valid_sha256_hex(&self.overlay_kernel_check.log_sha256)
        {
            return Err(AnTTError::ConstructiveIsolation(
                "constructive overlay receipt has invalid project or log SHA-256 digest"
                    .to_string(),
            ));
        }
        if self.modules.len() != UPSTREAM_AXIOM_MODULES.len() {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "constructive overlay must cover all {} upstream seplogic modules (found {})",
                UPSTREAM_AXIOM_MODULES.len(),
                self.modules.len()
            )));
        }
        for &required in &UPSTREAM_AXIOM_MODULES {
            let rec = self.modules.get(required).ok_or_else(|| {
                AnTTError::ConstructiveIsolation(format!(
                    "constructive overlay missing required module `{required}`"
                ))
            })?;
            if rec.module_name != required {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "constructive overlay module key `{required}` mismatches record `{}`",
                    rec.module_name
                )));
            }
            if !is_valid_sha256_hex(&rec.upstream_sha256)
                || !is_valid_sha256_hex(&rec.derived_sha256)
                || !is_valid_sha256_hex(&rec.oantt_sha256)
            {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "constructive overlay module `{required}` has invalid SHA-256 digest"
                )));
            }
        }
        if !is_valid_sha256_hex(&self.fingerprint) {
            return Err(AnTTError::ConstructiveIsolation(
                "constructive overlay fingerprint is not a valid SHA-256 hex digest".to_string(),
            ));
        }
        let expected = self.compute_fingerprint()?;
        if self.fingerprint != expected {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "constructive overlay fingerprint mismatch: expected `{expected}`, got `{}`",
                self.fingerprint
            )));
        }
        Ok(())
    }
}

#[derive(Serialize)]
struct IsolationFingerprintPayload<'a> {
    allow_axioms_flags_used: bool,
    constructive_logic_cache: &'a Path,
    effective_caches: &'a [String],
    kind: &'a str,
    logic_module_count_original: usize,
    logic_module_count_pruned: usize,
    logic_module_count_reachable: usize,
    materialized_files: &'a BTreeMap<String, MaterializedCacheFile>,
    original_logic_cache: &'a str,
    overlay: &'a ConstructiveOverlayReceipt,
    pruned_axiom_modules: &'a [String],
    replaced_modules_in_closure: &'a [String],
    schema_version: u32,
}

impl ConstructiveIsolationRecord {
    pub fn compute_fingerprint(&self) -> Result<String, AnTTError> {
        let payload = IsolationFingerprintPayload {
            allow_axioms_flags_used: self.allow_axioms_flags_used,
            constructive_logic_cache: &self.constructive_logic_cache,
            effective_caches: &self.effective_caches,
            kind: &self.kind,
            logic_module_count_original: self.logic_module_count_original,
            logic_module_count_pruned: self.logic_module_count_pruned,
            logic_module_count_reachable: self.logic_module_count_reachable,
            materialized_files: &self.materialized_files,
            original_logic_cache: &self.original_logic_cache,
            overlay: &self.overlay,
            pruned_axiom_modules: &self.pruned_axiom_modules,
            replaced_modules_in_closure: &self.replaced_modules_in_closure,
            schema_version: self.schema_version,
        };
        Ok(canonical_json_sha256(&payload)?)
    }
}

fn match_root_module(root_name: &str, known_modules: &BTreeSet<String>) -> Option<String> {
    let parts: Vec<&str> = root_name.split('.').collect();
    for len in (1..parts.len()).rev() {
        let candidate = parts[..len].join(".");
        if known_modules.contains(&candidate) {
            return Some(candidate);
        }
    }
    None
}

struct LogicCacheEntry {
    rel_path: PathBuf,
    source_path: PathBuf,
    imports: Vec<String>,
    saw: Vec<String>,
    replaced: bool,
}

/// Build an axiom-clean constructive cache view from a pre-verified overlay receipt
/// and ordered Bazel/AnTT cache list (`caches[0]` is the logic cache; `caches[1..]`
/// are downstream caches kept byte-for-byte identical).
///
/// Never mutates `root` or any directory in `caches`.
pub fn prepare_constructive_caches_with_overlay(
    root: &Path,
    caches: &[PathBuf],
    overlay: ConstructiveOverlayReceipt,
    output_dir: &Path,
    roots: &[String],
) -> Result<(Vec<String>, ConstructiveIsolationRecord), AnTTError> {
    if caches.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(
            "prepare_constructive_caches requires a nonempty ordered cache list".to_string(),
        ));
    }
    overlay.verify_integrity()?;
    reject_symlink_ancestors(root, None)?;
    reject_symlink_ancestors(output_dir, None)?;
    if fs::symlink_metadata(output_dir).is_ok() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "output directory `{}` already exists; constructive isolation requires a fresh directory",
            output_dir.display()
        )));
    }
    let root_path = fs::canonicalize(root).map_err(|source| AnTTError::Io {
        path: root.to_path_buf(),
        source,
    })?;
    fs::create_dir_all(output_dir).map_err(|source| AnTTError::Io {
        path: output_dir.to_path_buf(),
        source,
    })?;
    let canonical_output_dir = fs::canonicalize(output_dir).map_err(|source| AnTTError::Io {
        path: output_dir.to_path_buf(),
        source,
    })?;

    let replacements: BTreeMap<String, PathBuf> = overlay
        .modules
        .iter()
        .map(|(name, rec)| (name.clone(), rec.oantt_path.clone()))
        .collect();

    let logic_rel = &caches[0];
    let logic_raw = if logic_rel.is_absolute() {
        logic_rel.clone()
    } else {
        root_path.join(logic_rel)
    };
    let logic_dir =
        fs::canonicalize(require_non_symlink_dir(&logic_raw, "original logic cache")?).map_err(
            |source| AnTTError::Io {
                path: logic_raw,
                source,
            },
        )?;
    let downstream_rels: Vec<String> = caches[1..]
        .iter()
        .map(|p| p.display().to_string())
        .collect();

    // Fail closed if any downstream cache contains one of the three classical axiom modules.
    let mut downstream_deps = BTreeSet::new();
    for rel_cache in &caches[1..] {
        let raw_dir = if rel_cache.is_absolute() {
            rel_cache.clone()
        } else {
            root_path.join(rel_cache)
        };
        let cache_dir =
            fs::canonicalize(require_non_symlink_dir(&raw_dir, "downstream cache")?).map_err(
                |source| AnTTError::Io {
                    path: raw_dir,
                    source,
                },
            )?;
        for (_, oantt_path) in iter_oantt_files(&cache_dir)? {
            let hdr = inspect_oantt_file(&oantt_path)?;
            if replacements.contains_key(&hdr.module) {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "downstream cache `{}` unexpectedly contains upstream axiom module `{}`",
                    rel_cache.display(),
                    hdr.module
                )));
            }
            for dep in hdr.imports {
                downstream_deps.insert(dep);
            }
            for dep in hdr.saw {
                downstream_deps.insert(dep);
            }
        }
    }

    // Index all checked modules in `caches[0]`, preserving relative subpaths.
    let mut logic_index: BTreeMap<String, LogicCacheEntry> = BTreeMap::new();
    for (rel_path, oantt_path) in iter_oantt_files(&logic_dir)? {
        let hdr = inspect_oantt_file(&oantt_path)?;
        let mod_name = hdr.module.clone();
        if hdr.is_part {
            if replacements.contains_key(&mod_name) {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "replaced upstream axiom module unexpectedly has a part file: `{}`",
                    rel_path.display()
                )));
            }
            continue;
        }
        if logic_index.contains_key(&mod_name) {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "duplicate non-part checked module in logic cache: `{mod_name}` (`{}`)",
                rel_path.display()
            )));
        }
        if let Some(rep_path) = replacements.get(&mod_name) {
            let rep_hdr = inspect_clean_oantt_file(rep_path)?;
            let rep_fname = rep_path.file_name().ok_or_else(|| {
                AnTTError::ConstructiveIsolation(format!(
                    "replacement oantt path lacks file name: `{}`",
                    rep_path.display()
                ))
            })?;
            logic_index.insert(
                mod_name,
                LogicCacheEntry {
                    rel_path: PathBuf::from(rep_fname),
                    source_path: rep_path.clone(),
                    imports: rep_hdr.imports,
                    saw: rep_hdr.saw,
                    replaced: true,
                },
            );
        } else {
            logic_index.insert(
                mod_name,
                LogicCacheEntry {
                    rel_path,
                    source_path: oantt_path,
                    imports: hdr.imports,
                    saw: hdr.saw,
                    replaced: false,
                },
            );
        }
    }

    // Compute exact transitive `--@ import` / `--@ saw` closure in `caches[0]`.
    let known_modules: BTreeSet<String> = logic_index.keys().cloned().collect();
    let mut seeds = BTreeSet::new();
    for dep in &downstream_deps {
        if known_modules.contains(dep) {
            seeds.insert(dep.clone());
        }
    }
    for root_name in roots {
        if let Some(owner) = match_root_module(root_name, &known_modules) {
            seeds.insert(owner);
        }
    }
    if downstream_rels.is_empty() && seeds.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(
            "no reachable root modules identified for single-cache constructive isolation"
                .to_string(),
        ));
    }

    let mut reachable = BTreeSet::new();
    let mut stack: Vec<String> = seeds.into_iter().collect();
    while let Some(mod_name) = stack.pop() {
        if !reachable.insert(mod_name.clone()) {
            continue;
        }
        if let Some(entry) = logic_index.get(&mod_name) {
            for dep in entry.imports.iter().chain(entry.saw.iter()) {
                if logic_index.contains_key(dep) && !reachable.contains(dep) {
                    stack.push(dep.clone());
                }
            }
        }
    }

    let clean_logic = canonical_output_dir.join("constructive-logic");
    fs::create_dir(&clean_logic).map_err(|source| AnTTError::Io {
        path: clean_logic.clone(),
        source,
    })?;

    let mut materialized_files = BTreeMap::new();
    let mut replaced_modules_in_closure = Vec::new();
    for mod_name in &reachable {
        let entry = &logic_index[mod_name];
        let rel_posix = path_to_posix(&entry.rel_path);
        let dst = strict_contained_path(&clean_logic, &rel_posix)?;
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent).map_err(|source| AnTTError::Io {
                path: parent.to_path_buf(),
                source,
            })?;
        }
        fs::copy(&entry.source_path, &dst).map_err(|source| AnTTError::Io {
            path: dst.clone(),
            source,
        })?;
        let file_sha = sha256_file(&dst)?;
        let canonical_src = fs::canonicalize(&entry.source_path).map_err(|source| AnTTError::Io {
            path: entry.source_path.clone(),
            source,
        })?;
        materialized_files.insert(
            rel_posix,
            MaterializedCacheFile {
                module: mod_name.clone(),
                sha256: file_sha,
                replaced: entry.replaced,
                source_file: canonical_src,
            },
        );
        if entry.replaced {
            replaced_modules_in_closure.push(mod_name.clone());
        }
    }
    replaced_modules_in_closure.sort();

    let pruned_modules: BTreeSet<String> = known_modules.difference(&reachable).cloned().collect();
    let mut pruned_axiom_modules: Vec<String> = UPSTREAM_AXIOM_MODULES
        .iter()
        .filter(|m| pruned_modules.contains(**m))
        .map(|m| (*m).to_string())
        .collect();
    pruned_axiom_modules.sort();

    let canonical_clean_logic = fs::canonicalize(&clean_logic).map_err(|source| AnTTError::Io {
        path: clean_logic,
        source,
    })?;
    let mut effective_caches = vec![canonical_clean_logic.display().to_string()];
    effective_caches.extend(downstream_rels);

    let mut record = ConstructiveIsolationRecord {
        schema_version: ISOLATION_SCHEMA_VERSION,
        kind: ISOLATION_KIND.to_string(),
        allow_axioms_flags_used: false,
        original_logic_cache: logic_rel.display().to_string(),
        constructive_logic_cache: canonical_clean_logic,
        effective_caches: effective_caches.clone(),
        overlay,
        logic_module_count_original: logic_index.len(),
        logic_module_count_reachable: reachable.len(),
        logic_module_count_pruned: pruned_modules.len(),
        replaced_modules_in_closure,
        pruned_axiom_modules,
        materialized_files,
        isolation_fingerprint: String::new(),
    };
    record.isolation_fingerprint = record.compute_fingerprint()?;
    Ok((effective_caches, record))
}

/// Build the constructive `seplogic` overlay via `toolchain` and materialize an
/// axiom-clean multi-cache view in `output_dir`.
pub fn prepare_constructive_caches(
    root: &Path,
    caches: &[PathBuf],
    toolchain: &AnTTToolchain,
    output_dir: &Path,
    roots: &[String],
) -> Result<(Vec<String>, ConstructiveIsolationRecord), AnTTError> {
    if caches.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(
            "prepare_constructive_caches requires a nonempty ordered cache list".to_string(),
        ));
    }
    reject_symlink_ancestors(output_dir, None)?;
    if fs::symlink_metadata(output_dir).is_ok() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "output directory `{}` already exists; constructive isolation requires a fresh directory",
            output_dir.display()
        )));
    }
    let overlay_dir = output_dir.join("overlay");
    let overlay = build_constructive_seplogic_overlay(toolchain, &overlay_dir)?;
    // Materialize `constructive-logic` into `<output_dir>/closure`? Match Python layout
    // (`<output_dir>/overlay` and `<output_dir>/constructive-logic`) directly.
    prepare_constructive_caches_into_existing_parent(root, caches, overlay, output_dir, roots)
}

fn prepare_constructive_caches_into_existing_parent(
    root: &Path,
    caches: &[PathBuf],
    overlay: ConstructiveOverlayReceipt,
    output_dir: &Path,
    roots: &[String],
) -> Result<(Vec<String>, ConstructiveIsolationRecord), AnTTError> {
    let closure_parent = output_dir.join("isolation");
    prepare_constructive_caches_with_overlay(root, caches, overlay, &closure_parent, roots)
}

/// Walk EVERY entry under `clean_logic` fail-closed: zero symlinks, zero `records/`,
/// regular files only.
fn walk_clean_logic_all_entries(clean_logic: &Path) -> Result<BTreeMap<String, PathBuf>, AnTTError> {
    let base = require_non_symlink_dir(clean_logic, "constructive logic cache directory")?;
    let mut actual_files = BTreeMap::new();
    let mut stack = vec![base.clone()];
    while let Some(dir) = stack.pop() {
        let mut children: Vec<_> = fs::read_dir(&dir)
            .map_err(|source| AnTTError::Io {
                path: dir.clone(),
                source,
            })?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|source| AnTTError::Io {
                path: dir.clone(),
                source,
            })?;
        children.sort_by_key(|e| e.file_name());

        for entry in children {
            let path = entry.path();
            let meta = fs::symlink_metadata(&path).map_err(|source| AnTTError::Io {
                path: path.clone(),
                source,
            })?;
            if meta.file_type().is_symlink() {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "constructive logic cache contains symlinked entry: `{}`",
                    path.display()
                )));
            }
            if meta.file_type().is_dir() {
                if entry.file_name() == "records" {
                    return Err(AnTTError::ConstructiveIsolation(format!(
                        "constructive logic cache must not contain records directory: `{}`",
                        path.display()
                    )));
                }
                stack.push(path);
            } else if meta.file_type().is_file() {
                let rel = path
                    .strip_prefix(&base)
                    .map_err(|_| {
                        AnTTError::ConstructiveIsolation(format!(
                            "constructive logic cache entry escaped base: `{}`",
                            path.display()
                        ))
                    })?;
                actual_files.insert(path_to_posix(rel), path);
            } else {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "constructive logic cache contains non-regular entry: `{}`",
                    path.display()
                )));
            }
        }
    }
    Ok(actual_files)
}

fn verify_pinned_binary(
    command_exe: &str,
    pinned: Option<&PinnedBinaryIdentity>,
    label: &str,
) -> Result<(), AnTTError> {
    let Some(pinned) = pinned else {
        return Ok(());
    };
    let expected_reg = require_regular_file(&pinned.file, &format!("pinned {label}"))?;
    let expected_path = fs::canonicalize(&expected_reg).map_err(|source| AnTTError::Io {
        path: expected_reg,
        source,
    })?;
    if let Some(ref expected_sha) = pinned.sha256 {
        if !is_valid_sha256_hex(expected_sha) {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "pinned {label} identity has invalid SHA-256"
            )));
        }
        if sha256_file(&expected_path)? != *expected_sha {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "pinned {label} binary changed on disk"
            )));
        }
    }
    if command_exe.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "{label} command binary is missing or invalid"
        )));
    }
    let actual_path = fs::canonicalize(command_exe).map_err(|_| {
        AnTTError::ConstructiveIsolation(format!(
            "{label} command binary is missing or unresolvable: `{command_exe}`"
        ))
    })?;
    if actual_path != expected_path {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "{label} command binary disagrees with pinned binary: `{command_exe}`"
        )));
    }
    Ok(())
}

fn verify_antt_library(
    resolved_antt_root: &Path,
    expected_antt_library: &BTreeMap<String, String>,
) -> Result<(), AnTTError> {
    if expected_antt_library.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(
            "expected_antt_library must be a nonempty mapping".to_string(),
        ));
    }
    let lib_dir =
        require_non_symlink_dir(&resolved_antt_root.join("lib"), "pinned antt_root lib directory")?;
    let mut actual = BTreeMap::new();
    let mut stack = vec![lib_dir];
    while let Some(dir) = stack.pop() {
        let mut children: Vec<_> = fs::read_dir(&dir)
            .map_err(|source| AnTTError::Io {
                path: dir.clone(),
                source,
            })?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|source| AnTTError::Io {
                path: dir.clone(),
                source,
            })?;
        children.sort_by_key(|e| e.file_name());

        for entry in children {
            let path = entry.path();
            let meta = fs::symlink_metadata(&path).map_err(|source| AnTTError::Io {
                path: path.clone(),
                source,
            })?;
            if meta.file_type().is_dir() {
                if meta.file_type().is_symlink() {
                    return Err(AnTTError::ConstructiveIsolation(format!(
                        "symlinked directory inside antt_root/lib: `{}`",
                        path.display()
                    )));
                }
                stack.push(path);
            } else if meta.file_type().is_symlink() {
                let target = fs::canonicalize(&path).map_err(|_| {
                    AnTTError::ConstructiveIsolation(format!(
                        "broken symlink inside antt_root/lib: `{}`",
                        path.display()
                    ))
                })?;
                if !target.starts_with(resolved_antt_root) || !target.is_file() {
                    return Err(AnTTError::ConstructiveIsolation(format!(
                        "escaping or non-regular symlink inside antt_root/lib: `{}` -> `{}`",
                        path.display(),
                        target.display()
                    )));
                }
                if matches!(
                    path.extension().and_then(|s| s.to_str()),
                    Some("antt" | "json")
                ) {
                    let rel = path.strip_prefix(resolved_antt_root).map_err(|_| {
                        AnTTError::ConstructiveIsolation(format!(
                            "library file escaped antt_root: `{}`",
                            path.display()
                        ))
                    })?;
                    actual.insert(path_to_posix(rel), sha256_file(&target)?);
                }
            } else if meta.file_type().is_file()
                && matches!(
                    path.extension().and_then(|s| s.to_str()),
                    Some("antt" | "json")
                )
            {
                let rel = path.strip_prefix(resolved_antt_root).map_err(|_| {
                    AnTTError::ConstructiveIsolation(format!(
                        "library file escaped antt_root: `{}`",
                        path.display()
                    ))
                })?;
                actual.insert(path_to_posix(rel), sha256_file(&path)?);
            }
        }
    }
    if &actual != expected_antt_library {
        return Err(AnTTError::ConstructiveIsolation(
            "pinned antt_root/lib digests disagree with expected_antt_library".to_string(),
        ));
    }
    Ok(())
}

fn has_forbidden_overlay_flag(command: &[String]) -> bool {
    if validate_no_forbidden_flags(command).is_err() {
        return true;
    }
    command.iter().any(|w| {
        w == "--force"
            || w.starts_with("--force=")
            || w == "--interfaces"
            || w.starts_with("--interfaces=")
            || w == "--logic-axiom"
            || w.starts_with("--logic-axiom=")
            || w == "--trust"
            || w.starts_with("--trust=")
            || w.starts_with("--kernel=")
    })
}

fn verify_overlay_checks(
    overlay: &ConstructiveOverlayReceipt,
    overlay_cache: &Path,
    pinned_antt_core: Option<&PinnedBinaryIdentity>,
    pinned_antt: Option<&PinnedBinaryIdentity>,
) -> Result<(), AnTTError> {
    // 1. Verify driver elaboration check.
    let elab = &overlay.elaboration_check;
    if elab.status != "checked" || elab.exit_code != 0 {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay elaboration check did not pass cleanly".to_string(),
        ));
    }
    if elab.command.len() < 3
        || elab.command[1] != "check"
        || has_forbidden_overlay_flag(&elab.command)
    {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay elaboration invocation is malformed or uses forbidden flags"
                .to_string(),
        ));
    }
    verify_pinned_binary(&elab.command[0], pinned_antt, "antt")?;
    let elab_log = require_regular_file(&elab.log_path, "overlay elaboration log")?;
    if sha256_file(&elab_log)? != elab.log_sha256 {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay elaboration log changed".to_string(),
        ));
    }

    // 2. Verify dual-kernel overlay check.
    let core = &overlay.overlay_kernel_check;
    if core.status != "checked" || core.exit_code != 0 {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay dual-kernel check is missing, failed, or altered".to_string(),
        ));
    }
    let kernel_flag_count = core.command.iter().filter(|w| w.as_str() == "--kernel").count();
    if core.command.len() < 4 || has_forbidden_overlay_flag(&core.command) || kernel_flag_count != 1
    {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay kernel invocation is malformed or uses forbidden flags"
                .to_string(),
        ));
    }
    let kernel_idx = core
        .command
        .iter()
        .position(|w| w == "--kernel")
        .unwrap();
    if core.command.get(kernel_idx + 1).map(String::as_str) != Some("both") {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay kernel invocation must run `--kernel both`".to_string(),
        ));
    }
    verify_pinned_binary(&core.command[0], pinned_antt_core, "antt-core")?;
    let target_cache = require_non_symlink_dir(
        Path::new(core.command.last().unwrap()),
        "overlay kernel check target cache",
    )?;
    let target_canonical = fs::canonicalize(&target_cache).map_err(|source| AnTTError::Io {
        path: target_cache,
        source,
    })?;
    let overlay_canonical = fs::canonicalize(overlay_cache).map_err(|source| AnTTError::Io {
        path: overlay_cache.to_path_buf(),
        source,
    })?;
    if target_canonical != overlay_canonical {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay kernel check targeted a different cache directory".to_string(),
        ));
    }
    let core_log = require_regular_file(&core.log_path, "overlay kernel log")?;
    if sha256_file(&core_log)? != core.log_sha256 {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay kernel log changed".to_string(),
        ));
    }
    let core_text = read_regular_to_string(&core_log)?;
    let lines: Vec<&str> = core_text.lines().collect();
    let new_idx = lines.iter().position(|l| *l == "kernel: new");
    let proved_idx = lines.iter().position(|l| *l == "kernel: proved");
    let has_core_error = lines.iter().any(|l| l.starts_with("antt-core:"));
    if lines.last().copied() != Some("passed")
        || new_idx.is_none()
        || proved_idx.is_none()
        || new_idx >= proved_idx
        || has_core_error
    {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay kernel log lacks both clean phases or terminal passed"
                .to_string(),
        ));
    }
    Ok(())
}

/// Fail-closed freshness & on-disk integrity check of a `ConstructiveIsolationRecord`.
///
/// Mirrors `cpp_contracts/executable/constructive_logic.py::verify_constructive_isolation`.
/// `opts.antt_root` must be supplied from a pinned tool binding (never trusted from JSON).
pub fn verify_constructive_isolation(
    record: &ConstructiveIsolationRecord,
    opts: &IsolationVerifyOptions<'_>,
) -> Result<(), AnTTError> {
    if record.kind != ISOLATION_KIND || record.schema_version != ISOLATION_SCHEMA_VERSION {
        return Err(AnTTError::ConstructiveIsolation(
            "invalid constructive isolation record kind or schema version".to_string(),
        ));
    }
    if record.allow_axioms_flags_used {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive isolation must never use --allow-axioms".to_string(),
        ));
    }
    if !is_valid_sha256_hex(&record.isolation_fingerprint) {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive isolation fingerprint is not valid SHA-256 hex".to_string(),
        ));
    }
    let expected_fp = record.compute_fingerprint()?;
    if record.isolation_fingerprint != expected_fp {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive isolation fingerprint mismatch".to_string(),
        ));
    }
    if opts.original_caches.is_empty()
        || record.original_logic_cache != opts.original_caches[0].display().to_string()
    {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive isolation original logic cache disagrees with cache closure".to_string(),
        ));
    }

    let pinned_antt_root = require_non_symlink_dir(opts.antt_root, "pinned antt_root")?;
    let resolved_antt_root = fs::canonicalize(&pinned_antt_root).map_err(|source| AnTTError::Io {
        path: pinned_antt_root,
        source,
    })?;

    let overlay = &record.overlay;
    overlay.verify_integrity()?;
    if resolved_antt_root != overlay.antt_root {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive isolation antt_root differs from pinned tool root".to_string(),
        ));
    }
    if let Some(expected_lib) = opts.expected_antt_library {
        verify_antt_library(&resolved_antt_root, expected_lib)?;
    }

    let overlay_cache =
        require_non_symlink_dir(&overlay.overlay_cache_dir, "constructive overlay cache")?;
    let overlay_cache_canonical =
        fs::canonicalize(&overlay_cache).map_err(|source| AnTTError::Io {
            path: overlay_cache.clone(),
            source,
        })?;
    if overlay_cache_canonical != overlay.overlay_cache_dir {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive overlay cache path is not canonical".to_string(),
        ));
    }

    let upstream_sep = resolved_antt_root.join("port").join("seplogic");
    let upstream_proj = require_regular_file(
        &upstream_sep.join("antt-project.json"),
        "upstream seplogic antt-project.json",
    )?;
    if sha256_file(&upstream_proj)? != overlay.upstream_project_sha256 {
        return Err(AnTTError::ConstructiveIsolation(
            "upstream seplogic antt-project.json changed".to_string(),
        ));
    }
    let derived_proj = require_regular_file(
        &overlay.derived_project_file,
        "derived seplogic antt-project.json",
    )?;
    let expected_proj_text = canonical_seplogic_project_json(&upstream_proj, &resolved_antt_root)?;
    if read_regular_to_string(&derived_proj)? != expected_proj_text
        || sha256_file(&derived_proj)? != overlay.derived_project_sha256
    {
        return Err(AnTTError::ConstructiveIsolation(
            "derived constructive seplogic antt-project.json changed".to_string(),
        ));
    }

    for module_name in UPSTREAM_AXIOM_MODULES {
        let info = overlay.modules.get(module_name).ok_or_else(|| {
            AnTTError::ConstructiveIsolation(format!(
                "constructive isolation overlay module set is incomplete: missing `{module_name}`"
            ))
        })?;
        let rel = upstream_seplogic_relpath(module_name).unwrap();
        let up = require_regular_file(&upstream_sep.join(rel), module_name)?;
        if sha256_file(&up)? != info.upstream_sha256 {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "upstream seplogic source changed: `{module_name}`"
            )));
        }
        let derived = require_regular_file(&info.derived_file, module_name)?;
        let expected_text =
            derive_constructive_seplogic_module(module_name, &read_regular_to_string(&up)?)?;
        if read_regular_to_string(&derived)? != expected_text
            || sha256_file(&derived)? != info.derived_sha256
        {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "derived constructive source changed: `{module_name}`"
            )));
        }
        let oantt = require_regular_file(&info.oantt_path, module_name)?;
        require_no_symlink_components(&overlay_cache, &oantt, module_name)?;
        if sha256_file(&oantt)? != info.oantt_sha256 {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "compiled constructive artifact changed: `{module_name}`"
            )));
        }
        let oantt_hdr = inspect_clean_oantt_file(&oantt)?;
        if oantt_hdr.module != module_name
            || oantt_hdr.is_part
            || oantt_hdr.digest != info.oantt_digest
        {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "compiled constructive artifact header disagrees with metadata: `{module_name}`"
            )));
        }
    }

    verify_overlay_checks(
        overlay,
        &overlay_cache,
        opts.pinned_antt_core,
        opts.pinned_antt,
    )?;

    let clean_logic =
        require_non_symlink_dir(&record.constructive_logic_cache, "constructive logic cache")?;
    let canonical_clean_logic = fs::canonicalize(&clean_logic).map_err(|source| AnTTError::Io {
        path: clean_logic.clone(),
        source,
    })?;
    let mut expected_effective = vec![canonical_clean_logic.display().to_string()];
    expected_effective.extend(
        opts.original_caches[1..]
            .iter()
            .map(|p| p.display().to_string()),
    );
    if record.effective_caches != expected_effective {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive isolation effective cache list disagrees with cache closure".to_string(),
        ));
    }

    let root_path = fs::canonicalize(opts.root).map_err(|source| AnTTError::Io {
        path: opts.root.to_path_buf(),
        source,
    })?;
    let orig_logic_raw = if opts.original_caches[0].is_absolute() {
        opts.original_caches[0].clone()
    } else {
        root_path.join(&opts.original_caches[0])
    };
    let orig_logic = require_non_symlink_dir(&orig_logic_raw, "original logic cache")?;
    if record.materialized_files.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive isolation materialized file index is missing".to_string(),
        ));
    }

    let actual_files = walk_clean_logic_all_entries(&clean_logic)?;
    let actual_keys: BTreeSet<&String> = actual_files.keys().collect();
    let expected_keys: BTreeSet<&String> = record.materialized_files.keys().collect();
    if actual_keys != expected_keys {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive logic cache file set changed on disk".to_string(),
        ));
    }

    for (rel_posix, meta) in &record.materialized_files {
        let live_path = &actual_files[rel_posix];
        let live_sha = sha256_file(live_path)?;
        if live_sha != meta.sha256 {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "constructive logic cache file changed on disk: `{rel_posix}`"
            )));
        }
        let live_hdr = inspect_clean_oantt_file(live_path)?;
        if live_hdr.module != meta.module || live_hdr.is_part {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "constructive logic cache module header disagrees with metadata: `{rel_posix}`"
            )));
        }
        if meta.replaced {
            let overlay_mod = overlay.modules.get(&meta.module).ok_or_else(|| {
                AnTTError::ConstructiveIsolation(format!(
                    "replaced constructive module not in overlay: `{rel_posix}`"
                ))
            })?;
            if live_sha != overlay_mod.oantt_sha256 {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "replaced constructive module disagrees with overlay: `{rel_posix}`"
                )));
            }
        } else {
            let orig_path =
                require_regular_file(&orig_logic.join(rel_posix), "original logic module")?;
            require_no_symlink_components(&orig_logic, &orig_path, "original logic module")?;
            if sha256_file(&orig_path)? != live_sha {
                return Err(AnTTError::ConstructiveIsolation(format!(
                    "unreplaced logic module disagrees with original cache: `{rel_posix}`"
                )));
            }
        }
    }

    Ok(())
}

/// Compute the transitive closure of reachable modules in `logic_cache_dir` starting from `seed_modules`
/// and materialize an isolated read-only constructive cache replacing only the overlay modules.
pub fn materialize_constructive_closure(
    logic_cache_dir: &Path,
    overlay: &ConstructiveOverlayReceipt,
    seed_modules: &[String],
    dest_dir: &Path,
) -> Result<BTreeMap<String, String>, AnTTError> {
    overlay.verify_integrity()?;
    reject_symlink_ancestors(logic_cache_dir, None)?;
    reject_symlink_ancestors(dest_dir, None)?;
    if fs::symlink_metadata(dest_dir).is_ok() {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "destination closure directory `{}` already exists",
            dest_dir.display()
        )));
    }
    fs::create_dir_all(dest_dir).map_err(|source| AnTTError::Io {
        path: dest_dir.to_path_buf(),
        source,
    })?;

    let inspection = inspect_oantt_cache_dir(logic_cache_dir)?;
    let mut by_module: BTreeMap<String, (PathBuf, Vec<String>)> = BTreeMap::new();
    for (rel, info) in inspection.modules {
        if info.is_part {
            continue;
        }
        if let Some(rep) = overlay.modules.get(&info.module) {
            let rep_info = inspect_clean_oantt_file(&rep.oantt_path)?;
            let mut deps = rep_info.imports;
            deps.extend(rep_info.saw);
            by_module.insert(info.module, (rep.oantt_path.clone(), deps));
        } else {
            let mut deps = info.imports;
            deps.extend(info.saw);
            by_module.insert(info.module, (logic_cache_dir.join(rel), deps));
        }
    }

    let mut reachable = BTreeSet::new();
    let mut stack: Vec<String> = seed_modules
        .iter()
        .filter(|m| by_module.contains_key(*m))
        .cloned()
        .collect();
    if stack.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(
            "no seed modules matched the logic cache".to_string(),
        ));
    }
    while let Some(mod_name) = stack.pop() {
        if !reachable.insert(mod_name.clone()) {
            continue;
        }
        if let Some((_, deps)) = by_module.get(&mod_name) {
            for dep in deps {
                if by_module.contains_key(dep) && !reachable.contains(dep) {
                    stack.push(dep.clone());
                }
            }
        }
    }

    let mut materialized = BTreeMap::new();
    for mod_name in reachable {
        let (src_path, _) = &by_module[&mod_name];
        let file_name = format!("{mod_name}.oantt");
        let dst_path = strict_contained_path(dest_dir, &file_name)?;
        fs::copy(src_path, &dst_path).map_err(|source| AnTTError::Io {
            path: dst_path.clone(),
            source,
        })?;
        let sha = sha256_file(&dst_path)?;
        materialized.insert(file_name, sha);
    }

    Ok(materialized)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overlay_rejects_replacement_after_cache_inspection() {
        let cache = tempfile::tempdir().unwrap();
        let path = cache.path().join("Example.oantt");
        let artifact = b"--@ antt-checked 98\n--@ module Example\n--@ axioms []\n--@ holes []\n\
                         --@ digest xxh64:abcd\n--@ body 8\nATB2DATA";
        fs::write(&path, artifact).unwrap();
        let mut inspected = inspect_oantt_cache_dir(cache.path()).unwrap().modules;

        // Preserve the full header, declared body length and cleanliness.
        let mut replacement = *artifact;
        *replacement.last_mut().unwrap() = b'B';
        fs::write(&path, replacement).unwrap();
        assert!(matches!(
            take_overlay_module(cache.path(), "Example", &mut inspected),
            Err(AnTTError::InvalidOantt { path: changed, .. }) if changed == path
        ));
    }
}
