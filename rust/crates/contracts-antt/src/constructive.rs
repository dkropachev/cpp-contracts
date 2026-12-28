//! Constructive `seplogic` cache isolation and overlay builder (Issue #18).
//!
//! Derives verbatim constructive subsets of the three upstream `seplogic`
//! modules that declare unused classical lemmas (`seplogic.Ra.IProd`,
//! `seplogic.Ra.Constructions.Opt`, `seplogic.Ra.Share.Defs.PosShare`), compiles
//! them with `antt check`, inspects their `.oantt` headers/bodies, and verifies
//! the overlay cache with `antt-core --kernel both` (ZERO `--allow-axioms`,
//! ZERO `--allow-holes`).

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
use crate::oantt::{inspect_clean_oantt_file, inspect_oantt_cache_dir};
use crate::parser::{parse_antt_check_output, parse_antt_core_output};
use crate::runner::{run_process_with_timeout, AnTTToolchain};

/// Record for one constructively derived upstream `seplogic` module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstructiveModuleRecord {
    pub module_name: String,
    pub relative_path: String,
    pub upstream_sha256: String,
    pub derived_sha256: String,
    pub oantt_path: PathBuf,
    pub oantt_sha256: String,
    pub oantt_digest: String,
}

/// Receipt for a dual-kernel-verified constructive `seplogic` overlay cache.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstructiveOverlayReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub allow_axioms_used: bool,
    pub allow_holes_used: bool,
    pub overlay_cache_dir: PathBuf,
    pub modules: BTreeMap<String, ConstructiveModuleRecord>,
    pub overlay_items_checked: u64,
    pub fingerprint: String,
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

    let canonical_antt_root = fs::canonicalize(&toolchain.antt_root).map_err(|source| AnTTError::Io {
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
    let seplogic_src = output_dir.join("seplogic-src");
    copy_seplogic_tree_contained(&upstream_sep, &seplogic_src, &canonical_antt_root)?;

    // Rewrite `antt-project.json` removing any `axioms` field and pointing mounts to pinned libs.
    let upstream_proj_path = upstream_sep.join("antt-project.json");
    let raw_proj: serde_json::Value =
        serde_json::from_str(&read_regular_to_string(&upstream_proj_path)?)?;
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
    let mut mounts = serde_json::Map::new();
    mounts.insert(
        "std".to_string(),
        serde_json::Value::String(toolchain.std_lib_dir().display().to_string()),
    );
    mounts.insert(
        "collections".to_string(),
        serde_json::Value::String(
            toolchain
                .antt_root
                .join("port")
                .join("collections")
                .display()
                .to_string(),
        ),
    );
    proj_map.insert("mounts".to_string(), serde_json::Value::Object(mounts));
    atomic_write_text(
        &seplogic_src.join("antt-project.json"),
        &to_pretty_canonical_json_string(&proj_map)?,
    )?;

    // Derive verbatim constructive subsets of the 3 upstream classical modules.
    let mut derived_hashes = BTreeMap::new();
    for module_name in UPSTREAM_AXIOM_MODULES {
        let rel = upstream_seplogic_relpath(module_name).ok_or_else(|| {
            AnTTError::ConstructiveIsolation(format!("missing relpath for `{module_name}`"))
        })?;
        let upstream_file = upstream_sep.join(rel);
        let upstream_text = read_regular_to_string(&upstream_file)?;
        let upstream_sha = sha256_file(&upstream_file)?;
        let derived_text = derive_constructive_seplogic_module(module_name, &upstream_text)?;
        let derived_file = seplogic_src.join(rel);
        atomic_write_text(&derived_file, &derived_text)?;
        let derived_sha = sha256_file(&derived_file)?;
        derived_hashes.insert(
            module_name.to_string(),
            (rel.to_string(), upstream_sha, derived_sha),
        );
    }

    let overlay_cache = output_dir.join("overlay-cache");
    fs::create_dir_all(&overlay_cache).map_err(|source| AnTTError::Io {
        path: overlay_cache.clone(),
        source,
    })?;

    // Minimal driver importing all three constructive modules.
    let driver_dir = output_dir.join("driver");
    fs::create_dir_all(driver_dir.join("src")).map_err(|source| AnTTError::Io {
        path: driver_dir.join("src"),
        source,
    })?;
    let driver_proj = serde_json::json!({
        "name": "ConstructiveSeplogicDriver",
        "mounts": {
            "seplogic": seplogic_src.display().to_string(),
            "std": toolchain.std_lib_dir().display().to_string(),
            "collections": toolchain.antt_root.join("port").join("collections").display().to_string(),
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

    // Compile overlay via `antt check` (zero --allow-axioms, zero --allow-holes).
    let elab_args = vec![
        "check".to_string(),
        "-j".to_string(),
        jobs.clone(),
        "src".to_string(),
    ];
    let elab_out = run_process_with_timeout(
        &toolchain.antt_bin,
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

    // Inspect EVERY `.oantt` in `overlay_cache` and verify the 3 derived modules.
    let _cache_inspection = inspect_oantt_cache_dir(&overlay_cache)?;
    let mut modules = BTreeMap::new();
    for module_name in UPSTREAM_AXIOM_MODULES {
        let oantt_path = overlay_cache.join(format!("{module_name}.oantt"));
        let info = inspect_clean_oantt_file(&oantt_path)?;
        if info.module != module_name || info.is_part {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "compiled constructive artifact header mismatch for `{module_name}`"
            )));
        }
        let (rel, upstream_sha, derived_sha) = derived_hashes.remove(module_name).unwrap();
        modules.insert(
            module_name.to_string(),
            ConstructiveModuleRecord {
                module_name: module_name.to_string(),
                relative_path: rel,
                upstream_sha256: upstream_sha,
                derived_sha256: derived_sha,
                oantt_path,
                oantt_sha256: info.file_sha256,
                oantt_digest: info.digest,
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
    let core_out =
        run_process_with_timeout(&toolchain.antt_core_bin, &core_args, output_dir, &[], timeout)?;
    if core_out.timed_out {
        return Err(AnTTError::ConstructiveIsolation(
            "constructive seplogic overlay dual-kernel check timed out".to_string(),
        ));
    }
    let core_summary =
        parse_antt_core_output(core_out.exit_code, &core_out.stdout, &core_out.stderr, &[], false)?;

    let mut receipt = ConstructiveOverlayReceipt {
        schema_version: 1,
        kind: "constructive-seplogic-overlay".to_string(),
        allow_axioms_used: false,
        allow_holes_used: false,
        overlay_cache_dir: overlay_cache,
        modules,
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
    kind: &'a str,
    modules: &'a BTreeMap<String, ConstructiveModuleRecord>,
    overlay_cache_dir: &'a Path,
    overlay_items_checked: u64,
    schema_version: u32,
}

impl ConstructiveOverlayReceipt {
    pub fn compute_fingerprint(&self) -> Result<String, AnTTError> {
        let payload = OverlayFingerprintPayload {
            allow_axioms_used: self.allow_axioms_used,
            allow_holes_used: self.allow_holes_used,
            kind: &self.kind,
            modules: &self.modules,
            overlay_cache_dir: &self.overlay_cache_dir,
            overlay_items_checked: self.overlay_items_checked,
            schema_version: self.schema_version,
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
