//! Target-repository C++ executable-pilot harnesses and core-suite fixtures.
//!
//! Reads and verifies harnesses under `<repo>/<assets.harnesses_dir>` and
//! core-suite fixtures under `<repo>/<assets.fixtures_dir>` against SHA-256
//! pins declared in `contracts/cpp-project.toml`, staging atomically into a
//! regular non-symlink directory with `-I <repo_root>/include`.

use contracts_schema::{
    atomic_write_text, read_regular_to_string, reject_symlink_ancestors, sha256_bytes,
    sha256_file, strict_contained_path,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::CppError;
use crate::project::{CppProjectConfig, PinnedAssetEntry};

/// Category of target-repository C++/fixture asset.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProjectAssetCategory {
    Harness,
    CoreSuiteFixture,
    FixtureMetadata,
}

/// Summary of staged harnesses/fixtures along with resolved include flags.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StagedCppAssets {
    pub dest_dir: PathBuf,
    pub include_dir: PathBuf,
    pub include_flag: String,
    pub staged_files: BTreeMap<String, String>,
}

/// Read a core-suite fixture file by filename from `<repo_root>/<assets.fixtures_dir>`.
pub fn read_core_fixture(repo_root: &Path, name: &str) -> Result<(String, String), CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let rel = format!("{}/{name}", project.assets.fixtures_dir);
    let path = strict_contained_path(repo_root, &rel)?;
    let text = read_regular_to_string(&path)?;
    let sha = sha256_bytes(text.as_bytes());
    if let Some(pin) = project
        .assets
        .fixtures
        .iter()
        .chain(project.assets.fixture_metadata.iter())
        .find(|e| e.name == name)
    {
        if sha != pin.sha256 {
            return Err(CppError::Harness(format!(
                "SHA-256 mismatch for fixture `{name}`: pinned={}, actual={sha}",
                pin.sha256
            )));
        }
    }
    Ok((text, sha))
}

/// Verify deterministic SHA-256 digests of every harness, core-suite fixture,
/// and fixture metadata file declared in `contracts/cpp-project.toml`.
pub fn verify_project_harnesses_and_fixtures(
    repo_root: &Path,
) -> Result<BTreeMap<String, String>, CppError> {
    reject_symlink_ancestors(repo_root, None)?;
    let project = CppProjectConfig::load(repo_root)?;
    let mut digests = BTreeMap::new();

    for (dir, prefix, entries) in [
        (
            project.assets.harnesses_dir.as_str(),
            "harnesses",
            project.assets.harnesses.as_slice(),
        ),
        (
            project.assets.fixtures_dir.as_str(),
            "fixtures",
            project.assets.fixtures.as_slice(),
        ),
        (
            project.assets.fixtures_dir.as_str(),
            "fixtures",
            project.assets.fixture_metadata.as_slice(),
        ),
    ] {
        for entry in entries {
            let rel = format!("{dir}/{}", entry.name);
            let path = strict_contained_path(repo_root, &rel)?;
            let actual_sha = sha256_file(&path)?;
            if actual_sha != entry.sha256 {
                return Err(CppError::Harness(format!(
                    "SHA-256 mismatch for `{rel}`: pinned={}, actual={actual_sha}",
                    entry.sha256
                )));
            }
            digests.insert(format!("{prefix}/{}", entry.name), actual_sha);
        }
    }
    Ok(digests)
}

fn resolve_include_dir(repo_root: &Path) -> Result<(PathBuf, String), CppError> {
    reject_symlink_ancestors(repo_root, None)?;
    let include_dir = repo_root.join("include");
    let meta = fs::symlink_metadata(&include_dir).map_err(|source| CppError::Io {
        path: include_dir.clone(),
        source,
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(CppError::Harness(format!(
            "project include directory `{}` must be a regular non-symlink directory",
            include_dir.display()
        )));
    }
    let flag = format!("-I{}", include_dir.display());
    Ok((include_dir, flag))
}

fn stage_entries(
    repo_root: &Path,
    src_dir_rel: &str,
    entries: &[PinnedAssetEntry],
    dest_dir: &Path,
) -> Result<StagedCppAssets, CppError> {
    let (include_dir, include_flag) = resolve_include_dir(repo_root)?;
    reject_symlink_ancestors(dest_dir, None)?;
    fs::create_dir_all(dest_dir).map_err(|source| CppError::Io {
        path: dest_dir.to_path_buf(),
        source,
    })?;

    let mut staged_files = BTreeMap::new();
    for entry in entries {
        let src_rel = format!("{src_dir_rel}/{}", entry.name);
        let src_path = strict_contained_path(repo_root, &src_rel)?;
        let content = read_regular_to_string(&src_path)?;
        let actual_src = sha256_bytes(content.as_bytes());
        if !entry.sha256.is_empty() && actual_src != entry.sha256 {
            return Err(CppError::Harness(format!(
                "SHA-256 mismatch for `{src_rel}`: pinned={}, actual={actual_src}",
                entry.sha256
            )));
        }
        let target_path = dest_dir.join(&entry.name);
        atomic_write_text(&target_path, &content)?;
        let actual_sha = sha256_file(&target_path)?;
        if actual_sha != actual_src {
            return Err(CppError::Harness(format!(
                "SHA-256 mismatch after staging `{}` to `{}`",
                entry.name,
                target_path.display()
            )));
        }
        staged_files.insert(entry.name.clone(), actual_sha);
    }

    Ok(StagedCppAssets {
        dest_dir: dest_dir.to_path_buf(),
        include_dir,
        include_flag,
        staged_files,
    })
}

/// Stage a single harness by filename from `<repo_root>/<assets.harnesses_dir>`
/// into `dest_dir` with verified SHA-256 and `-I <repo_root>/include`.
pub fn stage_harness(
    repo_root: &Path,
    name: &str,
    dest_dir: &Path,
) -> Result<(PathBuf, StagedCppAssets), CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let entry = project
        .assets
        .harnesses
        .iter()
        .find(|h| h.name == name)
        .cloned()
        .unwrap_or_else(|| PinnedAssetEntry {
            name: name.to_string(),
            sha256: String::new(),
        });
    let rel = format!("{}/{name}", project.assets.harnesses_dir);
    let _ = strict_contained_path(repo_root, &rel).map_err(|_| {
        CppError::Harness(format!(
            "harness `{name}` not found under `{}`",
            project.assets.harnesses_dir
        ))
    })?;
    let staged = stage_entries(repo_root, &project.assets.harnesses_dir, &[entry], dest_dir)?;
    Ok((dest_dir.join(name), staged))
}

/// Stage all pinned C++ pilot harnesses into `dest_dir`, pointing `-I <repo_root>/include`.
pub fn stage_all_harnesses(
    repo_root: &Path,
    dest_dir: &Path,
) -> Result<StagedCppAssets, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    stage_entries(
        repo_root,
        &project.assets.harnesses_dir,
        &project.assets.harnesses,
        dest_dir,
    )
}

/// Stage all pinned core-suite fixtures and fixture metadata into `dest_dir`,
/// pointing `-I <repo_root>/include`.
pub fn stage_core_suite_fixtures(
    repo_root: &Path,
    dest_dir: &Path,
) -> Result<StagedCppAssets, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let mut combined = Vec::with_capacity(
        project.assets.fixtures.len() + project.assets.fixture_metadata.len(),
    );
    combined.extend(project.assets.fixtures.iter().cloned());
    combined.extend(project.assets.fixture_metadata.iter().cloned());
    stage_entries(repo_root, &project.assets.fixtures_dir, &combined, dest_dir)
}
