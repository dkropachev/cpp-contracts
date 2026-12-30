//! Target-repository `.antt` model library & Rattle MIR artifact loader.
//!
//! Loads and verifies `<repo>/<assets.antt_manifest>` and all declared `.antt`
//! and `.rt` model files directly from the target repository on disk. Every
//! `.antt` file is audited constructively via
//! `contracts_antt::require_constructive_source` (zero axioms, zero holes).

use contracts_antt::require_constructive_source;
use contracts_schema::{
    atomic_write_text, read_regular_to_string, reject_symlink_ancestors, sha256_bytes,
    sha256_file, strict_contained_path,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::CppError;
use crate::project::CppProjectConfig;

/// Schema version for `contracts/antt/manifest.json`.
pub const CPP_ANTT_MANIFEST_SCHEMA_VERSION: u32 = 1;

/// Manifest kind identifier for target-repository AnTT model libraries.
pub const CPP_ANTT_MANIFEST_KIND: &str = "contracts-cpp-antt-manifest";

/// Kind of formal model artifact in a target repository's `contracts/antt/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ProjectModelKind {
    Antt,
    Rt,
}

impl ProjectModelKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Antt => "antt",
            Self::Rt => "rt",
        }
    }
}

/// On-disk manifest entry for one target-repository model file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectModelManifestEntry {
    pub id: String,
    pub module_name: String,
    pub relative_path: String,
    pub kind: ProjectModelKind,
    pub sha256: String,
    pub byte_len: usize,
}

/// Top-level `contracts/antt/manifest.json` schema.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectModelManifest {
    pub schema_version: u32,
    pub kind: String,
    pub models: Vec<ProjectModelManifestEntry>,
}

/// Loaded target-repository model file contents and metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoadedProjectModel {
    pub id: String,
    pub module_name: String,
    pub relative_path: String,
    pub kind: ProjectModelKind,
    pub sha256: String,
    pub content: String,
}

/// Verified summary of a target repository's `contracts/antt/manifest.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedProjectManifest {
    pub manifest: ProjectModelManifest,
    pub manifest_sha256: String,
    pub antt_count: usize,
    pub rt_count: usize,
    pub digests: BTreeMap<String, String>,
}

/// Result of verbatim staging of target-repository models into a destination directory.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StagedProjectModels {
    pub dest_dir: PathBuf,
    pub manifest_sha256: String,
    pub antt_count: usize,
    pub rt_count: usize,
    pub staged_files: BTreeMap<String, String>,
}

/// Parse and validate `<repo_root>/<assets.antt_manifest>` header.
pub fn load_project_manifest(
    repo_root: &Path,
) -> Result<(ProjectModelManifest, String), CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    load_project_manifest_with_config(repo_root, &project)
}

pub(crate) fn load_project_manifest_with_config(
    repo_root: &Path,
    project: &CppProjectConfig,
) -> Result<(ProjectModelManifest, String), CppError> {
    let manifest_path = strict_contained_path(repo_root, &project.assets.antt_manifest)?;
    let raw = read_regular_to_string(&manifest_path)?;
    let manifest_sha256 = sha256_bytes(raw.as_bytes());
    let manifest: ProjectModelManifest = serde_json::from_str(&raw)?;
    if manifest.schema_version != CPP_ANTT_MANIFEST_SCHEMA_VERSION
        || manifest.kind != CPP_ANTT_MANIFEST_KIND
    {
        return Err(CppError::Library(format!(
            "unexpected model manifest schema_version={} kind={} (expected {CPP_ANTT_MANIFEST_SCHEMA_VERSION}/{CPP_ANTT_MANIFEST_KIND})",
            manifest.schema_version, manifest.kind
        )));
    }
    Ok((manifest, manifest_sha256))
}

/// Compute the SHA-256 digest of `<repo_root>/<assets.antt_manifest>` (or the
/// SHA-256 of an empty manifest if the repository has no `contracts/antt/manifest.json`).
pub fn project_manifest_sha256(repo_root: &Path) -> Result<String, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let path = repo_root.join(&project.assets.antt_manifest);
    if !path.exists() {
        return Ok(sha256_bytes(b""));
    }
    let checked = strict_contained_path(repo_root, &project.assets.antt_manifest)?;
    Ok(sha256_file(&checked)?)
}

/// Load a single verified model by ID (e.g., `"GateMethods"`) from `<repo_root>/<assets.antt_dir>`.
pub fn load_project_model(repo_root: &Path, id: &str) -> Result<LoadedProjectModel, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let (manifest, _) = load_project_manifest_with_config(repo_root, &project)?;
    let entry = manifest
        .models
        .iter()
        .find(|m| m.id == id)
        .ok_or_else(|| CppError::Library(format!("model `{id}` not found in project manifest")))?;
    let rel = format!("{}/{}", project.assets.antt_dir, entry.relative_path);
    let path = strict_contained_path(repo_root, &rel)?;
    let content = read_regular_to_string(&path)?;
    if content.len() != entry.byte_len {
        return Err(CppError::Library(format!(
            "byte length mismatch for `{}`: manifest={}, actual={}",
            entry.id,
            entry.byte_len,
            content.len()
        )));
    }
    let actual_sha = sha256_bytes(content.as_bytes());
    if actual_sha != entry.sha256 {
        return Err(CppError::Library(format!(
            "SHA-256 mismatch for `{}`: manifest={}, actual={actual_sha}",
            entry.id, entry.sha256
        )));
    }
    if entry.kind == ProjectModelKind::Antt {
        require_constructive_source(&entry.relative_path, &content)?;
    }
    Ok(LoadedProjectModel {
        id: entry.id.clone(),
        module_name: entry.module_name.clone(),
        relative_path: entry.relative_path.clone(),
        kind: entry.kind,
        sha256: actual_sha,
        content,
    })
}

/// Verify every `.antt` and `.rt` model declared in `<repo_root>/<assets.antt_manifest>`
/// against its pinned SHA-256 digest and byte length, and audit every `.antt` file
/// constructively via `contracts_antt::require_constructive_source`.
pub fn verify_project_manifest(repo_root: &Path) -> Result<VerifiedProjectManifest, CppError> {
    reject_symlink_ancestors(repo_root, None)?;
    let project = CppProjectConfig::load(repo_root)?;
    let (manifest, manifest_sha256) = load_project_manifest_with_config(repo_root, &project)?;

    let mut seen_ids = BTreeSet::new();
    let mut antt_count = 0usize;
    let mut rt_count = 0usize;
    let mut digests = BTreeMap::new();

    for entry in &manifest.models {
        if !seen_ids.insert(entry.id.as_str()) {
            return Err(CppError::Library(format!(
                "duplicate model manifest entry `{}`",
                entry.id
            )));
        }
        let rel = format!("{}/{}", project.assets.antt_dir, entry.relative_path);
        let path = strict_contained_path(repo_root, &rel)?;
        let content = read_regular_to_string(&path)?;
        let actual_len = content.len();
        if actual_len != entry.byte_len {
            return Err(CppError::Library(format!(
                "byte length mismatch for `{}`: manifest={}, actual={actual_len}",
                entry.id, entry.byte_len
            )));
        }
        let actual_sha = sha256_bytes(content.as_bytes());
        if actual_sha != entry.sha256 {
            return Err(CppError::Library(format!(
                "SHA-256 mismatch for `{}`: manifest={}, actual={actual_sha}",
                entry.id, entry.sha256
            )));
        }
        match entry.kind {
            ProjectModelKind::Antt => {
                require_constructive_source(&entry.relative_path, &content)?;
                antt_count += 1;
            }
            ProjectModelKind::Rt => {
                if content.trim().is_empty() {
                    return Err(CppError::Library(format!(
                        "Rattle model `{}` must be non-empty",
                        entry.relative_path
                    )));
                }
                rt_count += 1;
            }
        }
        digests.insert(entry.relative_path.clone(), actual_sha);
    }

    Ok(VerifiedProjectManifest {
        manifest,
        manifest_sha256,
        antt_count,
        rt_count,
        digests,
    })
}

/// Stage all verified models from `<repo_root>/<assets.antt_dir>` verbatim into
/// `dest_dir`, refusing symlinks and verifying every staged file's on-disk SHA-256.
pub fn stage_project_models(
    repo_root: &Path,
    dest_dir: &Path,
) -> Result<StagedProjectModels, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let verified = verify_project_manifest(repo_root)?;
    reject_symlink_ancestors(dest_dir, None)?;
    fs::create_dir_all(dest_dir).map_err(|source| CppError::Io {
        path: dest_dir.to_path_buf(),
        source,
    })?;

    let mut staged_files = BTreeMap::new();
    for entry in &verified.manifest.models {
        let src_rel = format!("{}/{}", project.assets.antt_dir, entry.relative_path);
        let src_path = strict_contained_path(repo_root, &src_rel)?;
        let content = read_regular_to_string(&src_path)?;
        let dest_path = dest_dir.join(&entry.relative_path);
        atomic_write_text(&dest_path, &content)?;
        let on_disk_sha = sha256_file(&dest_path)?;
        if on_disk_sha != entry.sha256 {
            return Err(CppError::Library(format!(
                "SHA-256 mismatch after staging `{}` to `{}`: expected {}, got {on_disk_sha}",
                entry.relative_path,
                dest_path.display(),
                entry.sha256
            )));
        }
        staged_files.insert(entry.relative_path.clone(), on_disk_sha);
    }

    Ok(StagedProjectModels {
        dest_dir: dest_dir.to_path_buf(),
        manifest_sha256: verified.manifest_sha256,
        antt_count: verified.antt_count,
        rt_count: verified.rt_count,
        staged_files,
    })
}
