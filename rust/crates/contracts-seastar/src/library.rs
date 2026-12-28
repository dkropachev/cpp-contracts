//! Embedded & SHA-256 pinned Seastar `.antt` models and Rattle MIR artifacts.
//!
//! Embeds all 28 Seastar `.antt` models (`Accounting.antt`, `Gate*.antt`,
//! `Observe.antt`) plus `GateDrain.rt` verbatim at compile time alongside their
//! pinned `antt/manifest.json` digests. Every `.antt` file is audited via
//! `contracts_antt::require_constructive_source` (zero axioms, zero holes).

use contracts_antt::require_constructive_source;
use contracts_schema::{
    atomic_write_text, reject_symlink_ancestors, sha256_bytes, sha256_file,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::SeastarError;

/// Schema version for `antt/manifest.json`.
pub const SEASTAR_MANIFEST_SCHEMA_VERSION: u32 = 1;

/// Manifest kind identifier for `contracts-seastar`.
pub const SEASTAR_MANIFEST_KIND: &str = "contracts-seastar-antt-manifest";

/// Number of embedded `.antt` model files (28).
pub const EMBEDDED_ANTT_COUNT: usize = 28;

/// Total embedded model files (28 `.antt` + `GateDrain.rt` = 29).
pub const EMBEDDED_MODEL_TOTAL: usize = 29;

/// Raw embedded `antt/manifest.json` pinning exact SHA-256 digests and byte lengths.
pub const EMBEDDED_SEASTAR_MANIFEST_JSON: &str = include_str!("../antt/manifest.json");

/// Kind of embedded Seastar formal model artifact.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SeastarModelKind {
    Antt,
    Rt,
}

impl SeastarModelKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Antt => "antt",
            Self::Rt => "rt",
        }
    }
}

/// On-disk/embedded manifest entry for one Seastar model file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SeastarModelManifestEntry {
    pub id: String,
    pub module_name: String,
    pub relative_path: String,
    pub kind: SeastarModelKind,
    pub sha256: String,
    pub byte_len: usize,
}

/// Top-level `antt/manifest.json` schema.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SeastarModelManifest {
    pub schema_version: u32,
    pub kind: String,
    pub models: Vec<SeastarModelManifestEntry>,
}

/// Static compile-time descriptor for an embedded Seastar model file.
#[derive(Debug, Clone, Copy)]
pub struct EmbeddedSeastarModel {
    pub id: &'static str,
    pub module_name: &'static str,
    pub relative_path: &'static str,
    pub kind: SeastarModelKind,
    pub content: &'static str,
}

/// All 28 Seastar `.antt` models + `GateDrain.rt` embedded verbatim at compile time.
pub static EMBEDDED_SEASTAR_MODELS: &[EmbeddedSeastarModel] = &[
    EmbeddedSeastarModel {
        id: "Accounting",
        module_name: "Accounting",
        relative_path: "Accounting.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/Accounting.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateBorrowed",
        module_name: "GateBorrowed",
        relative_path: "GateBorrowed.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateBorrowed.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateCaller",
        module_name: "GateCaller",
        relative_path: "GateCaller.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateCaller.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateCapacity",
        module_name: "GateCapacity",
        relative_path: "GateCapacity.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateCapacity.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateClose",
        module_name: "GateClose",
        relative_path: "GateClose.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateClose.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateConsume",
        module_name: "GateConsume",
        relative_path: "GateConsume.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateConsume.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateConversion",
        module_name: "GateConversion",
        relative_path: "GateConversion.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateConversion.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateCopies",
        module_name: "GateCopies",
        relative_path: "GateCopies.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateCopies.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateDrain",
        module_name: "GateDrain",
        relative_path: "GateDrain.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateDrain.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateDrain.rt",
        module_name: "GateDrain",
        relative_path: "GateDrain.rt",
        kind: SeastarModelKind::Rt,
        content: include_str!("../antt/GateDrain.rt"),
    },
    EmbeddedSeastarModel {
        id: "GateDrainMir",
        module_name: "GateDrainMir",
        relative_path: "GateDrainMir.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateDrainMir.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateEngagement",
        module_name: "GateEngagement",
        relative_path: "GateEngagement.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateEngagement.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateFulfillment",
        module_name: "GateFulfillment",
        relative_path: "GateFulfillment.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateFulfillment.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateIncrement",
        module_name: "GateIncrement",
        relative_path: "GateIncrement.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateIncrement.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateMachine",
        module_name: "GateMachine",
        relative_path: "GateMachine.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateMachine.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateMethods",
        module_name: "GateMethods",
        relative_path: "GateMethods.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateMethods.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateOrder",
        module_name: "GateOrder",
        relative_path: "GateOrder.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateOrder.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateOwner",
        module_name: "GateOwner",
        relative_path: "GateOwner.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateOwner.antt"),
    },
    EmbeddedSeastarModel {
        id: "GatePending",
        module_name: "GatePending",
        relative_path: "GatePending.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GatePending.antt"),
    },
    EmbeddedSeastarModel {
        id: "GatePendingView",
        module_name: "GatePendingView",
        relative_path: "GatePendingView.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GatePendingView.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateRelease",
        module_name: "GateRelease",
        relative_path: "GateRelease.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateRelease.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateReturned",
        module_name: "GateReturned",
        relative_path: "GateReturned.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateReturned.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateReturnedState",
        module_name: "GateReturnedState",
        relative_path: "GateReturnedState.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateReturnedState.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateReturnedView",
        module_name: "GateReturnedView",
        relative_path: "GateReturnedView.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateReturnedView.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateSchedule",
        module_name: "GateSchedule",
        relative_path: "GateSchedule.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateSchedule.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateStorage",
        module_name: "GateStorage",
        relative_path: "GateStorage.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateStorage.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateTransfer",
        module_name: "GateTransfer",
        relative_path: "GateTransfer.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateTransfer.antt"),
    },
    EmbeddedSeastarModel {
        id: "GateWrappers",
        module_name: "GateWrappers",
        relative_path: "GateWrappers.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/GateWrappers.antt"),
    },
    EmbeddedSeastarModel {
        id: "Observe",
        module_name: "Observe",
        relative_path: "Observe.antt",
        kind: SeastarModelKind::Antt,
        content: include_str!("../antt/Observe.antt"),
    },
];

/// Result of verbatim staging of embedded Seastar models into a target directory.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StagedSeastarModels {
    pub dest_dir: PathBuf,
    pub manifest_sha256: String,
    pub antt_count: usize,
    pub rt_count: usize,
    pub staged_files: BTreeMap<String, String>,
}

/// Return all 29 embedded Seastar model files (28 `.antt` + `GateDrain.rt`).
pub fn all_seastar_models() -> &'static [EmbeddedSeastarModel] {
    EMBEDDED_SEASTAR_MODELS
}

/// Look up an embedded Seastar model by ID (e.g., `"GateMethods"` or `"GateDrain.rt"`).
pub fn find_seastar_model(id: &str) -> Option<&'static EmbeddedSeastarModel> {
    EMBEDDED_SEASTAR_MODELS.iter().find(|m| m.id == id)
}

/// Parse and validate the embedded `antt/manifest.json` header.
pub fn load_embedded_seastar_manifest() -> Result<SeastarModelManifest, SeastarError> {
    let manifest: SeastarModelManifest = serde_json::from_str(EMBEDDED_SEASTAR_MANIFEST_JSON)?;
    if manifest.schema_version != SEASTAR_MANIFEST_SCHEMA_VERSION
        || manifest.kind != SEASTAR_MANIFEST_KIND
    {
        return Err(SeastarError::Library(format!(
            "unexpected Seastar model manifest schema_version={} kind={}",
            manifest.schema_version, manifest.kind
        )));
    }
    Ok(manifest)
}

/// Compute the SHA-256 digest of the embedded `antt/manifest.json`.
pub fn embedded_seastar_manifest_sha256() -> String {
    sha256_bytes(EMBEDDED_SEASTAR_MANIFEST_JSON.as_bytes())
}

/// Verify every embedded Seastar `.antt` model and `GateDrain.rt` against its
/// pinned SHA-256 digest and byte length in `antt/manifest.json`, and audit
/// every `.antt` file constructively via `contracts_antt::require_constructive_source`.
///
/// Fails closed if any manifest entry is duplicated, missing, size/hash drifted,
/// or contains forbidden axioms, holes, or classical logic imports.
pub fn verify_embedded_seastar_manifest() -> Result<BTreeMap<String, String>, SeastarError> {
    let manifest = load_embedded_seastar_manifest()?;
    if manifest.models.len() != EMBEDDED_MODEL_TOTAL
        || EMBEDDED_SEASTAR_MODELS.len() != EMBEDDED_MODEL_TOTAL
    {
        return Err(SeastarError::Library(format!(
            "manifest lists {} models, embedded table has {}, expected {}",
            manifest.models.len(),
            EMBEDDED_SEASTAR_MODELS.len(),
            EMBEDDED_MODEL_TOTAL
        )));
    }

    let mut seen_ids = BTreeSet::new();
    let mut antt_count = 0usize;
    let mut rt_count = 0usize;
    let mut digests = BTreeMap::new();

    for entry in &manifest.models {
        if !seen_ids.insert(entry.id.as_str()) {
            return Err(SeastarError::Library(format!(
                "duplicate Seastar model manifest entry `{}`",
                entry.id
            )));
        }
        let model = find_seastar_model(&entry.id).ok_or_else(|| {
            SeastarError::Library(format!(
                "manifest entry `{}` is not embedded in EMBEDDED_SEASTAR_MODELS",
                entry.id
            ))
        })?;
        if model.module_name != entry.module_name
            || model.relative_path != entry.relative_path
            || model.kind != entry.kind
        {
            return Err(SeastarError::Library(format!(
                "metadata mismatch between manifest and embedded model `{}`",
                entry.id
            )));
        }
        let actual_len = model.content.len();
        if actual_len != entry.byte_len {
            return Err(SeastarError::Library(format!(
                "byte length mismatch for `{}`: manifest={}, actual={}",
                entry.id, entry.byte_len, actual_len
            )));
        }
        let actual_sha = sha256_bytes(model.content.as_bytes());
        if actual_sha != entry.sha256 {
            return Err(SeastarError::Library(format!(
                "SHA-256 mismatch for `{}`: manifest={}, actual={}",
                entry.id, entry.sha256, actual_sha
            )));
        }
        match model.kind {
            SeastarModelKind::Antt => {
                require_constructive_source(model.relative_path, model.content)?;
                antt_count += 1;
            }
            SeastarModelKind::Rt => {
                if model.content.trim().is_empty() {
                    return Err(SeastarError::Library(format!(
                        "embedded Rattle file `{}` must be non-empty",
                        model.relative_path
                    )));
                }
                rt_count += 1;
            }
        }
        digests.insert(model.relative_path.to_string(), actual_sha);
    }

    if antt_count != EMBEDDED_ANTT_COUNT || rt_count != 1 {
        return Err(SeastarError::Library(format!(
            "unexpected Seastar model counts: antt={antt_count} (expected {EMBEDDED_ANTT_COUNT}), rt={rt_count} (expected 1)"
        )));
    }

    Ok(digests)
}

/// Stage all 28 embedded `.antt` models and `GateDrain.rt` verbatim into `dest_dir`,
/// refusing symlinks and verifying every staged file's on-disk SHA-256.
pub fn stage_seastar_models(dest_dir: &Path) -> Result<StagedSeastarModels, SeastarError> {
    let expected_digests = verify_embedded_seastar_manifest()?;
    reject_symlink_ancestors(dest_dir, None)?;
    fs::create_dir_all(dest_dir).map_err(|source| SeastarError::Io {
        path: dest_dir.to_path_buf(),
        source,
    })?;

    let mut staged_files = BTreeMap::new();
    let mut antt_count = 0usize;
    let mut rt_count = 0usize;

    for model in EMBEDDED_SEASTAR_MODELS {
        let dest_path = dest_dir.join(model.relative_path);
        atomic_write_text(&dest_path, model.content)?;
        let on_disk_sha = sha256_file(&dest_path)?;
        let expected_sha = expected_digests
            .get(model.relative_path)
            .ok_or_else(|| {
                SeastarError::Library(format!(
                    "missing verified digest for `{}`",
                    model.relative_path
                ))
            })?;
        if &on_disk_sha != expected_sha {
            return Err(SeastarError::Library(format!(
                "SHA-256 mismatch after staging `{}` to `{}`: expected {expected_sha}, got {on_disk_sha}",
                model.relative_path,
                dest_path.display()
            )));
        }
        match model.kind {
            SeastarModelKind::Antt => antt_count += 1,
            SeastarModelKind::Rt => rt_count += 1,
        }
        staged_files.insert(model.relative_path.to_string(), on_disk_sha);
    }

    Ok(StagedSeastarModels {
        dest_dir: dest_dir.to_path_buf(),
        manifest_sha256: embedded_seastar_manifest_sha256(),
        antt_count,
        rt_count,
        staged_files,
    })
}
