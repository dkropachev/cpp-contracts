//! Packaged & SHA-256 pinned `.antt` libraries embedded directly into `contracts-antt`.
//!
//! All 30 verification, lifetime, asynchronous, and preservation `.antt` modules
//! are embedded verbatim via `include_str!` alongside their pinned `manifest.json`
//! SHA-256 digests.

use contracts_schema::{atomic_write_text, sha256_bytes, sha256_file};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;

use crate::auditor::require_constructive_source;
use crate::error::AnTTError;

/// Raw embedded `manifest.json` pinning exact SHA-256 digests for all 30 `.antt` modules.
pub const EMBEDDED_MANIFEST_JSON: &str = include_str!("../antt/manifest.json");

/// On-disk/embedded manifest entry for a packaged `.antt` library.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LibraryManifestEntry {
    pub id: String,
    pub domain: String,
    pub module_name: String,
    pub relative_path: String,
    pub sha256: String,
    pub byte_len: usize,
    pub is_template: bool,
}

/// Top-level `manifest.json` schema.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LibraryManifest {
    pub schema_version: u32,
    pub kind: String,
    pub libraries: Vec<LibraryManifestEntry>,
}

/// Static descriptor for a packaged `.antt` library module.
#[derive(Debug, Clone, Copy)]
pub struct PackagedLibrary {
    pub id: &'static str,
    pub domain: &'static str,
    pub module_name: &'static str,
    pub relative_path: &'static str,
    pub is_template: bool,
    pub content: &'static str,
}

/// All 30 packaged `.antt` libraries across verification, lifetime, asynchronous,
/// and preservation domains, embedded verbatim at compile time.
pub static PACKAGED_LIBRARIES: &[PackagedLibrary] = &[
    PackagedLibrary {
        id: "asynchronous/FrameLifetime",
        domain: "asynchronous",
        module_name: "FrameLifetime",
        relative_path: "asynchronous/FrameLifetime.antt",
        is_template: false,
        content: include_str!("../antt/asynchronous/FrameLifetime.antt"),
    },
    PackagedLibrary {
        id: "asynchronous/FrameRules",
        domain: "asynchronous",
        module_name: "FrameRules",
        relative_path: "asynchronous/FrameRules.antt",
        is_template: false,
        content: include_str!("../antt/asynchronous/FrameRules.antt"),
    },
    PackagedLibrary {
        id: "asynchronous/StateRules",
        domain: "asynchronous",
        module_name: "StateRules",
        relative_path: "asynchronous/StateRules.antt",
        is_template: false,
        content: include_str!("../antt/asynchronous/StateRules.antt"),
    },
    PackagedLibrary {
        id: "asynchronous/Temporal",
        domain: "asynchronous",
        module_name: "Temporal",
        relative_path: "asynchronous/Temporal.antt",
        is_template: false,
        content: include_str!("../antt/asynchronous/Temporal.antt"),
    },
    PackagedLibrary {
        id: "lifetime/Lifetime",
        domain: "lifetime",
        module_name: "Lifetime",
        relative_path: "lifetime/Lifetime.antt",
        is_template: false,
        content: include_str!("../antt/lifetime/Lifetime.antt"),
    },
    PackagedLibrary {
        id: "lifetime/Loops",
        domain: "lifetime",
        module_name: "Loops",
        relative_path: "lifetime/Loops.antt",
        is_template: false,
        content: include_str!("../antt/lifetime/Loops.antt"),
    },
    PackagedLibrary {
        id: "lifetime/ProofLemmas",
        domain: "lifetime",
        module_name: "ProofLemmas",
        relative_path: "lifetime/ProofLemmas.antt",
        is_template: false,
        content: include_str!("../antt/lifetime/ProofLemmas.antt"),
    },
    PackagedLibrary {
        id: "preservation/AstLoops",
        domain: "preservation",
        module_name: "AstLoops",
        relative_path: "preservation/AstLoops.antt",
        is_template: false,
        content: include_str!("../antt/preservation/AstLoops.antt"),
    },
    PackagedLibrary {
        id: "preservation/AstScalar",
        domain: "preservation",
        module_name: "AstScalar",
        relative_path: "preservation/AstScalar.antt",
        is_template: false,
        content: include_str!("../antt/preservation/AstScalar.antt"),
    },
    PackagedLibrary {
        id: "preservation/AstState",
        domain: "preservation",
        module_name: "AstState",
        relative_path: "preservation/AstState.antt",
        is_template: false,
        content: include_str!("../antt/preservation/AstState.antt"),
    },
    PackagedLibrary {
        id: "verification/Boundary",
        domain: "verification",
        module_name: "Boundary",
        relative_path: "verification/Boundary.antt",
        is_template: false,
        content: include_str!("../antt/verification/Boundary.antt"),
    },
    PackagedLibrary {
        id: "verification/Bounds",
        domain: "verification",
        module_name: "Bounds",
        relative_path: "verification/Bounds.antt",
        is_template: false,
        content: include_str!("../antt/verification/Bounds.antt"),
    },
    PackagedLibrary {
        id: "verification/Callback",
        domain: "verification",
        module_name: "Callback",
        relative_path: "verification/Callback.antt",
        is_template: false,
        content: include_str!("../antt/verification/Callback.antt"),
    },
    PackagedLibrary {
        id: "verification/Cleanup",
        domain: "verification",
        module_name: "Cleanup",
        relative_path: "verification/Cleanup.antt",
        is_template: false,
        content: include_str!("../antt/verification/Cleanup.antt"),
    },
    PackagedLibrary {
        id: "verification/Codec",
        domain: "verification",
        module_name: "Codec",
        relative_path: "verification/Codec.antt",
        is_template: false,
        content: include_str!("../antt/verification/Codec.antt"),
    },
    PackagedLibrary {
        id: "verification/Collections",
        domain: "verification",
        module_name: "Collections",
        relative_path: "verification/Collections.antt",
        is_template: false,
        content: include_str!("../antt/verification/Collections.antt"),
    },
    PackagedLibrary {
        id: "verification/Events",
        domain: "verification",
        module_name: "Events",
        relative_path: "verification/Events.antt",
        is_template: false,
        content: include_str!("../antt/verification/Events.antt"),
    },
    PackagedLibrary {
        id: "verification/Exits",
        domain: "verification",
        module_name: "Exits",
        relative_path: "verification/Exits.antt",
        is_template: false,
        content: include_str!("../antt/verification/Exits.antt"),
    },
    PackagedLibrary {
        id: "verification/External",
        domain: "verification",
        module_name: "External",
        relative_path: "verification/External.antt",
        is_template: false,
        content: include_str!("../antt/verification/External.antt"),
    },
    PackagedLibrary {
        id: "verification/Interference",
        domain: "verification",
        module_name: "Interference",
        relative_path: "verification/Interference.antt",
        is_template: true,
        content: include_str!("../antt/verification/Interference.antt"),
    },
    PackagedLibrary {
        id: "verification/LifetimeTokens",
        domain: "verification",
        module_name: "LifetimeTokens",
        relative_path: "verification/LifetimeTokens.antt",
        is_template: false,
        content: include_str!("../antt/verification/LifetimeTokens.antt"),
    },
    PackagedLibrary {
        id: "verification/Loans",
        domain: "verification",
        module_name: "Loans",
        relative_path: "verification/Loans.antt",
        is_template: false,
        content: include_str!("../antt/verification/Loans.antt"),
    },
    PackagedLibrary {
        id: "verification/Map",
        domain: "verification",
        module_name: "Map",
        relative_path: "verification/Map.antt",
        is_template: false,
        content: include_str!("../antt/verification/Map.antt"),
    },
    PackagedLibrary {
        id: "verification/Memory",
        domain: "verification",
        module_name: "Memory",
        relative_path: "verification/Memory.antt",
        is_template: false,
        content: include_str!("../antt/verification/Memory.antt"),
    },
    PackagedLibrary {
        id: "verification/Preservation",
        domain: "verification",
        module_name: "Preservation",
        relative_path: "verification/Preservation.antt",
        is_template: false,
        content: include_str!("../antt/verification/Preservation.antt"),
    },
    PackagedLibrary {
        id: "verification/Scalar",
        domain: "verification",
        module_name: "Scalar",
        relative_path: "verification/Scalar.antt",
        is_template: false,
        content: include_str!("../antt/verification/Scalar.antt"),
    },
    PackagedLibrary {
        id: "verification/Set",
        domain: "verification",
        module_name: "Set",
        relative_path: "verification/Set.antt",
        is_template: false,
        content: include_str!("../antt/verification/Set.antt"),
    },
    PackagedLibrary {
        id: "verification/Specialization",
        domain: "verification",
        module_name: "Specialization",
        relative_path: "verification/Specialization.antt",
        is_template: false,
        content: include_str!("../antt/verification/Specialization.antt"),
    },
    PackagedLibrary {
        id: "verification/Structured",
        domain: "verification",
        module_name: "Structured",
        relative_path: "verification/Structured.antt",
        is_template: false,
        content: include_str!("../antt/verification/Structured.antt"),
    },
    PackagedLibrary {
        id: "verification/Transfer",
        domain: "verification",
        module_name: "Transfer",
        relative_path: "verification/Transfer.antt",
        is_template: false,
        content: include_str!("../antt/verification/Transfer.antt"),
    },
];

/// Return all 30 packaged `.antt` libraries.
pub fn all_packaged_libraries() -> &'static [PackagedLibrary] {
    PACKAGED_LIBRARIES
}

/// Look up a packaged `.antt` library by its canonical ID (e.g., `"verification/Scalar"`).
pub fn find_library(id: &str) -> Option<&'static PackagedLibrary> {
    PACKAGED_LIBRARIES.iter().find(|lib| lib.id == id)
}

/// Parse the embedded `manifest.json`.
pub fn load_embedded_manifest() -> Result<LibraryManifest, AnTTError> {
    let manifest: LibraryManifest = serde_json::from_str(EMBEDDED_MANIFEST_JSON)?;
    if manifest.schema_version != 1 || manifest.kind != "contracts-antt-library-manifest" {
        return Err(AnTTError::LibraryError(
            "unexpected embedded library manifest schema_version or kind".to_string(),
        ));
    }
    Ok(manifest)
}

/// Compute the SHA-256 digest of the embedded `manifest.json`.
pub fn embedded_manifest_sha256() -> String {
    sha256_bytes(EMBEDDED_MANIFEST_JSON.as_bytes())
}

/// Verify that every embedded `.antt` library matches its exact SHA-256 digest
/// and byte length in `manifest.json`, and passes constructive-subset auditing.
pub fn verify_embedded_manifest() -> Result<BTreeMap<String, String>, AnTTError> {
    let manifest = load_embedded_manifest()?;
    if manifest.libraries.len() != PACKAGED_LIBRARIES.len() {
        return Err(AnTTError::LibraryError(format!(
            "manifest lists {} libraries, expected {}",
            manifest.libraries.len(),
            PACKAGED_LIBRARIES.len()
        )));
    }
    let mut digests = BTreeMap::new();
    for entry in &manifest.libraries {
        let lib = find_library(&entry.id).ok_or_else(|| {
            AnTTError::LibraryError(format!(
                "manifest entry `{}` is not embedded in PACKAGED_LIBRARIES",
                entry.id
            ))
        })?;
        if lib.domain != entry.domain
            || lib.module_name != entry.module_name
            || lib.relative_path != entry.relative_path
            || lib.is_template != entry.is_template
        {
            return Err(AnTTError::LibraryError(format!(
                "metadata mismatch between manifest and embedded library `{}`",
                entry.id
            )));
        }
        let actual_len = lib.content.len();
        if actual_len != entry.byte_len {
            return Err(AnTTError::LibraryError(format!(
                "byte length mismatch for `{}`: manifest={}, actual={}",
                entry.id, entry.byte_len, actual_len
            )));
        }
        let actual_sha = sha256_bytes(lib.content.as_bytes());
        if actual_sha != entry.sha256 {
            return Err(AnTTError::LibraryError(format!(
                "SHA-256 mismatch for `{}`: manifest={}, actual={}",
                entry.id, entry.sha256, actual_sha
            )));
        }
        require_constructive_source(lib.relative_path, lib.content)?;
        digests.insert(entry.id.clone(), actual_sha);
    }
    Ok(digests)
}

/// Stage a packaged `.antt` library verbatim to `dest_path` and verify its SHA-256 on disk.
pub fn stage_packaged_library(id: &str, dest_path: &Path) -> Result<String, AnTTError> {
    let lib = find_library(id)
        .ok_or_else(|| AnTTError::LibraryError(format!("unknown packaged library `{id}`")))?;
    let expected_sha = sha256_bytes(lib.content.as_bytes());
    require_constructive_source(lib.relative_path, lib.content)?;
    atomic_write_text(dest_path, lib.content)?;
    let actual_sha = sha256_file(dest_path)?;
    if actual_sha != expected_sha {
        return Err(AnTTError::LibraryError(format!(
            "SHA-256 mismatch after staging `{id}` to `{}`",
            dest_path.display()
        )));
    }
    Ok(actual_sha)
}
