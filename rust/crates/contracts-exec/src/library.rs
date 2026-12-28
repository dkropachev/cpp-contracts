//! Packaged & SHA-256 pinned executable `.antt` libraries embedded directly into `contracts-exec`.
//!
//! All 9 M2 executable assurance `.antt` modules (`LlvmCorrespondence`,
//! `TargetX86_64`, `ConcurrencyLowering`, `ExecutableMatrix`, `Producer`,
//! `ScalarCpu`, `Stack`, `Baseline`, `Lib`) are embedded verbatim alongside
//! their pinned `manifest.json` SHA-256 digests and audited for constructive
//! axiom-free purity.

use contracts_antt::require_constructive_source;
use contracts_schema::{atomic_write_text, sha256_bytes, sha256_file};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;

use crate::error::ExecError;

/// Raw embedded `manifest.json` pinning exact SHA-256 digests for all 9 executable `.antt` modules.
pub const EMBEDDED_EXEC_MANIFEST_JSON: &str = include_str!("../antt/manifest.json");

/// On-disk/embedded manifest entry for a packaged executable `.antt` library.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecLibraryManifestEntry {
    pub id: String,
    pub domain: String,
    pub module_name: String,
    pub relative_path: String,
    pub python_reference_path: String,
    pub sha256: String,
    pub byte_len: usize,
}

/// Top-level `manifest.json` schema for `contracts-exec`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecLibraryManifest {
    pub schema_version: u32,
    pub kind: String,
    pub libraries: Vec<ExecLibraryManifestEntry>,
}

/// Static descriptor for a packaged executable `.antt` library module.
#[derive(Debug, Clone, Copy)]
pub struct PackagedExecLibrary {
    pub id: &'static str,
    pub domain: &'static str,
    pub module_name: &'static str,
    pub relative_path: &'static str,
    pub python_reference_path: &'static str,
    pub content: &'static str,
}

/// All 9 packaged M2 executable `.antt` libraries embedded verbatim at compile time.
pub static PACKAGED_EXEC_LIBRARIES: &[PackagedExecLibrary] = &[
    PackagedExecLibrary {
        id: "codegen/Producer",
        domain: "codegen",
        module_name: "Producer",
        relative_path: "codegen/Producer.antt",
        python_reference_path: "cpp_contracts/executable/codegen/proofs/Producer.antt",
        content: include_str!("../antt/codegen/Producer.antt"),
    },
    PackagedExecLibrary {
        id: "codegen/ScalarCpu",
        domain: "codegen",
        module_name: "ScalarCpu",
        relative_path: "codegen/ScalarCpu.antt",
        python_reference_path: "cpp_contracts/executable/codegen/proofs/ScalarCpu.antt",
        content: include_str!("../antt/codegen/ScalarCpu.antt"),
    },
    PackagedExecLibrary {
        id: "codegen/Stack",
        domain: "codegen",
        module_name: "Stack",
        relative_path: "codegen/Stack.antt",
        python_reference_path: "cpp_contracts/executable/codegen/proofs/Stack.antt",
        content: include_str!("../antt/codegen/Stack.antt"),
    },
    PackagedExecLibrary {
        id: "composition/Baseline",
        domain: "composition",
        module_name: "Baseline",
        relative_path: "composition/Baseline.antt",
        python_reference_path: "cpp_contracts/executable/composition/model/Baseline.antt",
        content: include_str!("../antt/composition/Baseline.antt"),
    },
    PackagedExecLibrary {
        id: "composition/Lib",
        domain: "composition",
        module_name: "Lib",
        relative_path: "composition/Lib.antt",
        python_reference_path: "cpp_contracts/executable/composition/model/Lib.antt",
        content: include_str!("../antt/composition/Lib.antt"),
    },
    PackagedExecLibrary {
        id: "concurrency_lowering/ConcurrencyLowering",
        domain: "concurrency_lowering",
        module_name: "ConcurrencyLowering",
        relative_path: "concurrency_lowering/ConcurrencyLowering.antt",
        python_reference_path:
            "cpp_contracts/executable/concurrency_lowering/ConcurrencyLowering.antt",
        content: include_str!("../antt/concurrency_lowering/ConcurrencyLowering.antt"),
    },
    PackagedExecLibrary {
        id: "llvm_ir/LlvmCorrespondence",
        domain: "llvm_ir",
        module_name: "LlvmCorrespondence",
        relative_path: "llvm_ir/LlvmCorrespondence.antt",
        python_reference_path: "cpp_contracts/executable/llvm_ir/LlvmCorrespondence.antt",
        content: include_str!("../antt/llvm_ir/LlvmCorrespondence.antt"),
    },
    PackagedExecLibrary {
        id: "matrix/ExecutableMatrix",
        domain: "matrix",
        module_name: "ExecutableMatrix",
        relative_path: "matrix/ExecutableMatrix.antt",
        python_reference_path: "cpp_contracts/executable/matrix/ExecutableMatrix.antt",
        content: include_str!("../antt/matrix/ExecutableMatrix.antt"),
    },
    PackagedExecLibrary {
        id: "target_x86_64/TargetX86_64",
        domain: "target_x86_64",
        module_name: "TargetX86_64",
        relative_path: "target_x86_64/TargetX86_64.antt",
        python_reference_path: "cpp_contracts/executable/target_x86_64/TargetX86_64.antt",
        content: include_str!("../antt/target_x86_64/TargetX86_64.antt"),
    },
];

/// Return all 9 packaged executable `.antt` libraries.
pub fn all_packaged_exec_libraries() -> &'static [PackagedExecLibrary] {
    PACKAGED_EXEC_LIBRARIES
}

/// Look up a packaged executable `.antt` library by canonical ID (e.g., `"llvm_ir/LlvmCorrespondence"`).
pub fn find_exec_library(id: &str) -> Option<&'static PackagedExecLibrary> {
    PACKAGED_EXEC_LIBRARIES.iter().find(|lib| lib.id == id)
}

/// Parse the embedded executable library `manifest.json`.
pub fn load_embedded_exec_manifest() -> Result<ExecLibraryManifest, ExecError> {
    let manifest: ExecLibraryManifest = serde_json::from_str(EMBEDDED_EXEC_MANIFEST_JSON)?;
    if manifest.schema_version != 1 || manifest.kind != "contracts-exec-antt-manifest" {
        return Err(ExecError::Library(
            "unexpected embedded executable library manifest schema_version or kind".to_string(),
        ));
    }
    Ok(manifest)
}

/// Compute the SHA-256 digest of the embedded executable `manifest.json`.
pub fn embedded_exec_manifest_sha256() -> String {
    sha256_bytes(EMBEDDED_EXEC_MANIFEST_JSON.as_bytes())
}

/// Verify every embedded executable `.antt` library against its pinned SHA-256 and
/// byte length in `manifest.json`, and confirm zero axioms/holes via constructive auditing.
pub fn verify_embedded_exec_manifest() -> Result<BTreeMap<String, String>, ExecError> {
    let manifest = load_embedded_exec_manifest()?;
    if manifest.libraries.len() != PACKAGED_EXEC_LIBRARIES.len() {
        return Err(ExecError::Library(format!(
            "manifest lists {} executable libraries, expected {}",
            manifest.libraries.len(),
            PACKAGED_EXEC_LIBRARIES.len()
        )));
    }
    let mut digests = BTreeMap::new();
    for entry in &manifest.libraries {
        let lib = find_exec_library(&entry.id).ok_or_else(|| {
            ExecError::Library(format!(
                "manifest entry `{}` is not embedded in PACKAGED_EXEC_LIBRARIES",
                entry.id
            ))
        })?;
        if lib.domain != entry.domain
            || lib.module_name != entry.module_name
            || lib.relative_path != entry.relative_path
            || lib.python_reference_path != entry.python_reference_path
        {
            return Err(ExecError::Library(format!(
                "metadata mismatch between manifest and embedded library `{}`",
                entry.id
            )));
        }
        let actual_len = lib.content.len();
        if actual_len != entry.byte_len {
            return Err(ExecError::Library(format!(
                "byte length mismatch for `{}`: manifest={}, actual={}",
                entry.id, entry.byte_len, actual_len
            )));
        }
        let actual_sha = sha256_bytes(lib.content.as_bytes());
        if actual_sha != entry.sha256 {
            return Err(ExecError::Library(format!(
                "SHA-256 mismatch for `{}`: manifest={}, actual={}",
                entry.id, entry.sha256, actual_sha
            )));
        }
        require_constructive_source(lib.relative_path, lib.content)?;
        digests.insert(entry.id.clone(), actual_sha);
    }
    Ok(digests)
}

/// Stage a packaged executable `.antt` library verbatim to `dest_path` and verify its SHA-256 on disk.
pub fn stage_packaged_exec_library(id: &str, dest_path: &Path) -> Result<String, ExecError> {
    let lib = find_exec_library(id)
        .ok_or_else(|| ExecError::Library(format!("unknown packaged exec library `{id}`")))?;
    let expected_sha = sha256_bytes(lib.content.as_bytes());
    require_constructive_source(lib.relative_path, lib.content)?;
    atomic_write_text(dest_path, lib.content)?;
    let actual_sha = sha256_file(dest_path)?;
    if actual_sha != expected_sha {
        return Err(ExecError::Library(format!(
            "SHA-256 mismatch after staging `{id}` to `{}`",
            dest_path.display()
        )));
    }
    Ok(actual_sha)
}
