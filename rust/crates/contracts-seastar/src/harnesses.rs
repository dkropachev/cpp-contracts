//! Embedded C++ executable-pilot harnesses and core-suite fixtures for Seastar.
//!
//! Embeds:
//! - All 6 C++ pilot harnesses (`align-harness.cc`, `gate-harness.cc`,
//!   `gate-consume.cc`, `gate-optional.cc`, `gate-rollover.cc`, `gate.cpp`)
//! - All 8 core-suite C++/sidecar fixtures (`deferred.cc`,
//!   `deferred.cc.contracts.hpp`, `deferred-native.cc`, `gate-async.cc`,
//!   `gate-entry.cc`, `gate-lifecycle.cc`, `gate-owner.cc`, `gate-schedule.cc`)
//! - Fixture configuration metadata (`configured-dev.json`,
//!   `gate-configured-migrations.json`)
//!
//! All assets carry deterministic compile-time SHA-256 pins and stage atomically
//! into a regular non-symlink build/temp directory with `-I <seastar_root>/include`.

use contracts_schema::{
    atomic_write_text, reject_symlink_ancestors, sha256_bytes, sha256_file,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::SeastarError;

/// Category of embedded C++/fixture asset.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum EmbeddedAssetCategory {
    Harness,
    CoreSuiteFixture,
    FixtureMetadata,
}

/// Static compile-time descriptor for an embedded C++ harness or fixture.
#[derive(Debug, Clone, Copy)]
pub struct EmbeddedCppAsset {
    pub name: &'static str,
    pub category: EmbeddedAssetCategory,
    pub pinned_sha256: &'static str,
    pub content: &'static str,
}

/// All 7 embedded Seastar C++ executable-pilot harnesses (including explicit runtime boundary hooks).
pub static SEASTAR_HARNESSES: &[EmbeddedCppAsset] = &[
    EmbeddedCppAsset {
        name: "align-harness.cc",
        category: EmbeddedAssetCategory::Harness,
        pinned_sha256: "9f8324f64b857ffd0045e72ca84913290da7e73e1d3595179c8d7a3c4afd75d6",
        content: include_str!("../harnesses/align-harness.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-consume.cc",
        category: EmbeddedAssetCategory::Harness,
        pinned_sha256: "3ad99ef6b494e3eed8014bf0c14d8ac6356540bd435dffb6811ec69737048d61",
        content: include_str!("../harnesses/gate-consume.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-harness.cc",
        category: EmbeddedAssetCategory::Harness,
        pinned_sha256: "2a666f8b65c98718519281dc43774baa3edff28477ec2fcb51fae3faf6c969c3",
        content: include_str!("../harnesses/gate-harness.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-optional.cc",
        category: EmbeddedAssetCategory::Harness,
        pinned_sha256: "b2ad3b3581402a06f693c9453753d971b0a337244945e8eb4b07f7f98522e76d",
        content: include_str!("../harnesses/gate-optional.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-rollover.cc",
        category: EmbeddedAssetCategory::Harness,
        pinned_sha256: "8fb8c46e38a385e9f873e32c77cb4696a5adbab5278912a5f49fa799aad5b00b",
        content: include_str!("../harnesses/gate-rollover.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-runtime-hooks.cc",
        category: EmbeddedAssetCategory::Harness,
        pinned_sha256: "2e241f5afb517b6e5c05d40fd7b0fcc49274b0965d746016f5f90e545ee8e9b8",
        content: include_str!("../harnesses/gate-runtime-hooks.cc"),
    },
    EmbeddedCppAsset {
        name: "gate.cpp",
        category: EmbeddedAssetCategory::Harness,
        pinned_sha256: "3a11498579fe1da11638c0682205239e3ef86c1374ee7112680b2bbbd9a972c8",
        content: include_str!("../harnesses/gate.cpp"),
    },
];

/// All 8 embedded Seastar core-suite C++ source & sidecar fixtures.
pub static SEASTAR_CORE_FIXTURES: &[EmbeddedCppAsset] = &[
    EmbeddedCppAsset {
        name: "deferred.cc",
        category: EmbeddedAssetCategory::CoreSuiteFixture,
        pinned_sha256: "f1cff4d59ca85a77f460827150f2620539eeb259b2b3458d37465b040d54d66c",
        content: include_str!("../fixtures/deferred.cc"),
    },
    EmbeddedCppAsset {
        name: "deferred.cc.contracts.hpp",
        category: EmbeddedAssetCategory::CoreSuiteFixture,
        pinned_sha256: "6bc12adb0905692cf1396e8d84fc2600e8539d824f4baf6e10752ca683b1064d",
        content: include_str!("../fixtures/deferred.cc.contracts.hpp"),
    },
    EmbeddedCppAsset {
        name: "deferred-native.cc",
        category: EmbeddedAssetCategory::CoreSuiteFixture,
        pinned_sha256: "b2e34c5260d4648325dcb086f450db0b8bfb74666b4db1df766fbc24b54840d8",
        content: include_str!("../fixtures/deferred-native.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-async.cc",
        category: EmbeddedAssetCategory::CoreSuiteFixture,
        pinned_sha256: "daaf05e3a88e75231a48d53dbb57a98024394270c5ab2afcbbdc8087f4714a5b",
        content: include_str!("../fixtures/gate-async.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-entry.cc",
        category: EmbeddedAssetCategory::CoreSuiteFixture,
        pinned_sha256: "74e2adf0d82cad6f218cf2bc3be8b5c5f9f01356b4a75d392f86aa63cec29c8d",
        content: include_str!("../fixtures/gate-entry.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-lifecycle.cc",
        category: EmbeddedAssetCategory::CoreSuiteFixture,
        pinned_sha256: "70aad6f7a3f90798de332202fa45287b97f25b17b7587f7233a3f16e817fd7bc",
        content: include_str!("../fixtures/gate-lifecycle.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-owner.cc",
        category: EmbeddedAssetCategory::CoreSuiteFixture,
        pinned_sha256: "daf342535f43713b6bb9d2ced015efba7e5ffbc9533e6e1c8a5d4c61c8f2cac3",
        content: include_str!("../fixtures/gate-owner.cc"),
    },
    EmbeddedCppAsset {
        name: "gate-schedule.cc",
        category: EmbeddedAssetCategory::CoreSuiteFixture,
        pinned_sha256: "f7ba7b22939595cad857997307efd9e1bf14cc9ee0d52595d8de501f2780675c",
        content: include_str!("../fixtures/gate-schedule.cc"),
    },
];

/// Embedded Seastar core-suite fixture metadata JSON files.
pub static SEASTAR_FIXTURE_METADATA: &[EmbeddedCppAsset] = &[
    EmbeddedCppAsset {
        name: "configured-dev.json",
        category: EmbeddedAssetCategory::FixtureMetadata,
        pinned_sha256: "2a7fa32f6665b9ada3b62b4c0a9c296efb02b3d85ed16d96ce11181297aaec08",
        content: include_str!("../fixtures/configured-dev.json"),
    },
    EmbeddedCppAsset {
        name: "gate-configured-migrations.json",
        category: EmbeddedAssetCategory::FixtureMetadata,
        pinned_sha256: "8d33475bb150e01a922ff7efbe7241d5e1952d264cb3e0dc6cb8ca96ebaeaf9f",
        content: include_str!("../fixtures/gate-configured-migrations.json"),
    },
];

/// Summary of staged harnesses/fixtures along with resolved Seastar include flags.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StagedCppAssets {
    pub dest_dir: PathBuf,
    pub seastar_include_dir: PathBuf,
    pub include_flag: String,
    pub staged_files: BTreeMap<String, String>,
}

/// Look up an embedded harness by filename (e.g., `"align-harness.cc"`).
pub fn find_harness(name: &str) -> Option<&'static EmbeddedCppAsset> {
    SEASTAR_HARNESSES.iter().find(|h| h.name == name)
}

/// Look up an embedded core-suite fixture by filename (e.g., `"deferred.cc"`).
pub fn find_core_fixture(name: &str) -> Option<&'static EmbeddedCppAsset> {
    SEASTAR_CORE_FIXTURES.iter().find(|f| f.name == name)
}

/// Look up an embedded fixture metadata JSON by filename.
pub fn find_fixture_metadata(name: &str) -> Option<&'static EmbeddedCppAsset> {
    SEASTAR_FIXTURE_METADATA.iter().find(|m| m.name == name)
}

/// Verify deterministic SHA-256 digests of every embedded harness, core-suite
/// fixture, and fixture metadata file.
pub fn verify_embedded_harnesses_and_fixtures() -> Result<BTreeMap<String, String>, SeastarError> {
    let mut digests = BTreeMap::new();
    for asset in SEASTAR_HARNESSES
        .iter()
        .chain(SEASTAR_CORE_FIXTURES.iter())
        .chain(SEASTAR_FIXTURE_METADATA.iter())
    {
        let actual_sha = sha256_bytes(asset.content.as_bytes());
        if actual_sha != asset.pinned_sha256 {
            return Err(SeastarError::Harness(format!(
                "SHA-256 mismatch for embedded `{}`: pinned={}, actual={actual_sha}",
                asset.name, asset.pinned_sha256
            )));
        }
        let prefix = match asset.category {
            EmbeddedAssetCategory::Harness => "harnesses",
            EmbeddedAssetCategory::CoreSuiteFixture | EmbeddedAssetCategory::FixtureMetadata => {
                "fixtures"
            }
        };
        digests.insert(format!("{prefix}/{}", asset.name), actual_sha);
    }
    Ok(digests)
}

fn resolve_seastar_include_dir(seastar_root: &Path) -> Result<(PathBuf, String), SeastarError> {
    reject_symlink_ancestors(seastar_root, None)?;
    let include_dir = seastar_root.join("include");
    let meta = fs::symlink_metadata(&include_dir).map_err(|source| SeastarError::Io {
        path: include_dir.clone(),
        source,
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(SeastarError::Harness(format!(
            "Seastar include directory `{}` must be a regular non-symlink directory",
            include_dir.display()
        )));
    }
    let flag = format!("-I{}", include_dir.display());
    Ok((include_dir, flag))
}

fn stage_asset_slice(
    assets: &[EmbeddedCppAsset],
    dest_dir: &Path,
    seastar_root: &Path,
) -> Result<StagedCppAssets, SeastarError> {
    let _ = verify_embedded_harnesses_and_fixtures()?;
    let (seastar_include_dir, include_flag) = resolve_seastar_include_dir(seastar_root)?;
    reject_symlink_ancestors(dest_dir, None)?;
    fs::create_dir_all(dest_dir).map_err(|source| SeastarError::Io {
        path: dest_dir.to_path_buf(),
        source,
    })?;

    let mut staged_files = BTreeMap::new();
    for asset in assets {
        let target_path = dest_dir.join(asset.name);
        atomic_write_text(&target_path, asset.content)?;
        let actual_sha = sha256_file(&target_path)?;
        if actual_sha != asset.pinned_sha256 {
            return Err(SeastarError::Harness(format!(
                "SHA-256 mismatch after staging `{}` to `{}`",
                asset.name,
                target_path.display()
            )));
        }
        staged_files.insert(asset.name.to_string(), actual_sha);
    }

    Ok(StagedCppAssets {
        dest_dir: dest_dir.to_path_buf(),
        seastar_include_dir,
        include_flag,
        staged_files,
    })
}

/// Stage a single embedded harness into `dest_dir` with verified SHA-256 and `-I <seastar_root>/include`.
pub fn stage_harness(
    name: &str,
    dest_dir: &Path,
    seastar_root: &Path,
) -> Result<(PathBuf, StagedCppAssets), SeastarError> {
    let asset = find_harness(name)
        .ok_or_else(|| SeastarError::Harness(format!("unknown embedded harness `{name}`")))?;
    let staged = stage_asset_slice(&[*asset], dest_dir, seastar_root)?;
    Ok((dest_dir.join(asset.name), staged))
}

/// Stage all 6 embedded Seastar C++ pilot harnesses into `dest_dir`, pointing `-I <seastar_root>/include`.
pub fn stage_all_harnesses(
    dest_dir: &Path,
    seastar_root: &Path,
) -> Result<StagedCppAssets, SeastarError> {
    stage_asset_slice(SEASTAR_HARNESSES, dest_dir, seastar_root)
}

/// Stage all 8 core-suite C++/sidecar fixtures + 2 metadata JSON files into `dest_dir`,
/// pointing `-I <seastar_root>/include`.
pub fn stage_core_suite_fixtures(
    dest_dir: &Path,
    seastar_root: &Path,
) -> Result<StagedCppAssets, SeastarError> {
    let mut combined = Vec::with_capacity(SEASTAR_CORE_FIXTURES.len() + SEASTAR_FIXTURE_METADATA.len());
    combined.extend_from_slice(SEASTAR_CORE_FIXTURES);
    combined.extend_from_slice(SEASTAR_FIXTURE_METADATA);
    stage_asset_slice(&combined, dest_dir, seastar_root)
}
