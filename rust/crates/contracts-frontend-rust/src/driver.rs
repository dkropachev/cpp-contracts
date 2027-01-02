//! Native Rust orchestrator invoking the pinned `cpp-contracts-rustc-driver` binary.
//!
//! Enforces:
//! - Pinned `nightly-2026-08-20` toolchain and `librustc_driver*.so` sysroot verification.
//! - Symlink-free SHA-256 pinning of the `cpp-contracts-rustc-driver` binary via `fs_safe`.
//! - Fresh per-invocation nonce so warm Cargo cache hits skipping `RUSTC_WRAPPER` fail closed.
//! - Directory receipt collection for `DriverMode::Coverage` (`<crate>-<metadata>.json`),
//!   rejecting symlinks, stale nonces, and duplicates.
//! - Deterministic `native_frontend_identity` SHA-256 over `rust/driver/` and
//!   `rust/crates/contracts-frontend-rust/`.
//! - Strongly typed parsing of extracted MIR/contract JSON into `SharedVerificationUnit`.
//! - Strict separation of `AnnotationStatus` (`pending`/`ready`) from `ProofStatus`
//!   (always `ProofStatus::Unproved` on extraction) and `progress.discharged_by_safety == false`.

use contracts_schema::{
    atomic_write_text, canonical_json_sha256, is_valid_sha256_hex, open_regular_no_symlink,
    read_regular_to_string, reject_symlink_ancestors, sha256_bytes, sha256_file, SchemaError,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::error::RustFrontendError;

mod clauses;
mod lowering;
mod receipt;

pub(crate) use receipt::metadata;
pub use receipt::Specializations;
pub use lowering::specialized_unit;
pub use receipt::{
    parse_driver_output, rust_definition_id, ContractMetadata, Dependency, ExcludedDeriveSpec, Parameter,
    ProgressClauseSpec, CompilerItem, RawDriverExtraction, RawRustFunction, RustDefinition,
    RustExtractionReport, RustInventoryArtifact, Translation, UnsafeBoundarySpec,
};

/// Native Rust frontend implementation version.
pub const RUST_FRONTEND_VERSION: &str = "1.0.0";

/// Pinned Rust nightly toolchain required by `cpp-contracts-rustc-driver`.
pub const PINNED_NIGHTLY: &str = "nightly-2026-08-20";

const DRIVER_TOOLCHAIN_STAMP: &str = ".cpp-contracts-driver-toolchain";

/// Verified pinned Rust toolchain metadata and `rustc-dev` sysroot library directory.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ToolchainInfo {
    pub toolchain: String,
    pub sysroot: PathBuf,
    pub lib_dir: PathBuf,
    pub version_info: BTreeMap<String, String>,
    pub raw_version: String,
}

/// Deterministic native frontend identity over `rust/driver/` + `rust/crates/contracts-frontend-rust/`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FrontendIdentity {
    pub name: String,
    pub version: String,
    pub pinned_nightly: String,
    pub files: BTreeMap<String, String>,
    pub fingerprint: String,
}

/// Resolved and SHA-256 pinned `cpp-contracts-rustc-driver` executable.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedDriver {
    pub path: PathBuf,
    pub sha256: String,
}

impl PinnedDriver {
    /// Locate `driver_path`, reject symlinks/special files via `fs_safe`, compute its
    /// SHA-256 digest, and verify `expected_sha256` when supplied.
    pub fn locate_and_pin(
        driver_path: &Path,
        expected_sha256: Option<&str>,
    ) -> Result<Self, RustFrontendError> {
        let actual = sha256_file(driver_path)?;
        if let Some(expected) = expected_sha256 {
            if !is_valid_sha256_hex(expected) {
                return Err(RustFrontendError::Driver(format!(
                    "expected driver SHA-256 `{expected}` is not a valid 64-char hex digest"
                )));
            }
            if actual != expected {
                return Err(RustFrontendError::DriverDigestMismatch {
                    path: driver_path.to_path_buf(),
                    expected: expected.to_string(),
                    actual,
                });
            }
        }
        Ok(Self {
            path: driver_path.to_path_buf(),
            sha256: actual,
        })
    }
}

/// Specific Cargo target kind to extract with `cpp-contracts-rustc-driver` (#530 G-4).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum RustTargetKind {
    #[default]
    Lib,
    Bin(String),
    Example(String),
    Bench(String),
}

impl RustTargetKind {
    /// Cargo CLI target selection arguments for this target kind.
    pub fn cargo_args(&self) -> Vec<String> {
        match self {
            Self::Lib => vec!["--lib".to_string()],
            Self::Bin(name) => vec!["--bin".to_string(), name.clone()],
            Self::Example(name) => vec!["--example".to_string(), name.clone()],
            Self::Bench(name) => vec!["--bench".to_string(), name.clone()],
        }
    }

    /// Expected `rustc --crate-name` for this target. For libraries,
    /// supply the target name resolved by [library_crate_name].
    pub fn target_crate_name(&self, library: &str) -> String {
        match self {
            Self::Lib => library.to_owned(),
            Self::Bin(name) | Self::Example(name) | Self::Bench(name) => name.replace('-', "_"),
        }
    }

    /// Human-readable label for diagnostics and temp filenames.
    pub fn label(&self) -> String {
        match self {
            Self::Lib => "lib".to_string(),
            Self::Bin(name) => format!("bin-{name}"),
            Self::Example(name) => format!("example-{name}"),
            Self::Bench(name) => format!("bench-{name}"),
        }
    }
}

/// Encode custom `--cfg` flags and raw `rustc` flags into `CARGO_ENCODED_RUSTFLAGS`
/// (ASCII unit separator `\x1f`), validating against control/NUL injection (#530 G-4).
pub fn encode_cargo_rustflags(
    extra_cfgs: &[String],
    rustflags: &[String],
) -> Result<Option<String>, RustFrontendError> {
    let mut parts = Vec::new();
    for c in extra_cfgs {
        if c.trim().is_empty()
            || c.chars().any(|ch| ch.is_whitespace() || ch.is_control() || ch == '\0')
        {
            return Err(RustFrontendError::Driver(format!(
                "invalid custom --cfg flag `{c}`"
            )));
        }
        parts.push("--cfg".to_string());
        parts.push(c.clone());
    }
    for rf in rustflags {
        if rf.trim().is_empty() || rf.chars().any(|ch| ch.is_control() || ch == '\0') {
            return Err(RustFrontendError::Driver(format!(
                "invalid custom rustflag `{rf}`"
            )));
        }
        parts.push(rf.clone());
    }
    if parts.is_empty() {
        Ok(None)
    } else {
        Ok(Some(parts.join("\x1f")))
    }
}

/// Which compiler outputs the consumer needs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DriverMode {
    /// One fresh MIR receipt from Cargo check, without requiring a linked artifact.
    Check,
    /// One receipt and the regular Cargo build artifacts.
    Build,
    /// A directory of receipts and the compiled artifacts for workspace coverage.
    Coverage,
}

/// Configuration for invoking `cargo` with `RUSTC_WRAPPER=cpp-contracts-rustc-driver`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DriverConfig {
    pub manifest_path: PathBuf,
    pub packages: Vec<String>,
    pub profile: String,
    pub features: Vec<String>,
    pub no_default_features: bool,
    pub toolchain: Option<String>,
    pub target_dir: PathBuf,
    pub mode: DriverMode,
    pub target_kind: RustTargetKind,
    pub extra_cfgs: Vec<String>,
    pub rustflags: Vec<String>,
}

/// Deterministic Cargo command + environment plan for invoking the pinned driver.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DriverInvocationPlan {
    pub program: String,
    pub args: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub output_path: PathBuf,
    pub nonce: String,
    pub driver: PinnedDriver,
}

/// One validated `<crate>-<metadata>.json` receipt file emitted in `DriverMode::Coverage`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageReceiptFile {
    /// Deterministic unit stem `<crate>-<metadata>`.
    pub unit_key: String,
    pub crate_name: String,
    pub metadata_hash: String,
    pub path: PathBuf,
    pub receipt_sha256: String,
    pub payload: Value,
}

/// Output of executing a `DriverMode::Coverage` driver invocation plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoveragePlanExecution {
    pub stdout: String,
    pub receipts: Vec<CoverageReceiptFile>,
}

/// Generate a fresh cryptographic random 128-bit hex nonce from OS entropy
/// (`/dev/urandom` on Unix) so concurrent or container runs never collide.
pub fn generate_random_nonce() -> Result<String, RustFrontendError> {
    let mut bytes = [0u8; 16];
    let mut urandom = File::open("/dev/urandom").map_err(|source| RustFrontendError::Io {
        path: PathBuf::from("/dev/urandom"),
        source,
    })?;
    urandom
        .read_exact(&mut bytes)
        .map_err(|source| RustFrontendError::Io {
            path: PathBuf::from("/dev/urandom"),
            source,
        })?;
    Ok(hex::encode(bytes))
}

/// Verify the pinned Rust nightly toolchain and its `librustc_driver*.so` sysroot library.
pub fn verify_toolchain(toolchain: &str) -> Result<ToolchainInfo, RustFrontendError> {
    if !is_safe_cargo_identifier(toolchain) {
        return Err(RustFrontendError::Driver(format!(
            "invalid Rust toolchain specifier `{toolchain}`"
        )));
    }
    let plus = format!("+{toolchain}");
    let ver = Command::new("rustc")
        .args([&plus, "--version", "--verbose"])
        .output()
        .map_err(|source| RustFrontendError::Io {
            path: PathBuf::from("rustc"),
            source,
        })?;
    if !ver.status.success() {
        let stderr = String::from_utf8_lossy(&ver.stderr);
        let stdout = String::from_utf8_lossy(&ver.stdout);
        let detail = if stderr.trim().is_empty() {
            stdout.trim()
        } else {
            stderr.trim()
        };
        return Err(RustFrontendError::Driver(format!(
            "pinned Rust toolchain `{toolchain}` is unavailable: {detail}"
        )));
    }
    let raw_version = String::from_utf8_lossy(&ver.stdout).trim().to_string();

    let sysroot_out = Command::new("rustc")
        .args([&plus, "--print", "sysroot"])
        .output()
        .map_err(|source| RustFrontendError::Io {
            path: PathBuf::from("rustc"),
            source,
        })?;
    if !sysroot_out.status.success() {
        return Err(RustFrontendError::Driver(format!(
            "failed to query sysroot for `{toolchain}`: {}",
            String::from_utf8_lossy(&sysroot_out.stderr).trim()
        )));
    }
    let sysroot = PathBuf::from(String::from_utf8_lossy(&sysroot_out.stdout).trim());
    let lib_dir = sysroot.join("lib");
    let has_driver_so = fs::read_dir(&lib_dir)
        .map_err(|_| {
            RustFrontendError::Driver(format!(
                "pinned toolchain `{toolchain}` lacks sysroot lib directory `{}`",
                lib_dir.display()
            ))
        })?
        .filter_map(Result::ok)
        .any(|entry| {
            entry.file_name().to_str().is_some_and(|name| {
                name.starts_with("librustc_driver") && name.ends_with(".so")
            })
        });
    if !has_driver_so {
        return Err(RustFrontendError::Driver(format!(
            "pinned toolchain `{toolchain}` lacks `rustc-dev` (librustc_driver*.so not found in {})",
            lib_dir.display()
        )));
    }

    let mut version_info = BTreeMap::new();
    for line in raw_version.lines() {
        if let Some((k, v)) = line.split_once(':') {
            version_info.insert(k.trim().to_string(), v.trim().to_string());
        } else if line.starts_with("rustc ") {
            version_info.insert("rustc_version_line".to_string(), line.trim().to_string());
        }
    }

    let host = version_info.get("host").ok_or_else(|| {
        RustFrontendError::Driver(format!(
            "pinned toolchain `{toolchain}` did not report a host triple in `rustc --version --verbose`"
        ))
    })?;
    let rustc_dev_dir = sysroot.join("lib").join("rustlib").join(host).join("lib");
    let has_rustc_dev = fs::read_dir(&rustc_dev_dir)
        .ok()
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .any(|entry| {
            entry.file_name().to_str().is_some_and(|name| {
                name.starts_with("librustc_abi-")
                    && (name.ends_with(".rmeta") || name.ends_with(".rlib"))
            })
        });
    if !has_rustc_dev {
        return Err(RustFrontendError::Driver(format!(
            "pinned toolchain `{toolchain}` lacks `rustc-dev` component (librustc_abi*.rmeta/.rlib not found in {})",
            rustc_dev_dir.display()
        )));
    }

    Ok(ToolchainInfo {
        toolchain: toolchain.to_string(),
        sysroot,
        lib_dir,
        version_info,
        raw_version,
    })
}

/// Build or verify the pinned `cpp-contracts-rustc-driver` helper binary under `toolchain`,
/// verifying `librustc_driver*.so` in the sysroot and recording the toolchain stamp atomically.
pub fn ensure_driver_built(
    toolchain: &str,
    driver_manifest: &Path,
    target_dir: Option<&Path>,
) -> Result<(PinnedDriver, ToolchainInfo), RustFrontendError> {
    let info = verify_toolchain(toolchain)?;
    let _ = open_regular_no_symlink(driver_manifest)?;
    let manifest = fs::canonicalize(driver_manifest).map_err(|source| RustFrontendError::Io {
        path: driver_manifest.to_path_buf(),
        source,
    })?;

    let effective_target = if let Some(dir) = target_dir {
        dir.to_path_buf()
    } else if let Ok(env_dir) = std::env::var("CPP_CONTRACTS_DRIVER_TARGET_DIR") {
        if !env_dir.trim().is_empty() {
            PathBuf::from(env_dir)
        } else {
            manifest
                .parent()
                .ok_or_else(|| {
                    RustFrontendError::Driver("driver manifest has no parent directory".into())
                })?
                .join("target")
        }
    } else {
        manifest
            .parent()
            .ok_or_else(|| {
                RustFrontendError::Driver("driver manifest has no parent directory".into())
            })?
            .join("target")
    };
    reject_symlink_ancestors(&effective_target, None)?;

    let plus = format!("+{toolchain}");
    let out = Command::new("cargo")
        .args([&plus, "build", "--manifest-path"])
        .arg(&manifest)
        .arg("--target-dir")
        .arg(&effective_target)
        .output()
        .map_err(|source| RustFrontendError::Io {
            path: PathBuf::from("cargo"),
            source,
        })?;
    let binary = effective_target
        .join("debug")
        .join("cpp-contracts-rustc-driver");
    if !out.status.success() || !binary.is_file() {
        return Err(RustFrontendError::Driver(format!(
            "failed to build rustc_driver helper under `{toolchain}`:\n{}",
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }

    let stamp_path = effective_target.join(DRIVER_TOOLCHAIN_STAMP);
    atomic_write_text(&stamp_path, &format!("{}\n", info.raw_version))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&stamp_path, fs::Permissions::from_mode(0o644));
    }
    let pinned = PinnedDriver::locate_and_pin(&binary, None)?;
    Ok((pinned, info))
}

/// Verify that a prebuilt `PinnedDriver` matches `toolchain_info` (both stamp file and live
/// dynamic linker probe against `toolchain_info.lib_dir`) and return required environment overrides.
pub fn verify_driver_toolchain_match(
    driver: &PinnedDriver,
    toolchain_info: &ToolchainInfo,
) -> Result<BTreeMap<String, String>, RustFrontendError> {
    let _ = PinnedDriver::locate_and_pin(&driver.path, Some(&driver.sha256))?;
    if let Some(target_dir) = driver.path.parent().and_then(Path::parent) {
        let stamp_path = target_dir.join(DRIVER_TOOLCHAIN_STAMP);
        if let Ok(meta) = fs::symlink_metadata(&stamp_path) {
            if meta.file_type().is_symlink() {
                return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
                    path: stamp_path,
                }));
            }
            if !meta.file_type().is_file() {
                return Err(RustFrontendError::Driver(
                    "invalid driver toolchain stamp".into(),
                ));
            }
            let recorded = read_regular_to_string(&stamp_path)?;
            let expected = format!("{}\n", toolchain_info.raw_version);
            if recorded != expected {
                return Err(RustFrontendError::Driver(format!(
                    "driver/toolchain mismatch: driver was built with `{}` but active toolchain is `{}`",
                    recorded.trim(),
                    toolchain_info.raw_version
                )));
            }
        }
    }

    let lib_dir_str = toolchain_info.lib_dir.to_string_lossy().to_string();
    let ld_library_path = match std::env::var("LD_LIBRARY_PATH") {
        Ok(existing) if !existing.is_empty() => format!("{lib_dir_str}:{existing}"),
        _ => lib_dir_str,
    };

    let probe = Command::new(&driver.path)
        .args(["rustc", "-vV"])
        .env("LD_LIBRARY_PATH", &ld_library_path)
        .output()
        .map_err(|source| RustFrontendError::Io {
            path: driver.path.clone(),
            source,
        })?;
    if !probe.status.success() {
        return Err(RustFrontendError::Driver(format!(
            "driver/toolchain mismatch: `{}` failed under `{}`: {}",
            driver.path.display(),
            toolchain_info.toolchain,
            String::from_utf8_lossy(&probe.stderr).trim()
        )));
    }

    let mut env = BTreeMap::new();
    env.insert("LD_LIBRARY_PATH".to_string(), ld_library_path);
    Ok(env)
}

fn collect_rs_files_no_symlink(
    base_root: &Path,
    dir: &Path,
    files: &mut BTreeMap<String, String>,
) -> Result<(), RustFrontendError> {
    let meta = fs::symlink_metadata(dir).map_err(|source| RustFrontendError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    if meta.file_type().is_symlink() {
        return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
            path: dir.to_path_buf(),
        }));
    }
    if !meta.file_type().is_dir() {
        return Err(RustFrontendError::Driver(format!(
            "expected source directory at `{}`",
            dir.display()
        )));
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|source| RustFrontendError::Io {
            path: dir.to_path_buf(),
            source,
        })?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|source| RustFrontendError::Io {
            path: dir.to_path_buf(),
            source,
        })?
        .into_iter()
        .map(|e| e.path())
        .collect();
    entries.sort();

    for path in entries {
        let entry_meta = fs::symlink_metadata(&path).map_err(|source| RustFrontendError::Io {
            path: path.clone(),
            source,
        })?;
        if entry_meta.file_type().is_symlink() {
            return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
                path,
            }));
        }
        if entry_meta.file_type().is_dir() {
            collect_rs_files_no_symlink(base_root, &path, files)?;
        } else if entry_meta.file_type().is_file()
            && path.extension().and_then(|s| s.to_str()) == Some("rs")
        {
            let rel = path
                .strip_prefix(base_root)
                .map_err(|_| {
                    RustFrontendError::Driver(format!(
                        "source path `{}` escaped verifier root `{}`",
                        path.display(),
                        base_root.display()
                    ))
                })?
                .to_string_lossy()
                .replace('\\', "/");
            files.insert(rel, sha256_file(&path)?);
        }
    }
    Ok(())
}

/// Compute a deterministic SHA-256 identity fingerprint over `rust/driver/` and
/// `rust/crates/contracts-frontend-rust/` (plus optional pinned `driver_binary`),
/// replacing the legacy Python frontend file list hash.
pub fn native_frontend_identity(
    verifier_root: &Path,
    driver_binary: Option<&Path>,
) -> Result<FrontendIdentity, RustFrontendError> {
    reject_symlink_ancestors(verifier_root, None)?;
    let driver_dir = verifier_root.join("rust/driver");
    let frontend_dir = verifier_root.join("rust/crates/contracts-frontend-rust");
    let has_verifier_tree = driver_dir.join("Cargo.toml").is_file()
        && frontend_dir.join("Cargo.toml").is_file();

    let mut files = BTreeMap::new();
    if has_verifier_tree || driver_binary.is_none() {
        for rel in [
            "rust/driver/Cargo.toml",
            "rust/driver/Cargo.lock",
            "rust/driver/rust-toolchain.toml",
            "rust/crates/contracts-frontend-rust/Cargo.toml",
        ] {
            let full = verifier_root.join(rel);
            let _ = open_regular_no_symlink(&full)?;
            files.insert(rel.to_string(), sha256_file(&full)?);
        }

        collect_rs_files_no_symlink(verifier_root, &driver_dir.join("src"), &mut files)?;
        collect_rs_files_no_symlink(verifier_root, &frontend_dir.join("src"), &mut files)?;
    }

    if let Some(bin) = driver_binary {
        let _ = open_regular_no_symlink(bin)?;
        files.insert("driver/binary".to_string(), sha256_file(bin)?);
        if !has_verifier_tree {
            if let Ok(exe) = std::env::current_exe() {
                if exe.is_file() {
                    files.insert("verifier/binary".to_string(), sha256_file(&exe)?);
                }
            }
        }
    }

    let fingerprint = canonical_json_sha256(&files)?;
    Ok(FrontendIdentity {
        name: "rust-rustc-mir".to_string(),
        version: RUST_FRONTEND_VERSION.to_string(),
        pinned_nightly: PINNED_NIGHTLY.to_string(),
        files,
        fingerprint,
    })
}

pub(crate) fn valid_package(name: &str) -> bool {
    is_safe_cargo_identifier(name)
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-'))
}

pub(crate) fn is_safe_cargo_identifier(s: &str) -> bool {
    !s.is_empty()
        && s.trim() == s
        && !s.starts_with('-')
        && !s
            .chars()
            .any(|c| c.is_whitespace() || c.is_control() || c == '\0')
}

/// Resolve Cargo's actual library target, including explicit `[lib].name`,
/// for the selected workspace package. Never infer it from the package name.
pub fn library_crate_name(
    manifest: &Path,
    package: &str,
    toolchain: Option<&str>,
) -> Result<String, RustFrontendError> {
    #[derive(Deserialize)]
    struct Workspace {
        packages: Vec<Package>,
    }
    #[derive(Deserialize)]
    struct Package {
        name: String,
        targets: Vec<Target>,
    }
    #[derive(Deserialize)]
    struct Target {
        name: String,
        kind: Vec<String>,
    }

    let _ = open_regular_no_symlink(manifest)?;
    let mut cmd = Command::new("cargo");
    if let Some(tc) = toolchain {
        if !is_safe_cargo_identifier(tc) {
            return Err(RustFrontendError::Driver(format!(
                "invalid Rust toolchain specifier `{tc}`"
            )));
        }
        cmd.arg(format!("+{tc}"));
    }
    let output = cmd
        .args([
            "metadata",
            "--locked",
            "--no-deps",
            "--format-version",
            "1",
            "--manifest-path",
        ])
        .arg(manifest)
        .output()
        .map_err(|e| RustFrontendError::Driver(format!("cargo metadata failed: {e}")))?;
    if !output.status.success() {
        return Err(RustFrontendError::Driver(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    let workspace: Workspace = serde_json::from_slice(&output.stdout)
        .map_err(|e| RustFrontendError::Driver(format!("invalid cargo metadata: {e}")))?;
    let mut libs = workspace
        .packages
        .into_iter()
        .filter(|p| p.name == package)
        .flat_map(|p| p.targets)
        .filter(|t| {
            t.kind.iter().any(|k| {
                matches!(
                    k.as_str(),
                    "lib" | "rlib" | "cdylib" | "dylib" | "staticlib" | "proc-macro"
                )
            })
        });
    match (libs.next(), libs.next()) {
        (Some(lib), None) => Ok(lib.name),
        _ => Err(RustFrontendError::Driver(format!(
            "expected one Cargo library target for package `{package}`"
        ))),
    }
}

/// Construct the driver plan and resolve ordinary library targets with Cargo metadata.
///
/// - When using `Check` or `Build`: requires exactly one package and a file `output_path`.
/// - When using `Coverage`: requires one or more distinct valid packages and a
///   directory `output_path` where the driver writes `<crate>-<metadata>.json` receipts.
pub fn build_driver_plan(
    config: &DriverConfig,
    driver: PinnedDriver,
    output_path: PathBuf,
    nonce: impl Into<String>,
) -> Result<DriverInvocationPlan, RustFrontendError> {
    if config.packages.is_empty() {
        return Err(RustFrontendError::Driver(
            "driver extraction requires at least one Cargo package".into(),
        ));
    }
    if config.mode != DriverMode::Coverage && config.packages.len() != 1 {
        return Err(RustFrontendError::Driver(
            "ordinary driver extraction requires exactly one Cargo package per output file".into(),
        ));
    }

    let mut seen_packages = BTreeSet::new();
    let mut seen_crates = BTreeSet::new();
    for package in &config.packages {
        if !valid_package(package) {
            return Err(RustFrontendError::Driver(format!(
                "invalid Cargo package name {package:?}"
            )));
        }
        if !seen_packages.insert(package.as_str()) {
            return Err(RustFrontendError::Driver(format!(
                "duplicate Cargo package {package:?} in driver plan"
            )));
        }
        let crate_name = package.replace('-', "_");
        if !seen_crates.insert(crate_name.clone()) {
            return Err(RustFrontendError::Driver(format!(
                "ambiguous Cargo crate name {crate_name:?} in driver plan"
            )));
        }
    }

    if !is_safe_cargo_identifier(&config.profile) {
        return Err(RustFrontendError::Driver(format!(
            "invalid Cargo profile name {:?}",
            config.profile
        )));
    }
    for feat in &config.features {
        if !is_safe_cargo_identifier(feat) {
            return Err(RustFrontendError::Driver(format!(
                "invalid Cargo feature name {feat:?}"
            )));
        }
    }
    let nonce = nonce.into();
    if nonce.trim().is_empty() || nonce.contains('\0') {
        return Err(RustFrontendError::Driver(
            "extraction nonce must be non-empty and contain no NUL bytes".to_string(),
        ));
    }

    // Validate manifest_path is a regular non-symlink file, and target_dir / output_path
    // have no symlinked ancestors or symlink targets.
    let _ = open_regular_no_symlink(&config.manifest_path)?;
    reject_symlink_ancestors(&config.target_dir, None)?;
    reject_symlink_ancestors(&output_path, None)?;
    if let Ok(meta) = fs::symlink_metadata(&output_path) {
        if meta.file_type().is_symlink() {
            return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
                path: output_path,
            }));
        }
        if config.mode == DriverMode::Coverage {
            if !meta.file_type().is_dir() {
                return Err(RustFrontendError::Driver(format!(
                    "coverage output path `{}` must be a directory, not a file",
                    output_path.display()
                )));
            }
        } else if meta.file_type().is_dir() {
            return Err(RustFrontendError::Schema(SchemaError::NotRegularFile {
                path: output_path,
            }));
        }
    }

    let mut args = Vec::new();
    if let Some(ref tc) = config.toolchain {
        if !is_safe_cargo_identifier(tc) {
            return Err(RustFrontendError::Driver(format!(
                "invalid Rust toolchain specifier `{tc}`"
            )));
        }
        args.push(format!("+{tc}"));
    }
    match &config.target_kind {
        RustTargetKind::Lib => {}
        RustTargetKind::Bin(name) | RustTargetKind::Example(name) | RustTargetKind::Bench(name) => {
            if !is_safe_cargo_identifier(name) {
                return Err(RustFrontendError::Driver(format!(
                    "invalid Cargo target name `{name}`"
                )));
            }
        }
    }
    args.extend([
        match config.mode {
            DriverMode::Check => "check",
            DriverMode::Build | DriverMode::Coverage => "build",
        }
        .to_string(),
        "--locked".to_string(),
    ]);
    args.extend(config.target_kind.cargo_args());
    args.extend([
        "--manifest-path".to_string(),
        config.manifest_path.to_string_lossy().to_string(),
        "--target-dir".to_string(),
        config.target_dir.to_string_lossy().to_string(),
        "--profile".to_string(),
        config.profile.clone(),
        "--message-format=json-render-diagnostics".to_string(),
    ]);
    for package in &config.packages {
        args.extend(["-p".to_string(), package.clone()]);
    }
    if config.no_default_features {
        args.push("--no-default-features".to_string());
    }
    if !config.features.is_empty() {
        args.push("--features".to_string());
        args.push(config.features.join(","));
    }

    let mut env = BTreeMap::new();
    env.insert(
        "RUSTC_WRAPPER".to_string(),
        driver.path.to_string_lossy().to_string(),
    );
    env.insert(
        "CPP_CONTRACTS_RUST_EXTRACT_OUT".to_string(),
        output_path.to_string_lossy().to_string(),
    );
    env.insert(
        "CPP_CONTRACTS_RUST_EXTRACT_NONCE".to_string(),
        nonce.clone(),
    );
    let target_crates: Vec<String> = match &config.target_kind {
        RustTargetKind::Lib if config.mode != DriverMode::Coverage => vec![library_crate_name(
            &config.manifest_path,
            &config.packages[0],
            config.toolchain.as_deref(),
        )?],
        RustTargetKind::Lib => config
            .packages
            .iter()
            .map(|p| p.replace('-', "_"))
            .collect(),
        other => vec![other.target_crate_name("")],
    };
    env.insert(
        "CPP_CONTRACTS_RUST_TARGET_CRATE".to_string(),
        target_crates.join(","),
    );
    if let Some(encoded) = encode_cargo_rustflags(&config.extra_cfgs, &config.rustflags)? {
        env.insert("CARGO_ENCODED_RUSTFLAGS".to_string(), encoded);
    }
    if config.mode == DriverMode::Coverage {
        env.insert("CPP_CONTRACTS_RUST_COVERAGE".to_string(), "1".to_string());
    }
    env.insert("CARGO_INCREMENTAL".to_string(), "0".to_string());

    Ok(DriverInvocationPlan {
        program: "cargo".to_string(),
        args,
        env,
        output_path,
        nonce,
        driver,
    })
}

fn parse_coverage_receipt_filename(file_name: &str) -> Result<(String, String), RustFrontendError> {
    let stem = file_name.strip_suffix(".json").ok_or_else(|| {
        RustFrontendError::Driver(format!(
            "coverage receipt `{file_name}` must have `.json` suffix"
        ))
    })?;
    let (crate_name, metadata) = stem.rsplit_once('-').ok_or_else(|| {
        RustFrontendError::Driver(format!(
            "coverage receipt `{file_name}` must match `<crate>-<metadata>.json`"
        ))
    })?;
    if crate_name.is_empty()
        || !crate_name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(RustFrontendError::Driver(format!(
            "invalid crate name in coverage receipt filename `{file_name}`"
        )));
    }
    if metadata.is_empty()
        || !metadata
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return Err(RustFrontendError::Driver(format!(
            "invalid metadata hash in coverage receipt filename `{file_name}`"
        )));
    }
    Ok((crate_name.to_string(), metadata.to_string()))
}

/// Deterministically read and validate all `<crate>-<metadata>.json` coverage receipts
/// from `dir`, rejecting symlinks, malformed filenames, stale nonces, crate mismatches,
/// and duplicate receipts.
pub fn read_coverage_directory(
    dir: &Path,
    expected_nonce: &str,
) -> Result<Vec<CoverageReceiptFile>, RustFrontendError> {
    if expected_nonce.trim().is_empty() || expected_nonce.contains('\0') {
        return Err(RustFrontendError::Driver(
            "expected coverage nonce must be non-empty and contain no NUL bytes".into(),
        ));
    }
    reject_symlink_ancestors(dir, None)?;
    let dir_meta = fs::symlink_metadata(dir).map_err(|source| RustFrontendError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    if dir_meta.file_type().is_symlink() {
        return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
            path: dir.to_path_buf(),
        }));
    }
    if !dir_meta.file_type().is_dir() {
        return Err(RustFrontendError::Driver(format!(
            "coverage output path `{}` is not a directory",
            dir.display()
        )));
    }

    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|source| RustFrontendError::Io {
            path: dir.to_path_buf(),
            source,
        })?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|source| RustFrontendError::Io {
            path: dir.to_path_buf(),
            source,
        })?
        .into_iter()
        .map(|e| e.path())
        .collect();
    entries.sort();

    let mut receipts = Vec::new();
    let mut seen_keys = BTreeSet::new();
    for path in entries {
        let meta = fs::symlink_metadata(&path).map_err(|source| RustFrontendError::Io {
            path: path.clone(),
            source,
        })?;
        if meta.file_type().is_symlink() {
            return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
                path,
            }));
        }
        if meta.file_type().is_dir() {
            continue;
        }
        let Some(file_name) = path.file_name().and_then(|s| s.to_str()) else {
            return Err(RustFrontendError::Driver(format!(
                "non-UTF-8 entry in coverage output directory `{}`",
                dir.display()
            )));
        };
        if !file_name.ends_with(".json") {
            continue;
        }
        if !meta.file_type().is_file() {
            return Err(RustFrontendError::Schema(SchemaError::NotRegularFile {
                path,
            }));
        }

        let (crate_name, metadata_hash) = parse_coverage_receipt_filename(file_name)?;
        let unit_key = format!("{crate_name}-{metadata_hash}");
        if !seen_keys.insert(unit_key.clone()) {
            return Err(RustFrontendError::Driver(format!(
                "duplicate coverage receipt `{unit_key}`"
            )));
        }

        let raw_json = read_regular_to_string(&path)?;
        let receipt_sha256 = sha256_bytes(raw_json.as_bytes());
        let mut de = serde_json::Deserializer::from_str(&raw_json);
        de.disable_recursion_limit();
        let payload = <Value as serde::Deserialize>::deserialize(&mut de)?;
        de.end()?;

        if payload.get("nonce").and_then(Value::as_str) != Some(expected_nonce) {
            return Err(RustFrontendError::Driver(format!(
                "stale or missing nonce in coverage receipt `{file_name}`"
            )));
        }
        if payload.get("schema_version").and_then(Value::as_u64) != Some(1)
            || payload.get("kind").and_then(Value::as_str) != Some("rust-mir-extraction")
        {
            return Err(RustFrontendError::Driver(format!(
                "unsupported schema or kind in coverage receipt `{file_name}`"
            )));
        }
        if payload.get("crate_name").and_then(Value::as_str) != Some(crate_name.as_str()) {
            return Err(RustFrontendError::Driver(format!(
                "coverage receipt `{file_name}` crate_name does not match filename `{crate_name}`"
            )));
        }
        if !payload.get("coverage").is_some_and(Value::is_object) {
            return Err(RustFrontendError::Driver(format!(
                "coverage receipt `{file_name}` missing `coverage` payload object"
            )));
        }

        receipts.push(CoverageReceiptFile {
            unit_key,
            crate_name,
            metadata_hash,
            path,
            receipt_sha256,
            payload,
        });
    }

    if receipts.is_empty() {
        return Err(RustFrontendError::Driver(format!(
            "no coverage receipts produced in `{}` (warm Cargo cache may have skipped RUSTC_WRAPPER)",
            dir.display()
        )));
    }
    Ok(receipts)
}

// The execution plan crosses a serialization boundary. Check both Cargo's
// selection and the compiler wrapper's independent environment before running.
fn selected_crate(plan: &DriverInvocationPlan, profile: &str) -> Result<String, RustFrontendError> {
    let argument = |flag: &str| {
        let mut values = plan
            .args
            .windows(2)
            .filter(|p| p[0] == flag)
            .map(|p| p[1].as_str());
        let first = values.next()?;
        values.next().is_none().then_some(first)
    };
    let package = argument("-p")
        .ok_or_else(|| RustFrontendError::Driver("expected one package in driver plan".into()))?;
    let mut explicit_targets = Vec::new();
    for flag in ["--bin", "--example", "--bench"] {
        let count = plan.args.iter().filter(|a| a.as_str() == flag).count();
        if count > 1 {
            return Err(RustFrontendError::Driver(
                "driver plan disagrees with the ordinary crate, profile, output or wrapper selection"
                    .into(),
            ));
        }
        if count == 1 {
            let Some(name) = argument(flag) else {
                return Err(RustFrontendError::Driver(
                    "driver plan disagrees with the ordinary crate, profile, output or wrapper selection"
                        .into(),
                ));
            };
            explicit_targets.push(name);
        }
    }
    let has_lib = plan.args.iter().any(|a| a == "--lib");
    if explicit_targets.len() > 1 || (has_lib && !explicit_targets.is_empty()) {
        return Err(RustFrontendError::Driver(
            "driver plan disagrees with the ordinary crate, profile, output or wrapper selection"
                .into(),
        ));
    }
    let target = match explicit_targets.first() {
        Some(name) => {
            if !is_safe_cargo_identifier(name) {
                return Err(RustFrontendError::Driver(
                    "driver plan disagrees with the ordinary crate, profile, output or wrapper selection"
                        .into(),
                ));
            }
            name.replace('-', "_")
        }
        None if has_lib => {
            let manifest = argument("--manifest-path").ok_or_else(|| {
                RustFrontendError::Driver("expected one manifest in driver plan".into())
            })?;
            let toolchain = plan.args.first().and_then(|arg| arg.strip_prefix('+'));
            library_crate_name(Path::new(manifest), package, toolchain)?
        }
        None => {
            return Err(RustFrontendError::Driver(
                "missing Cargo target selection".into(),
            ))
        }
    };
    let env = |key: &str| plan.env.get(key).map(String::as_str);
    if !valid_package(package)
        || !is_safe_cargo_identifier(profile)
        || argument("--profile") != Some(profile)
        || plan.args.iter().any(|arg| {
            matches!(
                arg.as_str(),
                "--release" | "-r" | "--workspace" | "--all" | "--package"
            ) || arg.starts_with("--package=")
                || arg.starts_with("--profile=")
                || (arg.starts_with("-p") && arg != "-p")
        })
        || env("CPP_CONTRACTS_RUST_TARGET_CRATE") != Some(target.as_str())
        || env("CPP_CONTRACTS_RUST_COVERAGE").is_some()
        || env("CPP_CONTRACTS_RUST_EXTRACT_NONCE") != Some(plan.nonce.as_str())
        || env("CPP_CONTRACTS_RUST_EXTRACT_OUT") != plan.output_path.to_str()
        || env("RUSTC_WRAPPER") != plan.driver.path.to_str()
    {
        return Err(RustFrontendError::Driver(
            "driver plan disagrees with the ordinary crate, profile, output or wrapper selection"
                .into(),
        ));
    }
    Ok(target)
}

fn validate_coverage_plan(
    plan: &DriverInvocationPlan,
    profile: &str,
) -> Result<BTreeSet<String>, RustFrontendError> {
    let mut packages = Vec::new();
    for pair in plan.args.windows(2) {
        if pair[0] == "-p" {
            packages.push(pair[1].as_str());
        }
    }
    let profile_args: Vec<&str> = plan
        .args
        .windows(2)
        .filter(|p| p[0] == "--profile")
        .map(|p| p[1].as_str())
        .collect();
    let env = |key: &str| plan.env.get(key).map(String::as_str);
    let expected_crates: Vec<String> = packages.iter().map(|p| p.replace('-', "_")).collect();
    if packages.is_empty()
        || packages.iter().any(|p| !valid_package(p))
        || !is_safe_cargo_identifier(profile)
        || profile_args != [profile]
        || env("CPP_CONTRACTS_RUST_COVERAGE") != Some("1")
        || env("CPP_CONTRACTS_RUST_TARGET_CRATE") != Some(expected_crates.join(",").as_str())
        || env("CPP_CONTRACTS_RUST_EXTRACT_NONCE") != Some(plan.nonce.as_str())
        || env("CPP_CONTRACTS_RUST_EXTRACT_OUT") != plan.output_path.to_str()
        || env("RUSTC_WRAPPER") != plan.driver.path.to_str()
    {
        return Err(RustFrontendError::Driver(
            "coverage driver plan disagrees with coverage crate, profile, output or wrapper selection"
                .into(),
        ));
    }
    Ok(expected_crates.into_iter().collect())
}

/// Execute an ordinary (non-coverage) `DriverInvocationPlan`, read the emitted extraction JSON
/// safely via `fs_safe`, verify the nonce, and return the validated `RustExtractionReport`.
pub fn execute_driver_plan(
    plan: &DriverInvocationPlan,
    profile: &str,
) -> Result<RustExtractionReport, RustFrontendError> {
    let target = selected_crate(plan, profile)?;
    // Re-verify pinned driver right before execution to prevent TOCTOU swap.
    let _ = PinnedDriver::locate_and_pin(&plan.driver.path, Some(&plan.driver.sha256))?;
    reject_symlink_ancestors(&plan.output_path, None)?;

    // Reject symlinks/directories at output_path and remove any stale regular file
    // so a warm Cargo cache hit that skips RUSTC_WRAPPER can never reuse stale output.
    if let Ok(meta) = fs::symlink_metadata(&plan.output_path) {
        if meta.file_type().is_symlink() {
            return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
                path: plan.output_path.clone(),
            }));
        }
        if !meta.file_type().is_file() {
            return Err(RustFrontendError::Schema(SchemaError::NotRegularFile {
                path: plan.output_path.clone(),
            }));
        }
        fs::remove_file(&plan.output_path).map_err(|source| RustFrontendError::Io {
            path: plan.output_path.clone(),
            source,
        })?;
    }

    let mut cmd = Command::new(&plan.program);
    cmd.env_remove("CPP_CONTRACTS_RUST_COVERAGE")
        .env_remove("CPP_CONTRACTS_RUST_VERIFY_INSTANCES")
        .env_remove("CPP_CONTRACTS_RUST_POLL_PROVIDERS")
        .env_remove("CPP_CONTRACTS_RUST_SPECIALIZATIONS")
        .env_remove("CPP_CONTRACTS_RUST_MEMORY")
        .env_remove("CPP_CONTRACTS_RUST_PRIMARY_UNITS")
        .env_remove("CPP_CONTRACTS_RUST_LIBRARY_UNITS")
        .args(&plan.args);
    for (k, v) in &plan.env {
        cmd.env(k, v);
    }
    // Ordinary extraction reads the receipt file. Only coverage uses Cargo's JSON stream.
    cmd.stdout(std::process::Stdio::null());
    let output = cmd.output().map_err(|source| RustFrontendError::Io {
        path: PathBuf::from(&plan.program),
        source,
    })?;
    if !output.status.success() {
        return Err(RustFrontendError::Driver(format!(
            "cargo driver invocation failed with status {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    if !plan.output_path.exists() {
        return Err(RustFrontendError::Driver(format!(
            "driver output `{}` was not produced (warm Cargo cache may have skipped RUSTC_WRAPPER)",
            plan.output_path.display()
        )));
    }
    let raw_json = read_regular_to_string(&plan.output_path)?;
    let report = parse_driver_output(&raw_json, &plan.nonce, profile)?;
    if report.extraction.crate_name != target {
        return Err(RustFrontendError::Driver(format!(
            "driver returned {} instead of {target}",
            report.extraction.crate_name
        )));
    }
    Ok(report)
}

/// Execute a `DriverMode::Coverage` `DriverInvocationPlan`, clearing any stale `.json` receipts
/// from the output directory before invocation and validating every emitted `<crate>-<metadata>.json`.
pub fn execute_coverage_plan(
    plan: &DriverInvocationPlan,
    profile: &str,
) -> Result<CoveragePlanExecution, RustFrontendError> {
    let expected_crates = validate_coverage_plan(plan, profile)?;
    let _ = PinnedDriver::locate_and_pin(&plan.driver.path, Some(&plan.driver.sha256))?;
    reject_symlink_ancestors(&plan.output_path, None)?;

    match fs::symlink_metadata(&plan.output_path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
                    path: plan.output_path.clone(),
                }));
            }
            if !meta.file_type().is_dir() {
                return Err(RustFrontendError::Driver(format!(
                    "coverage output path `{}` must be a directory",
                    plan.output_path.display()
                )));
            }
            // Clear stale .json receipts to fail closed on warm Cargo cache hits.
            for entry in fs::read_dir(&plan.output_path).map_err(|source| RustFrontendError::Io {
                path: plan.output_path.clone(),
                source,
            })? {
                let entry = entry.map_err(|source| RustFrontendError::Io {
                    path: plan.output_path.clone(),
                    source,
                })?;
                let path = entry.path();
                let entry_meta = fs::symlink_metadata(&path).map_err(|source| RustFrontendError::Io {
                    path: path.clone(),
                    source,
                })?;
                if entry_meta.file_type().is_symlink() {
                    return Err(RustFrontendError::Schema(SchemaError::SymlinkRejected {
                        path,
                    }));
                }
                if entry_meta.file_type().is_file()
                    && path.extension().and_then(|s| s.to_str()) == Some("json")
                {
                    fs::remove_file(&path).map_err(|source| RustFrontendError::Io {
                        path,
                        source,
                    })?;
                }
            }
        }
        Err(_) => {
            fs::create_dir_all(&plan.output_path).map_err(|source| RustFrontendError::Io {
                path: plan.output_path.clone(),
                source,
            })?;
        }
    }

    let mut cmd = Command::new(&plan.program);
    cmd.args(&plan.args);
    for (k, v) in &plan.env {
        cmd.env(k, v);
    }
    let output = cmd.output().map_err(|source| RustFrontendError::Io {
        path: PathBuf::from(&plan.program),
        source,
    })?;
    if !output.status.success() {
        return Err(RustFrontendError::Driver(format!(
            "cargo coverage driver invocation failed with status {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }

    let receipts = read_coverage_directory(&plan.output_path, &plan.nonce)?;
    let observed_crates: BTreeSet<String> =
        receipts.iter().map(|r| r.crate_name.clone()).collect();
    if observed_crates != expected_crates {
        return Err(RustFrontendError::Driver(format!(
            "coverage receipts crates {observed_crates:?} do not match expected crates {expected_crates:?}"
        )));
    }

    Ok(CoveragePlanExecution {
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        receipts,
    })
}

#[cfg(test)]
mod target_and_cfg_tests {
    use super::*;

    #[test]
    fn target_kind_and_custom_cfgs_encode_into_driver_plan() {
        let tmp = tempfile::tempdir().unwrap();
        let manifest = tmp.path().join("Cargo.toml");
        fs::write(&manifest, "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n").unwrap();
        let fake_driver = tmp.path().join("driver");
        fs::write(&fake_driver, b"#!/bin/sh\n").unwrap();
        let pinned = PinnedDriver::locate_and_pin(&fake_driver, None).unwrap();

        let cfg = DriverConfig {
            manifest_path: manifest,
            packages: vec!["examples".into()],
            profile: "dev".into(),
            features: vec![],
            no_default_features: false,
            toolchain: None,
            target_dir: tmp.path().join("target"),
            mode: DriverMode::Build,
            target_kind: RustTargetKind::Example("hello-world".into()),
            extra_cfgs: vec!["custom_unstable".into()],
            rustflags: vec!["-Cdebuginfo=0".into()],
        };
        let output = tmp.path().join("out.json");
        let plan = build_driver_plan(&cfg, pinned.clone(), output.clone(), "abcd").unwrap();
        assert_eq!(plan.args[0], "build");
        let check = DriverConfig { mode: DriverMode::Check, ..cfg };
        let checked = build_driver_plan(&check, pinned, output, "abcd").unwrap();
        assert_eq!(checked.args[0], "check");
        assert_eq!(checked.args[1..], plan.args[1..]);
        assert_eq!(checked.env, plan.env);
        assert!(plan.args.windows(2).any(|w| w == ["--example", "hello-world"]));
        assert_eq!(
            plan.env.get("CPP_CONTRACTS_RUST_TARGET_CRATE").map(String::as_str),
            Some("hello_world")
        );
        assert_eq!(
            plan.env.get("CARGO_ENCODED_RUSTFLAGS").map(String::as_str),
            Some("--cfg\x1fcustom_unstable\x1f-Cdebuginfo=0")
        );

        assert!(encode_cargo_rustflags(&["bad flag".into()], &[]).is_err());
        assert!(encode_cargo_rustflags(&[], &["\0".into()]).is_err());
        assert_eq!(selected_crate(&plan, "dev").unwrap(), "hello_world");
    }
}
