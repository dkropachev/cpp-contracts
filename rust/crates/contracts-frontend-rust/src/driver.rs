//! Native Rust orchestrator invoking the pinned `cpp-contracts-rustc-driver` binary.
//!
//! Enforces:
//! - Symlink-free SHA-256 pinning of the `cpp-contracts-rustc-driver` binary via `fs_safe`.
//! - Fresh per-invocation nonce so warm Cargo cache hits skipping `RUSTC_WRAPPER` fail closed.
//! - Strongly typed parsing of extracted MIR/contract JSON into `SharedVerificationUnit`.
//! - Strict separation of `AnnotationStatus` (`pending`/`ready`) from `ProofStatus`
//!   (always `ProofStatus::Unproved` on extraction) and `progress.discharged_by_safety == false`.

use contracts_schema::{
    is_valid_sha256_hex, open_regular_no_symlink, read_regular_to_string, reject_symlink_ancestors,
    sha256_file, SchemaError,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::error::RustFrontendError;
mod clauses;
mod lowering;
mod receipt;
pub use receipt::{
    parse_driver_output, ContractMetadata, RawDriverExtraction, RawRustFunction, RustDefinition,
    RustExtractionReport, Translation,
};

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
        let _ = open_regular_no_symlink(driver_path)?;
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
    pub coverage_mode: bool,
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

fn valid_package(name: &str) -> bool {
    is_safe_cargo_identifier(name)
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-'))
}

fn is_safe_cargo_identifier(s: &str) -> bool {
    !s.is_empty()
        && s.trim() == s
        && !s.starts_with('-')
        && !s
            .chars()
            .any(|c| c.is_whitespace() || c.is_control() || c == '\0')
}

/// Construct the exact Cargo invocation plan without side effects.
pub fn build_driver_plan(
    config: &DriverConfig,
    driver: PinnedDriver,
    output_path: PathBuf,
    nonce: impl Into<String>,
) -> Result<DriverInvocationPlan, RustFrontendError> {
    let [package] = config.packages.as_slice() else {
        return Err(RustFrontendError::Driver(
            "ordinary driver extraction requires exactly one Cargo package per output file".into(),
        ));
    };
    if config.coverage_mode {
        return Err(RustFrontendError::Driver(
            "workspace coverage emits a directory of separate coverage records".into(),
        ));
    }
    if !valid_package(package) {
        return Err(RustFrontendError::Driver(format!(
            "invalid Cargo package name {package:?}"
        )));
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
        if meta.file_type().is_dir() {
            return Err(RustFrontendError::Schema(SchemaError::NotRegularFile {
                path: output_path,
            }));
        }
    }

    let mut args = Vec::new();
    if let Some(ref tc) = config.toolchain {
        if tc.trim().is_empty() || tc.starts_with('-') {
            return Err(RustFrontendError::Driver(format!(
                "invalid Rust toolchain specifier `{tc}`"
            )));
        }
        args.push(format!("+{tc}"));
    }
    args.extend([
        "build".to_string(),
        "--locked".to_string(),
        "--lib".to_string(),
        "--manifest-path".to_string(),
        config.manifest_path.to_string_lossy().to_string(),
        "--target-dir".to_string(),
        config.target_dir.to_string_lossy().to_string(),
        "--profile".to_string(),
        config.profile.clone(),
        "--message-format=json-render-diagnostics".to_string(),
    ]);
    args.extend(["-p".to_string(), package.clone()]);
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
    env.insert(
        "CPP_CONTRACTS_RUST_TARGET_CRATE".to_string(),
        package.replace('-', "_"),
    );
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
    let target = package.replace('-', "_");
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

/// Execute a `DriverInvocationPlan`, read the emitted extraction JSON safely via `fs_safe`,
/// verify the nonce, and return the validated `RustExtractionReport`.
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
        .args(&plan.args);
    for (k, v) in &plan.env {
        cmd.env(k, v);
    }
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
