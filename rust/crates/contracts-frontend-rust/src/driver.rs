//! Native Rust orchestrator invoking the pinned `cpp-contracts-rustc-driver` binary.
//!
//! Enforces:
//! - Symlink-free SHA-256 pinning of the `cpp-contracts-rustc-driver` binary via `fs_safe`.
//! - Fresh per-invocation nonce so warm Cargo cache hits skipping `RUSTC_WRAPPER` fail closed.
//! - Strongly typed parsing of extracted MIR/contract JSON into `SharedVerificationUnit`.
//! - Strict separation of `AnnotationStatus` (`pending`/`ready`) from `ProofStatus`
//!   (always `ProofStatus::Unproved` on extraction) and `progress.discharged_by_safety == false`.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, open_regular_no_symlink, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, sha256_file, AnnotationStatus, ProgressRecord,
    ProofStatus, SchemaError,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::error::RustFrontendError;
use crate::shared_ir::{
    SharedContract, SharedExpr, SharedLanguage, SharedParameter, SharedType,
    SharedVerificationUnit, SourceLocation, SourceSpan, SHARED_IR_SCHEMA_VERSION,
    SHARED_IR_SEMANTICS,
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
    if config.packages.is_empty() {
        return Err(RustFrontendError::Driver(
            "DriverConfig.packages must contain at least one package".to_string(),
        ));
    }
    for pkg in &config.packages {
        if !is_safe_cargo_identifier(pkg) {
            return Err(RustFrontendError::Driver(format!(
                "invalid Cargo package name {pkg:?} (must be non-empty, must not start with `-`, and must contain no whitespace or control chars)"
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
    for pkg in &config.packages {
        args.push("-p".to_string());
        args.push(pkg.clone());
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
    env.insert("CPP_CONTRACTS_RUST_EXTRACT_NONCE".to_string(), nonce.clone());
    env.insert(
        "CPP_CONTRACTS_RUST_TARGET_CRATE".to_string(),
        config
            .packages
            .iter()
            .map(|p| p.replace('-', "_"))
            .collect::<Vec<_>>()
            .join(","),
    );
    env.insert("CARGO_INCREMENTAL".to_string(), "0".to_string());
    if config.coverage_mode {
        env.insert("CPP_CONTRACTS_RUST_COVERAGE".to_string(), "1".to_string());
    }

    Ok(DriverInvocationPlan {
        program: "cargo".to_string(),
        args,
        env,
        output_path,
        nonce,
        driver,
    })
}

/// Raw function record emitted by `cpp-contracts-rustc-driver`.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawRustFunction {
    pub def_path: String,
    pub file: String,
    pub line: u32,
    #[serde(default)]
    pub column: u32,
    #[serde(default)]
    pub offset: u32,
    #[serde(default)]
    pub end_line: Option<u32>,
    #[serde(default)]
    pub end_column: Option<u32>,
    #[serde(default)]
    pub end_offset: Option<u32>,
    pub source_sha256: String,
    #[serde(default)]
    pub parameters: Vec<SharedParameter>,
    pub return_type: SharedType,
    #[serde(default)]
    pub body: Option<SharedExpr>,
    #[serde(default)]
    pub annotation_status: Option<AnnotationStatus>,
    #[serde(default)]
    pub requires: Vec<String>,
    #[serde(default)]
    pub ensures: Vec<String>,
    #[serde(default)]
    pub modifies: Vec<String>,
    #[serde(default)]
    pub invariants: Vec<String>,
    #[serde(default)]
    pub assumptions: Vec<String>,
    #[serde(default)]
    pub progress: Option<ProgressRecord>,
    #[serde(default)]
    pub mir_metadata: BTreeMap<String, Value>,
}

/// Raw JSON extraction envelope emitted by `cpp-contracts-rustc-driver`.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawDriverExtraction {
    pub driver_version: String,
    pub crate_name: String,
    pub mir_stage: String,
    pub nonce: String,
    #[serde(default)]
    pub rustc_args: Vec<String>,
    #[serde(default)]
    pub functions: Vec<RawRustFunction>,
    #[serde(default)]
    pub events: Value,
}

/// Validated native Rust extraction report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustExtractionReport {
    pub schema_version: u32,
    pub kind: String,
    pub driver_version: String,
    pub crate_name: String,
    pub mir_stage: String,
    pub profile: String,
    pub proof_status: ProofStatus,
    pub units: Vec<SharedVerificationUnit>,
    pub fingerprint: String,
}

#[derive(Serialize)]
struct ReportFingerprintPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    driver_version: &'a str,
    crate_name: &'a str,
    mir_stage: &'a str,
    profile: &'a str,
    proof_status: ProofStatus,
    units: &'a [SharedVerificationUnit],
}

/// Parse and validate raw `cpp-contracts-rustc-driver` JSON output into a sealed
/// `RustExtractionReport` of `SharedVerificationUnit` records.
///
/// Fails closed on:
/// - Unknown JSON fields (`#[serde(deny_unknown_fields)]`).
/// - Nonce mismatch (warm Cargo cache hit skipping `RUSTC_WRAPPER`).
/// - Invalid `AnnotationStatus` (e.g., `"proved"` rejected by serde!).
/// - `progress.discharged_by_safety == true` or empty conditional progress premises.
/// - Invalid types, expressions, paths, or digests.
pub fn parse_driver_output(
    raw_json: &str,
    expected_nonce: &str,
    profile: &str,
) -> Result<RustExtractionReport, RustFrontendError> {
    let raw: RawDriverExtraction = serde_json::from_str(raw_json)?;
    if raw.nonce != expected_nonce {
        return Err(RustFrontendError::Driver(format!(
            "extraction nonce mismatch (expected {expected_nonce:?}, got {:?}); warm Cargo cache may have skipped RUSTC_WRAPPER",
            raw.nonce
        )));
    }
    if raw.crate_name.trim().is_empty() || raw.mir_stage.trim().is_empty() {
        return Err(RustFrontendError::Driver(
            "driver output missing crate_name or mir_stage".to_string(),
        ));
    }

    let mut units = Vec::with_capacity(raw.functions.len());
    let mut seen_def_paths = BTreeSet::new();
    let mut seen_ids = BTreeSet::new();
    for func in raw.functions {
        if !seen_def_paths.insert(func.def_path.clone()) {
            return Err(RustFrontendError::Driver(format!(
                "duplicate extracted Rust function def_path `{}` in driver output",
                func.def_path
            )));
        }
        // Validate progress explicitly before building SharedContract.
        if let Some(ref progress) = func.progress {
            progress.validate().map_err(|e| {
                RustFrontendError::SharedIr(format!(
                    "function `{}` progress record invalid: {e}",
                    func.def_path
                ))
            })?;
        }

        let canonical_id_seed = format!("{}::{}::{}", raw.crate_name, func.def_path, profile);
        let id = format!("rustc:{}", sha256_bytes(canonical_id_seed.as_bytes()));
        if !seen_ids.insert(id.clone()) {
            return Err(RustFrontendError::Driver(format!(
                "duplicate extracted Rust unit id `{id}` in driver output"
            )));
        }

        let begin = SourceLocation {
            file: func.file.clone(),
            line: func.line,
            column: func.column,
            offset: func.offset,
        };
        let end = SourceLocation {
            file: func.file,
            line: func.end_line.unwrap_or(func.line),
            column: func.end_column.unwrap_or(func.column),
            offset: func.end_offset.unwrap_or(func.offset),
        };

        // Extraction NEVER claims proofs: proof_status is always Unproved.
        let contract = SharedContract {
            annotation_status: func.annotation_status.unwrap_or(AnnotationStatus::Pending),
            proof_status: ProofStatus::Unproved,
            requires: func.requires,
            ensures: func.ensures,
            modifies: func.modifies,
            invariants: func.invariants,
            progress: func.progress,
            assumptions: func.assumptions,
        };

        let unit = SharedVerificationUnit {
            schema_version: SHARED_IR_SCHEMA_VERSION,
            semantics: SHARED_IR_SEMANTICS.to_string(),
            language: SharedLanguage::Rust,
            id,
            qualified_name: func.def_path,
            profile: profile.to_string(),
            source: SourceSpan { begin, end },
            source_sha256: func.source_sha256,
            parameters: func.parameters,
            return_type: func.return_type,
            body: func.body,
            contract,
            lifetime_extensions: func.mir_metadata,
            fingerprint: String::new(),
        }
        .seal()?;
        units.push(unit);
    }

    units.sort_by(|a, b| a.id.cmp(&b.id));

    let kind = "rust-driver-extraction".to_string();
    let proof_status = ProofStatus::Unproved;
    let fingerprint = canonical_json_sha256(&ReportFingerprintPayload {
        schema_version: SHARED_IR_SCHEMA_VERSION,
        kind: &kind,
        driver_version: &raw.driver_version,
        crate_name: &raw.crate_name,
        mir_stage: &raw.mir_stage,
        profile,
        proof_status,
        units: &units,
    })?;

    Ok(RustExtractionReport {
        schema_version: SHARED_IR_SCHEMA_VERSION,
        kind,
        driver_version: raw.driver_version,
        crate_name: raw.crate_name,
        mir_stage: raw.mir_stage,
        profile: profile.to_string(),
        proof_status,
        units,
        fingerprint,
    })
}

/// Execute a `DriverInvocationPlan`, read the emitted extraction JSON safely via `fs_safe`,
/// verify the nonce, and return the validated `RustExtractionReport`.
pub fn execute_driver_plan(
    plan: &DriverInvocationPlan,
    profile: &str,
) -> Result<RustExtractionReport, RustFrontendError> {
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
    parse_driver_output(&raw_json, &plan.nonce, profile)
}
