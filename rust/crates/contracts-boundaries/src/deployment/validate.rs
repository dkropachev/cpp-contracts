//! Fail-closed parser, validator, and WS-2 kernel receipt binder for
//! `DeploymentManifest` (`#599`).

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_bytes, read_regular_to_string,
    sha256_bytes,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::path::Path;
use std::sync::OnceLock;

use crate::attestation::{validate_external_attestation, ExternalProofAttestation};
use crate::deployment::model::{
    DeploymentManifest, DeploymentManifestValidationSummary, LibraryTrustStatus,
    ALLOWED_ELIMINABLE_UNEXAMINED_BOUNDARIES, DEPLOYMENT_MANIFEST_KIND,
    DEPLOYMENT_MANIFEST_SCHEMA_VERSION, SUPPORTED_DEPLOYMENT_ARCHES,
};
use crate::error::{BoundaryError, PolicyViolation};
use crate::kernel_abi::{verify_conformance_receipt_fingerprint, KernelConformanceReceipt};

fn aws_ami_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^ami-[0-9a-f]{8,17}$").expect("valid AWS AMI regex"))
}

fn kernel_build_id_hex_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[0-9a-f]{16,128}$").expect("valid build-id regex"))
}

/// Validate AWS AMI identifier syntax (`ami-<8..17 lowercase hex>`).
pub fn validate_aws_ami_id(ami_id: &str) -> bool {
    aws_ami_re().is_match(ami_id)
}

/// Validate Linux kernel ELF GNU Build-ID (`<16..128 lowercase hex>` or `sha256:<64-hex>`).
pub fn validate_kernel_build_id(build_id: &str) -> bool {
    if let Some(rest) = build_id.strip_prefix("sha256:") {
        is_valid_sha256_hex(rest)
    } else {
        kernel_build_id_hex_re().is_match(build_id)
    }
}

/// Compute the deterministic canonical JSON SHA-256 digest of a `DeploymentManifest`.
pub fn deployment_manifest_digest(manifest: &DeploymentManifest) -> Result<String, BoundaryError> {
    Ok(canonical_json_sha256(manifest)?)
}

/// Compute the deterministic canonical JSON SHA-256 digest of compiler build flags.
pub fn build_flags_digest(flags: &[String]) -> Result<String, BoundaryError> {
    Ok(canonical_json_sha256(&flags)?)
}

/// Parse a `deployment-manifest.toml` string with `#[serde(deny_unknown_fields)]`.
pub fn parse_deployment_manifest_toml(input: &str) -> Result<DeploymentManifest, BoundaryError> {
    Ok(toml::from_str(input)?)
}

/// Load a `deployment-manifest.toml` file (refusing symlinks) and validate it fail-closed.
pub fn load_deployment_manifest(
    path: &Path,
) -> Result<(DeploymentManifest, DeploymentManifestValidationSummary), BoundaryError> {
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .map(str::to_ascii_lowercase);
    if ext.as_deref() != Some("toml") {
        return Err(BoundaryError::UnsupportedExtension(
            path.display().to_string(),
        ));
    }
    let text = read_regular_to_string(path)?;
    let manifest = parse_deployment_manifest_toml(&text)?;
    let summary = validate_deployment_manifest(&manifest)?;
    Ok((manifest, summary))
}

fn flag_contradicts_arch(flag: &str, target_arch: &str) -> bool {
    let lower = flag.to_ascii_lowercase();
    match target_arch {
        "x86_64" => {
            lower.starts_with("--target=aarch64")
                || lower.starts_with("--target=arm64")
                || lower.starts_with("-march=armv")
        }
        "aarch64" => {
            lower.starts_with("--target=x86_64")
                || lower.starts_with("--target=i686")
                || lower.starts_with("-march=x86-64")
        }
        _ => false,
    }
}

/// Validate all schema, architecture, compiler, platform, digest, external
/// attestation, and boundary invariants of a `DeploymentManifest` fail-closed.
///
/// Any `linked_libraries` or `static_archives` entry with
/// `trust_status = "external-attested"` MUST resolve to a validated
/// `ExternalProofAttestation` whose `library_elf_sha256` matches the linked
/// artifact's exact SHA-256 digest (unless external attestation file paths are
/// declared in `external_attestation_files` for disk-backed resolution).
pub fn validate_deployment_manifest(
    manifest: &DeploymentManifest,
) -> Result<DeploymentManifestValidationSummary, BoundaryError> {
    validate_deployment_manifest_inner(manifest, &[], manifest.external_attestation_files.is_empty())
}

/// Validate a `DeploymentManifest` fail-closed together with externally loaded
/// `ExternalProofAttestation`s (enforcing that EVERY `external-attested` linked
/// library/archive resolves to a validated attestation with an exact SHA-256 match).
pub fn validate_deployment_manifest_with_attestations(
    manifest: &DeploymentManifest,
    extra_attestations: &[ExternalProofAttestation],
) -> Result<DeploymentManifestValidationSummary, BoundaryError> {
    validate_deployment_manifest_inner(manifest, extra_attestations, true)
}

fn validate_deployment_manifest_inner(
    manifest: &DeploymentManifest,
    extra_attestations: &[ExternalProofAttestation],
    require_attestation_resolution: bool,
) -> Result<DeploymentManifestValidationSummary, BoundaryError> {
    let mut violations: Vec<PolicyViolation> = Vec::new();

    if manifest.schema_version != DEPLOYMENT_MANIFEST_SCHEMA_VERSION {
        violations.push(PolicyViolation::new(
            "invalid_schema_version",
            format!(
                "deployment manifest schema_version must be {DEPLOYMENT_MANIFEST_SCHEMA_VERSION}, got {}",
                manifest.schema_version
            ),
        ));
    }

    if manifest.kind != DEPLOYMENT_MANIFEST_KIND {
        violations.push(PolicyViolation::new(
            "invalid_manifest_kind",
            format!(
                "deployment manifest kind must be `{DEPLOYMENT_MANIFEST_KIND}`, got {:?}",
                manifest.kind
            ),
        ));
    }

    if !SUPPORTED_DEPLOYMENT_ARCHES.contains(&manifest.target_arch.as_str()) {
        violations.push(PolicyViolation::new(
            "unsupported_target_arch",
            format!(
                "unsupported target_arch {:?}; allowed: {:?}",
                manifest.target_arch, SUPPORTED_DEPLOYMENT_ARCHES
            ),
        ));
    }

    if manifest.compiler.name.trim().is_empty() {
        violations.push(PolicyViolation::new(
            "empty_compiler_name",
            "compiler.name must be non-empty",
        ));
    }
    if manifest.compiler.version.trim().is_empty() {
        violations.push(PolicyViolation::new(
            "empty_compiler_version",
            "compiler.version must be non-empty",
        ));
    }
    if manifest.build_profile.trim().is_empty() {
        violations.push(PolicyViolation::new(
            "empty_build_profile",
            "build_profile must be non-empty",
        ));
    }

    if manifest.build_flags.is_empty() {
        violations.push(PolicyViolation::new(
            "empty_build_flags",
            "build_flags must contain at least one explicit compiler flag",
        ));
    } else {
        for (idx, flag) in manifest.build_flags.iter().enumerate() {
            if flag.trim().is_empty() {
                violations.push(PolicyViolation::new(
                    "blank_build_flag",
                    format!("build_flags[{idx}] must not be blank"),
                ));
            } else if flag_contradicts_arch(flag, &manifest.target_arch) {
                violations.push(PolicyViolation::new(
                    "arch_flag_mismatch",
                    format!(
                        "build_flags[{idx}] `{flag}` contradicts target_arch `{}`",
                        manifest.target_arch
                    ),
                ));
            }
        }
    }

    if manifest.platform.os_name.trim().is_empty() {
        violations.push(PolicyViolation::new(
            "empty_os_name",
            "platform.os_name must be non-empty",
        ));
    }
    if manifest.platform.kernel_release.trim().is_empty() {
        violations.push(PolicyViolation::new(
            "empty_kernel_release",
            "platform.kernel_release must be non-empty",
        ));
    }
    if let Some(ref ami) = manifest.platform.aws_ami_id {
        if !validate_aws_ami_id(ami) {
            violations.push(PolicyViolation::new(
                "invalid_aws_ami_id",
                format!(
                    "platform.aws_ami_id `{ami}` must match `ami-<8..17 lowercase hex>`"
                ),
            ));
        }
    }
    if let Some(ref bid) = manifest.platform.kernel_build_id {
        if !validate_kernel_build_id(bid) {
            violations.push(PolicyViolation::new(
                "invalid_kernel_build_id",
                format!(
                    "platform.kernel_build_id `{bid}` must be lowercase hex (16..128 chars) or `sha256:<64-hex>`"
                ),
            ));
        }
    }
    match (
        manifest.platform.kernel_conformance_receipt.as_deref(),
        manifest.platform.kernel_conformance_receipt_sha256.as_deref(),
    ) {
        (Some(path), None) => {
            if path.trim().is_empty() {
                violations.push(PolicyViolation::new(
                    "empty_kernel_receipt_path",
                    "platform.kernel_conformance_receipt must be non-empty when set",
                ));
            }
            violations.push(PolicyViolation::new(
                "unpinned_kernel_receipt",
                "platform.kernel_conformance_receipt requires platform.kernel_conformance_receipt_sha256",
            ));
        }
        (Some(path), Some(sha)) => {
            if path.trim().is_empty() {
                violations.push(PolicyViolation::new(
                    "empty_kernel_receipt_path",
                    "platform.kernel_conformance_receipt must be non-empty when set",
                ));
            }
            if !is_valid_sha256_hex(sha) {
                violations.push(PolicyViolation::new(
                    "invalid_kernel_receipt_sha256",
                    format!(
                        "platform.kernel_conformance_receipt_sha256 `{sha}` is not a valid 64-hex SHA-256"
                    ),
                ));
            }
        }
        (None, Some(sha)) => {
            if !is_valid_sha256_hex(sha) {
                violations.push(PolicyViolation::new(
                    "invalid_kernel_receipt_sha256",
                    format!(
                        "platform.kernel_conformance_receipt_sha256 `{sha}` is not a valid 64-hex SHA-256"
                    ),
                ));
            }
        }
        (None, None) => {}
    }

    let mut seen_sonames = BTreeSet::new();
    for (idx, lib) in manifest.linked_libraries.iter().enumerate() {
        if lib.soname.trim().is_empty() {
            violations.push(PolicyViolation::new(
                "empty_library_soname",
                format!("linked_libraries[{idx}].soname must be non-empty"),
            ));
        } else if !seen_sonames.insert(lib.soname.clone()) {
            violations.push(
                PolicyViolation::new(
                    "duplicate_library_soname",
                    format!("duplicate linked_libraries soname `{}`", lib.soname),
                )
                .with_target(lib.soname.clone()),
            );
        }
        if lib.path.trim().is_empty() {
            violations.push(
                PolicyViolation::new(
                    "empty_library_path",
                    format!("linked_libraries[{idx}].path must be non-empty"),
                )
                .with_target(lib.soname.clone()),
            );
        }
        if !is_valid_sha256_hex(&lib.elf_sha256) {
            violations.push(
                PolicyViolation::new(
                    "invalid_library_sha256",
                    format!(
                        "linked_libraries[{idx}] (`{}`) has invalid elf_sha256 `{}`",
                        lib.soname, lib.elf_sha256
                    ),
                )
                .with_target(lib.soname.clone()),
            );
        }
    }

    let mut seen_archives = BTreeSet::new();
    for (idx, arch) in manifest.static_archives.iter().enumerate() {
        if arch.name.trim().is_empty() {
            violations.push(PolicyViolation::new(
                "empty_archive_name",
                format!("static_archives[{idx}].name must be non-empty"),
            ));
        } else if !seen_archives.insert(arch.name.clone()) {
            violations.push(
                PolicyViolation::new(
                    "duplicate_archive_name",
                    format!("duplicate static_archives name `{}`", arch.name),
                )
                .with_target(arch.name.clone()),
            );
        }
        if arch.path.trim().is_empty() {
            violations.push(
                PolicyViolation::new(
                    "empty_archive_path",
                    format!("static_archives[{idx}].path must be non-empty"),
                )
                .with_target(arch.name.clone()),
            );
        }
        if !is_valid_sha256_hex(&arch.archive_sha256) {
            violations.push(
                PolicyViolation::new(
                    "invalid_archive_sha256",
                    format!(
                        "static_archives[{idx}] (`{}`) has invalid archive_sha256 `{}`",
                        arch.name, arch.archive_sha256
                    ),
                )
                .with_target(arch.name.clone()),
            );
        }
    }

    let mut seen_boundaries = BTreeSet::new();
    for boundary_id in &manifest.eliminated_unexamined_boundaries {
        if !seen_boundaries.insert(boundary_id.clone()) {
            violations.push(
                PolicyViolation::new(
                    "duplicate_eliminated_boundary",
                    format!("duplicate eliminated_unexamined_boundaries entry `{boundary_id}`"),
                )
                .with_boundary(boundary_id.clone()),
            );
        } else if !ALLOWED_ELIMINABLE_UNEXAMINED_BOUNDARIES.contains(&boundary_id.as_str()) {
            violations.push(
                PolicyViolation::new(
                    "invalid_eliminated_boundary",
                    format!(
                        "boundary `{boundary_id}` cannot be eliminated by a deployment manifest; allowed: {:?}",
                        ALLOWED_ELIMINABLE_UNEXAMINED_BOUNDARIES
                    ),
                )
                .with_boundary(boundary_id.clone()),
            );
        }
    }

    for (idx, p) in manifest.external_attestation_files.iter().enumerate() {
        if p.trim().is_empty() {
            violations.push(PolicyViolation::new(
                "empty_external_attestation_file",
                format!("external_attestation_files[{idx}] must not be blank"),
            ));
        }
    }
    for (idx, p) in manifest.dependency_import_receipts.iter().enumerate() {
        if p.trim().is_empty() {
            violations.push(PolicyViolation::new(
                "empty_dependency_import_receipt_path",
                format!("dependency_import_receipts[{idx}] must not be blank"),
            ));
        }
    }

    // Validate all inline + externally supplied ExternalProofAttestations fail-closed.
    let mut seen_att_ids = BTreeSet::new();
    let mut valid_attestations: Vec<&ExternalProofAttestation> = Vec::new();
    for att in manifest
        .external_attestations
        .iter()
        .chain(extra_attestations.iter())
    {
        if !seen_att_ids.insert(att.id.as_str()) {
            // Avoid double-counting if caller passed inline attestations in `extra_attestations` too.
            if manifest.external_attestations.iter().any(|m| m == att)
                && extra_attestations.iter().any(|e| e == att)
            {
                continue;
            }
            violations.push(
                PolicyViolation::new(
                    "duplicate_external_attestation_id",
                    format!("duplicate external attestation id `{}`", att.id),
                )
                .with_boundary(att.id.clone()),
            );
            continue;
        }
        match validate_external_attestation(att) {
            Ok(_) => valid_attestations.push(att),
            Err(err) => violations.extend(err.violations().iter().cloned()),
        }
    }

    if require_attestation_resolution {
        for lib in &manifest.linked_libraries {
            if lib.trust_status == LibraryTrustStatus::ExternalAttested {
                let by_name: Vec<&&ExternalProofAttestation> = valid_attestations
                    .iter()
                    .filter(|a| a.soname == lib.soname || a.library_name == lib.soname)
                    .collect();
                if by_name.is_empty() {
                    violations.push(
                        PolicyViolation::new(
                            "missing_external_attestation",
                            format!(
                                "linked library `{}` has trust_status=\"external-attested\" but no validated ExternalProofAttestation was provided for it",
                                lib.soname
                            ),
                        )
                        .with_target(lib.soname.clone()),
                    );
                } else if !by_name
                    .iter()
                    .any(|a| a.library_elf_sha256 == lib.elf_sha256)
                {
                    violations.push(
                        PolicyViolation::new(
                            "external_attestation_sha256_mismatch",
                            format!(
                                "linked library `{}` has elf_sha256 `{}` which does not match any validated ExternalProofAttestation library_elf_sha256",
                                lib.soname, lib.elf_sha256
                            ),
                        )
                        .with_target(lib.soname.clone()),
                    );
                }
            }
        }
        for arch in &manifest.static_archives {
            if arch.trust_status == LibraryTrustStatus::ExternalAttested {
                let by_name: Vec<&&ExternalProofAttestation> = valid_attestations
                    .iter()
                    .filter(|a| a.soname == arch.name || a.library_name == arch.name)
                    .collect();
                if by_name.is_empty() {
                    violations.push(
                        PolicyViolation::new(
                            "missing_external_attestation",
                            format!(
                                "static archive `{}` has trust_status=\"external-attested\" but no validated ExternalProofAttestation was provided for it",
                                arch.name
                            ),
                        )
                        .with_target(arch.name.clone()),
                    );
                } else if !by_name
                    .iter()
                    .any(|a| a.library_elf_sha256 == arch.archive_sha256)
                {
                    violations.push(
                        PolicyViolation::new(
                            "external_attestation_sha256_mismatch",
                            format!(
                                "static archive `{}` has archive_sha256 `{}` which does not match any validated ExternalProofAttestation library_elf_sha256",
                                arch.name, arch.archive_sha256
                            ),
                        )
                        .with_target(arch.name.clone()),
                    );
                }
            }
        }
    }

    if !violations.is_empty() {
        return Err(BoundaryError::policy_failed(violations));
    }

    let build_flags_sha256 = build_flags_digest(&manifest.build_flags)?;
    let manifest_sha256 = deployment_manifest_digest(manifest)?;

    Ok(DeploymentManifestValidationSummary {
        status: "valid".to_string(),
        schema_version: manifest.schema_version,
        kind: manifest.kind.clone(),
        target_arch: manifest.target_arch.clone(),
        compiler_name: manifest.compiler.name.clone(),
        compiler_version: manifest.compiler.version.clone(),
        build_profile: manifest.build_profile.clone(),
        build_flags_sha256,
        linked_library_count: manifest.linked_libraries.len(),
        static_archive_count: manifest.static_archives.len(),
        eliminated_unexamined_boundaries: manifest.eliminated_unexamined_boundaries.clone(),
        manifest_sha256,
    })
}

/// Verified binding between a `DeploymentManifest` and a WS-2 `KernelConformanceReceipt`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedKernelReceiptPin {
    pub receipt_path: String,
    pub receipt_sha256: String,
    pub receipt_fingerprint: String,
    pub contract_sha256: String,
    pub kernel_release: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_build_id: Option<String>,
    pub arch: String,
    pub passed: bool,
}

/// Verify a WS-2 `KernelConformanceReceipt` file against a `DeploymentManifest`.
///
/// Enforces fail-closed:
/// 1. Regular file read + exact SHA-256 match against `platform.kernel_conformance_receipt_sha256` (if set),
/// 2. Valid SHA-256 fingerprint via `verify_conformance_receipt_fingerprint`,
/// 3. `receipt.passed == true`,
/// 4. `receipt.arch == manifest.target_arch`,
/// 5. `receipt.kernel_release == manifest.platform.kernel_release`,
/// 6. `receipt.kernel_build_id == manifest.platform.kernel_build_id` (if pinned in manifest).
pub fn verify_manifest_kernel_conformance_receipt(
    manifest: &DeploymentManifest,
    receipt_path: &Path,
) -> Result<VerifiedKernelReceiptPin, BoundaryError> {
    let raw_bytes = read_regular_bytes(receipt_path)?;
    let actual_sha256 = sha256_bytes(&raw_bytes);
    let mut violations: Vec<PolicyViolation> = Vec::new();

    if let Some(ref expected_sha) = manifest.platform.kernel_conformance_receipt_sha256 {
        if actual_sha256 != *expected_sha {
            violations.push(PolicyViolation::new(
                "kernel_receipt_sha256_mismatch",
                format!(
                    "kernel conformance receipt `{}` SHA-256 mismatch: expected `{expected_sha}`, got `{actual_sha256}`",
                    receipt_path.display()
                ),
            ));
        }
    }

    let receipt: KernelConformanceReceipt = serde_json::from_slice(&raw_bytes)?;

    if !verify_conformance_receipt_fingerprint(&receipt) {
        violations.push(PolicyViolation::new(
            "kernel_receipt_fingerprint_invalid",
            format!(
                "kernel conformance receipt `{}` failed SHA-256 fingerprint verification",
                receipt_path.display()
            ),
        ));
    }

    if !receipt.passed {
        violations.push(PolicyViolation::new(
            "kernel_receipt_not_passed",
            format!(
                "kernel conformance receipt `{}` has passed=false",
                receipt_path.display()
            ),
        ));
    }

    if receipt.arch != manifest.target_arch {
        violations.push(PolicyViolation::new(
            "kernel_receipt_arch_mismatch",
            format!(
                "kernel conformance receipt arch `{}` does not match manifest target_arch `{}`",
                receipt.arch, manifest.target_arch
            ),
        ));
    }

    if receipt.kernel_release != manifest.platform.kernel_release {
        violations.push(PolicyViolation::new(
            "kernel_receipt_release_mismatch",
            format!(
                "kernel conformance receipt kernel_release `{}` does not match manifest platform.kernel_release `{}`",
                receipt.kernel_release, manifest.platform.kernel_release
            ),
        ));
    }

    if let Some(ref expected_bid) = manifest.platform.kernel_build_id {
        if receipt.kernel_build_id.as_deref() != Some(expected_bid.as_str()) {
            violations.push(PolicyViolation::new(
                "kernel_receipt_build_id_mismatch",
                format!(
                    "kernel conformance receipt kernel_build_id {:?} does not match manifest platform.kernel_build_id `{expected_bid}`",
                    receipt.kernel_build_id
                ),
            ));
        }
    }

    if !violations.is_empty() {
        return Err(BoundaryError::policy_failed(violations));
    }

    Ok(VerifiedKernelReceiptPin {
        receipt_path: receipt_path.display().to_string(),
        receipt_sha256: actual_sha256,
        receipt_fingerprint: receipt.fingerprint,
        contract_sha256: receipt.contract_sha256,
        kernel_release: receipt.kernel_release,
        kernel_build_id: receipt.kernel_build_id,
        arch: receipt.arch,
        passed: receipt.passed,
    })
}
