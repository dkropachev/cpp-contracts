//! Audited Runtime TCB Manifest generator and fail-closed validator (`#600`).
//!
//! Classifies EVERY external binary linked into a deployment (`.so` shared
//! libraries and `.a` static archives from `deployment-manifest.toml`) into
//! exactly one of three mutually exclusive, auditable buckets:
//!   1. `composed-verified` — backed by a verified WS-3 `DependencyImportReceipt`
//!      + exact library ELF/archive SHA-256,
//!   2. `external-attested` — backed by a verified WS-7 `ExternalProofAttestation`
//!      + exact library ELF/archive SHA-256,
//!   3. `pinned-tcb` — minimal residual runtime/system library (such as
//!      `glibc`/`libstdc++`), pinned by exact ELF SHA-256 with optional pinned
//!      symbol list and verified caller ABI contracts.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string, sha256_bytes,
    DependencyImportReceipt,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::attestation::{
    load_external_attestation, read_followed_regular_binary, validate_external_attestation,
    verify_attestation_against_elf, ExternalProofAttestation, ProverSystem,
};
use crate::deployment::model::{DeploymentManifest, DeploymentPlatform, LibraryTrustStatus};
use crate::deployment::validate::{
    deployment_manifest_digest, validate_deployment_manifest_with_attestations,
};
use crate::error::{BoundaryError, PolicyViolation};

/// Supported `AuditedTcbManifest` schema version.
pub const TCB_MANIFEST_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for an audited runtime TCB manifest.
pub const TCB_MANIFEST_KIND: &str = "audited-runtime-tcb-manifest";

/// Linked binary artifact category in an audited runtime TCB manifest.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum BinaryArtifactKind {
    SharedLibrary,
    StaticArchive,
}

impl BinaryArtifactKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SharedLibrary => "shared-library",
            Self::StaticArchive => "static-archive",
        }
    }
}

/// Bucket 1: Dependency verified compositionally via a sealed WS-3 `DependencyImportReceipt`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ComposedVerifiedTcbEntry {
    pub artifact_kind: BinaryArtifactKind,
    pub name: String,
    pub path: String,
    pub elf_sha256: String,
    pub receipt_sha256: String,
    pub bundle_sha256: String,
    pub verified_symbol_count: usize,
    pub verified_symbols: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub residual_boundary_ids: Vec<String>,
    pub live_elf_verified: bool,
}

/// Bucket 2: Dependency backed by a validated WS-7 `ExternalProofAttestation`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExternalAttestedTcbEntry {
    pub artifact_kind: BinaryArtifactKind,
    pub name: String,
    pub path: String,
    pub elf_sha256: String,
    pub attestation_id: String,
    pub library_name: String,
    pub upstream_revision: String,
    pub prover_system: ProverSystem,
    pub proof_artifact_uri: String,
    pub proof_receipt_sha256: String,
    pub attestation_sha256: String,
    pub verified_symbol_count: usize,
    pub verified_symbols: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub residual_assumptions: Vec<String>,
    pub live_elf_verified: bool,
}

/// Bucket 3: Minimal residual runtime/system library pinned by exact ELF SHA-256 in TCB.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedTcbEntry {
    pub artifact_kind: BinaryArtifactKind,
    pub name: String,
    pub path: String,
    pub elf_sha256: String,
    #[serde(default)]
    pub pinned_symbols: Vec<String>,
    #[serde(default)]
    pub caller_abi_contracts: Vec<String>,
    pub live_elf_verified: bool,
}

/// Deterministic summary counts across the three mutually exclusive TCB buckets.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TcbManifestCounts {
    pub total_linked_binaries: usize,
    pub composed_verified_count: usize,
    pub external_attested_count: usize,
    pub pinned_tcb_count: usize,
    pub residual_tcb_count: usize,
}

/// Cryptographically fingerprinted Audited Runtime TCB Manifest (`#600`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditedTcbManifest {
    pub schema_version: u32,
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repository: Option<String>,
    pub target_arch: String,
    pub build_profile: String,
    pub deployment_manifest_sha256: String,
    pub platform: DeploymentPlatform,
    /// Always `false` for real OS deployments (WS-0 honest accounting).
    pub unconditional_proved: bool,
    pub counts: TcbManifestCounts,
    pub composed_verified: Vec<ComposedVerifiedTcbEntry>,
    pub external_attested: Vec<ExternalAttestedTcbEntry>,
    pub pinned_tcb: Vec<PinnedTcbEntry>,
    pub residual_platform_tcb: Vec<String>,
    pub manifest_fingerprint: String,
}

#[derive(Serialize)]
struct TcbManifestFingerprintPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    repository: Option<&'a str>,
    target_arch: &'a str,
    build_profile: &'a str,
    deployment_manifest_sha256: &'a str,
    platform: &'a DeploymentPlatform,
    unconditional_proved: bool,
    counts: &'a TcbManifestCounts,
    composed_verified: &'a [ComposedVerifiedTcbEntry],
    external_attested: &'a [ExternalAttestedTcbEntry],
    pinned_tcb: &'a [PinnedTcbEntry],
    residual_platform_tcb: &'a [String],
}

/// Inputs controlling `generate_tcb_manifest`.
#[derive(Debug, Clone, Default)]
pub struct TcbAuditOptions {
    /// Additional validated/unvalidated external attestations (merged with manifest inline/file ones).
    pub attestations: Vec<ExternalProofAttestation>,
    /// Additional WS-3 `DependencyImportReceipt`s (merged with manifest `dependency_import_receipts`).
    pub dependency_receipts: Vec<DependencyImportReceipt>,
    /// Optional base directory for resolving relative paths in `DeploymentManifest`.
    pub manifest_dir: Option<PathBuf>,
    /// When `true`, verifies every linked binary's live on-disk ELF/archive SHA-256 digest.
    pub verify_live_files: bool,
}

fn compute_tcb_manifest_fingerprint(
    tcb: &AuditedTcbManifest,
) -> Result<String, BoundaryError> {
    let payload = TcbManifestFingerprintPayload {
        schema_version: tcb.schema_version,
        kind: &tcb.kind,
        repository: tcb.repository.as_deref(),
        target_arch: &tcb.target_arch,
        build_profile: &tcb.build_profile,
        deployment_manifest_sha256: &tcb.deployment_manifest_sha256,
        platform: &tcb.platform,
        unconditional_proved: tcb.unconditional_proved,
        counts: &tcb.counts,
        composed_verified: &tcb.composed_verified,
        external_attested: &tcb.external_attested,
        pinned_tcb: &tcb.pinned_tcb,
        residual_platform_tcb: &tcb.residual_platform_tcb,
    };
    Ok(canonical_json_sha256(&payload)?)
}

/// Verify the SHA-256 fingerprint of an `AuditedTcbManifest`.
pub fn verify_tcb_manifest_fingerprint(tcb: &AuditedTcbManifest) -> bool {
    compute_tcb_manifest_fingerprint(tcb)
        .map(|fp| fp == tcb.manifest_fingerprint)
        .unwrap_or(false)
}

fn resolve_manifest_path(base_dir: Option<&Path>, raw: &str) -> PathBuf {
    let p = Path::new(raw);
    if p.is_absolute() {
        p.to_path_buf()
    } else if let Some(dir) = base_dir {
        dir.join(p)
    } else {
        p.to_path_buf()
    }
}

fn artifact_basename(path: &str) -> &str {
    Path::new(path)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(path)
}

fn verify_live_binary_digest(
    artifact_kind: BinaryArtifactKind,
    name: &str,
    path: &Path,
    expected_sha256: &str,
) -> Result<(), PolicyViolation> {
    let (canonical, bytes) = read_followed_regular_binary(path)
        .map_err(|v| v.with_target(name.to_string()))?;

    let valid_magic = match artifact_kind {
        BinaryArtifactKind::SharedLibrary => bytes.starts_with(b"\x7fELF"),
        BinaryArtifactKind::StaticArchive => bytes.starts_with(b"!<arch>\n"),
    };
    if !valid_magic {
        return Err(PolicyViolation::new(
            "invalid_live_binary_format",
            format!(
                "linked {} `{name}` (`{}`) does not have valid ELF/archive magic",
                artifact_kind.as_str(),
                canonical.display()
            ),
        )
        .with_target(name.to_string()));
    }

    let actual_sha256 = sha256_bytes(&bytes);
    if actual_sha256 != expected_sha256 {
        return Err(PolicyViolation::new(
            "live_binary_sha256_mismatch",
            format!(
                "linked {} `{name}` (`{}`) SHA-256 mismatch: expected `{expected_sha256}`, got `{actual_sha256}`",
                artifact_kind.as_str(),
                canonical.display()
            ),
        )
        .with_target(name.to_string()));
    }
    Ok(())
}

/// Generate and seal an `AuditedTcbManifest` from a `DeploymentManifest`,
/// classifying every linked `.so` and `.a` into exactly one of:
/// `composed-verified`, `external-attested`, or `pinned-tcb`.
pub fn generate_tcb_manifest(
    manifest: &DeploymentManifest,
    opts: &TcbAuditOptions,
) -> Result<AuditedTcbManifest, BoundaryError> {
    let mut violations: Vec<PolicyViolation> = Vec::new();
    let base_dir = opts.manifest_dir.as_deref();

    // 1. Collect and validate all ExternalProofAttestations (inline + manifest files + CLI opts).
    let mut all_attestations: Vec<ExternalProofAttestation> =
        Vec::with_capacity(manifest.external_attestations.len() + opts.attestations.len());
    all_attestations.extend(manifest.external_attestations.iter().cloned());
    for file_ref in &manifest.external_attestation_files {
        let path = resolve_manifest_path(base_dir, file_ref);
        match load_external_attestation(&path) {
            Ok((att, _)) => all_attestations.push(att),
            Err(err) => {
                if err.violations().is_empty() {
                    violations.push(PolicyViolation::new(
                        "external_attestation_load_error",
                        format!(
                            "failed to load external attestation `{}`: {err}",
                            path.display()
                        ),
                    ));
                } else {
                    violations.extend(err.violations().iter().cloned());
                }
            }
        }
    }
    all_attestations.extend(opts.attestations.iter().cloned());

    let mut seen_att_ids = BTreeSet::new();
    let mut validated_attestations: Vec<(ExternalProofAttestation, String)> = Vec::new();
    for att in all_attestations {
        match validate_external_attestation(&att) {
            Ok(summary) => {
                if !seen_att_ids.insert(att.id.clone()) {
                    violations.push(
                        PolicyViolation::new(
                            "duplicate_external_attestation_id",
                            format!("duplicate external attestation id `{}`", att.id),
                        )
                        .with_boundary(att.id.clone()),
                    );
                } else {
                    validated_attestations.push((att, summary.attestation_sha256));
                }
            }
            Err(err) => violations.extend(err.violations().iter().cloned()),
        }
    }

    // 2. Validate base deployment manifest with all resolved attestations.
    let extra_for_validation: Vec<ExternalProofAttestation> = validated_attestations
        .iter()
        .map(|(a, _)| a.clone())
        .collect();
    if let Err(err) =
        validate_deployment_manifest_with_attestations(manifest, &extra_for_validation)
    {
        if err.violations().is_empty() {
            return Err(err);
        }
        violations.extend(err.violations().iter().cloned());
    }

    // 3. Collect and verify all WS-3 DependencyImportReceipts fail-closed.
    let mut all_receipts: Vec<DependencyImportReceipt> = Vec::new();
    for receipt_ref in &manifest.dependency_import_receipts {
        let path = resolve_manifest_path(base_dir, receipt_ref);
        match read_regular_to_string(&path)
            .map_err(BoundaryError::from)
            .and_then(|txt| serde_json::from_str::<DependencyImportReceipt>(&txt).map_err(BoundaryError::from))
        {
            Ok(r) => all_receipts.push(r),
            Err(err) => violations.push(PolicyViolation::new(
                "dependency_receipt_load_error",
                format!(
                    "failed to load DependencyImportReceipt `{}`: {err}",
                    path.display()
                ),
            )),
        }
    }
    all_receipts.extend(opts.dependency_receipts.iter().cloned());

    let mut validated_receipts: Vec<DependencyImportReceipt> = Vec::new();
    for receipt in all_receipts {
        match receipt.verify_integrity() {
            Ok(()) => validated_receipts.push(receipt),
            Err(err) => violations.push(PolicyViolation::new(
                "invalid_dependency_import_receipt",
                format!("DependencyImportReceipt failed fail-closed verification: {err}"),
            )),
        }
    }

    if !violations.is_empty() {
        return Err(BoundaryError::policy_failed(violations));
    }

    // 4. Partition every linked shared library and static archive into exactly one bucket.
    let mut composed_verified: Vec<ComposedVerifiedTcbEntry> = Vec::new();
    let mut external_attested: Vec<ExternalAttestedTcbEntry> = Vec::new();
    let mut pinned_tcb: Vec<PinnedTcbEntry> = Vec::new();

    struct BinaryItem<'a> {
        kind: BinaryArtifactKind,
        name: &'a str,
        path: &'a str,
        sha256: &'a str,
        trust_status: LibraryTrustStatus,
        pinned_symbols: &'a [String],
        caller_abi_contracts: &'a [String],
    }

    let mut items: Vec<BinaryItem<'_>> =
        Vec::with_capacity(manifest.linked_libraries.len() + manifest.static_archives.len());
    for lib in &manifest.linked_libraries {
        items.push(BinaryItem {
            kind: BinaryArtifactKind::SharedLibrary,
            name: &lib.soname,
            path: &lib.path,
            sha256: &lib.elf_sha256,
            trust_status: lib.trust_status,
            pinned_symbols: &lib.pinned_symbols,
            caller_abi_contracts: &lib.caller_abi_contracts,
        });
    }
    for arch in &manifest.static_archives {
        items.push(BinaryItem {
            kind: BinaryArtifactKind::StaticArchive,
            name: &arch.name,
            path: &arch.path,
            sha256: &arch.archive_sha256,
            trust_status: arch.trust_status,
            pinned_symbols: &arch.pinned_symbols,
            caller_abi_contracts: &arch.caller_abi_contracts,
        });
    }

    for item in items {
        let resolved_path = resolve_manifest_path(base_dir, item.path);
        let mut live_verified = false;
        if opts.verify_live_files {
            match verify_live_binary_digest(item.kind, item.name, &resolved_path, item.sha256) {
                Ok(()) => live_verified = true,
                Err(v) => {
                    violations.push(v);
                    continue;
                }
            }
        }

        match item.trust_status {
            LibraryTrustStatus::ComposedVerified => {
                // Find a validated WS-3 DependencyImportReceipt pinning this exact library SHA-256.
                let matching_receipt = validated_receipts.iter().find(|receipt| {
                    receipt.verified_libraries.iter().any(|vl| {
                        let name_matches = vl.name == item.name
                            || artifact_basename(&vl.path) == item.name
                            || artifact_basename(&vl.path) == artifact_basename(item.path);
                        name_matches && vl.elf_sha256 == item.sha256
                    })
                });
                match matching_receipt {
                    Some(receipt) => {
                        let mut syms: Vec<String> = receipt
                            .verified_symbols
                            .iter()
                            .map(|s| s.symbol_name.clone())
                            .collect();
                        syms.sort();
                        syms.dedup();
                        composed_verified.push(ComposedVerifiedTcbEntry {
                            artifact_kind: item.kind,
                            name: item.name.to_string(),
                            path: item.path.to_string(),
                            elf_sha256: item.sha256.to_string(),
                            receipt_sha256: receipt.receipt_sha256.clone(),
                            bundle_sha256: receipt.bundle_sha256.clone(),
                            verified_symbol_count: syms.len(),
                            verified_symbols: syms,
                            residual_boundary_ids: receipt.residual_boundary_ids.clone(),
                            live_elf_verified: live_verified,
                        });
                    }
                    None => {
                        let has_name_match_wrong_sha = validated_receipts.iter().any(|receipt| {
                            receipt.verified_libraries.iter().any(|vl| {
                                vl.name == item.name
                                    || artifact_basename(&vl.path) == item.name
                                    || artifact_basename(&vl.path) == artifact_basename(item.path)
                            })
                        });
                        if has_name_match_wrong_sha {
                            violations.push(
                                PolicyViolation::new(
                                    "composed_receipt_sha256_mismatch",
                                    format!(
                                        "composed-verified {} `{}` SHA-256 `{}` does not match any verified library digest in supplied DependencyImportReceipts",
                                        item.kind.as_str(),
                                        item.name,
                                        item.sha256
                                    ),
                                )
                                .with_target(item.name.to_string()),
                            );
                        } else {
                            violations.push(
                                PolicyViolation::new(
                                    "missing_composed_receipt",
                                    format!(
                                        "composed-verified {} `{}` requires a validated WS-3 DependencyImportReceipt pinning SHA-256 `{}`",
                                        item.kind.as_str(),
                                        item.name,
                                        item.sha256
                                    ),
                                )
                                .with_target(item.name.to_string()),
                            );
                        }
                    }
                }
            }

            LibraryTrustStatus::ExternalAttested => {
                let matching_att = validated_attestations.iter().find(|(att, _)| {
                    (att.soname == item.name || att.library_name == item.name)
                        && att.library_elf_sha256 == item.sha256
                });
                match matching_att {
                    Some((att, att_sha)) => {
                        if opts.verify_live_files {
                            if let Err(err) = verify_attestation_against_elf(att, &resolved_path) {
                                violations.extend(err.violations().iter().cloned());
                                continue;
                            }
                        }
                        let mut syms: Vec<String> = att
                            .verified_symbols
                            .iter()
                            .map(|s| s.symbol_name.clone())
                            .collect();
                        syms.sort();
                        syms.dedup();
                        external_attested.push(ExternalAttestedTcbEntry {
                            artifact_kind: item.kind,
                            name: item.name.to_string(),
                            path: item.path.to_string(),
                            elf_sha256: item.sha256.to_string(),
                            attestation_id: att.id.clone(),
                            library_name: att.library_name.clone(),
                            upstream_revision: att.upstream_revision.clone(),
                            prover_system: att.prover_system,
                            proof_artifact_uri: att.proof_artifact_uri.clone(),
                            proof_receipt_sha256: att.proof_receipt_sha256.clone(),
                            attestation_sha256: att_sha.clone(),
                            verified_symbol_count: syms.len(),
                            verified_symbols: syms,
                            residual_assumptions: att.residual_assumptions.clone(),
                            live_elf_verified: live_verified,
                        });
                    }
                    None => {
                        violations.push(
                            PolicyViolation::new(
                                "missing_or_mismatched_external_attestation",
                                format!(
                                    "external-attested {} `{}` requires a validated ExternalProofAttestation matching SHA-256 `{}`",
                                    item.kind.as_str(),
                                    item.name,
                                    item.sha256
                                ),
                            )
                            .with_target(item.name.to_string()),
                        );
                    }
                }
            }

            LibraryTrustStatus::PinnedTcb => {
                let mut syms = item.pinned_symbols.to_vec();
                syms.sort();
                syms.dedup();
                let mut contracts = item.caller_abi_contracts.to_vec();
                contracts.sort();
                contracts.dedup();
                pinned_tcb.push(PinnedTcbEntry {
                    artifact_kind: item.kind,
                    name: item.name.to_string(),
                    path: item.path.to_string(),
                    elf_sha256: item.sha256.to_string(),
                    pinned_symbols: syms,
                    caller_abi_contracts: contracts,
                    live_elf_verified: live_verified,
                });
            }
        }
    }

    if !violations.is_empty() {
        return Err(BoundaryError::policy_failed(violations));
    }

    // Deterministic ordering within every bucket.
    composed_verified.sort_by(|a, b| (a.artifact_kind, &a.name).cmp(&(b.artifact_kind, &b.name)));
    external_attested.sort_by(|a, b| (a.artifact_kind, &a.name).cmp(&(b.artifact_kind, &b.name)));
    pinned_tcb.sort_by(|a, b| (a.artifact_kind, &a.name).cmp(&(b.artifact_kind, &b.name)));

    let mut residual_platform_tcb = vec![
        format!("kernel/linux-abi:{}", manifest.platform.kernel_release),
        format!("os/image:{}", manifest.platform.os_name),
    ];
    if let Some(ref ami) = manifest.platform.aws_ami_id {
        residual_platform_tcb.push(format!("hypervisor/aws-ami:{ami}"));
    }
    if let Some(ref bid) = manifest.platform.kernel_build_id {
        residual_platform_tcb.push(format!("kernel/build-id:{bid}"));
    }

    let total_linked_binaries =
        composed_verified.len() + external_attested.len() + pinned_tcb.len();
    let residual_tcb_count = external_attested.len() + pinned_tcb.len();
    let counts = TcbManifestCounts {
        total_linked_binaries,
        composed_verified_count: composed_verified.len(),
        external_attested_count: external_attested.len(),
        pinned_tcb_count: pinned_tcb.len(),
        residual_tcb_count,
    };

    let deployment_manifest_sha256 = deployment_manifest_digest(manifest)?;

    let mut tcb = AuditedTcbManifest {
        schema_version: TCB_MANIFEST_SCHEMA_VERSION,
        kind: TCB_MANIFEST_KIND.to_string(),
        repository: manifest.repository.clone(),
        target_arch: manifest.target_arch.clone(),
        build_profile: manifest.build_profile.clone(),
        deployment_manifest_sha256,
        platform: manifest.platform.clone(),
        unconditional_proved: false,
        counts,
        composed_verified,
        external_attested,
        pinned_tcb,
        residual_platform_tcb,
        manifest_fingerprint: String::new(),
    };
    tcb.manifest_fingerprint = compute_tcb_manifest_fingerprint(&tcb)?;

    // Self-check fail-closed before returning.
    validate_tcb_manifest(&tcb, Some(manifest))?;
    Ok(tcb)
}

/// Validate an `AuditedTcbManifest` fail-closed for cryptographic intactness,
/// bucket exclusivity, WS-0 soundness, and optional completeness against a
/// `DeploymentManifest`.
pub fn validate_tcb_manifest(
    tcb: &AuditedTcbManifest,
    deployment: Option<&DeploymentManifest>,
) -> Result<(), BoundaryError> {
    let mut violations: Vec<PolicyViolation> = Vec::new();

    if tcb.schema_version != TCB_MANIFEST_SCHEMA_VERSION {
        violations.push(PolicyViolation::new(
            "invalid_tcb_schema_version",
            format!(
                "TCB manifest schema_version must be {TCB_MANIFEST_SCHEMA_VERSION}, got {}",
                tcb.schema_version
            ),
        ));
    }

    if tcb.kind != TCB_MANIFEST_KIND {
        violations.push(PolicyViolation::new(
            "invalid_tcb_kind",
            format!(
                "TCB manifest kind must be `{TCB_MANIFEST_KIND}`, got {:?}",
                tcb.kind
            ),
        ));
    }

    if tcb.unconditional_proved {
        violations.push(PolicyViolation::new(
            "unconditional_proved_forbidden",
            "AuditedTcbManifest cannot set `unconditional_proved = true` while runtime/kernel/platform TCB remains",
        ));
    }

    if !is_valid_sha256_hex(&tcb.deployment_manifest_sha256) {
        violations.push(PolicyViolation::new(
            "invalid_deployment_manifest_sha256",
            format!(
                "TCB manifest deployment_manifest_sha256 `{}` is not a valid 64-hex SHA-256",
                tcb.deployment_manifest_sha256
            ),
        ));
    }

    if !is_valid_sha256_hex(&tcb.manifest_fingerprint) || !verify_tcb_manifest_fingerprint(tcb) {
        violations.push(PolicyViolation::new(
            "tcb_manifest_fingerprint_mismatch",
            "AuditedTcbManifest SHA-256 fingerprint verification failed (tampered manifest)",
        ));
    }

    // Mutually exclusive partition check across all 3 buckets.
    let mut seen: BTreeMap<(BinaryArtifactKind, String), (LibraryTrustStatus, String)> =
        BTreeMap::new();

    for entry in &tcb.composed_verified {
        if entry.name.trim().is_empty() {
            violations.push(PolicyViolation::new(
                "empty_composed_name",
                "composed_verified entry has empty name",
            ));
        }
        if !is_valid_sha256_hex(&entry.elf_sha256) {
            violations.push(
                PolicyViolation::new(
                    "invalid_composed_elf_sha256",
                    format!("composed_verified `{}` has invalid elf_sha256", entry.name),
                )
                .with_target(entry.name.clone()),
            );
        }
        if !is_valid_sha256_hex(&entry.receipt_sha256)
            || !is_valid_sha256_hex(&entry.bundle_sha256)
        {
            violations.push(
                PolicyViolation::new(
                    "invalid_composed_receipt_sha256",
                    format!(
                        "composed_verified `{}` has invalid receipt_sha256 or bundle_sha256",
                        entry.name
                    ),
                )
                .with_target(entry.name.clone()),
            );
        }
        if entry.verified_symbols.is_empty()
            || entry.verified_symbol_count != entry.verified_symbols.len()
        {
            violations.push(
                PolicyViolation::new(
                    "invalid_composed_symbols",
                    format!(
                        "composed_verified `{}` must have non-empty verified_symbols matching verified_symbol_count",
                        entry.name
                    ),
                )
                .with_target(entry.name.clone()),
            );
        }
        if seen
            .insert(
                (entry.artifact_kind, entry.name.clone()),
                (LibraryTrustStatus::ComposedVerified, entry.elf_sha256.clone()),
            )
            .is_some()
        {
            violations.push(
                PolicyViolation::new(
                    "duplicate_tcb_binary",
                    format!(
                        "binary `{}` appears in multiple TCB manifest entries/buckets",
                        entry.name
                    ),
                )
                .with_target(entry.name.clone()),
            );
        }
    }

    for entry in &tcb.external_attested {
        if entry.name.trim().is_empty() || entry.attestation_id.trim().is_empty() {
            violations.push(PolicyViolation::new(
                "empty_external_attested_identity",
                "external_attested entry has empty name or attestation_id",
            ));
        }
        if !is_valid_sha256_hex(&entry.elf_sha256)
            || !is_valid_sha256_hex(&entry.proof_receipt_sha256)
            || !is_valid_sha256_hex(&entry.attestation_sha256)
        {
            violations.push(
                PolicyViolation::new(
                    "invalid_external_attested_sha256",
                    format!(
                        "external_attested `{}` has invalid elf/receipt/attestation SHA-256",
                        entry.name
                    ),
                )
                .with_target(entry.name.clone()),
            );
        }
        if entry.verified_symbols.is_empty()
            || entry.verified_symbol_count != entry.verified_symbols.len()
        {
            violations.push(
                PolicyViolation::new(
                    "invalid_external_attested_symbols",
                    format!(
                        "external_attested `{}` must have non-empty verified_symbols matching verified_symbol_count",
                        entry.name
                    ),
                )
                .with_target(entry.name.clone()),
            );
        }
        if seen
            .insert(
                (entry.artifact_kind, entry.name.clone()),
                (LibraryTrustStatus::ExternalAttested, entry.elf_sha256.clone()),
            )
            .is_some()
        {
            violations.push(
                PolicyViolation::new(
                    "duplicate_tcb_binary",
                    format!(
                        "binary `{}` appears in multiple TCB manifest entries/buckets",
                        entry.name
                    ),
                )
                .with_target(entry.name.clone()),
            );
        }
    }

    for entry in &tcb.pinned_tcb {
        if entry.name.trim().is_empty() {
            violations.push(PolicyViolation::new(
                "empty_pinned_tcb_name",
                "pinned_tcb entry has empty name",
            ));
        }
        if !is_valid_sha256_hex(&entry.elf_sha256) {
            violations.push(
                PolicyViolation::new(
                    "invalid_pinned_tcb_sha256",
                    format!("pinned_tcb `{}` has invalid elf_sha256", entry.name),
                )
                .with_target(entry.name.clone()),
            );
        }
        if seen
            .insert(
                (entry.artifact_kind, entry.name.clone()),
                (LibraryTrustStatus::PinnedTcb, entry.elf_sha256.clone()),
            )
            .is_some()
        {
            violations.push(
                PolicyViolation::new(
                    "duplicate_tcb_binary",
                    format!(
                        "binary `{}` appears in multiple TCB manifest entries/buckets",
                        entry.name
                    ),
                )
                .with_target(entry.name.clone()),
            );
        }
    }

    let expected_total =
        tcb.composed_verified.len() + tcb.external_attested.len() + tcb.pinned_tcb.len();
    let expected_residual = tcb.external_attested.len() + tcb.pinned_tcb.len();
    if tcb.counts.total_linked_binaries != expected_total
        || tcb.counts.composed_verified_count != tcb.composed_verified.len()
        || tcb.counts.external_attested_count != tcb.external_attested.len()
        || tcb.counts.pinned_tcb_count != tcb.pinned_tcb.len()
        || tcb.counts.residual_tcb_count != expected_residual
    {
        violations.push(PolicyViolation::new(
            "tcb_counts_mismatch",
            "AuditedTcbManifest.counts do not match the bucket lengths",
        ));
    }

    if let Some(dep) = deployment {
        let expected_dep_sha = deployment_manifest_digest(dep)?;
        if tcb.deployment_manifest_sha256 != expected_dep_sha {
            violations.push(PolicyViolation::new(
                "deployment_manifest_digest_mismatch",
                format!(
                    "AuditedTcbManifest pins deployment_manifest_sha256 `{}`, expected `{expected_dep_sha}`",
                    tcb.deployment_manifest_sha256
                ),
            ));
        }

        let mut expected_keys: BTreeSet<(BinaryArtifactKind, String)> = BTreeSet::new();
        for lib in &dep.linked_libraries {
            let key = (BinaryArtifactKind::SharedLibrary, lib.soname.clone());
            expected_keys.insert(key.clone());
            match seen.get(&key) {
                Some((bucket, sha)) => {
                    if *bucket != lib.trust_status {
                        violations.push(
                            PolicyViolation::new(
                                "tcb_bucket_mismatch",
                                format!(
                                    "linked library `{}` classified as `{}` in TCB manifest, expected `{}`",
                                    lib.soname,
                                    bucket.as_str(),
                                    lib.trust_status.as_str()
                                ),
                            )
                            .with_target(lib.soname.clone()),
                        );
                    }
                    if sha != &lib.elf_sha256 {
                        violations.push(
                            PolicyViolation::new(
                                "tcb_library_sha256_mismatch",
                                format!(
                                    "linked library `{}` SHA-256 `{sha}` in TCB manifest does not match deployment manifest `{}`",
                                    lib.soname, lib.elf_sha256
                                ),
                            )
                            .with_target(lib.soname.clone()),
                        );
                    }
                }
                None => {
                    violations.push(
                        PolicyViolation::new(
                            "missing_linked_library_in_tcb",
                            format!(
                                "linked library `{}` from deployment manifest is missing from AuditedTcbManifest",
                                lib.soname
                            ),
                        )
                        .with_target(lib.soname.clone()),
                    );
                }
            }
        }
        for arch in &dep.static_archives {
            let key = (BinaryArtifactKind::StaticArchive, arch.name.clone());
            expected_keys.insert(key.clone());
            match seen.get(&key) {
                Some((bucket, sha)) => {
                    if *bucket != arch.trust_status {
                        violations.push(
                            PolicyViolation::new(
                                "tcb_bucket_mismatch",
                                format!(
                                    "static archive `{}` classified as `{}` in TCB manifest, expected `{}`",
                                    arch.name,
                                    bucket.as_str(),
                                    arch.trust_status.as_str()
                                ),
                            )
                            .with_target(arch.name.clone()),
                        );
                    }
                    if sha != &arch.archive_sha256 {
                        violations.push(
                            PolicyViolation::new(
                                "tcb_archive_sha256_mismatch",
                                format!(
                                    "static archive `{}` SHA-256 `{sha}` in TCB manifest does not match deployment manifest `{}`",
                                    arch.name, arch.archive_sha256
                                ),
                            )
                            .with_target(arch.name.clone()),
                        );
                    }
                }
                None => {
                    violations.push(
                        PolicyViolation::new(
                            "missing_static_archive_in_tcb",
                            format!(
                                "static archive `{}` from deployment manifest is missing from AuditedTcbManifest",
                                arch.name
                            ),
                        )
                        .with_target(arch.name.clone()),
                    );
                }
            }
        }

        for (kind, name) in seen.keys() {
            if !expected_keys.contains(&(*kind, name.clone())) {
                violations.push(
                    PolicyViolation::new(
                        "unexpected_binary_in_tcb",
                        format!(
                            "TCB manifest contains {} `{name}` not declared in deployment manifest",
                            kind.as_str()
                        ),
                    )
                    .with_target(name.clone()),
                );
            }
        }
    }

    if !violations.is_empty() {
        return Err(BoundaryError::policy_failed(violations));
    }

    Ok(())
}
