//! External formal proof attestation schema and fail-closed validator (`#600`).
//!
//! Allows deployments that link externally verified C/C++/crypto libraries (for
//! example AWS `s2n-tls` or `AWS-LC` verified with SAW/Coq/Kani/CBMC) to bind
//! an exact shared-library or static-archive ELF SHA-256 digest to a verifiable
//! formal proof receipt without fabricating proofs for unverified libraries and
//! while honestly preserving all residual assumptions (`unconditional_proved`
//! is ALWAYS `false`).

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string, sha256_bytes,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::{BoundaryError, PolicyViolation};

/// Supported `ExternalProofAttestation` schema version.
pub const EXTERNAL_ATTESTATION_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for an external formal proof attestation.
pub const EXTERNAL_ATTESTATION_KIND: &str = "external-proof-attestation";

/// Supported external prover / formal verification systems.
pub const SUPPORTED_PROVER_SYSTEMS: &[&str] = &[
    "saw", "coq", "kani", "cbmc", "isabelle", "lean", "verus", "antt",
];

fn default_attestation_schema_version() -> u32 {
    EXTERNAL_ATTESTATION_SCHEMA_VERSION
}

fn default_attestation_kind() -> String {
    EXTERNAL_ATTESTATION_KIND.to_string()
}

/// Formal verification system that produced an external library proof artifact.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ProverSystem {
    Saw,
    Coq,
    Kani,
    Cbmc,
    Isabelle,
    Lean,
    Verus,
    Antt,
}

impl ProverSystem {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Saw => "saw",
            Self::Coq => "coq",
            Self::Kani => "kani",
            Self::Cbmc => "cbmc",
            Self::Isabelle => "isabelle",
            Self::Lean => "lean",
            Self::Verus => "verus",
            Self::Antt => "antt",
        }
    }
}

impl std::fmt::Display for ProverSystem {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A single ABI symbol covered by an `ExternalProofAttestation`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AttestedAbiSymbol {
    /// Exported ABI symbol name (e.g., `"s2n_negotiate"` or `"SHA256_Update"`).
    pub symbol_name: String,
    /// Exact C/C++ ABI signature string.
    pub signature: String,
    /// Formal properties discharged by the external proof for this symbol (must be non-empty).
    pub guaranteed_properties: Vec<String>,
    /// Preconditions the caller must uphold when invoking this symbol.
    #[serde(default)]
    pub caller_preconditions: Vec<String>,
}

/// Strict `#[serde(deny_unknown_fields)]` external formal proof attestation
/// (`contracts/attestations/*.toml` or inline `[[external_attestations]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExternalProofAttestation {
    #[serde(default = "default_attestation_schema_version")]
    pub schema_version: u32,
    #[serde(default = "default_attestation_kind")]
    pub kind: String,
    /// Stable attestation identifier (e.g., `"aws-lc-sha256-saw-v1"`).
    pub id: String,
    /// Human-readable library name (e.g., `"s2n-tls"` or `"aws-lc"`).
    pub library_name: String,
    /// ELF SONAME (`.so`) or archive name (`.a`) matched against `deployment-manifest.toml`.
    pub soname: String,
    /// Exact lowercase 64-hex SHA-256 digest of the pinned `.so` or `.a` binary bytes.
    pub library_elf_sha256: String,
    /// Pinned upstream source revision (git commit SHA or release tag).
    pub upstream_revision: String,
    /// Formal verification prover system (`saw` | `coq` | `kani` | `cbmc` | `isabelle` | `lean` | `verus` | `antt`).
    pub prover_system: ProverSystem,
    /// Immutable URI or repository-relative path to the external proof artifact/receipt.
    pub proof_artifact_uri: String,
    /// Exact lowercase 64-hex SHA-256 digest of the external proof artifact/receipt.
    pub proof_receipt_sha256: String,
    /// Verified ABI symbols covered by this external proof (must be non-empty).
    pub verified_symbols: Vec<AttestedAbiSymbol>,
    /// Honestly preserved residual assumptions (hardware, prover TCB, build flags, etc.).
    #[serde(default)]
    pub residual_assumptions: Vec<String>,
    /// Always `false`: external attestations NEVER discharge whole-system unconditional proofs.
    /// Setting `unconditional_proved = true` fails closed unconditionally.
    #[serde(default)]
    pub unconditional_proved: bool,
}

/// Deterministic validation summary for a validated `ExternalProofAttestation`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExternalAttestationValidationSummary {
    pub status: String,
    pub id: String,
    pub library_name: String,
    pub soname: String,
    pub library_elf_sha256: String,
    pub upstream_revision: String,
    pub prover_system: ProverSystem,
    pub proof_artifact_uri: String,
    pub proof_receipt_sha256: String,
    pub verified_symbol_count: usize,
    pub residual_assumption_count: usize,
    pub unconditional_proved: bool,
    pub attestation_sha256: String,
}

/// Verified live-binary binding produced by `verify_attestation_against_elf`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ElfAttestationVerification {
    pub attestation_id: String,
    pub library_name: String,
    pub soname: String,
    pub prover_system: ProverSystem,
    pub elf_path: String,
    pub resolved_path: String,
    pub expected_elf_sha256: String,
    pub actual_elf_sha256: String,
    pub attestation_sha256: String,
    pub verified_symbol_count: usize,
    pub residual_assumptions: Vec<String>,
    pub unconditional_proved: bool,
}

/// Compute the deterministic canonical JSON SHA-256 digest of an `ExternalProofAttestation`.
pub fn external_attestation_digest(
    attestation: &ExternalProofAttestation,
) -> Result<String, BoundaryError> {
    Ok(canonical_json_sha256(attestation)?)
}

/// Parse an `ExternalProofAttestation` from strict TOML (`#[serde(deny_unknown_fields)]`).
pub fn parse_external_attestation_toml(
    input: &str,
) -> Result<ExternalProofAttestation, BoundaryError> {
    Ok(toml::from_str(input)?)
}

/// Parse an `ExternalProofAttestation` from strict JSON (`#[serde(deny_unknown_fields)]`).
pub fn parse_external_attestation_json(
    input: &str,
) -> Result<ExternalProofAttestation, BoundaryError> {
    Ok(serde_json::from_str(input)?)
}

/// Load an `ExternalProofAttestation` from a `.toml` or `.json` file (refusing symlink files)
/// and validate it fail-closed.
pub fn load_external_attestation(
    path: &Path,
) -> Result<(ExternalProofAttestation, ExternalAttestationValidationSummary), BoundaryError> {
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .map(str::to_ascii_lowercase);
    let text = read_regular_to_string(path)?;
    let attestation = match ext.as_deref() {
        Some("toml") => parse_external_attestation_toml(&text)?,
        Some("json") => parse_external_attestation_json(&text)?,
        _ => {
            return Err(BoundaryError::UnsupportedExtension(
                path.display().to_string(),
            ));
        }
    };
    let summary = validate_external_attestation(&attestation)?;
    Ok((attestation, summary))
}

/// Validate all schema, digest, symbol, property, and WS-0 soundness invariants
/// of an `ExternalProofAttestation` fail-closed.
pub fn validate_external_attestation(
    attestation: &ExternalProofAttestation,
) -> Result<ExternalAttestationValidationSummary, BoundaryError> {
    let mut violations: Vec<PolicyViolation> = Vec::new();
    let att_id = if attestation.id.trim().is_empty() {
        "<empty-attestation-id>".to_string()
    } else {
        attestation.id.clone()
    };

    if attestation.schema_version != EXTERNAL_ATTESTATION_SCHEMA_VERSION {
        violations.push(
            PolicyViolation::new(
                "invalid_attestation_schema_version",
                format!(
                    "external attestation `{att_id}` schema_version must be {EXTERNAL_ATTESTATION_SCHEMA_VERSION}, got {}",
                    attestation.schema_version
                ),
            )
            .with_boundary(att_id.clone()),
        );
    }

    if attestation.kind != EXTERNAL_ATTESTATION_KIND {
        violations.push(
            PolicyViolation::new(
                "invalid_attestation_kind",
                format!(
                    "external attestation `{att_id}` kind must be `{EXTERNAL_ATTESTATION_KIND}`, got {:?}",
                    attestation.kind
                ),
            )
            .with_boundary(att_id.clone()),
        );
    }

    if attestation.id.trim().is_empty() {
        violations.push(PolicyViolation::new(
            "empty_attestation_id",
            "external attestation `id` must be non-empty",
        ));
    }

    if attestation.library_name.trim().is_empty() {
        violations.push(
            PolicyViolation::new(
                "empty_library_name",
                format!("external attestation `{att_id}` `library_name` must be non-empty"),
            )
            .with_boundary(att_id.clone()),
        );
    }

    if attestation.soname.trim().is_empty() {
        violations.push(
            PolicyViolation::new(
                "empty_soname",
                format!("external attestation `{att_id}` `soname` must be non-empty"),
            )
            .with_boundary(att_id.clone()),
        );
    }

    if !is_valid_sha256_hex(&attestation.library_elf_sha256) {
        violations.push(
            PolicyViolation::new(
                "invalid_library_elf_sha256",
                format!(
                    "external attestation `{att_id}` has malformed library_elf_sha256 `{}` (expected 64 lowercase hex chars)",
                    attestation.library_elf_sha256
                ),
            )
            .with_boundary(att_id.clone())
            .with_target(attestation.soname.clone()),
        );
    }

    if attestation.upstream_revision.trim().is_empty() {
        violations.push(
            PolicyViolation::new(
                "empty_upstream_revision",
                format!("external attestation `{att_id}` `upstream_revision` must be non-empty"),
            )
            .with_boundary(att_id.clone()),
        );
    }

    if attestation.proof_artifact_uri.trim().is_empty() {
        violations.push(
            PolicyViolation::new(
                "empty_proof_artifact_uri",
                format!("external attestation `{att_id}` `proof_artifact_uri` must be non-empty"),
            )
            .with_boundary(att_id.clone()),
        );
    }

    if !is_valid_sha256_hex(&attestation.proof_receipt_sha256) {
        violations.push(
            PolicyViolation::new(
                "invalid_proof_receipt_sha256",
                format!(
                    "external attestation `{att_id}` has malformed proof_receipt_sha256 `{}` (expected 64 lowercase hex chars)",
                    attestation.proof_receipt_sha256
                ),
            )
            .with_boundary(att_id.clone()),
        );
    }

    if attestation.unconditional_proved {
        violations.push(
            PolicyViolation::new(
                "unconditional_proved_forbidden",
                format!(
                    "external attestation `{att_id}` cannot set `unconditional_proved = true`; external proofs always preserve residual assumptions"
                ),
            )
            .with_boundary(att_id.clone()),
        );
    }

    if attestation.verified_symbols.is_empty() {
        violations.push(
            PolicyViolation::new(
                "empty_verified_symbols",
                format!(
                    "external attestation `{att_id}` must declare at least one verified ABI symbol"
                ),
            )
            .with_boundary(att_id.clone()),
        );
    } else {
        let mut seen_symbols = BTreeSet::new();
        for (idx, sym) in attestation.verified_symbols.iter().enumerate() {
            if sym.symbol_name.trim().is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "empty_attested_symbol_name",
                        format!(
                            "external attestation `{att_id}` verified_symbols[{idx}].symbol_name must be non-empty"
                        ),
                    )
                    .with_boundary(att_id.clone()),
                );
            } else if !seen_symbols.insert(sym.symbol_name.clone()) {
                violations.push(
                    PolicyViolation::new(
                        "duplicate_attested_symbol",
                        format!(
                            "external attestation `{att_id}` declares duplicate verified symbol `{}`",
                            sym.symbol_name
                        ),
                    )
                    .with_boundary(att_id.clone())
                    .with_target(sym.symbol_name.clone()),
                );
            }

            if sym.signature.trim().is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "empty_attested_symbol_signature",
                        format!(
                            "external attestation `{att_id}` symbol `{}` must declare a non-empty ABI signature",
                            sym.symbol_name
                        ),
                    )
                    .with_boundary(att_id.clone())
                    .with_target(sym.symbol_name.clone()),
                );
            }

            if sym.guaranteed_properties.is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "empty_guaranteed_properties",
                        format!(
                            "external attestation `{att_id}` symbol `{}` must declare at least one guaranteed property",
                            sym.symbol_name
                        ),
                    )
                    .with_boundary(att_id.clone())
                    .with_target(sym.symbol_name.clone()),
                );
            } else {
                for (pidx, prop) in sym.guaranteed_properties.iter().enumerate() {
                    if prop.trim().is_empty() {
                        violations.push(
                            PolicyViolation::new(
                                "blank_guaranteed_property",
                                format!(
                                    "external attestation `{att_id}` symbol `{}` guaranteed_properties[{pidx}] must not be blank",
                                    sym.symbol_name
                                ),
                            )
                            .with_boundary(att_id.clone())
                            .with_target(sym.symbol_name.clone()),
                        );
                    }
                }
            }

            for (cidx, pre) in sym.caller_preconditions.iter().enumerate() {
                if pre.trim().is_empty() {
                    violations.push(
                        PolicyViolation::new(
                            "blank_caller_precondition",
                            format!(
                                "external attestation `{att_id}` symbol `{}` caller_preconditions[{cidx}] must not be blank",
                                sym.symbol_name
                            ),
                        )
                        .with_boundary(att_id.clone())
                        .with_target(sym.symbol_name.clone()),
                    );
                }
            }
        }
    }

    for (idx, assumption) in attestation.residual_assumptions.iter().enumerate() {
        if assumption.trim().is_empty() {
            violations.push(
                PolicyViolation::new(
                    "blank_residual_assumption",
                    format!(
                        "external attestation `{att_id}` residual_assumptions[{idx}] must not be blank"
                    ),
                )
                .with_boundary(att_id.clone()),
            );
        }
    }

    if !violations.is_empty() {
        return Err(BoundaryError::policy_failed(violations));
    }

    let attestation_sha256 = external_attestation_digest(attestation)?;
    Ok(ExternalAttestationValidationSummary {
        status: "valid".to_string(),
        id: attestation.id.clone(),
        library_name: attestation.library_name.clone(),
        soname: attestation.soname.clone(),
        library_elf_sha256: attestation.library_elf_sha256.clone(),
        upstream_revision: attestation.upstream_revision.clone(),
        prover_system: attestation.prover_system,
        proof_artifact_uri: attestation.proof_artifact_uri.clone(),
        proof_receipt_sha256: attestation.proof_receipt_sha256.clone(),
        verified_symbol_count: attestation.verified_symbols.len(),
        residual_assumption_count: attestation.residual_assumptions.len(),
        unconditional_proved: false,
        attestation_sha256,
    })
}

/// Safely read a regular binary artifact after resolving SONAME symlinks (such as
/// `/lib64/libs2n.so.1 -> libs2n.so.1.5.0`), rejecting directories/FIFOs/devices.
pub(crate) fn read_followed_regular_binary(path: &Path) -> Result<(PathBuf, Vec<u8>), PolicyViolation> {
    let canonical = fs::canonicalize(path).map_err(|e| {
        PolicyViolation::new(
            "missing_binary_artifact",
            format!("cannot resolve binary artifact `{}`: {e}", path.display()),
        )
    })?;
    let meta = fs::metadata(&canonical).map_err(|e| {
        PolicyViolation::new(
            "unreadable_binary_artifact",
            format!("cannot stat binary artifact `{}`: {e}", canonical.display()),
        )
    })?;
    if !meta.is_file() {
        return Err(PolicyViolation::new(
            "non_regular_binary_artifact",
            format!("binary artifact `{}` is not a regular file", canonical.display()),
        ));
    }
    let bytes = fs::read(&canonical).map_err(|e| {
        PolicyViolation::new(
            "unreadable_binary_artifact",
            format!("cannot read binary artifact `{}`: {e}", canonical.display()),
        )
    })?;
    Ok((canonical, bytes))
}

fn is_elf_or_ar_binary(bytes: &[u8]) -> bool {
    bytes.starts_with(b"\x7fELF") || bytes.starts_with(b"!<arch>\n")
}

/// Verify an `ExternalProofAttestation` fail-closed against a live `.so` ELF or `.a` archive on disk.
///
/// Any 1-byte tamper in the `.so`/`.a` binary, missing file, non-ELF/non-archive format,
/// or invalid attestation field fails closed.
pub fn verify_attestation_against_elf(
    attestation: &ExternalProofAttestation,
    elf_path: &Path,
) -> Result<ElfAttestationVerification, BoundaryError> {
    let summary = validate_external_attestation(attestation)?;

    let (canonical, bytes) = read_followed_regular_binary(elf_path).map_err(|v| {
        BoundaryError::policy_failed(vec![v
            .with_boundary(attestation.id.clone())
            .with_target(attestation.soname.clone())])
    })?;

    let mut violations = Vec::new();
    if !is_elf_or_ar_binary(&bytes) {
        violations.push(
            PolicyViolation::new(
                "invalid_attested_binary_format",
                format!(
                    "attested artifact `{}` (`{}`) is neither an ELF binary nor a GNU ar archive",
                    attestation.soname,
                    canonical.display()
                ),
            )
            .with_boundary(attestation.id.clone())
            .with_target(attestation.soname.clone()),
        );
    }

    let actual_elf_sha256 = sha256_bytes(&bytes);
    if actual_elf_sha256 != attestation.library_elf_sha256 {
        violations.push(
            PolicyViolation::new(
                "attestation_elf_sha256_mismatch",
                format!(
                    "external attestation `{}` (`{}`) ELF SHA-256 mismatch on `{}`: expected `{}`, got `{actual_elf_sha256}`",
                    attestation.id,
                    attestation.soname,
                    canonical.display(),
                    attestation.library_elf_sha256
                ),
            )
            .with_boundary(attestation.id.clone())
            .with_target(attestation.soname.clone()),
        );
    }

    if !violations.is_empty() {
        return Err(BoundaryError::policy_failed(violations));
    }

    Ok(ElfAttestationVerification {
        attestation_id: attestation.id.clone(),
        library_name: attestation.library_name.clone(),
        soname: attestation.soname.clone(),
        prover_system: attestation.prover_system,
        elf_path: elf_path.display().to_string(),
        resolved_path: canonical.display().to_string(),
        expected_elf_sha256: attestation.library_elf_sha256.clone(),
        actual_elf_sha256,
        attestation_sha256: summary.attestation_sha256,
        verified_symbol_count: attestation.verified_symbols.len(),
        residual_assumptions: attestation.residual_assumptions.clone(),
        unconditional_proved: false,
    })
}
