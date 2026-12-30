//! Strict `#[serde(deny_unknown_fields)]` data model for deployment environment
//! manifests (`contracts/deployment-manifest.toml`, `#599`).

use serde::{Deserialize, Serialize};

use crate::attestation::ExternalProofAttestation;

/// Supported `deployment-manifest.toml` schema version.
pub const DEPLOYMENT_MANIFEST_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for a deployment environment manifest.
pub const DEPLOYMENT_MANIFEST_KIND: &str = "deployment-manifest";

/// Supported `BinaryDeploymentCertificate` schema version.
pub const BINARY_DEPLOYMENT_CERTIFICATE_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for a whole-binary deployment certificate.
pub const BINARY_DEPLOYMENT_CERTIFICATE_KIND: &str = "binary-deployment-certificate";

/// Supported target architecture identifiers for pinned deployments.
pub const SUPPORTED_DEPLOYMENT_ARCHES: &[&str] = &["x86_64", "aarch64"];

/// Canonical `unexamined/*` boundaries that may be eliminated when pinning a
/// concrete linked executable to a single architecture, compiler, and build profile.
pub const ALLOWED_ELIMINABLE_UNEXAMINED_BOUNDARIES: &[&str] = &[
    "unexamined/architectures-and-compilers",
    "unexamined/optional-build-modes-and-features",
];

/// Trust classification for a pinned linked shared library or static archive.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum LibraryTrustStatus {
    /// Library has its own verified contract bundle composed across the FFI/ABI boundary.
    ComposedVerified,
    /// Library carries an external attestation / digest commitment but is not locally verified.
    ExternalAttested,
    /// Unverified third-party or system runtime library pinned by exact ELF SHA-256 digest in TCB.
    PinnedTcb,
}

impl LibraryTrustStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ComposedVerified => "composed-verified",
            Self::ExternalAttested => "external-attested",
            Self::PinnedTcb => "pinned-tcb",
        }
    }

    /// Whether this library remains part of the unverified trusted computing base.
    pub const fn remains_in_tcb(self) -> bool {
        !matches!(self, Self::ComposedVerified)
    }
}

/// Pinned compiler identity for the deployment binary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompilerPin {
    /// Compiler driver name (e.g., `"clang++"`).
    pub name: String,
    /// Exact compiler version string (e.g., `"clang version 22.1.8 (...)"`).
    pub version: String,
}

/// Target OS, Linux kernel, AWS AMI, and WS-2 kernel conformance receipt pinning.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeploymentPlatform {
    /// Optional pinned AWS AMI ID (e.g., `"ami-0abcdef1234567890"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub aws_ami_id: Option<String>,
    /// Target OS name/release (e.g., `"Ubuntu 24.04 LTS"` or `"Amazon Linux 2023"`).
    pub os_name: String,
    /// Pinned Linux kernel release string (e.g., `"6.12.13-200.fc41.x86_64"`).
    pub kernel_release: String,
    /// Optional pinned Linux kernel ELF GNU Build-ID hex or `sha256:<hex>`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_build_id: Option<String>,
    /// Optional relative or absolute path to a WS-2 `KernelConformanceReceipt` JSON file.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_conformance_receipt: Option<String>,
    /// Optional exact SHA-256 hex digest of the pinned `KernelConformanceReceipt` JSON file.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_conformance_receipt_sha256: Option<String>,
}

/// Exact SHA-256 digest pin for a dynamically linked `.so` dependency (`DT_NEEDED`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedDynamicLibrary {
    /// Shared library SONAME as referenced by ELF `DT_NEEDED` (e.g., `"libc.so.6"`).
    pub soname: String,
    /// Filesystem path to the exact `.so` binary on the build/deployment image.
    pub path: String,
    /// Exact lowercase 64-hex SHA-256 digest of the `.so` ELF file bytes.
    pub elf_sha256: String,
    /// Trust classification of this dependency.
    pub trust_status: LibraryTrustStatus,
    /// Optional explicit pinned symbol list for `pinned-tcb` libraries (e.g., `glibc`/`libstdc++`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pinned_symbols: Vec<String>,
    /// Optional verified caller ABI contracts upheld across this library boundary.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub caller_abi_contracts: Vec<String>,
}

/// Exact SHA-256 digest pin for a statically linked `.a` archive dependency.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedStaticArchive {
    /// Archive name (e.g., `"libseastar.a"`).
    pub name: String,
    /// Filesystem path to the `.a` archive.
    pub path: String,
    /// Exact lowercase 64-hex SHA-256 digest of the `.a` archive bytes.
    pub archive_sha256: String,
    /// Trust classification of this archive.
    pub trust_status: LibraryTrustStatus,
    /// Optional explicit pinned symbol list for `pinned-tcb` archives.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pinned_symbols: Vec<String>,
    /// Optional verified caller ABI contracts upheld across this archive boundary.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub caller_abi_contracts: Vec<String>,
}

/// Top-level Deployment Environment Manifest (`contracts/deployment-manifest.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeploymentManifest {
    pub schema_version: u32,
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repository: Option<String>,
    pub target_arch: String,
    pub compiler: CompilerPin,
    pub build_profile: String,
    pub build_flags: Vec<String>,
    pub platform: DeploymentPlatform,
    #[serde(default)]
    pub linked_libraries: Vec<PinnedDynamicLibrary>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub static_archives: Vec<PinnedStaticArchive>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub eliminated_unexamined_boundaries: Vec<String>,
    /// Optional inline external formal proof attestations (`#600`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub external_attestations: Vec<ExternalProofAttestation>,
    /// Optional paths to standalone external attestation `.toml`/`.json` files (`#600`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub external_attestation_files: Vec<String>,
    /// Optional paths to WS-3 `DependencyImportReceipt` JSON files (`#600`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dependency_import_receipts: Vec<String>,
}

/// Deterministic validation summary for a `DeploymentManifest`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeploymentManifestValidationSummary {
    pub status: String,
    pub schema_version: u32,
    pub kind: String,
    pub target_arch: String,
    pub compiler_name: String,
    pub compiler_version: String,
    pub build_profile: String,
    pub build_flags_sha256: String,
    pub linked_library_count: usize,
    pub static_archive_count: usize,
    pub eliminated_unexamined_boundaries: Vec<String>,
    pub manifest_sha256: String,
}
