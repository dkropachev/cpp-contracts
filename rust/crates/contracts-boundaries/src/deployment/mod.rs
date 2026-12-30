//! Strict `#[serde(deny_unknown_fields)]` Deployment Environment Manifest
//! (`contracts/deployment-manifest.toml`) schema and fail-closed validator (`#599`).
//!
//! Pins a concrete linked ELF64 deployment binary to:
//! - Exact target architecture (`x86_64` | `aarch64`), compiler identity, build profile, and build flags,
//! - Deployment platform (AWS AMI ID, OS, kernel release, kernel build ID, and optional WS-2
//!   `KernelConformanceReceipt` SHA-256),
//! - Exact SHA-256 digests and trust statuses of all linked dynamic (`.so`) and static (`.a`) libraries,
//! - Explicit `unexamined/*` boundaries eliminated for that pinned binary configuration.

pub mod model;
pub mod validate;

pub use model::{
    CompilerPin, DeploymentManifest, DeploymentManifestValidationSummary, DeploymentPlatform,
    LibraryTrustStatus, PinnedDynamicLibrary, PinnedStaticArchive,
    ALLOWED_ELIMINABLE_UNEXAMINED_BOUNDARIES, BINARY_DEPLOYMENT_CERTIFICATE_KIND,
    BINARY_DEPLOYMENT_CERTIFICATE_SCHEMA_VERSION, DEPLOYMENT_MANIFEST_KIND,
    DEPLOYMENT_MANIFEST_SCHEMA_VERSION, SUPPORTED_DEPLOYMENT_ARCHES,
};
pub use validate::{
    build_flags_digest, deployment_manifest_digest, load_deployment_manifest,
    parse_deployment_manifest_toml, validate_aws_ami_id, validate_deployment_manifest,
    validate_deployment_manifest_with_attestations, validate_kernel_build_id,
    verify_manifest_kernel_conformance_receipt, VerifiedKernelReceiptPin,
};
