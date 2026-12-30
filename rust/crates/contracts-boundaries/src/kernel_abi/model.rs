//! Strict `#[serde(deny_unknown_fields)]` data model for formal Linux Kernel ABI
//! contracts, Docker/OCI seccomp allowlist profiles, live kernel conformance
//! receipts, and caller-side async buffer lifetime audits (`#595`).

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Supported `kernel-abi.toml` contract schema version.
pub const KERNEL_ABI_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for a Linux kernel ABI contract.
pub const KERNEL_ABI_CONTRACT_KIND: &str = "kernel-abi-contract";

/// Supported seccomp metadata schema version.
pub const SECCOMP_PROFILE_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for generated seccomp metadata.
pub const SECCOMP_PROFILE_KIND: &str = "kernel-abi-seccomp-profile";

/// Supported kernel conformance receipt schema version.
pub const CONFORMANCE_RECEIPT_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for a kernel conformance receipt.
pub const CONFORMANCE_RECEIPT_KIND: &str = "kernel-conformance-receipt";

/// Supported async buffer lifetime audit schema version.
pub const BUFFER_LIFETIME_AUDIT_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for a caller-side async buffer lifetime audit report.
pub const BUFFER_LIFETIME_AUDIT_KIND: &str = "async-buffer-lifetime-audit";

/// Supported target OS identifiers.
pub const SUPPORTED_TARGET_OS: &[&str] = &["linux"];

/// Supported target architecture identifiers.
pub const SUPPORTED_TARGET_ARCHES: &[&str] = &["x86_64", "aarch64"];

/// Allowed fail-closed default seccomp actions (NEVER `SCMP_ACT_ALLOW`).
pub const ALLOWED_SECCOMP_DEFAULT_ACTIONS: &[&str] = &[
    "SCMP_ACT_ERRNO",
    "SCMP_ACT_KILL_PROCESS",
    "SCMP_ACT_KILL",
];

/// Executable live host-kernel probe kinds for `contracts kernel-abi check`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SyscallProbeKind {
    Eventfd2,
    Timerfd,
    Epoll,
    SocketpairNonblock,
    MmapLifecycle,
    PreadPwrite,
    IoUring,
    LinuxAio,
    Futex,
    ClockGettime,
}

impl SyscallProbeKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Eventfd2 => "eventfd2",
            Self::Timerfd => "timerfd",
            Self::Epoll => "epoll",
            Self::SocketpairNonblock => "socketpair_nonblock",
            Self::MmapLifecycle => "mmap_lifecycle",
            Self::PreadPwrite => "pread_pwrite",
            Self::IoUring => "io_uring",
            Self::LinuxAio => "linux_aio",
            Self::Futex => "futex",
            Self::ClockGettime => "clock_gettime",
        }
    }
}

/// Supported Linux asynchronous I/O ring kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AsyncRingKind {
    IoUring,
    LinuxAio,
}

impl AsyncRingKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::IoUring => "io_uring",
            Self::LinuxAio => "linux_aio",
        }
    }

    /// Required Linux syscalls that MUST be declared whenever this ring is used.
    pub const fn minimum_required_syscalls(self) -> &'static [&'static str] {
        match self {
            Self::IoUring => &["io_uring_setup", "io_uring_enter"],
            Self::LinuxAio => &["io_setup", "io_submit", "io_getevents", "io_destroy"],
        }
    }

    /// Required opcode prefix for this ring kind.
    pub const fn opcode_prefix(self) -> &'static str {
        match self {
            Self::IoUring => "IORING_OP_",
            Self::LinuxAio => "IOCB_CMD_",
        }
    }
}

/// Top-level formal Linux Kernel ABI contract (`contracts/kernel-abi.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KernelAbiContract {
    pub schema_version: u32,
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repository: Option<String>,
    pub target_os: String,
    pub target_arch: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub supported_arches: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seccomp_default_action: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seccomp_errno_ret: Option<u32>,
    pub syscalls: Vec<SyscallSpec>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub async_rings: Vec<AsyncRingSpec>,
}

/// Formal specification of a single Linux syscall in the contract surface.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SyscallSpec {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nr_x86_64: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nr_aarch64: Option<u32>,
    pub preconditions: Vec<String>,
    pub postconditions: Vec<String>,
    pub allowed_errnos: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub probe: Option<SyscallProbeKind>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub source_refs: Vec<String>,
}

impl SyscallSpec {
    pub fn nr_for_arch(&self, arch: &str) -> Option<u32> {
        match arch {
            "x86_64" => self.nr_x86_64,
            "aarch64" => self.nr_aarch64,
            _ => None,
        }
    }
}

/// Formal specification of an asynchronous Linux kernel I/O ring (`io_uring` / `linux_aio`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AsyncRingSpec {
    pub kind: AsyncRingKind,
    pub opcodes: Vec<String>,
    pub requires_buffer_pinned_until_completion: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requires_o_direct_alignment: Option<u64>,
    pub allowed_completion_errnos: Vec<String>,
    pub cq_overflow_no_silent_drop: bool,
    pub cancel_posts_deterministic_cqe: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub required_syscalls: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub source_refs: Vec<String>,
}

/// Validation summary emitted by `validate_kernel_abi_contract`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelAbiValidationSummary {
    pub status: String,
    pub schema_version: u32,
    pub kind: String,
    pub target_os: String,
    pub target_arch: String,
    pub supported_arches: Vec<String>,
    pub syscall_count: usize,
    pub async_ring_count: usize,
    pub probe_count: usize,
    pub contract_sha256: String,
}

/// Docker/OCI seccomp architecture mapping entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeccompArchMap {
    pub architecture: String,
    #[serde(rename = "subArchitectures")]
    pub sub_architectures: Vec<String>,
}

/// Docker/OCI seccomp syscall rule entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeccompSyscallRule {
    pub names: Vec<String>,
    pub action: String,
    pub args: Vec<serde_json::Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<String>,
}

/// Cryptographic provenance metadata binding an exported seccomp profile to its contract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeccompContractsMetadata {
    pub schema_version: u32,
    pub kind: String,
    pub contract_sha256: String,
    pub target_os: String,
    pub target_arch: String,
    pub syscall_count: usize,
    pub syscall_names_sha256: String,
    pub profile_fingerprint: String,
}

/// Canonical Docker/OCI-compatible seccomp JSON profile generated from `KernelAbiContract`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeccompProfile {
    #[serde(rename = "defaultAction")]
    pub default_action: String,
    #[serde(rename = "defaultErrnoRet", default, skip_serializing_if = "Option::is_none")]
    pub default_errno_ret: Option<u32>,
    pub architectures: Vec<String>,
    #[serde(rename = "archMap")]
    pub arch_map: Vec<SeccompArchMap>,
    pub syscalls: Vec<SeccompSyscallRule>,
    pub comment: String,
    #[serde(rename = "x-contracts-metadata")]
    pub contracts_metadata: SeccompContractsMetadata,
}

/// Outcome of an individual live Linux kernel probe.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProbeStatus {
    Passed,
    Failed,
    UnavailableInSandbox,
}

/// Result of a single live syscall / async-ring probe.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProbeResult {
    pub probe: SyscallProbeKind,
    pub syscall_name: String,
    pub status: ProbeStatus,
    pub observed_errnos: Vec<String>,
    pub subchecks: Vec<String>,
    pub detail: String,
}

/// Result of a static/ABI conformance check against the running host kernel.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbiCheckResult {
    pub check: String,
    pub passed: bool,
    pub detail: String,
}

/// Best-effort local-only host/AMI metadata collected without network I/O.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostKernelMetadata {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub os_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub os_version_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dmi_product_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dmi_bios_vendor: Option<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub extra: BTreeMap<String, String>,
}

/// Sealed, SHA-256-fingerprinted host/AWS kernel conformance receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelConformanceReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub contract_sha256: String,
    pub kernel_release: String,
    pub kernel_version: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_build_id: Option<String>,
    pub arch: String,
    pub kernel_identity_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub host_metadata: Option<HostKernelMetadata>,
    pub allow_sandbox_skip: bool,
    pub probes: Vec<ProbeResult>,
    pub abi_checks: Vec<AbiCheckResult>,
    pub passed: bool,
    pub fingerprint: String,
}

/// Caller-side evidence record for a single async-ring I/O submission site.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AsyncSubmissionSiteEvidence {
    pub ring_kind: AsyncRingKind,
    pub source_file: String,
    pub symbol: String,
    pub buffer_pinned_until_completion: bool,
    pub buffer_unaliased_in_flight: bool,
    #[serde(default)]
    pub uses_o_direct: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub o_direct_alignment_bytes: Option<u64>,
    pub handled_errnos: Vec<String>,
    pub handles_cq_overflow: bool,
    pub handles_deterministic_cancel_cqe: bool,
}

/// Collection of caller-side async buffer lifetime evidence sites for static auditing.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AsyncBufferLifetimeEvidence {
    pub schema_version: u32,
    pub sites: Vec<AsyncSubmissionSiteEvidence>,
}

/// Result of auditing caller-side async buffer lifetime invariants against `kernel-abi.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AsyncBufferLifetimeAuditReport {
    pub schema_version: u32,
    pub kind: String,
    pub contract_sha256: String,
    pub checked_rings: Vec<AsyncRingKind>,
    pub checked_site_count: usize,
    pub boundary_checked: bool,
    pub sidecar_files_checked: usize,
    pub violations: Vec<crate::error::PolicyViolation>,
    pub passed: bool,
    pub fingerprint: String,
}
