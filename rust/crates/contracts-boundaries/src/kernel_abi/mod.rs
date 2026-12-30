//! Formal Linux syscall & `io_uring`/AIO ABI contract, Docker/OCI `seccomp`
//! allowlist exporter, standalone live host/AWS kernel conformance checker,
//! and caller-side async buffer lifetime auditor (`#595`).

pub mod buffer_lifetime;
pub mod conformance;
pub mod model;
pub mod seccomp;
pub mod slice;
pub mod syscalls_table;
pub mod validate;

pub use buffer_lifetime::{
    audit_async_buffer_lifetime, load_async_buffer_evidence,
    verify_buffer_lifetime_audit_fingerprint,
};
pub use conformance::{
    collect_kernel_identity, parse_elf_gnu_build_id, run_conformance_check,
    verify_conformance_receipt_fingerprint, ConformanceOptions, KernelIdentity,
};
pub use model::{
    AbiCheckResult, AsyncBufferLifetimeAuditReport, AsyncBufferLifetimeEvidence, AsyncRingKind,
    AsyncRingSpec, AsyncSubmissionSiteEvidence, HostKernelMetadata, KernelAbiContract,
    KernelAbiValidationSummary, KernelConformanceReceipt, ProbeResult, ProbeStatus,
    SeccompArchMap, SeccompContractsMetadata, SeccompProfile, SeccompSyscallRule,
    SyscallProbeKind, SyscallSpec, ALLOWED_SECCOMP_DEFAULT_ACTIONS, BUFFER_LIFETIME_AUDIT_KIND,
    BUFFER_LIFETIME_AUDIT_SCHEMA_VERSION, CONFORMANCE_RECEIPT_KIND,
    CONFORMANCE_RECEIPT_SCHEMA_VERSION, KERNEL_ABI_CONTRACT_KIND, KERNEL_ABI_SCHEMA_VERSION,
    SECCOMP_PROFILE_KIND, SECCOMP_PROFILE_SCHEMA_VERSION, SUPPORTED_TARGET_ARCHES,
    SUPPORTED_TARGET_OS,
};
pub use seccomp::{export_seccomp_profile, verify_seccomp_profile};
pub use slice::{
    validate_third_party_kernel_slice, verify_third_party_kernel_slice_fingerprint,
    ThirdPartyKernelSliceOptions, ThirdPartyKernelSliceReceipt, THIRD_PARTY_KERNEL_SLICE_KIND,
    THIRD_PARTY_KERNEL_SLICE_SCHEMA_VERSION,
};
pub use syscalls_table::{
    canonical_syscall_nr, errno_is_allowed, is_known_linux_errno, KNOWN_LINUX_ERRNOS,
    LINUX_SYSCALL_TABLE,
};
pub use validate::{
    kernel_abi_contract_digest, load_kernel_abi_contract, parse_kernel_abi_contract_toml,
    validate_kernel_abi_contract,
};
