//! Verification-layer bridge for Linux Kernel ABI async-ring buffer lifetime
//! invariants (`#595`).
//!
//! Combines `contracts_boundaries::kernel_abi` static auditing with
//! `contracts-verify` `ProofStatus` classification:
//! - Passing async-ring caller invariants are classified as
//!   `ProofStatus::Conditional` (NEVER unconditional `ProofStatus::Proved`,
//!   because the host Linux kernel ring implementation is an external trust
//!   boundary discharged separately via live `contracts kernel-abi check`).
//! - Any violation of buffer pinning, non-aliasing, `O_DIRECT` alignment,
//!   completion errno handling, CQ overflow, cancel CQE reaping, or missing
//!   boundary coverage fails closed as `ProofStatus::Violated`.

use contracts_boundaries::kernel_abi::{
    audit_async_buffer_lifetime, AsyncBufferLifetimeAuditReport, AsyncBufferLifetimeEvidence,
    KernelAbiContract,
};
use contracts_boundaries::{BoundaryError, BoundaryRegistry};
use contracts_schema::ProofStatus;
use serde::{Deserialize, Serialize};
use std::path::Path;

/// Result of verifying caller-side async buffer lifetime obligations against a
/// `KernelAbiContract` and optional project boundary/sidecar evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelAbiAsyncVerificationResult {
    pub proof_status: ProofStatus,
    pub required_assumption: String,
    pub audit: AsyncBufferLifetimeAuditReport,
}

/// Verify caller-side async buffer lifetime invariants fail-closed and map the
/// audit outcome into a boundary-aware `ProofStatus` (`Conditional` on pass,
/// `Violated` on any violation; never unconditional `Proved`).
pub fn verify_async_ring_buffer_lifetimes(
    contract: &KernelAbiContract,
    boundary_registry: Option<&BoundaryRegistry>,
    evidence: Option<&AsyncBufferLifetimeEvidence>,
    repo_root: Option<&Path>,
    check_paths: bool,
) -> Result<KernelAbiAsyncVerificationResult, BoundaryError> {
    let audit = audit_async_buffer_lifetime(
        contract,
        boundary_registry,
        evidence,
        repo_root,
        check_paths,
    )?;
    let proof_status = if audit.passed {
        ProofStatus::Conditional
    } else {
        ProofStatus::Violated
    };
    Ok(KernelAbiAsyncVerificationResult {
        proof_status,
        required_assumption: format!(
            "host_linux_kernel_abi_conformance(contract_sha256={})",
            audit.contract_sha256
        ),
        audit,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use contracts_boundaries::kernel_abi::{
        parse_kernel_abi_contract_toml, AsyncRingKind, AsyncSubmissionSiteEvidence,
    };

    const MINIMAL_CONTRACT: &str = r#"
schema_version = 1
kind = "kernel-abi-contract"
target_os = "linux"
target_arch = "x86_64"

[[syscalls]]
name = "io_uring_setup"
nr_x86_64 = 425
preconditions = ["entries > 0"]
postconditions = ["returns io_uring fd"]
allowed_errnos = ["EINVAL", "ENOMEM", "ENOSYS", "EPERM"]

[[syscalls]]
name = "io_uring_enter"
nr_x86_64 = 426
preconditions = ["submitted SQE buffers pinned until CQE reap"]
postconditions = ["submits and/or reaps completions"]
allowed_errnos = ["EAGAIN", "EINTR", "EINVAL"]

[[async_rings]]
kind = "io_uring"
opcodes = ["IORING_OP_READ", "IORING_OP_ASYNC_CANCEL"]
requires_buffer_pinned_until_completion = true
requires_o_direct_alignment = 512
allowed_completion_errnos = ["EAGAIN", "EINTR", "ECANCELED", "EIO"]
cq_overflow_no_silent_drop = true
cancel_posts_deterministic_cqe = true
"#;

    #[test]
    fn verify_async_ring_classifies_conditional_on_pass_and_violated_on_failure() {
        let contract = parse_kernel_abi_contract_toml(MINIMAL_CONTRACT).unwrap();
        let ok_ev = AsyncBufferLifetimeEvidence {
            schema_version: 1,
            sites: vec![AsyncSubmissionSiteEvidence {
                ring_kind: AsyncRingKind::IoUring,
                source_file: "src/ring.cc".to_string(),
                symbol: "submit".to_string(),
                buffer_pinned_until_completion: true,
                buffer_unaliased_in_flight: true,
                uses_o_direct: true,
                o_direct_alignment_bytes: Some(512),
                handled_errnos: vec![
                    "EAGAIN".to_string(),
                    "EINTR".to_string(),
                    "ECANCELED".to_string(),
                ],
                handles_cq_overflow: true,
                handles_deterministic_cancel_cqe: true,
            }],
        };
        let res = verify_async_ring_buffer_lifetimes(&contract, None, Some(&ok_ev), None, false)
            .expect("verify ok");
        assert_eq!(res.proof_status, ProofStatus::Conditional);
        assert!(res.audit.passed);

        let mut bad_ev = ok_ev.clone();
        bad_ev.sites[0].buffer_pinned_until_completion = false;
        let bad_res =
            verify_async_ring_buffer_lifetimes(&contract, None, Some(&bad_ev), None, false)
                .expect("verify bad");
        assert_eq!(bad_res.proof_status, ProofStatus::Violated);
        assert!(!bad_res.audit.passed);
    }
}
