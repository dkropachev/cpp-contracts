//! Generic caller-side async buffer lifetime & alignment static auditor (`#595`).
//!
//! Verifies that every `[[async_rings]]` contract in `kernel-abi.toml`
//! (`requires_buffer_pinned_until_completion`, `requires_o_direct_alignment`,
//! `allowed_completion_errnos`, `cq_overflow_no_silent_drop`,
//! `cancel_posts_deterministic_cqe`) is matched against project boundary
//! registries, sidecar files, and/or caller submission-site evidence, failing
//! closed on any violation.

use contracts_schema::{
    canonical_json_sha256, open_regular_no_symlink, read_regular_to_string, strict_contained_path,
};
use serde::Serialize;
use std::collections::BTreeSet;
use std::path::Path;

use crate::error::{BoundaryError, PolicyViolation};
use crate::kernel_abi::model::{
    AsyncBufferLifetimeAuditReport, AsyncBufferLifetimeEvidence, AsyncRingKind, KernelAbiContract,
    BUFFER_LIFETIME_AUDIT_KIND, BUFFER_LIFETIME_AUDIT_SCHEMA_VERSION,
};
use crate::kernel_abi::syscalls_table::errno_is_allowed;
use crate::kernel_abi::validate::validate_kernel_abi_contract;
use crate::model::BoundaryRegistry;

/// Critical errnos every async ring caller must handle when allowed by the ring.
const CRITICAL_ASYNC_ERRNOS: &[&str] = &["EINTR", "EAGAIN"];

#[derive(Serialize)]
struct AuditFingerprintPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    contract_sha256: &'a str,
    checked_rings: &'a [AsyncRingKind],
    checked_site_count: usize,
    boundary_checked: bool,
    sidecar_files_checked: usize,
    violations: &'a [PolicyViolation],
    passed: bool,
}

fn compute_audit_fingerprint(
    report: &AsyncBufferLifetimeAuditReport,
) -> Result<String, BoundaryError> {
    let payload = AuditFingerprintPayload {
        schema_version: report.schema_version,
        kind: &report.kind,
        contract_sha256: &report.contract_sha256,
        checked_rings: &report.checked_rings,
        checked_site_count: report.checked_site_count,
        boundary_checked: report.boundary_checked,
        sidecar_files_checked: report.sidecar_files_checked,
        violations: &report.violations,
        passed: report.passed,
    };
    Ok(canonical_json_sha256(&payload)?)
}

/// Verify the SHA-256 fingerprint of an `AsyncBufferLifetimeAuditReport`.
pub fn verify_buffer_lifetime_audit_fingerprint(
    report: &AsyncBufferLifetimeAuditReport,
) -> bool {
    compute_audit_fingerprint(report)
        .map(|fp| fp == report.fingerprint)
        .unwrap_or(false)
}

/// Load structured caller-side async buffer lifetime evidence from JSON.
pub fn load_async_buffer_evidence(
    path: &Path,
) -> Result<AsyncBufferLifetimeEvidence, BoundaryError> {
    let text = read_regular_to_string(path)?;
    Ok(serde_json::from_str(&text)?)
}

/// Audit `contract.async_rings` fail-closed against:
/// - on-disk `source_refs` existence under `repo_root` (when `repo_root` is `Some` and `check_paths` is `true`),
/// - project `BoundaryRegistry` coverage (every async ring `source_ref` must be cataloged under an
///   `os_kernel_syscall` or `external_ffi_abi` boundary forbidding unconditional `"proved"` and with
///   `progress_policy.discharged_by_safety == false`),
/// - adjacent sidecar files (`<source_ref>.contracts.hpp` or `<source_ref>.contracts.rs`, when present),
///   rejecting violated status or contradictory buffer-lifetime clauses,
/// - structured caller-side `AsyncBufferLifetimeEvidence` (verifying buffer pinning, non-aliasing,
///   `O_DIRECT` alignment, completion error handling, CQ overflow handling, and deterministic cancel CQE).
pub fn audit_async_buffer_lifetime(
    contract: &KernelAbiContract,
    boundary_registry: Option<&BoundaryRegistry>,
    evidence: Option<&AsyncBufferLifetimeEvidence>,
    repo_root: Option<&Path>,
    check_paths: bool,
) -> Result<AsyncBufferLifetimeAuditReport, BoundaryError> {
    let summary = validate_kernel_abi_contract(contract)?;
    let mut violations: Vec<PolicyViolation> = Vec::new();
    let mut checked_rings: Vec<AsyncRingKind> = Vec::new();
    let mut checked_site_count: usize = 0;
    let mut sidecar_files_checked: usize = 0;

    for ring in &contract.async_rings {
        checked_rings.push(ring.kind);
        let ring_id = format!("async_ring:{}", ring.kind.as_str());

        // 1. Verify on-disk source_refs and sidecar hygiene if repo_root provided.
        if let Some(root) = repo_root {
            for src in &ring.source_refs {
                if check_paths {
                    match strict_contained_path(root, src) {
                        Ok(full) => {
                            if let Err(err) = open_regular_no_symlink(&full) {
                                violations.push(
                                    PolicyViolation::new(
                                        "missing_async_ring_source",
                                        format!(
                                            "async ring `{}` source_ref `{src}` missing or invalid: {err}",
                                            ring.kind.as_str()
                                        ),
                                    )
                                    .with_boundary(&ring_id)
                                    .with_target(src),
                                );
                            }
                        }
                        Err(err) => {
                            violations.push(
                                PolicyViolation::new(
                                    "invalid_async_ring_source",
                                    format!(
                                        "async ring `{}` source_ref `{src}` failed containment check: {err}",
                                        ring.kind.as_str()
                                    ),
                                )
                                .with_boundary(&ring_id)
                                .with_target(src),
                            );
                        }
                    }
                }

                // Check adjacent sidecar files if present under repo_root.
                for suffix in [".contracts.hpp", ".contracts.rs"] {
                    let sidecar_rel = format!("{src}{suffix}");
                    if let Ok(sidecar_path) = strict_contained_path(root, &sidecar_rel) {
                        if sidecar_path.is_file() {
                            match read_regular_to_string(&sidecar_path) {
                                Ok(content) => {
                                    sidecar_files_checked += 1;
                                    audit_sidecar_text(
                                        &ring_id,
                                        &sidecar_rel,
                                        &content,
                                        &mut violations,
                                    );
                                }
                                Err(err) => {
                                    violations.push(
                                        PolicyViolation::new(
                                            "unreadable_async_ring_sidecar",
                                            format!(
                                                "failed to read sidecar `{sidecar_rel}` safely: {err}"
                                            ),
                                        )
                                        .with_boundary(&ring_id)
                                        .with_target(&sidecar_rel),
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2. Verify boundary registry covers every async ring source_ref with fail-closed policy.
        if let Some(reg) = boundary_registry {
            for src in &ring.source_refs {
                let matching_entries: Vec<_> = reg
                    .entries
                    .iter()
                    .filter(|entry| entry.sources.iter().any(|s| s.path == *src))
                    .collect();
                if matching_entries.is_empty() {
                    violations.push(
                        PolicyViolation::new(
                            "uncovered_async_ring_boundary",
                            format!(
                                "async ring `{}` source `{src}` is not covered by any entry in boundaries.toml",
                                ring.kind.as_str()
                            ),
                        )
                        .with_boundary(&ring_id)
                        .with_target(src),
                    );
                    continue;
                }
                let has_kernel_or_ffi_assumption = matching_entries.iter().any(|entry| {
                    entry.required_assumptions.iter().any(|a| {
                        a.category == "os_kernel_syscall" || a.category == "external_ffi_abi"
                    })
                });
                if !has_kernel_or_ffi_assumption {
                    violations.push(
                        PolicyViolation::new(
                            "missing_kernel_boundary_assumption",
                            format!(
                                "boundary entries covering `{src}` must declare an `os_kernel_syscall` or `external_ffi_abi` assumption"
                            ),
                        )
                        .with_boundary(&ring_id)
                        .with_target(src),
                    );
                }
                for entry in &matching_entries {
                    if !entry.forbidden_verdicts.iter().any(|v| v == "proved")
                        || entry.allowed_verdicts.iter().any(|v| v == "proved")
                    {
                        violations.push(
                            PolicyViolation::new(
                                "async_ring_boundary_allows_proved",
                                format!(
                                    "boundary `{}` covering `{src}` must forbid unconditional `proved` verdicts",
                                    entry.id
                                ),
                            )
                            .with_boundary(&entry.id)
                            .with_target(src),
                        );
                    }
                    if entry.progress_policy.discharged_by_safety {
                        violations.push(
                            PolicyViolation::new(
                                "async_ring_safety_discharges_progress",
                                format!(
                                    "boundary `{}` covering `{src}` must keep `progress_policy.discharged_by_safety = false`",
                                    entry.id
                                ),
                            )
                            .with_boundary(&entry.id)
                            .with_target(src),
                        );
                    }
                }
            }
        }

        // 3. Audit caller-side submission site evidence when provided.
        if let Some(ev) = evidence {
            if ev.schema_version != BUFFER_LIFETIME_AUDIT_SCHEMA_VERSION {
                violations.push(
                    PolicyViolation::new(
                        "invalid_evidence_schema_version",
                        format!(
                            "async buffer lifetime evidence schema_version must be {BUFFER_LIFETIME_AUDIT_SCHEMA_VERSION}, got {}",
                            ev.schema_version
                        ),
                    )
                    .with_boundary(&ring_id),
                );
            }

            let ring_sites: Vec<_> = ev
                .sites
                .iter()
                .filter(|s| s.ring_kind == ring.kind)
                .collect();

            if ring_sites.is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "missing_async_ring_evidence",
                        format!(
                            "no caller-side submission site evidence provided for declared async ring `{}`",
                            ring.kind.as_str()
                        ),
                    )
                    .with_boundary(&ring_id),
                );
            }

            for site in ring_sites {
                checked_site_count += 1;
                let site_target = format!("{}::{}", site.source_file, site.symbol);

                if ring.requires_buffer_pinned_until_completion
                    && !site.buffer_pinned_until_completion
                {
                    violations.push(
                        PolicyViolation::new(
                            "async_buffer_not_pinned_until_completion",
                            format!(
                                "caller `{site_target}` does not prove buffer stays pinned until `{}` completion/reap",
                                ring.kind.as_str()
                            ),
                        )
                        .with_boundary(&ring_id)
                        .with_target(&site_target),
                    );
                }

                if ring.requires_buffer_pinned_until_completion && !site.buffer_unaliased_in_flight
                {
                    violations.push(
                        PolicyViolation::new(
                            "async_buffer_aliased_in_flight",
                            format!(
                                "caller `{site_target}` allows in-flight buffer aliasing during `{}` I/O",
                                ring.kind.as_str()
                            ),
                        )
                        .with_boundary(&ring_id)
                        .with_target(&site_target),
                    );
                }

                if let Some(req_align) = ring.requires_o_direct_alignment {
                    if site.uses_o_direct {
                        match site.o_direct_alignment_bytes {
                            Some(actual) if actual >= req_align && actual.is_multiple_of(req_align) => {}
                            Some(actual) => {
                                violations.push(
                                    PolicyViolation::new(
                                        "o_direct_alignment_violation",
                                        format!(
                                            "caller `{site_target}` O_DIRECT alignment={actual} violates required alignment={req_align} for `{}`",
                                            ring.kind.as_str()
                                        ),
                                    )
                                    .with_boundary(&ring_id)
                                    .with_target(&site_target),
                                );
                            }
                            None => {
                                violations.push(
                                    PolicyViolation::new(
                                        "o_direct_alignment_missing",
                                        format!(
                                            "caller `{site_target}` uses O_DIRECT without proving required alignment={req_align} for `{}`",
                                            ring.kind.as_str()
                                        ),
                                    )
                                    .with_boundary(&ring_id)
                                    .with_target(&site_target),
                                );
                            }
                        }
                    }
                }

                if ring.cq_overflow_no_silent_drop && !site.handles_cq_overflow {
                    violations.push(
                        PolicyViolation::new(
                            "cq_overflow_unhandled",
                            format!(
                                "caller `{site_target}` does not handle CQ overflow without silent drops for `{}`",
                                ring.kind.as_str()
                            ),
                        )
                        .with_boundary(&ring_id)
                        .with_target(&site_target),
                    );
                }

                if ring.cancel_posts_deterministic_cqe && !site.handles_deterministic_cancel_cqe {
                    violations.push(
                        PolicyViolation::new(
                            "cancel_cqe_unhandled",
                            format!(
                                "caller `{site_target}` does not reap deterministic cancel CQE (`ECANCELED`) before releasing buffer for `{}`",
                                ring.kind.as_str()
                            ),
                        )
                        .with_boundary(&ring_id)
                        .with_target(&site_target),
                    );
                }

                // Every critical errno declared by the ring must be handled by the caller.
                let mut required_errnos: BTreeSet<&str> = BTreeSet::new();
                for crit in CRITICAL_ASYNC_ERRNOS {
                    if errno_is_allowed(crit, &ring.allowed_completion_errnos) {
                        required_errnos.insert(crit);
                    }
                }
                if ring.cancel_posts_deterministic_cqe {
                    required_errnos.insert("ECANCELED");
                }
                for req in required_errnos {
                    if !errno_is_allowed(req, &site.handled_errnos) {
                        violations.push(
                            PolicyViolation::new(
                                "unhandled_completion_errno",
                                format!(
                                    "caller `{site_target}` does not handle required completion errno `{req}` for `{}`",
                                    ring.kind.as_str()
                                ),
                            )
                            .with_boundary(&ring_id)
                            .with_target(&site_target),
                        );
                    }
                }

                // Every errno handled by the caller must be declared in the ring contract.
                for handled in &site.handled_errnos {
                    if !errno_is_allowed(handled, &ring.allowed_completion_errnos) {
                        violations.push(
                            PolicyViolation::new(
                                "undeclared_completion_errno",
                                format!(
                                    "caller `{site_target}` expects errno `{handled}` which is not declared in `{}` allowed_completion_errnos",
                                    ring.kind.as_str()
                                ),
                            )
                            .with_boundary(&ring_id)
                            .with_target(&site_target),
                        );
                    }
                }
            }
        }
    }

    let passed = violations.is_empty();
    let mut report = AsyncBufferLifetimeAuditReport {
        schema_version: BUFFER_LIFETIME_AUDIT_SCHEMA_VERSION,
        kind: BUFFER_LIFETIME_AUDIT_KIND.to_string(),
        contract_sha256: summary.contract_sha256,
        checked_rings,
        checked_site_count,
        boundary_checked: boundary_registry.is_some(),
        sidecar_files_checked,
        violations,
        passed,
        fingerprint: String::new(),
    };
    report.fingerprint = compute_audit_fingerprint(&report)?;
    Ok(report)
}

fn audit_sidecar_text(
    ring_id: &str,
    sidecar_rel: &str,
    content: &str,
    violations: &mut Vec<PolicyViolation>,
) {
    for (idx, line) in content.lines().enumerate() {
        let trimmed = line.trim();
        let lower = trimmed.to_ascii_lowercase();
        if lower.contains("//@ status violated") {
            violations.push(
                PolicyViolation::new(
                    "violated_sidecar_contract",
                    format!(
                        "sidecar `{sidecar_rel}:{}` contains `//@ status violated` on an async-ring source file",
                        idx + 1
                    ),
                )
                .with_boundary(ring_id)
                .with_target(sidecar_rel),
            );
        }
        if lower.contains("buffer_pinned_until_completion") && lower.contains("false") {
            violations.push(
                PolicyViolation::new(
                    "sidecar_disables_buffer_pinning",
                    format!(
                        "sidecar `{sidecar_rel}:{}` explicitly disables `buffer_pinned_until_completion`",
                        idx + 1
                    ),
                )
                .with_boundary(ring_id)
                .with_target(sidecar_rel),
            );
        }
    }
}
