//! Fail-closed parser and validator for `contracts/kernel-abi.toml` (`#595`).

use contracts_schema::{canonical_json_sha256, is_normalized_relpath, read_regular_to_string};
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::OnceLock;

use crate::error::{BoundaryError, PolicyViolation};
use crate::kernel_abi::model::{
    AsyncRingKind, KernelAbiContract, KernelAbiValidationSummary, ALLOWED_SECCOMP_DEFAULT_ACTIONS,
    KERNEL_ABI_CONTRACT_KIND, KERNEL_ABI_SCHEMA_VERSION, SUPPORTED_TARGET_ARCHES,
    SUPPORTED_TARGET_OS,
};
use crate::kernel_abi::syscalls_table::{canonical_syscall_nr, is_known_linux_errno};

const MAX_VALID_LINUX_SYSCALL_NR: u32 = 1023;

fn syscall_name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[a-z][a-z0-9_]*$").expect("valid syscall regex"))
}

fn opcode_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Z][A-Z0-9_]*$").expect("valid opcode regex"))
}

/// Compute the deterministic canonical JSON SHA-256 digest of a `KernelAbiContract`.
pub fn kernel_abi_contract_digest(contract: &KernelAbiContract) -> Result<String, BoundaryError> {
    Ok(canonical_json_sha256(contract)?)
}

/// Parse a `kernel-abi.toml` string with `#[serde(deny_unknown_fields)]`.
pub fn parse_kernel_abi_contract_toml(input: &str) -> Result<KernelAbiContract, BoundaryError> {
    Ok(toml::from_str(input)?)
}

/// Load a `kernel-abi.toml` file (refusing symlinks) and validate it fail-closed.
pub fn load_kernel_abi_contract(
    path: &Path,
) -> Result<(KernelAbiContract, KernelAbiValidationSummary), BoundaryError> {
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
    let contract = parse_kernel_abi_contract_toml(&text)?;
    let summary = validate_kernel_abi_contract(&contract)?;
    Ok((contract, summary))
}

/// Validate all schema, uniqueness, ABI number, precondition/postcondition,
/// errno, and async-ring invariants fail-closed.
pub fn validate_kernel_abi_contract(
    contract: &KernelAbiContract,
) -> Result<KernelAbiValidationSummary, BoundaryError> {
    let mut violations: Vec<PolicyViolation> = Vec::new();

    if contract.schema_version != KERNEL_ABI_SCHEMA_VERSION {
        violations.push(PolicyViolation::new(
            "invalid_schema_version",
            format!(
                "kernel-abi contract schema_version must be {KERNEL_ABI_SCHEMA_VERSION}, got {}",
                contract.schema_version
            ),
        ));
    }

    if contract.kind != KERNEL_ABI_CONTRACT_KIND {
        violations.push(PolicyViolation::new(
            "invalid_contract_kind",
            format!(
                "kernel-abi contract kind must be `{KERNEL_ABI_CONTRACT_KIND}`, got {:?}",
                contract.kind
            ),
        ));
    }

    if !SUPPORTED_TARGET_OS.contains(&contract.target_os.as_str()) {
        violations.push(PolicyViolation::new(
            "unsupported_target_os",
            format!(
                "unsupported target_os {:?}; allowed: {:?}",
                contract.target_os, SUPPORTED_TARGET_OS
            ),
        ));
    }

    if !SUPPORTED_TARGET_ARCHES.contains(&contract.target_arch.as_str()) {
        violations.push(PolicyViolation::new(
            "unsupported_target_arch",
            format!(
                "unsupported target_arch {:?}; allowed: {:?}",
                contract.target_arch, SUPPORTED_TARGET_ARCHES
            ),
        ));
    }

    let mut all_arches: BTreeSet<String> = BTreeSet::new();
    if SUPPORTED_TARGET_ARCHES.contains(&contract.target_arch.as_str()) {
        all_arches.insert(contract.target_arch.clone());
    }
    let mut seen_supported_arches: BTreeSet<String> = BTreeSet::new();
    for arch in &contract.supported_arches {
        if !SUPPORTED_TARGET_ARCHES.contains(&arch.as_str()) {
            violations.push(PolicyViolation::new(
                "unsupported_target_arch",
                format!(
                    "unsupported architecture {arch:?} in supported_arches; allowed: {:?}",
                    SUPPORTED_TARGET_ARCHES
                ),
            ));
        } else if !seen_supported_arches.insert(arch.clone()) {
            violations.push(PolicyViolation::new(
                "duplicate_supported_arch",
                format!("duplicate architecture {arch:?} in supported_arches"),
            ));
        } else {
            all_arches.insert(arch.clone());
        }
    }

    if let Some(ref action) = contract.seccomp_default_action {
        if !ALLOWED_SECCOMP_DEFAULT_ACTIONS.contains(&action.as_str()) {
            violations.push(PolicyViolation::new(
                "invalid_seccomp_default_action",
                format!(
                    "seccomp_default_action must be fail-closed ({:?}), got {:?}",
                    ALLOWED_SECCOMP_DEFAULT_ACTIONS, action
                ),
            ));
        }
    }

    if contract.syscalls.is_empty() {
        violations.push(PolicyViolation::new(
            "empty_syscalls",
            "kernel-abi contract must declare at least one [[syscalls]] entry",
        ));
    }

    let mut seen_names: BTreeSet<String> = BTreeSet::new();
    let mut seen_x86_nrs: BTreeMap<u32, String> = BTreeMap::new();
    let mut seen_arm_nrs: BTreeMap<u32, String> = BTreeMap::new();
    let mut probe_count: usize = 0;

    for (idx, sc) in contract.syscalls.iter().enumerate() {
        let label = if sc.name.trim().is_empty() {
            format!("syscalls[{idx}]")
        } else {
            sc.name.clone()
        };

        if !syscall_name_re().is_match(&sc.name) {
            violations.push(
                PolicyViolation::new(
                    "invalid_syscall_name",
                    format!(
                        "syscall name {:?} must match ^[a-z][a-z0-9_]*$",
                        sc.name
                    ),
                )
                .with_target(&label),
            );
        } else if !seen_names.insert(sc.name.clone()) {
            violations.push(
                PolicyViolation::new(
                    "duplicate_syscall_name",
                    format!("duplicate syscall declaration `{}`", sc.name),
                )
                .with_target(&label),
            );
        }

        // Validate architecture-specific syscall numbers.
        if contract.target_arch == "x86_64" && sc.nr_x86_64.is_none() {
            violations.push(
                PolicyViolation::new(
                    "missing_syscall_number",
                    format!(
                        "syscall `{}` must specify `nr_x86_64` for target_arch `x86_64`",
                        sc.name
                    ),
                )
                .with_target(&label),
            );
        }
        if contract.target_arch == "aarch64" && sc.nr_aarch64.is_none() {
            violations.push(
                PolicyViolation::new(
                    "missing_syscall_number",
                    format!(
                        "syscall `{}` must specify `nr_aarch64` for target_arch `aarch64`",
                        sc.name
                    ),
                )
                .with_target(&label),
            );
        }

        if let Some(nr) = sc.nr_x86_64 {
            if nr > MAX_VALID_LINUX_SYSCALL_NR {
                violations.push(
                    PolicyViolation::new(
                        "invalid_syscall_number",
                        format!(
                            "syscall `{}` has out-of-range nr_x86_64={nr} (max {MAX_VALID_LINUX_SYSCALL_NR})",
                            sc.name
                        ),
                    )
                    .with_target(&label),
                );
            }
            if let Some(prev) = seen_x86_nrs.insert(nr, sc.name.clone()) {
                violations.push(
                    PolicyViolation::new(
                        "duplicate_syscall_number",
                        format!(
                            "duplicate nr_x86_64={nr} shared by `{prev}` and `{}`",
                            sc.name
                        ),
                    )
                    .with_target(&label),
                );
            }
            if let Some(expected_opt) = canonical_syscall_nr(&sc.name, "x86_64") {
                match expected_opt {
                    Some(expected) if expected != nr => {
                        violations.push(
                            PolicyViolation::new(
                                "syscall_abi_number_mismatch",
                                format!(
                                    "syscall `{}` declares nr_x86_64={nr}, but Linux x86_64 ABI defines __NR_{}={expected}",
                                    sc.name, sc.name
                                ),
                            )
                            .with_target(&label),
                        );
                    }
                    None => {
                        violations.push(
                            PolicyViolation::new(
                                "syscall_unavailable_on_arch",
                                format!(
                                    "syscall `{}` declares nr_x86_64={nr}, but `{}` does not exist on Linux x86_64",
                                    sc.name, sc.name
                                ),
                            )
                            .with_target(&label),
                        );
                    }
                    _ => {}
                }
            }
        }

        if let Some(nr) = sc.nr_aarch64 {
            if nr > MAX_VALID_LINUX_SYSCALL_NR {
                violations.push(
                    PolicyViolation::new(
                        "invalid_syscall_number",
                        format!(
                            "syscall `{}` has out-of-range nr_aarch64={nr} (max {MAX_VALID_LINUX_SYSCALL_NR})",
                            sc.name
                        ),
                    )
                    .with_target(&label),
                );
            }
            if let Some(prev) = seen_arm_nrs.insert(nr, sc.name.clone()) {
                violations.push(
                    PolicyViolation::new(
                        "duplicate_syscall_number",
                        format!(
                            "duplicate nr_aarch64={nr} shared by `{prev}` and `{}`",
                            sc.name
                        ),
                    )
                    .with_target(&label),
                );
            }
            if let Some(expected_opt) = canonical_syscall_nr(&sc.name, "aarch64") {
                match expected_opt {
                    Some(expected) if expected != nr => {
                        violations.push(
                            PolicyViolation::new(
                                "syscall_abi_number_mismatch",
                                format!(
                                    "syscall `{}` declares nr_aarch64={nr}, but Linux aarch64 ABI defines __NR_{}={expected}",
                                    sc.name, sc.name
                                ),
                            )
                            .with_target(&label),
                        );
                    }
                    None => {
                        violations.push(
                            PolicyViolation::new(
                                "syscall_unavailable_on_arch",
                                format!(
                                    "syscall `{}` declares nr_aarch64={nr}, but `{}` does not exist on Linux aarch64",
                                    sc.name, sc.name
                                ),
                            )
                            .with_target(&label),
                        );
                    }
                    _ => {}
                }
            }
        }

        if sc.preconditions.is_empty()
            || sc.preconditions.iter().any(|p| p.trim().is_empty())
        {
            violations.push(
                PolicyViolation::new(
                    "empty_preconditions",
                    format!(
                        "syscall `{}` must declare at least one non-empty precondition",
                        sc.name
                    ),
                )
                .with_target(&label),
            );
        }

        if sc.postconditions.is_empty()
            || sc.postconditions.iter().any(|p| p.trim().is_empty())
        {
            violations.push(
                PolicyViolation::new(
                    "empty_postconditions",
                    format!(
                        "syscall `{}` must declare at least one non-empty postcondition",
                        sc.name
                    ),
                )
                .with_target(&label),
            );
        }

        let mut seen_errnos: BTreeSet<&str> = BTreeSet::new();
        for errno in &sc.allowed_errnos {
            if !is_known_linux_errno(errno) {
                violations.push(
                    PolicyViolation::new(
                        "unknown_errno",
                        format!(
                            "syscall `{}` declares unrecognized Linux errno `{errno}`",
                            sc.name
                        ),
                    )
                    .with_target(&label),
                );
            } else if !seen_errnos.insert(errno.as_str()) {
                violations.push(
                    PolicyViolation::new(
                        "duplicate_errno",
                        format!(
                            "syscall `{}` declares duplicate errno `{errno}`",
                            sc.name
                        ),
                    )
                    .with_target(&label),
                );
            }
        }

        for src in &sc.source_refs {
            if !is_normalized_relpath(src) {
                violations.push(
                    PolicyViolation::new(
                        "invalid_source_ref",
                        format!(
                            "syscall `{}` source_ref `{src}` must be a normalized repo-relative path",
                            sc.name
                        ),
                    )
                    .with_target(&label),
                );
            }
        }

        if sc.probe.is_some() {
            probe_count += 1;
        }
    }

    // Validate [[async_rings]] invariants fail-closed.
    let mut seen_rings: BTreeSet<AsyncRingKind> = BTreeSet::new();
    for ring in &contract.async_rings {
        let ring_id = format!("async_ring:{}", ring.kind.as_str());
        if !seen_rings.insert(ring.kind) {
            violations.push(
                PolicyViolation::new(
                    "duplicate_async_ring",
                    format!("duplicate [[async_rings]] entry for `{}`", ring.kind.as_str()),
                )
                .with_boundary(&ring_id),
            );
        }

        if ring.opcodes.is_empty() {
            violations.push(
                PolicyViolation::new(
                    "empty_ring_opcodes",
                    format!(
                        "async ring `{}` must declare at least one opcode",
                        ring.kind.as_str()
                    ),
                )
                .with_boundary(&ring_id),
            );
        } else {
            let mut seen_ops: BTreeSet<&str> = BTreeSet::new();
            let prefix = ring.kind.opcode_prefix();
            for op in &ring.opcodes {
                if !opcode_re().is_match(op) || !op.starts_with(prefix) {
                    violations.push(
                        PolicyViolation::new(
                            "invalid_ring_opcode",
                            format!(
                                "async ring `{}` opcode `{op}` must start with `{prefix}` and match ^[A-Z][A-Z0-9_]*$",
                                ring.kind.as_str()
                            ),
                        )
                        .with_boundary(&ring_id),
                    );
                } else if !seen_ops.insert(op.as_str()) {
                    violations.push(
                        PolicyViolation::new(
                            "duplicate_ring_opcode",
                            format!(
                                "async ring `{}` declares duplicate opcode `{op}`",
                                ring.kind.as_str()
                            ),
                        )
                        .with_boundary(&ring_id),
                    );
                }
            }
        }

        if !ring.requires_buffer_pinned_until_completion {
            violations.push(
                PolicyViolation::new(
                    "unsafe_unpinned_async_buffer",
                    format!(
                        "async ring `{}` must set `requires_buffer_pinned_until_completion = true` to prevent in-flight UAF/aliasing",
                        ring.kind.as_str()
                    ),
                )
                .with_boundary(&ring_id),
            );
        }

        if let Some(align) = ring.requires_o_direct_alignment {
            if align < 512 || !align.is_power_of_two() {
                violations.push(
                    PolicyViolation::new(
                        "invalid_o_direct_alignment",
                        format!(
                            "async ring `{}` requires_o_direct_alignment={align} must be a power of two >= 512",
                            ring.kind.as_str()
                        ),
                    )
                    .with_boundary(&ring_id),
                );
            }
        }

        if !ring.cq_overflow_no_silent_drop {
            violations.push(
                PolicyViolation::new(
                    "unsafe_cq_overflow_policy",
                    format!(
                        "async ring `{}` must set `cq_overflow_no_silent_drop = true`",
                        ring.kind.as_str()
                    ),
                )
                .with_boundary(&ring_id),
            );
        }

        if !ring.cancel_posts_deterministic_cqe {
            violations.push(
                PolicyViolation::new(
                    "unsafe_cancel_cqe_policy",
                    format!(
                        "async ring `{}` must set `cancel_posts_deterministic_cqe = true`",
                        ring.kind.as_str()
                    ),
                )
                .with_boundary(&ring_id),
            );
        }

        if ring.allowed_completion_errnos.is_empty() {
            violations.push(
                PolicyViolation::new(
                    "empty_completion_errnos",
                    format!(
                        "async ring `{}` must declare non-empty `allowed_completion_errnos`",
                        ring.kind.as_str()
                    ),
                )
                .with_boundary(&ring_id),
            );
        } else {
            let mut seen_ring_errnos: BTreeSet<&str> = BTreeSet::new();
            for errno in &ring.allowed_completion_errnos {
                if !is_known_linux_errno(errno) {
                    violations.push(
                        PolicyViolation::new(
                            "unknown_completion_errno",
                            format!(
                                "async ring `{}` declares unrecognized errno `{errno}`",
                                ring.kind.as_str()
                            ),
                        )
                        .with_boundary(&ring_id),
                    );
                } else if !seen_ring_errnos.insert(errno.as_str()) {
                    violations.push(
                        PolicyViolation::new(
                            "duplicate_completion_errno",
                            format!(
                                "async ring `{}` declares duplicate errno `{errno}`",
                                ring.kind.as_str()
                            ),
                        )
                        .with_boundary(&ring_id),
                    );
                }
            }
            if ring.cancel_posts_deterministic_cqe
                && !ring.allowed_completion_errnos.iter().any(|e| e == "ECANCELED")
            {
                violations.push(
                    PolicyViolation::new(
                        "missing_ecanceled_completion_errno",
                        format!(
                            "async ring `{}` enables `cancel_posts_deterministic_cqe` and must include `ECANCELED` in `allowed_completion_errnos`",
                            ring.kind.as_str()
                        ),
                    )
                    .with_boundary(&ring_id),
                );
            }
        }

        // Verify required syscalls for this async ring are declared in [[syscalls]].
        for req_sc in ring.kind.minimum_required_syscalls() {
            if !seen_names.contains(*req_sc) {
                violations.push(
                    PolicyViolation::new(
                        "missing_async_ring_syscall",
                        format!(
                            "async ring `{}` requires syscall `{req_sc}` to be declared in [[syscalls]]",
                            ring.kind.as_str()
                        ),
                    )
                    .with_boundary(&ring_id),
                );
            }
        }
        for req_sc in &ring.required_syscalls {
            if !seen_names.contains(req_sc.as_str()) {
                violations.push(
                    PolicyViolation::new(
                        "missing_async_ring_syscall",
                        format!(
                            "async ring `{}` lists required_syscall `{req_sc}` which is not declared in [[syscalls]]",
                            ring.kind.as_str()
                        ),
                    )
                    .with_boundary(&ring_id),
                );
            }
        }

        for src in &ring.source_refs {
            if !is_normalized_relpath(src) {
                violations.push(
                    PolicyViolation::new(
                        "invalid_source_ref",
                        format!(
                            "async ring `{}` source_ref `{src}` must be a normalized repo-relative path",
                            ring.kind.as_str()
                        ),
                    )
                    .with_boundary(&ring_id),
                );
            }
        }
    }

    if !violations.is_empty() {
        return Err(BoundaryError::policy_failed(violations));
    }

    let contract_sha256 = kernel_abi_contract_digest(contract)?;
    Ok(KernelAbiValidationSummary {
        status: "passed".to_string(),
        schema_version: contract.schema_version,
        kind: contract.kind.clone(),
        target_os: contract.target_os.clone(),
        target_arch: contract.target_arch.clone(),
        supported_arches: all_arches.into_iter().collect(),
        syscall_count: contract.syscalls.len(),
        async_ring_count: contract.async_rings.len(),
        probe_count,
        contract_sha256,
    })
}
