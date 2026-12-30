use contracts_boundaries::kernel_abi::{
    audit_async_buffer_lifetime, export_seccomp_profile, load_kernel_abi_contract,
    parse_elf_gnu_build_id, parse_kernel_abi_contract_toml, run_conformance_check,
    validate_kernel_abi_contract, verify_buffer_lifetime_audit_fingerprint,
    verify_conformance_receipt_fingerprint, verify_seccomp_profile, AsyncBufferLifetimeEvidence,
    AsyncRingKind, AsyncSubmissionSiteEvidence, ConformanceOptions, ProbeStatus, SyscallProbeKind,
};
use contracts_boundaries::validate::parse_registry_toml;
use std::fs;
use tempfile::TempDir;

fn sample_valid_contract_toml() -> &'static str {
    r#"
schema_version = 1
kind = "kernel-abi-contract"
repository = "example/generic-async-engine"
target_os = "linux"
target_arch = "x86_64"
supported_arches = ["x86_64", "aarch64"]
seccomp_default_action = "SCMP_ACT_ERRNO"

[[syscalls]]
name = "read"
nr_x86_64 = 0
nr_aarch64 = 63
preconditions = ["fd is an open readable descriptor", "buf points to count writable bytes"]
postconditions = ["returns bytes read in [0, count] or -1 with errno in allowed_errnos"]
allowed_errnos = ["EAGAIN", "EBADF", "EFAULT", "EINTR", "EINVAL", "EIO"]

[[syscalls]]
name = "write"
nr_x86_64 = 1
nr_aarch64 = 64
preconditions = ["fd is an open writable descriptor", "buf points to count readable bytes"]
postconditions = ["returns bytes written in [0, count] or -1 with errno in allowed_errnos"]
allowed_errnos = ["EAGAIN", "EBADF", "EFAULT", "EINTR", "EINVAL", "EIO", "EPIPE"]

[[syscalls]]
name = "close"
nr_x86_64 = 3
nr_aarch64 = 57
preconditions = ["fd is an open descriptor owned by caller"]
postconditions = ["descriptor is released from process fd table"]
allowed_errnos = ["EBADF", "EINTR", "EIO"]

[[syscalls]]
name = "mmap"
nr_x86_64 = 9
nr_aarch64 = 222
preconditions = ["length > 0", "offset is page-aligned"]
postconditions = ["returns page-aligned mapping or MAP_FAILED"]
allowed_errnos = ["EACCES", "EAGAIN", "EBADF", "EINVAL", "ENFILE", "ENODEV", "ENOMEM", "EPERM"]
probe = "mmap_lifecycle"

[[syscalls]]
name = "mprotect"
nr_x86_64 = 10
nr_aarch64 = 226
preconditions = ["addr is page-aligned", "range is mapped"]
postconditions = ["updates page protections atomically"]
allowed_errnos = ["EACCES", "EINVAL", "ENOMEM"]

[[syscalls]]
name = "munmap"
nr_x86_64 = 11
nr_aarch64 = 215
preconditions = ["addr is page-aligned", "length > 0"]
postconditions = ["unmaps address range from process page tables"]
allowed_errnos = ["EINVAL"]

[[syscalls]]
name = "madvise"
nr_x86_64 = 28
nr_aarch64 = 233
preconditions = ["addr is page-aligned"]
postconditions = ["applies virtual-memory advice without corrupting unreferenced mappings"]
allowed_errnos = ["EAGAIN", "EBADF", "EINVAL", "EIO", "ENOMEM", "EPERM"]

[[syscalls]]
name = "pread64"
nr_x86_64 = 17
nr_aarch64 = 67
preconditions = ["fd is seekable", "offset >= 0", "buf points to count writable bytes"]
postconditions = ["reads at offset without mutating fd cursor; returns 0 at EOF"]
allowed_errnos = ["EAGAIN", "EBADF", "EFAULT", "EINTR", "EINVAL", "EIO", "ESPIPE"]
probe = "pread_pwrite"

[[syscalls]]
name = "pwrite64"
nr_x86_64 = 18
nr_aarch64 = 68
preconditions = ["fd is seekable", "offset >= 0", "buf points to count readable bytes"]
postconditions = ["writes at offset without mutating fd cursor"]
allowed_errnos = ["EAGAIN", "EBADF", "EFAULT", "EINTR", "EINVAL", "EIO", "ENOSPC", "ESPIPE"]

[[syscalls]]
name = "socketpair"
nr_x86_64 = 53
nr_aarch64 = 199
preconditions = ["domain is supported socket family", "sv points to int[2]"]
postconditions = ["creates connected pair of descriptors"]
allowed_errnos = ["EAFNOSUPPORT", "EFAULT", "EMFILE", "ENFILE", "EOPNOTSUPP", "EPROTONOSUPPORT"]
probe = "socketpair_nonblock"

[[syscalls]]
name = "sendmsg"
nr_x86_64 = 46
nr_aarch64 = 211
preconditions = ["sockfd is a connected socket", "msghdr iovecs remain valid across call"]
postconditions = ["returns bytes accepted (may be short) or -1 with errno in allowed_errnos"]
allowed_errnos = ["EAGAIN", "EBADF", "ECONNRESET", "EFAULT", "EINTR", "EINVAL", "EMSGSIZE", "ENOBUFS", "ENOMEM", "EPIPE"]

[[syscalls]]
name = "recvmsg"
nr_x86_64 = 47
nr_aarch64 = 212
preconditions = ["sockfd is a connected socket", "msghdr iovecs remain writable across call"]
postconditions = ["returns bytes read (0 on peer EOF, may be short) or -1 with errno in allowed_errnos"]
allowed_errnos = ["EAGAIN", "EBADF", "ECONNREFUSED", "ECONNRESET", "EFAULT", "EINTR", "EINVAL", "ENOMEM"]

[[syscalls]]
name = "eventfd2"
nr_x86_64 = 290
nr_aarch64 = 19
preconditions = ["flags contain only valid EFD_* bits"]
postconditions = ["returns non-negative eventfd descriptor with 64-bit counter initialized to initval"]
allowed_errnos = ["EAGAIN", "EINVAL", "EMFILE", "ENFILE", "ENODEV", "ENOMEM"]
probe = "eventfd2"

[[syscalls]]
name = "timerfd_create"
nr_x86_64 = 283
nr_aarch64 = 85
preconditions = ["clockid is supported monotonic/realtime clock"]
postconditions = ["returns non-negative timerfd descriptor"]
allowed_errnos = ["EINVAL", "EMFILE", "ENFILE", "ENODEV", "ENOMEM", "EPERM"]
probe = "timerfd"

[[syscalls]]
name = "timerfd_settime"
nr_x86_64 = 286
nr_aarch64 = 86
preconditions = ["fd is a timerfd", "new_value timespecs have tv_nsec in [0, 999999999]"]
postconditions = ["arms or disarms timer expiration"]
allowed_errnos = ["EBADF", "EFAULT", "EINVAL", "ECANCELED"]

[[syscalls]]
name = "epoll_create1"
nr_x86_64 = 291
nr_aarch64 = 20
preconditions = ["flags is 0 or EPOLL_CLOEXEC"]
postconditions = ["returns non-negative epoll descriptor"]
allowed_errnos = ["EINVAL", "EMFILE", "ENFILE", "ENOMEM"]
probe = "epoll"

[[syscalls]]
name = "epoll_ctl"
nr_x86_64 = 233
nr_aarch64 = 21
preconditions = ["epfd is an epoll descriptor", "op is ADD/MOD/DEL"]
postconditions = ["mutates epoll interest list deterministically"]
allowed_errnos = ["EBADF", "EEXIST", "EINVAL", "ELOOP", "ENOENT", "ENOMEM", "ENOSPC", "EPERM"]

[[syscalls]]
name = "epoll_wait"
nr_x86_64 = 232
preconditions = ["epfd is an epoll descriptor", "maxevents > 0", "events buffer holds maxevents entries"]
postconditions = ["returns count in [0, maxevents] of ready events or -1 with errno"]
allowed_errnos = ["EBADF", "EFAULT", "EINTR", "EINVAL"]

[[syscalls]]
name = "futex"
nr_x86_64 = 202
nr_aarch64 = 98
preconditions = ["uaddr is 4-byte aligned atomic word"]
postconditions = ["waits only if *uaddr == val or wakes requested waiters"]
allowed_errnos = ["EAGAIN", "EFAULT", "EINTR", "EINVAL", "ETIMEDOUT"]
probe = "futex"

[[syscalls]]
name = "clock_gettime"
nr_x86_64 = 228
nr_aarch64 = 113
preconditions = ["tp points to writable struct timespec"]
postconditions = ["CLOCK_MONOTONIC readings are non-decreasing"]
allowed_errnos = ["EFAULT", "EINVAL"]
probe = "clock_gettime"

[[syscalls]]
name = "io_uring_setup"
nr_x86_64 = 425
nr_aarch64 = 425
preconditions = ["entries > 0", "params zero-initialized except requested flags"]
postconditions = ["returns io_uring fd and populates SQ/CQ ring offsets"]
allowed_errnos = ["EFAULT", "EINVAL", "EMFILE", "ENFILE", "ENOMEM", "ENOSYS", "EPERM"]
probe = "io_uring"

[[syscalls]]
name = "io_uring_enter"
nr_x86_64 = 426
nr_aarch64 = 426
preconditions = ["fd is an io_uring fd", "submitted SQEs reference pinned buffers"]
postconditions = ["submits SQEs and optionally waits for min_complete CQEs"]
allowed_errnos = ["EAGAIN", "EBADF", "EBADFD", "EBUSY", "EFAULT", "EINTR", "EINVAL", "ENXIO", "EOPNOTSUPP"]

[[syscalls]]
name = "io_setup"
nr_x86_64 = 206
nr_aarch64 = 0
preconditions = ["nr_events > 0", "*ctx_idp == 0"]
postconditions = ["initializes linux_aio context handle"]
allowed_errnos = ["EAGAIN", "EFAULT", "EINVAL", "ENOMEM", "ENOSYS", "EPERM"]
probe = "linux_aio"

[[syscalls]]
name = "io_submit"
nr_x86_64 = 209
nr_aarch64 = 2
preconditions = ["ctx_id is live", "iocb buffers are pinned until io_getevents reap"]
postconditions = ["submits up to nr iocbs to kernel async queue"]
allowed_errnos = ["EAGAIN", "EBADF", "EFAULT", "EINVAL", "ENOSYS"]

[[syscalls]]
name = "io_getevents"
nr_x86_64 = 208
nr_aarch64 = 4
preconditions = ["ctx_id is live", "events array holds nr entries"]
postconditions = ["reaps completed io_events without dropping completions"]
allowed_errnos = ["EFAULT", "EINTR", "EINVAL", "ENOSYS"]

[[syscalls]]
name = "io_destroy"
nr_x86_64 = 207
nr_aarch64 = 1
preconditions = ["ctx_id is live", "no in-flight buffers accessed after cancel/reap"]
postconditions = ["cancels pending requests and destroys aio context"]
allowed_errnos = ["EFAULT", "EINVAL", "ENOSYS"]

[[async_rings]]
kind = "io_uring"
opcodes = ["IORING_OP_NOP", "IORING_OP_READ", "IORING_OP_WRITE", "IORING_OP_POLL_ADD", "IORING_OP_ASYNC_CANCEL"]
requires_buffer_pinned_until_completion = true
requires_o_direct_alignment = 512
allowed_completion_errnos = ["EAGAIN", "EINTR", "ECANCELED", "EIO", "EINVAL", "ENOMEM", "ENOSPC"]
cq_overflow_no_silent_drop = true
cancel_posts_deterministic_cqe = true
required_syscalls = ["io_uring_setup", "io_uring_enter"]
source_refs = ["src/async_ring.cc"]

[[async_rings]]
kind = "linux_aio"
opcodes = ["IOCB_CMD_PREAD", "IOCB_CMD_PWRITE", "IOCB_CMD_FSYNC", "IOCB_CMD_FDSYNC"]
requires_buffer_pinned_until_completion = true
requires_o_direct_alignment = 512
allowed_completion_errnos = ["EAGAIN", "EINTR", "ECANCELED", "EIO", "EINVAL", "ENOSPC"]
cq_overflow_no_silent_drop = true
cancel_posts_deterministic_cqe = true
required_syscalls = ["io_setup", "io_submit", "io_getevents", "io_destroy"]
source_refs = ["src/async_ring.cc"]
"#
}

#[test]
fn valid_kernel_abi_contract_validates_and_loads_from_disk() {
    let tmp = TempDir::new().expect("tempdir");
    let path = tmp.path().join("kernel-abi.toml");
    fs::write(&path, sample_valid_contract_toml()).expect("write contract");

    let (contract, summary) = load_kernel_abi_contract(&path).expect("valid contract");
    assert_eq!(summary.status, "passed");
    assert_eq!(summary.schema_version, 1);
    assert_eq!(summary.target_os, "linux");
    assert_eq!(summary.target_arch, "x86_64");
    assert_eq!(summary.syscall_count, contract.syscalls.len());
    assert_eq!(summary.async_ring_count, 2);
    assert_eq!(summary.probe_count, 10);
    assert_eq!(summary.contract_sha256.len(), 64);
}

#[test]
fn deny_unknown_fields_rejects_weakening_keys() {
    let bad = format!("{}\nwaived = true\n", sample_valid_contract_toml());
    let err = parse_kernel_abi_contract_toml(&bad).expect_err("unknown field must fail");
    assert!(
        err.to_string().contains("unknown field"),
        "unexpected error: {err}"
    );
}

#[test]
fn validator_fails_closed_on_abi_number_mismatch_and_unsafe_ring_flags() {
    let mut contract = parse_kernel_abi_contract_toml(sample_valid_contract_toml()).unwrap();
    // Deliberate ABI syscall number mismatch for eventfd2 (real x86_64 is 290).
    contract
        .syscalls
        .iter_mut()
        .find(|s| s.name == "eventfd2")
        .unwrap()
        .nr_x86_64 = Some(999);
    // Unsafe async ring weakening.
    contract.async_rings[0].requires_buffer_pinned_until_completion = false;
    contract.async_rings[0].requires_o_direct_alignment = Some(123);
    contract.async_rings[0].cq_overflow_no_silent_drop = false;
    contract.async_rings[0]
        .allowed_completion_errnos
        .retain(|e| e != "ECANCELED");

    let err = validate_kernel_abi_contract(&contract).expect_err("must fail closed");
    let codes: Vec<&str> = err.violations().iter().map(|v| v.code.as_str()).collect();
    assert!(codes.contains(&"syscall_abi_number_mismatch"), "{codes:?}");
    assert!(codes.contains(&"unsafe_unpinned_async_buffer"), "{codes:?}");
    assert!(codes.contains(&"invalid_o_direct_alignment"), "{codes:?}");
    assert!(codes.contains(&"unsafe_cq_overflow_policy"), "{codes:?}");
    assert!(
        codes.contains(&"missing_ecanceled_completion_errno"),
        "{codes:?}"
    );
}

#[test]
fn seccomp_export_is_complete_and_rejects_tampering() {
    let contract = parse_kernel_abi_contract_toml(sample_valid_contract_toml()).unwrap();
    let profile = export_seccomp_profile(&contract, None).expect("export seccomp");
    assert_eq!(profile.default_action, "SCMP_ACT_ERRNO");
    assert_eq!(profile.default_errno_ret, Some(1));
    verify_seccomp_profile(&contract, &profile).expect("profile matches contract");

    let kill_profile = export_seccomp_profile(&contract, Some("SCMP_ACT_KILL_PROCESS"))
        .expect("export kill-process");
    assert_eq!(kill_profile.default_action, "SCMP_ACT_KILL_PROCESS");
    assert_eq!(kill_profile.default_errno_ret, None);
    verify_seccomp_profile(&contract, &kill_profile).expect("kill profile matches contract");

    // Negative control 1: undeclared syscall injected into seccomp allowlist.
    let mut tampered = profile.clone();
    tampered.syscalls[0].names.push("ptrace".to_string());
    let err = verify_seccomp_profile(&contract, &tampered).expect_err("undeclared syscall must fail");
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "seccomp_undeclared_syscall_allowed"));

    // Negative control 2: declared syscall dropped from seccomp allowlist.
    let mut missing = profile.clone();
    missing.syscalls[0].names.retain(|n| n != "eventfd2");
    let err2 = verify_seccomp_profile(&contract, &missing).expect_err("missing syscall must fail");
    assert!(err2
        .violations()
        .iter()
        .any(|v| v.code == "seccomp_missing_declared_syscall"));

    // Negative control 3: weakening defaultAction to SCMP_ACT_ALLOW.
    let mut weak = profile.clone();
    weak.default_action = "SCMP_ACT_ALLOW".to_string();
    let err3 = verify_seccomp_profile(&contract, &weak).expect_err("weak defaultAction must fail");
    assert!(err3
        .violations()
        .iter()
        .any(|v| v.code == "unsafe_seccomp_default_action"));
}

#[test]
fn elf_gnu_build_id_parser_decodes_valid_note() {
    // Construct synthetic ELF note: namesz=4 ("GNU\0"), descsz=4 (0xde,0xad,0xbe,0xef), type=3
    let mut note = Vec::new();
    note.extend_from_slice(&4u32.to_ne_bytes());
    note.extend_from_slice(&4u32.to_ne_bytes());
    note.extend_from_slice(&3u32.to_ne_bytes());
    note.extend_from_slice(b"GNU\0");
    note.extend_from_slice(&[0xde, 0xad, 0xbe, 0xef]);
    assert_eq!(parse_elf_gnu_build_id(&note).as_deref(), Some("deadbeef"));
}

#[cfg(target_os = "linux")]
#[test]
fn live_linux_kernel_conformance_probes_execute_and_fail_closed_on_mismatches() {
    let contract = parse_kernel_abi_contract_toml(sample_valid_contract_toml()).unwrap();

    // 1. Run with allow_sandbox_skip = false first to inspect real kernel capabilities.
    let strict_receipt = run_conformance_check(
        &contract,
        &ConformanceOptions {
            allow_sandbox_skip: false,
        },
    )
    .expect("conformance run");
    assert!(verify_conformance_receipt_fingerprint(&strict_receipt));
    assert!(!strict_receipt.kernel_release.is_empty());
    assert!(!strict_receipt.kernel_version.is_empty());
    assert_eq!(strict_receipt.kernel_identity_sha256.len(), 64);

    // Core non-privileged Linux syscall probes MUST pass live on any Linux host/container.
    for core_probe in [
        SyscallProbeKind::Eventfd2,
        SyscallProbeKind::Timerfd,
        SyscallProbeKind::Epoll,
        SyscallProbeKind::SocketpairNonblock,
        SyscallProbeKind::MmapLifecycle,
        SyscallProbeKind::PreadPwrite,
        SyscallProbeKind::Futex,
        SyscallProbeKind::ClockGettime,
    ] {
        let p = strict_receipt
            .probes
            .iter()
            .find(|r| r.probe == core_probe)
            .unwrap_or_else(|| panic!("missing probe {core_probe:?}"));
        assert_eq!(
            p.status,
            ProbeStatus::Passed,
            "core probe {core_probe:?} failed: {}",
            p.detail
        );
    }

    // io_uring and linux_aio MUST either genuinely Pass OR cleanly report UnavailableInSandbox
    // (never faking a pass!).
    let any_sandbox_blocked = strict_receipt
        .probes
        .iter()
        .any(|p| p.status == ProbeStatus::UnavailableInSandbox);
    if any_sandbox_blocked {
        assert!(
            !strict_receipt.passed,
            "receipt must fail closed when a probe is blocked and allow_sandbox_skip=false"
        );
        let skip_receipt = run_conformance_check(
            &contract,
            &ConformanceOptions {
                allow_sandbox_skip: true,
            },
        )
        .expect("conformance run with sandbox skip");
        assert!(verify_conformance_receipt_fingerprint(&skip_receipt));
        assert!(skip_receipt.passed);
        assert!(skip_receipt
            .probes
            .iter()
            .any(|p| p.status == ProbeStatus::UnavailableInSandbox));
    } else {
        assert!(
            strict_receipt.passed,
            "all probes passed on host kernel; receipt must pass: {:?}",
            strict_receipt.probes
        );
    }

    // 2. Tamper check on receipt fingerprint.
    let mut tampered_receipt = strict_receipt.clone();
    tampered_receipt.kernel_release = "0.0.0-tampered".to_string();
    assert!(!verify_conformance_receipt_fingerprint(&tampered_receipt));

    // 3. Deliberate errno mismatch negative control: strip EAGAIN from read & eventfd2.
    let mut bad_errno = contract.clone();
    for name in ["read", "eventfd2"] {
        bad_errno
            .syscalls
            .iter_mut()
            .find(|s| s.name == name)
            .unwrap()
            .allowed_errnos
            .retain(|e| e != "EAGAIN" && e != "EWOULDBLOCK");
    }
    let bad_receipt = run_conformance_check(
        &bad_errno,
        &ConformanceOptions {
            allow_sandbox_skip: true,
        },
    )
    .expect("negative control run");
    assert!(
        !bad_receipt.passed,
        "deliberate EAGAIN omission must fail closed"
    );
    let ev_probe = bad_receipt
        .probes
        .iter()
        .find(|p| p.probe == SyscallProbeKind::Eventfd2)
        .unwrap();
    assert_eq!(ev_probe.status, ProbeStatus::Failed);
    assert!(
        ev_probe.detail.contains("EAGAIN"),
        "expected EAGAIN diagnostic, got: {}",
        ev_probe.detail
    );

    // 4. Deliberate syscall ABI number mismatch fails closed in conformance check.
    let mut bad_nr = contract.clone();
    bad_nr
        .syscalls
        .iter_mut()
        .find(|s| s.name == "eventfd2")
        .unwrap()
        .nr_x86_64 = Some(777);
    let bad_nr_receipt = run_conformance_check(
        &bad_nr,
        &ConformanceOptions {
            allow_sandbox_skip: true,
        },
    )
    .expect("negative control nr run");
    assert!(!bad_nr_receipt.passed);
    assert!(bad_nr_receipt
        .abi_checks
        .iter()
        .any(|c| c.check == "syscall_abi_numbers" && !c.passed));
}

#[test]
fn async_buffer_lifetime_auditor_passes_compliant_and_fails_closed_on_violations() {
    let tmp = TempDir::new().expect("tempdir");
    let src_dir = tmp.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();
    fs::write(src_dir.join("async_ring.cc"), "// ring impl\n").unwrap();
    fs::write(
        src_dir.join("async_ring.cc.contracts.hpp"),
        "//@ status ready\n// buffer_pinned_until_completion = true\n",
    )
    .unwrap();

    let reg_toml = r#"
schema_version = 1
kind = "boundary-registry"
repository = "example/generic-async-engine"

[scope]
policy_statement = "Test boundary registry."

[[categories]]
id = "syscall_and_kernel"
title = "Linux syscalls"
description = "Kernel syscall trust boundary."

[[entries]]
id = "kernel/async-ring"
category = "syscall_and_kernel"
title = "Async I/O ring syscalls"
boundary_kind = "external-trusted-component"
target_patterns = ["async_ring::*"]
rationale = "Invokes Linux io_uring and linux_aio."
strongest_achievable_guarantee = "Conditional on kernel ABI conformance."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/async_ring.cc"
generated = false
scope = "whole-file"

[[entries.required_assumptions]]
id = "linux_kernel_ring_abi"
category = "os_kernel_syscall"
description = "Host Linux kernel honors io_uring and linux_aio contracts."
discharge_path = "Run contracts kernel-abi check on target host."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Ring safety never discharges kernel completion progress."
"#;
    let registry = parse_registry_toml(reg_toml).expect("valid registry");
    let contract = parse_kernel_abi_contract_toml(sample_valid_contract_toml()).unwrap();

    let compliant_evidence = AsyncBufferLifetimeEvidence {
        schema_version: 1,
        sites: vec![
            AsyncSubmissionSiteEvidence {
                ring_kind: AsyncRingKind::IoUring,
                source_file: "src/async_ring.cc".to_string(),
                symbol: "submit_read_uring".to_string(),
                buffer_pinned_until_completion: true,
                buffer_unaliased_in_flight: true,
                uses_o_direct: true,
                o_direct_alignment_bytes: Some(4096),
                handled_errnos: vec![
                    "EAGAIN".to_string(),
                    "EINTR".to_string(),
                    "ECANCELED".to_string(),
                    "EIO".to_string(),
                ],
                handles_cq_overflow: true,
                handles_deterministic_cancel_cqe: true,
            },
            AsyncSubmissionSiteEvidence {
                ring_kind: AsyncRingKind::LinuxAio,
                source_file: "src/async_ring.cc".to_string(),
                symbol: "submit_read_aio".to_string(),
                buffer_pinned_until_completion: true,
                buffer_unaliased_in_flight: true,
                uses_o_direct: true,
                o_direct_alignment_bytes: Some(512),
                handled_errnos: vec![
                    "EAGAIN".to_string(),
                    "EINTR".to_string(),
                    "ECANCELED".to_string(),
                    "EIO".to_string(),
                ],
                handles_cq_overflow: true,
                handles_deterministic_cancel_cqe: true,
            },
        ],
    };

    let ok_report = audit_async_buffer_lifetime(
        &contract,
        Some(&registry),
        Some(&compliant_evidence),
        Some(tmp.path()),
        true,
    )
    .expect("audit run");
    assert!(ok_report.passed, "violations: {:?}", ok_report.violations);
    assert!(verify_buffer_lifetime_audit_fingerprint(&ok_report));
    assert_eq!(ok_report.checked_site_count, 2);
    assert_eq!(ok_report.sidecar_files_checked, 2);

    // Violate pinning, aliasing, alignment, errno handling, CQ overflow, cancel CQE.
    let mut bad_evidence = compliant_evidence.clone();
    bad_evidence.sites[0].buffer_pinned_until_completion = false;
    bad_evidence.sites[0].buffer_unaliased_in_flight = false;
    bad_evidence.sites[0].o_direct_alignment_bytes = Some(256);
    bad_evidence.sites[0].handled_errnos = vec!["EIO".to_string()];
    bad_evidence.sites[0].handles_cq_overflow = false;
    bad_evidence.sites[0].handles_deterministic_cancel_cqe = false;

    let bad_report = audit_async_buffer_lifetime(
        &contract,
        Some(&registry),
        Some(&bad_evidence),
        Some(tmp.path()),
        true,
    )
    .expect("bad audit run");
    assert!(!bad_report.passed);
    let codes: Vec<&str> = bad_report.violations.iter().map(|v| v.code.as_str()).collect();
    assert!(
        codes.contains(&"async_buffer_not_pinned_until_completion"),
        "{codes:?}"
    );
    assert!(codes.contains(&"async_buffer_aliased_in_flight"), "{codes:?}");
    assert!(codes.contains(&"o_direct_alignment_violation"), "{codes:?}");
    assert!(codes.contains(&"unhandled_completion_errno"), "{codes:?}");
    assert!(codes.contains(&"cq_overflow_unhandled"), "{codes:?}");
    assert!(codes.contains(&"cancel_cqe_unhandled"), "{codes:?}");
}

#[test]
fn third_party_kernel_slice_receipt_validates_and_fails_closed_on_tamper_axioms_or_drift() {
    use contracts_boundaries::kernel_abi::{
        validate_third_party_kernel_slice, verify_third_party_kernel_slice_fingerprint,
        ThirdPartyKernelSliceOptions,
    };
    use contracts_schema::{canonical_json_sha256, sha256_bytes};
    use serde_json::json;

    let contract = parse_kernel_abi_contract_toml(sample_valid_contract_toml()).unwrap();

    let tmp = TempDir::new().unwrap();
    let src_root = tmp.path().join("upstream");
    let overlay_root = tmp.path().join("overlay");
    fs::create_dir_all(src_root.join("src")).unwrap();
    fs::create_dir_all(overlay_root.join("src")).unwrap();
    let c_bytes = b"int ring_op(void) { return 0; }\n";
    let sc_bytes = b"// sidecar\n";
    fs::write(src_root.join("src/ring.c"), c_bytes).unwrap();
    fs::write(overlay_root.join("src/ring.c.contracts.hpp"), sc_bytes).unwrap();
    let src_sha = sha256_bytes(c_bytes);
    let sc_sha = sha256_bytes(sc_bytes);

    let live = run_conformance_check(
        &contract,
        &ConformanceOptions {
            allow_sandbox_skip: true,
        },
    )
    .expect("live conformance receipt");
    assert!(live.passed, "live probes should pass: {:?}", live.probes);
    let live_path = tmp.path().join("live.json");
    fs::write(&live_path, serde_json::to_string_pretty(&live).unwrap()).unwrap();

    let rev = "b".repeat(40);
    let mut static_val = json!({
        "schema_version": 10,
        "kind": "cpp-full-verification-report",
        "project_name": "generic-slice",
        "source_revision": rev,
        "source_dirty": false,
        "contracts_dir_sha256": "c".repeat(64),
        "compile_commands_sha256": "d".repeat(64),
        "source_file_sha256s": { "src/ring.c": src_sha },
        "sidecar_sha256s": { "src/ring.c.contracts.hpp": sc_sha },
        "residual_tcb_boundary_ids": ["kernel/deeper-subsystems"],
        "lint_error_count": 0,
        "whole_project_complete": true,
        "overall_verdict": "conditional",
        "proved_pure_targets": 2,
        "conditional_tcb_targets": 1,
        "unverified_tcb_boundaries": 1,
        "specification_premises": 0,
        "progress": { "discharged_by_safety": false },
        "gate_report": { "exit_code": 0 },
        "domain_controls": [
            { "domain": "scalar", "dual_kernel_passed": true, "allow_axioms_used": false, "allow_holes_used": false }
        ],
        "fingerprint": ""
    });
    let static_fp = canonical_json_sha256(&static_val).unwrap();
    static_val["fingerprint"] = json!(static_fp);
    let static_path = tmp.path().join("static.json");
    fs::write(&static_path, serde_json::to_string_pretty(&static_val).unwrap()).unwrap();

    let opts = ThirdPartyKernelSliceOptions {
        source_root: Some(src_root.clone()),
        contracts_dir: Some(overlay_root.clone()),
        expected_revision: Some(rev.clone()),
        expected_kernel_release: Some(live.kernel_release.clone()),
    };

    // Positive control
    let ok = validate_third_party_kernel_slice(&contract, &static_path, &live_path, &opts).unwrap();
    assert!(ok.passed, "violations={:?}", ok.violations);
    assert!(verify_third_party_kernel_slice_fingerprint(&ok));
    assert_eq!(ok.overall_verdict, "conditional");
    assert!(!ok.unconditional_proved);
    assert!(!ok.progress_discharged_by_safety);
    assert_eq!(ok.dual_kernel_axioms_count, 0);
    assert_eq!(ok.dual_kernel_holes_count, 0);

    // Negative control: axiom leak fails closed
    let mut axiom_val = static_val.clone();
    axiom_val["domain_controls"][0]["allow_axioms_used"] = json!(true);
    axiom_val["fingerprint"] = json!("");
    axiom_val["fingerprint"] = json!(canonical_json_sha256(&axiom_val).unwrap());
    let axiom_path = tmp.path().join("axiom.json");
    fs::write(&axiom_path, serde_json::to_string_pretty(&axiom_val).unwrap()).unwrap();
    let bad_axiom =
        validate_third_party_kernel_slice(&contract, &axiom_path, &live_path, &opts).unwrap();
    assert!(!bad_axiom.passed);
    assert!(bad_axiom
        .violations
        .iter()
        .any(|v| v.code == "slice/dual-kernel-purity-failed"));

    // Negative control: overlay sidecar drift on disk fails closed
    fs::write(overlay_root.join("src/ring.c.contracts.hpp"), b"// drifted\n").unwrap();
    let drifted =
        validate_third_party_kernel_slice(&contract, &static_path, &live_path, &opts).unwrap();
    assert!(!drifted.passed);
    assert!(drifted
        .violations
        .iter()
        .any(|v| v.code == "slice/overlay-sidecar-tampered"));
}
