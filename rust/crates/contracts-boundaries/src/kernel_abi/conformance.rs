//! Live standalone Linux host / AWS kernel conformance checker (`#595`).
//!
//! Zero runtime dependency on Clang or AnTT: executes directly against the
//! running host kernel via `libc` / raw Linux syscalls and emits a sealed,
//! SHA-256-fingerprinted `KernelConformanceReceipt`.

use contracts_schema::{canonical_json_sha256, sha256_bytes};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

use crate::error::BoundaryError;
use crate::kernel_abi::model::{
    AbiCheckResult, AsyncRingKind, HostKernelMetadata, KernelAbiContract,
    KernelConformanceReceipt, ProbeResult, ProbeStatus, SyscallProbeKind, SyscallSpec,
    CONFORMANCE_RECEIPT_KIND, CONFORMANCE_RECEIPT_SCHEMA_VERSION,
};
use crate::kernel_abi::syscalls_table::{canonical_syscall_nr, errno_is_allowed};
use crate::kernel_abi::validate::kernel_abi_contract_digest;

/// Runtime options for `run_conformance_check`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ConformanceOptions {
    /// Allow probes that return `EPERM`/`ENOSYS` in restricted sandboxes
    /// (`status = "unavailable-in-sandbox"`) without failing the overall
    /// receipt. Never fakes `passed` status for skipped probes.
    pub allow_sandbox_skip: bool,
}

/// Collected live host kernel identity.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct KernelIdentity {
    pub kernel_release: String,
    pub kernel_version: String,
    pub kernel_build_id: Option<String>,
    pub arch: String,
    pub kernel_identity_sha256: String,
    pub host_metadata: Option<HostKernelMetadata>,
}

#[derive(Serialize)]
struct IdentityDigestPayload<'a> {
    kernel_release: &'a str,
    kernel_version: &'a str,
    kernel_build_id: Option<&'a str>,
    arch: &'a str,
}

#[derive(Serialize)]
struct ReceiptFingerprintPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    contract_sha256: &'a str,
    kernel_release: &'a str,
    kernel_version: &'a str,
    kernel_build_id: Option<&'a str>,
    arch: &'a str,
    kernel_identity_sha256: &'a str,
    host_metadata: Option<&'a HostKernelMetadata>,
    allow_sandbox_skip: bool,
    probes: &'a [ProbeResult],
    abi_checks: &'a [AbiCheckResult],
    passed: bool,
}

/// Parse an ELF GNU Build-ID note (`NT_GNU_BUILD_ID`, type 3, name `"GNU\0"`)
/// from `/sys/kernel/notes` bytes.
pub fn parse_elf_gnu_build_id(notes: &[u8]) -> Option<String> {
    let mut offset: usize = 0;
    while offset + 12 <= notes.len() {
        let namesz = u32::from_ne_bytes(notes[offset..offset + 4].try_into().ok()?) as usize;
        let descsz = u32::from_ne_bytes(notes[offset + 4..offset + 8].try_into().ok()?) as usize;
        let note_type = u32::from_ne_bytes(notes[offset + 8..offset + 12].try_into().ok()?);
        let name_start = offset + 12;
        let name_aligned = (namesz + 3) & !3;
        let desc_start = name_start.checked_add(name_aligned)?;
        let desc_aligned = (descsz + 3) & !3;
        let next_offset = desc_start.checked_add(desc_aligned)?;
        if desc_start.checked_add(descsz)? > notes.len() {
            break;
        }
        let name = &notes[name_start..name_start + namesz];
        let desc = &notes[desc_start..desc_start + descsz];
        if note_type == 3 && (name == b"GNU\0" || name == b"GNU") && !desc.is_empty() {
            let mut hex = String::with_capacity(desc.len() * 2);
            for b in desc {
                use std::fmt::Write as _;
                let _ = write!(&mut hex, "{b:02x}");
            }
            return Some(hex);
        }
        if next_offset <= offset {
            break;
        }
        offset = next_offset;
    }
    None
}

fn read_trimmed_file(path: &str) -> Option<String> {
    fs::read_to_string(path)
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
}

fn read_os_release_fields() -> (Option<String>, Option<String>) {
    let Ok(content) = fs::read_to_string("/etc/os-release") else {
        return (None, None);
    };
    let mut id = None;
    let mut version_id = None;
    for line in content.lines() {
        let trimmed = line.trim();
        if let Some(val) = trimmed.strip_prefix("ID=") {
            id = Some(val.trim_matches('"').to_string());
        } else if let Some(val) = trimmed.strip_prefix("VERSION_ID=") {
            version_id = Some(val.trim_matches('"').to_string());
        }
    }
    (id, version_id)
}

#[cfg(target_os = "linux")]
fn uname_fields() -> (String, String, String) {
    // SAFETY: `utsname` is a POD C struct initialized to zeroes and populated by `libc::uname`.
    let mut uts: libc::utsname = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::uname(&mut uts) };
    if rc != 0 {
        return (
            "unknown".to_string(),
            "unknown".to_string(),
            std::env::consts::ARCH.to_string(),
        );
    }
    let cstr = |buf: &[libc::c_char]| -> String {
        let bytes: Vec<u8> = buf
            .iter()
            .take_while(|&&c| c != 0)
            .map(|&c| c as u8)
            .collect();
        String::from_utf8_lossy(&bytes).trim().to_string()
    };
    (cstr(&uts.release), cstr(&uts.version), cstr(&uts.machine))
}

#[cfg(not(target_os = "linux"))]
fn uname_fields() -> (String, String, String) {
    (
        std::env::consts::OS.to_string(),
        "non-linux".to_string(),
        std::env::consts::ARCH.to_string(),
    )
}

/// Collect live running kernel identity from `/proc/sys/kernel/osrelease`,
/// `/proc/version`, `uname`, and `/sys/kernel/notes` (build ID if readable).
pub fn collect_kernel_identity() -> Result<KernelIdentity, BoundaryError> {
    let (uname_release, uname_version, uname_arch) = uname_fields();
    let kernel_release = read_trimmed_file("/proc/sys/kernel/osrelease").unwrap_or(uname_release);
    let kernel_version = read_trimmed_file("/proc/version").unwrap_or(uname_version);
    let arch = if uname_arch.is_empty() {
        std::env::consts::ARCH.to_string()
    } else {
        uname_arch
    };

    let kernel_build_id = fs::read("/sys/kernel/notes").ok().and_then(|bytes| {
        if bytes.is_empty() {
            None
        } else {
            parse_elf_gnu_build_id(&bytes).or_else(|| Some(format!("sha256:{}", sha256_bytes(&bytes))))
        }
    });

    let (os_id, os_version_id) = read_os_release_fields();
    let dmi_product_name = read_trimmed_file("/sys/devices/virtual/dmi/id/product_name");
    let dmi_bios_vendor = read_trimmed_file("/sys/devices/virtual/dmi/id/bios_vendor");
    let host_metadata = if os_id.is_some()
        || os_version_id.is_some()
        || dmi_product_name.is_some()
        || dmi_bios_vendor.is_some()
    {
        Some(HostKernelMetadata {
            os_id,
            os_version_id,
            dmi_product_name,
            dmi_bios_vendor,
            extra: BTreeMap::new(),
        })
    } else {
        None
    };

    let digest_payload = IdentityDigestPayload {
        kernel_release: &kernel_release,
        kernel_version: &kernel_version,
        kernel_build_id: kernel_build_id.as_deref(),
        arch: &arch,
    };
    let kernel_identity_sha256 = canonical_json_sha256(&digest_payload)?;

    Ok(KernelIdentity {
        kernel_release,
        kernel_version,
        kernel_build_id,
        arch,
        kernel_identity_sha256,
        host_metadata,
    })
}

fn compute_receipt_fingerprint(
    receipt: &KernelConformanceReceipt,
) -> Result<String, BoundaryError> {
    let payload = ReceiptFingerprintPayload {
        schema_version: receipt.schema_version,
        kind: &receipt.kind,
        contract_sha256: &receipt.contract_sha256,
        kernel_release: &receipt.kernel_release,
        kernel_version: &receipt.kernel_version,
        kernel_build_id: receipt.kernel_build_id.as_deref(),
        arch: &receipt.arch,
        kernel_identity_sha256: &receipt.kernel_identity_sha256,
        host_metadata: receipt.host_metadata.as_ref(),
        allow_sandbox_skip: receipt.allow_sandbox_skip,
        probes: &receipt.probes,
        abi_checks: &receipt.abi_checks,
        passed: receipt.passed,
    };
    Ok(canonical_json_sha256(&payload)?)
}

/// Verify that a `KernelConformanceReceipt` has an intact SHA-256 fingerprint.
pub fn verify_conformance_receipt_fingerprint(receipt: &KernelConformanceReceipt) -> bool {
    compute_receipt_fingerprint(receipt)
        .map(|fp| fp == receipt.fingerprint)
        .unwrap_or(false)
}

fn find_syscall<'a>(contract: &'a KernelAbiContract, name: &str) -> Option<&'a SyscallSpec> {
    contract.syscalls.iter().find(|s| s.name == name)
}

fn check_observed_errno_against_contract(
    contract: &KernelAbiContract,
    candidate_syscalls: &[&str],
    errno_name: &str,
) -> Result<(), String> {
    let mut matched_any_declared = false;
    for sc_name in candidate_syscalls {
        if let Some(sc) = find_syscall(contract, sc_name) {
            matched_any_declared = true;
            if errno_is_allowed(errno_name, &sc.allowed_errnos) {
                return Ok(());
            }
        }
    }
    if matched_any_declared {
        Err(format!(
            "live kernel returned `{errno_name}`, which is NOT declared in allowed_errnos for {:?}",
            candidate_syscalls
        ))
    } else {
        Ok(())
    }
}

fn check_ring_completion_errno(
    contract: &KernelAbiContract,
    kind: AsyncRingKind,
    errno_name: &str,
) -> Result<(), String> {
    if let Some(ring) = contract.async_rings.iter().find(|r| r.kind == kind) {
        if !errno_is_allowed(errno_name, &ring.allowed_completion_errnos) {
            return Err(format!(
                "live `{}` ring returned `{errno_name}`, which is NOT declared in async_rings.allowed_completion_errnos",
                kind.as_str()
            ));
        }
    }
    Ok(())
}

/// Execute live host/AWS kernel conformance checks against `contract` and emit
/// a sealed `KernelConformanceReceipt`.
pub fn run_conformance_check(
    contract: &KernelAbiContract,
    options: &ConformanceOptions,
) -> Result<KernelConformanceReceipt, BoundaryError> {
    let contract_sha256 = kernel_abi_contract_digest(contract)?;
    let identity = collect_kernel_identity()?;

    let mut abi_checks: Vec<AbiCheckResult> = Vec::new();

    // 1. OS & architecture compatibility check.
    let running_linux = cfg!(target_os = "linux");
    let os_match = running_linux && contract.target_os == "linux";
    abi_checks.push(AbiCheckResult {
        check: "target_os".to_string(),
        passed: os_match,
        detail: if os_match {
            "running on Linux host matching target_os=linux".to_string()
        } else {
            format!(
                "host OS `{}` does not match contract target_os `{}`",
                std::env::consts::OS,
                contract.target_os
            )
        },
    });

    let arch_supported = contract.target_arch == identity.arch
        || contract
            .supported_arches
            .iter()
            .any(|a| a == &identity.arch);
    abi_checks.push(AbiCheckResult {
        check: "target_arch".to_string(),
        passed: arch_supported,
        detail: if arch_supported {
            format!("host architecture `{}` is covered by contract", identity.arch)
        } else {
            format!(
                "host architecture `{}` is not covered by contract target_arch `{}` / supported_arches {:?}",
                identity.arch, contract.target_arch, contract.supported_arches
            )
        },
    });

    // 2. Per-syscall ABI number verification for the running architecture.
    let mut nr_mismatches: Vec<String> = Vec::new();
    for sc in &contract.syscalls {
        match sc.nr_for_arch(&identity.arch) {
            None => {
                if arch_supported {
                    nr_mismatches.push(format!(
                        "{}: missing syscall number for arch `{}`",
                        sc.name, identity.arch
                    ));
                }
            }
            Some(declared_nr) => {
                if let Some(expected_opt) = canonical_syscall_nr(&sc.name, &identity.arch) {
                    match expected_opt {
                        Some(expected) if expected != declared_nr => {
                            nr_mismatches.push(format!(
                                "{}: declared nr={declared_nr} != Linux {} ABI nr={expected}",
                                sc.name, identity.arch
                            ));
                        }
                        None => {
                            nr_mismatches.push(format!(
                                "{}: declared nr={declared_nr} but syscall does not exist on {}",
                                sc.name, identity.arch
                            ));
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    abi_checks.push(AbiCheckResult {
        check: "syscall_abi_numbers".to_string(),
        passed: nr_mismatches.is_empty(),
        detail: if nr_mismatches.is_empty() {
            format!(
                "all {} declared syscalls match Linux `{}` ABI numbers",
                contract.syscalls.len(),
                identity.arch
            )
        } else {
            nr_mismatches.join("; ")
        },
    });

    // 3. Collect unique requested probes in deterministic order.
    let mut requested_probes: BTreeMap<SyscallProbeKind, String> = BTreeMap::new();
    for sc in &contract.syscalls {
        if let Some(probe) = sc.probe {
            requested_probes
                .entry(probe)
                .or_insert_with(|| sc.name.clone());
        }
    }
    // Also ensure any declared async ring has its corresponding live probe executed.
    for ring in &contract.async_rings {
        match ring.kind {
            AsyncRingKind::IoUring => {
                requested_probes
                    .entry(SyscallProbeKind::IoUring)
                    .or_insert_with(|| "io_uring_setup".to_string());
            }
            AsyncRingKind::LinuxAio => {
                requested_probes
                    .entry(SyscallProbeKind::LinuxAio)
                    .or_insert_with(|| "io_setup".to_string());
            }
        }
    }

    let mut probes: Vec<ProbeResult> = Vec::new();
    for (probe_kind, sc_name) in requested_probes {
        let result = execute_probe(probe_kind, &sc_name, contract);
        probes.push(result);
    }

    let abi_ok = abi_checks.iter().all(|c| c.passed);
    let probes_ok = probes.iter().all(|p| match p.status {
        ProbeStatus::Passed => true,
        ProbeStatus::Failed => false,
        ProbeStatus::UnavailableInSandbox => options.allow_sandbox_skip,
    });
    let passed = abi_ok && probes_ok;

    let mut receipt = KernelConformanceReceipt {
        schema_version: CONFORMANCE_RECEIPT_SCHEMA_VERSION,
        kind: CONFORMANCE_RECEIPT_KIND.to_string(),
        contract_sha256,
        kernel_release: identity.kernel_release,
        kernel_version: identity.kernel_version,
        kernel_build_id: identity.kernel_build_id,
        arch: identity.arch,
        kernel_identity_sha256: identity.kernel_identity_sha256,
        host_metadata: identity.host_metadata,
        allow_sandbox_skip: options.allow_sandbox_skip,
        probes,
        abi_checks,
        passed,
        fingerprint: String::new(),
    };
    receipt.fingerprint = compute_receipt_fingerprint(&receipt)?;
    Ok(receipt)
}

#[cfg(not(target_os = "linux"))]
fn execute_probe(
    probe: SyscallProbeKind,
    syscall_name: &str,
    _contract: &KernelAbiContract,
) -> ProbeResult {
    ProbeResult {
        probe,
        syscall_name: syscall_name.to_string(),
        status: ProbeStatus::Failed,
        observed_errnos: vec![],
        subchecks: vec![],
        detail: format!(
            "live Linux syscall probe `{}` cannot run on non-Linux OS `{}`",
            probe.as_str(),
            std::env::consts::OS
        ),
    }
}

#[cfg(target_os = "linux")]
fn execute_probe(
    probe: SyscallProbeKind,
    syscall_name: &str,
    contract: &KernelAbiContract,
) -> ProbeResult {
    match probe {
        SyscallProbeKind::Eventfd2 => linux_probes::probe_eventfd2(syscall_name, contract),
        SyscallProbeKind::Timerfd => linux_probes::probe_timerfd(syscall_name, contract),
        SyscallProbeKind::Epoll => linux_probes::probe_epoll(syscall_name, contract),
        SyscallProbeKind::SocketpairNonblock => {
            linux_probes::probe_socketpair_nonblock(syscall_name, contract)
        }
        SyscallProbeKind::MmapLifecycle => linux_probes::probe_mmap_lifecycle(syscall_name, contract),
        SyscallProbeKind::PreadPwrite => linux_probes::probe_pread_pwrite(syscall_name, contract),
        SyscallProbeKind::IoUring => linux_probes::probe_io_uring(syscall_name, contract),
        SyscallProbeKind::LinuxAio => linux_probes::probe_linux_aio(syscall_name, contract),
        SyscallProbeKind::Futex => linux_probes::probe_futex(syscall_name, contract),
        SyscallProbeKind::ClockGettime => linux_probes::probe_clock_gettime(syscall_name, contract),
    }
}

#[cfg(target_os = "linux")]
mod linux_probes {
    use super::*;
    use crate::kernel_abi::syscalls_table::errno_code_to_name;
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt;
    use std::ptr;
    use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

    static TEMP_FILE_SEQ: AtomicU64 = AtomicU64::new(0);

    struct OwnedFd(libc::c_int);
    impl OwnedFd {
        fn raw(&self) -> libc::c_int {
            self.0
        }
    }
    impl Drop for OwnedFd {
        fn drop(&mut self) {
            if self.0 >= 0 {
                // SAFETY: `self.0` is an owned file descriptor.
                unsafe {
                    libc::close(self.0);
                }
            }
        }
    }

    struct OwnedMmap {
        ptr: *mut libc::c_void,
        len: usize,
    }
    impl Drop for OwnedMmap {
        fn drop(&mut self) {
            if !self.ptr.is_null() && self.ptr != libc::MAP_FAILED && self.len > 0 {
                // SAFETY: `self.ptr` and `self.len` came from a successful `libc::mmap`.
                unsafe {
                    libc::munmap(self.ptr, self.len);
                }
            }
        }
    }

    fn last_errno() -> i32 {
        std::io::Error::last_os_error()
            .raw_os_error()
            .unwrap_or(0)
    }

    fn errno_label(code: i32) -> String {
        errno_code_to_name(code)
            .map(str::to_string)
            .unwrap_or_else(|| format!("ERRNO_{code}"))
    }

    fn is_sandbox_block(err: i32) -> bool {
        matches!(err, libc::ENOSYS | libc::EPERM | libc::EACCES)
    }

    fn record_errno(observed: &mut BTreeSet<String>, code: i32) -> String {
        let name = errno_label(code);
        observed.insert(name.clone());
        name
    }

    /// Create an anonymous unlinked temporary file in `std::env::temp_dir()`.
    fn create_unlinked_temp_file() -> Result<OwnedFd, i32> {
        let dir = std::env::temp_dir();
        let pid = std::process::id();
        for _ in 0..32 {
            let seq = TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
            let path = dir.join(format!("contracts-kabi-probe-{pid}-{seq}.tmp"));
            let Ok(cpath) = CString::new(path.as_os_str().as_bytes()) else {
                return Err(libc::EINVAL);
            };
            // SAFETY: `cpath` is a valid NUL-terminated path string.
            let fd = unsafe {
                libc::open(
                    cpath.as_ptr(),
                    libc::O_CREAT | libc::O_EXCL | libc::O_RDWR | libc::O_CLOEXEC,
                    0o600,
                )
            };
            if fd >= 0 {
                // Unlink immediately so no temporary file can ever leak.
                unsafe {
                    libc::unlink(cpath.as_ptr());
                }
                return Ok(OwnedFd(fd));
            }
            let err = last_errno();
            if err != libc::EEXIST {
                return Err(err);
            }
        }
        Err(libc::EEXIST)
    }

    fn fail_probe(
        probe: SyscallProbeKind,
        syscall_name: &str,
        observed: BTreeSet<String>,
        subchecks: Vec<String>,
        detail: impl Into<String>,
    ) -> ProbeResult {
        ProbeResult {
            probe,
            syscall_name: syscall_name.to_string(),
            status: ProbeStatus::Failed,
            observed_errnos: observed.into_iter().collect(),
            subchecks,
            detail: detail.into(),
        }
    }

    fn sandbox_probe(
        probe: SyscallProbeKind,
        syscall_name: &str,
        observed: BTreeSet<String>,
        subchecks: Vec<String>,
        detail: impl Into<String>,
    ) -> ProbeResult {
        ProbeResult {
            probe,
            syscall_name: syscall_name.to_string(),
            status: ProbeStatus::UnavailableInSandbox,
            observed_errnos: observed.into_iter().collect(),
            subchecks,
            detail: detail.into(),
        }
    }

    fn pass_probe(
        probe: SyscallProbeKind,
        syscall_name: &str,
        observed: BTreeSet<String>,
        subchecks: Vec<String>,
        detail: impl Into<String>,
    ) -> ProbeResult {
        ProbeResult {
            probe,
            syscall_name: syscall_name.to_string(),
            status: ProbeStatus::Passed,
            observed_errnos: observed.into_iter().collect(),
            subchecks,
            detail: detail.into(),
        }
    }

    pub fn probe_eventfd2(syscall_name: &str, contract: &KernelAbiContract) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        // SAFETY: `libc::eventfd` invokes `eventfd2(0, EFD_NONBLOCK | EFD_CLOEXEC)`.
        let raw_fd = unsafe { libc::eventfd(0, libc::EFD_NONBLOCK | libc::EFD_CLOEXEC) };
        if raw_fd < 0 {
            let err = last_errno();
            let name = record_errno(&mut observed, err);
            if is_sandbox_block(err) {
                return sandbox_probe(
                    SyscallProbeKind::Eventfd2,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("eventfd2 blocked by sandbox ({name})"),
                );
            }
            return fail_probe(
                SyscallProbeKind::Eventfd2,
                syscall_name,
                observed,
                subchecks,
                format!("eventfd2 creation failed with {name}"),
            );
        }
        let fd = OwnedFd(raw_fd);
        subchecks.push("eventfd2_create_nonblock_cloexec".to_string());

        // 1. Empty nonblocking read MUST return EAGAIN.
        let mut val: u64 = 0;
        let rc = unsafe { libc::read(fd.raw(), (&mut val as *mut u64).cast(), 8) };
        if rc != -1 {
            return fail_probe(
                SyscallProbeKind::Eventfd2,
                syscall_name,
                observed,
                subchecks,
                format!("expected EAGAIN on empty eventfd read, got rc={rc}"),
            );
        }
        let err = last_errno();
        let err_name = record_errno(&mut observed, err);
        if err != libc::EAGAIN {
            return fail_probe(
                SyscallProbeKind::Eventfd2,
                syscall_name,
                observed,
                subchecks,
                format!("expected EAGAIN on empty eventfd read, got {err_name}"),
            );
        }
        if let Err(msg) =
            check_observed_errno_against_contract(contract, &["read", "eventfd2"], &err_name)
        {
            return fail_probe(
                SyscallProbeKind::Eventfd2,
                syscall_name,
                observed,
                subchecks,
                msg,
            );
        }
        subchecks.push("eventfd2_empty_read_eagain".to_string());

        // 2. Write 1 + 2, read accumulated 3, verify counter resets to 0 (next read EAGAIN).
        for add in [1u64, 2u64] {
            let wrc = unsafe { libc::write(fd.raw(), (&add as *const u64).cast(), 8) };
            if wrc != 8 {
                let werr = record_errno(&mut observed, last_errno());
                return fail_probe(
                    SyscallProbeKind::Eventfd2,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("eventfd2 write failed: rc={wrc} errno={werr}"),
                );
            }
        }
        let rrc = unsafe { libc::read(fd.raw(), (&mut val as *mut u64).cast(), 8) };
        if rrc != 8 || val != 3 {
            return fail_probe(
                SyscallProbeKind::Eventfd2,
                syscall_name,
                observed,
                subchecks,
                format!("eventfd2 wakeup accumulation mismatch: rc={rrc} val={val} (expected 3)"),
            );
        }
        subchecks.push("eventfd2_wakeup_accumulation_and_reset".to_string());

        let rrc2 = unsafe { libc::read(fd.raw(), (&mut val as *mut u64).cast(), 8) };
        if rrc2 != -1 || last_errno() != libc::EAGAIN {
            return fail_probe(
                SyscallProbeKind::Eventfd2,
                syscall_name,
                observed,
                subchecks,
                "eventfd2 counter did not reset to 0 after read",
            );
        }
        subchecks.push("eventfd2_post_drain_eagain".to_string());

        pass_probe(
            SyscallProbeKind::Eventfd2,
            syscall_name,
            observed,
            subchecks,
            "eventfd2 nonblocking EAGAIN, wakeup accumulation, and reset semantics verified",
        )
    }

    pub fn probe_timerfd(syscall_name: &str, contract: &KernelAbiContract) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        let raw_fd = unsafe {
            libc::timerfd_create(
                libc::CLOCK_MONOTONIC,
                libc::TFD_NONBLOCK | libc::TFD_CLOEXEC,
            )
        };
        if raw_fd < 0 {
            let err = last_errno();
            let name = record_errno(&mut observed, err);
            if is_sandbox_block(err) {
                return sandbox_probe(
                    SyscallProbeKind::Timerfd,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("timerfd_create blocked by sandbox ({name})"),
                );
            }
            return fail_probe(
                SyscallProbeKind::Timerfd,
                syscall_name,
                observed,
                subchecks,
                format!("timerfd_create failed with {name}"),
            );
        }
        let fd = OwnedFd(raw_fd);
        subchecks.push("timerfd_create_monotonic_nonblock".to_string());

        // Disarmed nonblocking read must return EAGAIN.
        let mut expirations: u64 = 0;
        let rc = unsafe { libc::read(fd.raw(), (&mut expirations as *mut u64).cast(), 8) };
        if rc != -1 || last_errno() != libc::EAGAIN {
            return fail_probe(
                SyscallProbeKind::Timerfd,
                syscall_name,
                observed,
                subchecks,
                format!("expected EAGAIN on disarmed timerfd read, got rc={rc}"),
            );
        }
        let err_name = record_errno(&mut observed, libc::EAGAIN);
        if let Err(msg) =
            check_observed_errno_against_contract(contract, &["read", "timerfd_create"], &err_name)
        {
            return fail_probe(
                SyscallProbeKind::Timerfd,
                syscall_name,
                observed,
                subchecks,
                msg,
            );
        }
        subchecks.push("timerfd_disarmed_eagain".to_string());

        // Arm 1ms relative timer and await expiration via poll + read.
        let spec = libc::itimerspec {
            it_interval: libc::timespec {
                tv_sec: 0,
                tv_nsec: 0,
            },
            it_value: libc::timespec {
                tv_sec: 0,
                tv_nsec: 1_000_000,
            },
        };
        let src = unsafe { libc::timerfd_settime(fd.raw(), 0, &spec, ptr::null_mut()) };
        if src != 0 {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::Timerfd,
                syscall_name,
                observed,
                subchecks,
                format!("timerfd_settime failed with {name}"),
            );
        }
        subchecks.push("timerfd_settime_1ms".to_string());

        let mut pfd = libc::pollfd {
            fd: fd.raw(),
            events: libc::POLLIN,
            revents: 0,
        };
        let prc = unsafe { libc::poll(&mut pfd, 1, 2000) };
        if prc != 1 || (pfd.revents & libc::POLLIN) == 0 {
            return fail_probe(
                SyscallProbeKind::Timerfd,
                syscall_name,
                observed,
                subchecks,
                format!("timerfd poll timed out or failed: rc={prc} revents={}", pfd.revents),
            );
        }
        let rrc = unsafe { libc::read(fd.raw(), (&mut expirations as *mut u64).cast(), 8) };
        if rrc != 8 || expirations < 1 {
            return fail_probe(
                SyscallProbeKind::Timerfd,
                syscall_name,
                observed,
                subchecks,
                format!("timerfd expiration read mismatch: rc={rrc} expirations={expirations}"),
            );
        }
        subchecks.push("timerfd_expiration_read".to_string());

        pass_probe(
            SyscallProbeKind::Timerfd,
            syscall_name,
            observed,
            subchecks,
            "timerfd_create, timerfd_settime, and expiration read verified",
        )
    }

    pub fn probe_epoll(syscall_name: &str, contract: &KernelAbiContract) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        let ep_raw = unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) };
        if ep_raw < 0 {
            let err = last_errno();
            let name = record_errno(&mut observed, err);
            if is_sandbox_block(err) {
                return sandbox_probe(
                    SyscallProbeKind::Epoll,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("epoll_create1 blocked by sandbox ({name})"),
                );
            }
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                format!("epoll_create1 failed with {name}"),
            );
        }
        let epfd = OwnedFd(ep_raw);

        let ev_raw = unsafe { libc::eventfd(0, libc::EFD_NONBLOCK | libc::EFD_CLOEXEC) };
        if ev_raw < 0 {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                format!("eventfd helper for epoll probe failed with {name}"),
            );
        }
        let evfd = OwnedFd(ev_raw);
        subchecks.push("epoll_create1_cloexec".to_string());

        // Level-triggered registration.
        let mut ev = libc::epoll_event {
            events: libc::EPOLLIN as u32,
            u64: 0xABCD,
        };
        if unsafe { libc::epoll_ctl(epfd.raw(), libc::EPOLL_CTL_ADD, evfd.raw(), &mut ev) } != 0 {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                format!("epoll_ctl ADD failed with {name}"),
            );
        }

        // Duplicate ADD must fail with EEXIST.
        if unsafe { libc::epoll_ctl(epfd.raw(), libc::EPOLL_CTL_ADD, evfd.raw(), &mut ev) } == 0 {
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                "duplicate epoll_ctl ADD unexpectedly succeeded",
            );
        }
        let dup_err = last_errno();
        let dup_name = record_errno(&mut observed, dup_err);
        if dup_err != libc::EEXIST {
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                format!("expected EEXIST on duplicate epoll_ctl ADD, got {dup_name}"),
            );
        }
        if let Err(msg) = check_observed_errno_against_contract(contract, &["epoll_ctl"], &dup_name)
        {
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                msg,
            );
        }
        subchecks.push("epoll_ctl_duplicate_eexist".to_string());

        let mut events = [libc::epoll_event { events: 0, u64: 0 }; 4];
        let n0 = unsafe { libc::epoll_wait(epfd.raw(), events.as_mut_ptr(), 4, 0) };
        if n0 != 0 {
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                format!("expected 0 events before signaling, got {n0}"),
            );
        }

        // Signal eventfd and verify level-triggered repeat delivery.
        let one: u64 = 1;
        let _ = unsafe { libc::write(evfd.raw(), (&one as *const u64).cast(), 8) };
        let n1 = unsafe { libc::epoll_wait(epfd.raw(), events.as_mut_ptr(), 4, 0) };
        let n2 = unsafe { libc::epoll_wait(epfd.raw(), events.as_mut_ptr(), 4, 0) };
        if n1 != 1
            || n2 != 1
            || events[0].u64 != 0xABCD
            || (events[0].events & (libc::EPOLLIN as u32)) == 0
        {
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                format!("level-triggered epoll_wait mismatch: n1={n1} n2={n2}"),
            );
        }
        subchecks.push("epoll_level_triggered_readiness".to_string());

        // Drain, switch to edge-triggered (EPOLLET), signal once -> delivers once, second wait -> 0.
        let mut drain: u64 = 0;
        let _ = unsafe { libc::read(evfd.raw(), (&mut drain as *mut u64).cast(), 8) };
        let mut et_ev = libc::epoll_event {
            events: (libc::EPOLLIN | libc::EPOLLET) as u32,
            u64: 0xDCBA,
        };
        if unsafe { libc::epoll_ctl(epfd.raw(), libc::EPOLL_CTL_MOD, evfd.raw(), &mut et_ev) } != 0
        {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                format!("epoll_ctl MOD EPOLLET failed with {name}"),
            );
        }
        let _ = unsafe { libc::write(evfd.raw(), (&one as *const u64).cast(), 8) };
        let et1 = unsafe { libc::epoll_wait(epfd.raw(), events.as_mut_ptr(), 4, 0) };
        let et2 = unsafe { libc::epoll_wait(epfd.raw(), events.as_mut_ptr(), 4, 0) };
        if et1 != 1 || et2 != 0 || events[0].u64 != 0xDCBA {
            return fail_probe(
                SyscallProbeKind::Epoll,
                syscall_name,
                observed,
                subchecks,
                format!("edge-triggered epoll_wait mismatch: et1={et1} et2={et2}"),
            );
        }
        subchecks.push("epoll_edge_triggered_delivery".to_string());

        let _ = unsafe {
            libc::epoll_ctl(epfd.raw(), libc::EPOLL_CTL_DEL, evfd.raw(), ptr::null_mut())
        };
        subchecks.push("epoll_ctl_del".to_string());

        pass_probe(
            SyscallProbeKind::Epoll,
            syscall_name,
            observed,
            subchecks,
            "epoll_create1, epoll_ctl (ADD/MOD/DEL/EEXIST), level & edge-triggered epoll_wait verified",
        )
    }

    pub fn probe_socketpair_nonblock(
        syscall_name: &str,
        contract: &KernelAbiContract,
    ) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        let mut fds = [-1i32; 2];
        let rc = unsafe {
            libc::socketpair(
                libc::AF_UNIX,
                libc::SOCK_STREAM | libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC,
                0,
                fds.as_mut_ptr(),
            )
        };
        if rc != 0 {
            let err = last_errno();
            let name = record_errno(&mut observed, err);
            if is_sandbox_block(err) {
                return sandbox_probe(
                    SyscallProbeKind::SocketpairNonblock,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("socketpair blocked by sandbox ({name})"),
                );
            }
            return fail_probe(
                SyscallProbeKind::SocketpairNonblock,
                syscall_name,
                observed,
                subchecks,
                format!("socketpair failed with {name}"),
            );
        }
        let fd0 = OwnedFd(fds[0]);
        let fd1 = OwnedFd(fds[1]);
        subchecks.push("socketpair_af_unix_nonblock".to_string());

        // Nonblocking recvmsg on empty socket MUST return EAGAIN.
        let mut recv_buf = [0u8; 6];
        let mut recv_iov = libc::iovec {
            iov_base: recv_buf.as_mut_ptr().cast(),
            iov_len: recv_buf.len(),
        };
        let mut recv_hdr: libc::msghdr = unsafe { std::mem::zeroed() };
        recv_hdr.msg_iov = &mut recv_iov;
        recv_hdr.msg_iovlen = 1;

        let r0 = unsafe { libc::recvmsg(fd1.raw(), &mut recv_hdr, 0) };
        if r0 != -1 {
            return fail_probe(
                SyscallProbeKind::SocketpairNonblock,
                syscall_name,
                observed,
                subchecks,
                format!("expected EAGAIN on empty recvmsg, got rc={r0}"),
            );
        }
        let err = last_errno();
        let err_name = record_errno(&mut observed, err);
        if err != libc::EAGAIN {
            return fail_probe(
                SyscallProbeKind::SocketpairNonblock,
                syscall_name,
                observed,
                subchecks,
                format!("expected EAGAIN on empty recvmsg, got {err_name}"),
            );
        }
        if let Err(msg) = check_observed_errno_against_contract(
            contract,
            &["recvmsg", "socketpair"],
            &err_name,
        ) {
            return fail_probe(
                SyscallProbeKind::SocketpairNonblock,
                syscall_name,
                observed,
                subchecks,
                msg,
            );
        }
        subchecks.push("recvmsg_empty_eagain".to_string());

        // Send 16 bytes via sendmsg, receive 6 bytes (short read), then 10 bytes, then EAGAIN.
        let payload = *b"0123456789abcdef";
        let mut send_iov = libc::iovec {
            iov_base: payload.as_ptr().cast_mut().cast(),
            iov_len: payload.len(),
        };
        let mut send_hdr: libc::msghdr = unsafe { std::mem::zeroed() };
        send_hdr.msg_iov = &mut send_iov;
        send_hdr.msg_iovlen = 1;
        let sent = unsafe { libc::sendmsg(fd0.raw(), &send_hdr, libc::MSG_NOSIGNAL) };
        if sent != 16 {
            let sname = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::SocketpairNonblock,
                syscall_name,
                observed,
                subchecks,
                format!("sendmsg failed: sent={sent} errno={sname}"),
            );
        }
        subchecks.push("sendmsg_16b".to_string());

        let r1 = unsafe { libc::recvmsg(fd1.raw(), &mut recv_hdr, 0) };
        if r1 != 6 || &recv_buf != b"012345" {
            return fail_probe(
                SyscallProbeKind::SocketpairNonblock,
                syscall_name,
                observed,
                subchecks,
                format!("short recvmsg mismatch: r1={r1}"),
            );
        }
        subchecks.push("recvmsg_short_io_6b".to_string());

        let mut rest_buf = [0u8; 16];
        let mut rest_iov = libc::iovec {
            iov_base: rest_buf.as_mut_ptr().cast(),
            iov_len: rest_buf.len(),
        };
        recv_hdr.msg_iov = &mut rest_iov;
        recv_hdr.msg_iovlen = 1;
        let r2 = unsafe { libc::recvmsg(fd1.raw(), &mut recv_hdr, 0) };
        if r2 != 10 || &rest_buf[..10] != b"6789abcdef" {
            return fail_probe(
                SyscallProbeKind::SocketpairNonblock,
                syscall_name,
                observed,
                subchecks,
                format!("remainder recvmsg mismatch: r2={r2}"),
            );
        }
        subchecks.push("recvmsg_remainder_10b".to_string());

        let r3 = unsafe { libc::recvmsg(fd1.raw(), &mut recv_hdr, 0) };
        if r3 != -1 || last_errno() != libc::EAGAIN {
            return fail_probe(
                SyscallProbeKind::SocketpairNonblock,
                syscall_name,
                observed,
                subchecks,
                "expected EAGAIN after draining socketpair",
            );
        }
        subchecks.push("recvmsg_post_drain_eagain".to_string());

        pass_probe(
            SyscallProbeKind::SocketpairNonblock,
            syscall_name,
            observed,
            subchecks,
            "socketpair nonblocking recvmsg/sendmsg EAGAIN and short-I/O semantics verified",
        )
    }

    pub fn probe_mmap_lifecycle(syscall_name: &str, contract: &KernelAbiContract) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        let ps = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if ps <= 0 {
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                format!("invalid page size from sysconf(_SC_PAGESIZE): {ps}"),
            );
        }
        let page_size = ps as usize;
        let map_len = page_size * 2;

        let ptr = unsafe {
            libc::mmap(
                ptr::null_mut(),
                map_len,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if ptr == libc::MAP_FAILED {
            let err = last_errno();
            let name = record_errno(&mut observed, err);
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                format!("mmap failed with {name}"),
            );
        }
        let mapping = OwnedMmap { ptr, len: map_len };
        if !(mapping.ptr as usize).is_multiple_of(page_size) {
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                "mmap returned non-page-aligned address",
            );
        }
        subchecks.push("mmap_page_aligned_anon".to_string());

        // Write sentinel byte to page 0 and page 1.
        unsafe {
            let slice = std::slice::from_raw_parts_mut(mapping.ptr.cast::<u8>(), map_len);
            slice[0] = 0xA5;
            slice[page_size] = 0x5A;
        }

        // Unaligned mprotect MUST fail with EINVAL.
        let unaligned_rc = unsafe {
            libc::mprotect(
                mapping.ptr.cast::<u8>().add(1).cast(),
                page_size,
                libc::PROT_READ,
            )
        };
        if unaligned_rc == 0 {
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                "unaligned mprotect unexpectedly succeeded",
            );
        }
        let err = last_errno();
        let err_name = record_errno(&mut observed, err);
        if err != libc::EINVAL {
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                format!("expected EINVAL on unaligned mprotect, got {err_name}"),
            );
        }
        if let Err(msg) = check_observed_errno_against_contract(contract, &["mprotect"], &err_name)
        {
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                msg,
            );
        }
        subchecks.push("mprotect_unaligned_einval".to_string());

        // Valid page-aligned mprotect -> RO -> RW.
        if unsafe { libc::mprotect(mapping.ptr, page_size, libc::PROT_READ) } != 0 {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                format!("mprotect PROT_READ failed with {name}"),
            );
        }
        if unsafe {
            libc::mprotect(
                mapping.ptr,
                page_size,
                libc::PROT_READ | libc::PROT_WRITE,
            )
        } != 0
        {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                format!("mprotect PROT_READ|PROT_WRITE failed with {name}"),
            );
        }
        subchecks.push("mprotect_ro_rw_cycle".to_string());

        // madvise(MADV_DONTNEED) on private anonymous page 0 must zero-fill on next read
        // while preserving page 1.
        if unsafe { libc::madvise(mapping.ptr, page_size, libc::MADV_DONTNEED) } != 0 {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                format!("madvise(MADV_DONTNEED) failed with {name}"),
            );
        }
        let (p0, p1) = unsafe {
            let slice = std::slice::from_raw_parts(mapping.ptr.cast::<u8>(), map_len);
            (slice[0], slice[page_size])
        };
        if p0 != 0 || p1 != 0x5A {
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                format!("madvise(MADV_DONTNEED) semantics mismatch: page0={p0:#x} page1={p1:#x}"),
            );
        }
        subchecks.push("madvise_dontneed_zero_fill".to_string());

        // Explicit munmap check.
        let unmap_ptr = mapping.ptr;
        std::mem::forget(mapping);
        if unsafe { libc::munmap(unmap_ptr, map_len) } != 0 {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::MmapLifecycle,
                syscall_name,
                observed,
                subchecks,
                format!("munmap failed with {name}"),
            );
        }
        subchecks.push("munmap_clean".to_string());

        pass_probe(
            SyscallProbeKind::MmapLifecycle,
            syscall_name,
            observed,
            subchecks,
            "mmap, mprotect (alignment + RO/RW), madvise(MADV_DONTNEED), and munmap lifecycle verified",
        )
    }

    pub fn probe_pread_pwrite(syscall_name: &str, contract: &KernelAbiContract) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        let fd = match create_unlinked_temp_file() {
            Ok(f) => f,
            Err(err) => {
                let name = record_errno(&mut observed, err);
                return fail_probe(
                    SyscallProbeKind::PreadPwrite,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("failed to create temporary file for pread/pwrite probe ({name})"),
                );
            }
        };

        let payload = *b"KERNEL_ABI_PREAD";
        let w = unsafe {
            libc::pwrite(
                fd.raw(),
                payload.as_ptr().cast(),
                payload.len(),
                4096,
            )
        };
        if w != payload.len() as isize {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::PreadPwrite,
                syscall_name,
                observed,
                subchecks,
                format!("pwrite at offset 4096 failed: rc={w} errno={name}"),
            );
        }

        // File offset must remain 0 after pwrite.
        let pos_after_pwrite = unsafe { libc::lseek(fd.raw(), 0, libc::SEEK_CUR) };
        if pos_after_pwrite != 0 {
            return fail_probe(
                SyscallProbeKind::PreadPwrite,
                syscall_name,
                observed,
                subchecks,
                format!("pwrite mutated file offset to {pos_after_pwrite}"),
            );
        }
        subchecks.push("pwrite_offset_invariant".to_string());

        let mut buf = [0u8; 16];
        let r = unsafe { libc::pread(fd.raw(), buf.as_mut_ptr().cast(), buf.len(), 4096) };
        if r != 16 || buf != payload {
            return fail_probe(
                SyscallProbeKind::PreadPwrite,
                syscall_name,
                observed,
                subchecks,
                format!("pread at offset 4096 mismatch: rc={r}"),
            );
        }
        let pos_after_pread = unsafe { libc::lseek(fd.raw(), 0, libc::SEEK_CUR) };
        if pos_after_pread != 0 {
            return fail_probe(
                SyscallProbeKind::PreadPwrite,
                syscall_name,
                observed,
                subchecks,
                format!("pread mutated file offset to {pos_after_pread}"),
            );
        }
        subchecks.push("pread_offset_invariant".to_string());

        // EOF past end of file returns 0.
        let r_eof = unsafe { libc::pread(fd.raw(), buf.as_mut_ptr().cast(), buf.len(), 8192) };
        if r_eof != 0 {
            return fail_probe(
                SyscallProbeKind::PreadPwrite,
                syscall_name,
                observed,
                subchecks,
                format!("expected EOF (0) at offset 8192, got {r_eof}"),
            );
        }
        subchecks.push("pread_eof_zero".to_string());

        // Negative offset must return EINVAL.
        let r_neg = unsafe { libc::pread(fd.raw(), buf.as_mut_ptr().cast(), buf.len(), -1) };
        if r_neg != -1 {
            return fail_probe(
                SyscallProbeKind::PreadPwrite,
                syscall_name,
                observed,
                subchecks,
                format!("expected EINVAL on negative pread offset, got {r_neg}"),
            );
        }
        let err = last_errno();
        let err_name = record_errno(&mut observed, err);
        if err != libc::EINVAL {
            return fail_probe(
                SyscallProbeKind::PreadPwrite,
                syscall_name,
                observed,
                subchecks,
                format!("expected EINVAL on negative pread offset, got {err_name}"),
            );
        }
        if let Err(msg) = check_observed_errno_against_contract(
            contract,
            &["pread64", "pwrite64"],
            &err_name,
        ) {
            return fail_probe(
                SyscallProbeKind::PreadPwrite,
                syscall_name,
                observed,
                subchecks,
                msg,
            );
        }
        subchecks.push("pread_negative_offset_einval".to_string());

        pass_probe(
            SyscallProbeKind::PreadPwrite,
            syscall_name,
            observed,
            subchecks,
            "pread64/pwrite64 offset invariance, EOF, and negative-offset EINVAL semantics verified",
        )
    }

    // ---- Linux io_uring UAPI definitions (exact kernel ABI layout) ----
    const IORING_OFF_SQ_RING: libc::off_t = 0;
    const IORING_OFF_CQ_RING: libc::off_t = 0x8000000;
    const IORING_OFF_SQES: libc::off_t = 0x10000000;
    const IORING_FEAT_SINGLE_MMAP: u32 = 1 << 0;
    const IORING_ENTER_GETEVENTS: u32 = 1 << 0;

    const IORING_OP_NOP: u8 = 0;
    const IORING_OP_POLL_ADD: u8 = 6;
    const IORING_OP_ASYNC_CANCEL: u8 = 14;
    const IORING_OP_READ: u8 = 22;

    #[repr(C)]
    #[derive(Default, Clone, Copy)]
    struct IoSqringOffsets {
        head: u32,
        tail: u32,
        ring_mask: u32,
        ring_entries: u32,
        flags: u32,
        dropped: u32,
        array: u32,
        resv1: u32,
        user_addr: u64,
    }

    #[repr(C)]
    #[derive(Default, Clone, Copy)]
    struct IoCqringOffsets {
        head: u32,
        tail: u32,
        ring_mask: u32,
        ring_entries: u32,
        overflow: u32,
        cqes: u32,
        flags: u32,
        resv1: u32,
        user_addr: u64,
    }

    #[repr(C)]
    #[derive(Default, Clone, Copy)]
    struct IoUringParams {
        sq_entries: u32,
        cq_entries: u32,
        flags: u32,
        sq_thread_cpu: u32,
        sq_thread_idle: u32,
        features: u32,
        wq_fd: u32,
        resv: [u32; 3],
        sq_off: IoSqringOffsets,
        cq_off: IoCqringOffsets,
    }

    #[repr(C)]
    #[derive(Default, Clone, Copy)]
    struct IoUringSqe {
        opcode: u8,
        flags: u8,
        ioprio: u16,
        fd: i32,
        off: u64,
        addr: u64,
        len: u32,
        op_flags: u32,
        user_data: u64,
        buf_index: u16,
        personality: u16,
        splice_fd_in: i32,
        pad2: [u64; 2],
    }

    #[repr(C)]
    #[derive(Default, Clone, Copy)]
    struct IoUringCqe {
        user_data: u64,
        res: i32,
        flags: u32,
    }

    pub fn probe_io_uring(syscall_name: &str, contract: &KernelAbiContract) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        // Compile-time ABI layout sanity checks.
        debug_assert_eq!(std::mem::size_of::<IoUringParams>(), 120);
        debug_assert_eq!(std::mem::size_of::<IoUringSqe>(), 64);
        debug_assert_eq!(std::mem::size_of::<IoUringCqe>(), 16);

        let mut params = IoUringParams::default();
        // SAFETY: `SYS_io_uring_setup` takes `(entries: u32, params: *mut IoUringParams)`.
        let raw_ring_fd = unsafe {
            libc::syscall(
                libc::SYS_io_uring_setup,
                8u32 as libc::c_uint,
                &mut params as *mut IoUringParams,
            )
        };
        if raw_ring_fd < 0 {
            let err = last_errno();
            let name = record_errno(&mut observed, err);
            if is_sandbox_block(err) {
                return sandbox_probe(
                    SyscallProbeKind::IoUring,
                    syscall_name,
                    observed,
                    subchecks,
                    format!(
                        "io_uring_setup returned {name} in restricted container/sandbox (pass --allow-sandbox-skip only for non-production sandboxed CI)"
                    ),
                );
            }
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!("io_uring_setup failed with {name}"),
            );
        }
        let ring_fd = OwnedFd(raw_ring_fd as libc::c_int);
        subchecks.push("io_uring_setup_entries_8".to_string());

        let sring_sz = params.sq_off.array as usize
            + (params.sq_entries as usize) * std::mem::size_of::<u32>();
        let cring_sz = params.cq_off.cqes as usize
            + (params.cq_entries as usize) * std::mem::size_of::<IoUringCqe>();
        let single_mmap = (params.features & IORING_FEAT_SINGLE_MMAP) != 0;
        let sq_map_sz = if single_mmap {
            sring_sz.max(cring_sz)
        } else {
            sring_sz
        };

        let sq_ptr = unsafe {
            libc::mmap(
                ptr::null_mut(),
                sq_map_sz,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_SHARED | libc::MAP_POPULATE,
                ring_fd.raw(),
                IORING_OFF_SQ_RING,
            )
        };
        if sq_ptr == libc::MAP_FAILED {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!("mmap(IORING_OFF_SQ_RING) failed with {name}"),
            );
        }
        let sq_map = OwnedMmap {
            ptr: sq_ptr,
            len: sq_map_sz,
        };

        let _cq_map_guard: Option<OwnedMmap>;
        let cq_ptr = if single_mmap {
            _cq_map_guard = None;
            sq_map.ptr
        } else {
            let p = unsafe {
                libc::mmap(
                    ptr::null_mut(),
                    cring_sz,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_SHARED | libc::MAP_POPULATE,
                    ring_fd.raw(),
                    IORING_OFF_CQ_RING,
                )
            };
            if p == libc::MAP_FAILED {
                let name = record_errno(&mut observed, last_errno());
                return fail_probe(
                    SyscallProbeKind::IoUring,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("mmap(IORING_OFF_CQ_RING) failed with {name}"),
                );
            }
            _cq_map_guard = Some(OwnedMmap {
                ptr: p,
                len: cring_sz,
            });
            p
        };

        let sqes_sz = (params.sq_entries as usize) * std::mem::size_of::<IoUringSqe>();
        let sqes_ptr = unsafe {
            libc::mmap(
                ptr::null_mut(),
                sqes_sz,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_SHARED | libc::MAP_POPULATE,
                ring_fd.raw(),
                IORING_OFF_SQES,
            )
        };
        if sqes_ptr == libc::MAP_FAILED {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!("mmap(IORING_OFF_SQES) failed with {name}"),
            );
        }
        let sqes_map = OwnedMmap {
            ptr: sqes_ptr,
            len: sqes_sz,
        };
        subchecks.push("io_uring_mmap_sq_cq_sqes".to_string());

        // Helper closures operating over the mapped SQ/CQ rings with explicit Acquire/Release barriers.
        let sq_tail_ptr =
            unsafe { sq_map.ptr.cast::<u8>().add(params.sq_off.tail as usize).cast::<AtomicU32>() };
        let sq_mask =
            unsafe { *sq_map.ptr.cast::<u8>().add(params.sq_off.ring_mask as usize).cast::<u32>() };
        let sq_array =
            unsafe { sq_map.ptr.cast::<u8>().add(params.sq_off.array as usize).cast::<u32>() };
        let sqes = sqes_map.ptr.cast::<IoUringSqe>();

        let cq_head_ptr =
            unsafe { cq_ptr.cast::<u8>().add(params.cq_off.head as usize).cast::<AtomicU32>() };
        let cq_tail_ptr =
            unsafe { cq_ptr.cast::<u8>().add(params.cq_off.tail as usize).cast::<AtomicU32>() };
        let cq_mask =
            unsafe { *cq_ptr.cast::<u8>().add(params.cq_off.ring_mask as usize).cast::<u32>() };
        let cqes =
            unsafe { cq_ptr.cast::<u8>().add(params.cq_off.cqes as usize).cast::<IoUringCqe>() };

        let push_sqe = |sqe: IoUringSqe| {
            // SAFETY: Single-threaded probe owning this ring; Release barrier publishes SQE before tail update.
            unsafe {
                let tail = (*sq_tail_ptr).load(Ordering::Relaxed);
                let idx = tail & sq_mask;
                *sqes.add(idx as usize) = sqe;
                *sq_array.add(idx as usize) = idx;
                (*sq_tail_ptr).store(tail.wrapping_add(1), Ordering::Release);
            }
        };

        let enter_ring = |to_submit: u32, min_complete: u32, flags: u32| -> Result<i64, i32> {
            loop {
                let rc = unsafe {
                    libc::syscall(
                        libc::SYS_io_uring_enter,
                        ring_fd.raw(),
                        to_submit,
                        min_complete,
                        flags,
                        ptr::null::<libc::c_void>(),
                        0usize,
                    )
                };
                if rc >= 0 {
                    return Ok(rc as i64);
                }
                let err = last_errno();
                if err == libc::EINTR {
                    continue;
                }
                return Err(err);
            }
        };

        let pop_cqe = || -> Option<IoUringCqe> {
            // SAFETY: Acquire load synchronizes with kernel's CQE write before tail advance.
            unsafe {
                let head = (*cq_head_ptr).load(Ordering::Relaxed);
                let tail = (*cq_tail_ptr).load(Ordering::Acquire);
                if head == tail {
                    return None;
                }
                let cqe = *cqes.add((head & cq_mask) as usize);
                (*cq_head_ptr).store(head.wrapping_add(1), Ordering::Release);
                Some(cqe)
            }
        };

        // ---- Sub-test 1: IORING_OP_NOP ----
        push_sqe(IoUringSqe {
            opcode: IORING_OP_NOP,
            user_data: 0x1001,
            ..Default::default()
        });
        if let Err(err) = enter_ring(1, 1, IORING_ENTER_GETEVENTS) {
            let name = record_errno(&mut observed, err);
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!("io_uring_enter(NOP) failed with {name}"),
            );
        }
        let Some(nop_cqe) = pop_cqe() else {
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                "io_uring NOP produced no CQE",
            );
        };
        if nop_cqe.user_data != 0x1001 || nop_cqe.res != 0 {
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!(
                    "io_uring NOP CQE mismatch: user_data={:#x} res={}",
                    nop_cqe.user_data, nop_cqe.res
                ),
            );
        }
        subchecks.push("io_uring_op_nop".to_string());

        // ---- Sub-test 2: IORING_OP_READ into pinned buffer ----
        let tmp_fd = match create_unlinked_temp_file() {
            Ok(f) => f,
            Err(err) => {
                let name = record_errno(&mut observed, err);
                return fail_probe(
                    SyscallProbeKind::IoUring,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("temp file creation for IORING_OP_READ failed with {name}"),
                );
            }
        };
        let expected_data = *b"IO_URING_READ_OK";
        let wr = unsafe {
            libc::pwrite(
                tmp_fd.raw(),
                expected_data.as_ptr().cast(),
                expected_data.len(),
                0,
            )
        };
        if wr != expected_data.len() as isize {
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                "failed to seed temp file for IORING_OP_READ",
            );
        }
        let mut pinned_read_buf = Box::new([0u8; 16]);
        push_sqe(IoUringSqe {
            opcode: IORING_OP_READ,
            fd: tmp_fd.raw(),
            off: 0,
            addr: pinned_read_buf.as_mut_ptr() as u64,
            len: pinned_read_buf.len() as u32,
            user_data: 0x1002,
            ..Default::default()
        });
        if let Err(err) = enter_ring(1, 1, IORING_ENTER_GETEVENTS) {
            let name = record_errno(&mut observed, err);
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!("io_uring_enter(READ) failed with {name}"),
            );
        }
        let Some(read_cqe) = pop_cqe() else {
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                "io_uring READ produced no CQE",
            );
        };
        if read_cqe.user_data != 0x1002
            || read_cqe.res != expected_data.len() as i32
            || *pinned_read_buf != expected_data
        {
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!(
                    "io_uring READ CQE/buffer mismatch: user_data={:#x} res={}",
                    read_cqe.user_data, read_cqe.res
                ),
            );
        }
        subchecks.push("io_uring_op_read".to_string());

        // ---- Sub-test 3: IORING_OP_POLL_ADD + IORING_OP_ASYNC_CANCEL -> ECANCELED ----
        let efd_raw = unsafe { libc::eventfd(0, libc::EFD_NONBLOCK | libc::EFD_CLOEXEC) };
        if efd_raw < 0 {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!("eventfd helper for IORING_OP_POLL_ADD failed with {name}"),
            );
        }
        let efd = OwnedFd(efd_raw);
        push_sqe(IoUringSqe {
            opcode: IORING_OP_POLL_ADD,
            fd: efd.raw(),
            op_flags: libc::POLLIN as u32,
            user_data: 0x2001,
            ..Default::default()
        });
        if let Err(err) = enter_ring(1, 0, 0) {
            let name = record_errno(&mut observed, err);
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!("io_uring_enter(POLL_ADD) failed with {name}"),
            );
        }
        push_sqe(IoUringSqe {
            opcode: IORING_OP_ASYNC_CANCEL,
            addr: 0x2001,
            user_data: 0x2002,
            ..Default::default()
        });
        if let Err(err) = enter_ring(1, 2, IORING_ENTER_GETEVENTS) {
            let name = record_errno(&mut observed, err);
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!("io_uring_enter(ASYNC_CANCEL) failed with {name}"),
            );
        }
        let mut poll_res: Option<i32> = None;
        let mut cancel_res: Option<i32> = None;
        for _ in 0..8 {
            if poll_res.is_some() && cancel_res.is_some() {
                break;
            }
            if let Some(cqe) = pop_cqe() {
                match cqe.user_data {
                    0x2001 => poll_res = Some(cqe.res),
                    0x2002 => cancel_res = Some(cqe.res),
                    other => {
                        return fail_probe(
                            SyscallProbeKind::IoUring,
                            syscall_name,
                            observed,
                            subchecks,
                            format!("unexpected CQE user_data={other:#x} during cancel test"),
                        );
                    }
                }
            } else {
                let _ = enter_ring(0, 1, IORING_ENTER_GETEVENTS);
            }
        }
        if cancel_res != Some(0) || poll_res != Some(-libc::ECANCELED) {
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                format!(
                    "io_uring POLL_ADD + ASYNC_CANCEL mismatch: cancel_res={cancel_res:?} poll_res={poll_res:?} (expected 0 and -ECANCELED)"
                ),
            );
        }
        let ecanceled_name = record_errno(&mut observed, libc::ECANCELED);
        if let Err(msg) =
            check_ring_completion_errno(contract, AsyncRingKind::IoUring, &ecanceled_name)
        {
            return fail_probe(
                SyscallProbeKind::IoUring,
                syscall_name,
                observed,
                subchecks,
                msg,
            );
        }
        subchecks.push("io_uring_poll_add_and_async_cancel_ecanceled".to_string());

        // ---- Sub-test 4: SQ/CQ ring wrap-around & memory barriers (> 2 * sq_entries) ----
        let total_wraps = (params.sq_entries as u64) * 3;
        for batch_start in (0..total_wraps).step_by(4) {
            let batch_len = ((total_wraps - batch_start).min(4)) as u32;
            for i in 0..batch_len {
                push_sqe(IoUringSqe {
                    opcode: IORING_OP_NOP,
                    user_data: 0x3000 + batch_start + (i as u64),
                    ..Default::default()
                });
            }
            if let Err(err) = enter_ring(batch_len, batch_len, IORING_ENTER_GETEVENTS) {
                let name = record_errno(&mut observed, err);
                return fail_probe(
                    SyscallProbeKind::IoUring,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("io_uring wrap-around batch failed with {name}"),
                );
            }
            let mut seen_in_batch = BTreeSet::new();
            for _ in 0..batch_len {
                let Some(cqe) = pop_cqe() else {
                    return fail_probe(
                        SyscallProbeKind::IoUring,
                        syscall_name,
                        observed,
                        subchecks,
                        "io_uring wrap-around lost CQE",
                    );
                };
                if cqe.res != 0 {
                    return fail_probe(
                        SyscallProbeKind::IoUring,
                        syscall_name,
                        observed,
                        subchecks,
                        format!("io_uring wrap-around NOP returned res={}", cqe.res),
                    );
                }
                seen_in_batch.insert(cqe.user_data);
            }
            if seen_in_batch.len() != batch_len as usize {
                return fail_probe(
                    SyscallProbeKind::IoUring,
                    syscall_name,
                    observed,
                    subchecks,
                    "io_uring wrap-around CQE user_data duplication/loss detected",
                );
            }
        }
        subchecks.push(format!("io_uring_sq_cq_wraparound_{total_wraps}_ops"));

        pass_probe(
            SyscallProbeKind::IoUring,
            syscall_name,
            observed,
            subchecks,
            "io_uring_setup, NOP, READ, POLL_ADD+ASYNC_CANCEL(ECANCELED), and SQ/CQ wrap-around barriers verified",
        )
    }

    // ---- Linux AIO UAPI definitions ----
    const IOCB_CMD_PREAD: u16 = 0;
    const IOCB_CMD_PWRITE: u16 = 1;

    #[repr(C)]
    #[derive(Default, Clone, Copy)]
    struct LinuxIocb {
        aio_data: u64,
        aio_key: u32,
        aio_rw_flags: i32,
        aio_lio_opcode: u16,
        aio_reqprio: i16,
        aio_fildes: u32,
        aio_buf: u64,
        aio_nbytes: u64,
        aio_offset: i64,
        aio_reserved2: u64,
        aio_flags: u32,
        aio_resfd: u32,
    }

    #[repr(C)]
    #[derive(Default, Clone, Copy)]
    struct LinuxIoEvent {
        data: u64,
        obj: u64,
        res: i64,
        res2: i64,
    }

    pub fn probe_linux_aio(syscall_name: &str, _contract: &KernelAbiContract) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        debug_assert_eq!(std::mem::size_of::<LinuxIocb>(), 64);
        debug_assert_eq!(std::mem::size_of::<LinuxIoEvent>(), 32);

        let mut ctx_id: libc::c_ulong = 0;
        let setup_rc = unsafe {
            libc::syscall(
                libc::SYS_io_setup,
                4u32 as libc::c_uint,
                &mut ctx_id as *mut libc::c_ulong,
            )
        };
        if setup_rc != 0 {
            let err = last_errno();
            let name = record_errno(&mut observed, err);
            if is_sandbox_block(err) {
                return sandbox_probe(
                    SyscallProbeKind::LinuxAio,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("io_setup blocked by sandbox ({name})"),
                );
            }
            return fail_probe(
                SyscallProbeKind::LinuxAio,
                syscall_name,
                observed,
                subchecks,
                format!("io_setup failed with {name}"),
            );
        }
        struct OwnedAioCtx(libc::c_ulong);
        impl Drop for OwnedAioCtx {
            fn drop(&mut self) {
                unsafe {
                    libc::syscall(libc::SYS_io_destroy, self.0);
                }
            }
        }
        let ctx = OwnedAioCtx(ctx_id);
        subchecks.push("io_setup_4".to_string());

        let fd = match create_unlinked_temp_file() {
            Ok(f) => f,
            Err(err) => {
                let name = record_errno(&mut observed, err);
                return fail_probe(
                    SyscallProbeKind::LinuxAio,
                    syscall_name,
                    observed,
                    subchecks,
                    format!("temp file creation for linux_aio failed with {name}"),
                );
            }
        };

        let write_buf = Box::new(*b"LINUX_AIO_OK_123");
        let mut write_cb = LinuxIocb {
            aio_data: 0xA101,
            aio_lio_opcode: IOCB_CMD_PWRITE,
            aio_fildes: fd.raw() as u32,
            aio_buf: write_buf.as_ptr() as u64,
            aio_nbytes: write_buf.len() as u64,
            aio_offset: 0,
            ..Default::default()
        };
        let mut cb_ptrs = [&mut write_cb as *mut LinuxIocb];
        let sub_rc = unsafe {
            libc::syscall(
                libc::SYS_io_submit,
                ctx.0,
                1i64,
                cb_ptrs.as_mut_ptr(),
            )
        };
        if sub_rc != 1 {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::LinuxAio,
                syscall_name,
                observed,
                subchecks,
                format!("io_submit(PWRITE) failed: rc={sub_rc} errno={name}"),
            );
        }
        let mut ev = LinuxIoEvent::default();
        let get_rc = unsafe {
            libc::syscall(
                libc::SYS_io_getevents,
                ctx.0,
                1i64,
                1i64,
                &mut ev as *mut LinuxIoEvent,
                ptr::null::<libc::timespec>(),
            )
        };
        if get_rc != 1 || ev.data != 0xA101 || ev.res != 16 {
            return fail_probe(
                SyscallProbeKind::LinuxAio,
                syscall_name,
                observed,
                subchecks,
                format!(
                    "io_getevents(PWRITE) mismatch: rc={get_rc} data={:#x} res={}",
                    ev.data, ev.res
                ),
            );
        }
        subchecks.push("linux_aio_pwrite_roundtrip".to_string());

        let mut read_buf = Box::new([0u8; 16]);
        let mut read_cb = LinuxIocb {
            aio_data: 0xA102,
            aio_lio_opcode: IOCB_CMD_PREAD,
            aio_fildes: fd.raw() as u32,
            aio_buf: read_buf.as_mut_ptr() as u64,
            aio_nbytes: read_buf.len() as u64,
            aio_offset: 0,
            ..Default::default()
        };
        let mut rcb_ptrs = [&mut read_cb as *mut LinuxIocb];
        let rsub_rc = unsafe {
            libc::syscall(
                libc::SYS_io_submit,
                ctx.0,
                1i64,
                rcb_ptrs.as_mut_ptr(),
            )
        };
        if rsub_rc != 1 {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::LinuxAio,
                syscall_name,
                observed,
                subchecks,
                format!("io_submit(PREAD) failed: rc={rsub_rc} errno={name}"),
            );
        }
        let mut rev = LinuxIoEvent::default();
        let rget_rc = unsafe {
            libc::syscall(
                libc::SYS_io_getevents,
                ctx.0,
                1i64,
                1i64,
                &mut rev as *mut LinuxIoEvent,
                ptr::null::<libc::timespec>(),
            )
        };
        if rget_rc != 1 || rev.data != 0xA102 || rev.res != 16 || *read_buf != *write_buf {
            return fail_probe(
                SyscallProbeKind::LinuxAio,
                syscall_name,
                observed,
                subchecks,
                format!(
                    "io_getevents(PREAD) mismatch: rc={rget_rc} data={:#x} res={}",
                    rev.data, rev.res
                ),
            );
        }
        subchecks.push("linux_aio_pread_roundtrip".to_string());

        pass_probe(
            SyscallProbeKind::LinuxAio,
            syscall_name,
            observed,
            subchecks,
            "linux_aio io_setup, io_submit(PWRITE/PREAD), io_getevents, and io_destroy verified",
        )
    }

    pub fn probe_futex(syscall_name: &str, contract: &KernelAbiContract) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        const FUTEX_WAIT_PRIVATE: libc::c_int = libc::FUTEX_WAIT | libc::FUTEX_PRIVATE_FLAG;
        const FUTEX_WAKE_PRIVATE: libc::c_int = libc::FUTEX_WAKE | libc::FUTEX_PRIVATE_FLAG;

        let word = AtomicU32::new(7);
        let rc = unsafe {
            libc::syscall(
                libc::SYS_futex,
                &word as *const AtomicU32,
                FUTEX_WAIT_PRIVATE,
                8u32, // deliberately != 7 -> must immediately return EAGAIN
                ptr::null::<libc::timespec>(),
                ptr::null::<u32>(),
                0u32,
            )
        };
        if rc != -1 {
            return fail_probe(
                SyscallProbeKind::Futex,
                syscall_name,
                observed,
                subchecks,
                format!("expected EAGAIN on FUTEX_WAIT_PRIVATE mismatch, got rc={rc}"),
            );
        }
        let err = last_errno();
        let err_name = record_errno(&mut observed, err);
        if err != libc::EAGAIN {
            return fail_probe(
                SyscallProbeKind::Futex,
                syscall_name,
                observed,
                subchecks,
                format!("expected EAGAIN on FUTEX_WAIT_PRIVATE mismatch, got {err_name}"),
            );
        }
        if let Err(msg) = check_observed_errno_against_contract(contract, &["futex"], &err_name) {
            return fail_probe(
                SyscallProbeKind::Futex,
                syscall_name,
                observed,
                subchecks,
                msg,
            );
        }
        subchecks.push("futex_wait_private_mismatch_eagain".to_string());

        let wrc = unsafe {
            libc::syscall(
                libc::SYS_futex,
                &word as *const AtomicU32,
                FUTEX_WAKE_PRIVATE,
                1u32,
                ptr::null::<libc::timespec>(),
                ptr::null::<u32>(),
                0u32,
            )
        };
        if wrc != 0 {
            return fail_probe(
                SyscallProbeKind::Futex,
                syscall_name,
                observed,
                subchecks,
                format!("expected 0 woken waiters from FUTEX_WAKE_PRIVATE, got {wrc}"),
            );
        }
        subchecks.push("futex_wake_private_zero_waiters".to_string());

        pass_probe(
            SyscallProbeKind::Futex,
            syscall_name,
            observed,
            subchecks,
            "futex FUTEX_WAIT_PRIVATE EAGAIN and FUTEX_WAKE_PRIVATE semantics verified",
        )
    }

    pub fn probe_clock_gettime(syscall_name: &str, _contract: &KernelAbiContract) -> ProbeResult {
        let mut observed = BTreeSet::new();
        let mut subchecks = Vec::new();

        let mut t1 = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        let mut t2 = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut t1) } != 0
            || unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut t2) } != 0
        {
            let name = record_errno(&mut observed, last_errno());
            return fail_probe(
                SyscallProbeKind::ClockGettime,
                syscall_name,
                observed,
                subchecks,
                format!("clock_gettime(CLOCK_MONOTONIC) failed with {name}"),
            );
        }
        let non_decreasing = (t2.tv_sec, t2.tv_nsec) >= (t1.tv_sec, t1.tv_nsec);
        if !non_decreasing {
            return fail_probe(
                SyscallProbeKind::ClockGettime,
                syscall_name,
                observed,
                subchecks,
                "CLOCK_MONOTONIC moved backward between consecutive calls",
            );
        }
        subchecks.push("clock_monotonic_non_decreasing".to_string());

        pass_probe(
            SyscallProbeKind::ClockGettime,
            syscall_name,
            observed,
            subchecks,
            "clock_gettime(CLOCK_MONOTONIC) monotonicity verified",
        )
    }
}
