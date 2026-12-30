//! End-to-end CLI tests for `contracts cpp verify-binary` (#599).
//!
//! Compiles a real synthetic C++ shared library (`libws6helper.so`) and linked PIE
//! executable with instantiated C++ templates via `clang++`, pins all `DT_NEEDED`
//! `.so` digests and a live WS-2 `KernelConformanceReceipt`, and exercises the
//! positive control plus every fail-closed negative control.

use contracts_boundaries::deployment::{
    parse_deployment_manifest_toml, DeploymentManifest, LibraryTrustStatus,
};
use contracts_boundaries::kernel_abi::{
    parse_kernel_abi_contract_toml, run_conformance_check, ConformanceOptions,
};
use contracts_cli::run_with_io;
use contracts_exec::linked::{
    inspect_linked_elf64_binary, verify_binary_deployment_certificate,
    verify_binary_deployment_certificate_fingerprint, BinaryDeploymentCertificate,
};
use contracts_schema::{atomic_write_json, sha256_bytes, sha256_file, ExitCode};
use serde_json::json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

fn clangxx_available() -> Option<String> {
    let out = Command::new("clang++").arg("--version").output().ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let first_line = text.lines().next()?.trim().to_string();
    Some(first_line)
}

fn find_system_so(soname: &str, extra_dir: &Path) -> PathBuf {
    let candidate = extra_dir.join(soname);
    if candidate.exists() {
        return candidate;
    }
    for dir in [
        "/lib64",
        "/usr/lib64",
        "/lib/x86_64-linux-gnu",
        "/usr/lib/x86_64-linux-gnu",
        "/lib/aarch64-linux-gnu",
        "/usr/lib/aarch64-linux-gnu",
    ] {
        let p = Path::new(dir).join(soname);
        if p.exists() {
            return p;
        }
    }
    panic!("could not locate DT_NEEDED library `{soname}` on system");
}

fn sha256_followed(path: &Path) -> String {
    let canonical = fs::canonicalize(path).expect("canonicalize so");
    let bytes = fs::read(&canonical).expect("read so");
    sha256_bytes(&bytes)
}

struct ManifestParams<'a> {
    arch: &'a str,
    compiler_version: &'a str,
    build_flags: &'a [&'a str],
    kernel_release: &'a str,
    kernel_build_id: Option<&'a str>,
    receipt_rel: &'a str,
    receipt_sha: &'a str,
    libs: &'a [(String, PathBuf, String, LibraryTrustStatus)],
}

fn write_manifest(path: &Path, p: &ManifestParams<'_>) -> String {
    let flags_toml = p
        .build_flags
        .iter()
        .map(|f| format!("{f:?}"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut out = format!(
        r#"schema_version = 1
kind = "deployment-manifest"
repository = "synthetic/ws6-demo"
target_arch = "{arch}"
build_profile = "c++23-release"
build_flags = [{flags_toml}]
eliminated_unexamined_boundaries = [
    "unexamined/architectures-and-compilers",
    "unexamined/optional-build-modes-and-features",
]

[compiler]
name = "clang++"
version = {compiler_version:?}

[platform]
aws_ami_id = "ami-0123456789abcdef0"
os_name = "Linux Container Toolchain"
kernel_release = {kernel_release:?}
kernel_conformance_receipt = {receipt_rel:?}
kernel_conformance_receipt_sha256 = {receipt_sha:?}
"#,
        arch = p.arch,
        compiler_version = p.compiler_version,
        kernel_release = p.kernel_release,
        receipt_rel = p.receipt_rel,
        receipt_sha = p.receipt_sha,
    );
    if let Some(bid) = p.kernel_build_id {
        out.push_str(&format!("kernel_build_id = {bid:?}\n"));
    }
    for (soname, lib_path, sha, trust) in p.libs {
        out.push_str(&format!(
            r#"
[[linked_libraries]]
soname = {soname:?}
path = {:?}
elf_sha256 = {sha:?}
trust_status = {:?}
"#,
            lib_path.display().to_string(),
            trust.as_str()
        ));
    }
    fs::write(path, &out).expect("write manifest");
    out
}

#[test]
fn verify_binary_positive_and_fail_closed_negative_controls() {
    let Some(clang_version_line) = clangxx_available() else {
        eprintln!("skipping real clang++ ELF test: clang++ not in PATH");
        return;
    };

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();

    // 1. Compile a real shared library (`libws6helper.so`) with explicit SONAME.
    let helper_src = root.join("helper.cc");
    fs::write(
        &helper_src,
        r#"
extern "C" int ws6_helper_add(int a, int b) noexcept {
    return a + b;
}
"#,
    )
    .unwrap();
    let helper_so = root.join("libws6helper.so");
    let status = Command::new("clang++")
        .args([
            "-std=gnu++23",
            "-O2",
            "-fPIC",
            "-shared",
            "-Wl,-soname,libws6helper.so",
        ])
        .arg(&helper_src)
        .arg("-o")
        .arg(&helper_so)
        .status()
        .expect("run clang++ for shared library");
    assert!(status.success(), "building libws6helper.so failed");

    // 2. Compile a real PIE executable with instantiated C++ templates + DWARF command line.
    let app_src = root.join("app.cc");
    fs::write(
        &app_src,
        r#"
#include <cstdint>

extern "C" int ws6_helper_add(int a, int b) noexcept;

namespace ws6_demo {

template <typename T>
__attribute__((noinline)) T bounded_accumulate(T x, T y) noexcept {
    return x + y;
}

template <typename T>
__attribute__((always_inline)) inline T double_value(T x) noexcept {
    return x + x;
}

} // namespace ws6_demo

int main() {
    int sum = ws6_demo::bounded_accumulate<int>(20, 22);
    int doubled = ws6_demo::double_value<int>(sum);
    return ws6_helper_add(doubled, -84);
}
"#,
    )
    .unwrap();

    let app_bin = root.join("ws6_app");
    let build_flags = [
        "-std=gnu++23",
        "-O2",
        "-g",
        "-grecord-command-line",
        "-fPIE",
        "-pie",
    ];
    let status = Command::new("clang++")
        .args(build_flags)
        .arg(&app_src)
        .arg(format!("-L{}", root.display()))
        .arg(format!("-Wl,-rpath,{}", root.display()))
        .arg("-lws6helper")
        .arg("-o")
        .arg(&app_bin)
        .status()
        .expect("run clang++ for PIE binary");
    assert!(status.success(), "building ws6_app failed");

    // 3. Inspect real ELF64 binary to gather exact DT_NEEDED libraries and instantiated symbol.
    let app_bytes = fs::read(&app_bin).unwrap();
    let elf = inspect_linked_elf64_binary(&app_bytes).expect("inspect ws6_app ELF64");
    assert!(elf.is_pie);
    assert!(elf.dt_needed.iter().any(|s| s == "libws6helper.so"));
    let template_symbol = elf
        .defined_text_functions
        .keys()
        .find(|k| k.contains("bounded_accumulate"))
        .expect("instantiated template symbol in .text")
        .clone();

    let mut pinned_libs = Vec::new();
    for soname in &elf.dt_needed {
        let so_path = find_system_so(soname, root);
        let so_sha = sha256_followed(&so_path);
        let trust = if soname == "libws6helper.so" {
            LibraryTrustStatus::ComposedVerified
        } else {
            LibraryTrustStatus::PinnedTcb
        };
        pinned_libs.push((soname.clone(), so_path, so_sha, trust));
    }

    // 4. Generate a real live WS-2 KernelConformanceReceipt.
    let arch = if elf.machine == 62 { "x86_64" } else { "aarch64" };
    let kernel_contract_toml = format!(
        r#"
schema_version = 1
kind = "kernel-abi-contract"
target_os = "linux"
target_arch = "{arch}"

[[syscalls]]
name = "clock_gettime"
nr_x86_64 = 228
nr_aarch64 = 113
preconditions = ["valid clockid"]
postconditions = ["returns 0"]
allowed_errnos = ["EFAULT", "EINVAL"]
probe = "clock_gettime"
"#
    );
    let kernel_contract = parse_kernel_abi_contract_toml(&kernel_contract_toml).unwrap();
    let kernel_receipt = run_conformance_check(
        &kernel_contract,
        &ConformanceOptions {
            allow_sandbox_skip: true,
        },
    )
    .expect("live WS-2 kernel receipt");
    assert!(kernel_receipt.passed);
    let receipt_path = root.join("kernel-conformance-receipt.json");
    atomic_write_json(&receipt_path, &kernel_receipt).unwrap();
    let receipt_sha = sha256_file(&receipt_path).unwrap();

    // 5. Write valid deployment-manifest.toml and scoped-evidence.json (Snapshot format).
    let manifest_path = root.join("deployment-manifest.toml");
    let manifest_raw = write_manifest(
        &manifest_path,
        &ManifestParams {
            arch,
            compiler_version: &clang_version_line,
            build_flags: &build_flags,
            kernel_release: &kernel_receipt.kernel_release,
            kernel_build_id: kernel_receipt.kernel_build_id.as_deref(),
            receipt_rel: "kernel-conformance-receipt.json",
            receipt_sha: &receipt_sha,
            libs: &pinned_libs,
        },
    );
    let parsed_manifest: DeploymentManifest =
        parse_deployment_manifest_toml(&manifest_raw).unwrap();

    let dummy_sym_sha = sha256_bytes(template_symbol.as_bytes());
    let scoped_path = root.join("scoped-evidence.json");
    let scoped_snapshot = json!({
        "schema_version": 1,
        "context_sha256": sha256_bytes(b"ws6-ctx"),
        "evidence": {
            "m2_witnesses": [
                [
                    {
                        "profile_id": "c++23-release",
                        "target_id": "ws6_demo::bounded_accumulate<int>",
                        "symbol_binding_kind": "direct-elf-symbol",
                        "elf_symbol_name": template_symbol,
                        "elf_symbol_sha256": dummy_sym_sha
                    },
                    {"kind": "fact"}
                ],
                [
                    {
                        "profile_id": "c++23-release",
                        "target_id": "ws6_demo::double_value<int>",
                        "symbol_binding_kind": "inlined-dwarf-subprogram"
                    },
                    {"kind": "fact"}
                ]
            ]
        }
    });
    atomic_write_json(&scoped_path, &scoped_snapshot).unwrap();

    // === POSITIVE CONTROL ===
    let cert_out = root.join("binary-deployment-certificate.json");
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let exit = run_with_io(
        [
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "cpp",
            "verify-binary",
            "--binary",
            app_bin.to_str().unwrap(),
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--scoped-evidence",
            scoped_path.to_str().unwrap(),
            "--kernel-receipt",
            receipt_path.to_str().unwrap(),
            "--output",
            cert_out.to_str().unwrap(),
            "--json",
        ],
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(
        exit,
        ExitCode::Pass,
        "positive control failed!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&stdout),
        String::from_utf8_lossy(&stderr)
    );
    let cert: BinaryDeploymentCertificate =
        serde_json::from_slice(&stdout).expect("valid certificate JSON");
    assert!(cert.passed);
    assert!(cert.can_link_passed);
    assert!(!cert.unconditional_proved, "WS-0: TCB/kernel boundaries remain");
    assert!(!cert.progress_discharged_by_safety);
    assert!(cert.binary.recorded_build_flags_verified);
    assert_eq!(cert.linked_target_count, 2);
    assert_eq!(cert.direct_elf_symbol_count, 1);
    assert_eq!(cert.inlined_dwarf_subprogram_count, 1);
    assert_eq!(cert.uninstantiated_template_unit_count, 0);
    assert_eq!(
        cert.eliminated_unexamined_boundaries,
        vec![
            "unexamined/architectures-and-compilers".to_string(),
            "unexamined/optional-build-modes-and-features".to_string()
        ]
    );
    assert!(verify_binary_deployment_certificate_fingerprint(&cert));
    verify_binary_deployment_certificate(&cert, &parsed_manifest).expect("cert matches manifest");
    assert!(cert_out.exists());

    // Tampered certificate JSON fails fingerprint check.
    let mut forged_cert = cert.clone();
    forged_cert.unconditional_proved = true;
    assert!(!verify_binary_deployment_certificate_fingerprint(&forged_cert));

    // === NEGATIVE CONTROL 1: 1-byte tamper in linked .so fails closed ===
    let orig_helper_bytes = fs::read(&helper_so).unwrap();
    let mut tampered_helper_bytes = orig_helper_bytes.clone();
    let last_idx = tampered_helper_bytes.len() - 1;
    tampered_helper_bytes[last_idx] ^= 0x01;
    fs::write(&helper_so, &tampered_helper_bytes).unwrap();

    stdout.clear();
    stderr.clear();
    let exit = run_with_io(
        [
            "contracts",
            "cpp",
            "verify-binary",
            "--binary",
            app_bin.to_str().unwrap(),
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--scoped-evidence",
            scoped_path.to_str().unwrap(),
            "--json",
        ],
        &mut stdout,
        &mut stderr,
    );
    // Restore original helper .so immediately for subsequent controls.
    fs::write(&helper_so, &orig_helper_bytes).unwrap();
    assert_eq!(exit, ExitCode::GateFailed, "1-byte .so tamper must fail closed");
    let nc1: BinaryDeploymentCertificate = serde_json::from_slice(&stdout).unwrap();
    assert!(!nc1.passed);
    assert!(!nc1.can_link_passed);
    assert!(nc1.eliminated_unexamined_boundaries.is_empty());
    assert!(
        nc1.violations.iter().any(|v| v.code == "library_sha256_mismatch"),
        "violations={:?}",
        nc1.violations
    );

    // === NEGATIVE CONTROL 2: undeclared DT_NEEDED shared library fails closed ===
    let libs_missing_helper: Vec<_> = pinned_libs
        .iter()
        .filter(|(s, _, _, _)| s != "libws6helper.so")
        .cloned()
        .collect();
    let manifest_missing_so = root.join("manifest-missing-so.toml");
    write_manifest(
        &manifest_missing_so,
        &ManifestParams {
            arch,
            compiler_version: &clang_version_line,
            build_flags: &build_flags,
            kernel_release: &kernel_receipt.kernel_release,
            kernel_build_id: kernel_receipt.kernel_build_id.as_deref(),
            receipt_rel: "kernel-conformance-receipt.json",
            receipt_sha: &receipt_sha,
            libs: &libs_missing_helper,
        },
    );
    stdout.clear();
    stderr.clear();
    let exit = run_with_io(
        [
            "contracts",
            "cpp",
            "verify-binary",
            "--binary",
            app_bin.to_str().unwrap(),
            "--manifest",
            manifest_missing_so.to_str().unwrap(),
            "--scoped-evidence",
            scoped_path.to_str().unwrap(),
            "--json",
        ],
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(exit, ExitCode::GateFailed, "undeclared DT_NEEDED must fail closed");
    let nc2: BinaryDeploymentCertificate = serde_json::from_slice(&stdout).unwrap();
    assert!(!nc2.passed);
    assert!(!nc2.can_link_passed);
    assert!(
        nc2.violations.iter().any(|v| v.code == "undeclared_dt_needed"),
        "violations={:?}",
        nc2.violations
    );

    // === NEGATIVE CONTROL 3a: modified compiler flag fails closed ===
    let modified_flags = [
        "-std=gnu++23",
        "-O3", // modified from -O2!
        "-g",
        "-grecord-command-line",
        "-fPIE",
        "-pie",
    ];
    let manifest_bad_flag = root.join("manifest-bad-flag.toml");
    let bad_flag_raw = write_manifest(
        &manifest_bad_flag,
        &ManifestParams {
            arch,
            compiler_version: &clang_version_line,
            build_flags: &modified_flags,
            kernel_release: &kernel_receipt.kernel_release,
            kernel_build_id: kernel_receipt.kernel_build_id.as_deref(),
            receipt_rel: "kernel-conformance-receipt.json",
            receipt_sha: &receipt_sha,
            libs: &pinned_libs,
        },
    );
    let bad_flag_manifest = parse_deployment_manifest_toml(&bad_flag_raw).unwrap();
    assert!(
        verify_binary_deployment_certificate(&cert, &bad_flag_manifest).is_err(),
        "modified compiler flag must invalidate prior certificate"
    );
    stdout.clear();
    stderr.clear();
    let exit = run_with_io(
        [
            "contracts",
            "cpp",
            "verify-binary",
            "--binary",
            app_bin.to_str().unwrap(),
            "--manifest",
            manifest_bad_flag.to_str().unwrap(),
            "--scoped-evidence",
            scoped_path.to_str().unwrap(),
            "--json",
        ],
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(exit, ExitCode::GateFailed, "modified compiler flag must fail closed");
    let nc3a: BinaryDeploymentCertificate = serde_json::from_slice(&stdout).unwrap();
    assert!(!nc3a.passed);
    assert!(
        nc3a.violations.iter().any(|v| v.code == "compiler_flag_mismatch"),
        "violations={:?}",
        nc3a.violations
    );

    // === NEGATIVE CONTROL 3b: tampered kernel_conformance_receipt fails closed ===
    let tampered_receipt_path = root.join("tampered-kernel-receipt.json");
    let mut tampered_receipt = kernel_receipt.clone();
    tampered_receipt.kernel_version.push_str(" tampered");
    atomic_write_json(&tampered_receipt_path, &tampered_receipt).unwrap();
    stdout.clear();
    stderr.clear();
    let exit = run_with_io(
        [
            "contracts",
            "cpp",
            "verify-binary",
            "--binary",
            app_bin.to_str().unwrap(),
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--scoped-evidence",
            scoped_path.to_str().unwrap(),
            "--kernel-receipt",
            tampered_receipt_path.to_str().unwrap(),
            "--json",
        ],
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(exit, ExitCode::GateFailed, "tampered kernel receipt must fail closed");
    let nc3b: BinaryDeploymentCertificate = serde_json::from_slice(&stdout).unwrap();
    assert!(!nc3b.passed);
    assert!(
        nc3b.violations
            .iter()
            .any(|v| v.code == "kernel_receipt_sha256_mismatch"
                || v.code == "kernel_receipt_fingerprint_invalid"),
        "violations={:?}",
        nc3b.violations
    );

    // === NEGATIVE CONTROL 4: uninstantiated-template-unit target fails closed ===
    let scoped_with_uninstantiated = root.join("scoped-uninstantiated.json");
    let bad_scoped = json!({
        "targets": [
            {
                "target_id": "ws6_demo::bounded_accumulate<int>",
                "profile_id": "c++23-release",
                "symbol_binding_kind": "direct-elf-symbol",
                "elf_symbol_name": template_symbol,
                "elf_symbol_sha256": dummy_sym_sha
            },
            {
                "target_id": "ws6_demo::unused_template<double>",
                "profile_id": "c++23-release",
                "symbol_binding_kind": "uninstantiated-template-unit"
            }
        ]
    });
    atomic_write_json(&scoped_with_uninstantiated, &bad_scoped).unwrap();
    stdout.clear();
    stderr.clear();
    let exit = run_with_io(
        [
            "contracts",
            "cpp",
            "verify-binary",
            "--binary",
            app_bin.to_str().unwrap(),
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--scoped-evidence",
            scoped_with_uninstantiated.to_str().unwrap(),
            "--json",
        ],
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(
        exit,
        ExitCode::GateFailed,
        "uninstantiated-template-unit must fail closed"
    );
    let nc4: BinaryDeploymentCertificate = serde_json::from_slice(&stdout).unwrap();
    assert!(!nc4.passed);
    assert_eq!(nc4.uninstantiated_template_unit_count, 1);
    assert!(
        nc4.violations
            .iter()
            .any(|v| v.code == "uninstantiated_template_unit_forbidden"),
        "violations={:?}",
        nc4.violations
    );

    // === NEGATIVE CONTROL 5: missing claimed direct-elf-symbol fails closed ===
    let scoped_missing_sym = root.join("scoped-missing-sym.json");
    let missing_sym_scoped = json!({
        "targets": [
            {
                "target_id": "ws6_demo::ghost_function",
                "profile_id": "c++23-release",
                "symbol_binding_kind": "direct-elf-symbol",
                "elf_symbol_name": "_ZN8ws6_demo14ghost_functionEv",
                "elf_symbol_sha256": dummy_sym_sha
            }
        ]
    });
    atomic_write_json(&scoped_missing_sym, &missing_sym_scoped).unwrap();
    stdout.clear();
    stderr.clear();
    let exit = run_with_io(
        [
            "contracts",
            "cpp",
            "verify-binary",
            "--binary",
            app_bin.to_str().unwrap(),
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--scoped-evidence",
            scoped_missing_sym.to_str().unwrap(),
            "--json",
        ],
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(
        exit,
        ExitCode::GateFailed,
        "missing ELF symbol in linked binary must fail closed"
    );
    let nc5: BinaryDeploymentCertificate = serde_json::from_slice(&stdout).unwrap();
    assert!(!nc5.passed);
    assert!(
        nc5.violations
            .iter()
            .any(|v| v.code == "missing_linked_elf_symbol"),
        "violations={:?}",
        nc5.violations
    );
}
