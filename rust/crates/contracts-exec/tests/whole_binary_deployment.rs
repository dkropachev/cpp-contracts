//! Integration tests for `contracts_exec::linked` whole-binary ELF64 verification (#599):
//! compressed DWARF `-gz` flag verification, `ET_EXEC` (`-no-pie`), static archive `.a`
//! pinning, arch mismatch, compiler version mismatch, and fabricated inlined-DWARF rejection.

use contracts_boundaries::deployment::LibraryTrustStatus;
use contracts_exec::linked::{
    inspect_linked_elf64_binary, verify_linked_binary_deployment, BinaryDeploymentVerifyOptions,
};
use contracts_schema::{atomic_write_json, sha256_bytes};
use serde_json::json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

fn clangxx_version_line() -> Option<String> {
    let out = Command::new("clang++").arg("--version").output().ok()?;
    if !out.status.success() {
        return None;
    }
    Some(
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .next()?
            .trim()
            .to_string(),
    )
}

fn locate_so(soname: &str) -> PathBuf {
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
    panic!("cannot locate `{soname}`");
}

fn sha256_followed(path: &Path) -> String {
    let canonical = fs::canonicalize(path).unwrap();
    sha256_bytes(&fs::read(canonical).unwrap())
}

#[test]
fn compressed_dwarf_gz_static_archive_and_negative_controls() {
    let Some(clang_ver) = clangxx_version_line() else {
        eprintln!("skipping real clang++ test: clang++ not in PATH");
        return;
    };

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();

    // Build a real static archive `libunit.a`.
    let unit_src = root.join("unit.cc");
    let unit_obj = root.join("unit.o");
    let unit_archive = root.join("libunit.a");
    fs::write(
        &unit_src,
        "extern \"C\" int unit_compute(int x) noexcept { return x * 2; }\n",
    )
    .unwrap();
    assert!(Command::new("clang++")
        .args(["-std=gnu++23", "-O2", "-c"])
        .arg(&unit_src)
        .arg("-o")
        .arg(&unit_obj)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("ar")
        .args(["rcs"])
        .arg(&unit_archive)
        .arg(&unit_obj)
        .status()
        .unwrap()
        .success());
    let archive_sha = sha256_followed(&unit_archive);

    // Build a real PIE executable with `-gz` compressed DWARF + `-grecord-command-line`.
    let main_src = root.join("main.cc");
    fs::write(
        &main_src,
        r#"
extern "C" int unit_compute(int x) noexcept;
template <typename T>
__attribute__((noinline)) T wrap_call(T v) noexcept { return unit_compute(v); }
int main() { return wrap_call<int>(21) - 42; }
"#,
    )
    .unwrap();
    let bin_path = root.join("gz_app");
    let flags = [
        "-std=gnu++23",
        "-O2",
        "-g",
        "-gz=zlib",
        "-grecord-command-line",
        "-fPIE",
        "-pie",
    ];
    assert!(Command::new("clang++")
        .args(flags)
        .arg(&main_src)
        .arg(&unit_archive)
        .arg("-o")
        .arg(&bin_path)
        .status()
        .unwrap()
        .success());

    let elf = inspect_linked_elf64_binary(&fs::read(&bin_path).unwrap()).unwrap();
    assert!(
        !elf.recorded_compiler_command_lines.is_empty(),
        "expected zlib-compressed .debug_str command line to be decoded"
    );
    let arch = if elf.machine == 62 { "x86_64" } else { "aarch64" };
    let wrong_arch = if arch == "x86_64" { "aarch64" } else { "x86_64" };

    let mut libs_toml = String::new();
    for soname in &elf.dt_needed {
        let p = locate_so(soname);
        let sha = sha256_followed(&p);
        libs_toml.push_str(&format!(
            r#"
[[linked_libraries]]
soname = {soname:?}
path = {:?}
elf_sha256 = {sha:?}
trust_status = {:?}
"#,
            p.display().to_string(),
            LibraryTrustStatus::PinnedTcb.as_str()
        ));
    }

    let make_manifest = |target_arch: &str, compiler_ver: &str, arch_sha: &str| {
        format!(
            r#"schema_version = 1
kind = "deployment-manifest"
target_arch = {target_arch:?}
build_profile = "c++23-release"
build_flags = ["-std=gnu++23", "-O2", "-g", "-gz=zlib", "-grecord-command-line", "-fPIE", "-pie"]
eliminated_unexamined_boundaries = ["unexamined/architectures-and-compilers"]

[compiler]
name = "clang++"
version = {compiler_ver:?}

[platform]
os_name = "Linux"
kernel_release = "6.12.0"

[[static_archives]]
name = "libunit.a"
path = "libunit.a"
archive_sha256 = {arch_sha:?}
trust_status = "composed-verified"
{libs_toml}"#
        )
    };

    // Positive control with compressed DWARF + static archive.
    let manifest_ok = root.join("ok.toml");
    fs::write(&manifest_ok, make_manifest(arch, &clang_ver, &archive_sha)).unwrap();
    let cert = verify_linked_binary_deployment(&BinaryDeploymentVerifyOptions {
        binary_path: bin_path.clone(),
        manifest_path: manifest_ok.clone(),
        scoped_evidence_path: None,
        kernel_receipt_path: None,
    })
    .unwrap();
    assert!(cert.passed, "violations={:?}", cert.violations);
    assert!(cert.binary.recorded_build_flags_verified);
    assert_eq!(cert.static_archives.len(), 1);
    assert!(cert.static_archives[0].sha256_matched);

    // Negative control: static archive 1-byte tamper fails closed.
    let bad_archive_sha = "0".repeat(64);
    let manifest_bad_a = root.join("bad-archive.toml");
    fs::write(&manifest_bad_a, make_manifest(arch, &clang_ver, &bad_archive_sha)).unwrap();
    let cert_bad_a = verify_linked_binary_deployment(&BinaryDeploymentVerifyOptions {
        binary_path: bin_path.clone(),
        manifest_path: manifest_bad_a,
        scoped_evidence_path: None,
        kernel_receipt_path: None,
    })
    .unwrap();
    assert!(!cert_bad_a.passed);
    assert!(cert_bad_a
        .violations
        .iter()
        .any(|v| v.code == "archive_sha256_mismatch"));

    // Negative control: wrong target_arch + wrong compiler version fail closed.
    let manifest_wrong = root.join("wrong-arch-compiler.toml");
    fs::write(
        &manifest_wrong,
        make_manifest(wrong_arch, "clang version 19.0.0", &archive_sha),
    )
    .unwrap();
    let cert_wrong = verify_linked_binary_deployment(&BinaryDeploymentVerifyOptions {
        binary_path: bin_path.clone(),
        manifest_path: manifest_wrong,
        scoped_evidence_path: None,
        kernel_receipt_path: None,
    })
    .unwrap();
    assert!(!cert_wrong.passed);
    assert!(cert_wrong
        .violations
        .iter()
        .any(|v| v.code == "elf_arch_mismatch"));
    assert!(cert_wrong
        .violations
        .iter()
        .any(|v| v.code == "compiler_version_mismatch"));

    // Negative control: fabricated elf_symbol_name on inlined-dwarf-subprogram fails closed.
    let fabricated_scoped = root.join("fabricated.json");
    atomic_write_json(
        &fabricated_scoped,
        &json!({
            "targets": [
                {
                    "target_id": "inlined_fn",
                    "profile_id": "c++23-release",
                    "symbol_binding_kind": "inlined-dwarf-subprogram",
                    "elf_symbol_name": "main"
                }
            ]
        }),
    )
    .unwrap();
    let cert_fab = verify_linked_binary_deployment(&BinaryDeploymentVerifyOptions {
        binary_path: bin_path,
        manifest_path: manifest_ok,
        scoped_evidence_path: Some(fabricated_scoped),
        kernel_receipt_path: None,
    })
    .unwrap();
    assert!(!cert_fab.passed);
    assert!(cert_fab
        .violations
        .iter()
        .any(|v| v.code == "fabricated_elf_symbol_for_inlined_target"));
}
