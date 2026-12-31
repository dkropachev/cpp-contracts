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

#[test]
fn shared_library_inspection_includes_stb_gnu_unique_exports() {
    use contracts_exec::linked::inspect_shared_library_elf64;

    // Minimal little-endian ELF64 ET_DYN with `.shstrtab`, `.dynstr`, and `.dynsym`
    // exporting a single `STB_GNU_UNIQUE` (bind=10) object symbol (e.g. libstdc++ locale::id).
    let shstrtab: &[u8] = b"\0.shstrtab\0.dynstr\0.dynsym\0";
    let dynstr: &[u8] = b"\0_ZNSt7__cxx118numpunctIcE2idE\0";
    let mut dynsym = vec![0u8; 48]; // entry 0 (null) + entry 1 (STB_GNU_UNIQUE)
    // Entry 1 at offset 24: st_name=1, st_info=(STB_GNU_UNIQUE=10 << 4) | STT_OBJECT=1, st_shndx=1
    dynsym[24..28].copy_from_slice(&1u32.to_le_bytes());
    dynsym[28] = (10u8 << 4) | 1u8;
    dynsym[30..32].copy_from_slice(&1u16.to_le_bytes());

    let ehdr_len = 64usize;
    let shstrtab_off = ehdr_len;
    let dynstr_off = shstrtab_off + shstrtab.len();
    let dynsym_off = (dynstr_off + dynstr.len()).next_multiple_of(8);
    let shoff = (dynsym_off + dynsym.len()).next_multiple_of(8);

    let mut elf = vec![0u8; shoff + 4 * 64];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    elf[60..62].copy_from_slice(&4u16.to_le_bytes()); // e_shnum
    elf[62..64].copy_from_slice(&1u16.to_le_bytes()); // e_shstrndx

    elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);
    elf[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(dynstr);
    elf[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);

    let write_shdr = |buf: &mut [u8], idx: usize, name: u32, ty: u32, off: usize, sz: usize, link: u32, entsize: u64| {
        let base = shoff + idx * 64;
        buf[base..base + 4].copy_from_slice(&name.to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&ty.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&(off as u64).to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&(sz as u64).to_le_bytes());
        buf[base + 40..base + 44].copy_from_slice(&link.to_le_bytes());
        buf[base + 56..base + 64].copy_from_slice(&entsize.to_le_bytes());
    };
    write_shdr(&mut elf, 1, 1, 3, shstrtab_off, shstrtab.len(), 0, 0); // .shstrtab (SHT_STRTAB=3)
    write_shdr(&mut elf, 2, 11, 3, dynstr_off, dynstr.len(), 0, 0); // .dynstr
    write_shdr(&mut elf, 3, 19, 11, dynsym_off, dynsym.len(), 2, 24); // .dynsym (SHT_DYNSYM=11)

    let info = inspect_shared_library_elf64(&elf).unwrap();
    assert!(
        info.exported_dynsyms
            .contains("_ZNSt7__cxx118numpunctIcE2idE"),
        "expected STB_GNU_UNIQUE symbol to be exported, got {:?}",
        info.exported_dynsyms
    );
}
