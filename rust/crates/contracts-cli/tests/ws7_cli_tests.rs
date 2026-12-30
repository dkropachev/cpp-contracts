//! End-to-end CLI integration tests for WS-7 (`#600`):
//!   - `contracts boundaries audit-tcb`
//!   - `contracts exec ebpf`

use contracts_boundaries::tcb_manifest::{
    validate_tcb_manifest, AuditedTcbManifest,
};
use contracts_cli::run_with_io;
use contracts_exec::ebpf::{
    build_synthetic_ebpf_elf64, verify_ebpf_witness_against_object, EbpfVerificationWitness,
};
use contracts_schema::{sha256_bytes, ExitCode};
use std::fs;
use tempfile::TempDir;

fn fake_elf(tag: &[u8]) -> Vec<u8> {
    let mut b = vec![0u8; 128];
    b[0..4].copy_from_slice(b"\x7fELF");
    b[4] = 2;
    b[5] = 1;
    b[6] = 1;
    b[64..64 + tag.len().min(64)].copy_from_slice(&tag[..tag.len().min(64)]);
    b
}

fn bpf_insn(opcode: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
    let mut b = [0u8; 8];
    b[0] = opcode;
    b[1] = (dst & 0x0f) | ((src & 0x0f) << 4);
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..8].copy_from_slice(&imm.to_le_bytes());
    b
}

#[test]
fn cli_boundaries_audit_tcb_end_to_end() {
    let tmp = TempDir::new().unwrap();
    let crypto_bytes = fake_elf(b"s2n-tls-test");
    let crypto_sha = sha256_bytes(&crypto_bytes);
    fs::write(tmp.path().join("libs2n.so.1"), &crypto_bytes).unwrap();

    let libc_bytes = fake_elf(b"glibc-test");
    let libc_sha = sha256_bytes(&libc_bytes);
    fs::write(tmp.path().join("libc.so.6"), &libc_bytes).unwrap();

    let manifest_path = tmp.path().join("deployment-manifest.toml");
    fs::write(
        &manifest_path,
        format!(
            r#"
schema_version = 1
kind = "deployment-manifest"
repository = "example/app"
target_arch = "x86_64"
build_profile = "c++23-release"
build_flags = ["-O2"]

[compiler]
name = "clang++"
version = "clang version 22.1.8"

[platform]
os_name = "Amazon Linux 2023"
kernel_release = "6.12.0"

[[linked_libraries]]
soname = "libs2n.so.1"
path = "libs2n.so.1"
elf_sha256 = "{crypto_sha}"
trust_status = "external-attested"

[[linked_libraries]]
soname = "libc.so.6"
path = "libc.so.6"
elf_sha256 = "{libc_sha}"
trust_status = "pinned-tcb"
pinned_symbols = ["memcpy", "malloc"]
caller_abi_contracts = ["System V AMD64 ABI"]
"#
        ),
    )
    .unwrap();

    let att_path = tmp.path().join("s2n-attestation.toml");
    fs::write(
        &att_path,
        format!(
            r#"
id = "s2n-tls-saw-v1"
library_name = "s2n-tls"
soname = "libs2n.so.1"
library_elf_sha256 = "{crypto_sha}"
upstream_revision = "v1.5.0"
prover_system = "saw"
proof_artifact_uri = "https://example.invalid/s2n-saw-receipt.json"
proof_receipt_sha256 = "{}"
residual_assumptions = ["SAW prover TCB", "x86-64 hardware ISA"]

[[verified_symbols]]
symbol_name = "s2n_negotiate"
signature = "int s2n_negotiate(struct s2n_connection *conn, int *blocked)"
guaranteed_properties = ["tls-state-machine-memory-safety"]
caller_preconditions = ["conn initialized via s2n_connection_new"]
"#,
            sha256_bytes(b"saw-receipt")
        ),
    )
    .unwrap();

    // Negative control: omit `--attestation` -> fails closed with GateFailed!
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--root",
            tmp.path().to_str().unwrap(),
            "boundaries",
            "audit-tcb",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--json",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::GateFailed);

    // Positive control: pass `--attestation` + `--verify-live-files` + `--output`
    let tcb_out = tmp.path().join("tcb-manifest.json");
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--root",
            tmp.path().to_str().unwrap(),
            "boundaries",
            "audit-tcb",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--attestation",
            att_path.to_str().unwrap(),
            "--verify-live-files",
            "--output",
            tcb_out.to_str().unwrap(),
            "--json",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(
        code,
        ExitCode::Pass,
        "audit-tcb failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&out),
        String::from_utf8_lossy(&err)
    );

    let parsed: AuditedTcbManifest = serde_json::from_slice(&out).unwrap();
    validate_tcb_manifest(&parsed, None).unwrap();
    assert_eq!(parsed.counts.external_attested_count, 1);
    assert_eq!(parsed.counts.pinned_tcb_count, 1);
    assert!(!parsed.unconditional_proved);
    assert!(tcb_out.exists());
}

#[test]
fn cli_exec_ebpf_positive_and_negative_controls() {
    let tmp = TempDir::new().unwrap();

    // Positive BPF object: bounded XDP load
    let mut good_code = Vec::new();
    for i in [
        bpf_insn(0xb4, 0, 0, 0, 1),
        bpf_insn(0x61, 2, 1, 4, 0),
        bpf_insn(0x61, 1, 1, 0, 0),
        bpf_insn(0xbf, 3, 1, 0, 0),
        bpf_insn(0x07, 3, 0, 0, 14),
        bpf_insn(0x2d, 3, 2, 2, 0),
        bpf_insn(0x71, 4, 1, 12, 0),
        bpf_insn(0xb4, 0, 0, 0, 2),
        bpf_insn(0x95, 0, 0, 0, 0),
    ] {
        good_code.extend_from_slice(&i);
    }
    let good_o = tmp.path().join("good_xdp.o");
    fs::write(&good_o, build_synthetic_ebpf_elf64("xdp", &good_code)).unwrap();

    let witness_out = tmp.path().join("witness.json");
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--container",
            "never",
            "--root",
            tmp.path().to_str().unwrap(),
            "exec",
            "ebpf",
            "--object",
            good_o.to_str().unwrap(),
            "--program",
            "xdp",
            "--output",
            witness_out.to_str().unwrap(),
            "--json",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(
        code,
        ExitCode::Pass,
        "exec ebpf failed: stderr={}",
        String::from_utf8_lossy(&err)
    );
    let witness: EbpfVerificationWitness = serde_json::from_slice(&out).unwrap();
    assert!(witness.passed);
    verify_ebpf_witness_against_object(&witness, &good_o).unwrap();
    assert!(witness_out.exists());

    // Negative BPF object: unallowed helper #6
    let mut bad_code = Vec::new();
    for i in [
        bpf_insn(0x85, 0, 0, 0, 6),
        bpf_insn(0xb7, 0, 0, 0, 1),
        bpf_insn(0x95, 0, 0, 0, 0),
    ] {
        bad_code.extend_from_slice(&i);
    }
    let bad_o = tmp.path().join("bad_helper.o");
    fs::write(&bad_o, build_synthetic_ebpf_elf64("xdp", &bad_code)).unwrap();

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--container",
            "never",
            "--root",
            tmp.path().to_str().unwrap(),
            "exec",
            "ebpf",
            "--object",
            bad_o.to_str().unwrap(),
            "--json",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::GateFailed);
    let bad_witness: EbpfVerificationWitness = serde_json::from_slice(&out).unwrap();
    assert!(!bad_witness.passed);
    assert!(bad_witness
        .violations
        .iter()
        .any(|v| v.code == "unapproved_bpf_helper"));
}
