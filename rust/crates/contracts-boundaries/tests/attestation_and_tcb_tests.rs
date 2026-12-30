//! Fail-closed tests for WS-7 external formal proof attestations and
//! audited runtime TCB manifests (`dkropachev/cpp-contracts#600`).

use contracts_boundaries::attestation::{
    load_external_attestation, parse_external_attestation_toml, validate_external_attestation,
    verify_attestation_against_elf, AttestedAbiSymbol, ExternalProofAttestation, ProverSystem,
    EXTERNAL_ATTESTATION_KIND, EXTERNAL_ATTESTATION_SCHEMA_VERSION,
};
use contracts_boundaries::deployment::{
    parse_deployment_manifest_toml, validate_deployment_manifest,
};
use contracts_boundaries::tcb_manifest::{
    generate_tcb_manifest, validate_tcb_manifest, verify_tcb_manifest_fingerprint, TcbAuditOptions,
    TCB_MANIFEST_KIND, TCB_MANIFEST_SCHEMA_VERSION,
};
use contracts_schema::{
    sha256_bytes, DependencyImportReceipt, ImportedAbiSymbol, ProgressRecord, ProofStatus,
    VerifiedLibraryReceipt, DEPENDENCY_IMPORT_RECEIPT_KIND,
    DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION,
};
use std::fs;
use tempfile::TempDir;

fn sample_elf_bytes(tag: &[u8]) -> Vec<u8> {
    let mut b = vec![0u8; 128];
    b[0..4].copy_from_slice(b"\x7fELF");
    b[4] = 2; // ELFCLASS64
    b[5] = 1; // ELFDATA2LSB
    b[6] = 1; // EV_CURRENT
    let len = tag.len().min(64);
    b[64..64 + len].copy_from_slice(&tag[..len]);
    b
}

fn sample_attestation(soname: &str, elf_sha256: &str) -> ExternalProofAttestation {
    ExternalProofAttestation {
        schema_version: EXTERNAL_ATTESTATION_SCHEMA_VERSION,
        kind: EXTERNAL_ATTESTATION_KIND.to_string(),
        id: format!("att-{soname}"),
        library_name: "verified-crypto".to_string(),
        soname: soname.to_string(),
        library_elf_sha256: elf_sha256.to_string(),
        upstream_revision: "v1.35.0-0123456789abcdef".to_string(),
        prover_system: ProverSystem::Saw,
        proof_artifact_uri: "https://example.invalid/proofs/sha256-saw-receipt.json".to_string(),
        proof_receipt_sha256: sha256_bytes(b"saw-proof-receipt-v1"),
        verified_symbols: vec![AttestedAbiSymbol {
            symbol_name: "crypto_sha256_update".to_string(),
            signature: "int crypto_sha256_update(void *ctx, const unsigned char *data, unsigned long len)".to_string(),
            guaranteed_properties: vec![
                "memory-safety-within-len".to_string(),
                "functional-equivalence-to-fips-180-4".to_string(),
            ],
            caller_preconditions: vec![
                "ctx != NULL and initialized".to_string(),
                "data readable for len bytes".to_string(),
            ],
        }],
        residual_assumptions: vec![
            "SAW/Cryptol prover soundness and LLVM bitcode extraction fidelity".to_string(),
            "x86-64 hardware ISA execution conformance".to_string(),
        ],
        unconditional_proved: false,
    }
}

fn sample_dependency_receipt(soname: &str, lib_path: &str, elf_sha256: &str) -> DependencyImportReceipt {
    let mut receipt = DependencyImportReceipt {
        schema_version: DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION,
        kind: DEPENDENCY_IMPORT_RECEIPT_KIND.to_string(),
        bundle_path: "bundles/libhelper-bundle.json".to_string(),
        bundle_sha256: sha256_bytes(b"helper-bundle-v1"),
        imported_at: "2026-12-30T00:00:00Z".to_string(),
        overall_verdict: ProofStatus::Conditional,
        unconditional_proved: false,
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: Vec::new(),
        },
        verified_symbols: vec![ImportedAbiSymbol {
            symbol_name: "helper_parse_header".to_string(),
            linkage: "C".to_string(),
            signature: "int helper_parse_header(const unsigned char *buf, unsigned long len)".to_string(),
            canonical_signature: "int(const unsigned char*,unsigned long)".to_string(),
            exported_verdict: ProofStatus::Conditional,
            composed_verdict: ProofStatus::Conditional,
            requires: vec!["buf != NULL".to_string()],
            ensures: vec!["result >= -1".to_string()],
            source_file: "src/helper.c".to_string(),
            source_sha256: sha256_bytes(b"helper.c"),
            antt_receipt_sha256: sha256_bytes(b"antt-receipt"),
            residual_boundary_ids: vec!["kernel/linux-abi".to_string()],
        }],
        verified_libraries: vec![VerifiedLibraryReceipt {
            name: soname.to_string(),
            path: lib_path.to_string(),
            elf_sha256: elf_sha256.to_string(),
            arch: "x86_64".to_string(),
            live_verified: true,
        }],
        residual_boundary_ids: vec!["kernel/linux-abi".to_string()],
        receipt_sha256: String::new(),
    };
    receipt.seal().expect("seal receipt");
    receipt
}

#[test]
fn positive_external_attestation_and_1byte_so_tamper_fails_closed() {
    let tmp = TempDir::new().unwrap();
    let so_path = tmp.path().join("libverified_crypto.so.1");
    let so_bytes = sample_elf_bytes(b"verified-crypto-v1");
    fs::write(&so_path, &so_bytes).unwrap();
    let so_sha = sha256_bytes(&so_bytes);

    let att = sample_attestation("libverified_crypto.so.1", &so_sha);
    let summary = validate_external_attestation(&att).expect("valid attestation");
    assert_eq!(summary.status, "valid");
    assert!(!summary.unconditional_proved);
    assert_eq!(summary.verified_symbol_count, 1);

    let verified = verify_attestation_against_elf(&att, &so_path).expect("ELF match");
    assert_eq!(verified.actual_elf_sha256, so_sha);
    assert!(!verified.unconditional_proved);

    // Negative control: 1-byte tamper in `.so` MUST fail closed!
    let mut tampered = so_bytes.clone();
    tampered[70] ^= 0x01;
    fs::write(&so_path, &tampered).unwrap();
    let err = verify_attestation_against_elf(&att, &so_path)
        .expect_err("1-byte .so tamper must fail closed");
    assert!(
        err.violations()
            .iter()
            .any(|v| v.code == "attestation_elf_sha256_mismatch"),
        "expected attestation_elf_sha256_mismatch, got: {err}"
    );
}

#[test]
fn external_attestation_rejects_malformed_fields_and_unconditional_proved() {
    let valid_sha = sha256_bytes(b"dummy");

    // 1. Unknown field rejected by #[serde(deny_unknown_fields)]
    let unknown_field_toml = format!(
        r#"
id = "att-1"
library_name = "crypto"
soname = "libcrypto.so.1"
library_elf_sha256 = "{valid_sha}"
upstream_revision = "v1.0"
prover_system = "saw"
proof_artifact_uri = "https://example.invalid/proof.json"
proof_receipt_sha256 = "{valid_sha}"
waived = true

[[verified_symbols]]
symbol_name = "foo"
signature = "int foo(void)"
guaranteed_properties = ["memory-safe"]
"#
    );
    assert!(parse_external_attestation_toml(&unknown_field_toml).is_err());

    // 2. unconditional_proved = true rejected fail-closed
    let mut bad_uncond = sample_attestation("libcrypto.so.1", &valid_sha);
    bad_uncond.unconditional_proved = true;
    let err = validate_external_attestation(&bad_uncond).unwrap_err();
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "unconditional_proved_forbidden"));

    // 3. Empty verified_symbols rejected
    let mut no_syms = sample_attestation("libcrypto.so.1", &valid_sha);
    no_syms.verified_symbols.clear();
    let err = validate_external_attestation(&no_syms).unwrap_err();
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "empty_verified_symbols"));

    // 4. Empty guaranteed_properties rejected
    let mut no_props = sample_attestation("libcrypto.so.1", &valid_sha);
    no_props.verified_symbols[0].guaranteed_properties.clear();
    let err = validate_external_attestation(&no_props).unwrap_err();
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "empty_guaranteed_properties"));

    // 5. Malformed SHA-256 rejected
    let mut bad_sha = sample_attestation("libcrypto.so.1", "not-a-sha256");
    bad_sha.proof_receipt_sha256 = "DEAD".to_string();
    let err = validate_external_attestation(&bad_sha).unwrap_err();
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "invalid_library_elf_sha256"));
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "invalid_proof_receipt_sha256"));
}

#[test]
fn deployment_manifest_rejects_external_attested_library_without_matching_attestation() {
    let sha_crypto = sha256_bytes(b"crypto-so");
    let sha_other = sha256_bytes(b"other-so");

    // Negative control: trust_status = "external-attested" with NO attestation -> FAIL CLOSED
    let missing_att_toml = format!(
        r#"
schema_version = 1
kind = "deployment-manifest"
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
soname = "libverified_crypto.so.1"
path = "/usr/lib64/libverified_crypto.so.1"
elf_sha256 = "{sha_crypto}"
trust_status = "external-attested"
"#
    );
    let manifest = parse_deployment_manifest_toml(&missing_att_toml).unwrap();
    let err = validate_deployment_manifest(&manifest)
        .expect_err("external-attested without attestation must fail closed");
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "missing_external_attestation"));

    // Negative control: attestation present, but library_elf_sha256 differs -> FAIL CLOSED
    let mismatch_toml = format!(
        r#"{missing_att_toml}
[[external_attestations]]
id = "att-crypto"
library_name = "verified-crypto"
soname = "libverified_crypto.so.1"
library_elf_sha256 = "{sha_other}"
upstream_revision = "v1.0"
prover_system = "saw"
proof_artifact_uri = "https://example.invalid/receipt.json"
proof_receipt_sha256 = "{sha_other}"

[[external_attestations.verified_symbols]]
symbol_name = "crypto_init"
signature = "int crypto_init(void)"
guaranteed_properties = ["memory-safety"]
"#
    );
    let mismatch_manifest = parse_deployment_manifest_toml(&mismatch_toml).unwrap();
    let err = validate_deployment_manifest(&mismatch_manifest)
        .expect_err("mismatched attestation SHA-256 must fail closed");
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "external_attestation_sha256_mismatch"));
}

#[test]
fn audited_tcb_manifest_classifies_all_three_buckets_and_enforces_completeness() {
    let tmp = TempDir::new().unwrap();

    let helper_so = tmp.path().join("libhelper.so.1");
    let helper_bytes = sample_elf_bytes(b"helper-composed-v1");
    fs::write(&helper_so, &helper_bytes).unwrap();
    let helper_sha = sha256_bytes(&helper_bytes);

    let crypto_so = tmp.path().join("libverified_crypto.so.1");
    let crypto_bytes = sample_elf_bytes(b"crypto-attested-v1");
    fs::write(&crypto_so, &crypto_bytes).unwrap();
    let crypto_sha = sha256_bytes(&crypto_bytes);

    let libc_so = tmp.path().join("libc.so.6");
    let libc_bytes = sample_elf_bytes(b"glibc-pinned-v1");
    fs::write(&libc_so, &libc_bytes).unwrap();
    let libc_sha = sha256_bytes(&libc_bytes);

    let att = sample_attestation("libverified_crypto.so.1", &crypto_sha);
    let att_path = tmp.path().join("crypto-attestation.toml");
    fs::write(&att_path, toml::to_string_pretty(&att).unwrap()).unwrap();
    let (loaded_att, _) = load_external_attestation(&att_path).unwrap();

    let dep_receipt = sample_dependency_receipt(
        "libhelper.so.1",
        &helper_so.display().to_string(),
        &helper_sha,
    );

    let dep_toml = format!(
        r#"
schema_version = 1
kind = "deployment-manifest"
repository = "example/service"
target_arch = "x86_64"
build_profile = "c++23-release"
build_flags = ["-O2", "-fPIE"]

[compiler]
name = "clang++"
version = "clang version 22.1.8"

[platform]
aws_ami_id = "ami-0123456789abcdef0"
os_name = "Amazon Linux 2023"
kernel_release = "6.12.13-200.x86_64"

[[linked_libraries]]
soname = "libhelper.so.1"
path = "libhelper.so.1"
elf_sha256 = "{helper_sha}"
trust_status = "composed-verified"

[[linked_libraries]]
soname = "libverified_crypto.so.1"
path = "libverified_crypto.so.1"
elf_sha256 = "{crypto_sha}"
trust_status = "external-attested"

[[linked_libraries]]
soname = "libc.so.6"
path = "libc.so.6"
elf_sha256 = "{libc_sha}"
trust_status = "pinned-tcb"
pinned_symbols = ["memcpy", "memmove", "posix_memalign"]
caller_abi_contracts = ["System V AMD64 calling convention", "non-overlapping memcpy buffers"]
"#
    );
    let dep = parse_deployment_manifest_toml(&dep_toml).unwrap();

    let tcb = generate_tcb_manifest(
        &dep,
        &TcbAuditOptions {
            attestations: vec![loaded_att.clone()],
            dependency_receipts: vec![dep_receipt.clone()],
            manifest_dir: Some(tmp.path().to_path_buf()),
            verify_live_files: true,
        },
    )
    .expect("generate complete TCB manifest");

    assert_eq!(tcb.schema_version, TCB_MANIFEST_SCHEMA_VERSION);
    assert_eq!(tcb.kind, TCB_MANIFEST_KIND);
    assert!(!tcb.unconditional_proved);
    assert!(verify_tcb_manifest_fingerprint(&tcb));
    assert_eq!(tcb.counts.total_linked_binaries, 3);
    assert_eq!(tcb.counts.composed_verified_count, 1);
    assert_eq!(tcb.counts.external_attested_count, 1);
    assert_eq!(tcb.counts.pinned_tcb_count, 1);
    assert_eq!(tcb.counts.residual_tcb_count, 2);
    assert!(tcb.composed_verified[0].live_elf_verified);
    assert!(tcb.external_attested[0].live_elf_verified);
    assert!(tcb.pinned_tcb[0].live_elf_verified);
    assert_eq!(
        tcb.pinned_tcb[0].pinned_symbols,
        vec!["memcpy", "memmove", "posix_memalign"]
    );

    // Completeness check passes against deployment manifest
    validate_tcb_manifest(&tcb, Some(&dep)).expect("TCB manifest complete and valid");

    // Negative control A: drop a library from TCB manifest -> completeness check fails closed!
    let mut incomplete = tcb.clone();
    incomplete.pinned_tcb.clear();
    incomplete.counts.pinned_tcb_count = 0;
    incomplete.counts.total_linked_binaries = 2;
    incomplete.counts.residual_tcb_count = 1;
    let err = validate_tcb_manifest(&incomplete, Some(&dep))
        .expect_err("incomplete TCB manifest must fail closed");
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "missing_linked_library_in_tcb"));

    // Negative control B: tamper 1 byte in crypto `.so` -> live TCB generation fails closed!
    let mut bad_crypto = crypto_bytes.clone();
    bad_crypto[65] ^= 0x80;
    fs::write(&crypto_so, &bad_crypto).unwrap();
    let err = generate_tcb_manifest(
        &dep,
        &TcbAuditOptions {
            attestations: vec![loaded_att],
            dependency_receipts: vec![dep_receipt],
            manifest_dir: Some(tmp.path().to_path_buf()),
            verify_live_files: true,
        },
    )
    .expect_err("1-byte tamper in live .so must fail TCB audit");
    assert!(err
        .violations()
        .iter()
        .any(|v| v.code == "live_binary_sha256_mismatch"));
}
