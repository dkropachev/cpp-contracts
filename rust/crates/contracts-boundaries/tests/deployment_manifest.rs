//! Fail-closed unit & integration tests for `contracts-boundaries::deployment` (#599).

use contracts_boundaries::deployment::{
    build_flags_digest, deployment_manifest_digest, load_deployment_manifest,
    parse_deployment_manifest_toml, validate_aws_ami_id, validate_deployment_manifest,
    validate_kernel_build_id, verify_manifest_kernel_conformance_receipt,
};
use contracts_boundaries::kernel_abi::{
    parse_kernel_abi_contract_toml, run_conformance_check, ConformanceOptions,
};
use contracts_schema::{atomic_write_json, sha256_file};
use tempfile::TempDir;

const SAMPLE_SHA_A: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const SAMPLE_SHA_B: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

fn minimal_valid_manifest_toml() -> String {
    format!(
        r#"
schema_version = 1
kind = "deployment-manifest"
repository = "example/service"
target_arch = "x86_64"
build_profile = "c++23-release"
build_flags = ["-std=gnu++23", "-O2", "-g", "-grecord-command-line", "-fPIE", "-pie"]
eliminated_unexamined_boundaries = [
    "unexamined/architectures-and-compilers",
    "unexamined/optional-build-modes-and-features",
]

[compiler]
name = "clang++"
version = "clang version 22.1.8"

[platform]
aws_ami_id = "ami-0abcdef1234567890"
os_name = "Ubuntu 24.04 LTS"
kernel_release = "6.12.13-200.fc41.x86_64"
kernel_build_id = "0123456789abcdef0123456789abcdef01234567"

[[linked_libraries]]
soname = "libc.so.6"
path = "/lib64/libc.so.6"
elf_sha256 = "{SAMPLE_SHA_A}"
trust_status = "pinned-tcb"

[[static_archives]]
name = "libcore.a"
path = "build/libcore.a"
archive_sha256 = "{SAMPLE_SHA_B}"
trust_status = "composed-verified"
"#
    )
}

#[test]
fn valid_deployment_manifest_parses_and_validates() {
    let raw = minimal_valid_manifest_toml();
    let parsed = parse_deployment_manifest_toml(&raw).expect("valid TOML");
    let summary = validate_deployment_manifest(&parsed).expect("valid manifest");
    assert_eq!(summary.status, "valid");
    assert_eq!(summary.target_arch, "x86_64");
    assert_eq!(summary.linked_library_count, 1);
    assert_eq!(summary.static_archive_count, 1);
    assert_eq!(
        summary.manifest_sha256,
        deployment_manifest_digest(&parsed).unwrap()
    );
    assert_eq!(
        summary.build_flags_sha256,
        build_flags_digest(&parsed.build_flags).unwrap()
    );

    let tmp = TempDir::new().unwrap();
    let path = tmp.path().join("deployment-manifest.toml");
    std::fs::write(&path, &raw).unwrap();
    let (loaded, loaded_summary) = load_deployment_manifest(&path).unwrap();
    assert_eq!(loaded, parsed);
    assert_eq!(loaded_summary, summary);
}

#[test]
fn unknown_field_fails_closed_at_parse_time() {
    let bad = format!(
        "{}\nwaived = true\n",
        minimal_valid_manifest_toml()
    );
    let err = parse_deployment_manifest_toml(&bad).unwrap_err();
    assert!(
        err.to_string().contains("unknown field"),
        "expected deny_unknown_fields error, got: {err}"
    );
}

#[test]
fn invalid_ami_kernel_build_id_and_non_unexamined_boundary_fail_closed() {
    assert!(validate_aws_ami_id("ami-0abcdef1234567890"));
    assert!(validate_aws_ami_id("ami-12345678"));
    assert!(!validate_aws_ami_id("ami-XYZ"));
    assert!(!validate_aws_ami_id("not-an-ami"));

    assert!(validate_kernel_build_id("0123456789abcdef0123456789abcdef"));
    assert!(validate_kernel_build_id(&format!("sha256:{SAMPLE_SHA_A}")));
    assert!(!validate_kernel_build_id("short"));

    let mut manifest = parse_deployment_manifest_toml(&minimal_valid_manifest_toml()).unwrap();
    manifest.platform.aws_ami_id = Some("invalid-ami".to_string());
    manifest.platform.kernel_build_id = Some("zzz".to_string());
    manifest.eliminated_unexamined_boundaries = vec!["kernel/linux-abi".to_string()];
    manifest.build_flags.push("--target=aarch64-linux-gnu".to_string());
    manifest.platform.kernel_conformance_receipt = Some("receipt.json".to_string());
    manifest.platform.kernel_conformance_receipt_sha256 = None;

    let err = validate_deployment_manifest(&manifest).unwrap_err();
    let codes: Vec<&str> = err.violations().iter().map(|v| v.code.as_str()).collect();
    assert!(codes.contains(&"invalid_aws_ami_id"), "codes={codes:?}");
    assert!(codes.contains(&"invalid_kernel_build_id"), "codes={codes:?}");
    assert!(
        codes.contains(&"invalid_eliminated_boundary"),
        "codes={codes:?}"
    );
    assert!(codes.contains(&"arch_flag_mismatch"), "codes={codes:?}");
    assert!(codes.contains(&"unpinned_kernel_receipt"), "codes={codes:?}");
}

#[test]
fn kernel_conformance_receipt_pinning_verifies_and_detects_tamper() {
    let contract_toml = r#"
schema_version = 1
kind = "kernel-abi-contract"
target_os = "linux"
target_arch = "x86_64"

[[syscalls]]
name = "clock_gettime"
nr_x86_64 = 228
preconditions = ["valid clockid and writable timespec pointer"]
postconditions = ["returns 0 on success"]
allowed_errnos = ["EFAULT", "EINVAL"]
probe = "clock_gettime"
"#;
    let contract = parse_kernel_abi_contract_toml(contract_toml).unwrap();
    let receipt = run_conformance_check(
        &contract,
        &ConformanceOptions {
            allow_sandbox_skip: true,
        },
    )
    .expect("live conformance receipt");
    assert!(receipt.passed);

    let tmp = TempDir::new().unwrap();
    let receipt_path = tmp.path().join("kernel-conformance-receipt.json");
    atomic_write_json(&receipt_path, &receipt).unwrap();
    let receipt_sha = sha256_file(&receipt_path).unwrap();

    let mut manifest = parse_deployment_manifest_toml(&minimal_valid_manifest_toml()).unwrap();
    manifest.target_arch = receipt.arch.clone();
    manifest.platform.kernel_release = receipt.kernel_release.clone();
    manifest.platform.kernel_build_id = receipt.kernel_build_id.clone();
    manifest.platform.kernel_conformance_receipt = Some("kernel-conformance-receipt.json".into());
    manifest.platform.kernel_conformance_receipt_sha256 = Some(receipt_sha);

    let pin = verify_manifest_kernel_conformance_receipt(&manifest, &receipt_path)
        .expect("valid receipt pin");
    assert_eq!(pin.receipt_fingerprint, receipt.fingerprint);
    assert!(pin.passed);

    // Negative control: tamper 1 byte in receipt JSON -> fails closed on SHA-256 + fingerprint.
    let mut tampered = receipt.clone();
    tampered.kernel_version.push_str("-tampered");
    atomic_write_json(&receipt_path, &tampered).unwrap();
    let err = verify_manifest_kernel_conformance_receipt(&manifest, &receipt_path).unwrap_err();
    let codes: Vec<&str> = err.violations().iter().map(|v| v.code.as_str()).collect();
    assert!(
        codes.contains(&"kernel_receipt_sha256_mismatch"),
        "codes={codes:?}"
    );
    assert!(
        codes.contains(&"kernel_receipt_fingerprint_invalid"),
        "codes={codes:?}"
    );
}
