//! Exercise live nested proof accounting with the pinned compiler and both kernels.
use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_frontend_rust::{
    generate_random_nonce, library_command, parse_driver_output, PinnedDriver, PINNED_NIGHTLY,
};
use contracts_schema::ProofStatus;
use contracts_verify::{rust_mir::source::LibraryReplay, VerificationEngine};
use std::{fs, path::Path, process::Command};

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn nested_panic_never_inherits_a_passing_sibling_certificate() {
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let pinned = PinnedDriver::locate_and_pin(Path::new(&bin), None).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let macros = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../contracts-macros")
        .canonicalize()
        .unwrap();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        format!(
            r#"
[package]
name = "nested-test"
version = "0.1.0"
edition = "2021"
[dependencies]
cpp-contracts-macros = {{ path = {:?} }}
"#,
            macros
        ),
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"
use cpp_contracts_macros::contract;
pub struct Pair<T>(T, T);
impl<T> Pair<T> {
    pub const WIDTH: usize = core::mem::size_of::<T>();
}
pub const COUNT: usize = 1 + 2;
#[contract(ensures(true))]
pub fn safe(x: Option<u32>) -> Option<u32> { x.map(|n| n.wrapping_add(1)) }
#[contract(ensures(true))]
pub fn unsafe_exit(x: Option<u32>) -> Option<u32> { x.map(|_| panic!("nested panic")) }
"#,
    )
    .unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    let out = root.join("receipts");
    fs::create_dir(&out).unwrap();
    let nonce = generate_random_nonce().unwrap();
    let args = library_command(
        &root.join("Cargo.toml"),
        &root.join("target"),
        &["nested-test".into()],
        "dev",
        &[],
        true,
        Some(PINNED_NIGHTLY),
    )
    .unwrap();
    assert!(Command::new(&args[0])
        .args(&args[1..])
        .current_dir(root)
        .env("RUSTC_WRAPPER", &pinned.path)
        .env("CPP_CONTRACTS_RUST_TARGET_CRATE", "nested_test")
        .env("CPP_CONTRACTS_RUST_LIBRARY_UNITS", "1")
        .env("CPP_CONTRACTS_RUST_EXTRACT_OUT", &out)
        .env("CPP_CONTRACTS_RUST_EXTRACT_NONCE", &nonce)
        .status()
        .unwrap()
        .success());
    let path = fs::read_dir(&out).unwrap().next().unwrap().unwrap().path();
    let report = parse_driver_output(&fs::read_to_string(path).unwrap(), &nonce, "dev").unwrap();
    let generic = report
        .extraction
        .compiler_items
        .iter()
        .find(|item| item.qualified_name.ends_with("::WIDTH"))
        .unwrap();
    assert_eq!(generic.details["evaluated"], false);
    let unresolved = generic.def_hash.clone();
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let proof = LibraryReplay::run(&[report], &engine, "rust-dev").unwrap();
    assert!(proof
        .observations()
        .values()
        .all(|item| item.def_hash != unresolved));
    for kind in ["constructor", "constant"] {
        assert!(proof
            .observations()
            .values()
            .any(|item| item.observation == kind));
    }
    let receipt = proof.receipt();
    assert_eq!(receipt.target_count, 2);
    assert_eq!(receipt.violated_count, 1);
    let safe = receipt
        .verdicts
        .iter()
        .find(|v| v.qualified_name == "nested_test::safe")
        .unwrap();
    assert!(matches!(
        safe.proof_status,
        ProofStatus::Proved | ProofStatus::Conditional
    ));
    assert_eq!(proof.nested_bodies().len(), 1);
    let child = proof.nested_bodies().values().next().unwrap();
    assert_eq!(child.owner, safe.target_id);
    assert_eq!(proof.nested_certificates().len(), 1);
    let certificate = &proof.nested_certificates()[&safe.target_id];
    assert_eq!(child.exit_receipt_sha256, certificate.receipt_sha256);
    assert!(certificate.dual_kernel.terminal_passed);
}
