//! Exercise live nested proof accounting with the pinned compiler and both kernels.
use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig, DriverMode,
    PinnedDriver, RustTargetKind, PINNED_NIGHTLY,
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
    let cfg = DriverConfig {
        manifest_path: root.join("Cargo.toml"),
        packages: vec!["nested-test".into()],
        profile: "dev".into(),
        features: vec![],
        no_default_features: false,
        toolchain: Some(PINNED_NIGHTLY.into()),
        target_dir: root.join("target"),
        mode: DriverMode::Build,
        target_kind: RustTargetKind::Lib,
        extra_cfgs: Vec::new(),
        rustflags: Vec::new(),
    };
    let plan = build_driver_plan(
        &cfg,
        pinned,
        root.join("result.json"),
        generate_random_nonce().unwrap(),
    )
    .unwrap();
    let report = execute_driver_plan(&plan, "dev").unwrap();
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let proof = LibraryReplay::run(&[report], &engine, "rust-dev").unwrap();
    let receipt = proof.receipt();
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
