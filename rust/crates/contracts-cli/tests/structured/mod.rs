//! Build an actual crate, run its behavior tests, and collect the CLI receipt.
use contracts_frontend_rust::{DriverConfig, DriverMode, RustTargetKind, PINNED_NIGHTLY};
use contracts_verify::VerificationReceipt;
use std::{fs, path::Path, process::Command};

pub fn fixture(root: &Path, package: &str, source: &str, runtime: &str) -> DriverConfig {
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
name = "{package}"
version = "0.1.0"
edition = "2021"
[dependencies]
cpp-contracts-macros = {{ path = {macros:?} }}
"#,
        ),
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), source).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    fs::create_dir(root.join("tests")).unwrap();
    fs::write(root.join("tests/runtime.rs"), runtime).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .env("CARGO_TARGET_DIR", root.join("runtime-target"))
        .args([
            &format!("+{PINNED_NIGHTLY}"),
            "test",
            "--locked",
            "--offline",
            "--test",
            "runtime"
        ])
        .status()
        .unwrap()
        .success());
    DriverConfig {
        manifest_path: root.join("Cargo.toml"),
        packages: vec![package.into()],
        profile: "dev".into(),
        features: vec![],
        no_default_features: false,
        toolchain: Some(PINNED_NIGHTLY.into()),
        target_dir: root.join("target"),
        mode: DriverMode::Build,
        target_kind: RustTargetKind::Lib,
        extra_cfgs: Vec::new(),
        rustflags: Vec::new(),
    }
}

pub fn cli_report(root: &Path, driver: &str) -> VerificationReceipt {
    let result = Command::new(env!("CARGO_BIN_EXE_contracts"))
        .current_dir(root)
        .args([
            "--root",
            ".",
            "--container",
            "never",
            "--output",
            "report.json",
            "verify",
            "--profile",
            "rust-dev",
            "--manifest-path",
            "Cargo.toml",
            "--driver-bin",
            driver,
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        matches!(result.status.code(), Some(0 | 1)),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    serde_json::from_slice(&fs::read(root.join("report.json")).unwrap()).unwrap()
}
