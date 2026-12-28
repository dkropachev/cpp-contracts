//! Run against the pinned nightly compiler helper built from rust/driver.
use contracts_schema::{validate_run_seal, ExitCode};
use serde_json::Value;
use std::{fs, process::Command};
use tempfile::tempdir;

#[test]
#[ignore = "set RUSTC_RECEIPT_DRIVER to the pinned driver executable"]
fn two_profiles_of_two_libraries_produce_four_independent_receipts() {
    let driver = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    fs::write(
        root.join("Cargo.toml"),
        r#"[workspace]
members = ["client", "driver-lib"]
resolver = "2"
"#,
    )
    .unwrap();
    for name in ["client", "driver-lib"] {
        let package = root.join(name);
        fs::create_dir_all(package.join("src")).unwrap();
        fs::write(
            package.join("Cargo.toml"),
            format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\nedition = \"2021\"\n"),
        )
        .unwrap();
        fs::write(
            package.join("src/lib.rs"),
            "pub fn identity(x: u32) -> u32 { x }\npub fn generic<T>(x: T) -> T { x }\n",
        )
        .unwrap();
    }
    assert!(Command::new("cargo")
        .args(["generate-lockfile", "--offline"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let mut err = Vec::new();
    let mut out = Vec::new();
    let args = [
        "contracts",
        "--root",
        root.to_str().unwrap(),
        "--container",
        "never",
    ];
    let init = args.into_iter().chain([
        "init",
        "--lang",
        "rust",
        "--build",
        "cargo",
        "--name",
        "workspace",
    ]);
    assert_eq!(
        contracts_cli::run_with_io(init, &mut out, &mut err),
        ExitCode::Pass,
        "{}",
        String::from_utf8_lossy(&err)
    );
    let config = root.join("contracts.toml");
    let text = fs::read_to_string(&config).unwrap().replace(
        r#"source_roots = ["src"]"#,
        r#"source_roots = ["client/src","driver-lib/src"]"#,
    );
    fs::write(config,format!("{text}\n[profiles.rust-release]\nmode = \"release\"\ncargo_profile = \"release\"\nfeatures = []\n")).unwrap();
    let inventory = args.into_iter().chain([
        "inventory",
        "--format",
        "json",
        "--driver",
        &driver,
        "--all-profiles",
    ]);
    out.clear();
    err.clear();
    assert_eq!(
        contracts_cli::run_with_io(inventory, &mut out, &mut err),
        ExitCode::Pass,
        "{}",
        String::from_utf8_lossy(&err)
    );
    let summary: Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(summary["total_functions"], 8);
    assert_eq!(summary["proof_status"], "unproved");
    let run =
        validate_run_seal(std::path::Path::new(summary["run_dir"].as_str().unwrap())).unwrap();
    assert_eq!(run.artifacts.len(), 5);
    let mut nonces = std::collections::BTreeSet::new();
    for profile in run.artifacts["inventory.json"]["profiles"]
        .as_array()
        .unwrap()
    {
        for name in ["client", "driver-lib"] {
            let row = &profile["driver_extractions"][name];
            let receipt = &run.artifacts[row["artifact"].as_str().unwrap()];
            assert_eq!(row["translated"], 1);
            assert_eq!(row["unsupported"], 1);
            assert_eq!(receipt["profile"], profile["cargo_profile"]);
            assert_eq!(receipt["extraction"]["crate_name"], name.replace('-', "_"));
            assert_eq!(receipt["fingerprint"], row["fingerprint"]);
            assert!(nonces.insert(receipt["extraction"]["nonce"].as_str().unwrap()));
        }
    }
}
