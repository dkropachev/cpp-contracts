use std::process::Command;
use tempfile::TempDir;

#[test]
fn cargo_contracts_binary_runs_without_python_on_path() {
    let bin = env!("CARGO_BIN_EXE_cargo-contracts");
    let tmp = TempDir::new().unwrap();
    let root = tmp.path().to_str().unwrap();

    // Run with empty PATH so python3 is guaranteed unreachable!
    let init = Command::new(bin)
        .env("PATH", "")
        .args([
            "contracts",
            "--root",
            root,
            "init",
            "--lang",
            "rust",
            "--build",
            "cargo",
            "--name",
            "zero_python_demo",
        ])
        .output()
        .expect("launch cargo-contracts");
    assert_eq!(
        init.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&init.stdout),
        String::from_utf8_lossy(&init.stderr)
    );

    let validate = Command::new(bin)
        .env("PATH", "")
        .args(["contracts", "--root", root, "boundaries", "validate"])
        .output()
        .expect("launch cargo-contracts boundaries validate");
    assert_eq!(
        validate.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&validate.stdout),
        String::from_utf8_lossy(&validate.stderr)
    );
    assert!(String::from_utf8_lossy(&validate.stdout).contains("PASSED"));

    let doctor = Command::new(bin)
        .env("PATH", "")
        .args([
            "contracts",
            "--root",
            root,
            "--container",
            "never",
            "--format",
            "json",
            "doctor",
        ])
        .output()
        .expect("launch cargo-contracts doctor");
    assert_eq!(
        doctor.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&doctor.stderr)
    );

    let verify_stub = Command::new(bin)
        .env("PATH", "")
        .args(["contracts", "verify"])
        .output()
        .expect("launch cargo-contracts verify");
    assert_eq!(verify_stub.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&verify_stub.stderr).contains("Wave 4"));
}
