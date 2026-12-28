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

    let verify_help = Command::new(bin)
        .env("PATH", "")
        .args(["contracts", "verify", "--help"])
        .output()
        .expect("launch cargo-contracts verify --help");
    assert_eq!(verify_help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&verify_help.stdout).contains("--suite"));

    let ci_help = Command::new(bin)
        .env("PATH", "")
        .args(["contracts", "ci", "--help"])
        .output()
        .expect("launch cargo-contracts ci --help");
    assert_eq!(ci_help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&ci_help.stdout).contains("--budget-check"));

    let exec_help = Command::new(bin)
        .env("PATH", "")
        .args(["contracts", "exec", "--help"])
        .output()
        .expect("launch cargo-contracts exec --help");
    assert_eq!(exec_help.status.code(), Some(0));
    let exec_help_out = String::from_utf8_lossy(&exec_help.stdout);
    for sub in ["ir", "x86", "conc", "pilot", "verify", "matrix"] {
        assert!(exec_help_out.contains(sub), "exec --help missing `{sub}`");
    }

    let exec_matrix = Command::new(bin)
        .env("PATH", "")
        .args([
            "contracts",
            "--container",
            "never",
            "exec",
            "matrix",
            "--repo",
            "seastar",
            "--eval-only",
        ])
        .output()
        .expect("launch cargo-contracts exec matrix --eval-only");
    assert_eq!(
        exec_matrix.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&exec_matrix.stderr)
    );
    assert!(String::from_utf8_lossy(&exec_matrix.stdout).contains("CompleteConditional"));
}
