use clap::CommandFactory;
use contracts_boundaries::kernel_abi::{
    parse_kernel_abi_contract_toml, verify_conformance_receipt_fingerprint, verify_seccomp_profile,
    KernelConformanceReceipt, SeccompProfile,
};
use contracts_cli::cli::Cli;
use contracts_cli::run_with_io;
use contracts_schema::ExitCode;
use std::fs;
use tempfile::TempDir;

const CLI_CONTRACT_TOML: &str = r#"
schema_version = 1
kind = "kernel-abi-contract"
target_os = "linux"
target_arch = "x86_64"

[[syscalls]]
name = "read"
nr_x86_64 = 0
preconditions = ["fd is readable"]
postconditions = ["reads into buffer"]
allowed_errnos = ["EAGAIN", "EBADF", "EINTR", "EINVAL"]

[[syscalls]]
name = "write"
nr_x86_64 = 1
preconditions = ["fd is writable"]
postconditions = ["writes from buffer"]
allowed_errnos = ["EAGAIN", "EBADF", "EINTR", "EINVAL"]

[[syscalls]]
name = "eventfd2"
nr_x86_64 = 290
preconditions = ["valid EFD flags"]
postconditions = ["returns eventfd descriptor"]
allowed_errnos = ["EAGAIN", "EINVAL", "EMFILE", "ENFILE", "ENOMEM"]
probe = "eventfd2"

[[syscalls]]
name = "epoll_create1"
nr_x86_64 = 291
preconditions = ["valid epoll flags"]
postconditions = ["returns epoll fd"]
allowed_errnos = ["EINVAL", "EMFILE", "ENFILE", "ENOMEM"]
probe = "epoll"

[[syscalls]]
name = "epoll_ctl"
nr_x86_64 = 233
preconditions = ["valid epfd and op"]
postconditions = ["updates epoll interest list"]
allowed_errnos = ["EBADF", "EEXIST", "EINVAL", "ENOENT", "ENOMEM"]

[[syscalls]]
name = "epoll_wait"
nr_x86_64 = 232
preconditions = ["valid epfd and events buffer"]
postconditions = ["returns ready event count"]
allowed_errnos = ["EBADF", "EFAULT", "EINTR", "EINVAL"]
"#;

#[test]
fn clap_cli_tree_debug_assert_passes() {
    Cli::command().debug_assert();
}

#[test]
fn cli_kernel_abi_validate_export_seccomp_and_live_check_end_to_end() {
    let tmp = TempDir::new().expect("tempdir");
    let contract_path = tmp.path().join("kernel-abi.toml");
    let seccomp_path = tmp.path().join("seccomp.json");
    let receipt_path = tmp.path().join("receipt.json");
    fs::write(&contract_path, CLI_CONTRACT_TOML).expect("write contract");

    // 1. Validate
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--container",
            "never",
            "kernel-abi",
            "validate",
            "--contract",
            contract_path.to_str().unwrap(),
            "--format",
            "json",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass, "stderr: {}", String::from_utf8_lossy(&err));
    let val_json: serde_json::Value = serde_json::from_slice(&out).expect("valid json");
    assert_eq!(val_json["status"], "passed");
    assert_eq!(val_json["syscall_count"], 6);

    // 2. Export seccomp
    out.clear();
    err.clear();
    let code = run_with_io(
        [
            "contracts",
            "--container",
            "never",
            "kernel-abi",
            "export-seccomp",
            "--contract",
            contract_path.to_str().unwrap(),
            "--output",
            seccomp_path.to_str().unwrap(),
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass, "stderr: {}", String::from_utf8_lossy(&err));
    let profile: SeccompProfile =
        serde_json::from_str(&fs::read_to_string(&seccomp_path).unwrap()).unwrap();
    let parsed = parse_kernel_abi_contract_toml(CLI_CONTRACT_TOML).unwrap();
    verify_seccomp_profile(&parsed, &profile).expect("exported seccomp matches contract");

    // 3. Live conformance check (Linux)
    #[cfg(target_os = "linux")]
    {
        out.clear();
        err.clear();
        let code = run_with_io(
            [
                "contracts",
                "--container",
                "never",
                "kernel-abi",
                "check",
                "--contract",
                contract_path.to_str().unwrap(),
                "--output",
                receipt_path.to_str().unwrap(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, ExitCode::Pass, "stderr: {}", String::from_utf8_lossy(&err));
        let receipt: KernelConformanceReceipt =
            serde_json::from_str(&fs::read_to_string(&receipt_path).unwrap()).unwrap();
        assert!(receipt.passed);
        assert!(verify_conformance_receipt_fingerprint(&receipt));

        // Negative control: remove EAGAIN from read & eventfd2 -> must exit GateFailed (1).
        let bad_contract_path = tmp.path().join("bad-kernel-abi.toml");
        let bad_toml = CLI_CONTRACT_TOML.replace("\"EAGAIN\", ", "");
        fs::write(&bad_contract_path, bad_toml).unwrap();
        out.clear();
        err.clear();
        let bad_code = run_with_io(
            [
                "contracts",
                "--container",
                "never",
                "kernel-abi",
                "check",
                "--contract",
                bad_contract_path.to_str().unwrap(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(bad_code, ExitCode::GateFailed);
    }
}
