//! Build scripts can ask rustc about an API using the same crate name
//! as the dependency under verification. That query must produce no proof.
use std::{env, fs, process::Command};

#[test]
fn metadata_probe_does_not_claim_a_cargo_unit() {
    let root = env::temp_dir().join(format!("rust-probe-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let dir = root.join("probe");
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("check.rs"), "pub fn sample() -> u8 { 1 }").unwrap();
    let wrapper = env!("CARGO_BIN_EXE_cpp-contracts-rustc-driver");
    let run = |mode: &str| {
        Command::new(wrapper)
            .env_remove("CARGO_PRIMARY_PACKAGE")
            .env("CARGO_PKG_NAME", "probe_target")
            .env("CPP_CONTRACTS_RUST_EXTRACT_OUT", root.join("receipt.json"))
            .env("CPP_CONTRACTS_RUST_VERIFY_DEPS_DIR", &root)
            .env("OUT_DIR", &root)
            .env(mode, "probe_target")
            .args([
                "rustc",
                "--crate-name=probe_target",
                "--crate-type=lib",
                "--emit=dep-info,metadata",
                "--out-dir",
            ])
            .arg(&dir)
            .arg(dir.join("check.rs"))
            .output()
            .unwrap()
    };
    for mode in [
        "CPP_CONTRACTS_RUST_VERIFY_DEPS",
        "CPP_CONTRACTS_RUST_COVERAGE",
    ] {
        let check = run(mode);
        let ok = dir.join("libprobe_target.rmeta").is_file()
            && fs::read_dir(&root).unwrap().count() == 1;
        if !ok || !check.status.success() {
            fs::remove_dir_all(&root).unwrap();
            panic!("{mode} failed: {check:?}");
        }
        fs::remove_file(dir.join("libprobe_target.rmeta")).unwrap();
    }
    fs::remove_dir_all(root).unwrap();
}
