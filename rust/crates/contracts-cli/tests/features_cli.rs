//! Integration tests for `contracts features analyze`, `plan`, and `shrink` (#185, #339).

use contracts_cli::run_with_io;
use contracts_schema::ExitCode;
use serde_json::Value;
use std::fs;
use std::process::Command;

fn create_demo_workspace(root: &std::path::Path) {
    fs::create_dir_all(root.join("core_crate/src")).unwrap();
    fs::create_dir_all(root.join("app_crate/src")).unwrap();

    fs::write(
        root.join("Cargo.toml"),
        r#"[workspace]
members = ["core_crate", "app_crate"]
resolver = "2"
"#,
    )
    .unwrap();

    fs::write(
        root.join("core_crate/Cargo.toml"),
        r#"[package]
name = "core_crate"
version = "0.1.0"
edition = "2021"

[features]
default = []
codec_a = []
codec_b = []
dead_core = []
"#,
    )
    .unwrap();

    fs::write(
        root.join("core_crate/src/lib.rs"),
        r#"
#[cfg(any(feature = "codec_a", feature = "codec_b"))]
pub fn decode_shared() -> u32 { 1 }

#[cfg(feature = "codec_a")]
pub fn decode_a() -> u32 { decode_shared() }

#[cfg(feature = "codec_b")]
pub fn decode_b() -> u32 { decode_shared() }

pub fn always_on() -> u32 { 42 }
"#,
    )
    .unwrap();

    fs::write(
        root.join("app_crate/Cargo.toml"),
        r#"[package]
name = "app_crate"
version = "0.1.0"
edition = "2021"

[features]
default = []
codec_a = ["core_crate/codec_a"]
codec_b = ["core_crate/codec_b"]
metrics = []
unstable_exp = []

[dependencies]
core_crate = { path = "../core_crate" }
"#,
    )
    .unwrap();

    fs::write(
        root.join("app_crate/src/lib.rs"),
        r#"
#[cfg(feature = "metrics")]
pub fn emit_metric() {}

#[cfg(not(feature = "metrics"))]
pub fn emit_metric() {}

pub fn run_app() -> u32 { core_crate::always_on() }
"#,
    )
    .unwrap();

    fs::write(
        root.join("contracts.toml"),
        r#"schema_version = 1

[project]
name = "demo-ws"
language = "rust"
source_roots = ["core_crate/src", "app_crate/src"]

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = true

[profiles.rust-dev]
mode = "dev"
cargo_profile = "dev"
features = []

[features]
packages = ["core_crate", "app_crate"]
exclude = ["app_crate/unstable_exp"]
strategy = "interference-components"
max_component_size = 6
max_builds_per_profile = 32
equivalence_mode = "mir-and-normalized-elf"
"#,
    )
    .unwrap();

    assert!(Command::new("cargo")
        .args(["generate-lockfile", "--offline"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
}

#[test]
fn cli_features_analyze_and_plan_use_contracts_toml_and_eliminate_dead_axes() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_demo_workspace(root);

    // 1. Analyze FIM (AST-only mode works offline without pinned nightly)
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "--format",
            "json",
            "features",
            "analyze",
            "--no-cargo-probe",
        ],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass, "stderr: {}", String::from_utf8_lossy(&err));
    let fim: Value = serde_json::from_slice(&out).unwrap();
    // 8 stable axes + --no-default-features = 9 bits (512 raw requests)
    // Only 3 active: core_crate/codec_a, core_crate/codec_b, app_crate/metrics
    // 6 dead: core_crate/default, core_crate/dead_core, app_crate/default, app_crate/codec_a, app_crate/codec_b, --no-default-features
    assert_eq!(fim["raw_requests_per_profile"], 512);
    assert_eq!(fim["active_axes"].as_array().unwrap().len(), 3);
    assert_eq!(fim["dead_axes"].as_array().unwrap().len(), 6);
    assert_eq!(fim["dead_axis_reduction_factor"], 64);
    assert_eq!(fim["effective_space_size"], 8);
    assert_eq!(fim["components"].as_array().unwrap().len(), 2);
    assert_eq!(fim["proof_status"], "unproved");

    // 2. Plan builds using `[features]` from contracts.toml
    let mut out2 = Vec::new();
    let mut err2 = Vec::new();
    let code2 = run_with_io(
        [
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "--format",
            "json",
            "features",
            "plan",
            "--no-cargo-probe",
        ],
        &mut out2,
        &mut err2,
    );
    assert_eq!(code2, ExitCode::Pass, "stderr: {}", String::from_utf8_lossy(&err2));
    let plan: Value = serde_json::from_slice(&out2).unwrap();
    assert_eq!(plan["strategy"], "interference-components");
    assert_eq!(plan["mathematically_complete_for_strategy"], true);
    assert_eq!(plan["unexamined_component_states"], 0);
    // baseline + default + codec_a + codec_b + codec_a+codec_b + metrics + all-active = 7 builds
    assert_eq!(plan["planned_builds"].as_array().unwrap().len(), 7);

    // 3. Plan with user-pinned strategy shrinks to 1 build
    let mut out3 = Vec::new();
    let mut err3 = Vec::new();
    let code3 = run_with_io(
        [
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "--format",
            "json",
            "features",
            "plan",
            "--no-cargo-probe",
            "--strategy",
            "user-pinned",
        ],
        &mut out3,
        &mut err3,
    );
    assert_eq!(code3, ExitCode::Pass, "stderr: {}", String::from_utf8_lossy(&err3));
    let pinned: Value = serde_json::from_slice(&out3).unwrap();
    assert_eq!(pinned["strategy"], "user-pinned");
    assert_eq!(pinned["planned_builds"].as_array().unwrap().len(), 1);
}

#[cfg(unix)]
#[test]
fn live_matrix_shares_metadata_but_rechecks_manifest_and_resolves_each_graph() {
    use contracts_frontend_rust::PINNED_NIGHTLY;
    use std::os::unix::fs::PermissionsExt;

    if !Command::new("rustup")
        .args(["toolchain", "list"])
        .output()
        .is_ok_and(|out| String::from_utf8_lossy(&out.stdout).contains(PINNED_NIGHTLY))
        && std::env::var("RUSTC_DRIVER_REQUIRE_LIVE").as_deref() != Ok("1")
        && std::env::var("ANTT_REQUIRE_REAL_TOOLS").as_deref() != Ok("1")
    {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_demo_workspace(root);

    // Trace the real pinned Cargo subprocesses without changing the test process environment.
    let wrapper = root.join("cargo");
    fs::write(
        &wrapper,
        r#"#!/bin/sh
set -eu
export PATH="$ORIGINAL_PATH"
case "$1" in
    +*) echo "$2" >> "$TRACE" ;;
esac
cargo "$@"
if [ "$2" = build ] && [ -n "${CHANGE_MANIFEST:-}" ]; then
    echo '# edited' >> "$CHANGE_MANIFEST"
fi
"#,
    )
    .unwrap();
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).unwrap();
    let trace = root.join("trace");
    let mut analyze = Command::new(env!("CARGO_BIN_EXE_contracts"));
    analyze
        .current_dir(root)
        .args([
            "features",
            "analyze",
            "--container",
            "never",
            "--format",
            "json",
        ])
        .env("ORIGINAL_PATH", std::env::var_os("PATH").unwrap())
        .env("PATH", root)
        .env("TRACE", &trace)
        .env("CARGO_NET_OFFLINE", "true")
        .env_remove("CHANGE_MANIFEST");
    let out = analyze.output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let fim: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(fim["active_axes"].as_array().unwrap().len(), 3);
    assert_eq!(fim["proof_status"], "unproved");
    assert_eq!(
        fs::read_to_string(&trace).unwrap(),
        "metadata\nbuild\nbuild\nbuild\nbuild\nbuild\n"
    );

    fs::remove_file(&trace).unwrap();
    let out = analyze
        .env("CHANGE_MANIFEST", root.join("Cargo.toml"))
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("manifest changed during feature probing")
    );
    assert_eq!(fs::read_to_string(trace).unwrap(), "metadata\nbuild\n");
}
