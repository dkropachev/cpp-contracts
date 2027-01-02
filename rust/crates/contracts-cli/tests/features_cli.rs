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

#[test]
#[ignore = "requires the pinned proof image and CPP_CONTRACTS_DRIVER_BIN"]
fn replay_requires_each_declared_dependency_and_enforces_live_budgets() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_demo_workspace(root);
    // A benchmark has its own rustc crate name but belongs to the parent.
    // It must never count as another compiler-linked dependency.
    fs::create_dir(root.join("app_crate/benches")).unwrap();
    fs::write(
        root.join("app_crate/benches/throughput.rs"),
        "#[cpp_contracts_macros::contract(ensures(true))]\nfn main() { app_crate::run_app(); }\n",
    )
    .unwrap();
    for package in ["app_crate", "core_crate"] {
        let cargo = root.join(package).join("Cargo.toml");
        let mut manifest = fs::read_to_string(&cargo).unwrap();
        if !manifest.contains("[dependencies]") {
            manifest.push_str("\n[dependencies]\n");
        }
        manifest
            .push_str("cpp-contracts-macros = { path = \"/workspace/rust/contracts-macros\" }\n");
        if package == "app_crate" {
            manifest.push_str("\n[[bench]]\nname = \"throughput\"\nharness = false\n");
        }
        fs::write(cargo, manifest).unwrap();
        let lib = root.join(package).join("src/lib.rs");
        let source = fs::read_to_string(&lib).unwrap().replace(
            "pub fn ",
            "#[cpp_contracts_macros::contract(ensures(true))]\npub fn ",
        );
        fs::write(lib, source).unwrap();
    }
    assert!(Command::new("cargo")
        .args(["generate-lockfile", "--offline"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    fs::create_dir(root.join("contracts")).unwrap();
    fs::write(
        root.join("contracts/boundaries.toml"),
        include_str!("../../contracts-boundaries/tests/fixtures/native-boundaries.toml")
            .replace("src/tls.cc", "app_crate/src/lib.rs")
            .replace("whole-file", "symbol-scoped"),
    )
    .unwrap();
    let manifest = root.join("contracts.toml");
    let text = fs::read_to_string(&manifest).unwrap().replace(
        "[features]",
        "[features]\ntarget_kinds = [\"lib\", \"bench\"]",
    ) + r#"
[rust_dependencies.basic]
package = "app_crate"
profile = "rust-dev"
dependencies = ["core_crate"]

[rust_dependencies.extra]
package = "app_crate"
profile = "rust-dev"
dependencies = ["core_crate"]
features = ["codec_a"]
no_default_features = true

[rust_checks]
deny_cleanup_only = true

[budgets]
max_cold_elapsed_ms = 600000
max_warm_elapsed_ms = 60000
max_peak_memory_kib = 4194304
"#;
    fs::write(&manifest, &text).unwrap();
    let invoke = |args: &[&str], expected| {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let command = [
            "contracts",
            "--container",
            "never",
            "--root",
            root.to_str().unwrap(),
            "--format",
            "json",
        ];
        let rc = run_with_io(command.iter().chain(args).copied(), &mut out, &mut err);
        let diagnostic = String::from_utf8(err).unwrap();
        assert_eq!(
            rc,
            expected,
            "{args:?}: {diagnostic} {}",
            String::from_utf8_lossy(&out)
        );
        (out, diagnostic)
    };
    let cargo = root.join("Cargo.toml");
    let target = root.join("target");
    let target = target.to_str().unwrap();
    let verify = |output: &str, flags: &[&str]| {
        let mut args = vec![
            "--output",
            output,
            "verify",
            "--manifest-path",
            cargo.to_str().unwrap(),
            "--target-dir",
            target,
            "--json",
        ];
        args.extend_from_slice(flags);
        invoke(&args, ExitCode::Pass);
    };
    let workspace = root.join("workspace.json");
    verify(
        workspace.to_str().unwrap(),
        &[
            "--all-targets",
            "--cargo-check",
            "--check-error-sources",
            "--profile",
            "rust-dev",
        ],
    );
    let basic = root.join("basic.json");
    let extra = root.join("extra.json");
    let basic = basic.to_str().unwrap();
    let extra = extra.to_str().unwrap();
    verify(basic, &["--dependency-group", "basic"]);
    verify(extra, &["--dependency-group", "extra"]);
    let receipt: Value = serde_json::from_slice(&fs::read(basic).unwrap()).unwrap();
    assert!(receipt["rust_builds"]
        .as_array()
        .unwrap()
        .iter()
        .any(|build| {
            build["target"] == serde_json::json!(["--bench", "throughput"])
                && !build["target_ids"].as_array().unwrap().is_empty()
        }));
    let cache = root.join("cache.json");
    let replay = |reports: &[&str], expected| {
        let mut args = vec![
            "scorecard",
            "--verify",
            workspace.to_str().unwrap(),
            "--rust-target-dir",
            target,
            "--rust-cache-report",
            cache.to_str().unwrap(),
            "--require-rust-budgets",
        ];
        for report in reports {
            args.extend(["--dep-verify", *report]);
        }
        invoke(&args, expected)
    };
    let (out, _) = replay(&[extra, basic], ExitCode::Pass);
    let card: Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(card["integrity"]["replay_equivalent"], true);
    assert_eq!(card["trust"]["imported_verified_dependencies"], 1);
    let baseline = root.join("baseline.json");
    fs::write(&baseline, &out).unwrap();
    let (_, error) = invoke(
        &[
            "scorecard",
            "--verify",
            workspace.to_str().unwrap(),
            "--dep-verify",
            basic,
            "--dep-verify",
            extra,
            "--rust-target-dir",
            target,
            "--rust-cache-report",
            cache.to_str().unwrap(),
            "--baseline",
            baseline.to_str().unwrap(),
            "--fail-on-regression",
            "--require-rust-complete",
        ],
        ExitCode::GateFailed,
    );
    let diagnostics: Value = serde_json::from_str(&error).unwrap();
    assert_eq!(diagnostics["exit_code"], 1);
    assert!(error.contains("SpecificationAdequacy") && error.contains("ExecutablePreservation"));
    assert!(error.contains("incomplete specialization evidence"), "{error}");
    assert!(error.contains("incomplete memory evidence"), "{error}");

    // Memory and specialization checks must compose with dependency replay.
    // An imported library cannot discharge either workspace obligation.
    let compiled = root.join("compiled.json");
    let compiled = compiled.to_str().unwrap();
    let (_, diagnostic) = invoke(&[
        "--output", compiled, "verify", "--manifest-path", cargo.to_str().unwrap(),
        "--all-targets", "--check-error-sources", "--require-specializations", "--require-memory",
        "--target-dir", target, "--profile", "rust-dev", "--json",
    ], ExitCode::GateFailed);
    assert!(diagnostic.contains("open specialization"), "{diagnostic}");
    assert!(diagnostic.contains("open memory obligation"), "{diagnostic}");
    let (out, diagnostic) = invoke(&[
        "scorecard", "--verify", compiled, "--dep-verify", basic, "--dep-verify", extra,
        "--rust-target-dir", target, "--require-rust-specializations", "--require-rust-memory",
    ], ExitCode::GateFailed);
    assert!(diagnostic.contains("open specialization"), "{diagnostic}");
    assert!(diagnostic.contains("open memory obligation"), "{diagnostic}");
    let checked: Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(checked["trust"]["imported_verified_dependencies"], 1);
    for (reports, reason) in [
        (vec![], "expected 2"),
        (vec![extra], "expected 2"),
        (vec![basic, basic], "duplicate dependency"),
        (
            vec![workspace.to_str().unwrap(), extra],
            "no matching report for rust_dependencies.basic",
        ),
    ] {
        let (_, error) = replay(&reports, ExitCode::ToolOrIntegrityError);
        assert!(error.contains(reason), "{error}");
        let diagnostics: Value = serde_json::from_str(&error).unwrap();
        assert_eq!(diagnostics["exit_code"], 2);
    }
    fs::write(
        &manifest,
        text.replace("max_warm_elapsed_ms = 60000", "max_warm_elapsed_ms = 1"),
    )
    .unwrap();
    let (_, error) = replay(&[basic, extra], ExitCode::GateFailed);
    assert!(
        error.contains("rust-dev budget failed") && error.contains("warm.elapsed_ms"),
        "{error}"
    );
    let metrics: Value = serde_json::from_slice(&fs::read(&cache).unwrap()).unwrap();
    assert_eq!(metrics["rust-dev"]["budget"]["passed"], false);
    let candidate = root.join("candidate.json");
    fs::write(&candidate, "preserve this baseline").unwrap();
    let (out, diagnostic) = invoke(
        &[
            "scorecard",
            "--verify",
            workspace.to_str().unwrap(),
            "--rust-target-dir",
            target,
            "--rust-cache-report",
            cache.to_str().unwrap(),
            "--dep-verify",
            basic,
            "--dep-verify",
            extra,
            "--require-rust-budgets",
            "--compact-rust-baseline",
            "--output",
            candidate.to_str().unwrap(),
        ],
        ExitCode::GateFailed,
    );
    assert!(
        diagnostic.contains("rust-dev budget failed"),
        "{diagnostic}"
    );
    assert!(out.is_empty());
    assert_eq!(
        fs::read_to_string(candidate).unwrap(),
        "preserve this baseline"
    );
    let (_, mixed) = replay(&[basic, basic], ExitCode::ToolOrIntegrityError);
    assert!(mixed.contains("duplicate dependency report"), "{mixed}");
    assert!(mixed.contains("rust-dev budget failed"), "{mixed}");

    fs::write(
        &manifest,
        text.replace(
            "[rust_checks]",
            "[rust_checks]\nmin_postconditions = 1\nmin_protocol_claims = 1\nmin_proved_protocols = 1\nmin_annotations = 1",
        ),
    )
    .unwrap();
    let (_, error) = replay(&[basic, extra], ExitCode::GateFailed);
    assert!(error.contains("0 postconditions") && error.contains("0 protocol claims"));
    assert!(error.contains("0 conditional protocol proofs") && error.contains("0 distinct annotations"));

    fs::write(&manifest, &text).unwrap();
    let shard = root.join("shard.json");
    verify(
        shard.to_str().unwrap(),
        &[
            "--feature-plan",
            "--shard",
            "1/1",
            "--cargo-check",
            "--check-error-sources",
            "--profile",
            "rust-dev",
        ],
    );
    let limits = root.join("limits.json");
    let reconcile = [
        "features",
        "reconcile",
        "--profile",
        "rust-dev",
        "--report",
        shard.to_str().unwrap(),
        "--replay",
        "--target-dir",
        target,
        "--rust-limits",
        limits.to_str().unwrap(),
    ];
    fs::write(
        &limits,
        r#"[{"dimension":"safety","min_coverage_percent":100},
            {"dimension":"safety","per_build":true,"max_errors":0}]"#,
    )
    .unwrap();
    let (out, _) = invoke(&reconcile, ExitCode::Pass);
    let report: Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["limit_failures"], serde_json::json!([]));
    let checks = report["limit_checks"].as_array().unwrap();
    let builds = report["shards"][0]["builds"].as_u64().unwrap() as usize;
    assert_eq!(
        checks.len(),
        report["projections"].as_array().unwrap().len() + builds
    );
    assert!(checks.iter().all(|row| row["passed"] == true));
    assert_eq!(
        checks
            .iter()
            .filter(|row| row["metric"] == "max_errors")
            .count(),
        builds
    );
    assert_eq!(report["equivalence"], "unproved");
    let mut complete = reconcile.to_vec();
    complete.push("--require-complete");
    let (out, _) = invoke(&complete, ExitCode::GateFailed);
    let report: Value = serde_json::from_slice(&out).unwrap();
    assert!(report["limit_failures"]
        .as_array()
        .unwrap()
        .iter()
        .any(|s| s
            .as_str()
            .unwrap()
            .contains("feature equivalence is unproved")));
    let mut duplicate = reconcile.to_vec();
    duplicate.extend_from_slice(&["--report", shard.to_str().unwrap()]);
    let (_, error) = invoke(&duplicate, ExitCode::ToolOrIntegrityError);
    assert!(error.contains("rust-dev shard 1/2"), "{error}");
    fs::write(
        &manifest,
        text.replace("[rust_checks]", "[rust_checks]\nfeature_shards.rust-dev = 2"),
    )
    .unwrap();
    let (_, error) = invoke(&reconcile, ExitCode::ToolOrIntegrityError);
    assert!(error.contains("rust-dev requires 2 feature shards"), "{error}");
    fs::write(&manifest, &text).unwrap();
    fs::write(
        &limits,
        r#"[{"dimension":"functional","min_coverage_percent":100}]"#,
    )
    .unwrap();
    let (out, error) = invoke(&reconcile, ExitCode::GateFailed);
    let report: Value = serde_json::from_slice(&out).unwrap();
    let failures = report["limit_failures"].as_array().unwrap();
    let projections = report["projections"].as_array().unwrap();
    assert_eq!(failures.len(), projections.len());
    let cells = report["shards"][0]["cells"].as_array().unwrap();
    let mut saw_reuse = false;
    for projection in projections {
        let request = &projection["request"];
        let total = projection["builds"].as_array().unwrap().iter()
            .filter_map(|b| b["source"]["target_count"].as_u64())
            .sum::<u64>();
        assert_eq!(projection["target_count"], total);
        assert_eq!(projection["counts"]["functional"]["outstanding"], total);
        let physical = cells.iter().find(|c| c["request"] == *request)
            .and_then(|c| c["target_count"].as_u64()).unwrap_or_default();
        if total > physical {
            saw_reuse = true;
            assert!(failures.iter().any(|s| s.as_str().unwrap().contains(
                &format!("request {request} Functional 0/{total}")
            )));
        }
    }
    assert!(saw_reuse);
    assert!(
        error.contains("rust-dev shard 1/1 request 0 Functional"),
        "{error}"
    );

    // Reseal a substituted compiler digest. The plan and all target counts
    // are unchanged, so only reconstruction can detect the substitution.
    let mut receipt: contracts_verify::VerificationReceipt =
        serde_json::from_slice(&fs::read(&shard).unwrap()).unwrap();
    receipt.rust_builds[0].compiler_sha256 = "0".repeat(64);
    receipt.receipt_sha256 = receipt.compute_sha256().unwrap();
    receipt.verify_integrity().unwrap();
    fs::write(&shard, serde_json::to_vec(&receipt).unwrap()).unwrap();
    let (_, error) = invoke(&reconcile, ExitCode::ToolOrIntegrityError);
    assert!(error.contains("rust-dev shard 1/1"), "{error}");
}
