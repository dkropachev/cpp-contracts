//! All positive and negative inputs come from live Cargo compilations.
//! CI builds the driver and requires the proof image on the live run.
use contracts_antt::{AnTTError, AnTTReceipt, AnTTRunner};
use contracts_exec::rust_m2::refinement;
use serde_json::Value;
use std::{fs, path::Path, process::Command};

fn command() -> Option<Command> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .unwrap();
    let driver = std::env::var_os("CPP_CONTRACTS_DRIVER_BIN")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| root.join("rust/driver/target/debug/cpp-contracts-rustc-driver"));
    if !driver.is_file() || AnTTRunner::discover().is_err() {
        assert!(
            std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none()
                || std::env::var_os("RUSTC_DRIVER_REQUIRE_LIVE").is_none(),
            "the pinned driver and both AnTT kernels are required"
        );
        return None;
    }
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_contracts"));
    cmd.current_dir(&root)
        .args([
            "--container",
            "never",
            "exec",
            "rust",
            "--check-mir",
            "--manifest-path",
            "tests/fixtures/mir-preservation/Cargo.toml",
            "--package",
            "mir-preservation",
            "--json",
            "--driver-bin",
        ])
        .arg(driver);
    Some(cmd)
}

fn run(cmd: &mut Command, expected: i32) -> Value {
    let output = cmd.output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn check_profile(profile: &Value, count: usize) {
    let build = &profile["build"];
    assert_eq!(build["compiler"]["crate"], "renamed_exchange");
    let instances = profile["instances"].as_object().unwrap();
    let rows = build["inventory"]["instances"].as_array().unwrap();
    assert_eq!(rows.len(), instances.len());
    assert!(!build["compiler"]["artifact_sha256"]
        .as_object()
        .unwrap()
        .is_empty());
    let mut proofs = 0;
    for row in rows {
        let key = format!(
            "{}@{}",
            row["instance_id"].as_str().unwrap(),
            row["unit"].as_str().unwrap()
        );
        let result = &instances[&key];
        if !row["local_item"].as_bool().unwrap() {
            assert_eq!(result["status"], "unproved");
            continue;
        }
        assert_eq!(result["status"], "proved");
        assert!(result["external_premises"].as_array().unwrap().is_empty());
        let receipt: AnTTReceipt = serde_json::from_value(result["receipt"].clone()).unwrap();
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.dual_kernel.shown_theorems.len(), 3);
        assert!(receipt.dual_kernel.saw_kernel_new && receipt.dual_kernel.saw_kernel_proved);
        assert!(receipt.dual_kernel.axioms_none_count >= 3);
        assert!(!receipt.allow_axioms_used && !receipt.allow_holes_used);
        assert!(receipt
            .oantt_digests
            .values()
            .all(|m| m.axioms_count == 0 && m.holes_count == 0));
        proofs += 1;
    }
    assert_eq!(proofs, count);
}

fn reject_dead_locals(profile: &Value) {
    let row = &profile["build"]["inventory"]["instances"][0];
    let build = profile["build_sha256"].as_str().unwrap();
    // Find the local that saves the old cell. Removing its StorageLive
    // leaves StorageDead markers on the return paths, so this slot cannot
    // be implicitly live at function entry.
    let mut missing = row.clone();
    let entry = missing["pair"]["mir"]["blocks"][0]["statements"]
        .as_array_mut()
        .unwrap();
    let write = entry
        .iter()
        .position(|s| s["value"]["copy"][1] == "*")
        .unwrap();
    let slot = entry[write]["dest"][0].clone();
    let marker = entry
        .iter()
        .position(|s| s["storage_live"] == slot)
        .unwrap();
    assert!(marker < write);
    entry.remove(marker);
    assert_eq!(
        refinement::project(build, &missing, true).unwrap_err(),
        "unsupported pre-optimization MIR"
    );

    let mut dead = row.clone();
    dead["pair"]["mir"]["blocks"][0]["statements"][marker] =
        serde_json::json!({"storage_dead": slot});
    assert!(refinement::project(build, &dead, true).is_err());

    // Keep the allocation and the store, but end its lifetime before
    // the read on just one branch. The other path remains well formed.
    let mut after = row.clone();
    let blocks = after["pair"]["mir"]["blocks"].as_array_mut().unwrap();
    let branch = blocks
        .iter_mut()
        .skip(1)
        .find(|b| {
            b["statements"]
                .as_array()
                .unwrap()
                .iter()
                .any(|s| s["value"]["copy"][0] == slot)
        })
        .unwrap();
    branch["statements"]
        .as_array_mut()
        .unwrap()
        .insert(0, serde_json::json!({"storage_dead": slot}));
    assert!(refinement::project(build, &after, true).is_err());
    eprintln!(
        "{}/{} rejected unallocated write and read after StorageDead",
        profile["build"]["compiler"]["profile"], row["instance_id"]
    );
}

#[test]
fn replay_is_fresh_and_rejects_changed_optimization() {
    let Some(mut cmd) = command() else { return };
    let positive = run(&mut cmd, 0);
    assert_eq!(positive["complete"], true);
    assert_eq!(positive["executable_proved"], false);
    assert_eq!(positive["progress_discharged_by_safety"], false);
    for name in ["rust-dev", "rust-release"] {
        let profile = &positive["profiles"][name];
        check_profile(profile, 2);
        reject_dead_locals(profile);
        let replay = &positive["replay"][name];
        assert_eq!(
            replay["clean_sha256"],
            contracts_schema::canonical_json_sha256(profile).unwrap()
        );
        assert_eq!(replay["clean_sha256"], replay["incremental_sha256"]);
        assert_eq!(profile["definitions"].as_object().unwrap().len(), 1);
        assert_eq!(profile["instances"].as_object().unwrap().len(), 2);
    }
    let tmp = tempfile::tempdir().unwrap();
    let receipt = tmp.path().join("clean.json");
    fs::write(&receipt, serde_json::to_vec(&positive).unwrap()).unwrap();
    cmd.arg("--expected-mir").arg(&receipt);
    assert_eq!(run(&mut cmd, 0), positive);
    let stale = cmd
        .env("CARGO_PROFILE_DEV_OPT_LEVEL", "1")
        .output()
        .unwrap();
    assert_eq!(stale.status.code(), Some(2));
    let message = String::from_utf8_lossy(&stale.stderr);
    assert!(
        message.contains("stale MIR obligation rust-dev/"),
        "{message}"
    );
    eprintln!("optimization replay rejected: {message}");
}

#[test]
fn branch_cleanup_and_mutated_live_mir() {
    let Some(mut cmd) = command() else { return };
    let actual = run(cmd.args(["--features", "cleanup"]), 1);
    assert_eq!(actual["complete"], false); // External functions and shims.
    let runner = AnTTRunner::discover().unwrap();
    for name in ["rust-dev", "rust-release"] {
        let profile = &actual["profiles"][name];
        check_profile(profile, 4);
        let build = profile["build_sha256"].as_str().unwrap();
        let rows = profile["build"]["inventory"]["instances"]
            .as_array()
            .unwrap();
        let owners: Vec<_> = rows
            .iter()
            .filter(|row| row["pair"]["mir"]["signature"][1]["role"] == "owner")
            .collect();
        assert_eq!(owners.len(), 2);
        let (first, second) = (owners[0], owners[1]);
        assert_eq!(first["def_hash"], second["def_hash"]);
        assert_ne!(first["instance_id"], second["instance_id"]);
        let mut swapped = first.clone();
        swapped["instance_id"] = second["instance_id"].clone();
        assert!(refinement::project(build, &swapped, true)
            .unwrap_err()
            .contains("unmatched instance"));
        eprintln!(
            "{name}/{} rejected exchanged identity",
            first["instance_id"]
        );

        let mut lost_store = first.clone();
        let stores = lost_store["pair"]["optimized"]["blocks"][0]["statements"]
            .as_array_mut()
            .unwrap();
        let position = stores.iter().position(|s| s["dest"][1] == "*").unwrap();
        stores.remove(position);
        let mutated = refinement::project(build, &lost_store, true).unwrap();
        assert!(matches!(
            runner.verify_project(&mutated),
            Err(AnTTError::ElaborationFailed {
                exit_code: Some(_),
                ..
            } | AnTTError::DualKernelFailed {
                exit_code: Some(_),
                ..
            })
        ));
        eprintln!(
            "{name}/{} rejected removed store at {}",
            first["instance_id"], mutated.shown_theorems[1]
        );

        let mut lost_drop = first.clone();
        let blocks = lost_drop["pair"]["optimized"]["blocks"]
            .as_array_mut()
            .unwrap();
        let drop = blocks.iter_mut().find(|b| b["kind"] == "drop").unwrap();
        drop["kind"] = "goto".into();
        drop["successors"] = serde_json::json!([drop["normal"]]);
        assert!(refinement::project(build, &lost_drop, true).is_err());
        eprintln!("{name}/{} rejected omitted cleanup", first["instance_id"]);
    }
}

#[test]
fn missing_and_inlined_bodies_remain_in_the_inventory() {
    let Some(mut cmd) = command() else { return };
    let report = run(
        cmd.args(["--profiles", "rust-release", "--features", "unmatched"]),
        1,
    );
    let profile = &report["profiles"]["rust-release"];
    let definitions = profile["definitions"].as_object().unwrap();
    assert_eq!(definitions.len(), 4);
    assert!(definitions.values().any(|v| v == "elimination-unproved"));
    assert!(definitions.values().any(|v| v == "inlined-unproved"));
    assert!(profile["build"]["inventory"]["instances"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| !r["inlined"].as_array().unwrap().is_empty()));
    assert_eq!(profile["complete"], false);
}

// A release-only Cargo feature adds unproved definitions. Checking the
// default build instead would give an incorrect complete verdict.
#[test]
fn mir_uses_declared_profiles_and_rejects_stale_feature_evidence() {
    let Some(mut cmd) = command() else { return };
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("contracts.toml");
    let write_profile = |features: &str, target: &str| {
        fs::write(
            &config,
            format!(
                r#"schema_version=1
[project]
name="mir-preservation"
language="rust"
source_roots=["src"]
exclude_prefixes=["target"]
[toolchain]
image="local/proof"
lock_file="toolchain.lock.json"
antt_kernel="both"
allow_axioms=false
allow_holes=false
[boundaries]
registry="boundaries.toml"
[profiles.shipping]
cargo_profile="release"
cfgs=["proof_cfg"]
rustflags=["-Cdebuginfo=0"]
features=[{features}]
target_triple="{target}"
"#
            ),
        )
        .unwrap();
    };
    let target = "x86_64-unknown-linux-gnu";
    write_profile("", target);
    cmd.arg("--config")
        .arg(&config)
        .args(["--profiles", "shipping"]);
    let original = run(&mut cmd, 0);
    let compiler = &original["profiles"]["shipping"]["build"]["compiler"];
    assert_eq!(compiler["cargo_profile"], "release");
    let args = compiler["rustc_args"].as_array().unwrap();
    for flag in ["proof_cfg", "-Cdebuginfo=0"] {
        assert!(args.iter().any(|arg| arg == flag), "{args:?}");
    }
    write_profile("\"unmatched\"", target);
    let configured = run(&mut cmd, 1);
    let profile = &configured["profiles"]["shipping"];
    assert_eq!(profile["definitions"].as_object().unwrap().len(), 4);
    assert_eq!(
        profile["build"]["compiler"]["requested_features"],
        serde_json::json!(["unmatched"])
    );
    write_profile("", target);
    let mut explicit = command().unwrap();
    explicit.arg("--config").arg(&config).args([
        "--profiles",
        "shipping",
        "--features",
        "unmatched",
    ]);
    assert_eq!(run(&mut explicit, 1), configured);
    let receipt = dir.path().join("receipt.json");
    fs::write(&receipt, serde_json::to_vec(&original).unwrap()).unwrap();
    cmd.arg("--expected-mir").arg(&receipt);
    write_profile("\"unmatched\"", target);
    let stale = cmd.output().unwrap();
    assert_eq!(stale.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&stale.stderr).contains("stale MIR"));
    write_profile("", "aarch64-unknown-linux-gnu");
    let wrong = cmd.output().unwrap();
    assert_eq!(wrong.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&wrong.stderr).contains("target differs from shipping"));
}
