//! Exercise the pinned driver and both kernels. Every mutation starts with a
//! complete, freshly compiled workspace and is sealed again before replay.
#[path = "../../contracts-gate/tests/support/dimensions.rs"]
mod dimensions;
#[path = "rust_replay/poll_state.rs"]
mod poll_state;

use contracts_verify::VerificationReceipt;
use serde_json::Value;
use std::{fs, path::Path, process::Command};

fn common_args(root: &Path) -> [&str; 6] {
    [
        "--root",
        root.to_str().unwrap(),
        "--container",
        "never",
        "--format",
        "json",
    ]
}

fn invoke(root: &Path, args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_contracts"))
        .current_dir(root)
        .args(common_args(root))
        .args(args)
        .output()
        .unwrap()
}

fn contracts(root: &Path, args: &[&str]) -> Result<Value, String> {
    let output = invoke(root, args);
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    Ok(serde_json::from_slice(&output.stdout).unwrap())
}

fn create_workspace(root: &Path) {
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
name="envelope"
version="0.1.0"
edition="2021"
[features]
detailed=[]
[dependencies]
cpp-contracts-macros={{path={macros:?}}}
"#
        ),
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"
use cpp_contracts_macros::contract;
#[inline(never)]
#[contract(ensures(result == present))]
pub fn supported(present: bool) -> bool { present }
#[cfg(feature="detailed")]
#[inline(never)]
#[contract(ensures(result == (enabled && allowed)))]
pub fn detailed(enabled: bool, allowed: bool) -> bool { enabled && allowed }
#[cfg(not(feature="detailed"))]
#[inline(never)]
#[contract(ensures(result == (enabled || allowed)))]
pub fn standard(enabled: bool, allowed: bool) -> bool { enabled || allowed }
"#,
    )
    .unwrap();
    fs::write(
        root.join("boundaries.toml"),
        include_str!("../../contracts-boundaries/tests/fixtures/native-boundaries.toml")
            .replace("src/tls.cc", "src/lib.rs")
            .replace("whole-file", "symbol-scoped"),
    )
    .unwrap();
    fs::write(
        root.join("contracts.toml"),
        r#"
schema_version=1
[project]
name="envelope"
language="rust"
source_roots=["src"]
exclude_prefixes=["target"]
[toolchain]
image="example/verification"
lock_file="toolchain.lock.json"
antt_kernel="both"
allow_axioms=false
allow_holes=false
[boundaries]
registry="boundaries.toml"
[profiles.instrumented]
cargo_profile="dev"
features=["detailed"]
[profiles.shipping]
cargo_profile="release"
[features]
packages=["envelope"]
target_kinds=["lib"]
"#,
    )
    .unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn compiled_profiles_reconcile_independently_of_order_and_reject_resealed_changes() {
    use serde_json::json;

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    let target_dir = root.join("target");
    let target = target_dir.to_str().unwrap();
    let verify = |name, path| -> VerificationReceipt {
        let value = contracts(
            root,
            &[
                "verify",
                "--all-targets",
                "--manifest-path",
                "Cargo.toml",
                "--profile",
                name,
                "--target-dir",
                target,
                "--output",
                path,
                "--json",
            ],
        )
        .unwrap();
        let report: VerificationReceipt = serde_json::from_value(value).unwrap();
        report.verify_integrity().unwrap();
        assert_eq!(report.target_count, 2);
        assert_eq!(report.proved_count, 2);
        assert!(!report.rust_builds[0]
            .instance_ids
            .as_ref()
            .unwrap()
            .is_empty());
        report
    };
    let dev = verify("instrumented", "dev.json");
    let release = verify("shipping", "release.json");
    assert_ne!(
        dev.rust_builds[0].compiler_sha256,
        release.rust_builds[0].compiler_sha256
    );
    assert!(dev
        .verdicts
        .iter()
        .any(|v| v.qualified_name == "envelope::detailed"));
    assert!(release
        .verdicts
        .iter()
        .any(|v| v.qualified_name == "envelope::standard"));
    let run = |paths: &[&str], options: &[&str]| {
        let mut args = vec!["scorecard", "--rust-target-dir", target];
        for path in paths {
            args.extend(["--verify", path]);
        }
        args.extend_from_slice(options);
        invoke(root, &args)
    };
    let replay = |paths: &[&str], output: &str| {
        let out = run(paths, &["--rust-cache-report", output]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let card: Value = serde_json::from_slice(&out.stdout).unwrap();
        let cache: Value = serde_json::from_slice(&fs::read(root.join(output)).unwrap()).unwrap();
        for receipt in [&dev, &release] {
            let [build] = receipt.rust_builds.as_slice() else {
                panic!("expected a single library");
            };
            let profile = build.profile.as_str();
            let live = &card["rust_profiles"][profile];
            assert_eq!(live["receipt_sha256"], receipt.receipt_sha256);
            assert_eq!(live["receipt_sha256"], cache[profile]["receipt_sha256"]);
            assert_eq!(live["builds"][&build.compiler_sha256]["target_count"], 2);
            assert_eq!(
                cache[profile]["receipt_sha256"],
                cache[profile]["warm_receipt_sha256"]
            );
            assert_eq!(live["target_count"], 2);
        }
        (card, cache)
    };
    let mut mutations = serde_json::Map::new();
    let mut reject = |case: &str, paths: &[&str], options: &[&str]| {
        let out = run(paths, options);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{case}: {stderr}");
        assert!(out.stdout.is_empty(), "{case}");
        let diagnostic: Value = serde_json::from_slice(&out.stderr).unwrap();
        assert_eq!(diagnostic["exit_code"], 2);
        let [reason] = diagnostic["reasons"].as_array().unwrap().as_slice() else {
            panic!("{case}: {stderr}");
        };
        // Inventory differences are JSON embedded in the CLI's reason string.
        let message = reason.as_str().unwrap();
        let detail = message
            .strip_prefix("contracts scorecard: Rust replay failed: ")
            .and_then(|s| serde_json::from_str::<Value>(s).ok())
            .unwrap_or_else(|| reason.clone());
        mutations.insert(
            case.into(),
            json!({"exit_code": diagnostic["exit_code"], "error": detail}),
        );
        detail
    };
    let (card, cache) = replay(&["dev.json", "release.json"], "cache.json");
    // Reject an aggregate-only baseline before attempting either replay,
    // even if the supplied inventory is missing a profile as well.
    let mut aggregate_only = card.clone();
    aggregate_only
        .as_object_mut()
        .unwrap()
        .remove("rust_profiles");
    fs::write(
        root.join("old.json"),
        serde_json::to_vec(&aggregate_only).unwrap(),
    )
    .unwrap();
    let error = reject(
        "aggregate_only_baseline",
        &["dev.json"],
        &[
            "--baseline",
            "old.json",
            "--rust-cache-report",
            "unused.json",
        ],
    );
    assert!(
        error
            .as_str()
            .unwrap()
            .contains("missing Rust baseline profiles"),
        "{error}"
    );
    assert!(!root.join("unused.json").exists());
    // Even authentic, freshly generated check reports cannot replace the
    // instance inventories required by a compiled baseline.
    fs::write(
        root.join("baseline.json"),
        serde_json::to_vec(&card).unwrap(),
    )
    .unwrap();
    for (profile, path) in [
        ("instrumented", "dev-check.json"),
        ("shipping", "release-check.json"),
    ] {
        let checked = contracts(
            root,
            &[
                "verify",
                "--all-targets",
                "--cargo-check",
                "--manifest-path",
                "Cargo.toml",
                "--profile",
                profile,
                "--target-dir",
                target,
                "--output",
                path,
                "--json",
            ],
        )
        .unwrap();
        assert_eq!(checked["rust_builds"][0]["cargo_check"], true);
    }
    let downgraded = contracts(
        root,
        &[
            "scorecard",
            "--rust-target-dir",
            target,
            "--baseline",
            "baseline.json",
            "--verify",
            "dev-check.json",
            "--verify",
            "release-check.json",
        ],
    )
    .unwrap();
    assert_eq!(downgraded["comparison"]["passed"], false);
    let regressions = downgraded["comparison"].to_string();
    for name in ["instrumented", "shipping"] {
        assert!(
            regressions.contains(&format!(
                "{name} envelope --lib lost its codegen instance inventory"
            )),
            "{regressions}"
        );
    }

    let write = |mut r: VerificationReceipt| {
        r.receipt_sha256 = r.compute_sha256().unwrap();
        r.verify_integrity().unwrap();
        fs::write(root.join("changed.json"), serde_json::to_vec(&r).unwrap()).unwrap();
        r.receipt_sha256
    };
    let mut reordered = dev.clone();
    reordered.verdicts.reverse();
    let build = &mut reordered.rust_builds[0];
    build.target_ids.reverse();
    build.annotations.reverse();
    build.delegations.reverse();
    build.structured.reverse();
    build.instance_ids.as_mut().unwrap().reverse();
    let reordered_sha = write(reordered);
    assert_ne!(reordered_sha, dev.receipt_sha256);
    let (second, reordered_cache) =
        replay(&["release.json", "changed.json"], "reordered-cache.json");
    assert_eq!(card["rust_profiles"], second["rust_profiles"]);
    let missing = reject("missing_profile", &["dev.json"], &[]);
    assert_eq!(missing["missing"], json!(["shipping"]));
    assert_eq!(missing["unexpected"], json!([]));

    let all = ["dev.json", "release.json", "changed.json"];
    write(dev.clone());
    let duplicate = reject("duplicate_profile", &all, &[]);
    assert!(duplicate
        .as_str()
        .unwrap()
        .contains("duplicate Rust profile instrumented"));
    let mut extra = dev.clone();
    extra.profile = extra.profile.replacen("instrumented", "undeclared", 1);
    extra.rust_builds[0].profile = "undeclared".into();
    write(extra);
    let unexpected = reject("undeclared_profile", &all, &[]);
    assert_eq!(unexpected["missing"], json!([]));
    assert_eq!(unexpected["unexpected"], json!(["undeclared"]));

    let mut reject_edit = |case: &str, r| {
        write(r);
        reject(case, &["changed.json", "release.json"], &[])
    };
    fn differences(error: &Value) -> &[Value] {
        assert_eq!(error["obligation"], "Rust target inventory", "{error}");
        error["differences"].as_array().unwrap()
    }
    let mut changed = dev.clone();
    let b = &mut changed.rust_builds[0];
    let removed = b.target_ids.pop().unwrap();
    b.annotations.pop();
    b.delegations.pop();
    b.structured.pop();
    changed.verdicts.retain(|v| v.target_id != removed);
    let reduced = VerificationReceipt::build_with_inventory(
        changed.suite,
        changed.profile,
        changed.verdicts,
        changed.rust_builds,
    )
    .unwrap();
    let missing = reject_edit("missing_definition", reduced);
    assert!(differences(&missing)
        .iter()
        .any(|d| d["target"] == removed && d["reason"] == "missing definition"));
    let mut changed = dev.clone();
    let b = &mut changed.rust_builds[0];
    b.target_ids[0] = b.target_ids[1].clone();
    let repeated = b.target_ids[0].clone();
    let duplicate = reject_edit("duplicate_target", changed);
    assert!(duplicate
        .as_str()
        .unwrap()
        .contains(&format!("duplicate target {repeated}")));
    let mut changed = dev.clone();
    changed.rust_builds[0].compiler_sha256 = release.rust_builds[0].compiler_sha256.clone();
    let substituted = reject_edit("substituted_mir", changed);
    assert!(differences(&substituted).iter().any(|d| {
        d["obligation"] == "compiler inputs, dependency or MIR evidence"
            && d["submitted"] == release.rust_builds[0].compiler_sha256
            && d["live"] == dev.rust_builds[0].compiler_sha256
    }));
    let mut changed = dev.clone();
    let instance = changed.rust_builds[0]
        .instance_ids
        .as_mut()
        .unwrap()
        .pop()
        .unwrap();
    let missing = reject_edit("missing_instance", changed);
    assert!(differences(&missing).iter().any(|d| {
        d["obligation"] == "rustc codegen instances" && d["missing"] == json!([instance])
    }));
    let mut changed = dev.clone();
    changed.rust_builds.push(changed.rust_builds[0].clone());
    let duplicate = reject_edit("duplicate_build", changed);
    assert!(duplicate
        .as_str()
        .unwrap()
        .contains("duplicate Cargo build"));

    let source = root.join("src/lib.rs");
    let existing = fs::read_to_string(&source).unwrap();
    fs::write(source,format!("{existing}\n#[contract(ensures(result == flag))]\npub fn added(flag: bool) -> bool {{ flag }}\n")).unwrap();
    let stale = reject("stale_source", &["dev.json", "release.json"], &[]);
    let changes = differences(&stale);
    let added = changes
        .iter()
        .find(|d| d["name"] == "envelope::added")
        .unwrap();
    assert!(changes
        .iter()
        .any(|d| { d["reason"] == "missing definition" && d["target"] == added["target"] }));

    if let Some(dir) = std::env::var_os("CONTRACTS_RUST_INVENTORY_EVIDENCE") {
        let mut profiles = serde_json::Map::new();
        for receipt in [&dev, &release] {
            let b = &receipt.rust_builds[0];
            let name = b.profile.as_str();
            let live = &card["rust_profiles"][name];
            let reordered = &second["rust_profiles"][name];
            let verdicts: Vec<_> = receipt
                .verdicts
                .iter()
                .map(|v| {
                    json!({
                        "target_id": v.target_id, "qualified_name": v.qualified_name,
                        "proof_status": v.proof_status,
                    })
                })
                .collect();
            profiles.insert(
                name.into(),
                json!({
                    "package": b.package, "crate_name": b.crate_name, "target": b.target,
                    "cargo_profile": b.cargo_profile, "target_triple": b.target_triple,
                    "features": b.features, "no_default_features": b.no_default_features,
                    "compiler_sha256": b.compiler_sha256, "target_ids": b.target_ids,
                    "instance_ids": b.instance_ids, "verdicts": verdicts,
                    "receipt_sha256": receipt.receipt_sha256, "target_count": receipt.target_count,
                    "clean_receipt_sha256": cache[name]["receipt_sha256"],
                    "warm_receipt_sha256": cache[name]["warm_receipt_sha256"],
                    "targets_sha256": live["targets_sha256"],
                    "reordered_receipt_sha256": reordered["receipt_sha256"],
                    "reordered_warm_receipt_sha256": reordered_cache[name]["warm_receipt_sha256"],
                    "reordered_targets_sha256": reordered["targets_sha256"],
                }),
            );
        }
        let evidence = json!({
            "schema_version": 1,
            "profiles": profiles,
            "reordered": {
                "input_profiles": [release.rust_builds[0].profile, dev.rust_builds[0].profile],
                "instrumented_input_sha256": reordered_sha,
                "equivalent": card["rust_profiles"] == second["rust_profiles"],
            },
            "mutations": mutations,
            "check_only_regressions": downgraded["comparison"]["regressions"],
        });
        fs::write(
            Path::new(&dir).join("inventory.json"),
            serde_json::to_vec_pretty(&evidence).unwrap(),
        )
        .unwrap();
    }
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn projected_feature_requests_reference_real_builds_and_reject_substitution() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    let manifest = root.join("Cargo.toml");
    fs::write(
        &manifest,
        fs::read_to_string(&manifest).unwrap().replace(
            "detailed=[]",
            r#"detailed=[]
default=["forwarded"]
forwarded=["gated"]
gated=[]
[[bin]]
name="gated-bin"
path="src/main.rs"
required-features=["gated"]"#,
        ),
    )
    .unwrap();
    fs::write(
        root.join("src/main.rs"),
        "#[cpp_contracts_macros::contract(ensures(true))] fn main() {}",
    )
    .unwrap();
    let lib = root.join("src/lib.rs");
    fs::write(
        &lib,
        fs::read_to_string(&lib).unwrap()
            + r#"
#[cfg(feature="forwarded")]
#[contract(ensures(result == flag))]
pub fn via_forwarding(flag: bool) -> bool { flag }
"#,
    )
    .unwrap();
    let config = root.join("contracts.toml");
    fs::write(
        &config,
        fs::read_to_string(&config)
            .unwrap()
            .replace(r#"target_kinds=["lib"]"#, r#"target_kinds=["lib","bin"]"#),
    )
    .unwrap();
    let target_dir = root.join("target");
    let target = target_dir.to_str().unwrap();
    let mut report: VerificationReceipt = serde_json::from_value(
        contracts(
            root,
            &[
                "verify",
                "--manifest-path",
                "Cargo.toml",
                "--feature-plan",
                "--shard",
                "1/1",
                "--profile",
                "instrumented",
                "--cargo-check",
                "--target-dir",
                target,
                "--json",
            ],
        )
        .unwrap(),
    )
    .unwrap();
    assert!(report.rust_builds.len() > 1);
    assert!(report
        .rust_builds
        .iter()
        .all(|b| b.features.iter().any(|f| f == "detailed")));
    assert!(report
        .verdicts
        .iter()
        .any(|v| v.qualified_name == "envelope::detailed"));
    assert!(!report
        .verdicts
        .iter()
        .any(|v| v.qualified_name == "envelope::standard"));
    let run = |report: &VerificationReceipt| {
        fs::write(
            root.join("feature.json"),
            serde_json::to_vec(report).unwrap(),
        )
        .unwrap();
        contracts(
            root,
            &[
                "features",
                "reconcile",
                "--profile",
                "instrumented",
                "--report",
                "feature.json",
                "--replay",
                "--target-dir",
                target,
            ],
        )
    };
    let reconciliation = run(&report).unwrap();
    assert_eq!(reconciliation["source_replayed"], true);
    assert_eq!(reconciliation["shards"][0]["targets"], report.target_count);
    let mut defaults = false;
    let mut forwarded = false;
    for projection in reconciliation["projections"].as_array().unwrap() {
        let source = &projection["builds"][0]["source"];
        let b = &report.rust_builds[source["build"].as_u64().unwrap() as usize];
        assert_eq!(source["compiler_sha256"], b.compiler_sha256);
        let selected = &projection["builds"][1];
        if b.features == ["detailed"] && !b.no_default_features {
            defaults = true;
        } else if b.features == ["detailed", "forwarded"] && b.no_default_features {
            forwarded = true;
        } else {
            continue;
        }
        assert_eq!(selected["supplemented"], false, "{projection}");
        let executable =
            &report.rust_builds[selected["source"]["build"].as_u64().unwrap() as usize];
        assert_eq!(executable.target, ["--bin", "gated-bin"]);
        assert_eq!(executable.features, b.features);
        assert_eq!(executable.no_default_features, b.no_default_features);
    }
    assert!(defaults && forwarded, "{reconciliation}");
    // Substitute a genuine compiler digest from another build.
    report.rust_builds[0].compiler_sha256 = report
        .rust_builds
        .iter()
        .find(|b| b.compiler_sha256 != report.rust_builds[0].compiler_sha256)
        .unwrap()
        .compiler_sha256
        .clone();
    report.receipt_sha256 = report.compute_sha256().unwrap();
    report.verify_integrity().unwrap();
    let error = run(&report).unwrap_err();
    assert!(error.contains("shard 1/1"), "{error}");
}

fn create_dependency_workspace(root: &Path) {
    create_workspace(root);
    let library = root.join("issuer");
    fs::create_dir_all(library.join("src")).unwrap();
    fs::write(
        library.join("Cargo.toml"),
        r#"[package]
name="issuer"
version="0.1.0"
edition="2021"
[features]
forward=[]
"#,
    )
    .unwrap();
    fs::write(
        library.join("src/lib.rs"),
        r#"pub fn accept(flag: bool) -> bool { flag }
#[cfg(feature="forward")]
pub fn forward(flag: bool) -> bool { std::hint::black_box(flag) }
"#,
    )
    .unwrap();
    let manifest = root.join("Cargo.toml");
    fs::write(
        &manifest,
        fs::read_to_string(&manifest)
            .unwrap()
            .replace("detailed=[]", r#"detailed=["issuer/forward"]"#)
            + "\nissuer={path=\"issuer\"}\n",
    )
    .unwrap();
    let lib = root.join("src/lib.rs");
    fs::write(
        &lib,
        fs::read_to_string(&lib).unwrap() + "\npub use issuer::accept;\n",
    )
    .unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn failed_dependencies_preserve_diagnostics_and_block_baseline_publication() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_dependency_workspace(root);
    // The caller's external premise cannot discharge a dependency that may panic.
    let library = root.join("issuer/src/lib.rs");
    fs::write(
        &library,
        fs::read_to_string(&library).unwrap().replace(
            "accept(flag: bool) -> bool { flag }",
            "accept(flag: bool) -> bool { inner(flag) }\n#[inline(never)]\nfn inner(flag: bool) -> bool { assert!(flag); flag }",
        ),
    )
    .unwrap();
    let lib = root.join("src/lib.rs");
    fs::write(
        &lib,
        fs::read_to_string(&lib).unwrap()
            + "\n#[contract(ensures(true))]\npub fn check(flag: bool) -> bool { issuer::accept(flag) }\n",
    )
    .unwrap();
    let config = root.join("contracts.toml");
    let project = fs::read_to_string(&config).unwrap()
        + r#"
[rust_dependencies.first]
profile="instrumented"
package="envelope"
dependencies=["issuer"]
[rust_dependencies.second]
profile="shipping"
package="envelope"
dependencies=["issuer"]
"#;
    fs::write(&config, &project).unwrap();
    let mut expected = Vec::new();
    for (name, profile) in [("first", "instrumented"), ("second", "shipping")] {
        let input = format!("{name}.json");
        let receipt = format!("{name}-dep.json");
        let verify = |path: &str, selection: &[&str]| {
            let mut args = vec![
                "verify",
                "--manifest-path",
                "Cargo.toml",
                "--target-dir",
                "target",
                "--output",
                path,
                "--json",
            ];
            args.extend_from_slice(selection);
            invoke(root, &args)
        };
        let source = verify(
            &input,
            &[
                "--profile",
                profile,
                "--all-targets",
                "--check-error-sources",
            ],
        );
        assert!(
            source.status.success(),
            "{}",
            String::from_utf8_lossy(&source.stderr)
        );
        let dep = verify(&receipt, &["--dependency-group", name]);
        assert_eq!(
            dep.status.code(),
            Some(1),
            "{}",
            String::from_utf8_lossy(&dep.stderr)
        );
        let checked: VerificationReceipt = serde_json::from_slice(&dep.stdout).unwrap();
        checked.verify_integrity().unwrap();
        assert_eq!(checked.violated_count, 1);
        let row = checked
            .verdicts
            .iter()
            .find(|v| v.proof_status == contracts_schema::ProofStatus::Violated)
            .unwrap();
        assert!(row
            .diagnostic
            .as_ref()
            .unwrap()
            .contains("unwind violation"));
        let trace = row.unwind_path.as_ref().unwrap();
        assert_eq!(
            trace
                .path
                .iter()
                .map(|h| h.name.as_str())
                .collect::<Vec<_>>(),
            ["envelope::check", "issuer::accept", "issuer::inner"]
        );
        assert_eq!(trace.reason, contracts_verify::UnwindReason::CleanupOnly);
        assert!(row.counterexamples.is_empty());
        assert_ne!(trace.path[0].provider, trace.path[1].provider);
        assert_eq!(trace.path[1].provider, trace.path[2].provider);
        for hop in &trace.path {
            let target = checked
                .verdicts
                .iter()
                .find(|v| v.target_id == hop.target_id)
                .unwrap();
            assert_eq!(target.qualified_name, hop.name);
            assert_eq!(target.source_file, hop.source_file);
            assert!(hop.line > 0);
        }
        let mut invalid = row.clone();
        invalid.unwind_path.as_mut().unwrap().path.swap(0, 1);
        let error = serde_json::from_value::<contracts_verify::TargetVerdict>(
            serde_json::to_value(&invalid).unwrap(),
        )
        .unwrap_err();
        assert!(error.to_string().contains("invalid unwind path"));
        let mut changed_id = serde_json::to_value(row).unwrap();
        changed_id["unwind_path"]["path"][1]["target_id"] =
            serde_json::json!(trace.path[0].target_id);
        let error =
            serde_json::from_value::<contracts_verify::TargetVerdict>(changed_id).unwrap_err();
        assert!(error.to_string().contains("invalid unwind path"));
        if name == "first" {
            // A valid seal on a substituted provider cannot replace live replay.
            let mut other = checked.clone();
            let altered = other
                .verdicts
                .iter_mut()
                .find_map(|v| v.unwind_path.as_mut())
                .unwrap();
            altered.path[1].provider = altered.path[0].provider.clone();
            other.receipt_sha256 = other.compute_sha256().unwrap();
            other.verify_integrity().unwrap();
            fs::write(
                root.join("substituted.json"),
                serde_json::to_vec(&other).unwrap(),
            )
            .unwrap();
        }
        expected.push((name, profile, checked.receipt_sha256, row.clone()));
    }
    fs::write(
        &config,
        project + "\n[rust_checks]\nmin_proved_protocols=1\n",
    )
    .unwrap();
    let replay = |first, second, compact, expected_exit| {
        let mut args = vec![
            "scorecard",
            "--rust-target-dir",
            "target",
            "--verify",
            "first.json",
            "--verify",
            "second.json",
            "--dep-verify",
            second,
            "--dep-verify",
            first,
            "--format",
            "json",
            "--output",
            "candidate.json",
        ];
        if compact {
            args.push("--compact-rust-baseline");
        }
        let output = invoke(root, &args);
        let error = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected_exit), "{error}");
        assert!(output.stdout.is_empty());
        assert!(!root.join("candidate.json").exists());
        let diagnostics: Value = serde_json::from_str(&error).unwrap();
        assert_eq!(diagnostics["exit_code"], expected_exit);
        assert!(error.contains("conditional protocol proofs"), "{error}");
        diagnostics
    };
    let diagnostics = replay("first-dep.json", "second-dep.json", true, 1);
    let failures = diagnostics["dependency_failures"].as_array().unwrap();
    assert_eq!(failures.len(), expected.len(), "{diagnostics}");
    for (failure, (name, profile, receipt, row)) in failures.iter().zip(expected) {
        assert_eq!(failure["group"], name);
        assert_eq!(failure["profile"], profile);
        assert_eq!(failure["receipt_sha256"], receipt);
        assert_eq!(failure["target_id"], row.target_id);
        assert_eq!(failure["qualified_name"], row.qualified_name);
        assert_eq!(failure["proof_status"], "violated");
        assert_eq!(failure["diagnostic"], row.diagnostic.unwrap());
        assert_eq!(
            failure["unwind_path"],
            serde_json::to_value(row.unwind_path.unwrap()).unwrap()
        );
    }
    let normal = replay("first-dep.json", "second-dep.json", false, 1);
    assert_eq!(
        normal["dependency_failures"],
        diagnostics["dependency_failures"]
    );

    // Substitute an unrelated report in each position. Keep the other group's
    // checked failure and prioritize the integrity error regardless of order.
    for (first, second, changed, retained) in [
        ("substituted.json", "second-dep.json", "first", "second"),
        ("first-dep.json", "second.json", "second", "first"),
        ("first.json", "second-dep.json", "first", "second"),
    ] {
        let mixed = replay(first, second, true, 2);
        assert_eq!(mixed["dependency_failures"].as_array().unwrap().len(), 1);
        assert_eq!(mixed["dependency_failures"][0]["group"], retained);
        assert!(mixed["reasons"].to_string().contains(&format!(
            "no matching report for rust_dependencies.{changed}"
        )));
    }
    let duplicate = replay("first-dep.json", "first-dep.json", true, 2);
    assert!(duplicate["reasons"]
        .to_string()
        .contains("duplicate dependency report"));
    assert!(duplicate["dependency_failures"]
        .as_array()
        .unwrap()
        .is_empty());
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn dependency_credit_requires_the_same_parent_profile_and_loaded_provider() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_dependency_workspace(root);
    let lib = root.join("src/lib.rs");
    let manifest = root.join("Cargo.toml");
    let target_dir = root.join("target");
    let target = target_dir.to_str().unwrap();
    let verify = |profile, path, flags: &[&str]| {
        let mut args = vec![
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--profile",
            profile,
            "--target-dir",
            target,
            "--output",
            path,
            "--json",
        ];
        args.extend_from_slice(flags);
        let value = contracts(root, &args).unwrap();
        let receipt: VerificationReceipt = serde_json::from_value(value).unwrap();
        receipt.verify_integrity().unwrap();
        receipt
    };
    verify("instrumented", "dev.json", &["--all-targets"]);
    verify("shipping", "release.json", &["--all-targets"]);
    let dependency = |profile, path, flags: &[&str]| {
        let mut args = vec!["--package", "envelope", "--verify-dep", "issuer"];
        args.extend_from_slice(flags);
        verify(profile, path, &args)
    };
    let mut original = dependency("shipping", "issuer.json", &[]);
    let config = root.join("contracts.toml");
    let project = fs::read_to_string(&config).unwrap();
    let require_dependency = |profile: &str| {
        fs::write(&config, format!("{project}\n[rust_dependencies.provider]\nprofile=\"{profile}\"\npackage=\"envelope\"\ndependencies=[\"issuer\"]\n")).unwrap();
    };
    require_dependency("shipping");
    let parent = &original.rust_builds[0];
    let dep = &parent.dependencies[0];
    assert!(parent
        .resolved_providers
        .contains(&(dep.crate_name.clone(), dep.provider.clone())));
    let run = |path| {
        contracts(
            root,
            &[
                "scorecard",
                "--rust-target-dir",
                target,
                "--verify",
                "dev.json",
                "--verify",
                "release.json",
                "--dep-verify",
                path,
            ],
        )
    };
    assert_eq!(
        run("issuer.json").unwrap()["trust"]["imported_verified_dependencies"],
        1
    );

    for args in [
        &["--no-default-features"][..],
        &["--features", "detailed"][..],
    ] {
        dependency("shipping", "variant.json", args);
        let error = run("variant.json").unwrap_err();
        assert!(
            error.contains("rust_dependencies.provider") && error.contains("envelope"),
            "{error}"
        );
    }

    let alternate = dependency("instrumented", "forward.json", &[]);
    let forwarded = &alternate.rust_builds[0].dependencies[0];
    assert_ne!(dep.provider, forwarded.provider);
    original.rust_builds[0].dependencies[0].provider = forwarded.provider.clone();
    original.receipt_sha256 = original.compute_sha256().unwrap();
    original.verify_integrity().unwrap();
    fs::write(
        root.join("swapped.json"),
        serde_json::to_vec(&original).unwrap(),
    )
    .unwrap();
    let error = run("swapped.json").unwrap_err();
    assert!(error.contains("no matching report for rust_dependencies.provider"), "{error}");

    assert!(run("forward.json").unwrap_err().contains("rust_dependencies.provider"));
    require_dependency("instrumented");
    let conditional = run("forward.json").unwrap();
    assert_eq!(conditional["trust"]["imported_verified_dependencies"], 0);
    assert!(
        conditional["trust"]["residual_dependency_boundaries"]
            .to_string()
            .contains("issuer (1 conditional"),
        "{}",
        conditional["trust"]
    );

    // A development dependency may be built in the same Cargo invocation
    // without its provider being loaded by the parent. Verify every body,
    // but never use such a compilation to close a parent call.
    require_dependency("shipping");
    let group = || {
        contracts(
            root,
            &[
                "verify",
                "--manifest-path",
                "Cargo.toml",
                "--dependency-group",
                "provider",
                "--target-dir",
                target,
                "--output",
                "separate.json",
                "--json",
            ],
        )
    };
    let shipping = fs::read_to_string(&config).unwrap();
    let separate = format!("{shipping}\ncompiled_only=[\"issuer\"]\n");
    fs::write(&config, &separate).unwrap();
    let error = group().unwrap_err();
    assert!(error.contains("expected a separately compiled"), "{error}");

    // Keep the Cargo dependency and remove just the use of this crate.
    let unused = fs::read_to_string(&lib)
        .unwrap()
        .replace("pub use issuer::accept;", "");
    fs::write(&lib, unused).unwrap();
    fs::write(&config, &shipping).unwrap();
    let error = group().unwrap_err();
    assert!(error.contains("was not loaded by"), "{error}");
    fs::write(&config, &separate).unwrap();
    verify("instrumented", "dev.json", &["--all-targets"]);
    verify("shipping", "release.json", &["--all-targets"]);
    let mut receipt: VerificationReceipt = serde_json::from_value(group().unwrap()).unwrap();
    let dep = &receipt.rust_builds[0].dependencies[0];
    assert!(dep.compiled_only);
    assert_eq!(dep.target_ids.len(), 1);
    assert!(receipt
        .verdicts
        .iter()
        .any(|v| v.target_id == dep.target_ids[0]
            && v.antt_receipt.is_some()
            && v.proof_status.is_discharged()));
    assert_eq!(
        run("separate.json").unwrap()["trust"]["imported_verified_dependencies"],
        0
    );

    // A recomputed outer seal cannot promote an unused compiler unit.
    receipt.rust_builds[0].dependencies[0].compiled_only = false;
    receipt.receipt_sha256 = receipt.compute_sha256().unwrap();
    fs::write(
        root.join("forged.json"),
        serde_json::to_vec(&receipt).unwrap(),
    )
    .unwrap();
    let error = run("forged.json").unwrap_err();
    assert!(
        error.contains("no matching report for rust_dependencies.provider"),
        "{error}"
    );

    // Cargo package spelling must match exactly even when both names
    // normalize to the same rustc crate identifier.
    fs::create_dir_all(root.join("other_item/src")).unwrap();
    fs::write(
        root.join("other_item/Cargo.toml"),
        "[package]\nname='other_item'\nversion='0.1.0'\nedition='2021'\n",
    )
    .unwrap();
    fs::write(
        root.join("other_item/src/lib.rs"),
        "pub fn id(x:bool)->bool{x}",
    )
    .unwrap();
    let original_manifest = fs::read_to_string(&manifest).unwrap();
    fs::write(
        &manifest,
        format!("{original_manifest}\nother_item={{path='other_item'}}\n"),
    )
    .unwrap();
    let lock = || {
        assert!(Command::new("cargo")
            .args(["generate-lockfile", "--offline"])
            .current_dir(root)
            .status()
            .unwrap()
            .success())
    };
    lock();
    fs::write(&config, separate.replace("issuer", "other-item")).unwrap();
    let error = group().unwrap_err();
    assert!(error.contains("unexpected package other_item"), "{error}");
    fs::write(&manifest, original_manifest).unwrap();
    lock();

    // Cargo reused the first build of the dependency. The second parent
    // must still report its own rustc imports.
    fs::create_dir_all(root.join("examples")).unwrap();
    fs::write(
        root.join("examples/consumer.rs"),
        "pub use issuer::accept; fn main() {}",
    )
    .unwrap();
    fs::write(
        &config,
        separate.replace(
            r#"target_kinds=["lib"]"#,
            r#"target_kinds=["lib","example"]"#,
        ),
    )
    .unwrap();
    let error = group().unwrap_err();
    assert!(
        error.contains("loaded by envelope") && error.contains("consumer"),
        "{error}"
    );
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn dependency_credit_selects_the_loaded_target_copy_among_host_builds() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    let path = root.join("Cargo.toml");
    let manifest = fs::read_to_string(&path).unwrap();
    fs::write(
        &path,
        manifest
            + r#"
dual-role={path="helper"}
[build-dependencies]
dual-role={path="helper",features=["host"]}
"#,
    )
    .unwrap();
    fs::create_dir_all(root.join("helper/src")).unwrap();
    fs::write(
        root.join("helper/Cargo.toml"),
        r#"
[package]
name="dual-role"
version="0.1.0"
edition="2021"
[features]
host=[]
"#,
    )
    .unwrap();
    fs::write(
        root.join("helper/src/lib.rs"),
        r#"
pub fn read(flag: bool) -> bool { flag }
#[cfg(feature="host")]
pub fn build_only() -> bool { true }
"#,
    )
    .unwrap();
    fs::write(
        root.join("build.rs"),
        "fn main() { assert!(dual_role::build_only()); }",
    )
    .unwrap();
    let lib = root.join("src/lib.rs");
    fs::write(
        &lib,
        fs::read_to_string(&lib).unwrap() + "\npub use dual_role::read;\n",
    )
    .unwrap();
    assert!(Command::new("cargo")
        .args(["generate-lockfile", "--offline"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let report = contracts(
        root,
        &[
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--package",
            "envelope",
            "--profile",
            "shipping",
            "--verify-dep",
            "dual-role",
            "--json",
        ],
    )
    .unwrap();
    let parent = &report["rust_builds"][0];
    let dep = &parent["dependencies"][0];
    assert_eq!(dep["package"], "dual-role");
    assert_eq!(dep["compiled_only"], false);
    assert_eq!(dep["target_ids"].as_array().unwrap().len(), 1);
    assert!(parent["resolved_providers"]
        .as_array()
        .unwrap()
        .iter()
        .any(|p| p[0] == "dual_role" && p[1] == dep["provider"]));
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn absolute_limits_on_live_builds_and_regression_are_independent() {
    use serde_json::json;

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    let target = root.join("target");
    let target = target.to_str().unwrap();
    let source = root.join("src/lib.rs");
    let original = fs::read_to_string(&source).unwrap();
    let inputs = [("instrumented", "dev.json"), ("shipping", "ship.json")];
    let compile = |stage: &str, cached: bool, expected| {
        let mut runs = json!({"source_sha256": contracts_schema::sha256_file(&source).unwrap()});
        let receipts = inputs.map(|(profile, file)| {
            let mut args = vec![
                "verify",
                "--all-targets",
                "--manifest-path",
                "Cargo.toml",
                "--profile",
                profile,
                "--target-dir",
                target,
                "--output",
                file,
                "--json",
            ];
            let trace_file = format!("{stage}-{profile}.json");
            if cached {
                args.extend(["--cache-dir", "proofs", "--cache-trace", &trace_file]);
            } else {
                args.push("--no-cache");
            }
            let result = invoke(root, &args);
            let code = if profile == "shipping" { 0 } else { expected };
            assert_eq!(
                result.status.code(),
                Some(code),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            let receipt: VerificationReceipt = serde_json::from_slice(&result.stdout).unwrap();
            receipt.verify_integrity().unwrap();
            let [build] = receipt.rust_builds.as_slice() else {
                panic!("expected a single library");
            };
            assert_eq!(build.profile, profile);
            assert!(build
                .instance_ids
                .as_ref()
                .is_some_and(|ids| !ids.is_empty()));
            let targets = receipt
                .verdicts
                .iter()
                .map(|v| (v.target_id.clone(), json!(v.qualified_name)))
                .collect::<serde_json::Map<_, _>>();
            runs[profile] = json!({
                "args": args, "exit_code": result.status.code(),
                "receipt_sha256": receipt.receipt_sha256, "compiler_sha256": build.compiler_sha256,
                "package": build.package, "target": build.target, "features": build.features,
                "cargo_profile": build.cargo_profile, "target_triple": build.target_triple,
                "targets": targets, "instance_ids": build.instance_ids,
            });
            if cached {
                let trace: Value =
                    serde_json::from_slice(&fs::read(root.join(&trace_file)).unwrap()).unwrap();
                assert_eq!(trace["receipt_sha256"], receipt.receipt_sha256);
                assert_eq!(
                    trace["decisions"].as_array().unwrap().len(),
                    receipt.target_count
                );
                runs[profile]["trace"] = trace;
            }
            receipt
        });
        (receipts, runs)
    };
    let mut cases = json!({});
    let mut run = |case: &str, limits: &str, options: &[&str], code| {
        fs::write(root.join("limits.json"), limits).unwrap();
        let mut args = vec![
            "scorecard",
            "--verify",
            "dev.json",
            "--verify",
            "ship.json",
            "--rust-target-dir",
            target,
            "--rust-limits",
            "limits.json",
        ];
        args.extend_from_slice(options);
        let output = invoke(root, &args);
        let diagnostic = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(code), "{limits} {diagnostic}");
        let value: Value = serde_json::from_slice(&output.stdout).unwrap();
        let diagnostics = if code == 1 {
            let error: Value = serde_json::from_str(&diagnostic).unwrap();
            assert_eq!(error["exit_code"], code);
            error
        } else {
            assert!(diagnostic.is_empty(), "{diagnostic}");
            Value::Null
        };
        let mut digests = json!({});
        for (profile, file) in inputs {
            let receipt: VerificationReceipt =
                serde_json::from_slice(&fs::read(root.join(file)).unwrap()).unwrap();
            assert_eq!(
                value["scorecard"]["rust_profiles"][profile]["receipt_sha256"],
                receipt.receipt_sha256
            );
            digests[profile] = json!(receipt.receipt_sha256);
        }
        cases[case] = json!({
            "args": args, "limits": serde_json::from_str::<Value>(limits).unwrap(),
            "exit_code": output.status.code(), "diagnostics": diagnostics,
            "limit_checks": value["limit_checks"], "budget_checks": value["budget_checks"],
            "comparison": value["comparison"], "fingerprint": value["scorecard"]["fingerprint"],
            "receipt_sha256": digests,
        });
        value
    };
    let exact = r#"[{"dimension":"functional","min_coverage_percent":100,"max_outstanding":0,
        "max_conditional":0,"max_assumptions":0,"max_errors":0},
        {"dimension":"functional","per_build":true,"min_unconditional_percent":100}]"#;
    let (seed, seed_runs) = compile("seed", true, 0);
    let initial = run("full", exact, &["--rust-cache-report", "cache.json"], 0);
    let checks = initial["limit_checks"].as_array().unwrap();
    assert_eq!(checks.len(), 12);
    assert!(checks
        .iter()
        .all(|c| c["passed"] == true && c["denominator"] == 2));
    let measurements = |report: &Value, path: &str| {
        let cache: Value = serde_json::from_slice(&fs::read(root.join(path)).unwrap()).unwrap();
        for (name, _) in inputs {
            // run() already matched the scorecard digest to its input receipt.
            let digest = &report["scorecard"]["rust_profiles"][name]["receipt_sha256"];
            assert_eq!(&cache[name]["receipt_sha256"], digest);
            assert_eq!(&cache[name]["warm_receipt_sha256"], digest);
            let rows = &report["budget_checks"][name];
            assert_eq!(rows, &cache[name]["budget"]["checks"]);
            for phase in ["cold", "warm"] {
                let elapsed = cache[name][phase]["elapsed_ms"].as_f64().unwrap();
                assert!(rows.as_array().unwrap().iter().any(|row| {
                    row["phase"] == phase
                        && row["metric"] == "elapsed_ms"
                        && row["observed"] == format!("{elapsed:.3}")
                        && row["limit"].is_string()
                        && row["passed"].is_boolean()
                }));
            }
        }
        cache
    };
    let cache = measurements(&initial, "cache.json");
    for name in ["instrumented", "shipping"] {
        let builds = initial["scorecard"]["rust_profiles"][name]["builds"]
            .as_object()
            .unwrap();
        let digest = builds.keys().next().unwrap();
        assert!(checks
            .iter()
            .any(|c| c["scope"] == format!("{name} build {digest}")));
    }
    // Compare like-for-like runs so omitting timing data cannot cause a regression.
    let baseline = run("baseline", exact, &[], 0);
    assert_eq!(
        baseline["scorecard"]["rust_profiles"],
        initial["scorecard"]["rust_profiles"]
    );
    fs::write(
        root.join("baseline.json"),
        serde_json::to_vec(&baseline).unwrap(),
    )
    .unwrap();
    let compare = ["--baseline", "baseline.json", "--fail-on-regression"];

    // Only the instrumented build loses its concrete conjunction postcondition.
    let postcondition = "result == (enabled && allowed)";
    let replacement = "true";
    fs::write(&source, original.replace(postcondition, replacement)).unwrap();
    let (incremental, edited_runs) = compile("edited", true, 0);
    let (clean, clean_runs) = compile("clean", false, 0);
    assert_eq!(incremental, clean);
    assert_ne!(seed[0].receipt_sha256, incremental[0].receipt_sha256);
    assert_eq!(incremental[0].target_count, 2);
    for verdict in &incremental[0].verdicts {
        let decision = |runs: &Value| {
            runs["instrumented"]["trace"]["decisions"]
                .as_array()
                .unwrap()
                .iter()
                .find(|d| {
                    d["target_id"] == verdict.target_id
                        && d["qualified_name"] == verdict.qualified_name
                })
                .unwrap()
                .clone()
        };
        let before = decision(&seed_runs);
        let after = decision(&edited_runs);
        let unchanged = match verdict.qualified_name.as_str() {
            "envelope::supported" => true,
            "envelope::detailed" => false,
            other => panic!("unexpected target {other}"),
        };
        assert_eq!(before["hit"], false);
        assert_eq!(after["hit"], unchanged, "{after}");
        assert!(before["cache_key"].is_string() && after["cache_key"].is_string());
        assert_eq!(before["cache_key"] == after["cache_key"], unchanged);
    }
    let half = r#"[{"dimension":"functional","min_coverage_percent":50,"max_outstanding":1}]"#;
    let regression = run("regression", half, &compare, 1);
    assert_eq!(regression["comparison"]["passed"], false);
    assert_eq!(
        regression["comparison"]["baseline_fingerprint"],
        baseline["scorecard"]["fingerprint"]
    );
    let regressions = regression["comparison"]["regressions"].to_string();
    assert!(regressions.contains("instrumented Functional regressed"));
    assert!(!regressions.contains("integrity."), "{regressions}");
    assert!(regression["limit_checks"]
        .as_array()
        .unwrap()
        .iter()
        .all(|c| c["passed"] == true));

    // Hold that incomplete inventory fixed. Regression alone now passes.
    fs::write(
        root.join("baseline.json"),
        serde_json::to_vec(&regression).unwrap(),
    )
    .unwrap();
    let boundary = run("exact", half, &compare, 0);
    assert_eq!(boundary["comparison"]["passed"], true);
    assert_eq!(boundary["limit_checks"], regression["limit_checks"]);
    for (case, limit, actual, required) in [
        (
            "below_floor",
            r#"[{"dimension":"functional","min_coverage_percent":51}]"#,
            1,
            51,
        ),
        (
            "above_ceiling",
            r#"[{"dimension":"functional","max_outstanding":0}]"#,
            1,
            0,
        ),
    ] {
        let result = run(case, limit, &compare, 1);
        assert_eq!(result["comparison"]["passed"], true);
        let rows = result["limit_checks"].as_array().unwrap();
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[1]["passed"], true);
        let failed = &rows[0];
        assert_eq!(failed["scope"], "instrumented");
        assert_eq!(failed["actual"], actual);
        assert_eq!(failed["required"], required);
        assert_eq!(failed["passed"], false);
        let target = failed["example_target"].as_str().unwrap();
        assert_eq!(
            result["scorecard"]["rust_profiles"]["instrumented"]["targets"][target]
                ["qualified_name"],
            "envelope::detailed"
        );
    }
    fs::write(&source, &original).unwrap();
    let (_, restored_runs) = compile("restored", false, 0);
    let improvement = run("improved", half, &compare, 0);
    assert_eq!(improvement["comparison"]["passed"], true);
    for (report, actual) in [(&boundary, 1), (&improvement, 2)] {
        let floor = &report["limit_checks"][0];
        assert_eq!(floor["scope"], "instrumented");
        assert_eq!(floor["metric"], "min_coverage_percent");
        assert_eq!(floor["required"], 50);
        assert_eq!(floor["denominator"], 2);
        assert_eq!(floor["actual"], actual);
        assert_eq!(floor["passed"], true);
    }

    // Even perfect functional coverage cannot grant approval or preservation.
    let mut strict = compare.to_vec();
    strict.extend([
        "--rust-cache-report",
        "strict.json",
        "--require-rust-complete",
    ]);
    let report = run("incomplete", exact, &strict, 1);
    let strict_cache = measurements(&report, "strict.json");
    assert_eq!(report["comparison"]["passed"], true);
    assert_eq!(report["limit_checks"], initial["limit_checks"]);

    // A false postcondition and a delegated call have independent outcomes.
    let changed = original.replace("{ enabled && allowed }", "{ enabled || allowed }");
    fs::write(
        &source,
        changed
            + r#"
#[cfg(feature="detailed")]
#[contract(ensures(true))]
pub fn delegated(input: bool) -> bool { std::hint::black_box(input) }
"#,
    )
    .unwrap();
    let (_, violated_runs) = compile("violated", false, 1);
    // No [rust_checks] table is present. A false contract still precludes a
    // comparison baseline, while the ordinary scorecard below explains it.
    let baseline = root.join("baseline.json");
    let previous = fs::read(&baseline).unwrap();
    // The timing destination precedes the proof gate and would otherwise
    // overwrite the baseline even if the following run fails verification.
    let alias = invoke(
        root,
        &[
            "scorecard",
            "--verify",
            "dev.json",
            "--verify",
            "ship.json",
            "--rust-target-dir",
            target,
            "--rust-cache-report",
            "./baseline.json",
            "--compact-rust-baseline",
            "--output",
            baseline.to_str().unwrap(),
        ],
    );
    let diagnostic = String::from_utf8_lossy(&alias.stderr);
    assert_eq!(alias.status.code(), Some(2), "{diagnostic}");
    assert!(diagnostic.contains("overlaps"), "{diagnostic}");
    assert!(alias.stdout.is_empty());
    assert_eq!(fs::read(&baseline).unwrap(), previous);
    let output = invoke(
        root,
        &[
            "scorecard",
            "--verify",
            "dev.json",
            "--verify",
            "ship.json",
            "--rust-target-dir",
            target,
            "--compact-rust-baseline",
            "--output",
            "baseline.json",
        ],
    );
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{diagnostic}");
    assert!(diagnostic.contains("source proof is violated"), "{diagnostic}");
    assert!(output.stdout.is_empty());
    assert_eq!(fs::read(baseline).unwrap(), previous);
    let result = run(
        "errors_and_assumptions",
        r#"[{"dimension":"safety","per_build":true,"max_assumptions":0},
        {"dimension":"functional","max_errors":0}]"#,
        &[],
        1,
    );
    let failed = result["limit_checks"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| row["passed"] == false)
        .collect::<Vec<_>>();
    assert_eq!(failed.len(), 2);
    for row in failed {
        assert_eq!(row["actual"], 1);
        let name = match row["metric"].as_str().unwrap() {
            "max_errors" => "envelope::detailed",
            "max_assumptions" => "envelope::delegated",
            _ => panic!("unexpected metric"),
        };
        let target = row["example_target"].as_str().unwrap();
        assert_eq!(
            result["scorecard"]["rust_profiles"]["instrumented"]["targets"][target]
                ["qualified_name"],
            name
        );
    }
    let reasons = cases["incomplete"]["diagnostics"]["reasons"]
        .as_array()
        .unwrap();
    for dimension in ["SpecificationAdequacy", "ExecutablePreservation"] {
        assert!(reasons
            .iter()
            .any(|s| s.as_str().unwrap().contains(dimension)));
    }
    if let Some(dir) = std::env::var_os("CONTRACTS_RUST_INVENTORY_EVIDENCE") {
        let evidence = json!({
            "schema_version": 1,
            "command": env!("CARGO_BIN_EXE_contracts"), "common_args": common_args(root),
            "config": fs::read_to_string(root.join("contracts.toml")).unwrap(),
            "edit": {"file": "src/lib.rs", "from": postcondition, "to": replacement},
            "verification": {
                "seed": seed_runs, "edited": edited_runs, "clean": clean_runs,
                "restored": restored_runs, "violated": violated_runs,
            },
            "edited_matches_clean": incremental == clean,
            "cases": cases, "cache": cache, "strict_cache": strict_cache,
        });
        fs::write(
            Path::new(&dir).join("limits.json"),
            serde_json::to_vec_pretty(&evidence).unwrap(),
        )
        .unwrap();
    }
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn reconcile_live_dimensions() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    let file = root.join("src/lib.rs");
    fs::write(
        &file,
        fs::read_to_string(&file).unwrap()
            + r#"
#[contract(ensures(true))]
pub async fn waiting() {
    std::future::pending::<()>().await;
}
#[contract(exits(unwind))]
pub async fn may_unwind() {
    std::future::pending::<()>().await;
}
"#,
    )
    .unwrap();
    let verify = || {
        let args = [
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--profile",
            "instrumented",
            "--all-targets",
            "--target-dir",
            "target",
            "--cache-dir",
            "proofs",
            "--json",
        ];
        let report: VerificationReceipt =
            serde_json::from_value(contracts(root, &args).unwrap()).unwrap();
        report.verify_integrity().unwrap();
        report
    };
    let clean = verify();
    assert_eq!(clean, verify());
    dimensions::check(clean);
}
