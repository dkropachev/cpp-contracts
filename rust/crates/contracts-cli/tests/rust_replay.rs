//! Exercise the pinned driver and both kernels. Every mutation starts with a
//! complete, freshly compiled workspace and is sealed again before replay.
use contracts_verify::VerificationReceipt;
use serde_json::Value;
use std::{fs, path::Path, process::Command};

fn contracts(root: &Path, args: &[&str]) -> Result<Value, String> {
    let output = Command::new(env!("CARGO_BIN_EXE_contracts"))
        .current_dir(root)
        .args([
            "--root",
            root.to_str().unwrap(),
            "--container",
            "never",
            "--format",
            "json",
        ])
        .args(args)
        .output()
        .unwrap();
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
    let run = |paths: &[&str], measure| {
        let mut args = vec!["scorecard", "--rust-target-dir", target];
        for path in paths {
            args.extend(["--verify", path]);
        }
        if measure {
            args.extend(["--rust-cache-report", "cache.json"]);
        }
        contracts(root, &args)
    };
    let card = run(&["dev.json", "release.json"], true).unwrap();
    let cache: Value = serde_json::from_slice(&fs::read(root.join("cache.json")).unwrap()).unwrap();
    for profile in ["instrumented", "shipping"] {
        assert_eq!(
            cache[profile]["receipt_sha256"],
            cache[profile]["warm_receipt_sha256"]
        );
        assert_eq!(card["rust_profiles"][profile]["target_count"], 2);
    }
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
    };
    let mut reordered = dev.clone();
    reordered.verdicts.reverse();
    let build = &mut reordered.rust_builds[0];
    build.target_ids.reverse();
    build.annotations.reverse();
    build.delegations.reverse();
    build.structured.reverse();
    build.instance_ids.as_mut().unwrap().reverse();
    write(reordered);
    let second = run(&["release.json", "changed.json"], true).unwrap();
    assert_eq!(card["rust_profiles"], second["rust_profiles"]);
    let missing = run(&["dev.json"], false).unwrap_err();
    assert!(
        missing.contains("shipping") && missing.contains("missing"),
        "{missing}"
    );
    let reject = |r, reason: &str| {
        write(r);
        let error = run(&["changed.json", "release.json"], false).unwrap_err();
        assert!(error.contains(reason), "{error}");
    };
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
    reject(reduced, &removed);
    let mut changed = dev.clone();
    let b = &mut changed.rust_builds[0];
    b.target_ids[0] = b.target_ids[1].clone();
    reject(changed, "duplicate target");
    let mut changed = dev.clone();
    changed.rust_builds[0].compiler_sha256 = release.rust_builds[0].compiler_sha256.clone();
    reject(changed, "MIR evidence");
    let mut changed = dev.clone();
    changed.rust_builds[0].instance_ids.as_mut().unwrap().pop();
    reject(changed, "codegen instances");
    let mut changed = dev.clone();
    changed.rust_builds.push(changed.rust_builds[0].clone());
    reject(changed, "duplicate Cargo build");

    let source = root.join("src/lib.rs");
    let existing = fs::read_to_string(&source).unwrap();
    fs::write(source,format!("{existing}\n#[contract(ensures(result == flag))]\npub fn added(flag: bool) -> bool {{ flag }}\n")).unwrap();
    let error = run(&["dev.json", "release.json"], false).unwrap_err();
    assert!(
        error.contains("missing definition") && error.contains("envelope::added"),
        "{error}"
    );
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

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn dependency_credit_requires_the_same_parent_profile_and_loaded_provider() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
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
            error.contains("dependency parent") && error.contains("envelope"),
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
    assert!(error.contains("dependency evidence differs"), "{error}");

    let conditional = run("forward.json").unwrap();
    assert_eq!(conditional["trust"]["imported_verified_dependencies"], 0);
    assert!(
        conditional["trust"]["residual_dependency_boundaries"]
            .to_string()
            .contains("issuer (1 conditional"),
        "{}",
        conditional["trust"]
    );
}
