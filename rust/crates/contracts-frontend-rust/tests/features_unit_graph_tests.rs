use contracts_frontend_rust::{
    check_artifacts, enumerate_feature_aliases, library_command, normalize_package_id,
    normalize_path, probe_features, project_unit_graph, validate_unit_graph_indices,
    CargoArtifactRecord, CargoUnit, CargoUnitDependency, CargoUnitGraph, CargoUnitProfile,
    CargoUnitTarget, FeatureRequest, FeatureSpace, PackageFeatureSpec, PINNED_NIGHTLY,
};
use contracts_schema::sha256_bytes;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn synthetic_profile(dev: bool) -> CargoUnitProfile {
    CargoUnitProfile {
        name: if dev { "dev" } else { "release" }.into(),
        opt_level: if dev { "0" } else { "3" }.into(),
        debug_assertions: dev,
        overflow_checks: dev,
        extra: BTreeMap::new(),
    }
}

fn synthetic_unit_graph() -> (CargoUnitGraph, Vec<CargoArtifactRecord>) {
    let profile = synthetic_profile(false);
    let units = vec![
        CargoUnit {
            pkg_id: "path+<workspace>/core#driver-core@0.1.0".into(),
            target: CargoUnitTarget {
                kind: vec!["lib".into()],
                crate_types: vec!["lib".into()],
                name: "driver_core".into(),
                src_path: "<workspace>/core/src/lib.rs".into(),
                edition: "2021".into(),
                extra: BTreeMap::new(),
            },
            profile: profile.clone(),
            platform: None,
            mode: "build".into(),
            features: vec!["default".into(), "std".into()],
            dependencies: vec![
                CargoUnitDependency {
                    index: 1,
                    extern_crate_name: "driver_tls".into(),
                    extra: BTreeMap::new(),
                },
                CargoUnitDependency {
                    index: 2,
                    extern_crate_name: "build_script_build".into(),
                    extra: BTreeMap::new(),
                },
            ],
            extra: BTreeMap::new(),
        },
        CargoUnit {
            pkg_id: "path+<workspace>/tls#driver-tls@0.1.0".into(),
            target: CargoUnitTarget {
                kind: vec!["lib".into()],
                crate_types: vec!["lib".into()],
                name: "driver_tls".into(),
                src_path: "<workspace>/tls/src/lib.rs".into(),
                edition: "2021".into(),
                extra: BTreeMap::new(),
            },
            profile: profile.clone(),
            platform: None,
            mode: "build".into(),
            features: vec![],
            dependencies: vec![],
            extra: BTreeMap::new(),
        },
        CargoUnit {
            pkg_id: "registry+https://github.com/rust-lang/crates.io-index#cc@1.0.0".into(),
            target: CargoUnitTarget {
                kind: vec!["custom-build".into()],
                crate_types: vec!["bin".into()],
                name: "build-script-build".into(),
                src_path: "<cargo-home>/registry/src/cc/build.rs".into(),
                edition: "2021".into(),
                extra: BTreeMap::new(),
            },
            profile: profile.clone(),
            platform: None,
            mode: "run-custom-build".into(),
            features: vec![],
            dependencies: vec![],
            extra: BTreeMap::new(),
        },
    ];
    let graph = CargoUnitGraph {
        version: 1,
        units,
        roots: vec![0, 1],
    };
    let artifacts = vec![
        CargoArtifactRecord {
            selected: true,
            package_id: "path+<workspace>/core#driver-core@0.1.0".into(),
            crate_name: "driver_core".into(),
            kind: vec!["lib".into()],
            features: vec!["default".into(), "std".into()],
            profile: profile.clone(),
        },
        CargoArtifactRecord {
            selected: true,
            package_id: "path+<workspace>/tls#driver-tls@0.1.0".into(),
            crate_name: "driver_tls".into(),
            kind: vec!["lib".into()],
            features: vec![],
            profile,
        },
    ];
    (graph, artifacts)
}

#[test]
fn unit_graph_normalization_reconciliation_and_projection_positive_and_negative() {
    assert_eq!(
        normalize_path("/ws/a/b.rs", &[("/ws", "<workspace>")]),
        "<workspace>/a/b.rs"
    );
    assert_eq!(
        normalize_path("/ws2/a.rs", &[("/ws", "<workspace>")]),
        "/ws2/a.rs"
    );
    assert_eq!(
        normalize_package_id("path+file:///ws/member_a#member_a@0.1.0", Path::new("/ws")),
        "path+<workspace>/member_a#member_a@0.1.0"
    );

    let (graph, artifacts) = synthetic_unit_graph();
    validate_unit_graph_indices(&graph).unwrap();
    check_artifacts(&graph, &artifacts).unwrap();

    // FeatureSpace projection & alias enumeration
    let specs = vec![
        PackageFeatureSpec {
            name: "driver-core".into(),
            package_id: "path+<workspace>/core#driver-core@0.1.0".into(),
            features: BTreeMap::from([
                ("default".into(), vec!["std".into()]),
                ("std".into(), vec![]),
            ]),
            local_deps: BTreeMap::new(),
        },
        PackageFeatureSpec {
            name: "driver-tls".into(),
            package_id: "path+<workspace>/tls#driver-tls@0.1.0".into(),
            features: BTreeMap::new(),
            local_deps: BTreeMap::new(),
        },
    ];
    let space = FeatureSpace::from_packages(
        &specs,
        &[],
        "x86_64-unknown-linux-gnu",
        BTreeMap::from([("Cargo.toml".into(), sha256_bytes(b"ws"))]),
    )
    .unwrap();
    let expected_closure = BTreeSet::from([
        "driver-core/default".to_string(),
        "driver-core/std".to_string(),
    ]);
    let proj = project_unit_graph(&graph, &space, &expected_closure).unwrap();
    assert_eq!(proj.len(), 64);

    // Aliases for defaults=true should include (true, []), (true, [default]), (true, [std]),
    // (true, [default, std]), (false, [default]), (false, [default, std]) = 6 aliases.
    let aliases = enumerate_feature_aliases(&space, &FeatureRequest::canonical(true, [])).unwrap();
    assert_eq!(aliases.len(), 6);
    for alias in &aliases {
        assert_eq!(space.closure(alias).unwrap(), expected_closure);
    }

    // Negative 1: unreachable unit rejected
    let mut unreachable = graph.clone();
    unreachable.units.push(graph.units[1].clone());
    assert!(validate_unit_graph_indices(&unreachable).is_err());

    // Negative 2: duplicate root rejected
    let mut dup_root = graph.clone();
    dup_root.roots = vec![0, 0];
    assert!(validate_unit_graph_indices(&dup_root).is_err());

    // Negative 3: out-of-bounds dependency index rejected
    let mut oob_dep = graph.clone();
    oob_dep.units[0].dependencies[0].index = 99;
    assert!(validate_unit_graph_indices(&oob_dep).is_err());

    // Negative 4: artifact mismatch (missing artifact / extra feature / wrong overflow_checks) fails closed
    assert!(check_artifacts(&graph, &artifacts[..1]).is_err());
    let mut extra_feat = artifacts.clone();
    extra_feat[0].features.push("extra".into());
    assert!(check_artifacts(&graph, &extra_feat).is_err());
    let mut wrong_overflow = artifacts.clone();
    wrong_overflow[0].profile.overflow_checks = true;
    assert!(check_artifacts(&graph, &wrong_overflow).is_err());
    let mut unselected_root = artifacts.clone();
    unselected_root[0].selected = false;
    assert!(check_artifacts(&graph, &unselected_root).is_err());

    // Negative 5: project_unit_graph fails closed when closure disagrees or duplicate feature-bearing unit exists
    assert!(project_unit_graph(&graph, &space, &BTreeSet::new()).is_err());
    let mut dup_host_unit = graph.clone();
    dup_host_unit.units.push(graph.units[0].clone());
    dup_host_unit.units[0]
        .dependencies
        .push(CargoUnitDependency {
            index: 3,
            extern_crate_name: "driver_core_host".into(),
            extra: BTreeMap::new(),
        });
    assert!(project_unit_graph(&dup_host_unit, &space, &expected_closure).is_err());

    // Negative 6: library_command rejects empty packages and unsafe flags
    assert!(library_command(
        Path::new("Cargo.toml"),
        Path::new("target"),
        &[],
        "dev",
        &[],
        true,
        None
    )
    .is_err());
    assert!(library_command(
        Path::new("Cargo.toml"),
        Path::new("target"),
        &["--bad".into()],
        "dev",
        &[],
        true,
        None
    )
    .is_err());
}

fn pinned_nightly_is_installed() -> bool {
    std::process::Command::new("rustup")
        .args(["toolchain", "list"])
        .output()
        .ok()
        .filter(|out| out.status.success())
        .is_some_and(|out| {
            String::from_utf8_lossy(&out.stdout)
                .lines()
                .any(|line| line.trim().starts_with(PINNED_NIGHTLY))
        })
}

fn require_live_driver_tests() -> bool {
    std::env::var("RUSTC_DRIVER_REQUIRE_LIVE").as_deref() == Ok("1")
        || std::env::var("ANTT_REQUIRE_REAL_TOOLS").as_deref() == Ok("1")
}

#[test]
fn live_cargo_unit_graph_probe_on_rust_workspace_and_exits_fixtures() {
    if !require_live_driver_tests() && !pinned_nightly_is_installed() {
        return;
    }
    let root = repo_root();
    let ws_manifest = root.join("tests/fixtures/rust_workspace/Cargo.toml");

    // Probe member_a + member_b with defaults vs with alt_impl feature
    let g_default = probe_features(
        &ws_manifest,
        &["member_a".into(), "member_b".into()],
        "dev",
        &[],
        true,
        Some(PINNED_NIGHTLY),
    )
    .expect("live --unit-graph probe must succeed on rust_workspace");
    assert_eq!(g_default.version, 1);
    assert_eq!(g_default.roots.len(), 2);
    validate_unit_graph_indices(&g_default).unwrap();
    for &r in &g_default.roots {
        assert!(g_default.units[r].pkg_id.starts_with("path+<workspace>"));
        assert!(g_default.units[r].target.src_path.starts_with("<workspace>/"));
    }

    let g_alt = probe_features(
        &ws_manifest,
        &["member_a".into(), "member_b".into()],
        "dev",
        &["member_a/alt_impl".into()],
        false,
        Some(PINNED_NIGHTLY),
    )
    .expect("live --unit-graph probe with alt_impl must succeed");
    validate_unit_graph_indices(&g_alt).unwrap();

    // Project both live unit graphs against FeatureSpace::from_cargo_manifest!
    let space = FeatureSpace::from_cargo_manifest(
        &ws_manifest,
        &["member_a".into(), "member_b".into()],
        &[],
        "x86_64-unknown-linux-gnu",
    )
    .unwrap();
    let default_closure = space
        .closure(&FeatureRequest::canonical(true, []))
        .unwrap();
    let alt_closure = space
        .closure(&FeatureRequest::canonical(
            false,
            ["member_a/alt_impl".to_string()],
        ))
        .unwrap();
    let proj_default = project_unit_graph(&g_default, &space, &default_closure).unwrap();
    let proj_alt = project_unit_graph(&g_alt, &space, &alt_closure).unwrap();
    // Both have identical dependency graphs once root features are stripped!
    assert_eq!(proj_default, proj_alt);

    // Live probe on exits fixture
    let exits_manifest = root.join("tests/fixtures/exits/Cargo.toml");
    let g_exits = probe_features(
        &exits_manifest,
        &["exits".into()],
        "release",
        &[],
        true,
        Some(PINNED_NIGHTLY),
    )
    .expect("live --unit-graph probe must succeed on exits fixture");
    assert_eq!(g_exits.roots.len(), 1);
    assert_eq!(g_exits.units[g_exits.roots[0]].target.name, "exits");
}
