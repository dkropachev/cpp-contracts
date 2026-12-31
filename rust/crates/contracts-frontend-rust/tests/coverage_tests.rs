use contracts_frontend_rust::{
    build_driver_plan, ensure_driver_built, internal_call_sites, inventory_workspace_coverage,
    native_frontend_identity, parse_driver_output, parse_rlib_members, project_scalar_inventory,
    read_coverage_directory, summarize_profile, validate_coverage, verify_toolchain,
    workspace_archive_digest, BodySupport, CargoArtifactRecord, CargoUnitProfile,
    CoverageDefinition, CoverageExpansion, CoverageInstance, CoverageInvocation,
    CoveragePackageTarget, CoverageReexport, CoverageUseEdge, Dependency, DependencyGraph,
    DriverConfig, DriverMode, FrontendIdentity, InternalCallSite, PinnedDriver, ProfileCoverage,
    RawRustFunction, WorkspaceCoverageConfig, WorkspaceCoverageReport, COVERAGE_KIND,
    COVERAGE_SCHEMA_VERSION, PINNED_NIGHTLY,
};
use contracts_schema::{canonical_json_sha256, sha256_bytes, AnnotationStatus, ProofStatus};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::PathBuf;
use tempfile::TempDir;

const DRIVER_RECEIPT: &str = include_str!("fixtures/driver.json");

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

fn push_ar_member(buf: &mut Vec<u8>, name_field: &str, data: &[u8]) {
    let header = format!(
        "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
        name_field,
        0,
        0,
        0,
        100644,
        data.len()
    );
    assert_eq!(header.len(), 60);
    buf.extend_from_slice(header.as_bytes());
    buf.extend_from_slice(data);
    if data.len() % 2 == 1 {
        buf.push(b'\n');
    }
}

fn build_synthetic_rlib(cgu_suffix: &str, obj_payload: &[u8]) -> Vec<u8> {
    assert_eq!(cgu_suffix.len(), 7);
    let long_name = format!(
        "demo_crate-0123456789abcdef.abcdefghijklmnopqrstuvwxy.{cgu_suffix}.rcgu.o"
    );
    let mut rlib = b"!<arch>\n".to_vec();
    let strtab = format!("{long_name}/\n");
    push_ar_member(&mut rlib, "//", strtab.as_bytes());

    let mut rmeta_link = b"HEADER".to_vec();
    rmeta_link.push(long_name.len() as u8);
    rmeta_link.extend_from_slice(long_name.as_bytes());
    rmeta_link.extend_from_slice(b"TRAILER");
    push_ar_member(&mut rlib, "lib.rmeta-link/", &rmeta_link);
    push_ar_member(&mut rlib, "/0", obj_payload);
    rlib
}

#[test]
fn rlib_parser_and_workspace_archive_digest_positive_and_negative() {
    let rlib_a = build_synthetic_rlib("1a2b3c4", b"\x7fELF-object-bytes-v1");
    let rlib_b = build_synthetic_rlib("9z8y7x6", b"\x7fELF-object-bytes-v1");
    let rlib_modified = build_synthetic_rlib("1a2b3c4", b"\x7fELF-object-bytes-v2");

    let index = parse_rlib_members(&rlib_a).unwrap();
    assert!(index.members.contains_key("lib.rmeta-link"));
    assert_eq!(index.members.len(), 2);

    // Paired 7-char CGU suffix normalization gives identical digest across clean rebuilds.
    let d_a = workspace_archive_digest(&rlib_a).unwrap();
    let d_b = workspace_archive_digest(&rlib_b).unwrap();
    assert_eq!(d_a, d_b);

    // Any modification to object bytes changes the digest!
    let d_mod = workspace_archive_digest(&rlib_modified).unwrap();
    assert_ne!(d_a, d_mod);

    // Adversarial negative controls on GNU ar parsing:
    assert!(parse_rlib_members(b"!<thin>\n").is_err());
    assert!(parse_rlib_members(b"!<arch>\nshort").is_err());

    let mut bad_magic = rlib_a.clone();
    bad_magic[8 + 58] = b'X';
    assert!(parse_rlib_members(&bad_magic).is_err());

    // Duplicate member name rejected
    let mut dup = b"!<arch>\n".to_vec();
    push_ar_member(&mut dup, "dup.o/", b"ab");
    push_ar_member(&mut dup, "dup.o/", b"cd");
    assert!(parse_rlib_members(&dup).is_err());

    // Duplicate `//` string table rejected
    let mut dup_strtab = b"!<arch>\n".to_vec();
    push_ar_member(&mut dup_strtab, "//", b"foo.o/\n");
    push_ar_member(&mut dup_strtab, "//", b"bar.o/\n");
    assert!(parse_rlib_members(&dup_strtab).is_err());

    // Bad odd-length padding byte rejected
    let mut bad_pad = b"!<arch>\n".to_vec();
    push_ar_member(&mut bad_pad, "odd.o/", b"abc");
    *bad_pad.last_mut().unwrap() = b'Z';
    assert!(parse_rlib_members(&bad_pad).is_err());
}

fn sample_profile_coverage(id: &str) -> ProfileCoverage {
    let rlib_sha = sha256_bytes(b"synthetic-rlib");
    let inst_a_key = format!("member_a-00112233:{}", canonical_json_sha256("sym_pub").unwrap());
    let inst_drop_key = format!(
        "member_a-00112233:{}",
        canonical_json_sha256("sym_drop_glue").unwrap()
    );
    let mut profile = ProfileCoverage {
        id: id.into(),
        status: "inventoried".into(),
        command: vec!["cargo".into(), "build".into()],
        invocations: BTreeMap::from([(
            "member_a-00112233".into(),
            CoverageInvocation {
                crate_hash: "00112233".into(),
                crate_name: "member_a".into(),
                target_triple: "x86_64-unknown-linux-gnu".into(),
                pointer_width: 64,
                opt_level: if id == "dev" { "0" } else { "3" }.into(),
                debug_assertions: id == "dev",
                overflow_checks: id == "dev",
                panic: "unwind".into(),
                features: vec![],
                mir_stage: "mir_drops_elaborated_and_const_checked".into(),
                rustc_args: vec![],
                inputs: BTreeMap::new(),
                imports: BTreeMap::new(),
                rlib_archive_sha256: Some(rlib_sha.clone()),
            },
        )]),
        artifacts: vec![CargoArtifactRecord {
            selected: true,
            package_id: "path+<workspace>/member_a#member_a@0.1.0".into(),
            crate_name: "member_a".into(),
            kind: vec!["lib".into()],
            features: vec![],
            profile: CargoUnitProfile {
                name: id.into(),
                opt_level: if id == "dev" { "0" } else { "3" }.into(),
                debug_assertions: id == "dev",
                overflow_checks: id == "dev",
                extra: BTreeMap::new(),
            },
        }],
        definitions: BTreeMap::from([
            (
                "def-pub".into(),
                CoverageDefinition {
                    source_file: "src/lib.rs".into(),
                    unit: "member_a-00112233".into(),
                    name: "member_a::api".into(),
                    kind: "Fn".into(),
                    stage: "mir_drops_elaborated_and_const_checked".into(),
                    visibility: Some("Public".into()),
                    implements: None,
                    expansion: vec![CoverageExpansion {
                        macro_id: "macro-ext".into(),
                        kind: "attr".into(),
                    }],
                    uses: vec![CoverageUseEdge {
                        kind: "call".into(),
                        target: Some("def-trait".into()),
                        detail: "member_a::Trait::op".into(),
                    }],
                    lowering_error: None,
                    annotation: Some(sha256_bytes(b"contract")),
                    outcome: "unproved".into(),
                    rlib_artifact_sha256: Some(rlib_sha.clone()),
                    boundaries: None,
                },
            ),
            (
                "def-trait".into(),
                CoverageDefinition {
                    source_file: "src/lib.rs".into(),
                    unit: "member_a-00112233".into(),
                    name: "member_a::Trait::op".into(),
                    kind: "AssocFn".into(),
                    stage: "declaration".into(),
                    visibility: None,
                    implements: None,
                    expansion: vec![],
                    uses: vec![],
                    lowering_error: Some("declaration".into()),
                    annotation: None,
                    outcome: "unsupported".into(),
                    rlib_artifact_sha256: None,
                    boundaries: None,
                },
            ),
            (
                "def-impl".into(),
                CoverageDefinition {
                    source_file: "src/lib.rs".into(),
                    unit: "member_a-00112233".into(),
                    name: "member_a::Impl::op".into(),
                    kind: "AssocFn".into(),
                    stage: "mir_drops_elaborated_and_const_checked".into(),
                    visibility: None,
                    implements: Some("def-trait".into()),
                    expansion: vec![],
                    uses: vec![],
                    lowering_error: None,
                    annotation: None,
                    outcome: "unproved".into(),
                    rlib_artifact_sha256: None,
                    boundaries: None,
                },
            ),
        ]),
        instances: BTreeMap::from([
            (
                inst_a_key.clone(),
                CoverageInstance {
                    unit: "member_a-00112233".into(),
                    symbol: "sym_pub".into(),
                    definition: "def-pub".into(),
                    name: "member_a::api".into(),
                    kind: "function".into(),
                    args: "[]".into(),
                    uses: vec![inst_drop_key.clone()],
                    rlib_artifact_sha256: Some(rlib_sha.clone()),
                },
            ),
            (
                inst_drop_key,
                CoverageInstance {
                    unit: "member_a-00112233".into(),
                    symbol: "sym_drop_glue".into(),
                    definition: "core-drop".into(),
                    name: "core::ptr::drop_in_place".into(),
                    kind: "drop-glue".into(),
                    args: "[]".into(),
                    uses: vec![],
                    rlib_artifact_sha256: Some(rlib_sha),
                },
            ),
        ]),
        reexports: vec![CoverageReexport {
            unit: "member_a-00112233".into(),
            module: "member_a".into(),
            alias: "ext_alias".into(),
            target: "ext-reexport-def".into(),
            name: "other::ext_alias".into(),
            kind: "Fn".into(),
        }],
        declarations: BTreeMap::new(),
        unsafe_impls: vec![],
        unit_graph: None,
        counts: BTreeMap::new(),
        roots: vec![],
        reachable_nodes: 0,
        reachable_boundaries: 0,
        edges: 0,
    };
    let summary = summarize_profile(&profile).unwrap();
    profile.counts = summary.counts;
    profile.roots = summary.roots;
    profile.reachable_nodes = summary.reachable_nodes;
    profile.reachable_boundaries = summary.reachable_boundaries;
    profile.edges = summary.edges;
    profile
}

#[test]
fn dependency_graph_and_validate_coverage_positive_and_negative() {
    let dev = sample_profile_coverage("dev");
    let release = sample_profile_coverage("release");

    // DependencyGraph traces MIR def -> trait -> impl override + mono instance -> drop-glue + rlib links
    let graph = DependencyGraph::from_profile(&dev).unwrap();
    assert!(graph.roots.contains("def-pub"));
    assert!(graph.roots.contains("ext-reexport-def"));
    let reached = graph.closure(&graph.roots).unwrap();
    assert!(reached.contains("def-impl"), "trait impl override must be reachable");
    assert!(!graph.rlib_links.is_empty());

    // Unknown root fails closed
    assert!(graph
        .closure(&BTreeSet::from(["def-impl".to_string()]))
        .is_err());

    let report = WorkspaceCoverageReport {
        kind: COVERAGE_KIND.into(),
        schema_version: COVERAGE_SCHEMA_VERSION,
        source_revision: Some("0000000000000000000000000000000000000000".into()),
        source_dirty: Some(false),
        cargo_inputs: BTreeMap::from([("Cargo.toml".into(), sha256_bytes(b"manifest"))]),
        compiler: "rustc 1.100.0-nightly".into(),
        frontend: FrontendIdentity {
            name: "rust-rustc-mir".into(),
            version: "1.0.0".into(),
            pinned_nightly: PINNED_NIGHTLY.into(),
            files: BTreeMap::new(),
            fingerprint: canonical_json_sha256(&BTreeMap::<String, String>::new()).unwrap(),
        },
        packages: BTreeMap::from([(
            "member_a".into(),
            CoveragePackageTarget {
                package: "member_a".into(),
                version: "0.1.0".into(),
                kind: vec!["lib".into()],
                feature_map: BTreeMap::new(),
                manifest: "member_a/Cargo.toml".into(),
            },
        )]),
        profiles: vec![dev, release],
        whole_driver: ProofStatus::Unproved,
        fingerprint: String::new(),
    }
    .seal()
    .unwrap();

    validate_coverage(&report, Some(&report)).unwrap();
    assert_eq!(report.profiles[0].counts["member_a-00112233"].proved, 0);
    assert_eq!(report.profiles[0].counts["member_a-00112233"].drop_glue, 1);

    // Negative 1: forged whole_driver = Proved fails closed
    let mut forged = report.clone();
    forged.whole_driver = ProofStatus::Proved;
    assert!(validate_coverage(&forged, None).is_err());
    assert!(forged.seal().is_err());

    // Negative 2: missing release profile fails closed
    let mut missing_rel = report.clone();
    missing_rel.profiles.pop();
    assert!(validate_coverage(&missing_rel, None).is_err());

    // Negative 3: definition claiming outcome = "proved" fails closed
    let mut forged_def = report.clone();
    forged_def.profiles[0]
        .definitions
        .get_mut("def-pub")
        .unwrap()
        .outcome = "proved".into();
    assert!(validate_coverage(&forged_def, None).is_err());
    assert!(forged_def.seal().is_err());

    // Negative 4: missing codegen instance dependency fails closed
    let mut bad_inst = report.profiles[0].clone();
    bad_inst
        .instances
        .values_mut()
        .next()
        .unwrap()
        .uses
        .push("missing-instance".into());
    assert!(DependencyGraph::from_profile(&bad_inst).is_err());

    // Negative 5: tampered fingerprint fails closed
    let mut tampered = report.clone();
    tampered.fingerprint = sha256_bytes(b"forged");
    assert!(validate_coverage(&tampered, None).is_err());
    assert_eq!(tampered.seal().unwrap(), report);

    // A matching fingerprint cannot make a caller-supplied summary trustworthy.
    let mut stale = report.clone();
    stale.profiles[1].reachable_nodes += 1;
    stale.fingerprint = stale.compute_fingerprint().unwrap();
    assert!(validate_coverage(&stale, None).is_err());
    assert!(stale.seal().is_err());

    let mut mismatched = report.clone();
    mismatched.profiles[0].artifacts[0].selected = false;
    mismatched.fingerprint = mismatched.compute_fingerprint().unwrap();
    assert!(validate_coverage(&mismatched, None).is_err());
    assert!(mismatched.seal().is_err());

    // Negative 6: differing replay fails closed
    let mut replay = report.clone();
    replay.source_dirty = Some(true);
    let replay = replay.seal().unwrap();
    assert!(validate_coverage(&report, Some(&replay)).is_err());
}

#[test]
fn internal_call_sites_resolves_direct_and_nested_coroutine_calls_and_projects_inventory() {
    // Also verify tests/fixtures/waker/lib.rs exists and models async -> poll call edges.
    let waker_src = fs::read_to_string(repo_root().join("tests/fixtures/waker/lib.rs")).unwrap();
    assert!(waker_src.contains("pub async fn run"));
    assert!(waker_src.contains("fn poll("));

    let report = parse_driver_output(DRIVER_RECEIPT, "receipt-test", "dev").unwrap();
    let inv = project_scalar_inventory(&report).unwrap();
    assert_eq!(inv.proof_status, ProofStatus::Unproved);
    assert_eq!(inv.counts.definitions, 2);
    assert_eq!(inv.counts.supported, 1);
    assert_eq!(inv.counts.unsupported, 1);
    assert_eq!(inv.counts.ready, 1);
    assert_eq!(inv.counts.pending, 1);
    assert_eq!(inv.counts.proved, 0);
    assert_eq!(inv.definitions[0].body_support, BodySupport::Supported);
    assert_eq!(inv.definitions[0].annotation, AnnotationStatus::Ready);
    assert_eq!(inv.definitions[1].body_support, BodySupport::Unsupported);

    // Test internal_call_sites with direct dependency + nested coroutine poll block + cleanup block ignored
    let callee = report.extraction.functions[0].clone();
    let mut caller: RawRustFunction = report.extraction.functions[1].clone();
    caller.dependencies.push(Dependency {
        callee_path: callee.def_path.clone(),
        crate_name: callee.crate_name.clone(),
        def_hash: callee.def_hash.clone(),
        kind: "internal".into(),
    });
    caller.dependencies.push(Dependency {
        callee_path: callee.def_path.clone(),
        crate_name: callee.crate_name.clone(),
        def_hash: callee.def_hash.clone(),
        kind: "external".into(),
    });
    caller.coroutines.push(json!({
        "def_hash": "994b351a5569830-abcdef0123456789",
        "blocks": [
            {
                "block": 3,
                "kind": "poll",
                "cleanup": false,
                "def_hash": callee.def_hash,
                "callee": callee.def_path,
                "source": {"line": 42}
            },
            {
                "block": 4,
                "kind": "call",
                "cleanup": true,
                "def_hash": callee.def_hash,
                "callee": callee.def_path,
                "source": {"line": 43}
            }
        ]
    }));

    let sites = internal_call_sites(&caller, &callee);
    assert_eq!(sites.len(), 2);
    assert_eq!(sites[0], InternalCallSite::Dependency);
    assert_eq!(
        sites[1],
        InternalCallSite::Coroutine {
            frame: "994b351a5569830-abcdef0123456789".into(),
            block: 3,
            source: json!({"line": 42}),
        }
    );
}

#[test]
fn coverage_directory_receipt_reader_and_native_identity_positive_and_negative() {
    let tmp = TempDir::new().unwrap();
    let out_dir = tmp.path().join("cov");
    fs::create_dir(&out_dir).unwrap();

    // Empty directory fails closed (warm Cargo cache simulation)
    assert!(read_coverage_directory(&out_dir, "nonce-1").is_err());

    let valid_receipt = json!({
        "schema_version": 1,
        "kind": "rust-mir-extraction",
        "nonce": "nonce-1",
        "crate_name": "member_a",
        "coverage": {"crate_hash": "abc", "definitions": [], "instances": {}}
    });
    let file_b = out_dir.join("member_b-0000000000000002.json");
    let file_a = out_dir.join("member_a-0000000000000001.json");
    fs::write(&file_a, valid_receipt.to_string()).unwrap();
    let mut rec_b = valid_receipt.clone();
    rec_b["crate_name"] = json!("member_b");
    fs::write(&file_b, rec_b.to_string()).unwrap();

    let receipts = read_coverage_directory(&out_dir, "nonce-1").unwrap();
    assert_eq!(receipts.len(), 2);
    // Deterministic lexicographic ordering
    assert_eq!(receipts[0].crate_name, "member_a");
    assert_eq!(receipts[1].crate_name, "member_b");

    // Stale nonce fails closed
    assert!(read_coverage_directory(&out_dir, "stale-nonce").is_err());

    // Crate name mismatch with filename fails closed
    let bad_dir = tmp.path().join("bad_crate");
    fs::create_dir(&bad_dir).unwrap();
    fs::write(
        bad_dir.join("wrong_name-0123abcd.json"),
        valid_receipt.to_string(),
    )
    .unwrap();
    assert!(read_coverage_directory(&bad_dir, "nonce-1").is_err());

    // Malformed filename fails closed
    let bad_name_dir = tmp.path().join("bad_name");
    fs::create_dir(&bad_name_dir).unwrap();
    fs::write(
        bad_name_dir.join("member_a-NOTHEX.json"),
        valid_receipt.to_string(),
    )
    .unwrap();
    assert!(read_coverage_directory(&bad_name_dir, "nonce-1").is_err());

    // Symlinked receipt fails closed
    #[cfg(unix)]
    {
        let sym_dir = tmp.path().join("sym_dir");
        fs::create_dir(&sym_dir).unwrap();
        symlink(&file_a, sym_dir.join("member_a-0000000000000001.json")).unwrap();
        assert!(read_coverage_directory(&sym_dir, "nonce-1").is_err());
    }

    // Coverage plan rejects existing regular file at output_path and ambiguous crates
    let manifest = tmp.path().join("Cargo.toml");
    fs::write(&manifest, "[package]\nname=\"demo\"\nversion=\"0.1.0\"\n").unwrap();
    let driver_bin = tmp.path().join("driver");
    fs::write(&driver_bin, b"driver").unwrap();
    let pinned = PinnedDriver::locate_and_pin(&driver_bin, None).unwrap();
    let existing_file = tmp.path().join("not-a-dir.json");
    fs::write(&existing_file, "{}").unwrap();
    let cfg_file_out = DriverConfig {
        manifest_path: manifest.clone(),
        packages: vec!["member_a".into(), "member_b".into()],
        profile: "dev".into(),
        features: vec![],
        no_default_features: false,
        toolchain: None,
        target_dir: tmp.path().join("target"),
        mode: DriverMode::Coverage,
        target_kind: contracts_frontend_rust::RustTargetKind::Lib,
        extra_cfgs: Vec::new(),
        rustflags: Vec::new(),
    };
    assert!(build_driver_plan(&cfg_file_out, pinned.clone(), existing_file, "n").is_err());
    let cfg_ambiguous = DriverConfig {
        packages: vec!["foo-bar".into(), "foo_bar".into()],
        ..cfg_file_out
    };
    assert!(
        build_driver_plan(&cfg_ambiguous, pinned, tmp.path().join("cov2"), "n").is_err()
    );

    // Native frontend identity over real repo root is deterministic and binds driver binary
    let root = repo_root();
    let id1 = native_frontend_identity(&root, None).unwrap();
    let id2 = native_frontend_identity(&root, None).unwrap();
    assert_eq!(id1, id2);
    assert!(id1.files.contains_key("rust/driver/Cargo.toml"));
    assert!(id1.files.contains_key("rust/driver/src/main.rs"));
    assert!(id1
        .files
        .contains_key("rust/crates/contracts-frontend-rust/Cargo.toml"));
    assert!(id1
        .files
        .contains_key("rust/crates/contracts-frontend-rust/src/lib.rs"));

    let id_with_bin = native_frontend_identity(&root, Some(&driver_bin)).unwrap();
    assert_ne!(id1.fingerprint, id_with_bin.fingerprint);
    assert!(id_with_bin.files.contains_key("driver/binary"));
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
fn live_pinned_toolchain_and_workspace_coverage_on_fixtures() {
    // Negative: non-existent toolchain fails closed
    assert!(verify_toolchain("nightly-1999-01-01-nonexistent").is_err());

    let require_live = require_live_driver_tests();
    if !require_live && !pinned_nightly_is_installed() {
        return;
    }

    // Positive: pinned nightly + rustc-dev sysroot verification
    let tc = match verify_toolchain(PINNED_NIGHTLY) {
        Ok(tc) => tc,
        Err(err) if require_live => {
            panic!("pinned nightly with rustc-dev must exist when live driver tests are required: {err}");
        }
        Err(_) => return,
    };
    assert_eq!(tc.toolchain, PINNED_NIGHTLY);
    assert!(tc.lib_dir.is_dir());

    let root = repo_root();
    let driver_manifest = root.join("rust/driver/Cargo.toml");
    let (pinned_driver, built_tc) =
        ensure_driver_built(PINNED_NIGHTLY, &driver_manifest, None)
            .expect("ensure_driver_built must build/verify pinned driver");
    assert_eq!(built_tc.toolchain, PINNED_NIGHTLY);
    check_coverage_contract_tables(&pinned_driver);
    let driver_bin = pinned_driver.path;

    // Live locked dev+release workspace coverage on tests/fixtures/exits/
    let exits_manifest = root.join("tests/fixtures/exits/Cargo.toml");
    let mut cfg = WorkspaceCoverageConfig::new(&exits_manifest, &root, vec!["exits".into()]);
    cfg.driver_binary = Some(driver_bin.clone());
    let report = inventory_workspace_coverage(&cfg).expect("exits coverage build must succeed");
    assert_eq!(report.whole_driver, ProofStatus::Unproved);
    assert_eq!(report.profiles.len(), 2);
    assert_eq!(report.profiles[0].id, "dev");
    assert_eq!(report.profiles[1].id, "release");
    assert!(!report.profiles[0].definitions.is_empty());
    assert!(!report.profiles[0].instances.is_empty());
    validate_coverage(&report, None).expect("exits coverage report must validate");

    // Live locked dev+release workspace coverage on tests/fixtures/rust_workspace/ (member_a + member_b)
    let ws_manifest = root.join("tests/fixtures/rust_workspace/Cargo.toml");
    let mut ws_cfg = WorkspaceCoverageConfig::new(
        &ws_manifest,
        &root,
        vec!["member_a".into(), "member_b".into()],
    );
    ws_cfg.driver_binary = Some(driver_bin);
    let ws_report =
        inventory_workspace_coverage(&ws_cfg).expect("rust_workspace coverage must succeed");
    assert_eq!(ws_report.packages.len(), 2);
    assert_eq!(ws_report.whole_driver, ProofStatus::Unproved);
    validate_coverage(&ws_report, None).expect("rust_workspace coverage must validate");

    // Reproduce the original stable digest ordering and independent public seal.
    let mut replay = ws_report.clone();
    for profile in &mut replay.profiles {
        profile
            .artifacts
            .sort_by_key(|a| canonical_json_sha256(a).unwrap());
        profile
            .unsafe_impls
            .sort_by_key(|u| canonical_json_sha256(u).unwrap());
        profile
            .reexports
            .sort_by_key(|r| canonical_json_sha256(r).unwrap());
    }
    assert_eq!(replay.seal().unwrap(), ws_report);
}

fn check_coverage_contract_tables(driver: &PinnedDriver) {
    // Both impls inherit a trait contract from a declaration after the methods.
    // A non-impl in between must not inherit it.
    let temp = TempDir::new().unwrap();
    let dir = temp.path();
    let macros = repo_root().join("rust/contracts-macros");
    fs::write(
        dir.join("Cargo.toml"),
        format!(
            r#"[package]
name = "coverage-tables"
version = "0.1.0"
edition = "2021"
[lib]
path = "lib.rs"
[lints.rust]
unexpected_cfgs = {{ level = "deny", check-cfg = ["cfg(coverage_dev_only)", "cfg(coverage_release_only)"] }}
[dependencies]
cpp-contracts-macros = {{ path = {macros:?} }}
"#
        ),
    )
    .unwrap();
    fs::write(
        dir.join("lib.rs"),
        r#"
#[cfg(coverage_dev_only)]
pub fn dev_only() {}
#[cfg(coverage_release_only)]
pub fn release_only() {}
pub trait Identity { fn identity(x: u32) -> u32; }
impl Identity for u8 { fn identity(x: u32) -> u32 { x } }
pub fn identity(x: u32) -> u32 { x }
impl Identity for u16 { fn identity(x: u32) -> u32 { x } }

cpp_contracts_macros::trait_contract! {
    trait Identity {
        #[contract(ensures(result == x))]
        fn identity(x: u32) -> u32;
    }
}
cpp_contracts_macros::extern_contract! {
    #[boundary(id = "runtime/spawn", safety = "runtime task handoff")]
    fn std::thread::spawn;
}
"#,
    )
    .unwrap();
    let out = dir.join("coverage");
    let nonce = contracts_frontend_rust::generate_random_nonce().unwrap();
    let status = std::process::Command::new("cargo")
        .current_dir(dir)
        .args([&format!("+{PINNED_NIGHTLY}"), "build", "--lib", "--offline"])
        .env("RUSTC_WRAPPER", &driver.path)
        .env("CPP_CONTRACTS_RUST_TARGET_CRATE", "coverage_tables")
        .env("CPP_CONTRACTS_RUST_COVERAGE", "1")
        .env("CPP_CONTRACTS_RUST_EXTRACT_OUT", &out)
        .env("CPP_CONTRACTS_RUST_EXTRACT_NONCE", &nonce)
        .env("CARGO_TARGET_DIR", dir.join("target"))
        .status()
        .unwrap();
    assert!(status.success());
    let receipts = read_coverage_directory(&out, &nonce).unwrap();
    assert_eq!(receipts.len(), 1);
    let definitions = receipts[0].payload["coverage"]["definitions"]
        .as_array()
        .unwrap();
    let mut inherited = 0;
    let mut direct = 0;
    for row in definitions.iter().filter(|r| !r["scalar"].is_null()) {
        let scalar = &row["scalar"];
        let docs = scalar["contract_docs"].as_array().unwrap();
        if row["implements"].is_null() {
            assert!(docs.is_empty());
            direct += 1;
        } else {
            assert_eq!(docs.len(), 1);
            inherited += 1;
        }
        assert_eq!(scalar["mir_safety"]["extern_boundaries"]["enforced"], true);
    }
    assert_eq!((inherited, direct), (2, 1));

    let mut config = WorkspaceCoverageConfig::new(
        dir.join("Cargo.toml"),
        repo_root(),
        vec!["coverage-tables".into()],
    );
    config.driver_binary = Some(driver.path.clone());
    config
        .set_profile_flags("dev", &["coverage_dev_only".into()], &[])
        .unwrap();
    config
        .set_profile_flags("release", &[], &["--cfg=coverage_release_only".into()])
        .unwrap();
    assert!(config.set_profile_flags("release", &[], &[]).is_err());
    let report = inventory_workspace_coverage(&config).unwrap();
    for profile in &report.profiles {
        let names: Vec<_> = profile
            .definitions
            .values()
            .map(|d| d.name.as_str())
            .collect();
        assert_eq!(
            names.contains(&"coverage_tables::dev_only"),
            profile.id == "dev"
        );
        assert_eq!(
            names.contains(&"coverage_tables::release_only"),
            profile.id == "release"
        );
        let mut annotated = 0;
        for (hash, row) in &profile.definitions {
            let unit = &profile.invocations[&row.unit];
            let id = contracts_frontend_rust::rust_definition_id(&unit.crate_name, hash, &row.name)
                .unwrap();
            assert!(id.starts_with("rustc:"));
            if row.implements.is_some() {
                assert_eq!(row.source_file, "lib.rs");
                assert_eq!(row.annotation.as_ref().unwrap().len(), 64);
                annotated += 1;
            } else {
                assert!(row.annotation.is_none());
            }
            assert_ne!(row.outcome, "proved");
        }
        assert_eq!(annotated, 2);
    }
}
