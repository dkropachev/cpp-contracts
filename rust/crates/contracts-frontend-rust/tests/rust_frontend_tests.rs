use contracts_frontend_rust::{
    build_driver_plan, build_equivalence_justification, enumerate_requests, parse_driver_output,
    partition_feature_space, validate_equivalence_justification, ArithmeticDomain, DriverConfig,
    ExprDomain, FeatureMemberEvidence, FeatureRequest, FeatureSpace, OutcomeKind, OverflowMode,
    PackageFeatureSpec, PinnedDriver, SharedContract, SharedExpr, SharedLanguage, SharedParameter,
    SharedType, SharedVerificationUnit, SourceLocation, SourceSpan, SHARED_IR_SCHEMA_VERSION,
    SHARED_IR_SEMANTICS,
};
use contracts_schema::{sha256_bytes, AnnotationStatus, ProgressRecord, ProofStatus};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use tempfile::TempDir;

fn sample_span() -> SourceSpan {
    SourceSpan {
        begin: SourceLocation {
            file: "src/math.rs".to_string(),
            line: 10,
            column: 1,
            offset: 120,
        },
        end: SourceLocation {
            file: "src/math.rs".to_string(),
            line: 14,
            column: 2,
            offset: 210,
        },
    }
}

fn sample_valid_unit(lang: SharedLanguage) -> SharedVerificationUnit {
    let hex = sha256_bytes(b"sample_unit_seed");
    let id = format!("{}{hex}", lang.id_prefix());
    let u32_ty = SharedType::integer(32, false, Some("u32".to_string()));
    let body = SharedExpr::Binary {
        operator: "+".to_string(),
        left: Box::new(SharedExpr::Parameter {
            name: "a".to_string(),
            ty: u32_ty.clone(),
        }),
        right: Box::new(SharedExpr::Parameter {
            name: "b".to_string(),
            ty: u32_ty.clone(),
        }),
        ty: u32_ty.clone(),
        domain: ExprDomain {
            arithmetic: ArithmeticDomain::Machine,
            ty: u32_ty.clone(),
            overflow: OverflowMode::Modulo2Bits,
        },
        requires: Vec::new(),
        outcomes: vec![OutcomeKind::Normal],
    };

    SharedVerificationUnit {
        schema_version: SHARED_IR_SCHEMA_VERSION,
        semantics: SHARED_IR_SEMANTICS.to_string(),
        language: lang,
        id,
        qualified_name: "demo::wrapping_add".to_string(),
        profile: "release".to_string(),
        source: sample_span(),
        source_sha256: sha256_bytes(b"fn wrapping_add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }"),
        parameters: vec![
            SharedParameter {
                name: "a".to_string(),
                ty: u32_ty.clone(),
                source_type: "u32".to_string(),
            },
            SharedParameter {
                name: "b".to_string(),
                ty: u32_ty.clone(),
                source_type: "u32".to_string(),
            },
        ],
        return_type: u32_ty,
        body: Some(body),
        contract: SharedContract {
            annotation_status: AnnotationStatus::Ready,
            proof_status: ProofStatus::Unproved,
            requires: vec!["true".to_string()],
            ensures: vec!["result == (a + b) mod 2^32".to_string()],
            modifies: Vec::new(),
            invariants: Vec::new(),
            progress: Some(ProgressRecord {
                outcome: ProofStatus::Conditional,
                discharged_by_safety: false,
                premises: vec!["fair-scheduler-polling".to_string()],
            }),
            assumptions: Vec::new(),
        },
        lifetime_extensions: BTreeMap::new(),
        fingerprint: String::new(),
    }
    .seal()
    .expect("valid unit must seal")
}

#[test]
fn shared_ir_positive_roundtrip_and_negative_controls_fail_closed() {
    let rust_unit = sample_valid_unit(SharedLanguage::Rust);
    let cpp_unit = sample_valid_unit(SharedLanguage::Cpp);
    assert!(rust_unit.id.starts_with("rustc:"));
    assert!(cpp_unit.id.starts_with("clang:"));

    let json_text = serde_json::to_string(&rust_unit).unwrap();
    let parsed: SharedVerificationUnit = serde_json::from_str(&json_text).unwrap();
    parsed.validate().expect("roundtrip must validate");

    // Negative 1: unknown field rejected by #[serde(deny_unknown_fields)]
    let mut val: serde_json::Value = serde_json::to_value(&rust_unit).unwrap();
    val["waived"] = json!(true);
    assert!(serde_json::from_value::<SharedVerificationUnit>(val).is_err());

    // Negative 2: wrong language ID prefix rejected
    let mut bad_prefix = rust_unit.clone();
    bad_prefix.id = cpp_unit.id.clone();
    assert!(bad_prefix.seal().is_err());

    // Negative 3: MathematicalInteger forbidden in source machine IR
    let mut bad_math = rust_unit.clone();
    bad_math.return_type = SharedType::MathematicalInteger;
    assert!(bad_math.seal().is_err());

    // Negative 4: arithmetic '+' with OverflowMode::NotApplicable rejected
    let mut bad_overflow = rust_unit.clone();
    if let Some(SharedExpr::Binary { ref mut domain, .. }) = bad_overflow.body {
        domain.overflow = OverflowMode::NotApplicable;
    }
    assert!(bad_overflow.seal().is_err());

    // Negative 5: PanicOnOverflow without abnormal outcome or guard rejected
    let mut bad_panic = rust_unit.clone();
    if let Some(SharedExpr::Binary {
        ref mut domain,
        ref mut outcomes,
        ref mut requires,
        ..
    }) = bad_panic.body
    {
        domain.overflow = OverflowMode::PanicOnOverflow;
        *outcomes = vec![OutcomeKind::Normal];
        requires.clear();
    }
    assert!(bad_panic.seal().is_err());

    // Negative 6: progress.discharged_by_safety == true rejected
    let mut bad_progress = rust_unit.clone();
    bad_progress.contract.progress.as_mut().unwrap().discharged_by_safety = true;
    assert!(bad_progress.seal().is_err());

    // Negative 7: conditional progress with empty premises rejected
    let mut empty_premises = rust_unit.clone();
    empty_premises.contract.progress.as_mut().unwrap().premises.clear();
    assert!(empty_premises.seal().is_err());

    // Negative 8: tampered fingerprint rejected
    let mut tampered = rust_unit.clone();
    tampered.qualified_name = "demo::tampered".to_string();
    assert!(tampered.validate().is_err());

    // Negative 9: annotation_status="proved" rejected at serde deserialization
    let mut conflated: serde_json::Value = serde_json::to_value(&rust_unit).unwrap();
    conflated["contract"]["annotation_status"] = json!("proved");
    assert!(serde_json::from_value::<SharedVerificationUnit>(conflated).is_err());
}

#[test]
fn pinned_driver_sha256_symlink_plan_and_output_parsing() {
    let tmp = TempDir::new().unwrap();
    let driver_bin = tmp.path().join("cpp-contracts-rustc-driver");
    fs::write(&driver_bin, b"fake-driver-binary-v1").unwrap();
    let expected_sha = sha256_bytes(b"fake-driver-binary-v1");

    // Positive: locates and pins regular file with matching SHA-256
    let pinned = PinnedDriver::locate_and_pin(&driver_bin, Some(&expected_sha)).unwrap();
    assert_eq!(pinned.sha256, expected_sha);

    // Negative 1: SHA-256 mismatch fails closed
    let wrong_sha = sha256_bytes(b"other");
    assert!(PinnedDriver::locate_and_pin(&driver_bin, Some(&wrong_sha)).is_err());

    // Negative 2: symlinked driver binary fails closed
    #[cfg(unix)]
    {
        let link = tmp.path().join("driver-symlink");
        symlink(&driver_bin, &link).unwrap();
        assert!(PinnedDriver::locate_and_pin(&link, Some(&expected_sha)).is_err());
    }

    // Build deterministic Cargo invocation plan
    let manifest = tmp.path().join("Cargo.toml");
    fs::write(&manifest, "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n").unwrap();
    let cfg = DriverConfig {
        manifest_path: manifest,
        packages: vec!["demo-core".to_string()],
        profile: "dev".to_string(),
        features: vec!["demo-core/tls".to_string()],
        no_default_features: true,
        toolchain: Some("nightly-2026-08-20".to_string()),
        target_dir: tmp.path().join("target"),
        coverage_mode: false,
    };
    let plan = build_driver_plan(&cfg, pinned, tmp.path().join("out.json"), "nonce-42").unwrap();
    assert_eq!(plan.program, "cargo");
    assert!(plan.args.contains(&"+nightly-2026-08-20".to_string()));
    assert!(plan.args.contains(&"--no-default-features".to_string()));
    assert!(plan.args.contains(&"--features".to_string()));
    assert_eq!(plan.env.get("CARGO_INCREMENTAL").map(String::as_str), Some("0"));
    assert_eq!(
        plan.env
            .get("CPP_CONTRACTS_RUST_EXTRACT_NONCE")
            .map(String::as_str),
        Some("nonce-42")
    );
    assert_eq!(
        plan.env
            .get("CPP_CONTRACTS_RUST_TARGET_CRATE")
            .map(String::as_str),
        Some("demo_core")
    );

    // Positive driver JSON parsing
    let src_sha = sha256_bytes(b"pub fn inc(x: u32) -> u32 { x.wrapping_add(1) }");
    let raw_json = json!({
        "driver_version": "0.1.0",
        "crate_name": "demo_core",
        "mir_stage": "mir_drops_elaborated_and_const_checked",
        "nonce": "nonce-42",
        "rustc_args": ["--crate-name", "demo_core"],
        "functions": [{
            "def_path": "demo_core::inc",
            "file": "src/lib.rs",
            "line": 1,
            "column": 1,
            "offset": 0,
            "source_sha256": src_sha,
            "parameters": [{
                "name": "x",
                "type": {"kind": "integer", "bits": 32, "signed": false, "source_type": "u32"},
                "source_type": "u32"
            }],
            "return_type": {"kind": "integer", "bits": 32, "signed": false, "source_type": "u32"},
            "annotation_status": "ready",
            "requires": ["true"],
            "ensures": ["result == x.wrapping_add(1)"],
            "progress": {
                "outcome": "conditional",
                "discharged_by_safety": false,
                "premises": ["tokio-executor-polls-ready-tasks"]
            }
        }]
    });

    let report = parse_driver_output(&raw_json.to_string(), "nonce-42", "dev").unwrap();
    assert_eq!(report.proof_status, ProofStatus::Unproved);
    assert_eq!(report.units.len(), 1);
    assert_eq!(report.units[0].contract.annotation_status, AnnotationStatus::Ready);
    assert_eq!(report.units[0].contract.proof_status, ProofStatus::Unproved);

    // Negative 3: warm-cache nonce mismatch fails closed
    assert!(parse_driver_output(&raw_json.to_string(), "wrong-nonce", "dev").is_err());

    // Negative 4: driver claiming annotation_status="proved" fails closed
    let mut bad_status = raw_json.clone();
    bad_status["functions"][0]["annotation_status"] = json!("proved");
    assert!(parse_driver_output(&bad_status.to_string(), "nonce-42", "dev").is_err());

    // Negative 5: driver claiming discharged_by_safety=true fails closed
    let mut bad_safety = raw_json.clone();
    bad_safety["functions"][0]["progress"]["discharged_by_safety"] = json!(true);
    assert!(parse_driver_output(&bad_safety.to_string(), "nonce-42", "dev").is_err());
}

fn build_test_feature_space() -> FeatureSpace {
    let mut core_features = BTreeMap::new();
    core_features.insert("default".to_string(), vec!["std".to_string()]);
    core_features.insert("std".to_string(), vec![]);
    core_features.insert(
        "full".to_string(),
        vec!["std".to_string(), "tls/openssl".to_string()],
    );

    let mut tls_features = BTreeMap::new();
    tls_features.insert("openssl".to_string(), vec!["dep:openssl-sys".to_string()]);
    tls_features.insert("unstable-ext".to_string(), vec![]);

    let mut core_deps = BTreeMap::new();
    core_deps.insert("tls".to_string(), "driver-tls".to_string());

    let specs = vec![
        PackageFeatureSpec {
            name: "driver-core".to_string(),
            package_id: "path+<workspace>/core#driver-core@0.1.0".to_string(),
            features: core_features,
            local_deps: core_deps,
        },
        PackageFeatureSpec {
            name: "driver-tls".to_string(),
            package_id: "path+<workspace>/tls#driver-tls@0.1.0".to_string(),
            features: tls_features,
            local_deps: BTreeMap::new(),
        },
    ];

    FeatureSpace::from_packages(
        &specs,
        &["driver-tls/unstable-ext".to_string()],
        "x86_64-unknown-linux-gnu",
        BTreeMap::from([("Cargo.toml".to_string(), sha256_bytes(b"workspace"))]),
    )
    .expect("valid feature space")
}

#[test]
fn feature_185_partition_and_equivalence_justification_positive_and_negative() {
    let space = build_test_feature_space();
    // Stable axes: driver-core/default, driver-core/full, driver-core/std, driver-tls/openssl (4 axes)
    assert_eq!(space.axes.len(), 4);
    assert_eq!(space.requests, 1 << 5); // 32 raw requests (defaults={false,true} x 2^4)
    // driver-tls/openssl is an external switch (`dep:openssl-sys`).
    assert_eq!(space.external_axes, vec!["driver-tls/openssl".to_string()]);

    let all_reqs = enumerate_requests(&space, false);
    assert_eq!(all_reqs.len(), space.requests);
    let reps = enumerate_requests(&space, true);
    assert_eq!(reps.len(), space.candidate_classes);

    let partition = partition_feature_space(&space).unwrap();
    assert_eq!(partition.total_requests, space.requests);
    assert_eq!(partition.total_candidate_classes, space.candidate_classes);
    assert_eq!(partition.proof_status, ProofStatus::Unproved);
    assert_eq!(partition.buckets.len(), 2); // openssl off vs openssl on

    // Construct complete evidence for all 32 raw requests:
    // Artifact digest depends strictly on the effective feature closure (std, openssl).
    let mut evidence = Vec::new();
    for req in &all_reqs {
        let closure = space.closure(req).unwrap();
        let has_std = closure.contains("driver-core/std");
        let has_tls = closure.contains("driver-tls/openssl");
        let artifact_digest = sha256_bytes(format!("art:std={has_std}:tls={has_tls}").as_bytes());
        let proj_digest = sha256_bytes(format!("proj:tls={has_tls}").as_bytes());

        let mut exported = BTreeSet::from(["driver_core::connect".to_string()]);
        let mut feat_only = BTreeMap::new();
        if has_std {
            exported.insert("driver_core::std_clock".to_string());
            feat_only.insert(
                "driver-core/std".to_string(),
                BTreeSet::from(["driver_core::std_clock".to_string()]),
            );
        }
        if has_tls {
            exported.insert("driver_tls::openssl_handshake".to_string());
            feat_only.insert(
                "driver-tls/openssl".to_string(),
                BTreeSet::from(["driver_tls::openssl_handshake".to_string()]),
            );
        }

        evidence.push(FeatureMemberEvidence {
            request: req.clone(),
            profile: "release".to_string(),
            lowered_artifact_digest: artifact_digest,
            unit_graph_projection_digest: proj_digest,
            exported_symbols: exported,
            feature_only_symbols: feat_only,
        });
    }

    // Positive: complete equivalence justification validates cleanly with require_complete=true
    let justification =
        build_equivalence_justification(&space, "release", &evidence).unwrap();
    assert_eq!(justification.examined_requests, 32);
    assert_eq!(justification.unexamined_requests, 0);
    assert!(justification.unexamined_axes.is_empty());
    assert_eq!(justification.classes.len(), 4); // (std x tls) = 4 distinct lowered artifacts
    assert_eq!(justification.proof_status, ProofStatus::Unproved);
    validate_equivalence_justification(&justification, &space, &evidence, true)
        .expect("complete justification must validate");

    // Negative 1: missing feature-only symbol on active axis fails closed!
    let mut missing_sym_ev = evidence.clone();
    let tls_member = missing_sym_ev
        .iter_mut()
        .find(|e| e.feature_only_symbols.contains_key("driver-tls/openssl"))
        .unwrap();
    tls_member
        .exported_symbols
        .remove("driver_tls::openssl_handshake");
    assert!(build_equivalence_justification(&space, "release", &missing_sym_ev).is_err());

    // Negative 2: identical lowered_artifact_digest in a multi-member class but disagreeing exported_symbols fails closed!
    let mut mismatch_syms = evidence.clone();
    let shared_class_member = mismatch_syms
        .iter_mut()
        .find(|e| e.request.defaults && e.request.features.is_empty())
        .unwrap();
    shared_class_member
        .exported_symbols
        .insert("driver_core::extra_unaccounted_symbol".to_string());
    assert!(build_equivalence_justification(&space, "release", &mismatch_syms).is_err());

    // Negative 3: mismatched artifact digest against retained justification fails closed!
    let mut tampered_ev = evidence.clone();
    tampered_ev[0].lowered_artifact_digest = sha256_bytes(b"different-binary");
    assert!(validate_equivalence_justification(&justification, &space, &tampered_ev, true).is_err());

    // Negative 4: unexamined feature axis / incomplete coverage fails closed when require_complete=true!
    let partial_ev: Vec<FeatureMemberEvidence> = evidence
        .iter()
        .filter(|e| !e.request.features.contains(&"driver-tls/openssl".to_string())
            && !e.request.features.contains(&"driver-core/full".to_string()))
        .cloned()
        .collect();
    let partial_just = build_equivalence_justification(&space, "release", &partial_ev).unwrap();
    assert!(partial_just.unexamined_requests > 0);
    assert!(partial_just
        .unexamined_axes
        .contains(&"driver-tls/openssl".to_string()));
    // Allowed with require_complete=false (explicitly surfaces unexamined axes),
    // rejected fail-closed with require_complete=true!
    assert!(validate_equivalence_justification(&partial_just, &space, &partial_ev, false).is_ok());
    assert!(validate_equivalence_justification(&partial_just, &space, &partial_ev, true).is_err());

    // Negative 5: undeclared/unstable axis in request fails closed!
    let bad_req = FeatureRequest::canonical(false, vec!["driver-tls/unstable-ext".to_string()]);
    assert!(space.closure(&bad_req).is_err());

    // Negative 6: forged proof_status=Proved fails closed!
    let mut forged = justification.clone();
    forged.proof_status = ProofStatus::Proved;
    assert!(validate_equivalence_justification(&forged, &space, &evidence, false).is_err());
}

#[test]
fn review_cycle1_serde_deserialization_driver_hardening_div_guards_and_feature_consistency() {
    // Finding #2: Direct serde_json::from_value rejects discharged_by_safety=true,
    // empty conditional premises, MathematicalInteger, and tampered fingerprint!
    let bad_contract_safety = json!({
        "annotation_status": "ready",
        "proof_status": "unproved",
        "progress": {
            "outcome": "conditional",
            "discharged_by_safety": true,
            "premises": ["fair-scheduler"]
        }
    });
    assert!(
        serde_json::from_value::<SharedContract>(bad_contract_safety).is_err(),
        "SharedContract Deserialize must reject discharged_by_safety=true"
    );

    let bad_contract_empty_prem = json!({
        "annotation_status": "ready",
        "proof_status": "unproved",
        "progress": {
            "outcome": "conditional",
            "discharged_by_safety": false,
            "premises": []
        }
    });
    assert!(
        serde_json::from_value::<SharedContract>(bad_contract_empty_prem).is_err(),
        "SharedContract Deserialize must reject empty conditional premises"
    );

    let unit = sample_valid_unit(SharedLanguage::Rust);
    let mut unit_bad_fp = serde_json::to_value(&unit).unwrap();
    unit_bad_fp["qualified_name"] = json!("demo::tampered_on_wire");
    assert!(
        serde_json::from_value::<SharedVerificationUnit>(unit_bad_fp).is_err(),
        "SharedVerificationUnit Deserialize must reject tampered fingerprint"
    );

    let mut unit_bad_math = serde_json::to_value(&unit).unwrap();
    unit_bad_math["return_type"] = json!({"kind": "mathematical-integer"});
    assert!(
        serde_json::from_value::<SharedVerificationUnit>(unit_bad_math).is_err(),
        "SharedVerificationUnit Deserialize must reject MathematicalInteger"
    );

    // Finding #12d: '/' and '%' with OverflowMode::NotApplicable and no guard/abnormal outcome fail closed!
    let u32_ty = SharedType::integer(32, false, Some("u32".to_string()));
    let mut unguarded_div = unit.clone();
    unguarded_div.body = Some(SharedExpr::Binary {
        operator: "/".to_string(),
        left: Box::new(SharedExpr::Parameter {
            name: "a".to_string(),
            ty: u32_ty.clone(),
        }),
        right: Box::new(SharedExpr::Parameter {
            name: "b".to_string(),
            ty: u32_ty.clone(),
        }),
        ty: u32_ty.clone(),
        domain: ExprDomain {
            arithmetic: ArithmeticDomain::Machine,
            ty: u32_ty.clone(),
            overflow: OverflowMode::NotApplicable,
        },
        requires: vec![],
        outcomes: vec![OutcomeKind::Normal],
    });
    assert!(
        unguarded_div.clone().seal().is_err(),
        "unguarded '/' with OverflowMode::NotApplicable must fail closed"
    );
    if let Some(SharedExpr::Binary { ref mut requires, .. }) = unguarded_div.body {
        requires.push("nonzero-divisor".to_string());
    }
    unguarded_div
        .seal()
        .expect("guarded '/' with nonzero-divisor must pass");

    // Finding #4: Cryptographic random nonces, driver argument validation, symlink rejection, duplicate def_path!
    let n1 = contracts_frontend_rust::generate_random_nonce().unwrap();
    let n2 = contracts_frontend_rust::generate_random_nonce().unwrap();
    assert_eq!(n1.len(), 32);
    assert_ne!(n1, n2);

    let tmp = TempDir::new().unwrap();
    let driver_bin = tmp.path().join("driver");
    fs::write(&driver_bin, b"driver-bytes").unwrap();
    let pinned = PinnedDriver::locate_and_pin(&driver_bin, None).unwrap();
    let manifest = tmp.path().join("Cargo.toml");
    fs::write(&manifest, "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n").unwrap();

    // Leading `-` in package name rejected
    let bad_pkg_cfg = DriverConfig {
        manifest_path: manifest.clone(),
        packages: vec!["--all-features".to_string()],
        profile: "dev".to_string(),
        features: vec![],
        no_default_features: false,
        toolchain: None,
        target_dir: tmp.path().join("target"),
        coverage_mode: false,
    };
    assert!(build_driver_plan(&bad_pkg_cfg, pinned.clone(), tmp.path().join("out.json"), "n").is_err());

    // Symlinked target_dir / output_path rejected
    #[cfg(unix)]
    {
        let real_dir = tmp.path().join("real_dir");
        fs::create_dir(&real_dir).unwrap();
        let sym_target = tmp.path().join("sym_target");
        symlink(&real_dir, &sym_target).unwrap();
        let sym_cfg = DriverConfig {
            manifest_path: manifest.clone(),
            packages: vec!["demo".to_string()],
            profile: "dev".to_string(),
            features: vec![],
            no_default_features: false,
            toolchain: None,
            target_dir: sym_target,
            coverage_mode: false,
        };
        assert!(build_driver_plan(&sym_cfg, pinned.clone(), tmp.path().join("out.json"), "n").is_err());

        let sym_out = tmp.path().join("sym_out.json");
        symlink(tmp.path().join("other.json"), &sym_out).unwrap();
        let ok_cfg = DriverConfig {
            manifest_path: manifest.clone(),
            packages: vec!["demo".to_string()],
            profile: "dev".to_string(),
            features: vec![],
            no_default_features: false,
            toolchain: None,
            target_dir: tmp.path().join("target_ok"),
            coverage_mode: false,
        };
        assert!(build_driver_plan(&ok_cfg, pinned, sym_out, "n").is_err());
    }

    // Duplicate def_path in parse_driver_output fails closed
    let src_sha = sha256_bytes(b"pub fn dup() {}");
    let dup_json = json!({
        "driver_version": "0.1.0",
        "crate_name": "demo",
        "mir_stage": "mir_drops_elaborated_and_const_checked",
        "nonce": "n1",
        "functions": [
            {
                "def_path": "demo::dup",
                "file": "src/lib.rs",
                "line": 1,
                "source_sha256": src_sha,
                "return_type": {"kind": "unit"}
            },
            {
                "def_path": "demo::dup",
                "file": "src/lib.rs",
                "line": 5,
                "source_sha256": src_sha,
                "return_type": {"kind": "unit"}
            }
        ]
    });
    assert!(parse_driver_output(&dup_json.to_string(), "n1", "dev").is_err());

    // Finding #11: Symlinked Cargo.lock fails closed in FeatureSpace::from_cargo_manifest,
    // and cross-member feature_only_symbols inconsistencies/omissions fail closed!
    #[cfg(unix)]
    {
        let crate_dir = tmp.path().join("crate_sym");
        fs::create_dir_all(crate_dir.join("src")).unwrap();
        fs::write(
            crate_dir.join("Cargo.toml"),
            "[package]\nname = \"sym_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(crate_dir.join("src/lib.rs"), "pub fn f() {}\n").unwrap();
        let ext_lock = tmp.path().join("external.lock");
        fs::write(&ext_lock, "# lock").unwrap();
        symlink(&ext_lock, crate_dir.join("Cargo.lock")).unwrap();
        assert!(
            FeatureSpace::from_cargo_manifest(
                &crate_dir.join("Cargo.toml"),
                &[],
                &[],
                "x86_64-unknown-linux-gnu"
            )
            .is_err(),
            "symlinked Cargo.lock must fail closed"
        );
    }

    let space = build_test_feature_space();
    let d1 = sha256_bytes(b"art1");
    let d2 = sha256_bytes(b"art2");
    let p1 = sha256_bytes(b"proj1");
    // Member 1 declares driver-core/std -> {"sym_std"}; Member 2 also has std active
    // via defaults=true, omits feature_only_symbols map AND omits sym_std from exported_symbols -> MUST FAIL!
    let inconsistent_ev = vec![
        FeatureMemberEvidence {
            request: FeatureRequest::canonical(false, vec!["driver-core/std".to_string()]),
            profile: "release".to_string(),
            lowered_artifact_digest: d1.clone(),
            unit_graph_projection_digest: p1.clone(),
            exported_symbols: BTreeSet::from(["core".to_string(), "sym_std".to_string()]),
            feature_only_symbols: BTreeMap::from([(
                "driver-core/std".to_string(),
                BTreeSet::from(["sym_std".to_string()]),
            )]),
        },
        FeatureMemberEvidence {
            request: FeatureRequest::canonical(true, vec![]),
            profile: "release".to_string(),
            lowered_artifact_digest: d2,
            unit_graph_projection_digest: p1.clone(),
            exported_symbols: BTreeSet::from(["core".to_string()]),
            feature_only_symbols: BTreeMap::new(),
        },
    ];
    assert!(
        build_equivalence_justification(&space, "release", &inconsistent_ev).is_err(),
        "missing canonical feature-only symbol on another active member must fail closed"
    );

    // Inactive axis leaking feature-only symbol must also fail closed!
    let leaked_ev = vec![
        inconsistent_ev[0].clone(),
        FeatureMemberEvidence {
            request: FeatureRequest::canonical(false, vec![]),
            profile: "release".to_string(),
            lowered_artifact_digest: sha256_bytes(b"art3"),
            unit_graph_projection_digest: p1,
            exported_symbols: BTreeSet::from(["core".to_string(), "sym_std".to_string()]),
            feature_only_symbols: BTreeMap::new(),
        },
    ];
    assert!(
        build_equivalence_justification(&space, "release", &leaked_ev).is_err(),
        "leaked feature-only symbol on inactive axis must fail closed"
    );
}
