use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, parse_driver_output, DriverConfig, DriverMode, PinnedDriver,
    RustExtractionReport, SharedExpr, Translation,
};
use contracts_schema::{canonical_json_sha256, sha256_bytes, AnnotationStatus, ProofStatus};
use serde_json::{json, Value};
use std::{env, fs, path::PathBuf, process::Command};

// Captured from the pinned driver. Only the machine-local sysroot prefix
// and indentation have changed. The live test regenerates this input.
const RECEIPT: &str = include_str!("fixtures/driver.json");
const NONCE: &str = "receipt-test";

fn parse(raw: &str) -> RustExtractionReport {
    parse_driver_output(raw, NONCE, "dev").unwrap()
}

fn fixture() -> Value {
    serde_json::from_str(RECEIPT).unwrap()
}

#[test]
fn real_driver_extracts_evidence_without_proof_credit() {
    let report = parse(RECEIPT);
    assert_eq!(report.proof_status, ProofStatus::Unproved);
    assert_eq!(report.units.len(), 2);
    assert_eq!(report.receipt_sha256, sha256_bytes(RECEIPT.as_bytes()));
    assert_eq!(serde_json::to_value(&report.extraction).unwrap(), fixture());
    let Translation::Shared { unit } = &report.units[0].translation else {
        panic!("identity must lower")
    };
    assert_eq!(unit.contract.annotation_status, AnnotationStatus::Ready);
    assert_eq!(unit.contract.proof_status, ProofStatus::Unproved);
    assert_eq!(unit.contract.ensures, ["(result == x)"]);
    assert!(unit.contract.progress.is_none());
    assert!(matches!(&unit.body,Some(SharedExpr::Parameter{name,..}) if name=="x"));
    assert_eq!(
        unit.source_sha256,
        sha256_bytes(b"pub fn identity(x: u32) -> u32 { x }")
    );
    unit.validate().unwrap();
    let Translation::Unsupported { reason } = &report.units[1].translation else {
        panic!("generic body cannot lower")
    };
    assert!(reason.contains("generic"));
    assert!(report.extraction.functions[1].is_generic);
}

#[test]
fn llvm_instance_identity_requires_a_unit_and_unique_symbol_within_it() {
    let mut raw = fixture();
    let id = raw["functions"][0]["def_hash"].clone();
    for invalid in [
        json!([["", "symbol", id]]),
        json!([["a", "", id]]),
        json!([["a", "symbol", ""]]),
        json!([["a", "symbol", id], ["a", "symbol", id]]),
        json!([["b", "symbol", id], ["a", "symbol", id]]),
    ] {
        raw["codegen_instances"] = invalid;
        let error = parse_driver_output(&raw.to_string(), NONCE, "dev").unwrap_err();
        assert!(error.to_string().contains("LLVM instance identity"));
    }
}

#[test]
fn generic_receipts_cannot_relabel_an_input_read_as_type_independent() {
    let mut forged = fixture();
    forged["functions"][0]["is_generic"] = json!(true);
    assert!(parse_driver_output(&forged.to_string(), NONCE, "dev").is_err());
}

#[test]
fn inventory_publishes_the_complete_report_and_canonical_fingerprint() {
    use contracts_schema::to_pretty_canonical_json_string;

    let report = parse(RECEIPT);
    let artifact = report.inventory_artifact().unwrap();
    let digest = canonical_json_sha256(&(
        1,
        "rust-driver-extraction",
        "dev",
        ProofStatus::Unproved,
        sha256_bytes(RECEIPT.as_bytes()),
        &report.units,
    ))
    .unwrap();
    assert_eq!(artifact.fingerprint(), digest);
    let expected = json!({
        "schema_version": 1,
        "kind": "rust-driver-extraction",
        "profile": "dev",
        "proof_status": "unproved",
        "receipt_sha256": report.receipt_sha256,
        "extraction": fixture(),
        "units": report.units,
        "fingerprint": digest,
    });
    assert_eq!(
        to_pretty_canonical_json_string(&artifact).unwrap(),
        to_pretty_canonical_json_string(&expected).unwrap(),
    );
}

#[test]
fn observation_paths_must_be_bound_and_coordinates_well_formed() {
    let mut raw = fixture();
    let path = raw["source_files"][0].clone();
    let mut span = raw["functions"][0]["source"].clone();
    // Imported code can have an absolute sysroot path. The receipt's source
    // table binds it even when the containing function cannot be lowered.
    span["begin"]["file"] = path.clone();
    span["end"]["file"] = path.clone();
    raw["functions"][1]["effects"] = json!({"observations": [span]});
    parse(&raw.to_string());

    let mut sequence = span.clone();
    let b = &span["begin"];
    sequence["begin"] = json!([path, b["line"], b["column"], b["offset"]]);
    raw["functions"][1]["effects"]["observations"][0] = sequence;
    parse(&raw.to_string());

    for (object, field, value) in [
        ("", "begin", json!({"file": path})),
        ("", "begin", json!([path, 0, b["column"], b["offset"]])),
        ("", "end", Value::Null),
        ("", "extra", json!(0)),
        ("/end", "file", json!("src/lib.rs")),
        ("/end", "line", json!(0)),
        ("/end", "column", json!(0)),
        ("/end", "offset", json!(u64::MAX)),
        ("/end", "offset", b["offset"].clone()),
        ("/end", "extra", json!(0)),
    ] {
        let mut invalid = span.clone();
        invalid.pointer_mut(object).unwrap()[field] = value;
        raw["functions"][1]["effects"]["observations"][0] = invalid;
        assert!(
            parse_driver_output(&raw.to_string(), NONCE, "dev").is_err(),
            "accepted invalid {object}/{field}"
        );
    }
    raw["functions"][1]["effects"]["observations"][0] = span;
    raw["source_files"].as_array_mut().unwrap().remove(0);
    let err = parse_driver_output(&raw.to_string(), NONCE, "dev").unwrap_err();
    assert!(err.to_string().contains("unbound compiler observation"));
}

#[test]
fn deferred_rows_keep_order_and_canonical_ids_and_surface_late_errors() {
    let mut raw = fixture();
    let leaf = raw["functions"][0].clone();
    // A distinct DefPathHash can have the same pretty-printed path.
    let mut dependent = leaf.clone();
    dependent["def_hash"] = json!("994b351a5569830-12");
    dependent["dependencies"] = json!([{
        "kind": "internal",
        "crate_name": leaf["crate_name"],
        "callee_path": leaf["def_path"],
        "def_hash": leaf["def_hash"],
    }]);
    raw["functions"]
        .as_array_mut()
        .unwrap()
        .insert(0, dependent);
    let report = parse(&raw.to_string());
    for (index, row) in report.units.iter().enumerate() {
        let function = &report.extraction.functions[index];
        let digest = canonical_json_sha256(&json!({
            "crate_name": function.crate_name,
            "def_path": function.def_path,
            "def_hash": function.def_hash,
        }))
        .unwrap();
        assert_eq!(row.function_index, index);
        assert_eq!(row.id, format!("rustc:{digest}"));
        if index < 2 {
            let Translation::Shared { unit } = &row.translation else {
                panic!("both definitions must lower")
            };
            assert_eq!(unit.id, row.id);
            unit.validate().unwrap();
        }
    }
    assert_ne!(report.units[0].id, report.units[1].id);

    raw["functions"][0]["body"]["statements"][0]["value"]["parameter"] = json!("p7");
    let err = parse_driver_output(&raw.to_string(), NONCE, "dev").unwrap_err();
    assert!(err.to_string().contains("parameter binding"));

    // Missing compiler source takes priority over waiting for a dependency.
    raw["functions"][0]["source_text"] = Value::Null;
    let report = parse(&raw.to_string());
    assert!(matches!(&report.units[0].translation,
        Translation::Unsupported { reason } if reason == "missing compiler source text"));
}

#[test]
fn rejects_stale_invocations_and_malformed_definitions() {
    assert!(parse_driver_output(RECEIPT, "stale", "dev").is_err());
    assert!(parse_driver_output(RECEIPT, NONCE, "").is_err());
    let mut missing = fixture();
    missing["functions"][1]
        .as_object_mut()
        .unwrap()
        .remove("body");
    assert!(parse_driver_output(&missing.to_string(), NONCE, "dev").is_err());
    for (path, value) in [
        ("/schema_version", json!(2)),
        ("/kind", json!("rust-driver-extraction")),
        ("/mir_stage", json!("optimized_mir")),
        ("/driver_version", json!("999.0")),
        ("/pointer_width", json!(32)),
        ("/rustc_args/1", json!("other")),
        ("/features", json!(["extra"])),
        ("/functions/0/parameters/0/id", json!("x")),
        ("/functions/0/crate_name", json!("other")),
        ("/functions/0/qualified_name", json!("unbound")),
        ("/functions/0/def_hash", json!("invalid")),
        ("/functions/0/body", Value::Null),
        ("/functions/0/effects", json!("unknown")),
        (
            "/functions/0/body/statements/0/source/end/file",
            json!("src/missing.rs"),
        ),
        (
            "/functions/0/parameters/0/source/begin/file",
            json!("src/missing.rs"),
        ),
        ("/functions/1/def_hash", json!("123-456")),
        ("/functions/0/source/begin/file", json!("../src/lib.rs")),
        ("/functions/0/source/end/offset", json!(0)),
        ("/functions/0/source/begin/line", json!(0)),
        ("/functions/0/parameters/0/type/bits", json!(31)),
        (
            "/functions/0/body/statements/0/value/parameter",
            json!("p7"),
        ),
        ("/functions/0/contract_docs/0", json!("cpp-contracts:v1:!!")),
        ("/functions/1/unsupported_reason", Value::Null),
    ] {
        let mut raw = fixture();
        *raw.pointer_mut(path).unwrap() = value;
        assert!(
            parse_driver_output(&raw.to_string(), NONCE, "dev").is_err(),
            "accepted {path}"
        );
    }
    for field in [
        "annotation_status",
        "progress",
        "proof_status",
        "future_schema",
    ] {
        let mut raw = fixture();
        raw["functions"][0][field] = json!("proved");
        assert!(
            parse_driver_output(&raw.to_string(), NONCE, "dev").is_err(),
            "accepted {field}"
        );
    }
    let mut raw = fixture();
    raw["functions"][1] = raw["functions"][0].clone();
    assert!(parse_driver_output(&raw.to_string(), NONCE, "dev")
        .unwrap_err()
        .to_string()
        .contains("duplicate"));
}

#[test]
fn only_resolved_typed_predicates_are_ready() {
    use base64::{engine::general_purpose::STANDARD, Engine};
    for (clause, ready) in [
        ("((result == x) && ((x & 1) <= 1))", true),
        ("(result == x.wrapping_add(1))", true),
        ("(result == x + 1)", true),
        ("(result == if x == 0 { 1 } else { x })", true),
        ("(result == x.wrapping_add(true))", false),
        ("(result == 4294967296u32)", false),
        ("machine(result == 1u16)", false),
        ("(result && true)", false),
    ] {
        let mut raw = fixture();
        let doc = STANDARD.encode(
            json!({"schema_version":1,"macro_version":"0.1.0","requires":[],
            "ensures":[clause],"modifies":[]})
            .to_string(),
        );
        raw["functions"][0]["contract_docs"] = json!([format!("cpp-contracts:v1:{doc}")]);
        let report = parse(&raw.to_string());
        assert_eq!(
            report.units[0].annotation.as_ref().unwrap().ensures,
            [clause]
        );
        match &report.units[0].translation {
            Translation::Shared { unit } => {
                assert!(ready, "{clause}");
                assert_eq!(unit.contract.annotation_status, AnnotationStatus::Ready);
                assert_eq!(unit.contract.proof_status, ProofStatus::Unproved);
            }
            Translation::Unsupported { .. } => assert!(!ready, "{clause}"),
        }
    }
}

#[test]
fn retains_unresolved_annotations_and_binds_the_full_receipt() {
    use base64::{engine::general_purpose::STANDARD, Engine};
    let mut raw = fixture();
    let before = parse(&raw.to_string());
    raw["functions"][0]["contract_docs"] = json!([]);
    let pending = parse(&raw.to_string());
    let Translation::Shared { unit } = &pending.units[0].translation else {
        panic!()
    };
    assert_eq!(unit.contract.annotation_status, AnnotationStatus::Pending);
    let original = before.inventory_artifact().unwrap();
    assert_ne!(
        original.fingerprint(),
        pending.inventory_artifact().unwrap().fingerprint()
    );
    let doc = STANDARD.encode(
        json!({"schema_version":1,"macro_version":"0.1.0","requires":[],
        "ensures":["unknown(x)"],"modifies":[]})
        .to_string(),
    );
    raw["functions"][0]["contract_docs"] = json!([format!("cpp-contracts:v1:{doc}")]);
    let unresolved = parse(&raw.to_string());
    assert!(matches!(
        unresolved.units[0].translation,
        Translation::Unsupported { .. }
    ));
    assert_eq!(
        unresolved.units[0].annotation.as_ref().unwrap().ensures,
        ["unknown(x)"]
    );
    let mut raw = fixture();
    raw["functions"][1]["source_text"] = json!("pub fn generic<T>(x: T) -> T { y }");
    let changed = parse(&raw.to_string());
    assert_ne!(
        before.units[1].source_sha256,
        changed.units[1].source_sha256
    );
    assert_ne!(
        original.fingerprint(),
        changed.inventory_artifact().unwrap().fingerprint()
    );
    let Translation::Shared { unit } = &changed.units[0].translation else {
        panic!()
    };
    assert_eq!(
        unit.lifetime_extensions["rustc_receipt_sha256"],
        changed.receipt_sha256
    );
}

#[test]
#[cfg(unix)]
fn ordinary_extraction_binds_cargo_selection_to_one_receipt() {
    let temp = tempfile::tempdir().unwrap();
    let manifest = temp.path().join("Cargo.toml");
    fs::write(
        &manifest,
        "[package]\nname = \"other\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::create_dir(temp.path().join("src")).unwrap();
    fs::write(temp.path().join("src/lib.rs"), "").unwrap();
    let pinned = PinnedDriver::locate_and_pin(&manifest, None).unwrap();
    let cfg = DriverConfig {
        manifest_path: manifest,
        packages: vec!["other".into()],
        profile: "dev".into(),
        features: vec![],
        no_default_features: false,
        toolchain: None,
        target_dir: temp.path().join("target"),
        mode: DriverMode::Build,
        target_kind: contracts_frontend_rust::RustTargetKind::Lib,
        extra_cfgs: Vec::new(),
        rustflags: Vec::new(),
    };
    let output = temp.path().join("out.json");
    let build =
        |config: &DriverConfig| build_driver_plan(config, pinned.clone(), output.clone(), NONCE);
    assert!(build(&DriverConfig {
        packages: vec!["a".into(), "b".into()],
        ..cfg.clone()
    })
    .is_err());
    assert!(build(&DriverConfig {
        packages: vec!["a,b".into()],
        ..cfg.clone()
    })
    .is_err());
    // Coverage plans cannot be executed through ordinary single-receipt execute_driver_plan.
    let cov_dir = temp.path().join("cov-out");
    let cov_plan = build_driver_plan(
        &DriverConfig {
            mode: DriverMode::Coverage,
            ..cfg.clone()
        },
        pinned.clone(),
        cov_dir,
        NONCE,
    )
    .unwrap();
    assert!(cov_plan.args.iter().any(|arg| arg == "build"));
    assert_eq!(
        cov_plan
            .env
            .get("CPP_CONTRACTS_RUST_COVERAGE")
            .map(String::as_str),
        Some("1")
    );
    assert!(execute_driver_plan(&cov_plan, "dev").is_err());
    let mut plan = build(&cfg).unwrap();
    assert_eq!(plan.env["CPP_CONTRACTS_RUST_TARGET_CRATE"], "other");
    assert!(build(&DriverConfig {
        packages: vec!["absent".into()],
        ..cfg.clone()
    })
    .is_err());
    // Substitute a fixed compiler response so its nonce matches but its crate does not.
    plan.program = "sh".into();
    plan.args.splice(
        ..0,
        [
            "-c".into(),
            r#"cp "$INPUT" "$CPP_CONTRACTS_RUST_EXTRACT_OUT""#.into(),
        ],
    );
    plan.env.insert(
        "INPUT".into(),
        concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/driver.json").into(),
    );
    assert!(execute_driver_plan(&plan, "release").is_err());
    assert!(!output.exists());
    let mut wrong = plan.clone();
    wrong.env.insert(
        "CPP_CONTRACTS_RUST_TARGET_CRATE".into(),
        "receipt_demo".into(),
    );
    assert!(execute_driver_plan(&wrong, "dev").is_err());
    assert!(!output.exists());
    assert!(execute_driver_plan(&plan, "dev")
        .unwrap_err()
        .to_string()
        .contains("driver returned receipt_demo instead of other"));

    plan.args[1] = "echo unused; echo 'build failed' >&2; exit 1".into();
    let error = execute_driver_plan(&plan, "dev").unwrap_err().to_string();
    assert!(error.contains("build failed"));
    assert!(!error.contains("unused"));
    assert!(!output.exists());
}

#[test]
#[ignore = "set RUSTC_RECEIPT_DRIVER to the pinned driver executable"]
fn real_cargo_wrapper() {
    let bin = PathBuf::from(env::var_os("RUSTC_RECEIPT_DRIVER").unwrap())
        .canonicalize()
        .unwrap();
    let pinned = PinnedDriver::locate_and_pin(&bin, None).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname=\"receipt-demo\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
    )
    .unwrap();
    let doc = fixture()["functions"][0]["contract_docs"][0]
        .as_str()
        .unwrap()
        .to_owned();
    let mut source = format!(
        "#[doc = \"{doc}\"]\n\
         pub fn identity(x: u32) -> u32 {{ x }}\n\
         pub fn generic<T>(x: T) -> T {{ x }}\n\
         pub async fn waiter() {{ std::future::pending::<()>().await }}\n\
         pub fn wrapping(x:u32) -> u32 {{ x.wrapping_add(1) }}\n\
         pub fn checked(x:u32) -> u32 {{ x+1 }}\n\
         pub fn largest() -> u128 {{ u128::MAX }}\n",
    );
    // Each caller can only use units published in the previous pass.
    let mut callee = "identity".to_string();
    for n in 1..=8 {
        source.push_str(&format!(
            "#[doc = \"{doc}\"]\npub fn caller{n}(x: u32) -> u32 {{ {callee}(x) }}\n"
        ));
        callee = format!("caller{n}");
    }
    fs::write(root.join("src/lib.rs"), source).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    let cfg = DriverConfig {
        manifest_path: root.join("Cargo.toml"),
        packages: vec!["receipt-demo".into()],
        profile: "dev".into(),
        features: vec![],
        no_default_features: false,
        toolchain: Some("nightly-2026-08-20".into()),
        target_dir: root.join("target"),
        mode: DriverMode::Build,
        target_kind: contracts_frontend_rust::RustTargetKind::Lib,
        extra_cfgs: Vec::new(),
        rustflags: Vec::new(),
    };
    for mode in [DriverMode::Build, DriverMode::Check] {
        let cfg = DriverConfig { mode, ..cfg.clone() };
        let plan = build_driver_plan(&cfg, pinned.clone(), root.join("result.json"), NONCE).unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        let item = |path: &str| {
            report
                .extraction
                .functions
                .iter()
                .find(|f| f.def_path == path)
                .unwrap()
        };
        assert_eq!(
            item("caller1").mir_safety["delegated_def_hashes"],
            serde_json::json!([item("identity").def_hash]),
        );
        check_live_receipt(&report);
    }

    use base64::{engine::general_purpose::STANDARD, Engine};
    let invariant = STANDARD
        .encode(r#"{"invariant":"self.value.as_nanos() > 0 && self.limit.as_nanos() > 0"}"#);
    // Exercise real, merged return blocks in both extraction modes.
    fs::write(
        root.join("src/lib.rs"),
        r#"
        pub struct Marker<T>(pub T);
        impl<T> Marker<T> {
            pub fn fixed(&self) -> bool { false }
            pub fn depends(&self) -> usize { std::mem::size_of::<T>() }
        }
        pub struct Count(i32);
        pub struct Record { pub count: Count }
        pub fn assign_count(record: &mut Record, input: Count) {
            record.count = input;
        }
        pub struct Pair { pub x: i32, pub y: i32 }
        pub struct Wide { pub pair: Pair }
        pub fn assign_pair(record: &mut Wide, input: Pair) {
            record.pair = input;
        }
        pub fn const_param<const B: bool>() -> bool { B }
        pub struct Stalled(pub u8);
        impl Iterator for Stalled {
            type Item = Result<u8, ()>;
            fn next(&mut self) -> Option<Self::Item> {
                if self.0 == 0 { return None; }
                if self.0 == 1 { return Some(Err(())); }
                self.0 -= 1;
                Some(Ok(self.0))
            }
        }
        pub struct Advancing(pub u8);
        impl Iterator for Advancing {
            type Item = Result<u8, ()>;
            fn next(&mut self) -> Option<Self::Item> {
                if self.0 == 0 { return Some(Ok(0)); }
                self.0 -= 1;
                Some(Err(()))
            }
        }
        pub fn grouped(x: &[u8]) -> usize { x.as_chunks::<2>().0.len() }
        pub fn reverse_groups(x: &mut [u8]) -> usize { x.as_rchunks_mut::<4>().1.len() }
        pub fn dynamic_groups<const N: usize>(x: &[u8]) -> usize { x.as_chunks::<N>().0.len() }
        #[allow(unconditional_panic)]
        pub fn zero_groups(x: &mut [u8]) -> usize { x.as_chunks_mut::<0>().0.len() }
        pub fn pairs(x: &[u8]) -> usize { x.array_windows::<2>().count() }
        pub fn unknown_width<const N: usize>(x: &[u8]) -> usize { x.array_windows::<N>().count() }
        #[allow(unconditional_panic)] // Exercise a failing instantiation alongside a valid one.
        pub fn mixed_width(x: &[u8]) -> usize {
            let _ = x.array_windows::<2>();
            x.array_windows::<0>().count()
        }
        pub fn nonzero_chunks(x: &[u8], size: std::num::NonZeroUsize) -> usize {
            x.chunks_exact(size.get()).count()
        }
        pub fn must_consume(input: &mut &[u8], error: bool) -> Result<u8, ()> {
            if error { return Err(()); }
            if !input.is_empty() { return Err(()); }
            Ok(3)
        }
        pub fn len_guard(input: &[u8]) -> Result<(), ()> {
            if input.len() != 0 { return Err(()); }
            Ok(())
        }
        pub fn bypass(input: &[u8], bypass: bool) -> Result<(), ()> {
            if bypass || input.is_empty() { return Ok(()); }
            Err(())
        }
        pub fn initialize(x: &mut Option<u8>) -> u8 { *x.get_or_insert_with(|| 3) }
        pub fn initialize_panic(x: &mut Option<u8>) -> u8 {
            *x.get_or_insert_with(|| panic!("initialization failed"))
        }
        pub fn new_map() -> std::collections::HashMap<u8,u8> { std::collections::HashMap::new() }
        pub fn new_set() -> std::collections::HashSet<u8> { std::collections::HashSet::new() }
        pub fn arbitrary_tls(key: &'static std::thread::LocalKey<u8>) -> u8 { key.with(|v| *v) }
        pub fn bad_tls_callback(key: &'static std::thread::LocalKey<u8>) -> u8 {
            key.with(|_| panic!("bad callback"))
        }
        pub fn insert_unique(x: &mut std::collections::BTreeSet<u8>) -> bool { x.insert(1) }
        pub fn keep_positive(x: &mut Vec<u8>) { x.retain(|v| *v > 0); }
        pub fn keep_panics(x: &mut Vec<u8>) { x.retain(|_| panic!("bad predicate")); }
        pub fn allocate_box(x: u8) -> Box<u8> { Box::new(x) }
        pub fn allocate_arc(x: u8) -> std::sync::Arc<u8> { std::sync::Arc::new(x) }
        pub fn bad_drain(x: &mut Vec<u8>, i: usize) { drop(x.drain(i..)); }
        pub fn bad_insert(x: &mut Vec<u8>, i: usize) { x.insert(i, 0); }
        pub fn stale_check(input: &mut &[u8]) -> Result<(), ()> {
            if !input.is_empty() { return Err(()); }
            *input = &[1];
            Ok(())
        }
        pub fn wrong_slice(input: &[u8], other: &[u8]) -> Result<(), ()> {
            if other.is_empty() { Ok(()) } else { Err(()) }
        }
        pub fn reversed_len(input: &[u8]) -> Result<(), ()> {
            if 0 <= input.len() { Ok(()) } else { Err(()) }
        }
        pub fn maybe_write(value: &mut u8, input: Result<u8, ()>) -> Result<(), ()> {
            *value = input?;
            Ok(())
        }
        pub fn checked_split(x: &[u8], n: usize) -> Option<(&[u8], &[u8])> {
            x.split_at_checked(n)
        }
        pub fn first_array(x: &[u8]) -> Option<(&[u8; 4], &[u8])> {
            x.split_first_chunk::<4>()
        }
        pub fn rotate_one(x: &mut [u8]) {
            if !x.is_empty() { x.rotate_right(1); }
        }
        pub fn rotate_two(x: &mut [u8]) {
            if !x.is_empty() { x.rotate_right(2); }
        }
        pub fn wrong_guard(x: &mut [u8], y: &[u8]) {
            if !y.is_empty() { x.rotate_right(1); }
        }
        pub fn stale_nonempty<'a>(mut x: &'a mut [u8], y: &'a mut [u8]) {
            if !x.is_empty() { x = y; x.rotate_right(1); }
        }
        pub fn rotate_zero(x: &mut [u8]) { x.rotate_right(0); }
        pub fn guarded_rotation(x: &mut [u8], n: usize) {
            if n > x.len() { return; }
            x.rotate_right(n);
        }
        pub fn unrelated_rotation(x: &mut [u8], y: &[u8], n: usize) {
            if n <= y.len() { x.rotate_right(n); }
        }
        pub fn replaced_rotation<'a>(mut x: &'a mut [u8], y: &'a mut [u8], n: usize) {
            if n <= x.len() {
                x = y;
                x.rotate_left(n);
            }
        }
        pub fn byte_split(x: &str, n: usize) -> (&str, &str) {
            if n <= x.len() { x.split_at(n) } else { (x, "") }
        }
        pub fn split_and_unwrap(x: &[u8], n: usize) -> (&[u8], &[u8]) {
            x.split_at_checked(n).unwrap()
        }
        pub fn add_durations(x: Duration, y: Duration) -> Duration { x + y }
        pub fn add_floats(x: f64, y: f64) -> f64 { x + y }
        pub fn literal_vec() -> Vec<u32> { vec![7, 11, 13] }
        use std::sync::atomic::{fence, Ordering};
        pub fn valid_fence() { fence(Ordering::SeqCst); }
        pub fn variable_fence(order: Ordering) { fence(order); }
        #[allow(invalid_atomic_ordering)]
        pub fn relaxed_fence() { fence(Ordering::Relaxed); }
        pub fn shared_arc(v: std::sync::Arc<u32>) -> u32 { std::sync::Arc::unwrap_or_clone(v) }
        pub fn commit(out: &mut Vec<u8>, x: Result<u8, ()>) -> Result<(), ()> {
            out.push(x?);
            Ok(())
        }
        pub fn rollback(out: &mut Vec<u8>, add: usize) -> Result<(), ()> {
            let old = out.len();
            out.try_reserve_exact(add).map_err(|_| ())?;
            let Some(end) = old.checked_add(add) else { return Err(()) };
            out.resize(end, 0);
            if add > 0 {
                out.truncate(old);
                return Err(());
            }
            Ok(())
        }
        pub fn boxed_bytes(v: Vec<u8>) -> Box<[u8]> { v.into_boxed_slice() }
        pub fn boxed_zst(v: Vec<()>) -> Box<[()]> { v.into_boxed_slice() }
        pub fn boxed_generic<T>(v: Vec<T>) -> Box<[T]> { v.into_boxed_slice() }
        pub fn insert_vec(v: &mut Vec<u8>, n: usize) { v.insert(n, 7); }
        pub fn packed(out: &mut Vec<u8>) -> Result<(), ()> {
            let holder = (out,);
            holder.0.push(1);
            Err(())
        }
        pub fn changed_len(out: &mut Vec<u8>) -> Result<(), ()> {
            let mut old = out.len();
            out.push(1);
            old += 1;
            out.truncate(old);
            Err(())
        }
        pub fn wrong_truncate(out: &mut Vec<u8>, n: usize) -> Result<(), ()> {
            out.push(1);
            out.truncate(n);
            Err(())
        }
        pub fn shrank(out: &mut Vec<u8>) -> Result<(), ()> {
            let old = out.len();
            out.clear();
            out.truncate(old);
            Err(())
        }
        pub fn sat_add_time(x: Duration, y: Duration) -> Duration { x.saturating_add(y) }
        pub fn sat_sub_time(x: Duration, y: Duration) -> Duration { x.saturating_sub(y) }
        pub fn from_float_time(x: f64) -> Option<Duration> { Duration::try_from_secs_f64(x).ok() }
        pub fn unchecked_time(x: u64, y: u32) -> Duration { Duration::new(x, y) }
        pub fn overflow_time(x: f64) -> Duration { Duration::from_secs_f64(x) }
        fn pair(_x: u16, _y: u16) {}
        pub fn ordered(x: u16, n: std::num::NonZeroU16) {
            let y = n.get();
            if x >= y { return; }
            pair(x, y)
        }
        fn scalar(_value: f64) {}
        pub fn finite_guard(x: f64) {
            if !x.is_finite() || x <= 0.0 { return; }
            scalar(x)
        }
        pub fn nan_guard(x: f64) {
            if x <= 0.0 { return; }
            scalar(x)
        }
        pub fn stale_guard(mut x: f64, y: f64) {
            if !x.is_finite() { return; }
            x = y;
            if x <= 0.0 { return; }
            scalar(x)
        }
        pub fn late_snapshot(out: &mut Vec<u8>) -> Result<(), ()> {
            out.push(1);
            let old = out.len();
            out.truncate(old);
            Err(())
        }
        pub fn safe_pin(x: u8) -> u8 {
            let v = std::pin::pin!(x);
            *v
        }
        pub fn unsafe_argument(x: *const u8) -> u8 {
            let v = std::pin::pin!(unsafe { *x });
            *v
        }
        pub fn local_pin(x: u8) -> u8 {
            let mut y = x;
            *unsafe { std::pin::Pin::new_unchecked(&mut y) }
        }
        pub fn dirty(out: &mut Vec<u8>, x: Result<(), ()>) -> Result<(), ()> {
            out.push(1);
            x?;
            Ok(())
        }
        pub async fn leaf() -> u32 { 42 }
        pub async fn fallible_leaf(x: Option<u32>) -> u32 { x.unwrap() }
        pub async fn repeated_tag(x: Option<Result<String, u8>>) -> Option<String> {
            let result = std::future::ready(x).await;
            Some(result?.ok()?)
        }
        pub async fn boxed_value(x: Box<u64>) -> u64 { *x }
        pub async fn raw_value(x: *const u64) -> u64 { unsafe { *x } }
        pub async fn boxed_plus(x: Box<u64>) -> u64 { *x + 1 }
        pub async fn nested(x: Option<u8>) -> u8 {
            std::future::ready(()).await;
            x.unwrap()
        }
        pub async fn async_callback(x: Option<u8>) -> u8 {
            let callback = async move || x.unwrap();
            callback().await
        }
        pub enum Disabled {}
        pub struct Wrapper(pub Disabled);
        pub async fn config(x: &Option<Wrapper>) -> u32 {
            if let Some(w) = x { match w.0 {} }
            std::future::ready(0).await
        }
        pub fn configured(x: &Option<u8>) -> u8 {
            match x { None => 0, Some(_) => panic!("active") }
        }
        fn limits(_a: u32, _b: u8, _c: i8, _d: u8) {}
        pub fn unsigned_bounds(x: usize, y: u8, z: i8) {
            limits((x % 64) as u32, y & 15, z % 4, 7 & y);
        }
        pub fn maybe_zero(x: usize, divisor: usize) -> usize {
            x % divisor
        }
        fn quotient(_q: usize) {}
        pub fn division_bounds(x: usize, d: usize) {
            if x < 40 || x > 99 || d < 2 || d > 5 { return; }
            quotient(x / d);
        }
        pub fn division_guard(x: usize) {
            if x < 4096usize / 32 { quotient(x); }
        }
        pub fn division_dynamic(x: usize, d: usize) { quotient(x / d); }
        pub fn tagged_guard(n: u8) -> Option<u8> {
            if n >= 17 { return None; }
            Some(n)
        }
        pub fn tagged_reverse(n: u8) -> Option<u8> {
            if n < 17 { None } else { Some(n) }
        }
        pub fn tagged_mixed(n: u8, skip: bool) -> Option<u8> {
            if n >= 17 || skip { None } else { Some(n) }
        }
        pub fn tagged_mutated() -> Option<u8> {
            let mut v = Some(2);
            let _ = v.take();
            v
        }
        pub fn tagged_result(n: u8) -> Result<u8, ()> {
            if n < 17 { Ok(n) } else { Err(()) }
        }
        pub mod custom {
            pub enum Option { Some, None }
            pub fn tagged_impostor() -> Option { Option::Some }
        }
        pub fn bad_window(x: &[u8]) -> usize {
            let _ = x.windows(2);
            x.windows(0).count()
        }
        pub fn good_window(x: &[u8]) -> usize { x.windows(2).count() }
        pub fn scale(delay: std::time::Duration, factor: f64) -> std::time::Duration {
            delay.mul_f64(factor)
        }
        use std::time::Duration;
        #[doc = "cpp-contracts-invariant:v1:INVARIANT"]
        pub struct Timer { value: Duration, limit: Duration, other: Duration }
        impl Timer {
            pub fn grow_valid(&mut self) {
                self.value = std::cmp::min(self.limit, self.value.saturating_mul(2));
            }
            pub fn grow_one(&mut self) {
                self.value = std::cmp::min(self.limit, self.value.saturating_mul(1));
            }
            pub fn grow_zero(&mut self) {
                self.value = std::cmp::min(self.limit, self.value.saturating_mul(0));
            }
            pub fn grow_unrelated(&mut self) {
                self.value = std::cmp::min(self.limit, self.other.saturating_mul(2));
            }
            pub fn grow_other_cap(&mut self) {
                self.value = std::cmp::min(self.other, self.value.saturating_mul(2));
            }
            pub fn grow_overwritten(&mut self) {
                self.value = std::cmp::min(self.limit, self.value.saturating_mul(2));
                self.value = self.other;
            }
            pub fn grow_bypassed(&mut self, skip: bool) {
                if skip { return; }
                self.value = std::cmp::min(self.limit, self.value.saturating_mul(2));
            }
        }
        pub struct Counter { value: Duration, limit: Duration }
        impl Counter {
            pub fn grow_unbounded(&mut self) {
                self.value = std::cmp::min(self.limit, self.value.saturating_mul(2));
            }
        }
    "#
        .replace("INVARIANT", &invariant),
    )
    .unwrap();
    use std::io::Write;
    let bounded = base64::Engine::encode(
        &base64::engine::general_purpose::STANDARD,
        r#"{"invariant":"self.value < 12"}"#,
    );
    let nested = r#"
        #[doc = "cpp-contracts-invariant:v1:BOUNDED"]
        pub struct Bounded { value: u8 }
        pub struct Unbounded { pub value: u8 }
        impl Bounded {
            pub fn copy_receiver(&self) -> Self { Self { value: self.value } }
            pub fn copy_unrelated(other: &Unbounded) -> Self { Self { value: other.value } }
            pub fn good_source() -> Self { Self { value: 11 } }
            pub fn bad_source() -> Self { Self { value: 12 } }
            pub fn forward_good() -> Self { Self::good_source() }
            pub fn forward_bad() -> Self { Self::bad_source() }
            pub fn overwrite_good() -> Self {
                let mut x = Self::good_source();
                x.value = 13;
                x
            }
            pub fn valid_some(value: u8) -> Option<Self> {
                if value >= 12 { return None; }
                Some(Self { value })
            }
            pub fn invalid_some(value: u8) -> Option<Self> {
                Some(Self { value })
            }
            pub fn invalid_ok() -> Result<Self, ()> { Ok(Self { value: 20 }) }
            pub fn invalid_box() -> Box<Self> { Box::new(Self { value: 15 }) }
        }
    "#
    .replace("BOUNDED", &bounded);
    fs::OpenOptions::new()
        .append(true)
        .open(root.join("src/lib.rs"))
        .unwrap()
        .write_all(nested.as_bytes())
        .unwrap();
    for mode in [DriverMode::Build, DriverMode::Check] {
        let cfg = DriverConfig {
            mode,
            ..cfg.clone()
        };
        let plan =
            build_driver_plan(&cfg, pinned.clone(), root.join("result.json"), NONCE).unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        let assignment = |name: &str| {
            report
                .extraction
                .functions
                .iter()
                .find(|f| f.def_path.ends_with(name))
                .unwrap()
        };
        let narrow = assignment("assign_count");
        assert_eq!(narrow.extraction_status, "extracted", "{narrow:?}");
        assert!(narrow.body.to_string().contains("p1_0"), "{}", narrow.body);
        assert_eq!(assignment("assign_pair").extraction_status, "unsupported");
        for (part, expected) in [
            ("::fixed", "extracted"),
            ("::depends", "unsupported"),
            ("const_param", "unsupported"),
        ] {
            let f = report
                .extraction
                .functions
                .iter()
                .find(|f| f.def_path.ends_with(part))
                .unwrap();
            assert!(f.is_generic);
            assert_eq!(f.extraction_status, expected, "{f:?}");
            if expected == "extracted" {
                assert_eq!(f.body["statements"][0]["value"]["value"], false);
            }
        }
        let safety = |part: &str| {
            &report
                .extraction
                .functions
                .iter()
                .find(|f| f.def_path.contains(part))
                .unwrap_or_else(|| panic!("no extracted function matching {part}"))
                .mir_safety
        };
        assert!(safety("add_durations")["known_panicking_sysroot_callees"]
            .to_string()
            .contains("Add::add"));
        assert_eq!(
            safety("add_floats")["known_panicking_sysroot_callees"],
            json!([])
        );
        for name in ["valid_fence", "shared_arc"] {
            let facts = safety(name);
            assert_eq!(
                facts["known_panicking_sysroot_callees"],
                json!([]),
                "{name}: {facts}"
            );
            assert_ne!(facts["callees"], json!([]));
        }
        assert!(safety("insert_vec")["known_panicking_sysroot_callees"]
            .to_string()
            .contains("insert"));
        for name in ["boxed_bytes", "boxed_zst", "boxed_generic"] {
            let facts = safety(name);
            assert_eq!(
                facts["known_panicking_sysroot_callees"],
                json!([]),
                "{name}: {facts}"
            );
            assert_ne!(facts["callees"], json!([]));
        }
        for name in ["variable_fence", "relaxed_fence"] {
            let facts = safety(name);
            assert!(
                facts["known_panicking_sysroot_callees"]
                    .to_string()
                    .contains("fence"),
                "{name}: {facts}"
            );
        }
        for name in ["sat_add_time", "sat_sub_time", "from_float_time"] {
            let facts = safety(name);
            assert_eq!(
                facts["known_panicking_sysroot_callees"],
                json!([]),
                "{name}: {facts}"
            );
        }
        for name in ["unchecked_time", "overflow_time"] {
            let facts = safety(name);
            assert_ne!(
                facts["known_panicking_sysroot_callees"],
                json!([]),
                "{name}: {facts}"
            );
        }
        for (name, valid) in [
            ("copy_receiver", true),
            ("copy_unrelated", false),
            ("forward_good", true),
            ("forward_bad", false),
            ("overwrite_good", false),
            ("valid_some", true),
            ("invalid_some", false),
            ("invalid_ok", false),
            ("invalid_box", false),
        ] {
            let violations = &safety(&format!("::{name}"))["invariant_exit_violations"];
            assert_eq!(
                violations.as_array().unwrap().is_empty(),
                valid,
                "{name}: {violations}"
            );
        }
        for (name, low, high) in [
            ("division_bounds", "8", "49"),
            ("division_guard", "0", "127"),
        ] {
            let facts = safety(name);
            assert_eq!(
                facts["call_sites"][0]["args"][0]["interval"],
                json!([low, high]),
                "{facts}"
            );
        }
        assert!(safety("division_dynamic")["asserts"]
            .to_string()
            .contains("DivisionByZero"));
        let ordered = &safety("ordered")["call_sites"];
        assert_eq!(ordered[0]["arg_rels"], json!([[0, 1, 1]]), "{ordered}");
        for (name, positive) in [
            ("finite_guard", true),
            ("nan_guard", false),
            ("stale_guard", false),
        ] {
            let calls = &safety(name)["call_sites"];
            assert_eq!(
                calls[0]["args"][0]["domain_facts"]
                    .to_string()
                    .contains("float_pos"),
                positive,
                "{name}: {calls}"
            );
        }
        assert_eq!(
            safety("Stalled")["iterator_progress"]["stalls_on_err"],
            true
        );
        let init = safety("initialize");
        assert_eq!(init["known_panicking_sysroot_callees"], json!([]), "{init}");
        assert!(init["callees"].to_string().contains("get_or_insert_with"));
        assert!(!init["verified_sysroot_callees"]
            .to_string()
            .contains("get_or_insert_with"));
        // The pinned tree insertion path also has a separate ordinary
        // panic in a descendant. It must survive precondition handling.
        assert!(safety("insert_unique")["known_panicking_sysroot_callees"]
            .to_string()
            .contains("insert"));
        for name in ["allocate_box", "allocate_arc"] {
            let facts = safety(name);
            assert_eq!(
                facts["known_panicking_sysroot_callees"],
                json!([]),
                "{facts}"
            );
            assert!(
                !facts["verified_sysroot_callees"]
                    .to_string()
                    .contains("::new"),
                "{facts}"
            );
        }
        assert!(safety("bad_drain")["known_panicking_sysroot_callees"]
            .to_string()
            .contains("drain"));
        let keep = safety("keep_positive");
        assert_eq!(keep["known_panicking_sysroot_callees"], json!([]), "{keep}");
        assert!(keep["callees"].to_string().contains("retain"), "{keep}");
        assert!(!keep["verified_sysroot_callees"]
            .to_string()
            .contains("retain"));
        for (name, key) in [("keep_panics", "closures"), ("nested", "coroutine_bodies")] {
            let mut extraction = serde_json::to_value(&report.extraction).unwrap();
            let owner = extraction["functions"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|f| f["def_path"] == name)
                .unwrap();
            let child = &owner["mir_safety"][key][0];
            assert_eq!(child["parent_hash"], owner["def_hash"]);
            assert_ne!(child["def_hash"], owner["def_hash"]);
            assert!(child["source"]["begin"]["file"].is_string());
            let duplicate = child.clone();
            owner["mir_safety"][key][0]["parent_hash"] = duplicate["def_hash"].clone();
            let rejected = |raw: &Value| {
                let error = parse_driver_output(&raw.to_string(), &report.extraction.nonce, "dev")
                    .unwrap_err();
                assert!(
                    error.to_string().contains("invalid nested MIR identity"),
                    "{error}"
                );
            };
            rejected(&extraction);
            let mut repeated = serde_json::to_value(&report.extraction).unwrap();
            let function = repeated["functions"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|f| f["def_path"] == name)
                .unwrap();
            function["mir_safety"][key]
                .as_array_mut()
                .unwrap()
                .push(duplicate);
            rejected(&repeated);
        }
        assert!(safety("keep_panics")["closures"]
            .to_string()
            .contains("panic_fmt"));
        assert!(safety("bad_insert")["known_panicking_sysroot_callees"]
            .to_string()
            .contains("insert"));
        let bad = safety("initialize_panic");
        assert!(bad["closures"].to_string().contains("panic_fmt"), "{bad}");
        let growth = safety("grow_valid");
        assert_eq!(
            growth["known_panicking_sysroot_callees"],
            json!([]),
            "{growth}"
        );
        for (name, expected) in [
            ("grow_valid", Some("limit")),
            ("grow_other_cap", Some("other")),
            ("grow_one", None),
            ("grow_zero", None),
            ("grow_unrelated", None),
            ("grow_overwritten", None),
            ("grow_bypassed", None),
            ("grow_unbounded", None),
        ] {
            let facts = &safety(name)["functional_facts"]["state_delta"];
            assert_eq!(
                facts["backoff_strictly_grows"]["value"].as_str(),
                expected,
                "{name}: {}",
                safety(name)
            );
        }
        for (name, valid) in [
            ("grow_valid", true),
            ("grow_zero", false),
            ("grow_other_cap", false),
        ] {
            let violations = &safety(name)["invariant_exit_violations"];
            assert_eq!(
                violations.as_array().unwrap().is_empty(),
                valid,
                "{name}: {violations}"
            );
        }
        assert_eq!(
            safety("Advancing")["iterator_progress"]["stalls_on_err"],
            false
        );
        for name in ["leaf", "repeated_tag"] {
            let facts = &safety(name)["coroutine_bodies"][0]["mir_safety"];
            assert_eq!(
                facts["non_exhaustive_unreachables"],
                json!([]),
                "{name}: {facts}"
            );
        }
        let fallible = &safety("fallible_leaf")["coroutine_bodies"][0]["mir_safety"];
        assert!(
            fallible["callees"].to_string().contains("unwrap"),
            "{fallible}"
        );
        let config = &safety("config")["coroutine_bodies"][0]["mir_safety"];
        assert_eq!(config["non_exhaustive_unreachables"], json!([]), "{config}");
        assert!(safety("configured")["callees"]
            .to_string()
            .contains("panic"));
        let bounds = &safety("unsigned_bounds")["call_sites"][0]["args"];
        assert_eq!(bounds[0]["interval"], json!(["0", "63"]), "{bounds}");
        assert_eq!(bounds[1]["interval"], json!(["0", "15"]));
        assert_eq!(bounds[2]["interval"], json!(["-128", "127"]));
        assert_eq!(bounds[3]["interval"], json!(["0", "7"]));
        assert!(safety("maybe_zero")["asserts"]
            .to_string()
            .contains("RemainderByZero"));
        for (name, below, other) in [
            ("tagged_guard", "OptionSome", "OptionNone"),
            ("tagged_reverse", "OptionNone", "OptionSome"),
            ("tagged_result", "ResultOk", "ResultErr"),
        ] {
            let facts = &safety(name)["functional_facts"];
            assert!(facts["tagged_ctor"].is_null(), "{name}: {facts}");
            assert_eq!(
                facts["guarded_ctor"],
                serde_json::json!({
                    "argument": "n", "bound": 17, "below": below, "otherwise": other
                }),
                "{name}: {facts}"
            );
        }
        for name in ["tagged_mixed", "tagged_mutated", "tagged_impostor"] {
            let facts = &safety(name)["functional_facts"];
            assert!(
                facts["tagged_ctor"].is_null() && facts["guarded_ctor"].is_null(),
                "{name}: {facts}"
            );
        }
        assert_eq!(
            safety("maybe_write")["iterator_progress"]["any_err_preserves_receiver"],
            true
        );
        for (name, expected) in [
            ("commit", true),
            ("dirty", false),
            ("rollback", true),
            ("packed", false),
            ("changed_len", false),
            ("shrank", false),
            ("wrong_truncate", false),
            ("late_snapshot", false),
        ] {
            let facts = &safety(name)["functional_facts"]["state_delta"];
            assert_eq!(facts["err_rolls_back_mut_buffers"]["out"], expected, "{facts}");
        }
        for (name, expected) in [
            ("must_consume", true),
            ("len_guard", true),
            ("bypass", false),
            ("stale_check", false),
            ("wrong_slice", false),
            ("reversed_len", false),
        ] {
            let facts = &safety(name)["functional_facts"]["state_delta"];
            assert_eq!(
                facts["ok_checks_input_exhausted"]["input"], expected,
                "{name}: {facts}"
            );
        }
        for (name, method) in [
            ("grouped", "as_chunks"),
            ("reverse_groups", "as_rchunks_mut"),
            ("pairs", "array_windows"),
            ("nonzero_chunks", "chunks_exact"),
        ] {
            let facts = safety(name);
            assert!(
                facts["verified_sysroot_callees"]
                    .to_string()
                    .contains(method),
                "{facts}"
            );
        }
        for name in ["dynamic_groups", "zero_groups"] {
            let facts = safety(name);
            assert!(
                facts["known_panicking_sysroot_callees"]
                    .to_string()
                    .contains("as_chunks"),
                "{name}: {facts}"
            );
        }
        for name in ["unknown_width", "mixed_width"] {
            let facts = safety(name);
            assert!(
                facts["known_panicking_sysroot_callees"]
                    .to_string()
                    .contains("array_windows"),
                "{facts}"
            );
            assert!(
                !facts["verified_sysroot_callees"]
                    .to_string()
                    .contains("array_windows"),
                "{facts}"
            );
        }
        for name in ["new_map", "new_set"] {
            let facts = safety(name);
            assert_eq!(
                facts["known_panicking_sysroot_callees"],
                json!([]),
                "{name}: {facts}"
            );
            assert!(facts["callees"].to_string().contains("::new"), "{facts}");
            assert!(!facts["verified_sysroot_callees"]
                .to_string()
                .contains("::new"));
        }
        assert!(safety("arbitrary_tls")["known_panicking_sysroot_callees"]
            .to_string()
            .contains("::with"));
        assert!(safety("bad_tls_callback")["closures"]
            .to_string()
            .contains("panic_fmt"));
        let rotated = safety("guarded_rotation");
        assert!(
            rotated["verified_sysroot_callees"]
                .to_string()
                .contains("rotate_right"),
            "{rotated}"
        );
        for name in ["rotate_one", "rotate_zero"] {
            let facts = safety(name);
            assert!(
                facts["verified_sysroot_callees"]
                    .to_string()
                    .contains("rotate_right"),
                "{name}: {facts}"
            );
        }
        for name in [
            "unrelated_rotation",
            "replaced_rotation",
            "rotate_two",
            "wrong_guard",
            "stale_nonempty",
        ] {
            let facts = safety(name);
            assert!(
                facts["known_panicking_sysroot_callees"]
                    .to_string()
                    .contains("rotate_"),
                "{name}: {facts}"
            );
        }
        let callback =
            &safety("async_callback")["coroutine_bodies"][0]["mir_safety"]["closures"][0];
        let bodies = callback["mir_safety"]["coroutine_bodies"]
            .as_array()
            .unwrap();
        assert_eq!(bodies.len(), 2);
        for body in bodies {
            assert_eq!(
                body["mir_safety"]["non_exhaustive_unreachables"],
                json!([]),
                "{body}"
            );
            assert!(
                body["mir_safety"]["callees"].to_string().contains("unwrap"),
                "{body}"
            );
        }
        let child = &safety("nested")["coroutine_bodies"][0]["mir_safety"];
        assert!(child["callees"].to_string().contains("unwrap"), "{child}");
        let boxed = &safety("boxed_value")["coroutine_bodies"][0]["mir_safety"];
        assert_eq!(boxed["asserts"], json!([]), "{boxed}");
        assert!(
            boxed["discharged_asserts"].as_u64().unwrap() >= 1,
            "{boxed}"
        );
        let raw = &safety("raw_value")["coroutine_bodies"][0]["mir_safety"];
        assert!(
            raw["asserts"].to_string().contains("PointerDereference"),
            "{raw}"
        );
        let plus = &safety("boxed_plus")["coroutine_bodies"][0]["mir_safety"];
        assert!(plus["asserts"].to_string().contains("Overflow"), "{plus}");
        for (name, method) in [
            ("checked_split", "split_at_checked"),
            ("first_array", "split_first_chunk"),
            ("literal_vec", "box_assume_init_into_vec_unsafe"),
        ] {
            let facts = safety(name);
            assert!(facts["callees"].to_string().contains(method), "{facts}");
            for key in [
                "known_panicking_sysroot_callees",
                "verified_sysroot_callees",
            ] {
                assert!(!facts[key].to_string().contains(method), "{facts}");
            }
        }
        assert!(
            safety("split_and_unwrap")["known_panicking_sysroot_callees"]
                .to_string()
                .contains("unwrap")
        );
        assert!(!safety("byte_split")["verified_sysroot_callees"]
            .to_string()
            .contains("split_at"));
        assert!(safety("byte_split")["callees"]
            .to_string()
            .contains("split_at"));
        assert!(safety("good_window")["verified_sysroot_callees"]
            .to_string()
            .contains("windows"));
        assert!(!safety("bad_window")["verified_sysroot_callees"]
            .to_string()
            .contains("windows"));
        let pin = safety("safe_pin");
        assert_eq!(pin["has_unsafe_syntax"], true);
        assert_eq!(pin["has_unsafe_block"], false, "{pin}");
        assert_eq!(pin["delegated_pin_calls"].as_array().unwrap().len(), 1);
        assert!(pin["callees"]
            .to_string()
            .contains("pin_new_unchecked_in_helper"));
        assert!(!pin["verified_sysroot_callees"]
            .to_string()
            .contains("pin_new_unchecked_in_helper"));
        for name in ["unsafe_argument", "local_pin"] {
            assert_eq!(safety(name)["has_unsafe_block"], true);
            assert_eq!(safety(name)["delegated_pin_calls"], json!([]));
        }
        assert!(safety("scale")["known_panicking_sysroot_callees"]
            .to_string()
            .contains("mul_f64"));
        assert!(
            safety("bad_window")["known_panicking_sysroot_callees"]
                .to_string()
                .contains("windows"),
            "{}",
            safety("bad_window")
        );
    }
    let bound = base64::Engine::encode(
        &base64::engine::general_purpose::STANDARD,
        r#"{"invariant":"self.id < 16 && self.period.as_nanos() > 0 && self.factor.is_finite()"}"#,
    );
    fs::write(root.join("src/lib.rs"), r#"
        use std::time::Duration;
        #[derive(Clone)]
        #[doc = "cpp-contracts-invariant:v1:BOUND"]
        pub struct Settings { id: u8, period: Duration, factor: f64, other: u8 }
        fn change(value: &mut u8) { *value = 99; }
        fn reset(value: &mut Duration) { *value = Duration::ZERO; }
        fn overwrite(value: &mut Settings) { value.id = 99; }
        impl Settings {
            pub fn change_sibling(&mut self) { change(&mut self.other); }
            pub fn change_id(&mut self) { change(&mut self.id); }
            pub fn change_period(&mut self) { reset(&mut self.period); }
            pub fn change_whole(&mut self) { overwrite(self); }
            pub fn change_either(&mut self, b: bool) {
                change(if b { &mut self.other } else { &mut self.id });
            }
            pub fn nested_copy(&self) -> Self {
                Self { id: self.id.clone(), period: self.period.clone(), factor: self.factor.clone(), other: 0 }
            }
            pub fn wrong_copy(&self) -> Self {
                Self { id: self.other.clone(), period: self.period.clone(), factor: self.factor.clone(), other: 0 }
            }
            pub fn merged_copy(&self, condition: bool) -> Self {
                let src = if condition { &self.id } else { &self.other };
                Self { id: src.clone(), period: self.period.clone(), factor: self.factor.clone(), other: 0 }
            }
        }
    "#.replace("BOUND", &bound)).unwrap();
    for mode in [DriverMode::Build, DriverMode::Check] {
        let cfg = DriverConfig {
            mode,
            ..cfg.clone()
        };
        let plan =
            build_driver_plan(&cfg, pinned.clone(), root.join("result.json"), NONCE).unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        for (name, expected) in [
            ("::clone", true),
            ("::change_sibling", true),
            ("::change_id", false),
            ("::change_period", false),
            ("::change_whole", false),
            ("::change_either", false),
            ("::nested_copy", true),
            ("::wrong_copy", false),
            ("::merged_copy", false),
        ] {
            let function = report
                .extraction
                .functions
                .iter()
                .find(|f| f.def_path.ends_with(name))
                .unwrap();
            let violations = &function.mir_safety["invariant_exit_violations"];
            assert_eq!(
                violations.as_array().unwrap().is_empty(),
                expected,
                "{name}: {violations}"
            );
        }
    }
    joint_compiler_items(root, &bin);
}

fn check_live_receipt(report: &RustExtractionReport) {
    assert_eq!(report.units.len(), 14);
    for row in &report.units {
        let f = &report.extraction.functions[row.function_index];
        match (f.def_path.as_str(), &row.translation) {
            ("identity", Translation::Shared { unit }) => {
                assert_eq!(unit.contract.annotation_status, AnnotationStatus::Ready)
            }
            ("wrapping", Translation::Shared { unit }) => {
                assert!(matches!(&unit.body, Some(SharedExpr::Binary { .. })))
            }
            ("largest", Translation::Shared { unit }) => assert!(
                matches!(&unit.body,Some(SharedExpr::Literal{value,..}) if value.as_number().and_then(|n|n.as_u128())==Some(u128::MAX))
            ),
            ("checked", Translation::Shared { unit }) => {
                assert!(matches!(&unit.body, Some(SharedExpr::Guard { .. })))
            }
            ("generic", Translation::Unsupported { .. }) => (),
            ("caller8", Translation::Unsupported { reason }) => {
                assert_eq!(
                    reason,
                    "control flow, dependencies or state need separate verification"
                )
            }
            (
                "caller1" | "caller2" | "caller3" | "caller4" | "caller5" | "caller6" | "caller7",
                Translation::Shared { unit },
            ) => {
                assert!(
                    matches!(&unit.body, Some(SharedExpr::Parameter { name, .. }) if name == "x")
                );
                unit.validate().unwrap();
            }
            ("waiter", Translation::Unsupported { .. }) => assert!(!f.coroutines.is_empty()),
            (path, other) => panic!("unexpected {path}: {other:?}"),
        }
    }
}

fn joint_compiler_items(root: &std::path::Path, bin: &std::path::Path) {
    let out = root.join("observations");
    fs::create_dir(&out).unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"
        pub enum State { Ready, Pair(u32, u32) }
        pub trait Request { const CODE: u32; fn read(&self) -> u32; }
        macro_rules! count { () => { 2 }; }
        const _: u32 = count!();
        pub const N: u32 = 1 + 2;
        pub static TABLE: [u32; 2] = [N, N];
        pub fn get() -> u32 { N }
    "#,
    )
    .unwrap();
    assert!(Command::new("cargo")
        .args(["+nightly-2026-08-20", "check", "--lib", "--offline"])
        .current_dir(root)
        .env("CARGO_TARGET_DIR", root.join("joint-target"))
        .env("RUSTC_WRAPPER", bin)
        .env("CPP_CONTRACTS_RUST_EXTRACT_OUT", &out)
        .env("CPP_CONTRACTS_RUST_EXTRACT_NONCE", NONCE)
        .env("CPP_CONTRACTS_RUST_LIBRARY_UNITS", "1")
        .status()
        .unwrap()
        .success());
    let path = fs::read_dir(&out).unwrap().next().unwrap().unwrap().path();
    let raw = fs::read_to_string(path).unwrap();
    let report = parse(&raw);
    assert_eq!(report.proof_status, ProofStatus::Unproved);
    let items = &report.extraction.compiler_items;
    for kind in [
        "constructor",
        "unit-constructor",
        "trait-method",
        "trait-constant",
        "macro-rules",
        "constant",
        "immutable-static",
        "literal",
    ] {
        assert!(
            items.iter().any(|x| x.observation == kind && x.observed()),
            "{kind}: {items:?}"
        );
    }
    let find = |name| {
        items
            .iter()
            .find(|x| x.observation == name)
            .unwrap()
            .clone()
    };
    let mut decl = find("trait-method");
    decl.details["owner"]["id"] = json!(find("constant").def_hash);
    assert!(!decl.observed());
    let mut rule = find("macro-rules");
    rule.details["visibility"] = json!("Direct");
    assert!(!rule.observed());
    let mut ctor = find("constructor");
    ctor.details["transfer"]["body"]["moves"] = json!([2, 1]);
    assert!(!ctor.observed());
    let mut ctor = find("constructor");
    ctor.details["transfer"]["body"]["aggregate"]["index"] = json!(0);
    assert!(!ctor.observed());
    let mut ctor = find("constructor");
    ctor.details["transfer"]["id"] = json!(find("constant").def_hash);
    assert!(!ctor.observed());
    let mut constant = find("constant");
    constant.details["evaluated"] = json!(false);
    assert!(!constant.observed());
    let mut receipt: Value = serde_json::from_str(&raw).unwrap();
    receipt["compiler_items"][0]["def_hash"] = receipt["functions"][0]["def_hash"].clone();
    assert!(parse_driver_output(&receipt.to_string(), NONCE, "dev").is_err());
}
