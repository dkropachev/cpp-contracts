//! Exercise live Rust proof receipts with the pinned compiler and both kernels.
use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig, DriverMode,
    PinnedDriver, RustTargetKind, PINNED_NIGHTLY,
};
use contracts_schema::ProofStatus;
use contracts_verify::{
    rust_mir::source::verify_rust_extraction_report_with_cache, VerificationEngine,
};
use std::{fs, path::Path, process::Command};

fn test_crate(root: &Path, source: &str) -> DriverConfig {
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
name = "nested-test"
version = "0.1.0"
edition = "2021"
[features]
extra = []
[dependencies]
cpp-contracts-macros = {{ path = {:?} }}
"#,
            macros
        ),
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), source).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    DriverConfig {
        manifest_path: root.join("Cargo.toml"),
        packages: vec!["nested-test".into()],
        profile: "dev".into(),
        features: vec![],
        no_default_features: false,
        toolchain: Some(PINNED_NIGHTLY.into()),
        target_dir: root.join("target"),
        mode: DriverMode::Build,
        target_kind: RustTargetKind::Lib,
        extra_cfgs: Vec::new(),
        rustflags: Vec::new(),
    }
}

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn success_postcondition_does_not_hide_an_error_path_overflow() {
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let pinned = PinnedDriver::locate_and_pin(Path::new(&bin), None).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cfg = test_crate(
        root,
        r#"
use cpp_contracts_macros::contract;
#[contract(ensures(result.is_ok() ==> input.is_empty()))]
pub fn finish(input: &mut &[u8], value: Option<u8>, capacity: usize) -> Result<u8, usize> {
    let value = value.ok_or_else(|| 0usize)?;
    if !input.is_empty() {
        return Err(capacity - input.len());
    }
    Ok(value)
}
#[contract(ensures(result.is_ok() ==> input.is_empty()))]
pub fn plain(input: &mut &[u8], capacity: usize) -> Result<(), usize> {
    if !input.is_empty() { return Err(capacity - input.len()); }
    Ok(())
}
#[contract(ensures(result.is_ok() ==> input.is_empty()))]
pub fn checked(input: &mut &[u8]) -> Result<(), usize> {
    if !input.is_empty() { return Err(input.len()); }
    Ok(())
}
#[contract(ensures(result.is_some()))]
pub fn overflow(n: usize) -> Option<usize> {
    Some(n + 1)
}
#[contract(ensures(result.is_some()))]
pub fn wrapped(n: usize) -> Option<usize> {
    Some(n)
}
#[contract(ensures(result.is_some() == (n < 17)))]
pub fn guarded(n: usize) -> Option<usize> {
    if n < 17 { Some(n) } else { None }
}
#[contract(ensures(true))]
pub async fn delayed(f: impl std::future::Future<Output = usize>) -> usize { f.await }
pub struct Toggle { pub enabled: bool, pub pinned: bool }
impl Toggle {
    #[contract(modifies(self), ensures(self.enabled == enabled && self.pinned == old(self.pinned)))]
    pub fn set(&mut self, enabled: bool) {
        self.enabled = enabled;
    }
}
pub struct Config { pub flag: bool, pub name: String }
pub struct Borrowed<'a> { owner: &'a mut Config, pub flag: bool }
impl Config {
    #[contract(ensures(result.flag == flag))]
    pub fn borrow(&mut self, flag: bool) -> Borrowed<'_> {
        Borrowed { owner: self, flag }
    }
    #[contract(ensures(result.flag == flag))]
    pub fn stale(mut self, flag: bool) -> Self {
        self.flag = flag;
        self.flag = !flag;
        self
    }
    #[contract(ensures(result == self && result.flag == flag))]
    pub fn update(mut self, flag: bool) -> Self {
        self.flag = flag;
        self
    }
}
"#,
    );
    let plan = build_driver_plan(
        &cfg,
        pinned,
        root.join("result.json"),
        generate_random_nonce().unwrap(),
    )
    .unwrap();
    let report = execute_driver_plan(&plan, "dev").unwrap();
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let cache = contracts_verify::rust_mir::cache::RustMirProofCache::open(
        root.join("cache"),
        contracts_schema::sha256_file(Path::new(&bin)).unwrap(),
        &engine,
    )
    .unwrap();
    for storage in [None, Some(&cache), Some(&cache)] {
        let receipt =
            verify_rust_extraction_report_with_cache(&report, &engine, "rust-dev", None, storage)
                .unwrap();
        assert_eq!(receipt.target_count, 11);
        assert_eq!(
            receipt.violated_count,
            4,
            "{:?}",
            receipt
                .verdicts
                .iter()
                .map(|v| (&v.qualified_name, &v.diagnostic))
                .collect::<Vec<_>>()
        );
        for verdict in &receipt.verdicts {
            if verdict.qualified_name == "nested_test::Toggle::set" {
                assert_eq!(verdict.proof_status, ProofStatus::Proved, "{verdict:?}");
                assert_eq!(
                    verdict.theorem_names,
                    [
                        "obligations.source_contract",
                        contracts_verify::rust_mir::progress::CFG_RETURNS,
                    ]
                );
                assert_eq!(verdict.progress.outcome, ProofStatus::Proved);
                assert!(verdict.progress.premises.is_empty());
                assert!(!verdict.progress.discharged_by_safety);
                continue;
            }
            if verdict.qualified_name == "nested_test::delayed" {
                assert_eq!(verdict.progress.outcome, ProofStatus::Conditional);
                assert!(!verdict.progress.discharged_by_safety);
                assert!(verdict.conjunct_receipts.iter().any(|r| {
                    r.dual_kernel.shown_theorems
                        == [
                            "obligations.progress_leads_ok",
                            "obligations.omission_refutes_progress",
                            "obligations.missing_poll_refutes_progress",
                        ]
                }));
                continue;
            }
            if verdict.qualified_name == "nested_test::Config::stale" {
                assert_eq!(verdict.proof_status, ProofStatus::Violated);
                assert!(verdict
                    .diagnostic
                    .as_deref()
                    .unwrap()
                    .contains("no MIR transfer"));
                continue;
            }
            if verdict.qualified_name == "nested_test::Config::update" {
                assert_eq!(
                    verdict
                        .antt_receipt
                        .as_ref()
                        .unwrap()
                        .dual_kernel
                        .shown_theorems,
                    [
                        "obligations.mir_field_transfer_0",
                        "obligations.mir_field_transfer_1"
                    ]
                );
            }
            let expected = match verdict.qualified_name.as_str() {
                "nested_test::checked" => Some("stateful_delta_ok_exhausted_ok"),
                "nested_test::wrapped" => Some("tagged_ctor_ok"),
                "nested_test::guarded" => Some("guarded_tag"),
                "nested_test::Config::borrow" | "nested_test::Config::update" => {
                    Some("mir_field_transfer_0")
                }
                _ => None,
            };
            if let Some(primary) = expected {
                assert!(
                    matches!(
                        verdict.proof_status,
                        ProofStatus::Proved | ProofStatus::Conditional
                    ),
                    "{verdict:?}"
                );
                let mut expected = vec![primary, "exits_panic_free_ok"];
                if verdict.progress.outcome == ProofStatus::Proved {
                    expected.push(contracts_verify::rust_mir::progress::CFG_RETURNS);
                }
                assert_eq!(verdict.conjunct_receipts.len() + 1, expected.len());
                let checks = verdict
                    .antt_receipt
                    .iter()
                    .chain(&verdict.conjunct_receipts);
                for (theorem, check) in expected.into_iter().zip(checks) {
                    check.verify_integrity().unwrap();
                    assert!(check.dual_kernel.terminal_passed);
                    assert!(check
                        .dual_kernel
                        .shown_theorems
                        .iter()
                        .any(|n| n.ends_with(theorem)));
                    assert!(
                        verdict.theorem_names.iter().any(|n| n.ends_with(theorem)),
                        "{verdict:?}"
                    );
                }
                let mut corrupted = verdict.clone();
                corrupted.conjunct_receipts[0].receipt_sha256.clear();
                assert!(contracts_verify::validate_target_verdict(&corrupted).is_err());
                continue;
            }
            assert_eq!(verdict.proof_status, ProofStatus::Violated, "{verdict:?}");
            assert!(
                verdict.diagnostic.as_deref().unwrap().contains("Overflow"),
                "{verdict:?}"
            );
        }
    }
}

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn scalar_observations_track_the_body_across_fresh_build_directories() {
    use contracts_verify::rust_mir::source::LibraryReplay;
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let pinned = PinnedDriver::locate_and_pin(Path::new(&bin), None).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("build.rs"), "fn main() {}").unwrap();
    let source = r#"
pub const BUILD_PATH: &str = env!("OUT_DIR");
#[cpp_contracts_macros::contract(ensures(result == (a && b)))]
pub fn both(a: bool, b: bool) -> bool { a && b }
"#;
    let mut cfg = test_crate(root, source);
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let mut observe = |run: &str| {
        cfg.target_dir = root.join(run);
        let plan = build_driver_plan(
            &cfg,
            pinned.clone(),
            root.join(format!("{run}.json")),
            generate_random_nonce().unwrap(),
        )
        .unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        let provider = report.extraction.functions[0].mir_safety["provider_hash"].clone();
        let proof = LibraryReplay::run(&[report], &engine, "rust-dev").unwrap();
        assert_eq!(proof.receipt().proved_count, 1);
        assert_eq!(proof.scalar_units().len(), 1);
        let unit = proof.scalar_units().values().next().unwrap();
        (provider, unit.fingerprint.clone())
    };
    let (before, original) = observe("first");
    let (after, repeat) = observe("second");
    assert_ne!(before, after);
    assert_eq!(original, repeat);
    fs::write(
        root.join("src/lib.rs"),
        source.replace("{ a && b }", "{ b && a }"),
    )
    .unwrap();
    assert_ne!(original, observe("edited").1);
}

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn fresh_scalar_extractions_reuse_only_unchanged_proofs() {
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let pinned = PinnedDriver::locate_and_pin(Path::new(&bin), None).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let source = r#"
use cpp_contracts_macros::contract;
#[contract(ensures(result == flag))]
pub fn identity(flag: bool) -> bool { flag }
"#;
    let mut cfg = test_crate(root, source);
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let cache = contracts_verify::rust_mir::cache::RustMirProofCache::open(
        root.join("cache"),
        contracts_schema::sha256_file(Path::new(&bin)).unwrap(),
        &engine,
    )
    .unwrap();
    let mut extract = |run: &str| {
        cfg.target_dir = root.join(run);
        cfg.features = if run == "feature" {
            vec!["extra".into()]
        } else {
            vec![]
        };
        let plan = build_driver_plan(
            &cfg,
            pinned.clone(),
            root.join(format!("{run}.json")),
            generate_random_nonce().unwrap(),
        )
        .unwrap();
        execute_driver_plan(&plan, "dev").unwrap()
    };
    let verify = |report: &contracts_frontend_rust::RustExtractionReport| {
        cache.reset_stats();
        verify_rust_extraction_report_with_cache(report, &engine, "rust-dev", None, Some(&cache))
            .unwrap()
    };
    let first = extract("first");
    let cold = verify(&first);
    assert_eq!(cold.proved_count, 1);
    assert_eq!(cache.stats(0).cache_misses, 1);

    let mut repeat = extract("repeat");
    assert_ne!(first.receipt_sha256, repeat.receipt_sha256);
    let warm = verify(&repeat);
    assert_eq!(cold.receipt_sha256, warm.receipt_sha256);
    assert_eq!(cache.stats(0).cache_hits, 1);

    let feature = extract("feature");
    assert!(feature.extraction.features.iter().any(|f| f == "extra"));
    assert_eq!(verify(&feature).proved_count, 1);
    assert_eq!(cache.stats(0).cache_misses, 1);

    repeat.receipt_sha256 = first.receipt_sha256;
    assert!(cache.compute_key(&repeat.units[0], &repeat).is_err());

    let file = root.join("src/lib.rs");
    for (run, changed) in [
        ("body", source.replace("{ flag }", "{ !flag }")),
        (
            "contract",
            source.replace("result == flag", "result != flag"),
        ),
    ] {
        fs::write(&file, changed).unwrap();
        let receipt = verify(&extract(run));
        assert_eq!(cache.stats(0).cache_misses, 1);
        assert_eq!(receipt.violated_count, 1);
    }

    // Only the callee changes. The caller's source is identical, but its
    // freshly lowered expression must reflect the new callee body.
    let calls = r#"
use cpp_contracts_macros::contract;
#[contract(ensures(result == flag))]
pub fn identity(flag: bool) -> bool { helper(flag) }
#[contract(ensures(true))]
fn helper(flag: bool) -> bool { flag }
"#;
    fs::write(&file, calls).unwrap();
    let before = extract("before");
    let verified = verify(&before);
    assert_eq!(verified.proved_count, 2);
    for v in &verified.verdicts {
        use contracts_verify::VerificationDomain;
        let expected = if v.qualified_name == "nested_test::helper" {
            VerificationDomain::Exits
        } else {
            VerificationDomain::Scalar
        };
        assert_eq!(v.domain, expected);
    }
    assert!(verified.verdicts.iter().all(|v| {
        v.progress.outcome == ProofStatus::Proved
            && v.theorem_names
                .iter()
                .any(|n| n == contracts_verify::rust_mir::progress::CFG_RETURNS)
    }));
    fs::write(&file, calls.replace("{ flag }", "{ !flag }")).unwrap();
    let after = extract("after");
    let changed = verify(&after);
    assert_eq!(cache.stats(0).cache_misses, 2);
    assert_eq!(changed.violated_count, 1);
    assert!(changed.verdicts.iter().any(|v| {
        v.qualified_name == "nested_test::identity" && v.proof_status == ProofStatus::Violated
    }));

    // Re-seal the old proof under the new key for the same rustc target.
    // The caller's theorem names and source text are still exactly the same.
    let caller = |report: &contracts_frontend_rust::RustExtractionReport| {
        let def = report
            .units
            .iter()
            .find(|def| {
                report.extraction.functions[def.function_index].qualified_name
                    == "nested_test::identity"
            })
            .unwrap();
        (def.id.clone(), cache.compute_key(def, report).unwrap())
    };
    let (original_id, original_key) = caller(&before);
    let (live_id, live_key) = caller(&after);
    assert_eq!(original_id, live_id);
    assert_ne!(original_key, live_key);
    let stale = cache.lookup(&original_key).unwrap().unwrap();
    cache.store(&live_key, &stale).unwrap();
    let error =
        verify_rust_extraction_report_with_cache(&after, &engine, "rust-dev", None, Some(&cache))
            .unwrap_err()
            .to_string();
    assert!(
        error.contains("stale Scalar proof") && error.contains(&live_id),
        "{error}"
    );

    // Each edit gets its own independent compiler extraction and uncached
    // verification. The transitive edit changes only the leaf body.
    let chain = r#"
use cpp_contracts_macros::contract;
#[contract(ensures(result == flag))]
pub fn untouched(flag: bool) -> bool { flag }
#[contract(ensures(result == flag))]
pub fn outer(flag: bool) -> bool { middle(flag) }
#[contract(ensures(true))]
fn middle(flag: bool) -> bool { leaf(flag) }
#[contract(ensures(true))]
fn leaf(flag: bool) -> bool { flag }
"#;
    fs::write(&file, chain).unwrap();
    let initial = extract("initial");
    assert_eq!(verify(&initial).proved_count, 4);
    for (edit, expected, hits) in [
        ("warm", chain.to_owned(), 4),
        (
            "caller",
            chain.replace("{ middle(flag) }", "{ !middle(flag)}"),
            3,
        ),
        (
            "transitive",
            chain.replace(
                "fn leaf(flag: bool) -> bool { flag }",
                "fn leaf(flag: bool) -> bool { !flag }",
            ),
            1,
        ),
        (
            "contract-only",
            chain.replace(
                "#[contract(ensures(true))]\nfn leaf",
                "#[contract(ensures(result != flag))]\nfn leaf",
            ),
            1,
        ),
    ] {
        fs::write(&file, expected).unwrap();
        let replay = extract(&format!("{edit}-replay"));
        let incremental = verify(&replay);
        assert_eq!(cache.stats(0).cache_hits, hits, "{edit}");
        assert_eq!(cache.stats(0).total_targets, 4);
        let fresh = extract(&format!("{edit}-clean"));
        assert_ne!(fresh.receipt_sha256, replay.receipt_sha256);
        let clean =
            verify_rust_extraction_report_with_cache(&fresh, &engine, "rust-dev", None, None)
                .unwrap();
        assert_eq!(incremental, clean, "{edit}");
        if edit != "warm" {
            let name = if edit == "contract-only" {
                "nested_test::leaf"
            } else {
                "nested_test::outer"
            };
            assert!(
                clean.verdicts.iter().any(|v| {
                    v.qualified_name == name && v.proof_status == ProofStatus::Violated
                }),
                "{edit}"
            );
        }
    }

    let def = initial
        .units
        .iter()
        .find(|d| {
            initial.extraction.functions[d.function_index].qualified_name
                == "nested_test::untouched"
        })
        .unwrap();
    let key = cache.compute_key(def, &initial).unwrap();
    let other_toolchain = contracts_verify::RustMirProofCache::open(
        root.join("cache"),
        contracts_schema::sha256_file(&AnTTToolchain::discover().unwrap().antt_bin).unwrap(),
        &engine,
    )
    .unwrap();
    assert_ne!(key, other_toolchain.compute_key(def, &initial).unwrap());
    let changed_policy =
        VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()))
            .with_deny_anti_masking(true);
    let error = verify_rust_extraction_report_with_cache(
        &initial,
        &changed_policy,
        "rust-dev",
        None,
        Some(&cache),
    )
    .unwrap_err()
    .to_string();
    assert!(error.contains("different verification policy"), "{error}");
    let path = key
        .strip_prefix(contracts_verify::rust_mir::RUST_MIR_CACHE_KEY_PREFIX)
        .unwrap();
    let entry = cache
        .store_dir()
        .join(&path[..2])
        .join(format!("{path}.json"));
    // A valid receipt for another target, even when resealed with this
    // record's key, must not be rebound to a different function.
    let wrong = initial.units.iter().find(|d| d.id != def.id).unwrap();
    let wrong_key = cache.compute_key(wrong, &initial).unwrap();
    cache
        .store(&key, &cache.lookup(&wrong_key).unwrap().unwrap())
        .unwrap();
    for message in [
        "cached verdict does not identify",
        "corrupt Rust MIR cache entry",
    ] {
        let error = verify_rust_extraction_report_with_cache(
            &initial,
            &engine,
            "rust-dev",
            None,
            Some(&cache),
        )
        .unwrap_err()
        .to_string();
        assert!(
            error.contains(message) && error.contains(&def.id),
            "{error}"
        );
        fs::write(&entry, "{").unwrap();
    }
}

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn stale_stateful_proof_or_downgrade_cannot_be_resealed_under_a_new_key() {
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let pinned = PinnedDriver::locate_and_pin(Path::new(&bin), None).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let source = r#"
use cpp_contracts_macros::contract;
pub struct Toggle { pub enabled: bool, pub pinned: bool }
impl Toggle {
    #[contract(modifies(self), ensures(self.enabled == enabled && self.pinned == old(self.pinned)))]
    pub fn set(&mut self, enabled: bool) { self.enabled = enabled; }
}
"#;
    let mut cfg = test_crate(root, source);
    let engine = VerificationEngine::new(AnTTRunner::discover().unwrap());
    let cache = contracts_verify::RustMirProofCache::open(
        root.join("cache"),
        pinned.sha256.clone(),
        &engine,
    )
    .unwrap();
    let mut capture = |label: &str, code: &str| {
        fs::write(root.join("src/lib.rs"), code).unwrap();
        cfg.target_dir = root.join(label);
        let plan = build_driver_plan(
            &cfg,
            pinned.clone(),
            root.join(format!("{label}.json")),
            generate_random_nonce().unwrap(),
        )
        .unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        let key = cache.compute_key(&report.units[0], &report).unwrap();
        verify_rust_extraction_report_with_cache(&report, &engine, "dev", None, Some(&cache))
            .unwrap();
        let verdict = cache.lookup(&key).unwrap().unwrap();
        (report, key, verdict)
    };
    let (good, good_key, proved) = capture("good", source);
    let (bad, bad_key, failed) = capture(
        "bad",
        &source.replace("self.enabled = enabled", "self.enabled = self.pinned"),
    );
    assert_eq!(proved.target_id, failed.target_id);
    assert!(proved.proof_status.is_discharged());
    assert!(!failed.proof_status.is_discharged());
    assert_ne!(good_key, bad_key);
    for (report, key, stale) in [(&bad, &bad_key, &proved), (&good, &good_key, &failed)] {
        cache.store(key, stale).unwrap();
        let error =
            verify_rust_extraction_report_with_cache(report, &engine, "dev", None, Some(&cache))
                .unwrap_err();
        assert!(error.to_string().contains(&stale.target_id), "{error}");
    }
}
