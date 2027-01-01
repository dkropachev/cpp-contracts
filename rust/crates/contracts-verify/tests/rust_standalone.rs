//! Exercise live nested proof accounting with the pinned compiler and both kernels.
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

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn success_postcondition_does_not_hide_an_error_path_overflow() {
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let pinned = PinnedDriver::locate_and_pin(Path::new(&bin), None).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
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
[dependencies]
cpp-contracts-macros = {{ path = {:?} }}
"#,
            macros
        ),
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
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
    )
    .unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    let cfg = DriverConfig {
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
    };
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
        engine.boundary_registry_sha256().unwrap(),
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
                assert_eq!(verdict.theorem_names, [
                    "obligations.source_contract",
                    contracts_verify::rust_mir::progress::CFG_RETURNS,
                ]);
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
