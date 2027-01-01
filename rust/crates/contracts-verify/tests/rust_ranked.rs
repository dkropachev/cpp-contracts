//! Compile actual programs. Changing an edge must invalidate the whole
//! affected derivation, even when a recursive caller's own MIR is unchanged.
use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig, DriverMode,
    PinnedDriver, RustTargetKind, PINNED_NIGHTLY,
};
use contracts_schema::ProofStatus;
use contracts_verify::{
    rust_mir::{
        cache::RustMirProofCache, progress::CFG_RETURNS,
        source::verify_rust_extraction_report_with_cache,
    },
    VerificationEngine,
};
use std::{fs, path::Path, process::Command};

const SOURCE: &str = r#"
use cpp_contracts_macros::contract;
#[contract(ensures(true))]
pub fn walk(mut s:&[u8]) -> &[u8] { while let [_,tail @ ..] = s {s=tail;} s }
#[contract(ensures(true), decreases(outer))]
pub fn nested(mut outer: u32, width: u32) -> u32 {
    while outer > 0 {
        let mut inner = width;
        while inner > 0 {inner -= 1;}
        outer -= 1;
    }
    outer
}
#[contract(ensures(true))]
pub fn even(n:u32)->bool { if n == 0 {true} else { odd(n-1) } }
#[contract(ensures(true))]
pub fn odd(n:u32)->bool { if n == 0 {false} else { even(n-1) } }
#[contract(requires(x > 0), ensures(true))]
pub fn positive(x: u32) -> u32 { x }
#[contract(ensures(true))]
pub fn bad_call() -> u32 { positive(0) }
#[contract(ensures(true))]
pub fn continual() -> ! { loop {} }
#[contract(exits(unwind), decreases(n))]
pub fn changing(mut n:u8) -> u8 { while n > 0 { n -= 1; } n }
#[contract(exits(unwind))]
pub async fn scheduled() -> u8 { std::future::ready(7).await }
#[contract(ensures(true), decreases(n),
    progress(assumes(runnable_eventually_polled,wake_eventually_delivered),eventually(Polled)))]
pub async fn two_goals(n: u8, f: impl std::future::Future<Output=u8>) -> u8 { if n == 0 { return n; } f.await }
"#;

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn rank_must_decrease_on_each_live_edge() {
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
name = "descent"
version = "0.1.0"
edition = "2021"
[dependencies]
cpp-contracts-macros = {{ path = {macros:?} }}
"#
        ),
    )
    .unwrap();
    let file = root.join("src/lib.rs");
    fs::write(&file, SOURCE).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let cache = RustMirProofCache::open(
        root.join("cache"),
        contracts_schema::sha256_file(Path::new(&bin)).unwrap(),
        &engine,
    )
    .unwrap();
    let mut initial = None;
    let mut walk_key = None;
    for (i, (from, to, blocked)) in [
        ("s=tail;", "s=tail;", &[][..]),
        ("ready(7)", "ready(8)", &[]),
        ("decreases(outer)", "decreases(width)", &["nested"]),
        ("s=tail;", "let _ = tail; continue;", &["walk"]),
        ("inner -= 1;", "inner = inner.wrapping_add(1);", &["nested"]),
        (
            "outer -= 1;",
            "if width == 0 { continue; } outer -= 1;",
            &["nested"],
        ),
        ("even(n-1)", "even(n)", &["even", "odd"]),
    ]
    .into_iter()
    .enumerate()
    {
        fs::write(&file, SOURCE.replace(from, to)).unwrap();
        let cfg = DriverConfig {
            manifest_path: root.join("Cargo.toml"),
            packages: vec!["descent".into()],
            profile: "dev".into(),
            features: vec![],
            no_default_features: false,
            toolchain: Some(PINNED_NIGHTLY.into()),
            target_dir: root.join(format!("target{i}")),
            mode: DriverMode::Build,
            target_kind: RustTargetKind::Lib,
            extra_cfgs: vec![],
            rustflags: vec![],
        };
        let plan = build_driver_plan(
            &cfg,
            pinned.clone(),
            root.join(format!("result{i}.json")),
            generate_random_nonce().unwrap(),
        )
        .unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        let run = |cache| {
            verify_rust_extraction_report_with_cache(&report, &engine, "rust-dev", None, cache)
                .unwrap()
        };
        if i <= 1 {
            let walk = report
                .units
                .iter()
                .find(|u| {
                    report.extraction.functions[u.function_index].qualified_name == "descent::walk"
                })
                .unwrap();
            let key = cache.compute_key(walk, &report).unwrap();
            if i == 0 {
                walk_key = Some(key);
            } else {
                // The loop body is unchanged, but the provider named in its
                // ranked induction project changed with the sibling's source.
                assert_ne!(walk_key.as_ref(), Some(&key));
                assert!(cache.lookup(&key).unwrap().is_none());
            }
        }
        let actual = run(Some(&cache));
        assert_eq!(actual.target_count, 10);
        for v in &actual.verdicts {
            let name = v.qualified_name.strip_prefix("descent::").unwrap();
            if name == "bad_call" {
                assert_eq!(v.proof_status, ProofStatus::Violated, "{v:?}");
                assert_eq!(v.progress.outcome, ProofStatus::Unproved);
                assert!(v.conjunct_receipts.is_empty());
                let filtered = verify_rust_extraction_report_with_cache(
                    &report,
                    &engine,
                    "rust-dev",
                    Some(&v.target_id),
                    Some(&cache),
                )
                .unwrap();
                assert_eq!(filtered.verdicts.len(), 1);
                assert_eq!(filtered.verdicts[0].progress.outcome, ProofStatus::Unproved);
                assert_eq!(filtered.verdicts[0].proof_status, ProofStatus::Violated);
                continue;
            }
            if matches!(name, "changing" | "scheduled" | "two_goals") {
                assert!(v.proof_status.is_discharged(), "{v:?}");
                assert_eq!(v.progress.outcome, ProofStatus::Unproved, "{v:?}");
                continue;
            }
            if name == "continual" {
                assert_eq!(v.progress.outcome, ProofStatus::Unproved);
                assert!(
                    v.diagnostic
                        .as_deref()
                        .unwrap()
                        .contains("declared non-returning loop"),
                    "{v:?}"
                );
                continue;
            }
            let proved = !blocked.contains(&name);
            if !proved {
                let reason = v.diagnostic.as_deref().unwrap_or_default();
                assert!(
                    reason.contains("backedges")
                        || reason.contains("local call")
                        || reason.contains("natural predecessor"),
                    "{reason}"
                );
            }
            assert_eq!(
                v.progress.outcome == ProofStatus::Proved,
                proved,
                "case {i} {name} {:?} {:?} {:?}",
                v.proof_status,
                v.diagnostic,
                report
                    .extraction
                    .functions
                    .iter()
                    .map(|f| (
                        &f.qualified_name,
                        &f.mir_safety["loop_progress"],
                        &f.mir_safety["asserts"]
                    ))
                    .collect::<Vec<_>>()
            );
            assert_eq!(
                v.conjunct_receipts
                    .iter()
                    .any(|r| r.dual_kernel.shown_theorems == [CFG_RETURNS]
                        && r.dual_kernel.terminal_passed
                        && !r.allow_axioms_used
                        && !r.allow_holes_used),
                proved
            );
        }
        assert_eq!(run(None).receipt_sha256, actual.receipt_sha256);
        assert_eq!(run(Some(&cache)).receipt_sha256, actual.receipt_sha256);
        let unit = report
            .units
            .iter()
            .find(|u| {
                report.extraction.functions[u.function_index].qualified_name == "descent::even"
            })
            .unwrap();
        let key = cache.compute_key(unit, &report).unwrap();
        let original = cache.lookup(&key).unwrap().unwrap();
        if i == 0 {
            initial = Some(original.clone());
            let mut omitted = original.clone();
            omitted
                .conjunct_receipts
                .retain(|r| r.dual_kernel.shown_theorems != [CFG_RETURNS]);
            omitted.theorem_names.retain(|n| n != CFG_RETURNS);
            cache.store(&key, &omitted).unwrap();
        } else if blocked.contains(&"even") {
            // A real, sealed proof of the original caller no longer covers
            // the changed recursive callee, even under a fresh cache key.
            let mut substituted = initial.clone().unwrap();
            substituted.target_id = unit.id.clone();
            cache.store(&key, &substituted).unwrap();
        } else {
            continue;
        }
        let error = verify_rust_extraction_report_with_cache(
            &report,
            &engine,
            "rust-dev",
            Some(&unit.id),
            Some(&cache),
        )
        .unwrap_err();
        assert!(error.to_string().contains("progress"), "{error}");
        cache.store(&key, &original).unwrap();
    }
}
