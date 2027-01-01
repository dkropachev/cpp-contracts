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
        engine.boundary_registry_sha256().unwrap(),
    )
    .unwrap();
    for (i, (from, to, blocked)) in [
        ("s=tail;", "s=tail;", &[][..]),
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
        let actual = run(Some(&cache));
        assert_eq!(actual.target_count, 4);
        for v in &actual.verdicts {
            let name = v.qualified_name.strip_prefix("descent::").unwrap();
            let proved = !blocked.contains(&name);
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
    }
}
