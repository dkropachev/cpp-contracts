//! Production compiler extraction and independent kernel checks on a nested
//! await. Source edits are compiled afresh, including stale-cache controls.
use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig, DriverMode,
    PinnedDriver, RustTargetKind, PINNED_NIGHTLY,
};
use contracts_schema::ProofStatus;
use contracts_verify::{
    rust_mir::{
        cache::RustMirProofCache, progress::response,
        source::verify_rust_extraction_report_with_cache,
    },
    VerificationEngine,
};
use std::{fs, path::Path, process::Command};

const SOURCE: &str = r#"
use cpp_contracts_macros::contract;
use std::task::Poll;
struct Guard<'a>(&'a mut bool);
impl Drop for Guard<'_> { #[contract(ensures(true))] fn drop(&mut self){ *self.0=true; } }
#[contract(ensures(true),progress(assumes(runnable_eventually_polled, wake_eventually_delivered, external_call_eventually_completes), eventually(CompletedOrCancelled)))]
pub async fn run(released: &mut bool) {
    let _guard = Guard(released);
    async {
        let mut a = true;
        let mut b = true;
        std::future::poll_fn(move |cx| {
            if a { a = false; cx.waker().wake_by_ref(); return Poll::Pending; }
            if b { b = false; cx.waker().wake_by_ref(); return Poll::Pending; }
            Poll::Ready(())
        }).await
    }.await;
}
"#;

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn nested_response_requires_wake_and_cleanup() {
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
name = "cooperate"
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
    fs::create_dir(root.join("tests")).unwrap();
    fs::write(root.join("tests/observations.rs"), OBSERVATIONS).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["test", "--offline", "--locked", "--test", "observations"])
        .status()
        .unwrap()
        .success());
    check_scorecard(root, &bin);
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let cache = RustMirProofCache::open(
        root.join("cache"),
        contracts_schema::sha256_file(Path::new(&bin)).unwrap(),
        &engine,
    )
    .unwrap();

    let mut initial = None;
    for (i, (from, to, reason)) in [
        ("", "", ""),
        ("", "", ""),
        ("a = false; cx.waker().wake_by_ref();", "a = false;", "wake"),
        ("*self.0=true;", "*self.0=false;", "unreleased"),
        (
            "}.await;",
            "}.await; std::mem::forget(_guard);",
            "cancellation",
        ),
        ("a = false;", "a = true;", "cyclic"),
        (
            "CompletedOrCancelled",
            "RespondedOrClosed",
            "no source-linked transition",
        ),
        (
            "    let _guard",
            "    std::future::pending::<()>().await; let _guard",
            "unsupported or incomplete",
        ),
        (
            "runnable_eventually_polled, ",
            "",
            "missing runnable_eventually_polled",
        ),
        (
            ", external_call_eventually_completes",
            "",
            "missing external_call_eventually_completes",
        ),
        (
            "wake_eventually_delivered, ",
            "",
            "missing wake_eventually_delivered",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        fs::write(&file, SOURCE.replace(from, to)).unwrap();
        let cargo = if i == 1 { "release" } else { "dev" };
        let profile = format!("rust-{cargo}");
        let mut cfg = DriverConfig {
            manifest_path: root.join("Cargo.toml"),
            packages: vec!["cooperate".into()],
            profile: cargo.into(),
            features: vec![],
            no_default_features: false,
            toolchain: Some(PINNED_NIGHTLY.into()),
            target_dir: root.join(format!("target{i}")),
            mode: DriverMode::Build,
            target_kind: RustTargetKind::Lib,
            extra_cfgs: vec![],
            rustflags: vec![],
        };
        let build = |cfg: &DriverConfig, round: &str| {
            let plan = build_driver_plan(
                cfg,
                pinned.clone(),
                root.join(format!("result{i}-{round}.json")),
                generate_random_nonce().unwrap(),
            )
            .unwrap();
            execute_driver_plan(&plan, cargo).unwrap()
        };
        let report = build(&cfg, "first");
        let run = |extraction, cache| {
            verify_rust_extraction_report_with_cache(extraction, &engine, &profile, None, cache)
                .unwrap()
        };
        let actual = run(&report, Some(&cache));

        let v = actual
            .verdicts
            .iter()
            .find(|v| v.qualified_name == "cooperate::run")
            .unwrap();
        eprintln!(
            "{} {} {:?} {:?}",
            v.target_id, v.proof_status, v.progress, v.diagnostic
        );
        assert_eq!(actual.target_count, 2);
        if to.contains("std::mem::forget") {
            assert_eq!(v.proof_status, ProofStatus::Violated);
        } else {
            assert!(v.proof_status.is_discharged());
        }
        if reason.is_empty() {
            assert_eq!(v.progress.outcome, ProofStatus::Conditional);
            let proof = v
                .conjunct_receipts
                .iter()
                .find(|r| r.dual_kernel.shown_theorems == response::theorems(&v.target_id))
                .unwrap();
            proof.verify_integrity().unwrap();
            assert!(
                proof.dual_kernel.terminal_passed
                    && !proof.allow_holes_used
                    && !proof.allow_axioms_used
            );
            assert!(proof
                .oantt_digests
                .values()
                .all(|o| o.axioms_count == 0 && o.holes_count == 0));
            assert_eq!(v.progress.premises, response::PREMISES);
            assert!(!v.progress.discharged_by_safety);
        } else {
            assert_eq!(v.progress.outcome, ProofStatus::Unproved);
            assert!(v.diagnostic.as_ref().unwrap().contains(reason));
        }
        // Replay from a separate Cargo tree. A cache entry alone is never
        // the source of a frame, child, destructor or wake edge.
        cfg.target_dir = root.join(format!("replay{i}"));
        let replay = build(&cfg, "again");
        assert_eq!(run(&replay, None), actual);
        assert_eq!(run(&replay, Some(&cache)), actual);
        eprintln!(
            "case {i}, equal clean/cached receipt {}",
            actual.receipt_sha256
        );
        let unit = report.units.iter().find(|u| u.id == v.target_id).unwrap();
        let key = cache.compute_key(unit, &report).unwrap();
        let fresh = cache.lookup(&key).unwrap().unwrap();
        if reason.is_empty() {
            if i == 0 {
                initial = Some(fresh.clone());
            }
            let mut omitted = fresh.clone();
            let names = response::theorems(&unit.id);
            omitted
                .conjunct_receipts
                .retain(|r| r.dual_kernel.shown_theorems != names);
            omitted.theorem_names.retain(|t| !names.contains(t));
            cache.store(&key, &omitted).unwrap();
        } else {
            let mut previous = initial.clone().unwrap();
            previous.target_id = unit.id.clone();
            cache.store(&key, &previous).unwrap();
        }
        let failure = verify_rust_extraction_report_with_cache(
            &report,
            &engine,
            &profile,
            Some(&unit.id),
            Some(&cache),
        )
        .unwrap_err();
        eprintln!("case {i} stale receipt rejected for {}: {failure}", unit.id);
        cache.store(&key, &fresh).unwrap();
    }
}

const OBSERVATIONS: &str = r#"
use std::future::Future;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize,Ordering::SeqCst};
use std::task::{Context, Wake, Waker};

#[derive(Default)]
struct Signal(AtomicUsize);
impl Wake for Signal {
    fn wake(self:Arc<Self>) {self.0.fetch_add(1,SeqCst);}
}

#[test]
fn every_poll_and_cancellation() {
    for count in 0..=3 {
        let signalled=Arc::new(Signal::default());
        let waker=Waker::from(Arc::clone(&signalled));
        let mut cx=Context::from_waker(&waker);
        let mut released=false;
        let mut f=Box::pin(cooperate::run(&mut released));
        waker.wake_by_ref(); // Notification before the first poll.
        for index in 0..count {
            let reply=f.as_mut().poll(&mut cx);
            assert_eq!(reply.is_ready(),index==2);
            assert_eq!(signalled.0.load(SeqCst),1+(index+1).min(2));
        }
        drop(f);
        assert_eq!(released,count!=0);
    }
}
"#;

fn check_scorecard(root: &Path, driver: &str) {
    use contracts_gate::build_scorecard_from_reports;
    use contracts_verify::VerificationReceipt;
    let result = Command::new(env!("CARGO_BIN_EXE_contracts"))
        .current_dir(root)
        .args([
            "--root",
            ".",
            "--container",
            "never",
            "--output",
            "report.json",
            "verify",
            "--profile",
            "rust-dev",
            "--manifest-path",
            "Cargo.toml",
            "--driver-bin",
            driver,
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        matches!(result.status.code(), Some(0 | 1)),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let mut report: VerificationReceipt =
        serde_json::from_slice(&fs::read(root.join("report.json")).unwrap()).unwrap();
    let score = |r: &VerificationReceipt| {
        build_scorecard_from_reports(
            &serde_json::to_value(r).unwrap(),
            None,
            None,
            None,
            None,
            None,
        )
    };
    let card = score(&report).unwrap();
    let profile = &card.rust_profiles["rust-dev"];
    assert_eq!(profile.target_count, 2);
    assert_eq!(profile.counts.progress.conditional, 1);
    assert_eq!(profile.counts.specification_adequacy.outstanding, 2);
    assert_eq!(card.progress.tier2_protocols, 1);
    assert_eq!(card.progress.tier2_omission_lassos, 3);
    assert_eq!(
        card.progress.tier2_antt_theorems,
        response::theorems("").len()
    );
    // Reseal the report with a different declared claim. A completion
    // certificate cannot be repurposed as a wake-only theorem.
    let goal = report.rust_builds[0]
        .annotations
        .iter_mut()
        .filter_map(Option::as_mut)
        .find_map(|a| a.progress.as_mut())
        .unwrap();
    goal.eventually = "Polled".into();
    report.receipt_sha256 = report.compute_sha256().unwrap();
    assert!(score(&report).is_err());
}
