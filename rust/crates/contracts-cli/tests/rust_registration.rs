#[path = "rust_registration/resolution.rs"]
mod resolution;
use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig, DriverMode,
    PinnedDriver, RustTargetKind, PINNED_NIGHTLY,
};
use contracts_schema::ProofStatus;
use contracts_verify::{
    rust_mir::{cache::RustMirProofCache, source::verify_rust_extraction_report_with_cache},
    VerificationEngine,
};
use std::{fs, path::Path, process::Command};

const SOURCE: &str = r#"
use cpp_contracts_macros::contract;
use std::{sync::{Mutex,MutexGuard},task::{Poll,Waker,Context}};
enum Phase { Empty, Queued(Option<Waker>), Complete }
pub struct Cell<'a> { phase: &'a Mutex<Phase> }
#[contract(ensures(true))]
fn enter(m: &Mutex<Phase>) -> MutexGuard<'_, Phase> {
    m.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}
impl Cell<'_> {
    #[contract(ensures(true),progress(assumes(runnable_eventually_polled, wake_eventually_delivered, peer_eventually_responds_or_closes), eventually(RespondedOrClosed)))]
    pub fn step(&self, cx: &mut Context<'_>) -> Poll<u16> {
        let candidate = cx.waker().clone();
        let mut token = enter(self.phase);
        if let Phase::Queued(slot) = &mut *token {
            let prior = slot.replace(candidate);
            drop(token);
            drop(prior);
            return Poll::Pending;
        }
        Poll::Ready(7)
    }
}
"#;

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn check_pending_transfers() {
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
name = "mailbox"
version = "0.1.0"
edition = "2021"
[dependencies]
cpp-contracts-macros = {{ path = {macros:?} }}
"#
        ),
    )
    .unwrap();
    let file = root.join("src/lib.rs");
    fs::write(&file, resolution::source()).unwrap();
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

    resolution::check(root, &pinned, &engine, &cache);
    fs::write(&file, resolution::source()).unwrap();
    check_reports(root, &bin);
    let mut initial = None;
    for (i, (from, to)) in [
        ("", ""),
        ("", ""),
        (
            "drop(token);\n            drop(prior);",
            "drop(prior); drop(token);",
        ),
        (
            "let prior = slot.replace(candidate);",
            "let prior = Some(candidate);",
        ),
        (
            "let candidate = cx.waker().clone();\n        let mut token = enter(self.phase);",
            "let mut token = enter(self.phase); let candidate = cx.waker().clone();",
        ),
        ("drop(token);", "std::hint::black_box(1); drop(token);"),
        ("Poll::Ready(7)", "Poll::Pending"),
        ("cx.waker().clone()", "Waker::noop().clone()"),
        ("drop(prior);", "drop(prior.as_ref());"),
        ("drop(token);", "drop(&mut token);"),
    ]
    .into_iter()
    .enumerate()
    {
        assert!(SOURCE.contains(from));
        fs::write(&file, SOURCE.replace(from, to)).unwrap();
        let cargo = if i == 1 { "release" } else { "dev" };
        let profile = format!("rust-{cargo}");
        let mut cfg = DriverConfig {
            manifest_path: root.join("Cargo.toml"),
            packages: vec!["mailbox".into()],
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
            .find(|v| v.qualified_name.ends_with("::step"))
            .unwrap();
        eprintln!(
            "{} {} {:?} {:?}",
            v.target_id, v.proof_status, v.progress, v.diagnostic
        );
        assert_eq!(v.progress.outcome, ProofStatus::Unproved);
        assert!(!v.progress.discharged_by_safety);
        let registered = |s: &str| s.starts_with("obligations.pending_registration_");
        let proof = v
            .conjunct_receipts
            .iter()
            .find(|r| r.dual_kernel.shown_theorems.iter().any(|n| registered(n)));
        assert_eq!(proof.is_some(), i < 2);
        if let Some(proof) = proof {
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
        }
        cfg.target_dir = root.join(format!("replay{i}"));
        let replay = build(&cfg, "again");
        assert_eq!(run(&replay, None), actual);
        assert_eq!(run(&replay, Some(&cache)), actual);
        eprintln!(
            "case {i}, equal clean/cached receipt {}",
            actual.receipt_sha256
        );
        let unit = report.units.iter().find(|u| u.id == v.target_id).unwrap();
        if i == 0 {
            check_transfers(&report.extraction.functions[unit.function_index], &unit.id);
        }
        let key = cache.compute_key(unit, &report).unwrap();
        let fresh = cache.lookup(&key).unwrap().unwrap();
        if i < 2 {
            if i == 0 {
                initial = Some(fresh.clone());
            }
            let mut omitted = fresh.clone();
            omitted
                .conjunct_receipts
                .retain(|r| !r.dual_kernel.shown_theorems.iter().any(|n| registered(n)));
            omitted.theorem_names.retain(|t| !registered(t));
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

// Check both report consumers against actual CLI inventories. Losing the
// compiler trace must not turn an unfamiliar theorem into safety credit.
fn check_reports(root: &Path, driver: &str) {
    use contracts_gate::{build_scorecard_from_reports, scorecard::rust::feature_coverage};
    use contracts_verify::VerificationReceipt;
    let score = |report: &VerificationReceipt| {
        build_scorecard_from_reports(
            &serde_json::to_value(report).unwrap(),
            None,
            None,
            None,
            None,
            None,
        )
    };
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
name="mailbox"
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
[profiles.rust-dev]
cargo_profile="dev"
[features]
packages=["mailbox"]
target_kinds=["lib"]
"#,
    )
    .unwrap();
    let replay = |receipt: &VerificationReceipt| {
        fs::write(
            root.join("report.json"),
            serde_json::to_vec(receipt).unwrap(),
        )
        .unwrap();
        Command::new(env!("CARGO_BIN_EXE_contracts"))
            .current_dir(root)
            .env("CPP_CONTRACTS_DRIVER_BIN", driver)
            .args([
                "--root",
                ".",
                "--container",
                "never",
                "--format",
                "json",
                "scorecard",
                "--rust-target-dir",
                "cli-target",
                "--verify",
                "report.json",
            ])
            .output()
            .unwrap()
    };
    for features in [false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_contracts"));
        command.current_dir(root).args([
            "--root",
            ".",
            "--container",
            "never",
            "verify",
            "--profile",
            "rust-dev",
            "--manifest-path",
            "Cargo.toml",
            "--driver-bin",
            driver,
            "--cargo-check",
            "--target-dir",
            "cli-target",
            "--json",
        ]);
        if features {
            command.args(["--feature-plan", "--shard", "1/1"]);
        } else {
            command.args(["--all-targets", "--check-error-sources"]);
        }
        let out = command.output().unwrap();
        assert!(
            matches!(out.status.code(), Some(0 | 1)),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let report: VerificationReceipt = serde_json::from_slice(&out.stdout).unwrap();
        let build = &report.rust_builds[0];
        assert_eq!(build.registrations.len(), 1);
        let target = build.registrations.keys().next().unwrap();
        assert_eq!(build.resolutions.len(), 2);
        let slot = serde_json::to_value(&build.registrations[target]).unwrap()["slots"]
            .as_object()
            .unwrap()
            .values()
            .next()
            .unwrap()
            .clone();
        assert_eq!(slot["field"], 1);
        assert_eq!(slot["tag"], 2);
        for resolution in build.resolutions.values() {
            let trace = serde_json::to_value(resolution).unwrap();
            assert!(trace["cases"]
                .as_object()
                .unwrap()
                .values()
                .all(|c| c["slot"] == slot));
        }
        let producer = build.resolutions.keys().next().unwrap();
        if features {
            let cells = feature_coverage(&report).unwrap();
            assert!(!cells.is_empty());
            for cell in cells {
                assert_eq!(cell.target_count, build.target_ids.len());
                assert_eq!(cell.counts.functional.outstanding, cell.target_count);
                assert!(cell.counts.progress.outstanding >= 1);
            }
        } else {
            let out = replay(&report);
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let card = score(&report).unwrap();
            for id in build.resolutions.keys() {
                let row = &card.rust_profiles["rust-dev"].targets[id].dimensions;
                assert!(row.progress.proofs.is_empty());
                assert!(row.functional.proofs.is_empty());
                assert!(!row
                    .safety
                    .proofs
                    .values()
                    .flatten()
                    .any(|n| n.contains("waker_resolution")));
            }
            let row = &card.rust_profiles["rust-dev"].targets[target].dimensions;
            assert_eq!(row.progress.status, ProofStatus::Unproved);
            assert!(row.progress.proofs.is_empty());
            assert!(row.functional.proofs.is_empty());
            assert_eq!(row.safety.proofs.len(), 2);
            assert!(row.safety.proofs.values().flatten().all(|name| matches!(
                name.as_str(),
                "obligations.sync_cfg_safety_ok" | "obligations.exits_panic_free_ok"
            )));
        }
        for damage in [
            "unbound",
            "omitted",
            "changed",
            "lost",
            "removed",
            "substituted",
        ] {
            let mut bad = report.clone();
            match damage {
                "lost" => bad.rust_builds[0].resolutions.clear(),
                "substituted" => {
                    let other = build.resolutions.values().next_back().unwrap();
                    bad.rust_builds[0]
                        .resolutions
                        .insert(producer.clone(), other.clone());
                }
                "removed" => {
                    let v = bad
                        .verdicts
                        .iter_mut()
                        .find(|v| &v.target_id == producer)
                        .unwrap();
                    let proof = v.conjunct_receipts.pop().unwrap();
                    assert!(build.resolutions[producer].matches(producer, &proof));
                    v.theorem_names
                        .retain(|n| !proof.dual_kernel.shown_theorems.contains(n));
                }
                "unbound" => bad.rust_builds[0].registrations.clear(),
                "omitted" => {
                    let v = bad
                        .verdicts
                        .iter_mut()
                        .find(|v| &v.target_id == target)
                        .unwrap();
                    let proof = v.conjunct_receipts.pop().unwrap();
                    assert!(build.registrations[target].matches(target, &proof));
                    v.theorem_names
                        .retain(|n| !proof.dual_kernel.shown_theorems.contains(n));
                }
                _ => {
                    let mut trace = serde_json::to_value(&build.registrations[target]).unwrap();
                    trace["context"] = 999.into();
                    bad.rust_builds[0]
                        .registrations
                        .insert(target.clone(), serde_json::from_value(trace).unwrap());
                }
            }
            bad.receipt_sha256 = bad.compute_sha256().unwrap();
            bad.verify_integrity().unwrap();
            if features {
                assert!(feature_coverage(&bad).is_err(), "{damage}");
            } else {
                assert!(score(&bad).is_err(), "{damage}");
                if matches!(damage, "changed" | "substituted") {
                    let (reason, id) = if damage == "changed" {
                        ("changed pending registration", target)
                    } else {
                        ("changed waker resolution", producer)
                    };
                    let out = replay(&bad);
                    let err = String::from_utf8_lossy(&out.stderr);
                    assert_eq!(out.status.code(), Some(2), "{err}");
                    assert!(err.contains(reason) && err.contains(id), "{err}");
                }
            }
        }
    }
}

// Damage real compiler transfers independently of the synchronization
// graph and interaction inventory. No cached verdict participates here.
fn check_transfers(raw: &contracts_frontend_rust::RawRustFunction, id: &str) {
    use contracts_verify::rust_mir::progress::registration::Registration;
    assert!(Registration::extract(raw, id).is_some());
    for damage in ["missing", "provider", "substitution", "variant", "return"] {
        let mut altered = raw.clone();
        let blocks = altered.mir_safety["waker_registration"]["blocks"]
            .as_array_mut()
            .unwrap();
        match damage {
            "missing" => {
                blocks.pop().unwrap();
            }
            "return" => {
                let op = blocks
                    .iter_mut()
                    .flat_map(|b| b["ops"].as_array_mut().unwrap())
                    .find(|a| a[0] == "ready")
                    .unwrap();
                op[0] = "pending".into();
            }
            "variant" => {
                let op = blocks
                    .iter_mut()
                    .flat_map(|b| b["ops"].as_array_mut().unwrap())
                    .find(|a| a[0] == "field")
                    .unwrap();
                op[3] = 100.into();
            }
            _ => {
                let call = &mut blocks
                    .iter_mut()
                    .find(|b| b["call"]["role"] == "replace")
                    .unwrap()["call"];
                if damage == "provider" {
                    call["resolved_provider"] = "unrelated".into();
                } else {
                    call["args"][1] = call["args"][0].clone();
                }
            }
        }
        assert!(Registration::extract(&altered, id).is_none(), "{damage}");
    }
}
