//! Check the actual CLI with Cargo, the pinned driver, and both kernels.
//! Keep both libraries and every definition in every mutation.
use contracts_schema::ProofStatus;
use contracts_verify::{
    rust_mir::{closure::PRECONDITIONS, delegations::Kind, progress::CFG_RETURNS},
    TargetVerdict, VerificationReceipt,
};
use std::{fs, path::Path, process::Command};

const PROVIDER: &str = r#"
use cpp_contracts_macros::contract;

pub struct Guard;
impl Drop for Guard {
    #[contract(ensures(true))]
    fn drop(&mut self) { release() }
}
#[contract(ensures(true))]
fn release() {}

#[contract(requires(n > 0), ensures(result == n))]
pub fn read(n: u32) -> u32 { n }
"#;

const CONSUMER: &str = r#"
use cpp_contracts_macros::contract;

#[contract(ensures(true))]
pub fn entry() -> u32 {
    let _guard = provider::Guard;
    let read = || provider::read(1);
    read()
}
#[contract(ensures(true))]
pub fn even(n:u32) -> bool { if n == 0 {true} else { odd(n-1) } }
#[contract(ensures(true))]
pub fn odd(n:u32) -> bool { if n == 0 {false} else { even(n-1) } }
"#;

fn setup(root: &Path) {
    let macros = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../contracts-macros")
        .canonicalize()
        .unwrap();
    for (dir, name, extra) in [
        (
            root.to_owned(),
            "consumer",
            "provider={path='provider'}\n[workspace]\nmembers=['provider']",
        ),
        (root.join("provider"), "provider", ""),
    ] {
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(dir.join("Cargo.toml"), format!(
            "[package]\nname='{name}'\nversion='0.1.0'\nedition='2021'\n[dependencies]\ncpp-contracts-macros={{path={macros:?}}}\n{extra}\n"
        )).unwrap();
    }
    fs::write(root.join("src/lib.rs"), CONSUMER).unwrap();
    fs::write(root.join("provider/src/lib.rs"), PROVIDER).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
}

fn check(root: &Path, case: &str, mode: &str, expected: bool) -> VerificationReceipt {
    let driver = std::env::var("CPP_CONTRACTS_DRIVER_BIN").unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_contracts"));
    cmd.current_dir(root).args([
        "--root",
        root.to_str().unwrap(),
        "--container",
        "never",
        "--format",
        "json",
        "verify",
        "--all-targets",
        "--manifest-path",
        "Cargo.toml",
        "--require-closed-calls",
        "--driver-bin",
        &driver,
        "--target-dir",
        "target",
        "--cache-dir",
        "cache",
        "--json",
    ]);
    if mode == "clean" {
        cmd.arg("--no-cache");
    }
    let output = cmd.output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(i32::from(!expected)),
        "{case}/{mode} {stderr} {}",
        String::from_utf8_lossy(&output.stdout)
    );
    let receipt: VerificationReceipt = serde_json::from_slice(&output.stdout).unwrap();
    receipt.verify_integrity().unwrap();
    assert_eq!(receipt.target_count, 6);
    assert_eq!(receipt.rust_builds.len(), 2);
    assert!(receipt
        .rust_builds
        .iter()
        .all(|b| !b.cargo_check && b.instance_ids.as_ref().is_some_and(|ids| !ids.is_empty())));
    for v in &receipt.verdicts {
        assert!(!v.progress.discharged_by_safety);
        for proof in v.antt_receipt.iter().chain(&v.conjunct_receipts) {
            assert!(
                proof.dual_kernel.terminal_passed
                    && !proof.allow_axioms_used
                    && !proof.allow_holes_used
            );
            assert_eq!(
                proof.dual_kernel.shown_theorems.len(),
                proof.dual_kernel.axioms_none_count
            );
        }
    }
    eprintln!(
        "{case}/{mode} exit={} receipt={}",
        output.status.code().unwrap(),
        receipt.receipt_sha256
    );
    if let Some(out) = std::env::var_os("CONTRACTS_RUST_CALL_EVIDENCE") {
        fs::write(
            Path::new(&out).join(format!("{case}-{mode}.json")),
            &output.stdout,
        )
        .unwrap();
    }
    receipt
}

fn verdict<'a>(r: &'a VerificationReceipt, name: &str) -> &'a TargetVerdict {
    r.verdicts
        .iter()
        .find(|v| v.qualified_name == name)
        .unwrap()
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn workspace_calls_require_fresh_proofs_and_induction() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    setup(root);
    let mut initial = None;
    for (case, from, to) in [
        ("complete", "", ""),
        (
            "missing",
            "#[contract(requires(n > 0), ensures(result == n))]",
            "",
        ),
        ("requires", "n > 0", "n > 1"),
        (
            "numeric",
            "requires(n > 0), ensures(result == n))]\npub fn read(n: u32)",
            "requires(n < _1), ensures(true))]\npub fn read(n: u32, _1: u32)",
        ),
        (
            "virtual",
            "pub fn entry() -> u32 {",
            "pub fn entry(it: &dyn Iterator<Item = u8>) -> u32 { let _ = it.size_hint();",
        ),
        (
            "drop_requires",
            "#[contract(ensures(true))]\n    fn drop",
            "#[contract(requires(false), ensures(true))]\n    fn drop",
        ),
        ("postcondition", "{ n }", "{ 0 }"),
        (
            "unwind",
            "#[contract(ensures(true))]\n    fn drop",
            "#[contract(exits(unwind))]\n    fn drop",
        ),
        ("tail", "odd(n-1)", "become odd(n-1)"),
        ("cycle", "even(n-1)", "even(n)"),
        ("restored", "", ""),
    ] {
        let ok = matches!(case, "complete" | "restored");
        fs::write(root.join("provider/src/lib.rs"), PROVIDER.replace(from, to)).unwrap();
        let consumer = if case == "numeric" {
            CONSUMER.replace("provider::read(1)", "provider::read(0, 0)")
        } else if case == "tail" {
            format!(
                "#![feature(explicit_tail_calls)]\n#![allow(incomplete_features)]\n{}",
                CONSUMER.replace(from, to)
            )
        } else {
            CONSUMER.replace(from, to)
        };
        fs::write(root.join("src/lib.rs"), consumer).unwrap();
        let r = check(root, case, "incremental", ok);
        let clean = check(root, case, "clean", ok);
        assert_eq!(r.receipt_sha256, clean.receipt_sha256, "{case}");
        let entry = verdict(&r, "consumer::entry");
        let graph = r
            .rust_builds
            .iter()
            .flat_map(|b| b.target_ids.iter().zip(&b.delegations))
            .find(|(id, _)| **id == entry.target_id)
            .unwrap()
            .1;
        let sites = &graph.sites;
        let closure = sites.iter().find(|s| s.kind == Kind::Closure).unwrap();
        assert!(sites
            .iter()
            .any(|s| Some(&s.caller) == closure.callee.as_ref() && s.kind == Kind::Call));
        let cleanup = sites
            .iter()
            .find(|s| s.kind == Kind::Glue && s.cleanup)
            .unwrap();
        assert_eq!(closure.unwind, cleanup.block);
        assert!(sites
            .iter()
            .any(|s| s.kind == Kind::Glue && !s.cleanup && s.shim == cleanup.shim));
        assert!(sites
            .iter()
            .any(|s| s.kind == Kind::Destructor && Some(&s.caller) == cleanup.shim.as_ref()));
        assert_eq!(graph.destructors.len(), 1);
        if ok {
            let card = contracts_gate::scorecard::build_scorecard_from_reports(
                &serde_json::to_value(&r).unwrap(),
                None,
                None,
                None,
                None,
                None,
            )
            .unwrap();
            let profile = card.rust_profiles.values().next().unwrap();
            assert_eq!(profile.dependencies.workspace_proved, 5);
            assert_eq!(profile.dependencies.workspace_outstanding, 0);
            assert_eq!(profile.counts.safety.conditional, 1);
            assert_eq!(r.proved_count, 5);
            assert_eq!(entry.proof_status, ProofStatus::Proved);
            assert_eq!(r.overall_status, ProofStatus::Conditional);
            let read = verdict(&r, "provider::read");
            assert_eq!(read.proof_status, ProofStatus::Conditional);
            assert!(matches!(read.active_boundaries.as_slice(), [b] if
                b.boundary_id == "public-api-caller-precondition"));
            assert!(entry.theorem_names.iter().any(|t| t == PRECONDITIONS));
            assert_eq!(entry.progress.outcome, ProofStatus::Unproved);
            for name in ["consumer::even", "consumer::odd"] {
                let member = verdict(&r, name);
                assert_eq!(member.progress.outcome, ProofStatus::Proved);
                assert!(member.theorem_names.iter().any(|t| t == CFG_RETURNS));
                assert!(member.active_boundaries.is_empty());
            }
            assert_eq!(
                initial.get_or_insert(r.receipt_sha256.clone()),
                &r.receipt_sha256
            );
        } else if case == "tail" {
            assert_eq!(
                verdict(&r, "consumer::even").proof_status,
                ProofStatus::Violated
            );
            assert!(r
                .rust_builds
                .iter()
                .flat_map(|b| &b.delegations)
                .any(|d| d.open_dispatch
                    && d.sites.iter().any(|site| site.kind == Kind::Open
                        && site.normal.is_none()
                        && site.unwind == "caller"
                        && site.callee.is_some()
                        && site.provider.is_some())));
        } else if case == "cycle" {
            for name in ["consumer::even", "consumer::odd"] {
                let member = verdict(&r, name);
                assert_eq!(member.progress.outcome, ProofStatus::Unproved);
                assert!(member
                    .active_boundaries
                    .iter()
                    .any(|b| b.assumption_text.contains("recursive induction")));
            }
        } else if case == "unwind" {
            assert_eq!(entry.proof_status, ProofStatus::Violated);
            let trace = entry.unwind_path.as_ref().unwrap();
            assert_eq!(trace.reason, contracts_verify::UnwindReason::CleanupOnly);
            let [caller, drop] = trace.path.as_slice() else {
                panic!("expected direct destructor path, got {trace:?}");
            };
            assert_eq!(caller.target_id, entry.target_id);
            assert_eq!(graph.destructors.len(), 1);
            assert_eq!(
                graph.destructors.get(&drop.definition),
                Some(&drop.provider)
            );
            assert!(entry
                .diagnostic
                .as_deref()
                .unwrap()
                .contains("unwind violation"));
        } else if case == "virtual" {
            assert!(graph.open_dispatch);
            assert!(sites.iter().any(|s| s.kind == Kind::Open));
            assert_eq!(entry.proof_status, ProofStatus::Conditional);
            assert!(entry
                .active_boundaries
                .iter()
                .any(|b| b.assumption_text.contains("unresolved dispatch")));
        } else if case == "drop_requires" {
            assert_eq!(entry.proof_status, ProofStatus::Violated);
            assert!(entry
                .diagnostic
                .as_deref()
                .unwrap()
                .contains("missing precondition evidence for Destructor"));
        } else if matches!(case, "requires" | "numeric") {
            assert_eq!(entry.proof_status, ProofStatus::Violated);
            assert!(entry
                .diagnostic
                .as_deref()
                .unwrap()
                .contains("precondition violation"));
        } else {
            assert!(!verdict(&r, "provider::read").proof_status.is_discharged());
            assert!(entry
                .active_boundaries
                .iter()
                .any(|b| b.assumption_text.contains("provider::read")));
        }
    }
}
