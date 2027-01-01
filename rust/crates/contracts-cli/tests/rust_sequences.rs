//! Live compiler + both kernels, exercising fresh extractions and cache replay.
use contracts_antt::{AnTTRunner, AnTTToolchain, DualKernelVerdict};
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig, DriverMode,
    PinnedDriver, RustExtractionReport, RustTargetKind, PINNED_NIGHTLY,
};
use contracts_schema::ProofStatus;
use contracts_verify::{
    rust_mir::{
        cache::RustMirProofCache, functional::structured_obligation,
        source::verify_rust_extraction_report_with_cache,
    },
    ConcreteValue, TargetVerdict, VerificationDomain, VerificationEngine, VerifyError,
};
use std::{fs, path::Path, process::Command};

const SOURCE: &str = r#"
use cpp_contracts_macros::contract;
#[derive(Clone, Copy)]
#[cpp_contracts_macros::contract_derive_method(Clone, ensures(result == copy_of(arg0)))]
pub struct Pair { pub left: u16, pub right: u16 }
#[contract(ensures(result == copy_of(arg0)))]
pub fn project(p: &Pair) -> Pair { Pair { left: p.left, right: p.right } }
#[contract(ensures(true))]
pub fn forward(p: &Pair) -> Pair { project(p) }
#[contract(modifies(it), ensures(result == old(it.get(0)) && it == old(it.tail())))]
pub fn advance<'a>(it: &mut std::slice::Iter<'a, u8>) -> Option<&'a u8> { it.next() }
#[contract(requires(buf.len >= 3), modifies(buf), ensures(result == old(buf[1]) && replaced(buf[1], x)))]
pub fn replace(buf: &mut [u32], x: u32) -> u32 { let prev = buf[1]; buf[1] = x; prev }
#[contract(requires(v.len >= 1), modifies(v), ensures(result == old(v[0]) && replaced(v[0], x)))]
pub fn vector(v: &mut Vec<u8>, x: u8) -> u8 { let prev = v[0]; v[0] = x; prev }
#[contract(requires(v.len >= 1), ensures(result == v[0]))]
pub fn read(v: &[u8]) -> u8 { v[0] }
pub struct View<'a> { pub bytes: &'a [u8] }
#[contract(ensures(result == v.bytes.len))]
pub fn length(v: &View<'_>) -> usize { v.bytes.len() }
#[contract(ensures(result == (v.bytes.len == 0)))]
pub fn empty(v: &View<'_>) -> bool { v.bytes.is_empty() }
pub struct Record<'a,T> { pub data: &'a T, pub position: usize }
#[contract(ensures(result == r.position))]
pub fn offset<T>(r: Record<'_, T>) -> usize { r.position }
#[contract(ensures(same_ref(result.data, arg0) && result.position == 0))]
pub fn new_record(data: &u8) -> Record<'_,u8> { Record { data, position: 0 } }
#[repr(u8)] pub enum Flag { Down = 0, Up = 1 }
#[contract(ensures(result == if input.tag == 0 { 1 } else { 0 }))]
pub fn toggle(input: Flag) -> Flag {
    match input { Flag::Down => Flag::Up, Flag::Up => Flag::Down }
}
pub enum Envelope { Left(u32), Right(u32) }
#[contract(ensures(result == variant(Right, arg0)))]
pub fn wrap(value: u32) -> Envelope { Envelope::Right(value) }
#[contract(ensures(result == copy_of(arg0)))]
pub fn whole(value: &[u32; 3]) -> [u32; 3] { *value }
"#;

const RUNTIME: &str = r#"
use sequence_test::*;
#[test]
fn observations() {
    for bytes in [vec![], vec![17], vec![3, 5, 8]] {
        let view = View { bytes: &bytes };
        assert_eq!(empty(&view), bytes.is_empty());
        assert_eq!(length(&view), bytes.len());
        let mut it = bytes.iter();
        assert_eq!(advance(&mut it), bytes.first());
        assert_eq!(it.as_slice(), &bytes[bytes.len().min(1)..]);
    }
    let mut buf = [3, 5, 8];
    assert_eq!(replace(&mut buf, 42), 5);
    assert_eq!(buf, [3, 42, 8]);
    let mut bytes = vec![3, 42, 8];
    assert_eq!(vector(&mut bytes, 4), 3);
    assert_eq!(bytes, [4, 42, 8]);
    assert_eq!(read(&bytes), 4);
    assert!(matches!(toggle(Flag::Down), Flag::Up));
    assert!(matches!(toggle(Flag::Up), Flag::Down));
    assert!(matches!(wrap(93), Envelope::Right(93)));
}
"#;

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn prove_sequences_and_refute_independent_mir_changes() {
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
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
name = "sequence-test"
version = "0.1.0"
edition = "2021"
[dependencies]
cpp-contracts-macros = {{ path = {macros:?} }}
"#,
        ),
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), SOURCE).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    fs::create_dir(root.join("tests")).unwrap();
    fs::write(root.join("tests/runtime.rs"), RUNTIME).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .env("CARGO_TARGET_DIR", root.join("runtime-target"))
        .args([
            &format!("+{PINNED_NIGHTLY}"),
            "test",
            "--locked",
            "--offline",
            "--test",
            "runtime"
        ])
        .status()
        .unwrap()
        .success());
    let cfg = DriverConfig {
        manifest_path: root.join("Cargo.toml"),
        packages: vec!["sequence-test".into()],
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
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let cache = RustMirProofCache::open(
        root.join("cache"),
        contracts_schema::sha256_file(Path::new(&bin)).unwrap(),
        &engine,
    )
    .unwrap();
    eprintln!(
        "rustc {PINNED_NIGHTLY} driver {}",
        contracts_schema::sha256_file(Path::new(&bin)).unwrap()
    );
    let check = |index, source: &str, storage| {
        fs::write(root.join("src/lib.rs"), source).unwrap();
        let plan = build_driver_plan(
            &cfg,
            PinnedDriver::locate_and_pin(Path::new(&bin), None).unwrap(),
            root.join(format!("result-{index}.json")),
            generate_random_nonce().unwrap(),
        )
        .unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        let receipt =
            verify_rust_extraction_report_with_cache(&report, &engine, "rust-dev", None, storage)
                .unwrap();
        eprintln!(
            "Build {index} compiler {} profile {} cfg {:?} report {} targets {} status {:?}",
            report.receipt_sha256,
            report.profile,
            report.extraction.target_triple,
            receipt.receipt_sha256,
            receipt.target_count,
            receipt.overall_status
        );
        for v in &receipt.verdicts {
            let d = report.units.iter().find(|d| d.id == v.target_id).unwrap();
            let raw = &report.extraction.functions[d.function_index];
            if let Some(expected) = structured_obligation(raw, d).unwrap() {
                if v.proof_status.is_discharged() {
                    let check = v.antt_receipt.as_ref().unwrap();
                    let meta = d.annotation.as_ref().unwrap();
                    assert_eq!(
                        expected.checked_domain(&d.id, meta, &v.active_boundaries, check),
                        Some(v.domain)
                    );
                    assert_eq!(
                        expected.checked_domain("unrelated", meta, &v.active_boundaries, check),
                        None
                    );
                    let mut stale = meta.clone();
                    stale.ensures.push("false".into());
                    assert_eq!(
                        expected.checked_domain(&d.id, &stale, &v.active_boundaries, check),
                        None
                    );
                    // Public preconditions and delegated calls are checked
                    // separately from this plan's sysroot assumptions.
                    let retained: Vec<_> = v
                        .active_boundaries
                        .iter()
                        .filter(|b| b.category != "external")
                        .cloned()
                        .collect();
                    if retained.len() < v.active_boundaries.len() {
                        assert_eq!(expected.checked_domain(&d.id, meta, &retained, check), None);
                    }
                }
            }
            eprintln!(
                "{} {:?} {:?} {:?} {} {:?}",
                v.qualified_name,
                v.proof_status,
                v.theorem_names,
                v.antt_receipt.as_ref().map(|r| &r.receipt_sha256),
                v.diagnostic.as_deref().unwrap_or(""),
                v.counterexamples
            );
            if !v.proof_status.is_discharged() {
                eprintln!(
                    "{:?} {:?}",
                    d.annotation, raw.mir_safety["functional_facts"]
                );
            }
        }
        assert_eq!(report.extraction.functions.len(), receipt.target_count);
        assert_eq!(receipt.target_count, 14);
        (receipt, report)
    };
    check_scorecard(root, &bin);
    let (clean, _) = check(0, SOURCE, None);
    let (baseline, report) = check(1, SOURCE, Some(&cache));
    assert_eq!(baseline, clean);
    for v in &baseline.verdicts {
        let external = matches!(
            v.qualified_name.as_str(),
            "sequence_test::vector" | "sequence_test::advance"
        );
        let caller_premise = matches!(
            v.qualified_name.as_str(),
            "sequence_test::vector" | "sequence_test::read" | "sequence_test::replace"
        );
        assert_eq!(
            v.active_boundaries
                .iter()
                .any(contracts_verify::rust_mir::closure::is_caller_premise),
            caller_premise
        );
        assert_eq!(
            v.active_boundaries.iter().any(|b| b.category == "external"),
            external
        );
        assert_eq!(
            v.proof_status,
            if external || caller_premise {
                ProofStatus::Conditional
            } else {
                ProofStatus::Proved
            },
            "{v:?}"
        );
        assert_eq!(v.active_boundaries.is_empty(), !external && !caller_premise);
        assert!(!v.progress.discharged_by_safety);
        for proof in v.antt_receipt.iter().chain(&v.conjunct_receipts) {
            proof.verify_integrity().unwrap();
            assert_eq!(proof.verdict, DualKernelVerdict::Passed);
            assert!(!proof.allow_axioms_used && !proof.allow_holes_used);
        }
    }
    let (warm, _) = check(2, SOURCE, Some(&cache));
    assert_eq!(baseline, warm);
    assert!(cache.stats(0).cache_hits > 0);
    // Each entry carries a real, intact kernel receipt and a valid outer
    // cache seal. Only a fresh join to the compiled body can reject it.
    let original = |name: &str| {
        let d = report
            .units
            .iter()
            .find(|d| {
                report.extraction.functions[d.function_index].qualified_name
                    == format!("sequence_test::{name}")
            })
            .unwrap();
        cache
            .lookup(&cache.compute_key(d, &report).unwrap())
            .unwrap()
            .unwrap()
    };
    let reject_hit = |current: &RustExtractionReport, stale: TargetVerdict| {
        let d = current
            .units
            .iter()
            .find(|d| {
                current.extraction.functions[d.function_index].qualified_name
                    == stale.qualified_name
            })
            .unwrap();
        let key = cache.compute_key(d, current).unwrap();
        let good = cache.lookup(&key).unwrap().unwrap();
        cache.store(&key, &stale).unwrap();
        assert_eq!(cache.lookup(&key).unwrap(), Some(stale));
        let result = verify_rust_extraction_report_with_cache(
            current,
            &engine,
            "rust-dev",
            Some(&d.id),
            Some(&cache),
        );
        cache.store(&key, &good).unwrap();
        assert!(
            matches!(result, Err(VerifyError::IntegrityViolation(_))),
            "{result:?}"
        );
    };
    let mut promoted = original("advance");
    promoted.active_boundaries.clear();
    promoted.proof_status = ProofStatus::Proved;
    reject_hit(&report, promoted);
    let mut wrong_domain = original("replace");
    wrong_domain.domain = VerificationDomain::Scalar;
    reject_hit(&report, wrong_domain);
    let mut no_exit = original("wrap");
    let exit = "obligations.exits_panic_free_ok";
    no_exit
        .conjunct_receipts
        .retain(|c| c.dual_kernel.shown_theorems != [exit]);
    no_exit.theorem_names.retain(|t| t != exit);
    reject_hit(&report, no_exit);
    let mut wrong_proof = original("advance");
    let other = original("replace");
    wrong_proof.antt_receipt = other.antt_receipt;
    wrong_proof.theorem_names[0] = other.theorem_names[0].clone();
    reject_hit(&report, wrong_proof);
    for (n, (name, from, to)) in [
        (
            "project",
            "left: p.left, right: p.right",
            "left: p.right, right: p.left",
        ),
        ("advance", "it.next()", "let _ = it.next(); it.next()"),
        ("replace", "buf[1] = x;", "buf[1] = x; buf[2] = x;"),
        ("wrap", "Envelope::Right(value)", "Envelope::Left(value)"),
        ("replace", "buf[1] = x;", "buf[1] = x; buf[3] = x;"),
        ("replace", "buf[1] = x;", "buf[1] = 255;"),
        ("read", "{ v[0] }", "{ 1 }"),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(SOURCE.matches(from).count(), 1);
        let source = SOURCE.replace(from, to);
        eprintln!("mutate {name}: {from} -> {to}");
        let (receipt, current) = check(3 + n, &source, Some(&cache));
        reject_hit(&current, original(name));
        if name == "project" {
            // The fresh body and a replay of the previous, valid proof must
            // both withhold the callee guarantee after the source edit.
            let mut stale = baseline.verdicts.clone();
            contracts_verify::rust_mir::source::check_workspace_edges(
                std::slice::from_ref(&current),
                &mut stale,
                &Default::default(),
                &engine,
            )
            .unwrap();
            for all in [&receipt.verdicts, &stale] {
                let caller = all
                    .iter()
                    .find(|v| v.qualified_name == "sequence_test::forward")
                    .unwrap();
                assert_eq!(caller.proof_status, ProofStatus::Conditional);
                assert!(caller.active_boundaries.iter().any(|b| b
                    .assumption_text
                    .contains("missing guarantee for sequence_test::project")));
            }
        }
        assert_eq!(receipt.violated_count, 1);
        let failure = receipt
            .verdicts
            .iter()
            .find(|v| v.proof_status == ProofStatus::Violated)
            .unwrap();
        assert_eq!(failure.qualified_name, format!("sequence_test::{name}"));
        assert_eq!(failure.counterexamples.len(), 1);
        let witness = &failure.counterexamples[0];
        assert!(!witness.field_inputs.is_empty() || !witness.inputs.is_empty());
        assert!(!witness.intermediate_bindings.is_empty());
        assert!(!witness.cfg_path.is_empty());
        if to == "buf[1] = 255;" {
            assert_ne!(witness.inputs["x"], ConcreteValue::int(255));
            assert_eq!(
                witness.intermediate_bindings["buf[1]"],
                ConcreteValue::int(255)
            );
        }
        if name == "read" {
            assert_ne!(witness.field_inputs["v[0]"], ConcreteValue::int(1));
            assert_eq!(
                witness.intermediate_bindings["result"],
                ConcreteValue::int(1)
            );
        }
    }
    // Reference identity has no integer witness. Retain the observed transfer
    // and the actual rejected equation when the kernels refute the claim.
    let source = SOURCE.replace(
        "Record { data, position: 0 }",
        "Record { data, position: 1 }",
    );
    let (receipt, _) = check(10, &source, Some(&cache));
    let failure = receipt
        .verdicts
        .iter()
        .find(|v| v.qualified_name == "sequence_test::new_record")
        .unwrap();
    assert_eq!(failure.proof_status, ProofStatus::Violated);
    let diagnostic = failure.diagnostic.as_deref().unwrap();
    for text in [
        "MIR",
        "formula",
        "(integer 1)",
        "(integer 0)",
        "functional proof",
    ] {
        assert!(diagnostic.contains(text), "{diagnostic}");
    }
    // A different iterator method can neither supply iterator semantics nor trigger
    // the old call-presence shortcut. Keep all compiler targets in scope.
    let unsupported = SOURCE.replace("it.next()", "it.next_back()");
    let (receipt, current) = check(11, &unsupported, Some(&cache));
    reject_hit(&current, original("advance"));
    let changed = receipt
        .verdicts
        .iter()
        .find(|v| v.qualified_name == "sequence_test::advance")
        .unwrap();
    assert_eq!(changed.proof_status, ProofStatus::Unsupported);
    assert!(changed.antt_receipt.is_none());
    assert_eq!(receipt.overall_status, ProofStatus::Unsupported);
}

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
    let report: VerificationReceipt =
        serde_json::from_slice(&fs::read(root.join("report.json")).unwrap()).unwrap();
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
    let card = score(&report).unwrap();
    let profile = &card.rust_profiles["rust-dev"];
    assert!(!card.trust.whole_project_complete);
    assert_eq!(profile.target_count, report.target_count);
    assert_eq!(profile.counts.functional.proved, 9);
    assert_eq!(profile.counts.functional.conditional, 4);
    assert_eq!(
        profile.counts.specification_adequacy.outstanding,
        report.target_count
    );
    assert_eq!(
        profile.counts.executable_preservation.outstanding,
        report.target_count
    );
    let index = |name: &str| {
        report
            .verdicts
            .iter()
            .position(|v| v.qualified_name == format!("sequence_test::{name}"))
            .unwrap()
    };
    let wrap = index("wrap");
    let replace = index("replace");
    let advance = index("advance");
    let reject = |mut bad: VerificationReceipt| {
        bad.receipt_sha256 = bad.compute_sha256().unwrap();
        assert!(score(&bad).is_err());
    };
    let mut stale = report.clone();
    // Both are real collections proofs. Keep the theorem list consistent
    // with the wrong proof to exercise the target and compiler evidence join.
    stale.verdicts[advance].antt_receipt = report.verdicts[replace].antt_receipt.clone();
    stale.verdicts[advance].theorem_names[0] = report.verdicts[replace].theorem_names[0].clone();
    reject(stale);
    let mut no_exit = report.clone();
    let exit = "obligations.exits_panic_free_ok";
    no_exit.verdicts[wrap]
        .conjunct_receipts
        .retain(|c| c.dual_kernel.shown_theorems != [exit]);
    no_exit.verdicts[wrap].theorem_names.retain(|t| t != exit);
    reject(no_exit);
    let mut missing = report.clone();
    missing.rust_builds[0].structured.pop();
    reject(missing);
    let mut promoted = report;
    promoted.verdicts[advance].active_boundaries.clear();
    promoted.verdicts[advance].proof_status = ProofStatus::Proved;
    promoted.proved_count += 1;
    promoted.conditional_count -= 1;
    reject(promoted);
}
