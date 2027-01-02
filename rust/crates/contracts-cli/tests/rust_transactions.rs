//! End-to-end transaction checks with the pinned compiler and both kernels.
mod structured;
use contracts_antt::{AnTTRunner, AnTTToolchain, DualKernelVerdict};
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, PinnedDriver, PINNED_NIGHTLY,
};
use contracts_schema::ProofStatus;
use contracts_verify::{
    rust_mir::{
        cache::RustMirProofCache, functional::structured_obligation,
        source::verify_rust_extraction_report_with_cache,
    },
    ConcreteValue, VerificationDomain, VerificationEngine, VerifyError,
};
use std::{fs, path::Path};

const SOURCE: &str = r#"
use cpp_contracts_macros::contract;

#[contract(modifies(input), modifies(out),
    ensures((old(input.len()) == 0 ==> result == err(0) && input == old(input) && out == old(out)) &&
    (old(input.len()) == 1 ==> result == err(1) && input == old(input) && out == old(out)) &&
    (old(input.len()) >= 2 ==> result == ok(old(input[1])) && input == old(input.tail().tail()) && out[0] == old(input[0]) && out[1] == old(input[1]))))]
pub fn atomic(input: &mut &[u8], out: &mut [u8; 2]) -> Result<u8, u8> {
    let before = *out;
    let saved = *input;
    let [first, rest @ ..] = *input else { return Err(0) };
    *input = rest;
    out[0] = *first;
    let [second, rest @ ..] = *input else {
        let failed: Result<u8, u8> = Err(1);
        *out = before;
        *input = saved;
        match failed {
            Ok(x) => return Ok(x),
            Err(code) => return Err(code),
        }
    };
    *input = rest;
    out[1] = *second;
    Ok(*second)
}

#[contract(modifies(bytes),
    ensures((old(bytes.len()) == 0 ==> result == err(0) && bytes == old(bytes)) &&
    (old(bytes.len()) == 1 ==> result == err(old(bytes[0])) && bytes == old(bytes.tail())) &&
    (old(bytes.len()) == 2 ==> result == err(old(bytes[0])) && bytes == old(bytes.tail())) &&
    (old(bytes.len()) >= 3 ==> result == ok(old(bytes[2])) && bytes == old(bytes.tail().tail().tail()))))]
pub fn partial(bytes: &mut &[u8]) -> Result<u8, u8> {
    let [first, rest @ ..] = *bytes else { return Err(0) };
    *bytes = rest;
    let [_, last, tail @ ..] = *bytes else { return Err(*first) };
    *bytes = tail;
    Ok(*last)
}
"#;

const RUNTIME: &str = r#"
use transactions::{atomic, partial};
#[test]
fn every_boundary_and_recovery() {
    let full = [13, 17, 23, 29, 31];
    for n in 0..=full.len() {
        let mut input = &full[..n];
        let mut out = [41, 43];
        let result = atomic(&mut input, &mut out);
        if n < 2 {
            assert_eq!(result, Err(n as u8));
            assert_eq!(out, [41, 43]);
            assert_eq!(input, &full[..n]);
            let replenished = [input, &full[n..]].concat();
            let mut next = replenished.as_slice();
            assert_eq!(atomic(&mut next, &mut out), Ok(17));
            assert_eq!(out, [13, 17]);
            assert_eq!(next, &full[2..]);
        } else {
            assert_eq!(result, Ok(17));
            assert_eq!(out, [13, 17]);
            assert_eq!(input, &full[2..n]);
        }
        let mut bytes = &full[..n];
        let result = partial(&mut bytes);
        if n < 3 {
            assert_eq!(result, Err(if n == 0 { 0 } else { 13 }));
            let start = n.min(1);
            assert_eq!(bytes, &full[start..n]);
            let replenished = [bytes, &full[n..]].concat();
            let mut next = replenished.as_slice();
            assert_eq!(partial(&mut next), Ok(full[start + 2]));
            assert_eq!(next, &full[start + 3..]);
        } else {
            assert_eq!(result, Ok(23));
            assert_eq!(bytes, &full[3..n]);
        }
    }
}
"#;

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn prove_all_exits_and_refute_independent_changes() {
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cfg = structured::fixture(root, "transactions", SOURCE, RUNTIME);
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
            root.join(format!("report-{index}.json")),
            generate_random_nonce().unwrap(),
        )
        .unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        let receipt =
            verify_rust_extraction_report_with_cache(&report, &engine, "rust-dev", None, storage)
                .unwrap();
        eprintln!(
            "Build {index} compiler {} profile {} target {:?} proof {} status {:?}",
            report.receipt_sha256,
            report.profile,
            report.extraction.target_triple,
            receipt.receipt_sha256,
            receipt.overall_status
        );
        assert_eq!(report.extraction.functions.len(), receipt.target_count);
        assert_eq!(receipt.target_count, 2);
        for verdict in &receipt.verdicts {
            let def = report
                .units
                .iter()
                .find(|d| d.id == verdict.target_id)
                .unwrap();
            let raw = &report.extraction.functions[def.function_index];
            eprintln!(
                "{} {:?} {:?} {:?} {:?} {:?} {:?}",
                verdict.qualified_name,
                verdict.proof_status,
                verdict.theorem_names,
                verdict.diagnostic,
                verdict.counterexamples,
                def.annotation,
                raw.mir_safety["functional_facts"]["transaction"]
            );
            if verdict.proof_status.is_discharged() {
                let expected = structured_obligation(raw, def).unwrap().unwrap();
                let meta = def.annotation.as_ref().unwrap();
                let proof = verdict.antt_receipt.as_ref().unwrap();
                assert!(expected.checks_exits());
                assert_eq!(
                    expected.checked_domain(&def.id, meta, &[], proof),
                    Some(VerificationDomain::Structured)
                );
                let mut altered = meta.clone();
                altered.ensures.pop();
                assert!(expected
                    .checked_domain(&def.id, &altered, &[], proof)
                    .is_none());
                assert_eq!(verdict.proof_status, ProofStatus::Proved);
                assert!(verdict.active_boundaries.is_empty());
                assert!(!verdict.progress.discharged_by_safety);
                assert_eq!(verdict.progress.outcome, ProofStatus::Proved);
                assert!(!verdict.conjunct_receipts.is_empty());
                for check in [proof].into_iter().chain(&verdict.conjunct_receipts) {
                    check.verify_integrity().unwrap();
                    assert_eq!(check.verdict, DualKernelVerdict::Passed);
                    assert!(!check.allow_axioms_used && !check.allow_holes_used);
                }
            }
        }
        (receipt, report)
    };
    check_scorecard(root, &bin);
    let (baseline, original) = check(0, SOURCE, None);
    assert_eq!(baseline.proved_count, 2);
    assert_eq!(baseline, check(1, SOURCE, Some(&cache)).0);
    assert_eq!(baseline, check(2, SOURCE, Some(&cache)).0);
    assert!(cache.stats(0).cache_hits > 0);

    // A valid termination receipt for another function has the same theorem
    // name. Only the project regenerated from this path tree can identify it.
    let first = &original.units[0];
    let key = cache.compute_key(first, &original).unwrap();
    let good = cache.lookup(&key).unwrap().unwrap();
    let mut wrong = good.clone();
    let other = baseline
        .verdicts
        .iter()
        .find(|v| v.target_id != good.target_id)
        .unwrap();
    wrong.conjunct_receipts.clone_from(&other.conjunct_receipts);
    cache.store(&key, &wrong).unwrap();
    assert!(matches!(
        verify_rust_extraction_report_with_cache(
            &original,
            &engine,
            "rust-dev",
            Some(&first.id),
            Some(&cache)
        ),
        Err(VerifyError::IntegrityViolation(_))
    ));
    cache.store(&key, &good).unwrap();

    for (i, (name, from, to, len)) in [
        (
            "partial",
            "return Err(*first)",
            "if let [_, next @ ..] = *bytes { *bytes = next; } return Err(*first)",
            2,
        ),
        ("atomic", "return Err(code)", "return Ok(code)", 1),
        ("atomic", "*out = before;", "", 1),
        ("atomic", "return Err(code)", "return Err(7)", 1),
        ("atomic", "result == err(1)", "result == err(9)", 1),
        ("atomic", "*input = saved;", "", 1),
        ("atomic", "out[1] = *second;", "out[1] = *first;", 2),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(SOURCE.matches(from).count(), 1);
        let source = SOURCE.replace(from, to);
        eprintln!("mutation {name} {from} → {to}");
        let (receipt, report) = check(3 + i, &source, Some(&cache));
        assert_eq!(receipt, check(20 + i, &source, None).0);
        assert_eq!(receipt.violated_count, 1);
        assert_eq!(receipt.proved_count, 1);
        let bad = receipt
            .verdicts
            .iter()
            .find(|v| v.proof_status == ProofStatus::Violated)
            .unwrap();
        assert_eq!(bad.qualified_name, format!("transactions::{name}"));
        let [witness] = bad.counterexamples.as_slice() else {
            panic!("missing witness")
        };
        assert!(!witness.cfg_path.is_empty() && !witness.intermediate_bindings.is_empty());
        let arg = if name == "partial" { "bytes" } else { "input" };
        assert_eq!(
            witness.field_inputs[&format!("{arg}.len")],
            ConcreteValue::int(len)
        );
        assert!(witness.violated_clause.contains(&format!("{arg}.len()")));
        assert!(witness.explanation.contains("MIR writes"));
        let old = original
            .units
            .iter()
            .find(|d| {
                original.extraction.functions[d.function_index].qualified_name == bad.qualified_name
            })
            .unwrap();
        let stale = cache
            .lookup(&cache.compute_key(old, &original).unwrap())
            .unwrap()
            .unwrap();
        let now = report.units.iter().find(|d| d.id == bad.target_id).unwrap();
        let key = cache.compute_key(now, &report).unwrap();
        cache.store(&key, &stale).unwrap();
        assert!(matches!(
            verify_rust_extraction_report_with_cache(
                &report,
                &engine,
                "rust-dev",
                Some(&now.id),
                Some(&cache)
            ),
            Err(VerifyError::IntegrityViolation(_))
        ));
    }
    for (i, (from, to)) in [
        ("old(input.len()) == 1", "old(input.len()) == 0"),
        (" && out[1] == old(input[1])", ""),
        (
            "*out = before;",
            "std::hint::black_box(*out); *out = before;",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let (receipt, _) = check(30 + i, &SOURCE.replace(from, to), Some(&cache));
        assert_eq!(receipt.proved_count, 1);
        assert_eq!(receipt.overall_status, ProofStatus::Unsupported);
    }
}

fn check_scorecard(root: &Path, driver: &str) {
    use contracts_gate::build_scorecard_from_reports;
    use contracts_verify::VerificationReceipt;

    let report = structured::cli_report(root, driver);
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
    assert_eq!(profile.target_count, 2);
    assert_eq!(profile.counts.functional.proved, 2);
    assert_eq!(profile.counts.progress.proved, 2);
    assert_eq!(profile.counts.specification_adequacy.outstanding, 2);
    assert_eq!(profile.counts.executable_preservation.outstanding, 2);
    assert!(!card.trust.whole_project_complete);

    let reject = |mut bad: VerificationReceipt| {
        bad.receipt_sha256 = bad.compute_sha256().unwrap();
        assert!(score(&bad).is_err());
    };
    let mut missing = report.clone();
    missing.rust_builds[0].structured[0] = None;
    reject(missing);
    let mut stale = report.clone();
    stale.verdicts[0].antt_receipt = report.verdicts[1].antt_receipt.clone();
    stale.verdicts[0].theorem_names[0] = report.verdicts[1].theorem_names[0].clone();
    reject(stale);
    let mut unrelated_progress = report.clone();
    unrelated_progress.verdicts[0]
        .conjunct_receipts
        .clone_from(&report.verdicts[1].conjunct_receipts);
    reject(unrelated_progress);
    let mut safety_only = report;
    safety_only.verdicts[0].conjunct_receipts.clear();
    safety_only.verdicts[0].theorem_names.truncate(1);
    reject(safety_only);
}

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn unit_exit_ignores_unused_payload_types_but_checks_the_selected_variant() {
    const LIB: &str = r#"
use cpp_contracts_macros::contract;
#[repr(u16)]
pub enum Response { Bytes(Option<[u16; 3]>) = 4, Absent = 8, Denied = 11 }
pub struct Reader;
impl Reader {
    #[contract(ensures(result == variant(Absent)))]
    pub fn lookup(&mut self, _key: &[u8]) -> Response { Response::Absent }
}
"#;
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cfg = structured::fixture(
        root,
        "readings",
        LIB,
        r#"use readings::*;
        #[test] fn read() {
            assert!(matches!(Reader.lookup(&[12]), Response::Absent));
        }"#,
    );
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let cache = RustMirProofCache::open(
        root.join("cache"),
        contracts_schema::sha256_file(Path::new(&bin)).unwrap(),
        &engine,
    )
    .unwrap();
    let check = |i, source: &str, storage| {
        fs::write(root.join("src/lib.rs"), source).unwrap();
        let plan = build_driver_plan(
            &cfg,
            PinnedDriver::locate_and_pin(Path::new(&bin), None).unwrap(),
            root.join(format!("unit-{i}.json")),
            generate_random_nonce().unwrap(),
        )
        .unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        let receipt =
            verify_rust_extraction_report_with_cache(&report, &engine, "rust-dev", None, storage)
                .unwrap();
        let [v] = receipt.verdicts.as_slice() else {
            panic!("expected only lookup")
        };
        eprintln!("unit exit {i}: {:?} {:?}", v.proof_status, v.diagnostic);
        if v.proof_status.is_discharged() {
            let def = &report.units[0];
            let raw = &report.extraction.functions[def.function_index];
            let expected = structured_obligation(raw, def).unwrap().unwrap();
            let proof = v.antt_receipt.as_ref().unwrap();
            assert_eq!(proof.verdict, DualKernelVerdict::Passed);
            assert_eq!(
                expected.checked_domain(&def.id, def.annotation.as_ref().unwrap(), &[], proof),
                Some(VerificationDomain::Structured)
            );
        }
        v.clone()
    };
    let original = check(0, LIB, None);
    assert_eq!(original.proof_status, ProofStatus::Proved);
    assert_eq!(original, check(1, LIB, Some(&cache)));
    assert_eq!(original, check(2, LIB, Some(&cache)));
    for (i, mutant) in [
        LIB.replace("Response::Absent", "Response::Denied"),
        LIB.replace("variant(Absent)", "variant(Denied)"),
        LIB.replace("variant(Absent)", "variant(Bytes)"),
        LIB.replace("Response::Absent", "Response::Bytes(None)"),
        LIB.replace("variant(Absent)", "variant(Unknown)"),
        LIB.replace("_key: &[u8]", "key: &mut u8")
            .replace("Response::Absent", "*key = 1; Response::Absent"),
    ]
    .iter()
    .enumerate()
    {
        let changed = check(i + 3, mutant, Some(&cache));
        assert!(!changed.proof_status.is_discharged());
        if i < 2 {
            assert_eq!(changed.proof_status, ProofStatus::Violated);
            assert_eq!(changed, check(10 + i, mutant, Some(&cache)));
            assert_eq!(changed, check(12 + i, mutant, None));
            let [witness] = changed.counterexamples.as_slice() else {
                panic!("missing unit return counterexample");
            };
            assert_eq!(
                witness.intermediate_bindings["result.tag"],
                ConcreteValue::int(if i == 0 { 11 } else { 8 })
            );
        }
    }
    assert_eq!(original, check(9, LIB, Some(&cache)));
}
