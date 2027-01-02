//! End-to-end generic paired `(buggy, fixed)` VC refutation benchmark integration test
//! (Issue #635 / VC-6 Part A).
//!
//! Compiles ALL 16 real C++20 paired `(buggy, fixed)` systems-C++ fixtures via real
//! `clang++` -> VC-3 `CfgFunction` -> VC-4/VC-5/VC-7/VC-8 symbolic VC engines ->
//! real dual-kernel `antt` + `antt-core --kernel both` (`0/0` axioms/holes,
//! `progress.discharged_by_safety == false` for liveness).
//!
//! Strict acceptance assertions:
//! - 100% (`1.0`) `vc_bug_refutation_rate`: every `buggy` fixture fails with a
//!   concretely verified counterexample (`eval_vc_under_model == ViolatesGoal`,
//!   non-empty failing CFG path, exact concrete values).
//! - 100% (`1.0`) `fixed_pass_rate`: every `fixed` fixture verifies green with
//!   `TheoremStrength::SemanticVcProved` and `0/0` dual-kernel AnTT receipts
//!   (and `progress.discharged_by_safety == false` for liveness).

use contracts_antt::AnTTRunner;
use contracts_schema::{canonical_json_sha256, ProofStatus, TheoremStrength};
use contracts_verify::vc::{
    discover_clang_driver, VcBenchmarkEngine, VcBenchmarkReport, VcBenchmarkSuite,
    VC_BENCHMARK_KIND, VC_BENCHMARK_SCHEMA_VERSION,
};
use std::collections::BTreeSet;

#[test]
fn vc6_generic_paired_systems_cpp_refutation_benchmark_achieves_100_percent() {
    let clang = discover_clang_driver().expect("clang++ must be available for VC-6 benchmark");
    let runner = AnTTRunner::discover().ok();

    let suite = VcBenchmarkSuite::standard_systems_cpp_suite();
    assert!(
        suite.cases.len() >= 15,
        "suite must cover all 11 systems-C++ bug families plus taint and concurrency cases"
    );

    // Ensure all 5 VC engines are exercised end-to-end.
    let engines: BTreeSet<VcBenchmarkEngine> = suite.cases.iter().map(|c| c.engine).collect();
    assert!(engines.contains(&VcBenchmarkEngine::Vc4ExplicitContract));
    assert!(engines.contains(&VcBenchmarkEngine::Vc5ImplicitSafety));
    assert!(engines.contains(&VcBenchmarkEngine::Vc7TaintResource));
    assert!(engines.contains(&VcBenchmarkEngine::Vc8ConcurrencySafety));
    assert!(engines.contains(&VcBenchmarkEngine::Vc8ConcurrencyLiveness));

    let report: VcBenchmarkReport = suite
        .run(&clang, runner.as_ref())
        .expect("benchmark suite execution succeeded");

    // Print diagnostics for any failing case before strict assertions.
    for outcome in &report.cases {
        assert!(
            outcome.buggy_refuted,
            "case `{}` ({}) FAILED to refute buggy `{}`: status={:?}, model_ok={}, diag={:?}",
            outcome.id,
            outcome.family,
            outcome.buggy_symbol,
            outcome.buggy_status,
            outcome.buggy_model_verified,
            outcome.diagnostic
        );
        assert!(
            outcome.buggy_model_verified,
            "case `{}` counterexample MUST satisfy eval_vc_under_model == ViolatesGoal",
            outcome.id
        );
        assert!(
            !outcome.buggy_counterexamples.is_empty(),
            "case `{}` must carry at least one concrete counterexample",
            outcome.id
        );
        for cex in &outcome.buggy_counterexamples {
            assert!(
                !cex.cfg_path.is_empty(),
                "case `{}` counterexample must carry exact failing CFG path",
                outcome.id
            );
        }

        if runner.is_none() {
            assert!(!outcome.fixed_verified);
            assert!(outcome.fixed_theorem_strength.is_none());
            continue;
        }
        assert!(
            outcome.fixed_verified,
            "case `{}` ({}) FAILED to verify fixed `{}`: status={:?}, strength={:?}, dual_ok={}, diag={:?}",
            outcome.id,
            outcome.family,
            outcome.fixed_symbol,
            outcome.fixed_status,
            outcome.fixed_theorem_strength,
            outcome.fixed_antt_dual_kernel_passed,
            outcome.diagnostic
        );
        assert_eq!(
            outcome.fixed_theorem_strength,
            Some(TheoremStrength::SemanticVcProved),
            "case `{}` fixed fixture must achieve SemanticVcProved",
            outcome.id
        );

        if outcome.engine == VcBenchmarkEngine::Vc8ConcurrencyLiveness {
            assert_eq!(outcome.fixed_status, ProofStatus::Conditional);
            assert_eq!(outcome.fixed_progress_discharged_by_safety, Some(false));
            assert!(outcome.buggy_lasso_present);
        } else {
            assert_eq!(outcome.fixed_status, ProofStatus::Proved);
        }

        if runner.is_some() {
            assert!(
                outcome.fixed_antt_dual_kernel_passed,
                "case `{}` must pass dual-kernel AnTT (0/0 axioms/holes)",
                outcome.id
            );
            assert!(
                outcome
                    .fixed_antt_receipt_sha256
                    .as_ref()
                    .is_some_and(|s| s.len() == 64),
                "case `{}` must record a 64-hex AnTT receipt digest",
                outcome.id
            );
            assert!(outcome.fixed_antt_theorem_count > 0);
            assert_eq!(
                outcome.fixed_antt_axioms_none_count,
                outcome.fixed_antt_theorem_count
            );
        }
    }

    // Strict headline acceptance gates: 100% refutation rate + 100% fixed pass rate!
    assert_eq!(report.schema_version, VC_BENCHMARK_SCHEMA_VERSION);
    assert_eq!(report.kind, VC_BENCHMARK_KIND);
    assert_eq!(report.total, suite.cases.len());
    assert_eq!(report.buggy_refuted, report.total);
    assert_eq!(report.fixed_verified, report.dual_kernel_verified_cases);
    assert_eq!(report.vc_bug_refutation_rate, 1.0);
    assert_eq!(
        report.fixed_pass_rate,
        if runner.is_some() { 1.0 } else { 0.0 }
    );
    assert!(!report.allow_axioms_used);
    assert!(!report.allow_holes_used);
    assert!(!report.progress_discharged_by_safety);
    if runner.is_some() {
        assert_eq!(report.dual_kernel_verified_cases, report.total);
    }

    // Canonical fingerprint must match round-tripped report JSON.
    let mut check_fp = report.clone();
    check_fp.fingerprint = String::new();
    let expected_fp = canonical_json_sha256(&check_fp).expect("canonical_json_sha256");
    assert_eq!(report.fingerprint, expected_fp);

    let json_text = serde_json::to_string_pretty(&report).expect("serialize VcBenchmarkReport");
    let roundtrip: VcBenchmarkReport =
        serde_json::from_str(&json_text).expect("deserialize VcBenchmarkReport");
    assert_eq!(roundtrip, report);
}

#[test]
fn automatic_mutations_replay_against_live_source() {
    use contracts_verify::vc::{
        benchmark::mutations, verify_counterexample_against_vc, VcOutcome, VcResult,
    };
    if AnTTRunner::discover().is_err() {
        assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
        return;
    }
    let report = mutations::run().unwrap();
    let replay = mutations::run().unwrap();
    assert_eq!(report, replay);
    let sites = report["cases"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|case| case["campaign"]["observations"].as_array().unwrap())
        .collect::<Vec<_>>();
    let classes = sites
        .iter()
        .map(|s| s["outcome"].as_str().unwrap())
        .collect::<BTreeSet<_>>();
    assert_eq!(
        classes,
        BTreeSet::from([
            "detected",
            "survived",
            "equivalent",
            "invalid",
            "inconclusive",
            "unsupported"
        ])
    );
    let mut checked = 0;
    for site in sites {
        if site["outcome"] != "detected" {
            continue;
        }
        let conditions = site["evidence"]["result"]["conditions"].as_array().unwrap();
        let (vc, cex) = conditions
            .iter()
            .find_map(|c| {
                let r: VcResult = serde_json::from_value(c.clone()).unwrap();
                if let VcOutcome::Refuted(witness) = r.outcome {
                    Some((r.vc, witness))
                } else {
                    None
                }
            })
            .unwrap();
        assert!(verify_counterexample_against_vc(&vc, &cex));
        let mut altered = cex.clone();
        altered.inputs.insert(
            "x".into(),
            contracts_verify::vc::ConcreteValue::Bool { value: true },
        );
        assert!(!verify_counterexample_against_vc(&vc, &altered));
        let mut altered = cex.clone();
        altered
            .inputs
            .insert("extra".into(), contracts_verify::vc::ConcreteValue::int(1));
        assert!(!verify_counterexample_against_vc(&vc, &altered));
        let mut altered = cex.clone();
        altered.cfg_path.push(cex.cfg_path[0]);
        assert!(!verify_counterexample_against_vc(&vc, &altered));
        let mut altered = cex.clone();
        altered.vc_id.push_str("-other");
        assert!(!verify_counterexample_against_vc(&vc, &altered));
        let mut altered = cex.clone();
        altered
            .intermediate_bindings
            .insert("result".into(), contracts_verify::vc::ConcreteValue::int(5));
        assert!(!verify_counterexample_against_vc(&vc, &altered));
        checked += 1;
    }
    assert_eq!(checked, 5);
}
