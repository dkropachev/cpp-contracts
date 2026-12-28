//! Real dual-kernel container integration tests for `contracts-verify`.
//!
//! Executes ALL 22 verification domains (`verification/*`, `lifetime/*`,
//! `asynchronous/*`, `preservation/*`) AND the complete 12-case negative-control
//! `MutationSuite` against REAL `antt` + REAL `antt-core --kernel both` (zero
//! axioms, zero holes).

use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_schema::ProofStatus;
use contracts_verify::{
    DomainFamily, MutationSuite, VerificationDomain, VerificationEngine,
};

fn discover_or_skip() -> Option<AnTTToolchain> {
    match AnTTToolchain::discover() {
        Ok(tc) => Some(tc),
        Err(err) => {
            if std::env::var("ANTT_REQUIRE_REAL_TOOLS").as_deref() == Ok("1") {
                panic!("ANTT_REQUIRE_REAL_TOOLS=1 set, but real AnTT tools not found: {err}");
            }
            eprintln!("skipping real-container verify test on host without antt/antt-core: {err}");
            None
        }
    }
}

#[test]
fn real_dual_kernel_verifies_all_22_domains_and_kills_all_12_mutants() {
    let Some(toolchain) = discover_or_skip() else {
        return;
    };
    let engine = VerificationEngine::new(AnTTRunner::new(toolchain));

    // 1. Run ALL 22 domains across verification/*, lifetime/*, asynchronous/*, preservation/*.
    let receipt = engine
        .verify_suite("all", "container-dual-kernel", None)
        .expect("all 22 domains must execute cleanly against real antt + antt-core --kernel both");
    assert!(receipt.verify_integrity().is_ok());
    assert!(
        receipt.passed(),
        "expected all 22 domains to pass dual-kernel verification:\n{}",
        receipt.to_human_text()
    );
    assert_eq!(receipt.target_count, 22);
    assert_eq!(receipt.violated_count, 0);
    assert_eq!(receipt.tool_error_count, 0);
    assert_eq!(receipt.overall_status, ProofStatus::Conditional);

    for v in &receipt.verdicts {
        assert!(!v.progress.discharged_by_safety);
        let antt_receipt = v
            .antt_receipt
            .as_ref()
            .unwrap_or_else(|| panic!("missing AnTTReceipt for {}", v.target_id));
        assert!(antt_receipt.verify_integrity().is_ok());
        assert!(!antt_receipt.allow_axioms_used);
        assert!(!antt_receipt.allow_holes_used);
        assert!(antt_receipt.dual_kernel.saw_kernel_new);
        assert!(antt_receipt.dual_kernel.saw_kernel_proved);
        assert!(antt_receipt.dual_kernel.terminal_passed);
        assert!(antt_receipt.dual_kernel.axioms_none_count >= 1);

        if v.domain == VerificationDomain::External {
            assert_eq!(v.proof_status, ProofStatus::Conditional);
        } else if v.domain == VerificationDomain::AsyncConditionalProgress {
            assert_eq!(v.proof_status, ProofStatus::Conditional);
            assert_eq!(v.progress.outcome, ProofStatus::Conditional);
        } else if v.family == DomainFamily::Asynchronous {
            assert_eq!(v.proof_status, ProofStatus::Proved);
            assert_eq!(v.progress.outcome, ProofStatus::Unproved);
        } else {
            assert_eq!(v.proof_status, ProofStatus::Proved);
        }
    }

    // 2. Run the full 12-mutant negative-control MutationSuite against real dual-kernel AnTT!
    let mut_report = MutationSuite::default()
        .run(&engine)
        .expect("mutation suite must execute cleanly");
    assert!(mut_report.verify_integrity().is_ok());
    assert!(
        mut_report.passed,
        "every single negative control MUST fail closed against real AnTT:\n{}",
        mut_report.to_human_text()
    );
    assert_eq!(mut_report.total_count, 12);
    assert_eq!(mut_report.killed_count, 12);
    assert_eq!(mut_report.survived_count, 0);
}
