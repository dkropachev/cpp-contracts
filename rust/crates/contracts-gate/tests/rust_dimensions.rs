#[path = "support/dimensions.rs"]
mod dimensions;

use contracts_verify::VerificationReceipt;

#[test]
#[ignore = "set CONTRACTS_RUST_REPORT to an unfiltered production report with polling and postcondition proofs"]
fn reconcile_dimensions_and_reject_cross_obligation_receipts() {
    let path = std::env::var_os("CONTRACTS_RUST_REPORT").unwrap();
    let report: VerificationReceipt =
        serde_json::from_reader(std::fs::File::open(path).unwrap()).unwrap();
    dimensions::check(report);
}
