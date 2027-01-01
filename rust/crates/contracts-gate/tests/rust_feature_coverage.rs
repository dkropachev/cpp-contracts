//! Exercise the actual feature inventory without constructing proof fixtures.
use contracts_gate::scorecard::rust::feature_coverage;
use contracts_verify::VerificationReceipt;

#[test]
#[ignore = "requires CONTRACTS_RUST_FEATURE_REPORT from a fresh multi-cell Cargo shard"]
fn feature_targets_stay_in_their_own_build() {
    let path = std::env::var_os("CONTRACTS_RUST_FEATURE_REPORT").unwrap();
    let mut report: VerificationReceipt =
        serde_json::from_reader(std::fs::File::open(path).unwrap()).unwrap();
    let cells = feature_coverage(&report).unwrap();
    assert!(cells.len() > 1);
    assert_eq!(
        cells.iter().map(|c| c.target_count).sum::<usize>(),
        report.target_count
    );
    for cell in cells {
        let n = cell.target_count;
        assert_eq!(cell.specifications.total_targets, n);
        for dimension in [
            cell.counts.safety,
            cell.counts.functional,
            cell.counts.progress,
            cell.counts.specification_adequacy,
            cell.counts.executable_preservation,
        ] {
            assert_eq!(
                dimension.proved + dimension.conditional + dimension.outstanding,
                n
            );
        }
    }

    let reject = |r: &mut VerificationReceipt| {
        r.receipt_sha256 = r.compute_sha256().unwrap();
        r.verify_integrity().unwrap();
        assert!(feature_coverage(r).is_err());
    };
    let build = report
        .rust_builds
        .iter()
        .position(|b| b.target_ids.len() > 1)
        .unwrap();
    report.rust_builds[build].target_ids.swap(0, 1);
    reject(&mut report);
    report.rust_builds[build].target_ids.swap(0, 1);
    let annotation = report.rust_builds[build].annotations.pop().unwrap();
    reject(&mut report);
    report.rust_builds[build].annotations.push(annotation);
    report.rust_builds[build].delegations.pop();
    reject(&mut report);
}
