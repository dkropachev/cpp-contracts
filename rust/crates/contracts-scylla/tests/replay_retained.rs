//! These tests consume both real proof packages, including the large profile manifests.
//! Set SCYLLA_REPLAY_BUILD to the build directory containing check/ and receipts/.
use contracts_scylla::replay::request_summary;
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
#[ignore = "requires a retained driver matrix build"]
fn reconstruct_from_real_packages() {
    let build = PathBuf::from(std::env::var_os("SCYLLA_REPLAY_BUILD").unwrap());
    let receipt = read(&build.join("receipts/matrix.json"));
    let row = request_summary(&build.join("check"), &receipt["identity"]).unwrap();
    if receipt["passed"] == true {
        assert_eq!(receipt["selection"]["request_replay"], row);
    }
    assert_eq!(row["sources"], 71);
    assert_eq!(row["digests"]["empty"], row["digests"]["primed"]);
}

#[test]
#[ignore = "requires a retained driver matrix build"]
fn controls_leave_the_real_receipts_unchanged() {
    let build = PathBuf::from(std::env::var_os("SCYLLA_REPLAY_BUILD").unwrap());
    let binding = &read(&build.join("receipts/matrix.json"))["identity"];
    let check = build.join("check");
    let primed = check.join("primed");
    let hashes = || {
        [
            "inputs.json",
            "replay.json",
            "progress/send_request/spec.json",
            "progress/send_request/transfer/new.log",
            "progress/send_request/transfer/proved.log",
        ]
        .map(|name| contracts_scylla::io::sha256(&primed.join(name)).unwrap())
    };
    let before = hashes();
    contracts_scylla::replay::controls(&check, binding).unwrap();
    assert_eq!(hashes(), before);
}
