//! Point SCYLLA_REPLAY_BUILD at a completed matrix job's driver/build directory.
//! The two tests run without writing to the receipt or compiler captures.

use contracts_scylla::{digest, features, io};
use serde_json::json;
use std::{env, fs, path::PathBuf};

fn build() -> PathBuf {
    PathBuf::from(env::var_os("SCYLLA_REPLAY_BUILD").expect("missing SCYLLA_REPLAY_BUILD"))
}

#[test]
#[ignore = "requires a completed matrix job with retained compiler and proof evidence"]
fn reconstruct_the_original_decoder_selection() {
    let build = build();
    let receipt = io::read(&build.join("receipts/matrix.json")).unwrap();
    assert_eq!(receipt["job"], "matrix");
    assert_eq!(receipt["passed"], true);
    let revision = receipt["identity"]["driver"].as_str().unwrap();
    let mut original = receipt["selection"].clone();
    assert_eq!(receipt["selection_sha256"], digest(&original).unwrap());
    // The live request has its own independent retained replay test.
    original
        .as_object_mut()
        .unwrap()
        .remove("request_replay")
        .unwrap();
    let selected =
        features::summarize(build.parent().unwrap(), &build.join("check"), revision).unwrap();
    assert_eq!(selected, original);
}

#[test]
#[ignore = "requires both retained feature matrices and dependency partitions"]
fn changed_replays_cannot_supply_a_successful_selection() {
    let build = build();
    let driver = build.parent().unwrap();
    let receipt = io::read(&build.join("receipts/matrix.json")).unwrap();
    let revision = receipt["identity"]["driver"].as_str().unwrap();
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    for file in [
        "features/matrix.json",
        "features-replay/matrix.json",
        "partition/partition.json",
        "partition-replay/partition.json",
    ] {
        let dest = root.join(file);
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::copy(build.join("check").join(file), dest).unwrap();
    }
    let rejection = || features::summarize(driver, root, revision).unwrap_err();
    let replay = root.join("features-replay/matrix.json");
    let mut matrix = io::read(&replay).unwrap();
    matrix["checked_classes"]["release"] = json!(1);
    io::save(&replay, &matrix).unwrap();
    assert_eq!(rejection(), "feature matrix differs from successful replay");
    fs::copy(build.join("check/features-replay/matrix.json"), replay).unwrap();
    let replay = root.join("partition-replay/partition.json");
    let mut partition = io::read(&replay).unwrap();
    partition["profiles"]["dev"]["probes"]
        .as_array_mut()
        .unwrap()
        .pop();
    io::save(&replay, &partition).unwrap();
    assert_eq!(rejection(), "feature partition differs from replay");
    // Matching copies do not suffice if an unselected local probe vanished.
    io::save(&root.join("partition/partition.json"), &partition).unwrap();
    assert_eq!(rejection(), "incomplete Cargo feature partition");
}
