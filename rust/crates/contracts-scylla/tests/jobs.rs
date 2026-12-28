use contracts_scylla::{
    canonical_digest, digest, gate, io,
    plan::{plan, FULL},
    runner,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{collections::BTreeSet, fs, path::PathBuf};

#[test]
fn one_plan_per_suite() {
    for name in FULL.into_iter().chain(["source"]) {
        let job = plan(name).unwrap();
        let unique: BTreeSet<_> = job.stages.iter().map(|(name, _)| *name).collect();
        assert_eq!(job.stages.len(), unique.len());
        assert!(!unique.is_empty());
        if matches!(name, "source" | "full") {
            assert_eq!(unique.contains("ledger-all"), name == "full");
            assert!(unique.contains("registration") && unique.contains("ledger"));
        }
    }
    assert!(plan("some").is_err());
}

#[test]
fn duplicates_never_collapse_and_wide_numbers_are_lossless() {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("receipt.json");
    fs::write(&path, br#"{"a":[{"ok":false,"\u006fk":true}]}"#).unwrap();
    assert!(io::read(&path).unwrap_err().contains("duplicate JSON key"));
    let input = r#"{"😃":[1e-7,18446744073709551616],"a":true}"#;
    fs::write(&path, input).unwrap();
    let data = io::read(&path).unwrap();
    let expected = r#"{"a": true, "\ud83d\ude03": [1e-07, 18446744073709551616]}"#;
    assert_eq!(
        digest(&data).unwrap(),
        hex::encode(Sha256::digest(expected))
    );
    assert_eq!(
        canonical_digest(&data).unwrap(),
        hex::encode(Sha256::digest(expected.replace(' ', "")))
    );
}

#[test]
#[ignore = "requires a completed job checkout with retained proof files"]
fn retained_selection() {
    let driver = PathBuf::from(std::env::var_os("SCYLLA_JOB_ROOT").unwrap());
    let name = std::env::var("SCYLLA_JOB").unwrap();
    let receipt = io::read(&driver.join(format!("build/receipts/{name}.json"))).unwrap();
    let result = runner::reconstruct(&driver, &name, &receipt["identity"]).unwrap();
    let expected = &receipt["selection"];
    for (key, value) in expected.as_object().unwrap() {
        assert_eq!(
            digest(&result[key]).unwrap(),
            digest(value).unwrap(),
            "changed {key}"
        );
    }
    assert_eq!(&result, expected);
}

fn benchmark() -> Value {
    let plan = plan("benchmark").unwrap();
    let mut selection: Value =
        serde_json::from_str(include_str!("fixtures/replay/benchmark.json")).unwrap();
    selection["revision"] = json!("a");
    selection["cargo_lock_sha256"] = json!("b");
    json!({"identity":{"driver":"a","lock":"b","run_id":"1"},"job":"benchmark","passed":true,
        "budget_seconds":plan.seconds,"seconds":25,
        "stages":{"costs":{"command":plan.stages[0].1,"exit_code":0,"seconds":24,"log":"costs.log",
            "log_sha256":"c".repeat(64),"peak_process_kib":1,"minimum_free_bytes":20,"initial_free_bytes":30}},
        "selection":selection,"selection_sha256":digest(&selection).unwrap()})
}

#[test]
fn mismatched_or_failed_attempts_are_ineligible() {
    let root = tempfile::tempdir().unwrap();
    let original = benchmark();
    let validate = |r: &Value| gate::validate(root.path(), "benchmark", r, &original["identity"]);
    validate(&original).unwrap();
    for (key, value) in [
        ("/identity/run_id", json!("2")),
        ("/passed", json!(false)),
        ("/seconds", json!(2)),
        ("/budget_seconds", json!(1)),
        ("/stages/costs/command", json!("echo")),
        ("/stages/costs/exit_code", json!(124)),
        ("/stages/costs/log_sha256", json!("")),
        ("/stages/costs/peak_process_kib", json!(0)),
        ("/stages/costs/minimum_free_bytes", json!(45)),
        ("/selection/revision", json!("c")),
        ("/selection/phases/edit/hits", json!(0)),
        ("/selection/phases/warm/rechecked", json!(["changed"])),
        ("/selection/phases/cold", Value::Null),
        ("/selection/phases/reference/evidence_misses", json!(0)),
        ("/selection/stable/observations/2/annotated", json!(true)),
        ("/selection/stable/runtime/annotated_ns", json!([])),
        ("/selection/scope", json!("other")),
        ("/selection/cargo_lock_sha256", json!("d")),
        ("/selection_sha256", json!("stale")),
    ] {
        let mut result = original.clone();
        *result.pointer_mut(key).unwrap() = value;
        if key.starts_with("/selection/") {
            result["selection_sha256"] = json!(digest(&result["selection"]).unwrap())
        }
        assert!(validate(&result).is_err(), "{key}");
    }
    io::save(
        &root.path().join("build/receipts/benchmark.json"),
        &original,
    )
    .unwrap();
    for scope in ["source", "full"] {
        let report = gate::consolidate(root.path(), scope, &original["identity"]).unwrap();
        assert_eq!(report["selected_passed"], false);
        assert_eq!(report["whole_driver"], "tool-error");
        assert!(gate::markdown(&report).contains("Blockers"));
        if scope == "source" {
            assert!(report["errors"].to_string().contains("unexpected receipt"));
        }
    }
}
