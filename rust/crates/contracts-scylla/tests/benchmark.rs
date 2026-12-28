//! Reconstruct phase reports without running costly proofs or timed samples.

use contracts_scylla::{
    benchmark::{phase_summary, reconstruct, run},
    canonical_digest, io,
};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
};
use tempfile::tempdir;

fn trial(root: &Path, name: &str) -> Value {
    let suites: Value =
        serde_json::from_str(include_str!("../src/selection/scalars.json")).unwrap();
    let mut units = vec![];
    let mut rows = vec![];
    let mut hits = 0;
    for suite in suites.as_object().unwrap().values() {
        for law in suite.as_object().unwrap().values() {
            let function = law["function"].as_str().unwrap();
            if !function.starts_with("scylla::") {
                continue;
            }
            let id = format!("rustc:{}", units.len());
            let reused = name == "warm"
                || (name == "edit" && !function.starts_with("scylla::routing::sharding::"));
            hits += usize::from(reused);
            units.push(json!({
                "qualified_name":function, "target_id":id, "unit_fingerprint":id, "assumptions":[],
            }));
            rows.push(json!({
                "qualified_name":function, "target_id":id, "reused":reused, "outcome":"proved",
                "binding":{"unit_fingerprint":id,"external_assumptions":[],"qualified_name":function,"target_id":id},
                "evidence_stages":{"source_contract":{"status":"checked"},"source_to_model":{"status":"checked"}}
            }));
        }
    }
    let misses = units.len() - hits;
    let input = json!({
        "source_revision":"rev", "source_dirty":matches!(name,"edit"|"reference"),
        "profiles":[{"id":"rust-dev","units":units}]
    });
    let report = json!({
        "status":"proved", "proof_scope":"full", "inputs_fingerprint":canonical_digest(&input).unwrap(),
        "profiles":[{"id":"rust-dev","functions":rows}],
        "incremental":{"cache":{"hits":hits,"misses":misses},"metrics":{
            "total_wall_seconds":if name == "warm" { 1 } else { 20 },
            "evidence_hits":hits,"evidence_misses":misses
        }}
    });
    io::save(&root.join(name).join("shared-input.json"), &input).unwrap();
    io::save(&root.join(name).join("report.json"), &report).unwrap();
    report
}

#[test]
fn full_reuse_and_independent_reference_agree_despite_different_cache_metadata() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    for phase in ["cold", "warm", "edit", "reference"] {
        trial(root, phase);
        let summary = phase_summary(root, "rev", phase).unwrap();
        assert_eq!(
            summary["rechecked"].as_array().unwrap().len(),
            summary["misses"]
        );
        if phase == "warm" {
            assert_eq!(summary["misses"], 0);
        } else if phase == "edit" {
            assert!(summary["misses"].as_u64().unwrap() >= 2);
            assert!(summary["hits"].as_u64().unwrap() > 0);
        } else {
            assert_eq!(summary["hits"], 0);
        }
    }
    assert!(phase_summary(root, "other", "edit")
        .unwrap_err()
        .contains("stale"));
    assert!(phase_summary(root, "rev", "unknown").is_err());
}

#[test]
fn warm_and_reference_reject_substituted_evidence_and_different_inputs() {
    let temp = tempdir().unwrap();
    let root = temp.path();
    trial(root, "cold");
    trial(root, "edit");
    for phase in ["warm", "reference"] {
        let report = trial(root, phase);
        let path = root.join(phase).join("report.json");
        for (item, value, reason) in [
            (
                "/evidence_stages/source_contract/status",
                json!("unproved"),
                "did not check",
            ),
            (
                "/evidence_stages/source_to_model/status",
                json!("unproved"),
                "differ",
            ),
            (
                "/binding/external_assumptions",
                json!(["unchecked"]),
                "did not check",
            ),
            ("/binding/unit_fingerprint", json!("stale"), "did not check"),
            ("/outcome", json!("violated"), "did not check"),
        ] {
            let mut edited = report.clone();
            *edited["profiles"][0]["functions"][0]
                .pointer_mut(item)
                .unwrap() = value;
            io::save(&path, &edited).unwrap();
            assert!(phase_summary(root, "rev", phase)
                .unwrap_err()
                .contains(reason));
        }
        let mut changed = report.clone();
        changed["profiles"][0]["functions"][0]["counterevidence"] = json!("different");
        io::save(&path, &changed).unwrap();
        assert!(phase_summary(root, "rev", phase)
            .unwrap_err()
            .contains("differ"));

        let input_path = root.join(phase).join("shared-input.json");
        let mut input = io::read(&input_path).unwrap();
        input["source_root"] = json!("different");
        io::save(&input_path, &input).unwrap();
        let mut edited = report;
        edited["inputs_fingerprint"] = json!(canonical_digest(&input).unwrap());
        io::save(&path, &edited).unwrap();
        assert!(phase_summary(root, "rev", phase)
            .unwrap_err()
            .contains("differ"));
    }
}

#[test]
fn incomplete_or_reused_edited_targets_cannot_pass() {
    let temp = tempdir().unwrap();
    let root = temp.path();
    let report = trial(root, "edit");
    let path = root.join("edit/report.json");
    let mut missing = report.clone();
    missing["profiles"][0]["functions"]
        .as_array_mut()
        .unwrap()
        .pop();
    io::save(&path, &missing).unwrap();
    assert!(phase_summary(root, "rev", "edit")
        .unwrap_err()
        .contains("incomplete"));
    for suffix in ["::bias_token", "::Sharder::shard_of"] {
        let mut changed = report.clone();
        let functions = changed["profiles"][0]["functions"].as_array_mut().unwrap();
        let target = functions
            .iter_mut()
            .find(|f| f["qualified_name"].as_str().unwrap().ends_with(suffix))
            .unwrap();
        target["reused"] = json!(true);
        io::save(&path, &changed).unwrap();
        assert!(phase_summary(root, "rev", "edit")
            .unwrap_err()
            .contains("cache counts"));
        for (field, delta) in [("hits", 1), ("misses", -1)] {
            let count = changed["incremental"]["cache"][field].as_i64().unwrap() + delta;
            changed["incremental"]["cache"][field] = json!(count);
            changed["incremental"]["metrics"][format!("evidence_{field}")] = json!(count);
        }
        io::save(&path, &changed).unwrap();
        assert!(phase_summary(root, "rev", "edit")
            .unwrap_err()
            .contains("helper and caller"));
    }
}

#[test]
fn cold_and_reference_require_a_fresh_store_while_warm_reuses_every_result() {
    let temp = tempdir().unwrap();
    let root = temp.path();
    for name in ["cold", "reference", "warm"] {
        let mut report = trial(root, name);
        let rows = report["profiles"][0]["functions"].as_array_mut().unwrap();
        let hits = if name == "warm" { 0 } else { rows.len() };
        let misses = rows.len() - hits;
        for row in rows {
            row["reused"] = json!(name != "warm");
        }
        report["incremental"]["cache"] = json!({"hits":hits,"misses":misses});
        report["incremental"]["metrics"] = json!({"evidence_hits":hits,"evidence_misses":misses});
        io::save(&root.join(name).join("report.json"), &report).unwrap();
        let rejection = phase_summary(root, "rev", name).unwrap_err();
        assert!(rejection.contains(if name == "warm" {
            "lost evidence"
        } else {
            "unexpectedly reused proofs"
        }));
    }
}

#[test]
fn existing_or_external_output_is_never_modified() {
    let temp = tempdir().unwrap();
    let driver = temp.path();
    let prior = driver.join("build/check");
    fs::create_dir_all(&prior).unwrap();
    fs::write(prior.join("source"), "preserve").unwrap();
    assert!(run(driver, driver, &prior).is_err());
    assert_eq!(
        fs::read_to_string(prior.join("source")).unwrap(),
        "preserve"
    );
    let external = driver.join("build/../external");
    assert!(run(driver, driver, &external).is_err());
    assert!(!external.exists());
}

#[test]
#[ignore = "set SCYLLA_BENCHMARK_CHECK to a retained benchmark's build/check directory"]
fn retained() {
    let root = PathBuf::from(std::env::var_os("SCYLLA_BENCHMARK_CHECK").unwrap());
    let receipt = io::read(&root.join("benchmark.json")).unwrap();
    let revision = receipt["revision"].as_str().unwrap();
    for phase in ["cold", "warm", "edit", "reference"] {
        let metrics = phase_summary(&root, revision, phase).unwrap();
        assert_eq!(metrics, receipt["phases"][phase]);
    }
}

#[test]
fn summary_must_match_every_independently_read_phase() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut summary = json!({"phases":{}});
    for phase in ["cold", "warm", "edit", "reference"] {
        trial(root, phase);
        summary["phases"][phase] = phase_summary(root, "rev", phase).unwrap();
    }
    io::save(&root.join("benchmark.json"), &summary).unwrap();
    assert_eq!(reconstruct(root, "rev").unwrap(), summary);
    summary["phases"]["edit"]["rechecked"] = json!([]);
    io::save(&root.join("benchmark.json"), &summary).unwrap();
    assert!(reconstruct(root, "rev").is_err());
}
