//! Reconstruct the retained kernel checks without an AnTT installation.

use contracts_scylla::{
    canonical_digest,
    io::{save, sha256},
    selection::evidence::{project, reconstruct},
};
use serde_json::{json, Value};
use std::fs;
use tempfile::{tempdir, TempDir};

fn fixture(model: bool) -> (TempDir, Value) {
    let dir = tempdir().unwrap();
    let folder = dir.path();
    fs::create_dir(folder.join("src")).unwrap();
    let mut files = vec!["antt-project.json", "src/Lib.antt", "src/Temporal.antt"];
    if !model {
        files.extend(["spec.json", "src/Transfer.antt"]);
    }
    let mut generated = json!({});
    for file in files {
        fs::write(folder.join(file), "{}").unwrap();
        generated[file] = json!(sha256(&folder.join(file)).unwrap());
    }
    let binding = json!({"package":"fixture"});
    let mut report = json!({
        "passed":true,"kind":if model {"temporal-model"} else {"rust-async-transfer"},
        "binding":binding,"fingerprint":canonical_digest(&binding).unwrap(),
        "claims":[{"theorem":"service","countermodels":{"stall":"blocked"}}],
        "generated":generated,"kernels":{}
    });
    for name in if model {
        ["service", "blocked"]
    } else {
        ["new", "proved"]
    } {
        let mode = if model { "both" } else { name };
        let lines = if model {
            "kernel: new\nkernel: proved".to_owned()
        } else {
            format!("kernel: {name}")
        };
        let log = folder.join(format!("{name}.log"));
        fs::write(&log, format!("{lines}\npassed\n")).unwrap();
        report["kernels"][name] = json!({
            "command":["antt-core","--kernel",mode],"status":"checked","exit_code":0,
            "log":format!("/original/folder/{name}.log"),"log_sha256":sha256(&log).unwrap()
        });
    }
    save(&folder.join("report.json"), &report).unwrap();
    (dir, report)
}

#[test]
fn reports_bind_inputs_and_both_source_kernels() {
    let (dir, report) = fixture(false);
    let path = dir.path();
    assert_eq!(project(path).unwrap(), report);
    fs::write(path.join("spec.json"), "{\"changed\":true}").unwrap();
    assert!(project(path).unwrap_err().contains("altered proof input"));
    fs::write(path.join("spec.json"), "{}").unwrap();

    for key in ["new", "proved"] {
        let mut missing = report.clone();
        missing["kernels"].as_object_mut().unwrap().remove(key);
        save(&path.join("report.json"), &missing).unwrap();
        assert!(project(path).unwrap_err().contains("missing source kernel"));
    }
    let mut missing = report.clone();
    missing["generated"]
        .as_object_mut()
        .unwrap()
        .remove("spec.json");
    save(&path.join("report.json"), &missing).unwrap();
    assert!(project(path).unwrap_err().contains("missing proof input"));

    let mut stale = report.clone();
    stale["binding"]["package"] = json!("other");
    save(&path.join("report.json"), &stale).unwrap();
    assert!(project(path).unwrap_err().contains("incomplete proof"));
}

#[test]
fn model_controls_need_actual_joint_kernel_logs() {
    let (dir, report) = fixture(true);
    let path = dir.path();
    assert_eq!(project(path).unwrap(), report);
    let mut omitted = report.clone();
    omitted["kernels"]
        .as_object_mut()
        .unwrap()
        .remove("blocked");
    save(&path.join("report.json"), &omitted).unwrap();
    assert!(project(path)
        .unwrap_err()
        .contains("missing model claim or control"));

    let mut substituted = report.clone();
    substituted["kernels"]["blocked"] = report["kernels"]["service"].clone();
    save(&path.join("report.json"), &substituted).unwrap();
    assert!(project(path).unwrap_err().contains("wrong kernel log"));

    let mut missing = report.clone();
    let log = path.join("blocked.log");
    fs::write(&log, "kernel: new\npassed\n").unwrap();
    missing["kernels"]["blocked"]["log_sha256"] = json!(sha256(&log).unwrap());
    save(&path.join("report.json"), &missing).unwrap();
    assert!(project(path).unwrap_err().contains("incomplete replay"));
}

#[test]
fn worker_requires_matching_scope_revision_and_tls_configurations() {
    let dir = tempdir().unwrap();
    let summary = json!({"passed":true,"source_revision":"a","verifier_revision":"b",
                       "scope":"source-contracts","coverage":{"source_dirty":false}});
    save(&dir.path().join("summary.json"), &summary).unwrap();
    let reconstruct =
        |r: &str, v: &str, full| reconstruct(dir.path(), r, v, full, &json!({})).unwrap_err();
    for (r, v, f) in [("x", "b", false), ("a", "c", false), ("a", "b", true)] {
        assert!(reconstruct(r, v, f).contains("stale selected source"));
    }
    save(
        &dir.path().join("setup/summary.json"),
        &json!({"revision":"a","configurations":["default"]}),
    )
    .unwrap();
    assert!(reconstruct("a", "b", false).contains("missing TLS"));
}
