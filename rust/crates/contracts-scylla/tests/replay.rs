//! Projections of the driver's pinned matrix and loaded CI receipts.
//! Only fields consumed by these gates are retained. The recorded request
//! digests were produced by the original gate, independent of this serializer.

use contracts_scylla::{
    digest,
    replay::{validate_benchmark, validate_loaded, validate_request},
};
use serde_json::{json, Value};

fn request() -> Value {
    serde_json::from_str(include_str!("fixtures/replay/request.json")).unwrap()
}

fn rehash(row: &mut Value) {
    let sum = digest(
        &json!({"premises": row["premises"], "omitted":row["omitted"],
        "sources":row["sources"], "certificate":row["certificate"]}),
    )
    .unwrap();
    row["digests"] = json!({"empty":sum,"primed":sum});
}

#[test]
fn requires_the_recorded_request_scope_and_both_receipts() {
    let row = request();
    validate_request(&row).unwrap();
    for (key, bad) in [
        ("sources", json!(70)),
        ("sources", json!(71.0)),
        ("justice", json!(8)),
        ("profiles", json!(["dev", "release"])),
        ("status", json!("checked")),
        ("model_validity", json!("diagnostic")),
        ("source_correspondence", json!("unproved")),
        ("certificate", json!("a".repeat(63))),
    ] {
        let mut changed = row.clone();
        changed[key] = bad;
        rehash(&mut changed);
        assert!(validate_request(&changed).is_err(), "{key}");
    }
    for stage in ["empty", "primed"] {
        let mut changed = row.clone();
        changed["receipts"][stage] = json!("substitution");
        assert!(validate_request(&changed).is_err());
        let mut changed = row.clone();
        changed["digests"].as_object_mut().unwrap().remove(stage);
        assert!(validate_request(&changed).is_err());
    }
}

#[test]
fn rehashing_cannot_weaken_a_premise_or_delete_a_control() {
    let row = request();
    assert_eq!(row["premises"].as_object().unwrap().len(), 24);
    assert_eq!(row["omitted"].as_object().unwrap().len(), 9);
    for key in row["premises"].as_object().unwrap().keys() {
        let mut changed = row.clone();
        changed["premises"][key]["statement"] = json!("might occur");
        rehash(&mut changed);
        assert!(validate_request(&changed).is_err(), "{key}");
    }
    for key in row["omitted"].as_object().unwrap().keys() {
        let mut changed = row.clone();
        changed["omitted"].as_object_mut().unwrap().remove(key);
        rehash(&mut changed);
        assert!(validate_request(&changed).is_err(), "{key}");
        for (field, value) in [
            ("status", json!("checked")),
            ("cycle", json!([])),
            ("cycle", json!([["s", "poll", "t"]])),
            ("justice", json!([key])),
        ] {
            let mut changed = row.clone();
            changed["omitted"][key][field] = value;
            rehash(&mut changed);
            assert!(validate_request(&changed).is_err(), "{key}/{field}");
        }
    }
}

fn loaded() -> Value {
    serde_json::from_str(include_str!("fixtures/replay/loaded.json")).unwrap()
}

#[test]
fn all_four_loaded_cells_require_independent_matching_replay() {
    let fixture = loaded();
    let selected = &fixture["selected"];
    let binding = &fixture["binding"];
    validate_loaded(selected, binding).unwrap();
    for key in selected["builds"].as_object().unwrap().keys() {
        for stage in ["empty", "primed"] {
            for index in 0..2 {
                for (field, bad) in [
                    ("premises", json!([])),
                    ("runtime_obligations", json!({})),
                    ("executable", json!("checked")),
                    ("roots", json!(0)),
                    ("checked", json!({"variants":[0,1]})),
                ] {
                    let mut changed = selected.clone();
                    changed["builds"][key][stage]["cells"][index][field] = bad;
                    assert!(
                        validate_loaded(&changed, binding).is_err(),
                        "{stage}/{index}/{field}"
                    );
                }
                for field in ["revision", "verifier", "cache", "profile", "request"] {
                    let mut changed = selected.clone();
                    changed["builds"][key][stage]["cells"][index]["build"][field] =
                        json!("changed");
                    assert!(
                        validate_loaded(&changed, binding).is_err(),
                        "{stage}/{index}/{field}"
                    );
                }
            }
        }
    }
}

#[test]
fn loaded_totals_and_authority_cannot_expand_or_drop_a_profile() {
    let fixture = loaded();
    let selected = &fixture["selected"];
    let binding = &fixture["binding"];
    for (key, bad) in [
        ("complete", json!(true)),
        ("selected_cells", json!(3)),
        ("whole_executable", json!("proved")),
        ("transferred", json!(1)),
        ("missing_cells", json!(0)),
        ("requests", json!([])),
        ("roots", json!(0)),
    ] {
        let mut changed = selected.clone();
        changed[key] = bad;
        assert!(validate_loaded(&changed, binding).is_err(), "{key}");
    }
    let mut changed = selected.clone();
    let pair = changed["builds"]
        .as_object_mut()
        .unwrap()
        .values_mut()
        .next()
        .unwrap();
    for stage in ["empty", "primed"] {
        pair[stage]["cells"][0] = pair[stage]["cells"][1].clone();
    }
    assert!(validate_loaded(&changed, binding).is_err());
    let mut changed = selected.clone();
    changed["space"]["requests"] = json!(u64::MAX);
    assert!(validate_loaded(&changed, binding).is_err());
}

#[test]
fn benchmark_requires_both_incremental_checks_and_runtime_samples() {
    let observed: Value =
        serde_json::from_str(include_str!("fixtures/replay/benchmark.json")).unwrap();
    validate_benchmark(&observed).unwrap();
    for key in [
        "warm_matches_cold",
        "edit_matches_fresh_verification",
        "stable",
    ] {
        let mut bad = observed.clone();
        bad[key] = json!(false);
        assert!(validate_benchmark(&bad).is_err(), "{key}");
    }
    for value in [json!(null), json!(0), json!(-1), json!("1")] {
        let mut bad = observed.clone();
        bad["stable"]["runtime"]["calls_per_sample"] = value;
        assert!(validate_benchmark(&bad).is_err());
    }
}

#[test]
fn changed_loaded_packages_and_conditions_are_rejected() {
    let fixture = loaded();
    let matrix = &fixture["selected"];
    let identity = &fixture["binding"];
    validate_loaded(matrix, identity).unwrap();
    let key = matrix["builds"].as_object().unwrap().keys().next().unwrap();
    for field in [
        "dynamic",
        "runtime_obligations",
        "premises",
        "instances",
        "checked",
    ] {
        let mut changed = matrix.clone();
        changed["builds"][key]["primed"]["cells"][1][field] = Value::Null;
        assert!(validate_loaded(&changed, identity).is_err(), "{field}");
    }
    let mut changed = matrix.clone();
    for stage in ["empty", "primed"] {
        changed["builds"][key][stage]["cells"][0]["premises"][0] =
            serde_json::json!("different premise");
    }
    assert!(validate_loaded(&changed, identity).is_err());
    for file in ["proof/proved.log", "image/session", "entries.json"] {
        let mut changed = matrix.clone();
        let name = format!("{key}/primed/dev/{file}");
        changed["files"]
            .as_object_mut()
            .unwrap()
            .remove(&name)
            .unwrap();
        assert!(validate_loaded(&changed, identity).is_err(), "{file}");
    }
}
