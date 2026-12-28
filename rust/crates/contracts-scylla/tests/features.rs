//! Decoder controls use the eight request keys recorded by the driver worker,
//! independently of the Rust selector and its canonical JSON serializer.

use contracts_scylla::features::{requests, validate};
use serde_json::{json, Value};
use std::fs;
use tempfile::{tempdir, TempDir};

const VINT: &str = "scylla_cql_core::frame::types::vint_flags";
const ZIG_ZAG: &str = "scylla_cql_core::frame::types::zig_zag_decode";

fn driver() -> TempDir {
    let root = tempdir().unwrap();
    for package in ["scylla", "scylla-cql", "scylla-cql-core", "scylla-macros"] {
        let path = root.path().join(package);
        fs::create_dir(&path).unwrap();
        let mut cargo = format!("[package]\nname = \"{package}\"\n");
        if package != "scylla-macros" {
            cargo.push_str("[features]\nunstable-python-rs = []\n");
            for feature in [
                "bigdecimal-04",
                "chrono-04",
                "full-serialization",
                "num-bigint-03",
                "num-bigint-04",
                "secrecy-08",
                "secrecy-10",
                "serde",
                "time-03",
            ] {
                cargo.push_str(&format!("{feature} = []\n"));
            }
        }
        if package == "scylla" {
            for feature in [
                "default",
                "metrics",
                "openssl-010",
                "rustls-023",
                "unstable-client-routes",
                "unstable-cpp-rs",
                "unstable-csharp-rs",
                "unstable-host-listener",
                "unstable-nodejs-rs",
                "unstable-reconnect-policy",
                "unstable-strong-consistency",
                "unstable-testing",
            ] {
                cargo.push_str(&format!("{feature} = []\n"));
            }
        }
        fs::write(path.join("Cargo.toml"), cargo).unwrap();
    }
    root
}

fn recorded() -> Vec<Value> {
    serde_json::from_str(include_str!("fixtures/features/requests.json")).unwrap()
}

fn matrix() -> Value {
    let recorded = recorded();
    let premises = json!([
        "Pinned rustc and typed MIR lowering, including panic and overflow configuration.",
        "Pinned core arithmetic, Option, Result, panic and drop semantics.",
        "Global allocator reports failure or returns valid storage. Box failure terminates.",
        "Byte containers have exclusive ownership and non-panicking deallocation."
    ]);
    let claims = json!({
        VINT: {"mode": "safe", "theorem": "exits.allExits0", "witness": [8]},
        ZIG_ZAG: {"mode": "safe", "theorem": "exits.allExits1", "witness": [1u64 << 63]},
    });
    let mut default = claims.clone();
    for claim in default.as_object_mut().unwrap().values_mut() {
        claim["source_correspondence"] = json!("replayed");
        claim["status"] = json!("checked");
        claim["model_validity"] = json!("checked");
        claim["premises"] = premises.clone();
    }
    let mut builds = Vec::new();
    for profile in ["dev", "release"] {
        for (i, row) in recorded.iter().enumerate() {
            let key = row["key"].as_str().unwrap();
            let class = if i < 3 { 0 } else { i };
            builds.push(json!({
                "profile": profile, "request": row["request"], "outcome": "conditional",
                "receipt": format!("features/{key}/{profile}/report.json"),
                "class_id": format!("{profile}-{class}"), "manifest": format!("{profile}-{i}"),
                "claims": claims, "premises": premises,
            }));
        }
    }
    json!({
        "space": {"axes": recorded[7]["request"]["features"], "requests": 1u64 << 32},
        "equivalent_default_decoders": true, "whole_driver": "unproved",
        "unexamined_requests": (1u64 << 32) - 8,
        "checked_classes": {"dev": 6, "release": 6},
        "builds": builds, "default": {"dev": default, "release": default},
    })
}

fn rejects(reason: &str, change: impl FnOnce(&mut Value)) {
    let root = driver();
    let mut data = matrix();
    change(&mut data);
    let error = validate(root.path(), &data).unwrap_err();
    assert!(error.contains(reason), "{error}");
}

#[test]
fn exact_requests_including_three_default_spellings() {
    let root = driver();
    let mut data = matrix();
    let expected = Value::Array(
        recorded()
            .into_iter()
            .map(|r| r["request"].clone())
            .collect(),
    );
    assert_eq!(requests(root.path(), &data["space"]).unwrap(), expected);
    data["builds"].as_array_mut().unwrap().reverse();
    validate(root.path(), &data).unwrap();
}

#[test]
fn domain_is_checked_against_the_checkout() {
    rejects("stable Cargo domain", |m| {
        m["space"]["axes"].as_array_mut().unwrap().remove(0);
        m["space"]["requests"] = json!(1u64 << 31);
    });
    let root = driver();
    let path = root.path().join("scylla/Cargo.toml");
    let changed = fs::read_to_string(&path)
        .unwrap()
        .replace("unstable-testing = []", "");
    fs::write(path, changed).unwrap();
    assert!(requests(root.path(), &matrix()["space"]).is_err());
}

#[test]
fn adjusted_totals_cannot_hide_a_missing_tls_request() {
    rejects("unexamined", |m| {
        m["builds"]
            .as_array_mut()
            .unwrap()
            .retain(|row| row["request"]["features"] != json!(["scylla/rustls-023"]));
        m["unexamined_requests"] = json!((1u64 << 32) - 7);
        m["checked_classes"] = json!({"dev": 5, "release": 5});
    });
}

#[test]
fn every_profile_requires_its_own_certificate() {
    for i in 0..16 {
        rejects("missing feature certificate", |m| {
            m["builds"].as_array_mut().unwrap().remove(i);
        });
    }
}

#[test]
fn duplicate_and_unexpected_request() {
    for request in [
        json!({"defaults": true, "features": []}),
        json!({"defaults": false, "features": ["scylla/metrics"]}),
    ] {
        rejects("decoder requests", |m| m["builds"][5]["request"] = request);
    }
}

#[test]
fn only_default_spellings_can_share_a_class_in_each_profile() {
    rejects("conflicting", |m| {
        m["builds"][1]["class_id"] = json!("other");
        m["checked_classes"]["dev"] = json!(7);
    });
    for other in [4, 11] {
        rejects("class grouping", |m| {
            m["builds"][3]["class_id"] = m["builds"][other]["class_id"].clone()
        });
    }
    rejects("class grouping", |m| m["checked_classes"]["dev"] = json!(5));
}

#[test]
fn independent_evidence_and_decoder_identity() {
    for field in ["manifest", "receipt"] {
        rejects("feature certificate", |m| {
            m["builds"][4][field] = m["builds"][3][field].clone()
        });
    }
    rejects("feature certificate", |m| {
        let claims = m["builds"][15]["claims"].as_object_mut().unwrap();
        let claim = claims.remove(VINT).unwrap();
        claims.insert("unrelated".into(), claim);
    });
}

#[test]
fn safe_witness_and_theorem_are_fixed() {
    for (field, value) in [
        ("mode", json!("unsafe")),
        ("theorem", json!("another")),
        ("witness", json!([0])),
    ] {
        rejects("decoder law", |m| {
            m["builds"][15]["claims"][VINT][field] = value
        });
    }
    rejects("decoder law", |m| {
        m["builds"][15]["claims"][ZIG_ZAG]["witness"] = json!([(1u64 << 63) + 1])
    });
}

#[test]
fn consistent_changes_to_every_certificate_are_detected() {
    for changed_theorem in [true, false] {
        rejects("decoder law or premises", |m| {
            for row in m["builds"].as_array_mut().unwrap() {
                if changed_theorem {
                    row["claims"][VINT]["theorem"] = json!("another");
                } else {
                    row["premises"] = json!(["weaker"]);
                }
            }
            for profile in ["dev", "release"] {
                if changed_theorem {
                    m["default"][profile][VINT]["theorem"] = json!("another");
                } else {
                    for name in [VINT, ZIG_ZAG] {
                        m["default"][profile][name]["premises"] = json!(["weaker"]);
                    }
                }
            }
        });
    }
}

#[test]
fn default_replay_and_conditional_premises_are_required() {
    rejects("disagree", |m| {
        m["equivalent_default_decoders"] = json!(false)
    });
    rejects("premises", |m| {
        m["builds"][15]["premises"] = json!(["weaker"])
    });
    rejects("decoder law", |m| {
        m["default"]["dev"][VINT]["source_correspondence"] = json!("missing")
    });
    rejects("decoder law", |m| {
        m["default"]["release"][ZIG_ZAG]["model_validity"] = json!("pending")
    });
}
