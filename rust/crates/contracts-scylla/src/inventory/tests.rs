use super::rows::reconcile;
use crate::canonical_digest;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::fs;

struct Fixture {
    profile: Value,
    specs: Value,
    summary: Value,
    listing: Vec<Value>,
}

impl Fixture {
    fn new() -> Self {
        let unit = json!({"crate_name":"scylla","target_triple":"host","features":[]});
        let definition = json!({"name":"pager","kind":"Fn","unit":"u","source":"src/lib.rs",
            "stage":"mir","expansion":[],"annotation":"contract","visibility":"public",
            "lowering_error":null,"outcome":"unproved","uses":[{"target":"b"}]});
        let mut private = definition.clone();
        private["name"] = json!("lookup");
        private["visibility"] = Value::Null;
        private["uses"] = json!([{"kind":"indirect-call","target":null,"detail":"cb"}]);
        let profile = json!({"id":"dev","invocations":{"u":unit},"definitions":{"a":definition,"b":private},
            "artifacts":[{"selected":true,"crate":"scylla","features":[]}],"instances":{},"unsafe_impls":[],
            "reexports":[],"roots":["a"],"reachable_nodes":2,"reachable_boundaries":1,"edges":1,
            "counts":{"u":{"definitions":2,"function_bodies":2,"expanded":0,"public":1,"reachable":2,
                "unsupported":0,"unproved":2,"ready":2,"proved":0,"instances":0,"drop_glue":0}}});
        let spec = json!({"name":"pager","unit":"u","source":"src/lib.rs","exports":[]});
        let specs = json!({"units":{"u":unit},"roots":{"a":spec}});
        let summary = json!({"roots":1,"complete_public_source_laws":0,"definitions":2,"reachable_definitions":2,
            "expanded":0,"aliases":0,"instances":0,"reachable_instances":0,"boundaries":1,"reachable_boundaries":1,
            "indirect":1,"unsafe_impls":0,"outcomes":{"unproved":2,"unsupported":1},
            "blockers":{"indirect":1,"law":2},"exits":{"obligations":{"async":0,"drop":0,"panic":0}}});
        let root = json!({"id":"a","name":"pager","kind":"Fn","unit":"u","source":"src/lib.rs","category":"definition",
            "stage":"mir","expansion":[],"annotation":"contract","predecessor":null,"public":true,"reachable":true,
            "dependencies":["b"],"specification":canonical_digest(&spec).unwrap(),"claims":[],"outcome":"unproved",
            "reason":"missing law","blocker":"law","issue":"https://github.com/dkropachev/cpp-contracts/issues/269"});
        let id = format!(
            "boundary:{}",
            canonical_digest(&json!(["b", "indirect-call", "cb"])).unwrap()
        );
        let boundary = json!({"id":id,"name":"cb","kind":"indirect-call","category":"boundary","unit":"u",
            "public":false,"reachable":true,"owner":"b","dependencies":[],"claims":[],"outcome":"unsupported",
            "reason":"unknown callback","blocker":"indirect","issue":"https://github.com/dkropachev/cpp-contracts/issues/265"});
        let mut helper = root.clone();
        helper["id"] = json!("b");
        helper["name"] = json!("lookup");
        helper["public"] = json!(false);
        helper["predecessor"] = json!("a");
        helper["dependencies"] = json!([id]);
        helper["specification"] = Value::Null;
        Self {
            profile,
            specs,
            summary,
            listing: vec![root, boundary, helper],
        }
    }

    fn check(&self) -> crate::Result<Value> {
        let temp = tempfile::NamedTempFile::new().unwrap();
        let text: String = self.listing.iter().map(|r| format!("{r}\n")).collect();
        fs::write(temp.path(), &text).unwrap();
        let mut summary = self.summary.clone();
        if summary.get("sha256").is_none() {
            summary["sha256"] = json!(hex::encode(Sha256::digest(text)));
        }
        reconcile(temp.path(), &self.profile, &self.specs, &summary)
    }
}

#[test]
fn checks_counts_and_hash_against_listing() {
    let mut f = Fixture::new();
    assert_eq!(f.check().unwrap(), json!({"ready":2,"pending":0}));
    f.summary["roots"] = json!(2);
    assert!(f.check().unwrap_err().contains("operation count for roots"));
    f.summary["sha256"] = json!("stale");
    assert!(f.check().unwrap_err().contains("SHA-256 mismatch"));
}

#[test]
fn rehashing_cannot_hide_a_missing_helper_or_indirect_branch() {
    for i in [1, 2] {
        let mut f = Fixture::new();
        f.listing.remove(i);
        assert!(f.check().unwrap_err().contains("obligation"));
    }
    let mut f = Fixture::new();
    f.profile["definitions"]["b"]["uses"] = json!([]);
    assert!(f.check().unwrap_err().contains("reachable boundaries"));
}

#[test]
fn rehashing_cannot_change_source_edges_or_blocker_tracking() {
    for (index, key, value) in [
        (0, "dependencies", json!([])),
        (0, "specification", json!("another")),
        (1, "issue", Value::Null),
        (2, "source", json!("other.rs")),
        (2, "predecessor", Value::Null),
    ] {
        let mut f = Fixture::new();
        f.listing[index][key] = value;
        assert!(f.check().is_err(), "accepted changed {key}");
    }
}
