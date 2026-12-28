//! Bind the stream event proofs and static exchange to the retained Session inventory.

use super::{certificate, object, Result, Value};
use crate::{canonical_digest, io::read};
use serde_json::json;
use std::path::Path;

const SYMBOLS: [&str; 23] = [
    "allocate",
    "cancel",
    "child",
    "claim_bit",
    "clear",
    "clear_bit",
    "destructor",
    "fence",
    "fetch_and",
    "fetch_or",
    "future",
    "guard",
    "handle",
    "lock",
    "option",
    "poll",
    "register",
    "release",
    "resolve",
    "shutdown",
    "tracking",
    "unlock",
    "unlock_value",
];

fn all_symbols(value: &Value) -> bool {
    value.as_object().is_some_and(|map| {
        map.len() == SYMBOLS.len() && SYMBOLS.iter().all(|name| map.contains_key(*name))
    })
}

fn stream_report(root: &Path, revision: &str) -> Result<Value> {
    let spec = read(&root.join("spec.json"))?;
    let safety = read(&root.join("report.json"))?;
    let progress = read(&root.join("progress/report.json"))?;
    let sources = object(&spec["sources"])?;
    if sources.is_empty()
        || !all_symbols(&spec["records"])
        || sources
            .values()
            .any(|source| source["source_revision"] != revision || source["source_dirty"] != false)
    {
        return Err("missing or stale stream inputs".into());
    }
    let fingerprint = canonical_digest(&progress["binding"])?;
    if safety["kind"] != "rust-object-events"
        || safety["status"] != "conditional"
        || safety["passed"] != true
        || safety["theorem"] != format!("events.checked_{}", canonical_digest(&safety["binding"])?)
        || safety["binding"]["spec"] != canonical_digest(&spec)?
        || safety["premises"] != spec["premises"]
        || progress["passed"] != true
        || progress["kind"] != "rust-async-transfer"
        || progress["status"] != "checked"
        || progress["theorem"] != format!("transfer.checked_{fingerprint}")
        || safety["progress"] != fingerprint
        || progress["fingerprint"] != fingerprint
    {
        return Err("missing stream safety or progress proof".into());
    }
    let events = certificate::digest(root, &safety, "events")?;
    let transfer = certificate::digest(&root.join("progress"), &progress, "transfer")?;
    let paths = spec["runs"].as_array().ok_or("missing stream paths")?.len();
    Ok(
        json!({"profile":"dev","outcome":"conditional","symbols":SYMBOLS.len(),"paths":paths,
              "certificates":{"events":events,"progress":transfer},"premises":safety["premises"],
              "handoff":safety["handoff_premises"],"fairness":safety["fairness"]}),
    )
}

fn linkage_report(root: &Path, stream: &Value) -> Result<Value> {
    let folder = root.join("static");
    let proof = read(&folder.join("report.json"))?;
    let spec = read(&folder.join("spec.json"))?;
    let token = "scylla::routing::sharding::bias_token";
    if proof["kind"] != "rust-static-exchange"
        || proof["passed"] != true
        || proof["entry"] != "_start"
        || proof["binding"]["spec"] != canonical_digest(&spec)?
        || proof["linkage"] != "checked"
        || proof["theorem"]
            != format!(
                "preservation.checked_{}",
                canonical_digest(&proof["binding"])?
            )
        || proof["executable"] != "conditional"
        || !proof["claims"][token]["theorems"]
            .as_array()
            .is_some_and(|ts| ts.iter().any(|t| t == "preservation.sourceToLoaded"))
    {
        return Err("missing static exchange transfer".into());
    }
    let session = read(&root.join("session.json"))?;
    if session["kind"] != "rust-dynamic-inventory"
        || session["upstream"] != stream["certificates"]
        || !all_symbols(&session["placements"])
        || session["executable"] != "unproved"
    {
        return Err("stale Session linkage inventory".into());
    }
    let exchange = certificate::digest(&folder, &proof, "preservation")?;
    Ok(
        json!({"exchange":exchange,"entry":proof["entry"],"premises":proof["runtime"],
        "outcome":proof["executable"],"session":session["executable"],
        "upstream":session["upstream"],"obligations":session["open_obligations"]}),
    )
}

/// Reconstruct the selected stream and linkage sections from build/check.
pub fn event_report(root: &Path, revision: &str) -> Result<Value> {
    let stream = stream_report(&root.join("stream-machine"), revision)?;
    let linkage = linkage_report(&root.join("linkage"), &stream)?;
    Ok(json!({"stream":stream,"linkage":linkage}))
}
