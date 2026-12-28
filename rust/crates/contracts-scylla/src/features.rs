//! Stable Cargo selections for the Scylla decoder proofs.
//!
//! Each request needs a distinct certificate in both profiles. Class membership
//! can group already verified requests, but cannot supply missing evidence.

use crate::{canonical_digest, Result};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

mod evidence;
mod projection;
pub(crate) use evidence::check_inputs;
pub use evidence::{laws, summarize};

pub const PACKAGES: [&str; 4] = ["scylla", "scylla-cql", "scylla-cql-core", "scylla-macros"];
pub const EXTENSIONS: [&str; 11] = [
    "scylla-cql-core/unstable-python-rs",
    "scylla-cql/unstable-python-rs",
    "scylla/unstable-client-routes",
    "scylla/unstable-cpp-rs",
    "scylla/unstable-csharp-rs",
    "scylla/unstable-host-listener",
    "scylla/unstable-nodejs-rs",
    "scylla/unstable-python-rs",
    "scylla/unstable-reconnect-policy",
    "scylla/unstable-strong-consistency",
    "scylla/unstable-testing",
];
const SINGLE: [&str; 4] = [
    "scylla/openssl-010",
    "scylla/rustls-023",
    "scylla/metrics",
    "scylla/chrono-04",
];
const PROFILES: [&str; 2] = ["dev", "release"];
const DEFAULT: &str = "scylla/default";
const DEFAULT_SPELLINGS: usize = 3;
const VINT: &str = "scylla_cql_core::frame::types::vint_flags";
const ZIG_ZAG: &str = "scylla_cql_core::frame::types::zig_zag_decode";
const EXIT_PREMISES: [&str; 4] = [
    "Pinned rustc and typed MIR lowering, including panic and overflow configuration.",
    "Pinned core arithmetic, Option, Result, panic and drop semantics.",
    "Global allocator reports failure or returns valid storage. Box failure terminates.",
    "Byte containers have exclusive ownership and non-panicking deallocation.",
];

/// Reconstruct the stable feature set from the four driver manifests before
/// accepting a reported domain, including the separate Cargo default switch.
fn selections(driver: &Path, space: &Value) -> Result<Vec<Value>> {
    let mut axes = BTreeSet::new();
    for package in PACKAGES {
        let path = driver.join(package).join("Cargo.toml");
        let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let cargo: toml::Table =
            toml::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
        if let Some(features) = cargo.get("features") {
            let table = features
                .as_table()
                .ok_or_else(|| format!("invalid features in {}", path.display()))?;
            axes.extend(table.keys().map(|f| format!("{package}/{f}")));
        }
    }
    let domain_error = "different stable Cargo domain for decoder requests";
    if !EXTENSIONS.iter().all(|flag| axes.remove(*flag))
        || !SINGLE.iter().all(|flag| axes.contains(*flag))
        || !axes.contains(DEFAULT)
        || axes.len() >= 63
        || space["axes"] != json!(axes)
        || space["requests"].as_u64() != Some(1u64 << (axes.len() + 1))
    {
        return Err(domain_error.into());
    }
    let mut requests = vec![
        json!({"defaults": false, "features": [DEFAULT]}),
        json!({"defaults": true, "features": []}),
        json!({"defaults": true, "features": [DEFAULT]}),
    ];
    requests.extend(SINGLE.map(|flag| json!({"defaults": true, "features": [flag]})));
    requests.push(json!({"defaults": true, "features": axes}));
    Ok(requests)
}

/// The exact ordered requests expected in the source and matrix jobs.
pub fn requests(driver: &Path, space: &Value) -> Result<Value> {
    selections(driver, space).map(Value::Array)
}

fn exact_laws(claims: &Value) -> bool {
    claims
        .as_object()
        .is_some_and(|map| map.len() == 2 && map.contains_key(VINT) && map.contains_key(ZIG_ZAG))
}

fn check_claims(profile: &str, row: &Value, default: &Value) -> Result<()> {
    for (name, theorem, witness) in [
        (VINT, "exits.allExits0", 8u64),
        (ZIG_ZAG, "exits.allExits1", 1u64 << 63),
    ] {
        let claim = &row["claims"][name];
        let replay = &default[name];
        if claim["mode"] != "safe"
            || claim["witness"] != json!([witness])
            || claim["theorem"] != theorem
            || row["premises"] != json!(EXIT_PREMISES)
            || replay["status"] != "checked"
            || replay["source_correspondence"] != "replayed"
            || replay["model_validity"] != "checked"
            || replay["premises"] != row["premises"]
            || ["mode", "witness", "theorem"]
                .iter()
                .any(|&k| claim[k] != replay[k])
        {
            return Err(format!("changed {profile} decoder law or premises"));
        }
    }
    Ok(())
}

/// Check the compact worker receipt. The live request progress replay has a
/// separate validator and cannot discharge any of the decoder obligations.
pub fn validate(driver: &Path, selected: &Value) -> Result<()> {
    if selected["equivalent_default_decoders"] != true {
        return Err("clean and incremental decoder checks disagree".into());
    }
    let space = &selected["space"];
    let expected = selections(driver, space)?;
    let total = space["requests"]
        .as_u64()
        .ok_or("missing stable request count")?;
    if selected["unexamined_requests"].as_u64() != total.checked_sub(expected.len() as u64) {
        return Err("incorrect unexamined decoder requests".into());
    }
    let mut pending = BTreeMap::new();
    for profile in PROFILES {
        if !exact_laws(&selected["default"][profile]) {
            return Err(format!("changed {profile} default decoder laws"));
        }
        for (index, request) in expected.iter().enumerate() {
            pending.insert((profile, canonical_digest(request)?), index);
        }
    }
    let mut classes = BTreeMap::new();
    let mut manifests = BTreeSet::new();
    for row in selected["builds"]
        .as_array()
        .ok_or("missing decoder builds")?
    {
        let profile = row["profile"].as_str().ok_or("missing decoder profile")?;
        let key = canonical_digest(&row["request"])?;
        let index = pending
            .remove(&(profile, key.clone()))
            .ok_or("unknown or duplicate decoder requests")?;
        let manifest = row["manifest"].as_str().unwrap_or_default();
        if row["receipt"] != format!("features/{key}/{profile}/report.json")
            || manifest.is_empty()
            || !manifests.insert(manifest)
            || row["outcome"] != "conditional"
            || !exact_laws(&row["claims"])
        {
            return Err(format!("missing or changed {profile} feature certificate"));
        }
        check_claims(profile, row, &selected["default"][profile])?;

        // Only the three spellings of the default request share a class.
        let group = (profile, if index < DEFAULT_SPELLINGS { 0 } else { index });
        let id = row["class_id"].as_str().unwrap_or_default();
        if id.is_empty() || *classes.entry(group).or_insert(id) != id {
            return Err(format!("conflicting {profile} default decoder classes"));
        }
    }
    if let Some(((profile, key), _)) = pending.first_key_value() {
        return Err(format!("missing feature certificate for {profile} {key}"));
    }
    let per_profile = expected.len() - DEFAULT_SPELLINGS + 1;
    if classes.values().collect::<BTreeSet<_>>().len() != classes.len()
        || selected["checked_classes"] != json!({"dev": per_profile, "release": per_profile})
    {
        return Err("incorrect decoder class grouping".into());
    }
    Ok(())
}
