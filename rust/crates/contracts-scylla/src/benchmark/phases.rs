//! Compare proof contents independently of timing, cache provenance and order.

use crate::{canonical_digest, io, Result};
use serde::Deserialize;
use serde_json::{json, Map, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

pub(super) fn targets() -> Result<BTreeSet<String>> {
    #[derive(Deserialize)]
    struct Law {
        function: String,
    }
    let suites: BTreeMap<String, BTreeMap<String, Law>> =
        serde_json::from_str(include_str!("../selection/scalars.json"))
            .map_err(|e| e.to_string())?;
    Ok(suites
        .into_values()
        .flat_map(BTreeMap::into_values)
        .map(|law| law.function)
        .filter(|name| name.starts_with("scylla::"))
        .collect())
}

struct Trial {
    fingerprint: String,
    results: BTreeMap<String, Value>,
    metrics: Value,
}

fn profile(data: &Value) -> Result<&Value> {
    let profiles = data["profiles"]
        .as_array()
        .ok_or("missing benchmark profiles")?;
    if profiles.len() != 1 || profiles[0]["id"] != "rust-dev" {
        return Err("expected exactly one rust-dev benchmark profile".into());
    }
    Ok(&profiles[0])
}

fn read(root: &Path, revision: &str, phase: &str) -> Result<Trial> {
    let input = io::read(&root.join(phase).join("shared-input.json"))?;
    let report = io::read(&root.join(phase).join("report.json"))?;
    let fingerprint = canonical_digest(&input)?;
    let dirty = matches!(phase, "edit" | "reference");
    if input["source_revision"] != revision
        || input["source_dirty"] != dirty
        || report["inputs_fingerprint"] != fingerprint
        || report["proof_scope"] != "full"
        || report["status"] != "proved"
    {
        return Err(format!("stale or incomplete {phase} benchmark inputs"));
    }

    let mut expected = targets()?;
    let mut units = BTreeMap::new();
    for unit in profile(&input)?["units"]
        .as_array()
        .ok_or("missing extracted units")?
    {
        let name = unit["qualified_name"]
            .as_str()
            .ok_or("missing extracted name")?;
        let id = unit["target_id"]
            .as_str()
            .ok_or("missing extracted target")?;
        if !expected.remove(name) || units.insert(id, unit).is_some() {
            return Err(format!("unexpected or duplicate benchmark target {name}"));
        }
    }
    if !expected.is_empty() {
        return Err(format!("missing production benchmark targets {expected:?}"));
    }

    let mut results = BTreeMap::new();
    let mut changed = Vec::new();
    for item in profile(&report)?["functions"]
        .as_array()
        .ok_or("missing benchmark functions")?
    {
        let name = item["qualified_name"]
            .as_str()
            .ok_or("missing proved name")?;
        let id = item["target_id"].as_str().ok_or("missing proved target")?;
        let unit = units
            .remove(id)
            .ok_or_else(|| format!("unknown or repeated benchmark target {id}"))?;
        let binding = &item["binding"];
        if unit["qualified_name"] != name
            || binding["target_id"] != id
            || binding["qualified_name"] != name
            || !unit["unit_fingerprint"].is_string()
            || binding["unit_fingerprint"] != unit["unit_fingerprint"]
            || !unit["assumptions"].is_array()
            || binding["external_assumptions"] != unit["assumptions"]
            || item["outcome"] != "proved"
            || item["evidence_stages"]["source_contract"]["status"] != "checked"
        {
            return Err(format!("{phase} did not check {name}"));
        }
        let mut stages = Map::new();
        for (stage, evidence) in item["evidence_stages"]
            .as_object()
            .ok_or("invalid evidence stages")?
        {
            let status = evidence["status"]
                .as_str()
                .ok_or("missing evidence status")?;
            stages.insert(stage.clone(), json!(status));
        }
        results.insert(
            id.to_owned(),
            json!([
                binding["unit_fingerprint"],
                item["outcome"],
                binding["external_assumptions"],
                item["counterevidence"],
                stages
            ]),
        );
        if !item["reused"]
            .as_bool()
            .ok_or("missing benchmark reuse flag")?
        {
            changed.push(name);
        }
    }
    if !units.is_empty() {
        return Err(format!("incomplete {phase} benchmark results"));
    }

    let inc = &report["incremental"];
    let mut metrics = inc["metrics"]
        .as_object()
        .ok_or("missing incremental metrics")?
        .clone();
    let misses = changed.len();
    let hits = results.len() - misses;
    if inc["cache"]["hits"] != hits
        || inc["cache"]["misses"] != misses
        || metrics.get("evidence_hits") != Some(&json!(hits))
        || metrics.get("evidence_misses") != Some(&json!(misses))
    {
        return Err(format!("inconsistent {phase} cache counts"));
    }
    match phase {
        "cold" | "reference" if hits != 0 => {
            return Err(format!("{phase} unexpectedly reused proofs"))
        }
        "warm" if misses != 0 => return Err("identical warm run lost evidence".into()),
        "edit"
            if !changed.contains(&"scylla::routing::sharding::bias_token")
                || !changed.contains(&"scylla::routing::sharding::Sharder::shard_of") =>
        {
            return Err("edit did not invalidate both helper and caller".into())
        }
        _ => {}
    }
    metrics.insert("hits".into(), json!(hits));
    metrics.insert("misses".into(), json!(misses));
    metrics.insert("rechecked".into(), json!(changed));
    Ok(Trial {
        fingerprint,
        results,
        metrics: Value::Object(metrics),
    })
}

/// Reconstruct an individual phase from its retained proof package. For
/// warm and reference also compare against the corresponding independent run.
pub fn phase_summary(root: &Path, revision: &str, phase: &str) -> Result<Value> {
    let compare = match phase {
        "cold" | "edit" => None,
        "warm" => Some("cold"),
        "reference" => Some("edit"),
        _ => return Err(format!("unknown benchmark phase {phase}")),
    };
    let trial = read(root, revision, phase)?;
    if let Some(other) = compare {
        let baseline = read(root, revision, other)?;
        if trial.fingerprint != baseline.fingerprint || trial.results != baseline.results {
            return Err(format!(
                "{phase} proof inputs or evidence differ from {other}"
            ));
        }
    }
    Ok(trial.metrics)
}
