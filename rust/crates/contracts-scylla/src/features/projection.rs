//! Compare a selected compiler unit graph with the replayed Cargo partition.
//! Hashing the graph with just the root features removed checks the same
//! projection as the worker and does not require unpacking its probe cache.

use super::{canonical_digest, Result, Value, PACKAGES};
use serde_json::json;
use std::collections::BTreeSet;

fn strings(value: &Value) -> Result<BTreeSet<&str>> {
    value
        .as_array()
        .ok_or("missing feature list")?
        .iter()
        .map(|v| v.as_str().ok_or_else(|| "invalid feature name".into()))
        .collect()
}

// Only dependency probes partition the raw requests. The additional default
// and local probes check forwarding and must not inflate either total.
pub(super) fn probe_count(profile: &Value, space: &Value) -> Result<usize> {
    const INVALID: &str = "incomplete Cargo feature partition";
    let rows = profile["probes"].as_array().ok_or(INVALID)?;
    let axes = strings(&space["axes"])?;
    let external = strings(&space["external_axes"])?;
    let mut local: BTreeSet<_> = axes.difference(&external).copied().collect();
    let mut default = false;
    let mut dependencies = BTreeSet::new();
    let mut projections = BTreeSet::new();
    let (mut requests, mut classes) = (0u64, 0u64);
    for row in rows {
        let flags = strings(&row["features"])?;
        let defaults = row["defaults"].as_bool().ok_or(INVALID)?;
        if let Some(raw) = row.get("requests") {
            let count = raw.as_u64().ok_or(INVALID)?;
            let distinct = row["classes"].as_u64().ok_or(INVALID)?;
            if defaults
                || distinct == 0
                || count < distinct
                || !flags.is_subset(&external)
                || !dependencies.insert(flags)
            {
                return Err(INVALID.into());
            }
            projections.insert(row["projection"].as_str().ok_or(INVALID)?);
            requests = requests.checked_add(count).ok_or(INVALID)?;
            classes = classes.checked_add(distinct).ok_or(INVALID)?;
        } else if defaults && flags.is_empty() && !default {
            default = true;
        } else if defaults || flags.len() != 1 || !local.remove(flags.first().ok_or(INVALID)?) {
            return Err(INVALID.into());
        }
    }
    if !default
        || !local.is_empty()
        || !external.is_subset(&axes)
        || space["requests"] != requests
        || space["candidate_classes"] != classes
        || profile["resolution_classes"] != classes
        || profile["dependency_selections"] != dependencies.len()
        || profile["distinct_projections"] != projections.len()
    {
        return Err(INVALID.into());
    }
    Ok(rows.len())
}

fn closure<'a>(space: &'a Value, request: &Value) -> Result<BTreeSet<&'a str>> {
    let requested = strings(&request["features"])?;
    let axes = strings(&space["axes"])?;
    if !requested.is_subset(&axes) {
        return Err("request outside the stable partition".into());
    }
    let defaults = request["defaults"]
        .as_bool()
        .ok_or("missing default switch")?;
    let mut enabled = BTreeSet::new();
    for &axis in &axes {
        if requested.contains(axis) || (defaults && axis.ends_with("/default")) {
            let implied = strings(&space["implications"][axis])?;
            if !implied.contains(axis) || !implied.is_subset(&axes) {
                return Err("invalid Cargo feature closure".into());
            }
            enabled.extend(implied);
        }
    }
    Ok(enabled)
}

pub(super) fn check(
    partition: &Value,
    profile: &str,
    request: &Value,
    graph: &Value,
) -> Result<()> {
    let space = &partition["space"];
    let enabled = closure(space, request)?;
    let external = strings(&space["external_axes"])?;
    let effects = json!(enabled.intersection(&external).collect::<Vec<_>>());
    let mut templates = partition["profiles"][profile]["probes"]
        .as_array()
        .ok_or("missing Cargo probes")?
        .iter()
        .filter(|row| row.get("requests").is_some() && row["features"] == effects);
    let template = templates
        .next()
        .ok_or("missing Cargo resolution template")?;
    if templates.next().is_some() || template["defaults"] != false {
        return Err("ambiguous Cargo resolution template".into());
    }
    let mut projected = graph.clone();
    let units = projected
        .get_mut("units")
        .and_then(Value::as_array_mut)
        .ok_or("missing Cargo units")?;
    let mut packages = BTreeSet::new();
    for root in graph["roots"].as_array().ok_or("missing Cargo roots")? {
        let index = root
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("invalid Cargo root")?;
        let unit = units.get_mut(index).ok_or("Cargo root out of bounds")?;
        let id = unit["pkg_id"].as_str().ok_or("missing package identity")?;
        let package = space["package_ids"][id]
            .as_str()
            .ok_or("unexpected Cargo package")?;
        if !packages.insert(package)
            || unit["mode"] != "build"
            || !matches!(unit.get("platform"), Some(value) if value.is_null() || value == &space["target"])
        {
            return Err("unexpected Cargo library root".into());
        }
        let prefix = format!("{package}/");
        let expected = enabled
            .iter()
            .filter_map(|name| name.strip_prefix(&prefix))
            .collect::<Vec<_>>();
        if unit["features"] != json!(expected) {
            return Err("Cargo root features differ from the local closure".into());
        }
        unit["features"] = json!([]);
    }
    if packages != BTreeSet::from(PACKAGES)
        || template["projection"] != canonical_digest(&projected)?
    {
        return Err("Cargo graph projection differs from the partition".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_probes_cannot_replace_a_missing_dependency_selection() {
        let space =
            json!({"axes":["a","b"],"external_axes":["b"],"candidate_classes":4,"requests":8});
        let profile = json!({
            "resolution_classes":4,"dependency_selections":2,"distinct_projections":2,
            "probes":[
                {"defaults":false,"features":[],"classes":2,"requests":4,"projection":"x"},
                {"defaults":false,"features":["b"],"classes":2,"requests":4,"projection":"y"},
                {"defaults":true,"features":[]},{"defaults":false,"features":["a"]}
            ]
        });
        assert_eq!(probe_count(&profile, &space).unwrap(), 4);
        for i in 0..4 {
            let mut partial = profile.clone();
            partial["probes"].as_array_mut().unwrap().remove(i);
            assert!(probe_count(&partial, &space).is_err());
        }
        let mut duplicate = profile;
        duplicate["probes"][1]["features"] = json!([]);
        assert!(probe_count(&duplicate, &space).is_err());
    }

    #[test]
    fn root_flags_and_non_root_dependencies_are_both_bound() {
        let request = json!({"defaults":true, "features":["scylla/metrics"]});
        let mut graph = json!({
            "roots":[0,1,2,3],
            "units":[
                {"pkg_id":"a","platform":null,"mode":"build","features":[]},
                {"pkg_id":"b","platform":null,"mode":"build","features":[]},
                {"pkg_id":"c","platform":null,"mode":"build","features":[]},
                {"pkg_id":"d","platform":null,"mode":"build","features":[]},
                {"pkg_id":"histogram","features":[]}
            ]
        });
        let partition = json!({
            "space": {
                "axes":["scylla/default","scylla/metrics"], "external_axes":["scylla/metrics"],
                "implications": {"scylla/default":["scylla/default"], "scylla/metrics":["scylla/metrics"]},
                "package_ids":{"a":"scylla","b":"scylla-cql","c":"scylla-cql-core","d":"scylla-macros"}
            },
            "profiles":{"dev":{"probes":[{
                "defaults":false, "requests":3, "features":["scylla/metrics"],
                "projection":canonical_digest(&graph).unwrap()
            }]}}
        });
        assert!(check(&partition, "dev", &request, &graph).is_err());
        assert!(check(&partition, "dev", &request, &json!([])).is_err());
        graph["units"][0]["features"] = json!(["default", "metrics"]);
        check(&partition, "dev", &request, &graph).unwrap();
        graph["units"][4]["features"] = json!(["different"]);
        assert!(check(&partition, "dev", &request, &graph).is_err());
    }
}
