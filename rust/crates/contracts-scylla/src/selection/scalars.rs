//! Production and composition laws with their required failing examples.

use super::{exact_keys, populated, OUTCOMES};
use crate::Result;
use serde::Deserialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Law {
    function: String,
    #[serde(default)]
    composition: bool,
    mutation_module: String,
    mutations: BTreeMap<String, Vec<Value>>,
}

struct Case {
    function: String,
    role: &'static str,
    witness: Value,
}

fn cases() -> Result<BTreeMap<String, Case>> {
    let suites: BTreeMap<String, BTreeMap<String, Law>> =
        serde_json::from_str(include_str!("scalars.json")).map_err(|e| e.to_string())?;
    let mut cases = BTreeMap::new();
    for (name, law) in suites.into_values().flatten() {
        let role = if law.composition {
            "composition"
        } else {
            "production"
        };
        if law.mutations.is_empty() {
            return Err(format!("missing negative control for {name}"));
        }
        let positive = Case {
            function: law.function,
            role,
            witness: Value::Null,
        };
        if cases.insert(name, positive).is_some() {
            return Err("duplicate scalar law in source plan".into());
        }
        for (name, example) in law.mutations {
            let negative = Case {
                function: format!("{}::{name}", law.mutation_module),
                role: "mutation",
                witness: Value::Array(example),
            };
            if cases.insert(name, negative).is_some() {
                return Err("duplicate scalar control in source plan".into());
            }
        }
    }
    Ok(cases)
}

fn hex_id(id: &str) -> bool {
    id.len() == 64
        && id
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub(super) fn validate(scalar: &Value, full: bool) -> Result<()> {
    let mut pending = cases()?;
    let mut counts = BTreeMap::from(OUTCOMES.map(|name| (name, 0u64)));
    let mut targets = BTreeSet::new();
    let mut bindings = BTreeSet::new();
    let rows = scalar["cases"].as_array().ok_or("missing scalar cases")?;
    for row in rows {
        let name = row["name"].as_str().ok_or("missing scalar name")?;
        let case = pending
            .remove(name)
            .ok_or_else(|| format!("duplicate scalar or unknown case {name}"))?;
        let mutation = case.role == "mutation";
        let outcome = if mutation {
            "violated"
        } else if full {
            "proved"
        } else {
            "unproved"
        };
        if row["outcome"] != outcome || row["passed"] != true {
            return Err(format!("unexpected {} for {name}", row["outcome"]));
        }

        // Missing fields are different from explicit null. In particular a
        // composition theorem has no ordinary production build to compare.
        let matched = if case.role == "production" {
            Value::Bool(true)
        } else {
            Value::Null
        };
        if row["role"] != case.role
            || row["function"] != case.function
            || row.get("witness") != Some(&case.witness)
            || row.get("ordinary_build_match") != Some(&matched)
            || !row["assumptions"].as_array().is_some_and(Vec::is_empty)
            || row["mir"] != if full { "checked" } else { "unproved" }
            || row["source_contract"] != if mutation { "unproved" } else { "checked" }
        {
            return Err(format!("changed scalar contract or witness for {name}"));
        }
        let target = row["target_id"]
            .as_str()
            .and_then(|s| s.strip_prefix("rustc:"))
            .unwrap_or_default();
        let binding = row["binding"].as_str().unwrap_or_default();
        let package = case
            .function
            .split("::")
            .next()
            .unwrap_or_default()
            .replace('_', "-");
        let mode = if full { "verification/" } else { "" };
        if !hex_id(target)
            || !targets.insert(target)
            || !hex_id(binding)
            || !bindings.insert(binding)
            || row["receipt"] != format!("{package}/{mode}{binding}/result.json")
        {
            return Err(format!("invalid scalar receipt for {name}"));
        }
        *counts.entry(outcome).or_default() += 1;
    }
    if !pending.is_empty() {
        return Err(format!("missing scalar cases {:?}", pending.keys()));
    }
    if scalar["outcomes"] != serde_json::to_value(counts).map_err(|e| e.to_string())? {
        return Err("incomplete scalar outcomes".into());
    }
    let trusted = &scalar["trusted"];
    let packages = ["scylla", "scylla-cql-core"];
    if !exact_keys(trusted, &packages) || !packages.iter().all(|p| populated(&trusted[*p])) {
        return Err("missing scalar trusted components".into());
    }
    Ok(())
}
