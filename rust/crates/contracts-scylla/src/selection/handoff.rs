//! Handoff laws preserve the distinct safety and progress proof receipts.

use super::{exact_keys, text};
use crate::Result;
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Law {
    project: String,
    conclusion: String,
    premises: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    laws: BTreeMap<String, Law>,
    dependencies: Vec<String>,
    rejected: Vec<String>,
    rejected_scalars: Vec<String>,
}

pub(crate) fn validate(row: &Value) -> Result<()> {
    let plan: Plan =
        serde_json::from_str(include_str!("handoff.json")).map_err(|e| e.to_string())?;
    let properties = &row["properties"];
    if properties.as_object().map(|m| m.len()) != Some(plan.laws.len())
        || !text(&row["source"])
        || row["source_correspondence"] != "selected normal MIR, suspension and destruction paths"
        || row["full_rust_refinement"] != "unproved"
    {
        return Err("incomplete handoff selection".into());
    }
    let mut receipts = BTreeMap::new();
    for (name, law) in &plan.laws {
        let prop = &properties[name];
        let receipt = &prop["receipt"];
        if prop["project"] != law.project
            || prop["outcome"] != "conditional"
            || prop["conclusion"] != law.conclusion
            || prop["premises"] != law.premises
            || !text(receipt)
            || *receipts.entry(law.project.as_str()).or_insert(receipt) != receipt
        {
            return Err(format!("changed conditional handoff law {name}"));
        }
    }
    if receipts.get("handoff") == receipts.get("progress") {
        return Err("reused safety receipt for progress handoff".into());
    }
    for (kind, names) in [
        ("dependencies", plan.dependencies),
        ("rejected", plan.rejected),
        ("rejected_scalars", plan.rejected_scalars),
    ] {
        let evidence = &row[kind];
        if !exact_keys(evidence, &names) {
            return Err(format!("incomplete handoff {kind}"));
        }
        for name in names {
            let value = &evidence[&name];
            if name.starts_with("without_") {
                if !value
                    .as_array()
                    .is_some_and(|a| !a.is_empty() && a.iter().all(text))
                {
                    return Err(format!("missing handoff operations for {name}"));
                }
            } else if !text(value) {
                return Err(format!("missing handoff evidence for {name}"));
            }
        }
    }
    Ok(())
}
