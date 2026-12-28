//! Join each selected law to its compiler profile, proof stages and saved result.

use super::{array, object, string};
use crate::{canonical_digest, io::read, Result};
use serde_json::{json, Map, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

fn verdict(item: &Value, witness: &Value, full: bool) -> bool {
    let stages = &item["evidence_stages"];
    let mir = &stages["ir_to_rattle_mir"];
    if stages["source_to_model"]["status"] != "checked"
        || item["binding"]["external_assumptions"] != json!([])
        || full
            && (mir["status"] != "checked"
                || !super::super::populated(&mir["retained_artifacts"])
                || !super::super::populated(&mir["selected_verdict"]))
    {
        return false;
    }
    if witness.is_null() {
        let contract = &stages["source_contract"];
        item["outcome"] == if full { "proved" } else { "unproved" }
            && contract["status"] == "checked"
            && super::super::text(&contract["kernel_log_sha256"])
    } else {
        let evidence = &item["counterevidence"];
        item["outcome"] == "violated"
            && evidence["status"] == "checked"
            && evidence["arguments"] == *witness
            && evidence["checks"]["kernels"]["status"] == "checked"
    }
}

fn suite_rows(summary: &Value) -> Result<Vec<Value>> {
    let plan: Value =
        serde_json::from_str(include_str!("../scalars.json")).map_err(|e| e.to_string())?;
    let suites = object(&summary["suites"])?;
    if suites.keys().ne(object(&plan)?.keys())
        || summary["remaining_suites"] != json!([])
        || !super::super::exact_keys(&summary["reports"], &["scylla", "scylla-cql-core"])
    {
        return Err("missing scalar suite".into());
    }
    let mut rows = Vec::new();
    for (suite, cases) in suites {
        let mut pending = BTreeSet::new();
        for (name, law) in object(&plan[suite])? {
            pending.insert(name.as_str());
            pending.extend(object(&law["mutations"])?.keys().map(String::as_str));
        }
        for case in array(cases)? {
            let name = string(&case["name"])?;
            if !pending.remove(name) {
                return Err(format!("unexpected scalar case {name} in {suite}"));
            }
            rows.push(case.clone());
        }
        if !pending.is_empty() {
            return Err(format!("missing {suite} cases {pending:?}"));
        }
    }
    Ok(rows)
}

pub(super) fn scalars(root: &Path, summary: &Value, full: bool) -> Result<Value> {
    let rows = suite_rows(summary)?;
    let mut items = BTreeMap::new();
    let mut trusted = Map::new();
    for (package, digest) in object(&summary["reports"])? {
        let mut folder = root.join(package);
        if full {
            folder.push("verification");
        }
        let mut report = read(&folder.join("report.json"))?;
        if *digest != canonical_digest(&report)? {
            return Err(format!("changed {package} report"));
        }
        trusted.insert(package.clone(), report["trusted_components"].take());
        let profiles = report["profiles"]
            .as_array_mut()
            .ok_or("missing scalar proof profiles")?;
        let [profile, release] = profiles.as_mut_slice() else {
            return Err(format!("unexpected {package} proof profiles"));
        };
        if profile["id"] != "rust-dev"
            || profile["status"] != "checked"
            || release["id"] != "rust-release"
            || release["status"] != "unexamined"
            || release["functions"] != json!([])
        {
            return Err(format!("wrong {package} scalar proof scope"));
        }
        let functions = profile["functions"]
            .as_array_mut()
            .ok_or("missing scalar proof functions")?;
        for item in functions {
            let key = string(&item["target_id"])?.to_owned();
            if items.insert(key, item.take()).is_some() {
                return Err("duplicate scalar receipt".into());
            }
        }
    }

    // Validate the entire source plan, including the exact path bound to
    // each fingerprint, before reading any individual result from disk.
    let result = json!({"cases":rows, "outcomes":summary["outcomes"], "trusted":trusted});
    super::super::scalars::validate(&result, full)?;
    for case in rows {
        let name = string(&case["name"])?;
        let item = items
            .remove(string(&case["target_id"])?)
            .ok_or_else(|| format!("missing scalar item for {name}"))?;
        let stages = &item["evidence_stages"];
        if item != read(&root.join(string(&case["receipt"])?))?
            || item["outcome"] != case["outcome"]
            || item["qualified_name"] != case["function"]
            || item["source"].is_null()
            || item["source"] != case["source"]
            || item["binding"]["external_assumptions"] != case["assumptions"]
            || item["binding"]["fingerprint"] != case["binding"]
            || stages["source_contract"]["status"] != case["source_contract"]
            || stages["ir_to_rattle_mir"]["status"] != case["mir"]
            || !verdict(&item, &case["witness"], full)
        {
            return Err(format!("changed proof result for {name}"));
        }
    }
    if !items.is_empty() {
        return Err("unaccounted scalar result".into());
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_correspondence_requires_a_retained_mir_verdict() {
        let mut item = json!({
            "binding":{"external_assumptions":[]},
            "outcome":"unproved",
            "evidence_stages":{
                "source_to_model":{"status":"checked"},
                "source_contract":{"status":"checked","kernel_log_sha256":"log"},
                "ir_to_rattle_mir":{"status":"checked","retained_artifacts":{"report":"saved"}}
            }
        });
        assert!(verdict(&item, &Value::Null, false));
        item["outcome"] = json!("proved");
        assert!(!verdict(&item, &Value::Null, true));
        item["evidence_stages"]["ir_to_rattle_mir"]["selected_verdict"] =
            json!({"result":"checked"});
        assert!(verdict(&item, &Value::Null, true));
        item["binding"]["external_assumptions"] = json!(["extra premise"]);
        assert!(!verdict(&item, &Value::Null, true));
    }

    #[test]
    fn mutation_requires_the_same_arguments_checked_by_the_kernels() {
        let mut item = json!({
            "binding":{"external_assumptions":[]},"outcome":"violated",
            "evidence_stages":{"source_to_model":{"status":"checked"}},
            "counterevidence":{"status":"checked","arguments":[0],"checks":{"kernels":{"status":"checked"}}}
        });
        assert!(verdict(&item, &json!([0]), false));
        assert!(!verdict(&item, &json!([false]), false));
        item["counterevidence"]["checks"]["kernels"]["status"] = json!("unproved");
        assert!(!verdict(&item, &json!([0]), false));
    }
}
