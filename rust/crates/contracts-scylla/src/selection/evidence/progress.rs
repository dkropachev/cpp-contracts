//! Rejoin progress claims, supporting lemmas and the retained negative controls.

use super::{lasso, object, project, string};
use crate::{io::read, Result};
use serde_json::{json, Value};
use std::path::Path;

fn lemmas(folder: &Path, name: &str, expected: &Value, rows: &Value) -> Result<()> {
    let actual = object(rows)?;
    if json!(actual.keys().collect::<Vec<_>>()) != *expected {
        return Err(format!("incomplete {name} lemmas"));
    }
    for (key, lemma) in actual {
        let folder = folder.join(key);
        let proof = project(&folder)?;
        if key == "rank" {
            if proof["kind"] != "temporal-model"
                || lemma["proof"] != proof["generated"]["src/Lib.antt"]
                || lemma["claims"] != proof["claims"]
            {
                return Err("changed speculation rank".into());
            }
        } else {
            let spec = read(&folder.join("spec.json"))?;
            if proof["kind"] != "rust-async-transfer"
                || proof["status"] != "checked"
                || lemma["proof"] != proof["fingerprint"]
                || lemma["claims"] != spec["claims"]
                || lemma["premises"] != spec["premises"]
            {
                return Err(format!("changed {name} lemma {key}"));
            }
            if key == "untimed" {
                lasso::check(&spec, key, &lemma["counterexamples"])?;
            }
        }
    }
    Ok(())
}

pub(super) fn progress(root: &Path, summary: &Value, full: bool) -> Result<(Value, Value)> {
    let completion = &summary["completion"];
    let gate = &summary["async_progress"];
    let plan: Value =
        serde_json::from_str(include_str!("../progress.json")).map_err(|e| e.to_string())?;
    if *completion != read(&root.join("completion/binding.json"))?
        || completion["passed"] != true
        || completion["source_correspondence"] != "checked"
        || completion["outcome"] != "conditional"
        || completion["source_revision"] != summary["source_revision"]
        || object(&completion["claims"])?
            .keys()
            .ne(object(&plan["completion"])?.keys())
    {
        return Err("incomplete request completion".into());
    }
    if gate["passed"] != true
        || gate["open_obligations"] != json!([])
        || object(&gate["claims"])?
            .keys()
            .ne(object(&plan["asynchronous"])?.keys())
        || (full && gate["matched_clean_replay"] != true)
    {
        return Err("incomplete async replay".into());
    }
    let mut selected = json!({});
    for (group, section) in [("async", gate), ("completion", completion)] {
        for (name, row) in object(&section["claims"])? {
            let key = format!("{group}/{name}");
            let law = &plan["asynchronous"][name];
            let path = if group == "async" {
                string(&law["project"])?
            } else {
                key.as_str()
            };
            if row["project"] != path {
                return Err(format!("wrong project for {key}"));
            }
            let folder = root.join(path);
            let proof = project(&folder)?;
            let spec = read(&folder.join("spec.json"))?;
            let goal = if name == "speculation" {
                "selection"
            } else {
                name.as_str()
            };
            let claim = &proof["claims"][goal];
            if proof["kind"] != "rust-async-transfer"
                || proof["status"] != "checked"
                || proof["fingerprint"] != row["fingerprint"]
                || row["premises"] != spec["premises"]
                || claim["kind"] != "progress"
                || claim["premises"] != json!(object(&row["premises"])?.keys().collect::<Vec<_>>())
                || claim["theorem"] != row["theorem"]
            {
                return Err(format!("stale progress claim for {key}"));
            }
            let mut output = if group == "completion" {
                json!({"outcome":completion["outcome"], "omitted":row["omitted"], "entries":row["entries"]})
            } else {
                if row["outcome"] != "conditional"
                    || row["open_obligations"] != json!([])
                    || row["claims"] != spec["claims"]
                    || row["source_correspondence"] != "checked"
                {
                    return Err(format!("invalid {name} transfer"));
                }
                lemmas(
                    folder.parent().ok_or("missing lemma folder")?,
                    name,
                    &law["lemmas"],
                    &row["lemmas"],
                )?;
                let names: Vec<_> = object(&row["lemmas"])?.keys().collect();
                json!({"outcome":row["outcome"],"omitted":row["counterexamples"],"lemmas":names})
            };
            lasso::check(&spec, goal, &output["omitted"])?;
            for field in ["premises", "project", "theorem"] {
                output[field] = row[field].clone();
            }
            selected[key] = output;
        }
    }
    let untimed = &gate["claims"]["timeout"]["lemmas"]["untimed"];
    let controls = json!({"async":gate["rejections"],"completion":completion["rejections"],
        "untimed":{"premises":untimed["premises"],"omitted":untimed["counterexamples"]}});
    super::super::progress::validate(&selected, &controls)?;
    Ok((selected, controls))
}
