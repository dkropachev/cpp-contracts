//! Read retained AnTT projects and check every generated input and kernel log.

use super::{array, object, string};
use crate::{
    canonical_digest,
    io::{read, sha256},
    Result,
};
use serde_json::{json, Map, Value};
use std::{
    collections::BTreeSet,
    fs,
    path::{Component, Path},
};

fn claims(report: &Value) -> &Value {
    if report["kind"] == "rust-dispatch" {
        &report["concrete_claims"]
    } else {
        &report["claims"]
    }
}

fn kernel(folder: &Path, key: &str, row: &Value, mode: &str) -> Result<()> {
    // Logs record the absolute build path inside the proof container.
    // Read only the corresponding file under the selected project.
    let name = Path::new(string(&row["log"])?)
        .file_name()
        .ok_or("missing kernel log name")?;
    if name.to_str() != Some(format!("{key}.log").as_str()) {
        return Err(format!(
            "wrong kernel log for {key} in {}",
            folder.display()
        ));
    }
    let path = folder.join(name);
    if row["status"] != "checked"
        || row["exit_code"] != 0
        || row["command"][1] != "--kernel"
        || row["log_sha256"] != sha256(&path)?
    {
        return Err(format!("invalid kernel receipt {}", path.display()));
    }
    let log = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let expected = match mode {
        "both" => &["kernel: new", "kernel: proved"][..],
        "new" => &["kernel: new"][..],
        "proved" => &["kernel: proved"][..],
        _ => return Err(format!("unexpected kernel {mode}")),
    };
    if log
        .lines()
        .filter(|l| l.starts_with("kernel: "))
        .ne(expected.iter().copied())
        || log.lines().next_back() != Some("passed")
    {
        return Err(format!("incomplete replay {}", path.display()));
    }
    Ok(())
}

/// Validate an individual source or model project, including all countermodels.
pub fn project(folder: &Path) -> Result<Value> {
    let report = read(&folder.join("report.json"))?;
    let selected = claims(&report);
    let kernels = object(&report["kernels"])?;
    if report["passed"] != true
        || kernels.is_empty()
        || !super::super::populated(selected)
        || report["binding"].is_null()
        || report["fingerprint"] != canonical_digest(&report["binding"])?
    {
        return Err(format!("incomplete proof {}", folder.display()));
    }
    let model = matches!(
        report["kind"].as_str(),
        Some("safety-model" | "temporal-model")
    );
    if model {
        let mut required = BTreeSet::new();
        for claim in array(selected)? {
            required.insert(string(&claim["theorem"])?);
            for value in object(&claim["countermodels"])?.values() {
                required.insert(string(value)?);
            }
        }
        if required.into_iter().ne(kernels.keys().map(String::as_str)) {
            return Err(format!(
                "missing model claim or control in {}",
                folder.display()
            ));
        }
    } else if !super::super::exact_keys(&report["kernels"], &["new", "proved"]) {
        return Err(format!("missing source kernel in {}", folder.display()));
    }
    let generated = object(&report["generated"])?;
    // The report cannot make a changed input disappear by dropping its hash.
    let extra: &[&str] = match string(&report["kind"])? {
        "temporal-model" => &["src/Temporal.antt"],
        "safety-model" => &[],
        "rust-async-transfer" => &["spec.json", "src/Temporal.antt", "src/Transfer.antt"],
        "rust-dispatch" => &["spec.json", "src/Scalar.antt"],
        "rust-source-object" => &[
            "spec.json",
            "src/Collections.antt",
            "src/Preservation.antt",
            "src/Scalar.antt",
        ],
        kind => return Err(format!("unexpected proof kind {kind}")),
    };
    for name in ["antt-project.json", "src/Lib.antt"]
        .into_iter()
        .chain(extra.iter().copied())
    {
        if !generated.contains_key(name) {
            return Err(format!("missing proof input {}/{name}", folder.display()));
        }
    }
    for (name, digest) in generated {
        if !Path::new(name)
            .components()
            .all(|c| matches!(c, Component::Normal(_)))
            || *digest != sha256(&folder.join(name))?
        {
            return Err(format!("altered proof input {}/{name}", folder.display()));
        }
    }
    for (name, row) in kernels {
        let mode = string(&row["command"][2])?;
        if (model && mode != "both") || (!model && mode != name) {
            return Err(format!("wrong kernel for {name} in {}", folder.display()));
        }
        kernel(folder, name, row, mode)?;
    }
    Ok(report)
}

pub(super) fn projects(root: &Path, full: bool) -> Result<Value> {
    let mut rows = Map::new();
    for (name, kind) in super::super::project_kinds(full) {
        let folder = root.join(name);
        let proof = project(&folder)?;
        if proof["kind"] != kind {
            return Err(format!("wrong proof kind for {name}"));
        }
        let premises = if kind == "rust-async-transfer" {
            read(&folder.join("spec.json"))?
                .get("premises")
                .ok_or("missing transfer premises")?
                .clone()
        } else {
            proof["premises"].clone()
        };
        let mut row = json!({
            "kind":kind, "claims":claims(&proof), "premises":premises, "receipt":format!("{name}/report.json"),
            "fingerprint":proof["fingerprint"],
        });
        if let Some(profile) = name.strip_prefix("source-object/") {
            let spec = read(&folder.join("spec.json"))?;
            if proof["profile"]["profile_name"] != profile
                || proof["machine"] != "checked"
                || proof["linkage"] != "unproved"
                || proof["executable"] != "not-claimed"
                || proof["binding"]["spec"] != canonical_digest(&spec)?
            {
                return Err(format!("wrong object transfer for {profile}"));
            }
            row["profile"] = json!(profile);
            row["machine"] = proof["machine"].clone();
            row["linkage"] = proof["linkage"].clone();
        }
        rows.insert(name.to_owned(), row);
    }
    let rows = Value::Object(rows);
    super::super::projects(&rows, full)?;
    Ok(rows)
}
