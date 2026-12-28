use super::{array, backlog, object, read};
use crate::{canonical_digest, Result};
use serde_json::{json, Value};
use std::path::Path;

use super::rows::reconcile;

const PROFILES: [&str; 2] = ["dev", "release"];

/// Reconcile retained compiler inventories with selected proofs and operation
/// listings. This checks source identity and accounting, without replaying AnTT.
pub fn ledger(root: &Path, revision: &str, full: bool) -> Result<Value> {
    let summary: Value = read(&root.join("summary.json"))?;
    if revision.is_empty()
        || summary["passed"] != true
        || summary["source_revision"] != revision
        || summary["scope"] != if full { "full" } else { "source-contracts" }
        || summary["coverage"]["source_dirty"] != false
        || summary["coverage"] != backlog(&root.join("inventory"))?
    {
        return Err("stale selected source run or mismatched production inventory".into());
    }
    let mut builds = Vec::new();
    let mut handoff = Value::Null;
    for suffix in if full { &["", "-all"][..] } else { &[""][..] } {
        let directory = format!("handoff{suffix}");
        let folder = root.join(&directory);
        let public = root.join(format!("public{suffix}"));
        let mut coverage: Value = read(&public.join("coverage.json"))?;
        let specs: Value = read(&public.join("specification.json"))?;
        let ledger: Value = read(&folder.join("summary.json"))?;
        let fingerprint = coverage
            .as_object_mut()
            .and_then(|o| o.remove("fingerprint"))
            .ok_or("missing coverage fingerprint")?;
        let selection = &coverage["unexamined"]["features"];
        let axes = array(selection, "axes")?;
        let requested = if suffix.is_empty() { &[][..] } else { axes };
        if coverage["kind"] != "rust-workspace-coverage"
            || coverage["schema_version"] != 1
            || coverage["whole_driver"] != "unproved"
            || coverage["source_revision"] != revision
            || coverage["source_dirty"] != false
            || !object(&coverage, "packages")?
                .keys()
                .map(String::as_str)
                .eq(["scylla", "scylla_cql", "scylla_cql_core", "scylla_macros"])
            || axes.is_empty()
            || selection["except"] != json!({"default_switch":true,"requested":requested})
            || fingerprint != canonical_digest(&coverage)?
            || specs["kind"] != "driver-public-specification"
            || specs["revision"] != revision
            || specs["implementation"] != "unproved"
            || specs["inventory"] != fingerprint
            || specs["outside_selection"] != coverage["unexamined"]
            || ledger["outside_selection"] != coverage["unexamined"]
            || ledger["revision"] != revision
            || ledger["whole_driver"] != "unproved"
            || ledger["inventory"] != fingerprint
            || ledger["specification"] != canonical_digest(&specs)?
            || ledger["scope"] != selection["except"]
        {
            return Err(format!(
                "inconsistent source identity, scope or digest in {directory}"
            ));
        }
        if suffix.is_empty() {
            handoff = ledger["selected"].clone();
            check_handoff(root, &handoff, revision)?;
        }
        for report in [&coverage, &specs, &ledger] {
            if array(report, "profiles")?.len() != PROFILES.len() {
                return Err(format!("missing profile in {directory}"));
            }
        }
        for (index, profile) in PROFILES.iter().copied().enumerate() {
            let inventory = &coverage["profiles"][index];
            let spec = &specs["profiles"][index];
            let mut build = ledger["profiles"][index].clone();
            let filename = format!("{profile}.jsonl");
            if inventory["id"] != profile
                || inventory["status"] != "inventoried"
                || spec["profile"] != profile
                || build["id"] != profile
                || build["listing"] != filename
            {
                return Err(format!(
                    "missing {profile} operation listing in {directory}"
                ));
            }
            let annotations = reconcile(&folder.join(&filename), inventory, spec, &build)
                .map_err(|e| format!("{directory}/{filename}: {e}"))?;
            build["operations"] = json!(format!("{directory}/{filename}"));
            build["inventory"] = fingerprint.clone();
            build["specification"] = ledger["specification"].clone();
            build["request"] = ledger["scope"].clone();
            build["annotations"] = annotations;
            build["features"] = json!(if suffix.is_empty() {
                "default"
            } else {
                "including unstable"
            });
            builds.push(build);
        }
    }
    Ok(json!({"builds":builds,"handoff":handoff,"whole_driver":"unproved"}))
}

fn check_handoff(root: &Path, selected: &Value, revision: &str) -> Result<()> {
    crate::selection::handoff::validate(selected)?;
    let trace: Value = read(&root.join("handoff/source.json"))?;
    if selected["source"] != canonical_digest(&trace)?
        || selected["dependencies"] != trace["dependencies"]
        || selected["rejected"] != trace["controls"]
    {
        return Err("incomplete handoff selection".into());
    }
    for name in [
        "attempts",
        "completion",
        "limits",
        "paging",
        "placement",
        "pool",
        "prepared",
        "query",
        "session",
    ] {
        let directory = if name == "limits" {
            "execution-limits"
        } else {
            name
        };
        let filename = if matches!(name, "pool" | "session") {
            "summary.json"
        } else {
            "binding.json"
        };
        let data: Value = read(&root.join(directory).join(filename))?;
        let source = data.get("binding").unwrap_or(&data);
        let rev = source
            .get("source_revision")
            .or_else(|| source.get("revision"));
        if rev.and_then(Value::as_str) != Some(revision)
            || selected["dependencies"][name] != canonical_digest(&data)?
        {
            return Err(format!("changed handoff dependency {name}"));
        }
    }
    let mut previous = None;
    for (project, names) in [
        ("handoff", &["replacement", "resume", "teardown"][..]),
        ("progress", &["drain"][..]),
    ] {
        let path = root.join("handoff").join(project);
        let report: Value = read(&path.join("report.json"))?;
        let digest = canonical_digest(&report)?;
        if previous.as_ref() == Some(&digest) || object(&report, "kernels")?.len() != names.len() {
            return Err(format!("invalid {project} receipt"));
        }
        for &name in names {
            let law = &selected["properties"][name];
            let kernel = &report["kernels"][name];
            if law["project"] != project
                || law["outcome"] != "conditional"
                || law["receipt"] != digest
                || kernel["status"] != "checked"
                || kernel["exit_code"] != 0
                || kernel["command"][1] != "--kernel"
                || kernel["command"][2] != "both"
                || report["rejected"].get(name).is_none()
            {
                return Err(format!("changed conditional handoff law {name}"));
            }
        }
        previous = Some(digest);
    }
    Ok(())
}
