//! Check source and full selections against the contracts shipped with the gate.
//! Receipts describe a single run. They never determine what that run had to prove.

use crate::Result;
use serde_json::Value;
use std::collections::BTreeSet;

pub mod evidence;
pub(crate) mod handoff;
mod progress;
mod scalars;

pub use progress::{request_premises, validate_omissions};

const OUTCOMES: [&str; 6] = [
    "proved",
    "conditional",
    "violated",
    "unsupported",
    "unproved",
    "tool-error",
];

/// Validate the selected driver proofs. Decoder requests are checked by the matrix gate.
pub fn validate(selected: &Value, full: bool) -> Result<()> {
    if selected["whole_driver"] != "unproved" {
        return Err("a selected result cannot assert whole-driver success".into());
    }
    inventories(selected, full)?;
    projects(&selected["projects"], full)?;
    stream_and_linkage(&selected["stream"], &selected["linkage"])?;
    scalars::validate(&selected["scalar"], full)?;
    progress::validate(&selected["progress"], &selected["progress_controls"])?;
    handoff::validate(&selected["handoff"])
}

fn text(v: &Value) -> bool {
    v.as_str().is_some_and(|s| !s.is_empty())
}

fn populated(v: &Value) -> bool {
    match v {
        Value::Array(a) => !a.is_empty(),
        Value::Object(o) => !o.is_empty(),
        _ => false,
    }
}

fn exact_keys(v: &Value, keys: &[impl AsRef<str>]) -> bool {
    v.as_object().is_some_and(|obj| {
        obj.len() == keys.len() && keys.iter().all(|k| obj.contains_key(k.as_ref()))
    })
}

fn names(v: &Value, expected: &[&str]) -> bool {
    // Some producers retain the underlying evidence keyed by name, while
    // others report the list of names. Require exactly one of each.
    if let Some(array) = v.as_array() {
        array.len() == expected.len() && expected.iter().all(|k| array.iter().any(|s| s == k))
    } else {
        exact_keys(v, expected)
    }
}

fn count(v: &Value) -> Result<u64> {
    v.as_u64()
        .ok_or_else(|| "expected a nonnegative compiler operation count".into())
}

fn total<'a>(values: impl IntoIterator<Item = &'a Value>) -> Result<u64> {
    values.into_iter().try_fold(0u64, |sum, value| {
        sum.checked_add(count(value)?)
            .ok_or_else(|| "compiler operation count overflow".into())
    })
}

fn inventory(row: &Value) -> Result<()> {
    let definitions = count(&row["definitions"])?;
    let reachable = count(&row["reachable_definitions"])?;
    let population = total(
        [
            "definitions",
            "instances",
            "aliases",
            "boundaries",
            "unsafe_impls",
        ]
        .map(|key| &row[key]),
    )?;
    let totals = |key: &str| -> Result<u64> {
        let items = row[key]
            .as_object()
            .ok_or_else(|| format!("missing operation {key}"))?;
        if key == "outcomes" && items.keys().any(|name| !OUTCOMES.contains(&name.as_str())) {
            return Err("unrecognized compiler operation outcome".into());
        }
        total(items.values())
    };
    if !text(&row["sha256"])
        || !text(&row["operations"])
        || count(&row["roots"])? == 0
        || reachable == 0
        || reachable > definitions
        || totals("annotations")? != definitions
        || totals("outcomes")? != population
    {
        return Err("unaccounted compiler operations".into());
    }
    Ok(())
}

fn inventories(selected: &Value, full: bool) -> Result<()> {
    let builds = selected["builds"]
        .as_array()
        .ok_or("missing operation inventory")?;
    let features = if full {
        &["default", "including unstable"][..]
    } else {
        &["default"][..]
    };
    if builds.len() != 2 * features.len() || selected["async_clean_replay"] != full {
        return Err("missing operation inventory or replay".into());
    }
    for (feature, pair) in features.iter().zip(builds.as_chunks::<2>().0) {
        for (profile, row) in ["dev", "release"].into_iter().zip(pair) {
            if row["features"] != *feature || row["id"] != profile {
                return Err(format!("missing {feature} {profile} operation inventory"));
            }
            inventory(row)?;
        }
    }
    Ok(())
}

const PROJECTS: &[(&str, &[&str])] = &[
    (
        "rust-async-transfer",
        &[
            "fallthrough",
            "nested/transfer",
            "reader/turn/transfer",
            "retirement/lifetime",
        ],
    ),
    ("rust-dispatch", &["extensions/dispatch"]),
    (
        "rust-source-object",
        &["source-object/dev", "source-object/release"],
    ),
    (
        "safety-model",
        &[
            "attempts/model",
            "codec/positive",
            "extensions/positive",
            "frames/positive",
            "interference/stream/proof",
            "metadata/safety",
            "paging/model",
            "placement/safety",
            "pool/safety",
            "ports",
            "prepared/safety",
            "public/model",
            "query/model",
            "reader/ReadDispatch",
            "readers",
            "session/model",
            "setup/safety",
            "writer/safety",
        ],
    ),
    (
        "temporal-model",
        &[
            "allocation",
            "execution-limits/model",
            "metadata/progress",
            "observers/model",
            "paging/progress",
            "placement/progress",
            "poll-work",
            "pool/progress",
            "prepared/progress",
            "progress",
            "reader/ReadChunks",
            "retirement/age",
            "retry/model",
            "session/progress",
            "setup/temporal",
            "writer/progress",
        ],
    ),
];

fn project_kinds(full: bool) -> impl Iterator<Item = (&'static str, &'static str)> {
    PROJECTS
        .iter()
        .flat_map(|(kind, paths)| paths.iter().map(move |path| (*path, *kind)))
        .chain(full.then_some(("public-all/model", "safety-model")))
}

/// Required paths and proof kinds for the worker and the standalone gate.
pub fn required_projects(full: bool) -> Value {
    Value::Object(
        project_kinds(full)
            .map(|(path, kind)| (path.to_owned(), Value::from(kind)))
            .collect(),
    )
}

fn projects(rows: &Value, full: bool) -> Result<()> {
    let mut unmatched = rows
        .as_object()
        .ok_or("missing proof projects")?
        .keys()
        .map(String::as_str)
        .collect::<BTreeSet<_>>();
    for (path, kind) in project_kinds(full) {
        let proof = &rows[path];
        if !unmatched.remove(path)
            || proof["kind"] != kind
            || proof["receipt"] != format!("{path}/report.json")
            || !populated(&proof["claims"])
            || !text(&proof["fingerprint"])
        {
            return Err(format!("incomplete proof project {path}"));
        }
    }
    if !unmatched.is_empty() {
        return Err(format!("unexpected proof projects {unmatched:?}"));
    }
    for profile in ["dev", "release"] {
        let proof = &rows[format!("source-object/{profile}")];
        if proof["profile"] != profile
            || proof["machine"] != "checked"
            || proof["linkage"] != "unproved"
            || !populated(&proof["premises"])
            || !names(
                &proof["claims"],
                &[
                    "scylla::client::driver_config::positive_timeout",
                    "scylla::routing::sharding::bias_token",
                ],
            )
        {
            return Err(format!("missing {profile} object transfer"));
        }
    }
    Ok(())
}

fn stream_and_linkage(stream: &Value, link: &Value) -> Result<()> {
    let certs = &stream["certificates"];
    if stream["profile"] != "dev"
        || stream["outcome"] != "conditional"
        || stream["symbols"] != 23
        || stream["paths"].as_u64().unwrap_or(0) == 0
        || !populated(&stream["premises"])
        || !populated(&stream["handoff"])
        || !names(&stream["fairness"], &["delivery", "scheduler"])
        || !exact_keys(certs, &["events", "progress"])
        || !text(&certs["events"])
        || !text(&certs["progress"])
    {
        return Err("incomplete stream event transfer".into());
    }
    if link["entry"] != "_start"
        || !text(&link["exchange"])
        || !populated(&link["premises"])
        || link["outcome"] != "conditional"
        || link["session"] != "unproved"
        || &link["upstream"] != certs
        || !names(
            &link["obligations"],
            &["entry", "providers", "allocation", "runtime", "request"],
        )
    {
        return Err("incomplete Session linkage or exchange".into());
    }
    Ok(())
}
