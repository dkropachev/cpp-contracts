//! Validate the conditional request proof and the executable and benchmark jobs.

use crate::{digest, selection, Result};
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;

mod certificate;
mod controls;
mod events;
mod evidence;
mod graph;
pub use controls::controls;
pub use events::event_report;
pub use evidence::request_summary;

const STAGES: [&str; 2] = ["empty", "primed"];
pub const JUSTICE: [&str; 9] = [
    "poll3/capacity/delivery",
    "poll3/capacity/queue",
    "poll3/capacity/scheduler",
    "poll3/response/acquisition",
    "poll3/response/delivery",
    "poll3/response/detection",
    "poll3/response/finite-work",
    "poll3/response/network",
    "poll3/response/scheduler",
];

fn object(value: &Value) -> Result<&Map<String, Value>> {
    value
        .as_object()
        .ok_or_else(|| "expected a JSON object".into())
}

fn string(value: &Value) -> Result<&str> {
    value
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| "expected a nonempty string".into())
}

fn count(value: &Value) -> Result<u64> {
    value
        .as_u64()
        .ok_or_else(|| "expected a nonnegative integer".into())
}

fn hash(value: &Value) -> bool {
    value.as_str().is_some_and(|s| {
        s.len() == 64
            && s.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    })
}

fn receipts() -> Value {
    STAGES
        .into_iter()
        .map(|stage| {
            (
                stage.to_owned(),
                json!(format!("{stage}/progress/send_request/report.json")),
            )
        })
        .collect::<Map<_, _>>()
        .into()
}

fn progress_digest(row: &Value) -> Result<String> {
    digest(&json!({
        "premises": row["premises"], "omitted": row["omitted"],
        "sources": row["sources"], "certificate": row["certificate"]
    }))
}

/// Check a standalone matrix receipt. A conditional dev proof cannot cover release.
pub fn validate_request(row: &Value) -> Result<()> {
    if row["status"] != "conditional"
        || row["profiles"] != json!(["dev"])
        || row["source_correspondence"] != "adapter-replayed"
        || row["model_validity"] != "checked"
        || row["receipts"] != receipts()
        || row["justice"] != JUSTICE.len()
        || row["sources"] != 71
        || !hash(&row["certificate"])
    {
        return Err("incomplete dev request replay".into());
    }
    selection::validate_omissions("send_request", &row["omitted"], &JUSTICE)?;
    let digest = progress_digest(row)?;
    if row["premises"] != selection::request_premises()
        || row["digests"] != json!({"empty": digest, "primed": digest})
    {
        return Err("changed request replay premises or proof".into());
    }
    Ok(())
}

pub fn validate_benchmark(selected: &Value) -> Result<()> {
    if selected["warm_matches_cold"] != true
        || selected["edit_matches_fresh_verification"] != true
        || selected["stable"]["runtime"]["calls_per_sample"]
            .as_u64()
            .unwrap_or_default()
            == 0
    {
        return Err("missing runtime or incremental observations".into());
    }
    Ok(())
}

fn nonempty(value: &Value) -> bool {
    value.as_array().is_some_and(|a| !a.is_empty())
        || value.as_object().is_some_and(|o| !o.is_empty())
}

fn outcomes(row: &Value) -> Result<BTreeMap<String, u64>> {
    let mut totals = BTreeMap::new();
    let mut sum = 0u64;
    for (key, value) in object(&row["outcomes"])? {
        if !matches!(key.as_str(), "conditional" | "unsupported" | "unproved") {
            return Err("promoted result in executable matrix".into());
        }
        let n = count(value)?;
        sum = sum.checked_add(n).ok_or("executable outcome overflow")?;
        totals.insert(key.clone(), n);
    }
    if count(&row["roots"])? != sum {
        return Err("unaccounted executable roots".into());
    }
    Ok(totals)
}

/// Require two default-switch requests, each independently replayed in dev and release.
pub fn validate_loaded(selected: &Value, binding: &Value) -> Result<()> {
    const INVALID: &str = "incomplete executable matrix or promoted result";
    const DIVERGENT: &str = "stale or divergent executable replay";
    let space = &selected["space"];
    let axes = space["axes"].as_array().ok_or(INVALID)?;
    let requests =
        json!([{"defaults": true, "features": []}, {"defaults": true, "features": axes}]);
    let stable = count(&space["requests"])?.checked_mul(2).ok_or(INVALID)?;
    if selected["requests"] != requests
        || selected["selected_cells"] != 4
        || selected["stable_cells"] != stable
        || selected["missing_cells"] != stable.checked_sub(4).ok_or(INVALID)?
        || selected["outcomes"]["conditional"] != 4
        || selected["transferred"] != 0
        || selected["complete"] != false
        || selected["whole_executable"] != "unproved"
    {
        return Err(INVALID.into());
    }
    let driver = string(&binding["driver"])?;
    let verifier = string(&binding["verifier"])?;
    let variants = json!((0..11).collect::<Vec<_>>());
    let mut missing = Vec::new();
    for request in requests.as_array().ok_or(INVALID)? {
        for profile in ["dev", "release"] {
            missing.push((request, profile));
        }
    }
    let mut totals = BTreeMap::<String, u64>::new();
    for pair in object(&selected["builds"])?.values() {
        let cells = |stage: &str| {
            pair[stage]["cells"]
                .as_array()
                .filter(|rows| rows.len() == 2)
                .ok_or("missing executable replay")
        };
        for (cold, warm) in cells("empty")?.iter().zip(cells("primed")?) {
            let slot = missing
                .iter()
                .position(|(request, profile)| {
                    cold["request"] == **request && cold["profile"] == *profile
                })
                .ok_or(INVALID)?;
            missing.swap_remove(slot);
            for (row, cache) in [(cold, "empty"), (warm, "primed")] {
                let build = &row["build"];
                if build["revision"] != driver
                    || build["verifier"] != verifier
                    || build["cache"] != cache
                    || !nonempty(&row["premises"])
                    || !nonempty(&row["runtime_obligations"])
                    || row["executable"] != "unproved"
                    || row["outcomes"]["conditional"] != 1
                    || row["checked"]["variants"] != variants
                    || build["request"] != row["request"]
                    || build["profile"] != row["profile"]
                    || ["request", "profile", "outcomes", "checked", "premises"]
                        .iter()
                        .any(|key| row[key] != cold[key])
                {
                    return Err(DIVERGENT.into());
                }
                let counts = outcomes(row)?;
                if cache == "empty" {
                    for (key, n) in counts {
                        let total = totals.entry(key).or_default();
                        *total = total.checked_add(n).ok_or(INVALID)?;
                    }
                }
            }
        }
    }
    if !missing.is_empty() || totals != outcomes(selected)? {
        return Err(INVALID.into());
    }
    Ok(())
}
