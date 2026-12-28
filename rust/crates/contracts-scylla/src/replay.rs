//! Validate the conditional request proof and the executable and benchmark jobs.

use crate::{digest, selection, Result};
use serde_json::{json, Map, Value};

mod certificate;
mod controls;
mod events;
mod evidence;
mod graph;
pub mod loaded;
pub use crate::benchmark::validate as validate_benchmark;
pub use controls::controls;
pub use events::event_report;
pub use evidence::request_summary;
pub use loaded::validate_loaded;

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
