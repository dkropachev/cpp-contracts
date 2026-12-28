//! Production inventory selection and reconciliation of retained operation listings.

use crate::Result;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

mod collect;
mod graph;
mod ledger;
mod rows;

pub use collect::collect;
pub use ledger::ledger;

const PACKAGES: [&str; 3] = ["scylla-cql-core", "scylla-cql", "scylla"];

// The same method may occur on several types, including in the same source file.
const TARGETS: &[(&str, &str, &str)] = &[
    ("scylla-cql-core/src/frame/types.rs", "",
     "zig_zag_encode zig_zag_decode unsigned_vint_encode unsigned_vint_decode vint_encode vint_decode read_raw_bytes read_value"),
    ("scylla/src/client/driver_config.rs", "", "positive_millis"),
    ("scylla/src/routing/sharding.rs", "Sharder",
     "shard_of shard_of_source_port calculate_lowest_port_for_shard_in_range draw_source_port_for_shard draw_source_port_for_shard_from_range iter_source_ports_for_shard iter_source_ports_for_shard_from_range"),
    ("scylla/src/policies/retry/default.rs", "DefaultRetrySession", "decide_should_retry reset"),
    ("scylla/src/network/connection/stream_slots.rs", "StreamSlots", "allocate release complete fail_all submit"),
    ("scylla/src/network/connection/stream_slots.rs", "ResponseFuture", "poll"),
    ("scylla/src/network/connection/stream_slots.rs", "AllocatedStream", "drop release poll_response"),
    ("scylla/src/network/connection.rs", "RouterHandle", "send_request submit"),
    ("scylla/src/network/connection.rs", "Connection", "send_request"),
    ("scylla/src/policies/speculative_execution.rs", "", "execute"),
];

fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}

fn string<'a>(value: &'a Value, name: &str) -> Result<&'a str> {
    value[name]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("missing or invalid {name}"))
}

fn array<'a>(value: &'a Value, name: &str) -> Result<&'a [Value]> {
    value[name]
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| format!("expected array {name}"))
}

fn object<'a>(value: &'a Value, name: &str) -> Result<&'a serde_json::Map<String, Value>> {
    value[name]
        .as_object()
        .ok_or_else(|| format!("expected object {name}"))
}

// Skip the large MIR receipts. They are used for proofs, not for choosing targets.
#[derive(Deserialize)]
struct Inventory {
    kind: String,
    source_revision: String,
    source_dirty: bool,
    frontend: Value,
    profiles: [Profile; 2],
}

#[derive(Deserialize)]
struct Profile {
    id: String,
    status: String,
    configuration: Value,
    counts: Value,
    input_fingerprint: Value,
    definitions: Vec<Definition>,
}

#[derive(Deserialize, Serialize)]
struct Definition {
    qualified_name: String,
    target_id: String,
    source: Value,
    body_support: String,
    reason: Value,
    annotation: String,
}

fn counts(definitions: &[Definition]) -> Result<Value> {
    let mut counts = json!({"definitions":definitions.len(), "supported":0, "unsupported":0, "ready":0, "pending":0});
    for row in definitions {
        if !matches!(row.annotation.as_str(), "ready" | "pending")
            || !matches!(
                row.body_support.as_str(),
                "supported" | "unsupported" | "unexamined"
            )
            || row.target_id.is_empty()
            || row.qualified_name.is_empty()
        {
            return Err(format!("invalid inventory definition {}", row.target_id));
        }
        string(&row.source["begin"], "file")?;
        for key in [&row.annotation, &row.body_support] {
            counts[key] = json!(counts[key].as_u64().unwrap_or(0) + 1);
        }
    }
    Ok(counts)
}

/// Join three default dev inventories. An unmatched or ambiguous target is a gap.
pub fn backlog(directory: &Path) -> Result<Value> {
    let mut packages = json!({});
    let mut versions = BTreeSet::new();
    let mut identity = None;
    let mut definitions = Vec::new();
    for package in PACKAGES {
        let report: Inventory = read(&directory.join(package).join("inventory.json"))?;
        let [selected, other] = report.profiles;
        if report.kind != "rust-function-inventory"
            || selected.status != "extracted"
            || selected.id != "rust-dev"
            || selected.configuration["package"] != package
            || !selected.input_fingerprint.is_string()
            || selected.counts != counts(&selected.definitions)?
            || other.id != "rust-release"
            || other.status != "unexamined"
            || !other.definitions.is_empty()
        {
            return Err(format!(
                "unexpected inventory selection or counts for {package}"
            ));
        }
        // Only annotated functions contribute macro versions. Unannotated crates
        // can therefore have an empty observation with the same compiler.
        let mut frontend = report.frontend;
        let observed = frontend
            .get_mut("compiler_identity")
            .and_then(Value::as_object_mut)
            .and_then(|compiler| compiler.remove("macro_versions"))
            .and_then(|v| serde_json::from_value::<Vec<String>>(v).ok())
            .ok_or_else(|| format!("missing macro versions for {package}"))?;
        versions.extend(observed.iter().cloned());
        if versions.len() > 1 {
            return Err("inconsistent annotation macro versions".into());
        }
        let current = (report.source_revision, report.source_dirty, frontend);
        if identity.as_ref().is_some_and(|prior| prior != &current) {
            return Err(format!(
                "inconsistent source revision, dirty state or frontend for {package}"
            ));
        }
        identity = Some(current);
        packages[package] = json!({
            "macro_versions": observed, "configuration": selected.configuration,
            "counts": selected.counts, "unexamined": [other.id],
            "input_fingerprint": selected.input_fingerprint,
        });
        definitions.extend(selected.definitions);
    }
    let (revision, dirty, frontend) = identity.ok_or("no packages selected")?;
    let mut targets = Vec::new();
    let mut gaps = Vec::new();
    for &(source, owner, functions) in TARGETS {
        let owners = [
            format!("::{owner}::"),
            format!("::{owner} as "),
            format!("::{owner}<"),
        ];
        for name in functions.split_whitespace() {
            let suffix = format!("::{name}");
            let matches: Vec<_> = definitions
                .iter()
                .filter(|row| {
                    row.source["begin"]["file"] == source
                        && row.qualified_name.ends_with(&suffix)
                        && (owner.is_empty()
                            || owners.iter().any(|p| row.qualified_name.contains(p)))
                })
                .collect();
            match matches.as_slice() {
                [row] => targets.push(*row),
                _ => gaps.push(
                    json!({"source":source, "owner":owner, "name":name, "matches":matches.len()}),
                ),
            }
        }
    }
    Ok(
        json!({"packages":packages, "targets":targets, "gaps":gaps, "source_revision":revision,
              "source_dirty":dirty, "frontend":frontend}),
    )
}

#[cfg(test)]
mod tests;
