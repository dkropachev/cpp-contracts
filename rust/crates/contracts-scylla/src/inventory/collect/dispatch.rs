//! Relate each promoted yield to the compiler's saved variant and entries in
//! both the poll and drop switches. No claim is made about the branches' effects.

use super::{array, Result};
use serde_json::{json, Value};

fn graph<'a>(frame: &'a Value, field: &str) -> Result<&'a [Value]> {
    let graph = frame[field]
        .as_array()
        .filter(|v| !v.is_empty())
        .ok_or_else(|| format!("missing {field} graph"))?;
    for (index, block) in graph.iter().enumerate() {
        let successors = array(block, "successors")?;
        if block["block"] != index
            || successors
                .iter()
                .any(|n| n.as_u64().is_none_or(|n| n >= graph.len() as u64))
        {
            return Err(format!("invalid {field} graph"));
        }
        if block["kind"] == "switch" {
            let targets = array(block, "cases")?
                .iter()
                .map(|c| &c["target"])
                .chain(std::iter::once(&block["otherwise"]));
            if !targets.eq(successors.iter()) {
                return Err("switch differs from compiler successors".into());
            }
        }
    }
    Ok(graph)
}

fn entry(block: &Value, variant: usize) -> Result<&Value> {
    if block["kind"] == "switch" {
        if let Some(case) = array(block, "cases")?
            .iter()
            .find(|c| c["value"] == variant)
        {
            return Ok(&case["target"]);
        }
    }
    Err("no distinct poll or drop dispatch for this suspension".into())
}

fn states(frame: &Value) -> Result<Vec<Value>> {
    let blocks = graph(frame, "blocks")?;
    let poll = graph(frame, "poll_blocks")?;
    let drop = graph(frame, "drop_blocks")?;
    let suspensions: Vec<_> = blocks.iter().filter(|b| b["kind"] == "suspend").collect();
    let variants = array(frame, "variants")?;
    // Unresumed, returned and poisoned occupy the first three variants.
    if variants.len() != suspensions.len() + 3 {
        return Err("suspension count differs from the saved layout".into());
    }
    let saved = array(frame, "saved")?;
    let mut states = Vec::new();
    for (index, block) in suspensions.into_iter().enumerate() {
        let id = index + 3;
        let variant = &variants[id];
        if variant["variant"] != id
            || variant["source"] != block["source"]
            || !array(variant, "fields")?
                .iter()
                .all(|f| saved.iter().any(|v| v["index"] == *f))
        {
            return Err("suspension differs from saved fields or source".into());
        }
        let poll_entry = entry(&poll[0], id)?;
        let drop_entry = entry(&drop[0], id)?;
        if block["cancel"].is_null()
            || block["successors"] != json!([block["resume"], block["cancel"]])
        {
            return Err("incomplete resume or cancellation edge".into());
        }
        states.push(json!({
            "variant":id, "suspend":block["block"], "resume":block["resume"], "cancel":block["cancel"],
            "saved":variant["fields"], "poll_entry":poll_entry, "drop_entry":drop_entry,
        }));
    }
    Ok(states)
}

pub(super) fn link(frame: &Value) -> Value {
    match states(frame) {
        Ok(states) => json!({"status":"linked","states":states,"reason":null}),
        Err(reason) => json!({"status":"unsupported","states":[],"reason":reason}),
    }
}
