//! Recheck progress on the retained finite send_request graph, including each
//! counterexample produced by dropping one fairness condition.

use super::{count, object, string, Result, Value, JUSTICE};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

const ENTRY: &str = "entry/entry";
const TARGETS: [&str; 2] = ["3.ready/ready", "entry/ready"];

fn names(value: &Value) -> Result<BTreeSet<&str>> {
    let list = value.as_array().ok_or("missing graph entries")?;
    let unique: BTreeSet<_> = list.iter().map(string).collect::<Result<_>>()?;
    if unique.len() != list.len() {
        return Err("duplicate graph entry".into());
    }
    Ok(unique)
}

pub(super) fn check(spec: &Value, diagnostics: &Value) -> Result<()> {
    let graph = &spec["concrete"];
    let model = &spec["abstract"];
    let states = names(&graph["states"])?;
    let targets = json!({"entry/ready":"ready","3.ready/ready":"ready"});
    let premises = object(&spec["premises"])?.keys().collect::<Vec<_>>();
    if spec["claims"]
        != json!({"outer":{"kind":"progress", "trigger":[ENTRY], "outcome":TARGETS,
                                      "allowed_premises":premises}})
        || graph["initial"] != ENTRY
        || model["initial"] != ENTRY
        || graph["terminal"] != targets
        || model["terminal"] != targets
        || !states.contains(ENTRY)
        || TARGETS.iter().any(|target| !states.contains(target))
        || diagnostics["status"] != "checked"
        || diagnostics["progress"]
            != json!({"status":"checked", "justice":JUSTICE, "triggers":1,
                                              "pending":states.len() - TARGETS.len()})
    {
        return Err("different request progress claim".into());
    }
    let edges = object(&graph["transitions"])?;
    let alpha = object(&spec["abstraction"])?;
    let abstract_states = names(&model["states"])?;
    let projection = object(&model["transitions"])?;
    let rank = object(&diagnostics["silent_rank"])?;
    let enabled = object(&diagnostics["enabled"])?;
    let ranks = rank.values().map(count).collect::<Result<BTreeSet<_>>>()?;
    if alpha.len() != states.len()
        || enabled.len() != states.len()
        || rank.len() != states.len()
        || ranks.into_iter().ne(0..states.len() as u64)
    {
        return Err("missing state or invalid silent rank".into());
    }
    let mut successors = BTreeMap::new();
    for &state in &states {
        let image = string(alpha.get(state).ok_or("missing abstract image")?)?;
        if !abstract_states.contains(image)
            || (image == ENTRY) != (state == ENTRY)
            || graph["terminal"][state] != model["terminal"][image]
        {
            return Err("changed terminal or trigger projection".into());
        }
        let labels = names(enabled.get(state).ok_or("missing enabled transitions")?)?;
        let expected = edges
            .iter()
            .filter(|(_, e)| e["from"] == state)
            .map(|(k, _)| k.as_str())
            .collect();
        if labels != expected || (labels.is_empty() != TARGETS.contains(&state)) {
            return Err("changed enabled transitions".into());
        }
        successors.insert(state, labels);
    }
    for edge in edges.values() {
        let (src, dst) = (string(&edge["from"])?, string(&edge["to"])?);
        if !states.contains(src) || !states.contains(dst) || edge.get("event").is_none() {
            return Err("unknown request transition".into());
        }
        if edge["event"].is_null() {
            if alpha[src] != alpha[dst]
                || count(rank.get(src).ok_or("missing rank")?)?
                    <= count(rank.get(dst).ok_or("missing rank")?)?
            {
                return Err("invalid silent request step".into());
            }
        } else if projection
            .values()
            .filter(|e| {
                e["from"] == alpha[src] && e["to"] == alpha[dst] && e["event"] == edge["event"]
            })
            .count()
            != 1
        {
            return Err("inconsistent abstract request transition".into());
        }
    }
    let fairness = object(&graph["fairness"])?;
    if fairness.keys().map(String::as_str).ne(JUSTICE) {
        return Err("different request justice conditions".into());
    }
    let mut services = BTreeMap::new();
    for (name, labels) in fairness {
        let labels = names(labels)?;
        if labels.iter().any(|k| !edges.contains_key(*k)) {
            return Err("unknown fairness transition".into());
        }
        services.insert(name, labels);
    }

    // Both terminal states stop. Every other state must have a path to
    // termination. A recurrent component with an edge for every service
    // would also permit a fair infinite execution avoiding termination.
    let mut reach = BTreeMap::new();
    for &start in &states {
        let mut seen = BTreeSet::new();
        let mut todo = vec![start];
        while let Some(state) = todo.pop() {
            if seen.insert(state) {
                for &step in &successors[state] {
                    todo.push(string(&edges[step]["to"])?);
                }
            }
        }
        if (start == ENTRY && seen != states) || !TARGETS.iter().any(|t| seen.contains(t)) {
            return Err("unreachable request state or no fair continuation".into());
        }
        reach.insert(start, seen);
    }
    for (&state, reachable) in &reach {
        let mut internal = BTreeSet::new();
        for &src in reachable.iter().filter(|&&s| reach[s].contains(state)) {
            for &id in &successors[src] {
                let dst = string(&edges[id]["to"])?;
                if reach[dst].contains(state) {
                    internal.insert(id);
                }
            }
        }
        if services.values().all(|set| !internal.is_disjoint(set)) {
            return Err("fair cycle avoids the request outcome".into());
        }
    }

    // Validate concrete edges as well as the linked-cycle shape checked by
    // the summary gate. Each cycle must satisfy exactly the other services.
    for omitted in JUSTICE {
        let witness = &diagnostics["omitted"][omitted];
        if witness["prefix"] != json!([])
            || witness["trigger"] != ENTRY
            || witness["triggers"] != 1
            || witness["pending"] != states.len() - TARGETS.len()
        {
            return Err("different omission trigger".into());
        }
        let mut current = ENTRY;
        let mut cycle = BTreeSet::new();
        for part in ["suffix", "cycle"] {
            let start = current;
            for triple in witness[part].as_array().ok_or("missing request trace")? {
                let step = string(&triple[1])?;
                let edge = edges.get(step).ok_or("unknown omission transition")?;
                if triple != &json!([current, step, edge["to"]]) || edge["from"] != current {
                    return Err("disconnected omission trace".into());
                }
                current = string(&edge["to"])?;
                if part == "cycle" {
                    cycle.insert(step);
                }
            }
            if part == "cycle" && current != start {
                return Err("open omission cycle".into());
            }
        }
        if services
            .iter()
            .any(|(name, set)| cycle.is_disjoint(set) != (name.as_str() == omitted))
        {
            return Err(format!("wrong fairness witness for {omitted}"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    // One wait per service. Each wait can loop forever only if its own
    // service is dropped. Both terminal outcomes are independently reachable.
    fn waiting() -> (Value, Value) {
        let mut states = vec![ENTRY, TARGETS[0], TARGETS[1]];
        states.extend(JUSTICE);
        let mut graph = json!({"states":states,"initial":ENTRY,
            "terminal":{"entry/ready":"ready","3.ready/ready":"ready"}});
        let mut diagnostic = json!({"status":"checked","progress":{"status":"checked","justice":JUSTICE,
            "triggers":1,"pending":10}});
        let mut alpha = json!({});
        for (i, state) in states.iter().enumerate() {
            alpha[state] = json!(state);
            diagnostic["silent_rank"][state] = json!(i);
            diagnostic["enabled"][state] = json!([]);
        }
        for (i, name) in JUSTICE.iter().enumerate() {
            let enter = format!("enter{i}");
            let leave = format!("leave{i}");
            for (from, event, to) in [
                (ENTRY, enter.as_str(), *name),
                (*name, *name, *name),
                (*name, leave.as_str(), TARGETS[i % 2]),
            ] {
                graph["transitions"][event] = json!({"from":from,"event":event,"to":to});
                diagnostic["enabled"][from]
                    .as_array_mut()
                    .unwrap()
                    .push(json!(event));
            }
            let remaining = JUSTICE
                .iter()
                .filter(|other| *other != name)
                .collect::<Vec<_>>();
            graph["fairness"][name] = json!(remaining);
            diagnostic["omitted"][name] = json!({"prefix":[],"suffix":[[ENTRY,enter,name]],
                "cycle":[[name,name,name]],"trigger":ENTRY,"triggers":1,"pending":10,
                "status":"violated","justice":remaining});
        }
        (
            json!({"concrete":graph,"abstract":graph,"abstraction":alpha,"premises":{},
          "claims":{"outer":{"kind":"progress","trigger":[ENTRY],"outcome":TARGETS,"allowed_premises":[]}}}),
            diagnostic,
        )
    }

    #[test]
    fn checks_recurrence_and_concrete_witness_paths() {
        let (mut spec, mut report) = waiting();
        check(&spec, &report).unwrap();
        // A cycle can have matching endpoints yet cite a different service's edge.
        report["omitted"][JUSTICE[0]]["cycle"][0][1] = json!(JUSTICE[1]);
        assert_eq!(
            check(&spec, &report).unwrap_err(),
            "disconnected omission trace"
        );
        spec["concrete"]["fairness"][JUSTICE[0]] = json!(JUSTICE);
        assert_eq!(
            check(&spec, &report).unwrap_err(),
            "fair cycle avoids the request outcome"
        );
    }
}
