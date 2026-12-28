//! Recompute a fair violating execution after removing each named service.
//! Traverse states in breadth-first order and steps in label order to match
//! the proof engine's deterministic choice among several valid cycles.

use super::{array, object, string};
use crate::Result;
use serde_json::{json, Value};
use std::collections::{btree_map::Entry, BTreeMap, BTreeSet};

// A terminal state has one implicit self-loop, which satisfies every service.
type Edge<'a> = (&'a str, Option<&'a str>, &'a str);
type Graph<'a> = BTreeMap<&'a str, Vec<Edge<'a>>>;
type Fairness<'a> = BTreeMap<&'a str, BTreeSet<&'a str>>;

struct Paths<'a> {
    order: Vec<&'a str>,
    parent: BTreeMap<&'a str, Option<Edge<'a>>>,
}

fn reach<'a>(graph: &Graph<'a>, starts: impl IntoIterator<Item = &'a str>) -> Paths<'a> {
    let mut order: Vec<_> = starts.into_iter().collect();
    let mut parent: BTreeMap<_, _> = order.iter().map(|&s| (s, None)).collect();
    let mut i = 0;
    while i < order.len() {
        for &edge in &graph[order[i]] {
            if let Entry::Vacant(slot) = parent.entry(edge.2) {
                slot.insert(Some(edge));
                order.push(edge.2);
            }
        }
        i += 1;
    }
    Paths { order, parent }
}

impl<'a> Paths<'a> {
    fn path(&self, mut end: &'a str) -> Result<Vec<Edge<'a>>> {
        let mut path = Vec::new();
        while let Some(edge) = self.parent.get(end).ok_or("unreachable cycle endpoint")? {
            path.push(*edge);
            end = edge.0;
        }
        path.reverse();
        Ok(path)
    }
}

struct Component<'a> {
    start: &'a str,
    predecessors: BTreeSet<&'a str>,
    edges: Vec<Edge<'a>>,
}

impl<'a> Component<'a> {
    // A strongly connected component is fair if an internal edge can
    // witness each remaining justice predicate, in any order.
    fn witnesses(&self, fairness: &Fairness, omit: &str) -> Option<Vec<Edge<'a>>> {
        let mut steps = Vec::new();
        for (name, labels) in fairness {
            if *name != omit {
                steps.push(
                    *self
                        .edges
                        .iter()
                        .find(|(_, id, _)| id.is_none_or(|id| labels.contains(id)))?,
                );
            }
        }
        if steps.is_empty() {
            steps.push(*self.edges.first()?);
        }
        Some(steps)
    }
}

fn components<'a>(graph: &Graph<'a>, order: &[&'a str]) -> Vec<Component<'a>> {
    let mut reverse: Graph = graph.keys().map(|&s| (s, Vec::new())).collect();
    for &(s, id, t) in graph.values().flatten() {
        reverse.entry(t).or_default().push((t, id, s));
    }
    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    for &start in order {
        if seen.contains(start) {
            continue;
        }
        let forward = reach(graph, [start]);
        let predecessors: BTreeSet<_> = reach(&reverse, [start]).order.into_iter().collect();
        let mut edges = Vec::new();
        for src in forward.order {
            if predecessors.contains(src) {
                seen.insert(src);
                edges.extend(
                    graph[src]
                        .iter()
                        .copied()
                        .filter(|e| predecessors.contains(e.2)),
                );
            }
        }
        if !edges.is_empty() {
            result.push(Component {
                start,
                predecessors,
                edges,
            });
        }
    }
    result
}

fn names(v: &Value) -> Result<BTreeSet<&str>> {
    let list = array(v)?;
    let values: BTreeSet<_> = list.iter().map(string).collect::<Result<_>>()?;
    if values.len() != list.len() {
        return Err("duplicate progress graph name".into());
    }
    Ok(values)
}

fn concrete(spec: &Value) -> Result<(Graph<'_>, Fairness<'_>)> {
    let system = &spec["concrete"];
    let mut graph: Graph = names(&system["states"])?
        .into_iter()
        .map(|s| (s, Vec::new()))
        .collect();
    let transitions = object(&system["transitions"])?;
    for (id, step) in transitions {
        let (src, dst) = (string(&step["from"])?, string(&step["to"])?);
        if !graph.contains_key(dst) {
            return Err("unknown progress destination".into());
        }
        graph
            .get_mut(src)
            .ok_or("unknown progress source")?
            .push((src, Some(id), dst));
    }
    for state in object(&system["terminal"])?.keys() {
        graph
            .get_mut(state.as_str())
            .ok_or("unknown terminal state")?
            .push((state, None, state));
    }
    let mut fairness = BTreeMap::new();
    for (key, ids) in object(&system["fairness"])? {
        let labels = names(ids)?;
        if labels.iter().any(|id| !transitions.contains_key(*id)) {
            return Err("unknown service edge".into());
        }
        fairness.insert(key.as_str(), labels);
    }
    Ok((graph, fairness))
}

// The speculation induction records a valid non-shortest path through
// previously consumed retries before reaching the selected trigger.
fn valid_prefix(graph: &Graph, initial: &str, prefix: &Value, trigger: &str) -> Result<bool> {
    let mut state = initial;
    for edge in array(prefix)? {
        let [src, id, dst] = array(edge)? else {
            return Ok(false);
        };
        let step = (string(src)?, Some(string(id)?), string(dst)?);
        if step.0 != state || !graph[state].contains(&step) {
            return Ok(false);
        }
        state = step.2;
    }
    Ok(state == trigger)
}

pub(super) fn check(spec: &Value, goal: &str, observed: &Value) -> Result<()> {
    let (graph, fairness) = concrete(spec)?;
    let initial = string(&spec["concrete"]["initial"])?;
    let claim = &spec["claims"][goal];
    if !graph.contains_key(initial)
        || claim["kind"] != "progress"
        || fairness.is_empty()
        || fairness
            .keys()
            .copied()
            .ne(object(observed)?.keys().map(String::as_str))
    {
        return Err(format!("missing omission control for {goal}"));
    }
    let from_start = reach(&graph, [initial]);
    if from_start.order.len() != graph.len() || graph.values().any(Vec::is_empty) {
        return Err(format!("incomplete concrete graph for {goal}"));
    }
    let triggers = names(&claim["trigger"])?;
    let outcomes = names(&claim["outcome"])?;
    let mut target = BTreeSet::new();
    let mut starts = Vec::new();
    for &state in &from_start.order {
        let image = string(&spec["abstraction"][state])?;
        if triggers.contains(image) {
            starts.push(state);
        }
        if outcomes.contains(image) {
            target.insert(state);
        }
    }
    // A violation must reach a trigger then avoid every target forever.
    let mut outside = graph.clone();
    outside.retain(|s, edges| {
        edges.retain(|e| !target.contains(e.2));
        !target.contains(s)
    });
    let pending = reach(
        &outside,
        starts.iter().copied().filter(|s| !target.contains(s)),
    );
    let all = components(&graph, &from_start.order);
    let cycles = components(&outside, &pending.order);
    for &omit in fairness.keys() {
        let viable: BTreeSet<_> = all
            .iter()
            .filter(|c| c.witnesses(&fairness, omit).is_some())
            .flat_map(|c| c.predecessors.iter())
            .collect();
        if viable.len() != graph.len() {
            return Err(format!("no fair continuation for {goal}/{omit}"));
        }
        let (start, steps) = cycles
            .iter()
            .find_map(|c| c.witnesses(&fairness, omit).map(|w| (c.start, w)))
            .ok_or_else(|| format!("no violating cycle for {goal}/{omit}"))?;
        let mut current = start;
        let mut cycle = Vec::new();
        for edge in steps {
            cycle.extend(reach(&outside, [current]).path(edge.0)?);
            cycle.push(edge);
            current = edge.2;
        }
        cycle.extend(reach(&outside, [current]).path(start)?);
        let suffix = pending.path(start)?;
        let origin = suffix.first().map_or(start, |e| e.0);
        let recorded = &observed[omit];
        let prefix_ok = if goal == "selection" {
            valid_prefix(&graph, initial, &recorded["prefix"], origin)?
        } else {
            recorded["prefix"] == json!(from_start.path(origin)?)
        };
        let justice: Vec<_> = fairness.keys().copied().filter(|&s| s != omit).collect();
        if !prefix_ok
            || recorded["trigger"] != origin
            || recorded["status"] != "violated"
            || recorded["pending"] != pending.order.len()
            || recorded["triggers"] != starts.len()
            || recorded["suffix"] != json!(suffix)
            || recorded["cycle"] != json!(cycle)
            || recorded["justice"] != json!(justice)
        {
            return Err(format!("changed {goal} control for {omit}"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    // The live task can indefinitely repeat either one of the two services.
    // Omitting one forces the counterexample to exhibit the other by name.
    fn waiting() -> (Value, Value) {
        let claim = json!({"kind":"progress","trigger":["active"],"outcome":["done"]});
        let spec = json!({
            "concrete": {
                "states":["entry","waiting","ready"], "initial":"entry","terminal":{"ready":"done"},
                "transitions":{
                    "enter":{"from":"entry","to":"waiting"},
                    "notify":{"from":"waiting","to":"waiting"},
                    "poll":{"from":"waiting","to":"waiting"},
                    "finish":{"from":"waiting","to":"ready"}
                },
                "fairness":{"delivery":["notify"],"scheduler":["poll"]}
            },
            "abstraction":{"entry":"entry","waiting":"active","ready":"done"},
            "claims":{"repoll":claim,"selection":claim}
        });
        let mut controls = json!({});
        for (omit, remain, step) in [
            ("delivery", "scheduler", "poll"),
            ("scheduler", "delivery", "notify"),
        ] {
            controls[omit] = json!({
                "status":"violated","trigger":"waiting","triggers":1,"pending":1,"justice":[remain],
                "prefix":[["entry","enter","waiting"]],"suffix":[],"cycle":[["waiting",step,"waiting"]]
            });
        }
        (spec, controls)
    }

    #[test]
    fn service_witness_must_replay_on_the_retained_graph() {
        let (spec, observed) = waiting();
        check(&spec, "repoll", &observed).unwrap();
        for (path, value) in [
            ("/delivery/cycle/0/1", json!("notify")),
            ("/delivery/justice", json!(["delivery"])),
            ("/scheduler/pending", json!(2)),
            ("/scheduler/trigger", json!("ready")),
            ("/scheduler/status", json!("checked")),
        ] {
            let mut changed = observed.clone();
            *changed.pointer_mut(path).unwrap() = value;
            assert!(check(&spec, "repoll", &changed).is_err(), "{path}");
        }

        let mut changed = spec;
        changed["concrete"]["fairness"]["scheduler"] = json!(["finish"]);
        assert!(check(&changed, "repoll", &observed)
            .unwrap_err()
            .contains("no violating cycle"));
        changed["concrete"]["fairness"]["scheduler"] = json!(["missing"]);
        assert!(check(&changed, "repoll", &observed)
            .unwrap_err()
            .contains("unknown service edge"));
    }

    #[test]
    fn only_speculation_allows_a_longer_valid_path_to_the_trigger() {
        let (spec, mut controls) = waiting();
        controls["delivery"]["prefix"]
            .as_array_mut()
            .unwrap()
            .push(json!(["waiting", "poll", "waiting"]));
        check(&spec, "selection", &controls).unwrap();
        assert!(check(&spec, "repoll", &controls).is_err());
        controls["delivery"]["prefix"][1][2] = json!("ready");
        assert!(check(&spec, "selection", &controls).is_err());
    }

    #[test]
    fn closes_a_multi_state_cycle_with_no_remaining_services() {
        let (mut spec, _) = waiting();
        spec["concrete"]["transitions"] = json!({
            "enter":{"from":"entry","to":"waiting"},
            "retry":{"from":"waiting","to":"entry"},
            "finish":{"from":"waiting","to":"ready"}
        });
        spec["concrete"]["fairness"] = json!({"delivery":["finish"]});
        let observed = json!({"delivery":{
            "status":"violated","trigger":"waiting","triggers":1,"pending":2,"justice":[],
            "prefix":[["entry","enter","waiting"]],"suffix":[],
            "cycle":[["waiting","retry","entry"],["entry","enter","waiting"]]
        }});
        check(&spec, "repoll", &observed).unwrap();
        spec["concrete"]["transitions"]
            .as_object_mut()
            .unwrap()
            .remove("finish");
        spec["concrete"]["fairness"]["delivery"] = json!([]);
        assert!(check(&spec, "repoll", &observed)
            .unwrap_err()
            .contains("incomplete concrete graph"));
    }
}
