//! Conditional transfers and the service omissions that demonstrate why
//! their environment assumptions are needed.

use super::{exact_keys, text};
use crate::Result;
use serde::Deserialize;
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::sync::OnceLock;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Premises {
    library: BTreeMap<String, String>,
    environment: BTreeMap<String, String>,
}

impl Premises {
    fn expand(&self) -> Map<String, Value> {
        let mut out = Map::new();
        for (owner, group) in [
            ("library", &self.library),
            ("environment", &self.environment),
        ] {
            for (name, statement) in group {
                out.insert(
                    name.clone(),
                    json!({"owner": owner, "statement": statement}),
                );
            }
        }
        out
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Async {
    project: String,
    lemmas: Vec<String>,
    fairness: Vec<String>,
    premises: Premises,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Completion {
    entries: Vec<String>,
    fairness: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Untimed {
    fairness: Vec<String>,
    premises: Premises,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    asynchronous: BTreeMap<String, Async>,
    completion: BTreeMap<String, Completion>,
    untimed: Untimed,
    runtime: String,
    services: BTreeMap<String, String>,
    async_rejections: Vec<String>,
    completion_rejections: Vec<String>,
    synchronous: String,
    finite_work: String,
}

fn plan() -> &'static Plan {
    static PLAN: OnceLock<Plan> = OnceLock::new();
    PLAN.get_or_init(|| {
        serde_json::from_str(include_str!("progress.json")).expect("bundled progress contracts")
    })
}

impl Plan {
    fn completion_premises(&self, claim: &Completion) -> Value {
        let mut out = json!({"rust":{"owner":"library", "statement":self.runtime}});
        for key in &claim.fairness {
            out[key] = json!({"owner":"environment", "statement":self.services[key]});
        }
        out
    }

    fn async_premises(&self, goal: &str) -> Value {
        let mut out = self.asynchronous[goal].premises.expand();
        // A deadline needs reservation safety, never eventual peer service.
        if goal == "timeout" {
            self.add_reservation_safety(&mut out);
        }
        Value::Object(out)
    }

    fn add_reservation_safety(&self, out: &mut Map<String, Value>) {
        let cancellation = &self.asynchronous["cancellation"];
        for (name, premise) in cancellation.premises.expand() {
            if !cancellation.fairness.contains(&name) {
                out.insert(format!("reservation.{name}"), premise);
            }
        }
    }

    fn untimed_premises(&self) -> Value {
        let mut out = self.untimed.premises.expand();
        self.add_reservation_safety(&mut out);
        for goal in ["capacity", "response", "repoll", "speculation"] {
            for (name, premise) in self.asynchronous[goal].premises.expand() {
                // Finite retries discharge this one premise for an unguarded await.
                if goal != "speculation" || name != "attempt" {
                    out.insert(format!("{goal}.{name}"), premise);
                }
            }
        }
        Value::Object(out)
    }
}

/// Expected premises for the ordinary dev send_request transfer, including
/// the two finite synchronous segments surrounding the nested poll.
pub fn request_premises() -> Value {
    let plan = plan();
    let mut nested = Map::new();
    for goal in ["capacity", "response"] {
        for (name, premise) in plan.asynchronous[goal].premises.expand() {
            nested.insert(format!("poll3/{goal}/{name}"), premise);
        }
    }
    nested.insert(
        "poll3/response/finite-work".into(),
        json!({"owner":"environment", "statement":plan.finite_work}),
    );
    for phase in ["entry", "3.ready"] {
        nested.insert(
            format!("{phase}/synchronous"),
            json!({"owner":"library", "statement":plan.synchronous}),
        );
    }
    Value::Object(nested)
}

fn matches_list(v: &Value, expected: &[impl AsRef<str>]) -> bool {
    v.as_array().is_some_and(|a| {
        a.iter()
            .map(Value::as_str)
            .eq(expected.iter().map(|s| Some(s.as_ref())))
    })
}

fn validate_cycle(name: &str, witness: &Value, services: &[&str]) -> Result<()> {
    let invalid = || format!("invalid progress control cycle for {name}");
    let cycle = witness["cycle"].as_array().ok_or_else(invalid)?;
    if witness["status"] != "violated"
        || !matches_list(&witness["justice"], services)
        || cycle.is_empty()
    {
        return Err(invalid());
    }
    for (edge, next) in cycle.iter().zip(cycle.iter().cycle().skip(1)) {
        if !edge
            .as_array()
            .is_some_and(|e| e.len() == 3 && e.iter().all(text))
            || edge[2] != next[0]
        {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Every service must have a counterexample with just that service removed.
pub fn validate_omissions(name: &str, omitted: &Value, services: &[&str]) -> Result<()> {
    if !exact_keys(omitted, services) {
        return Err(format!("incomplete progress controls for {name}"));
    }
    for &service in services {
        let mut remaining: Vec<_> = services.iter().copied().filter(|s| *s != service).collect();
        remaining.sort_unstable();
        validate_cycle(&format!("{name}/{service}"), &omitted[service], &remaining)?;
    }
    Ok(())
}

fn validate_claim(
    key: &str,
    project: &str,
    row: &Value,
    premises: Value,
    services: &[String],
) -> Result<()> {
    if row["outcome"] != "conditional"
        || row["premises"] != premises
        || row["project"] != project
        || row["theorem"] != "transfer.conclusion0"
    {
        return Err(format!("changed conditional claim or premises for {key}"));
    }
    validate_omissions(key, &row["omitted"], &refs(services))
}

fn refs(names: &[String]) -> Vec<&str> {
    names.iter().map(String::as_str).collect()
}

pub(super) fn validate(rows: &Value, controls: &Value) -> Result<()> {
    let plan = plan();
    if rows.as_object().map(Map::len) != Some(plan.asynchronous.len() + plan.completion.len()) {
        return Err("missing or extra conditional progress claim".into());
    }
    for (name, law) in &plan.asynchronous {
        let key = format!("async/{name}");
        let row = &rows[&key];
        if !matches_list(&row["lemmas"], &law.lemmas) {
            return Err(format!("missing conditional lemma for {key}"));
        }
        validate_claim(
            &key,
            &law.project,
            row,
            plan.async_premises(name),
            &law.fairness,
        )?;
    }
    for (mode, law) in &plan.completion {
        let key = format!("completion/{mode}");
        let row = &rows[&key];
        if !matches_list(&row["entries"], &law.entries) {
            return Err(format!("changed conditional entries for {key}"));
        }
        validate_claim(
            &key,
            &key,
            row,
            plan.completion_premises(law),
            &law.fairness,
        )?;
    }
    if !exact_keys(controls, &["async", "completion", "untimed"]) {
        return Err("incomplete progress controls".into());
    }
    let mut rejected = controls["async"]
        .as_array()
        .ok_or("missing async controls")?
        .iter()
        .map(Value::as_str)
        .collect::<Option<Vec<_>>>()
        .ok_or("invalid async controls")?;
    rejected.sort_unstable();
    if rejected != refs(&plan.async_rejections) {
        return Err("missing or duplicate async control".into());
    }
    let completion = &controls["completion"];
    if completion.as_object().map(Map::len)
        != Some(plan.completion_rejections.len() + plan.completion.len())
        || !plan
            .completion_rejections
            .iter()
            .all(|name| text(&completion[name]))
    {
        return Err("incomplete completion controls".into());
    }
    for (mode, law) in &plan.completion {
        let key = format!("stall-{mode}");
        validate_cycle(&key, &completion[&key], &refs(&law.fairness))?;
    }
    let untimed = &controls["untimed"];
    if untimed["premises"] != plan.untimed_premises() {
        return Err("changed untimed control premises".into());
    }
    validate_omissions(
        "untimed",
        &untimed["omitted"],
        &refs(&plan.untimed.fairness),
    )
}
