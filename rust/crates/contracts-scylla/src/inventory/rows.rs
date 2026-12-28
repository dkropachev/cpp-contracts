use super::{array, graph::Graph, object, string};
use crate::{canonical_digest, Result};
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

fn issue(blocker: &str) -> Result<String> {
    let number = match blocker {
        "construct" | "constant" | "signature" | "enum" | "value" | "control" => 262,
        "borrow" | "place" | "unsafe" => 263,
        "generic" | "instance" | "shim" => 264,
        "closure" | "dispatch" | "indirect" => 265,
        "macro" | "export" => 266,
        "external" => 267,
        "async" | "drop" | "panic" => 268,
        "law" | "callee" => 269,
        _ => return Err(format!("unknown operation blocker {blocker}")),
    };
    Ok(format!(
        "https://github.com/dkropachev/cpp-contracts/issues/{number}"
    ))
}

fn boundary_cause(kind: &str) -> Result<&'static str> {
    Ok(match kind {
        "indirect-call" => "indirect",
        "trait-dispatch" | "declaration" => "dispatch",
        "function-item" | "call" | "function" => "external",
        "shim" => "shim",
        "drop" | "drop-glue" => "drop",
        "assert" => "panic",
        "constant" | "static" => "constant",
        "expansion" => "macro",
        "reexport" => "export",
        _ => return Err(format!("unknown boundary kind {kind}")),
    })
}

#[derive(Default, Serialize)]
struct Tally {
    roots: usize,
    complete_public_source_laws: usize,
    definitions: usize,
    reachable_definitions: usize,
    expanded: usize,
    aliases: usize,
    instances: usize,
    reachable_instances: usize,
    boundaries: usize,
    reachable_boundaries: usize,
    indirect: usize,
    unsafe_impls: usize,
    outcomes: BTreeMap<String, usize>,
    blockers: BTreeMap<String, usize>,
    #[serde(skip)]
    ready: usize,
}

struct Listing {
    reader: BufReader<File>,
    sha256: Sha256,
    tally: Tally,
    buffer: Vec<u8>,
    seen: BTreeSet<String>,
}

impl Listing {
    fn read(
        &mut self,
        key: &str,
        category: &str,
        public: bool,
        reached: Option<bool>,
    ) -> Result<Value> {
        self.buffer.clear();
        self.reader
            .read_until(b'\n', &mut self.buffer)
            .map_err(|e| e.to_string())?;
        if self.buffer.last() != Some(&b'\n') {
            return Err(format!("missing or truncated obligation {key}"));
        }
        self.sha256.update(&self.buffer);
        let row: Value =
            serde_json::from_slice(&self.buffer).map_err(|e| format!("obligation {key}: {e}"))?;
        if row["id"] != key
            || row["category"] != category
            || row["public"] != public
            || row.get("reachable") != Some(&json!(reached))
            || !self.seen.insert(key.to_owned())
        {
            return Err(format!("missing, duplicate or changed obligation {key}"));
        }
        let claims = array(&row, "claims")?;
        let outcome = string(&row, "outcome")?;
        string(&row, "reason")?;
        let tally = &mut self.tally;
        match row.get("blocker") {
            Some(Value::Null)
                if outcome == "conditional"
                    && row.get("issue") == Some(&Value::Null)
                    && !claims.is_empty() =>
            {
                tally.complete_public_source_laws += usize::from(public);
            }
            Some(Value::String(blocker))
                if matches!(outcome, "unproved" | "unsupported")
                    && row["issue"] == issue(blocker)? =>
            {
                *tally.blockers.entry(blocker.clone()).or_default() += 1;
            }
            _ => return Err(format!("inconsistent outcome, blocker or issue for {key}")),
        }
        *tally.outcomes.entry(outcome.into()).or_default() += 1;
        tally.roots += usize::from(public);
        tally.indirect += usize::from(row["kind"] == "indirect-call");
        let reachable = usize::from(reached == Some(true));
        match category {
            "definition" => {
                tally.definitions += 1;
                tally.reachable_definitions += reachable;
                tally.expanded += usize::from(!array(&row, "expansion")?.is_empty());
                tally.ready += usize::from(!row["annotation"].is_null());
            }
            "boundary" => {
                tally.boundaries += 1;
                tally.reachable_boundaries += reachable;
            }
            "instance" => {
                tally.instances += 1;
                tally.reachable_instances += reachable;
            }
            "alias" => tally.aliases += 1,
            "impl" => tally.unsafe_impls += 1,
            _ => return Err(format!("unknown category {category}")),
        }
        Ok(row)
    }

    fn finish(mut self, summary: &Value) -> Result<Value> {
        if !self
            .reader
            .fill_buf()
            .map_err(|e| e.to_string())?
            .is_empty()
        {
            return Err("extra obligation in listing".into());
        }
        if summary["sha256"] != hex::encode(self.sha256.finalize()) {
            return Err("operation listing SHA-256 mismatch".into());
        }
        let expected = json!(self.tally);
        for (field, count) in expected.as_object().unwrap() {
            if summary[field] != *count {
                return Err(format!("different operation count for {field}"));
            }
        }
        for cause in ["async", "drop", "panic"] {
            let count = self.tally.blockers.get(cause).copied().unwrap_or_default();
            if summary["exits"]["obligations"][cause] != count {
                return Err(format!("unmatched cleanup obligations for {cause}"));
            }
        }
        Ok(json!({"ready":self.tally.ready, "pending":self.tally.definitions-self.tally.ready}))
    }
}

struct SourceClaim {
    digest: String,
    callees: BTreeMap<String, String>,
    conditional: bool,
}

fn check_source_claim(
    key: &str,
    row: &Value,
    raw: &Value,
    profile: &Value,
    spec: Option<&Value>,
) -> Result<Option<SourceClaim>> {
    let mut candidate = None;
    for fact in array(row, "claims")? {
        if fact.get("profile").is_some() && fact["profile"] != profile["id"] {
            return Err(format!("claim from different profile for {key}"));
        }
        if fact["property"] == "structured-transfer"
            && (fact["definition"] != canonical_digest(raw)?
                || fact["operation"] != row["specification"]
                || fact["outcome"] != "conditional"
                || fact["profile"] != profile["id"])
        {
            return Err(format!("changed structured claim for {key}"));
        }
        if fact.get("covers").is_none() {
            continue;
        }
        let calls = array(&raw["boundaries"], "calls")?;
        let definitions = object(profile, "definitions")?;
        let operation = spec.unwrap_or(&fact["operation"]);
        if candidate.is_some()
            || operation.is_null()
            || fact["definition"] != canonical_digest(raw)?
            || fact["covers"] != canonical_digest(operation)?
            || fact["source_contract"] != "checked"
            || fact["source_outcome"] != "conditional"
            || array(fact, "calls")? != calls
            || (row["outcome"] == "conditional" && row["specification"] != fact["covers"])
        {
            return Err(format!("invalid whole-operation source claim {key}"));
        }
        let assumed = array(fact, "assumptions")?;
        let mut callees = BTreeMap::new();
        for call in calls {
            if let Some(target) = call["target"]
                .as_str()
                .filter(|t| definitions.contains_key(*t))
            {
                callees.insert(
                    target.into(),
                    string(&fact["callees"][target], "digest")?.into(),
                );
            } else if !assumed.contains(&call["name"]) {
                return Err(format!("missing external assumption for {key}"));
            }
        }
        if object(fact, "callees")?.len() != callees.len() {
            return Err(format!("changed callees for {key}"));
        }
        candidate = Some(SourceClaim {
            digest: string(fact, "digest")?.into(),
            callees,
            conditional: row["outcome"] == "conditional",
        });
    }
    Ok(candidate)
}

// A cycle of receipts cannot establish its own premises.
fn check_closure(claims: BTreeMap<&str, SourceClaim>) -> Result<()> {
    let mut checked = BTreeSet::new();
    loop {
        let before = checked.len();
        for (&id, claim) in &claims {
            if claim.callees.iter().all(|(callee, digest)| {
                checked.contains(callee.as_str()) && claims[callee.as_str()].digest == *digest
            }) {
                checked.insert(id);
            }
        }
        if before == checked.len() {
            break;
        }
    }
    for (key, claim) in claims {
        if claim.conditional != checked.contains(key) {
            return Err(format!("missing or mismatched callee proof for {key}"));
        }
    }
    Ok(())
}

pub(super) fn reconcile(
    path: &Path,
    profile: &Value,
    specs: &Value,
    summary: &Value,
) -> Result<Value> {
    let graph = Graph::build(profile, specs)?;
    let mut listing = Listing {
        reader: BufReader::new(File::open(path).map_err(|e| e.to_string())?),
        sha256: Sha256::new(),
        tally: Tally::default(),
        buffer: Vec::new(),
        seen: BTreeSet::new(),
    };
    let mut claims = BTreeMap::new();
    for (&key, node) in &graph.nodes {
        let raw = node.raw;
        let reached = graph.parents.contains_key(key);
        let public = graph.roots.contains(key);
        let mut dependencies: Vec<_> = node.edges.iter().map(|edge| json!(edge)).collect();
        for &(kind, detail) in &node.boundaries {
            let digest = canonical_digest(&json!([key, kind, detail]))?;
            let id = format!("boundary:{digest}");
            let row = listing.read(&id, "boundary", false, Some(reached))?;
            if row["owner"] != key
                || row["name"] != detail
                || row["kind"] != kind
                || (node.category != "alias" && row["unit"] != raw["unit"])
                || !array(&row, "dependencies")?.is_empty()
                || row.get("previous_blocker").unwrap_or(&row["blocker"]) != boundary_cause(kind)?
            {
                return Err(format!("changed boundary {id} of {key}"));
            }
            dependencies.push(json!(id));
        }
        let row = listing.read(key, node.category, public, Some(reached))?;
        let spec = specs["roots"].get(key);
        if row["kind"] != raw["kind"]
            || row["name"] != raw["name"]
            || (node.category != "alias" && row["unit"] != raw["unit"])
            || row.get("predecessor") != Some(&json!(graph.parents.get(key)))
            || array(&row, "dependencies")? != dependencies
            || (public && row["specification"] != canonical_digest(&specs["roots"][key])?)
            || (node.category == "instance"
                && (row["definition"] != raw["definition"] || row["substitution"] != raw["args"]))
        {
            return Err(format!(
                "changed operation identity, specification or dependencies for {key}"
            ));
        }
        if node.category == "definition" {
            if ["source", "stage", "expansion", "annotation"]
                .iter()
                .any(|f| row.get(*f) != raw.get(*f))
            {
                return Err(format!("changed definition source for {key}"));
            }
            if let Some(fact) = check_source_claim(key, &row, raw, profile, spec)? {
                claims.insert(key, fact);
            }
        }
    }
    for raw in array(profile, "unsafe_impls")? {
        let id = format!("impl:{}", string(raw, "id")?);
        let row = listing.read(&id, "impl", false, None)?;
        if row["kind"] != "unsafe"
            || row["source"] != raw["source"]
            || row["unit"] != raw["unit"]
            || row["name"] != format!("{} as {}", string(raw, "type")?, string(raw, "name")?)
            || !array(&row, "dependencies")?.is_empty()
        {
            return Err(format!("changed unsafe impl {id}"));
        }
    }
    check_closure(claims)?;
    listing.finish(summary)
}
