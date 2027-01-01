//! The scheduler obligation starts at a wake for a saved, pending future.
//! It ends at the next poll. It says nothing about producing Ready.
use super::*;
use contracts_schema::canonical_json_sha256;
use std::fmt::Write;

pub(super) const MISSING_POLL: &str = "obligations.missing_poll_refutes_progress";

pub(super) fn resumptions(coroutine: &Value) -> Option<Vec<(u64, u64, u64)>> {
    let mut blocks = BTreeMap::new();
    for block in coroutine["poll_blocks"].as_array()? {
        let id = block["block"].as_u64()?;
        if blocks.insert(id, block).is_some() {
            return None;
        }
    }
    let entry = *blocks.get(&0)?;
    if entry["kind"] != "switch" || entry["cleanup"] != false {
        return None;
    }
    let mut cases = BTreeMap::new();
    for arm in entry["cases"].as_array()? {
        let tag = arm["value"].as_u64()?;
        let target = arm["target"].as_u64()?;
        if blocks.get(&target)?["cleanup"] != false || cases.insert(tag, target).is_some() {
            return None;
        }
    }
    let mut variants = BTreeSet::new();
    for v in coroutine["variants"].as_array()? {
        if !variants.insert(v["variant"].as_u64()?) {
            return None;
        }
    }
    // Walk only the initial and suspended dispatch arms. Completed and
    // poisoned states are not valid scheduling requests.
    let mut work = vec![*cases.get(&0)?];
    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    let mut pending = BTreeSet::new();
    while let Some(id) = work.pop() {
        if !seen.insert(id) {
            continue;
        }
        let block = *blocks.get(&id)?;
        if block["cleanup"].as_bool()? {
            continue;
        }
        if block["kind"] == "return" {
            match block["result_variant"].as_str()? {
                "Ready" => (),
                "Pending" => {
                    let tag = block["saved_variant"].as_u64()?;
                    if tag < 3 || !variants.contains(&tag) {
                        return None;
                    }
                    let target = *cases.get(&tag)?;
                    pending.insert(tag);
                    result.push((id, tag, target));
                    work.push(target);
                }
                _ => return None,
            }
        } else {
            for next in block["successors"].as_array()? {
                work.push(next.as_u64()?);
            }
        }
    }
    if pending != variants.range(3..).copied().collect()
        || pending != cases.range(3..).map(|(v, _)| *v).collect()
        || blocks
            .iter()
            .any(|(id, b)| b["result_variant"] == "Pending" && !seen.contains(id))
    {
        return None;
    }
    Some(result)
}

pub(super) fn project(raw: &RawRustFunction) -> Option<AnTTProjectInput> {
    let mut names = Vec::new();
    let mut ids = BTreeSet::new();
    for c in &raw.coroutines {
        let id = c["def_hash"].as_str()?;
        if id.is_empty() || !ids.insert(id) {
            return None;
        }
        let digest = canonical_json_sha256(c).ok()?;
        for (block, tag, target) in resumptions(c)? {
            names.push(format!("pending_{digest}_b{block}_v{tag}_to{target}"));
        }
    }
    if names.is_empty() {
        return None;
    }
    let mut text = String::from(
        "pub mod Temporal
from Prim.Native.Nat use ℕ, zero
from std.Bool use true, false
from std.Path use ◌≡◌, refl
from obligations.Temporal use Leads, compose, propagate, now

pub data Resume : Type 0 where
",
    );
    for name in &names {
        writeln!(text, "  {name} : Resume").unwrap();
    }
    text.push_str(
        "
pub progress_leads_ok : (Wake Run Poll : Resume → ℕ → Type 0) →
  ((s : Resume) → Leads (Wake s) (Run s)) →
  ((s : Resume) → Leads (Run s) (Poll s)) →
  (s : Resume) → Leads (Wake s) (Poll s)
",
    );
    for name in &names {
        writeln!(text, "progress_leads_ok Wake Run Poll deliver schedule {name} = compose (deliver {name}) (schedule {name})").unwrap();
    }
    // Omitting delivery admits an always-woken, never-runnable trace.
    // Omitting polling admits an always-runnable, never-polled trace.
    text.push_str(
        "
abbrev pub Always : ℕ → Type 0
Always t = true ≡ true

abbrev pub Never : ℕ → Type 0
Never t = false ≡ true

pub impossible : Leads Always Never → false ≡ true
impossible step = propagate step (λ t h. h) zero refl

pub omission_refutes_progress : (Leads Never Never → Leads Always Never) → false ≡ true
omission_refutes_progress claim = impossible (claim (λ t p. now p))

pub missing_poll_refutes_progress : (Leads Always Always → Leads Always Never) → false ≡ true
missing_poll_refutes_progress claim = impossible (claim (λ t p. now p))
",
    );
    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("asynchronous/Temporal", "src/Temporal.antt")
        .ok()?;
    project.add_file("src/Lib.antt", text);
    project.show_theorem("obligations.progress_leads_ok");
    project.show_theorem("obligations.omission_refutes_progress");
    project.show_theorem(MISSING_POLL);
    Some(project)
}
