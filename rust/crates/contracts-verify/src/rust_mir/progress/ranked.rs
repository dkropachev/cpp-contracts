//! Turn compiler-checked predecessor transfers into simultaneous induction
//! over recursive definitions, or inside-out induction over nested loops.
//! Each step is tied to the issuing definition, full MIR and exact backedge.
use super::*;
use contracts_frontend_rust::RustExtractionReport;
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex};
use serde::Deserialize;
use std::fmt::Write;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Certificate {
    blocks: BTreeSet<u32>,
    loops: Vec<Step>,
    recursive_call: Option<Edge>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Step {
    header: u32,
    latch: u32,
    local: usize,
    depth: usize,
    slice: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Edge {
    block: u32,
    callee: String,
}

fn read(raw: &RawRustFunction) -> Option<(Certificate, String)> {
    let mir = &raw.mir_safety;
    let facts = &mir["loop_progress"];
    let cert = Certificate::deserialize(&facts["ranked"]).ok()?;
    let provider = mir["provider_hash"].as_str()?;
    let digest = mir["mir_sha256"].as_str()?;
    if raw.is_async
        || raw.is_unsafe
        || raw.is_generic
        || raw.def_hash.is_empty()
        || !raw.coroutines.is_empty()
        || !raw.cleanups.is_empty()
        || mir["has_unsafe_syntax"] != false
        || mir["has_normal_return"] != true
        || !is_valid_sha256_hex(digest)
        || provider.is_empty()
        || !cert.blocks.contains(&0)
        || cert.blocks.len() as u64 != mir["block_count"].as_u64()?
        || cert.blocks.len() != facts["ranked"]["blocks"].as_array()?.len()
        || !facts["counterexample"].is_null()
    {
        return None;
    }
    let binding = canonical_json_sha256(&(&raw.def_hash, provider, digest, facts)).ok()?;
    Some((cert, binding))
}

pub(crate) fn matches_rank(raw: &RawRustFunction, expr: &str) -> bool {
    let Some((cert, _)) = read(raw) else {
        return false;
    };
    let mut roots = cert.loops.iter().filter(|s| s.depth == 0);
    let index = match (roots.next(), roots.next(), &cert.recursive_call) {
        (Some(s), None, None) if !s.slice && s.local > 0 => s.local - 1,
        (None, None, Some(_)) => 0,
        _ => return false,
    };
    raw.parameters.get(index).is_some_and(|p| {
        p.name == expr.trim() && p.ty["kind"] == "integer" && p.ty["signed"] == false
    })
}

const PRELUDE: &str = "from Prim.Native.Nat use ℕ, zero, suc, ◌<◌

pub smaller : (n : ℕ) → n < suc n
smaller n = omega

";

pub(super) fn loops(raw: &RawRustFunction) -> Option<String> {
    let (cert, digest) = read(raw)?;
    let mir = &raw.mir_safety;
    if cert.loops.is_empty()
        || cert.recursive_call.is_some()
        || mir["is_acyclic"] != false
        || !mir["call_sites"].as_array()?.is_empty()
    {
        return None;
    }
    let edges = Vec::<[u32; 2]>::deserialize(&mir["loop_progress"]["backedges"]).ok()?;
    let mut missing: BTreeSet<_> = edges.iter().copied().collect();
    if missing.len() != edges.len() {
        return None;
    }

    let mut text = String::from(PRELUDE);
    let mut pending: Vec<(usize, String)> = vec![];
    let mut headers = BTreeSet::new();
    for s in cert.loops {
        if !cert.blocks.contains(&s.header)
            || !cert.blocks.contains(&s.latch)
            || !headers.insert(s.header)
            || !missing.remove(&[s.latch, s.header])
            || s.local == 0
        {
            return None;
        }
        let kind = if s.slice { "tail" } else { "sub" };
        let key = format!("{kind}_{}_l{}_b{}_to{}", digest, s.local, s.latch, s.header);
        let mut children = String::new();
        let mut proofs = String::new();
        // One iteration may run any number of inner loops with fresh bounds.
        // Their universal proofs are complete before the enclosing step.
        while pending.last().is_some_and(|(depth, _)| *depth > s.depth) {
            let (depth, child) = pending.pop()?;
            if depth != s.depth.checked_add(1)? {
                return None;
            }
            write!(children, "((k : ℕ) → Runs_{child} k) → ").ok()?;
            write!(proofs, " run_{child}").ok()?;
        }
        writeln!(
            text,
            "pub data Runs_{key} : ℕ → Type 0 where
  exit_{key} : Runs_{key} zero
  step_{key} : (n : ℕ) → n < suc n → {children}Runs_{key} n → Runs_{key} (suc n)

pub run_{key} : (n : ℕ) → Runs_{key} n
run_{key} zero = exit_{key}
run_{key} (suc n) = step_{key} n (smaller n){proofs} (run_{key} n)
"
        )
        .ok()?;
        pending.push((s.depth, key));
    }
    if !missing.is_empty() || pending.iter().any(|(depth, _)| *depth != 0) {
        return None;
    }
    text.push_str("pub data Returns : Type 0 where\n  complete : ");
    for (_, key) in &pending {
        write!(text, "((n : ℕ) → Runs_{key} n) → ").ok()?;
    }
    text.push_str("Returns\n\npub mir_cfg_returns : Returns\nmir_cfg_returns = complete");
    for (_, key) in pending {
        write!(text, " run_{key}").ok()?;
    }
    text.push('\n');
    Some(text)
}

// The accepted call graph has one tail call on each nonzero path. A
// single induction motive covers each definition in the reachable cycle.
pub(super) fn recursion(raw: &RawRustFunction, report: &RustExtractionReport) -> Option<String> {
    let mut definitions = BTreeMap::new();
    for f in &report.extraction.functions {
        if definitions.insert(f.def_hash.as_str(), f).is_some() {
            return None;
        }
    }
    let mut f = raw;
    let mut edges = BTreeMap::new();
    let mut names = BTreeMap::new();
    while !edges.contains_key(&f.def_hash) {
        let (cert, digest) = read(f)?;
        let Edge { block, callee } = cert.recursive_call?;
        let mir = &f.mir_safety;
        let [site] = mir["call_sites"].as_array()?.as_slice() else {
            return None;
        };
        if !cert.loops.is_empty()
            || !cert.blocks.contains(&block)
            || !mir["loop_progress"]["backedges"].as_array()?.is_empty()
            || mir["is_acyclic"] != true
            || f.parameters.len() != 1
            || site["block"] != block
            || site["callee_def_hash"] != callee
            || mir["delegated_def_hashes"] != serde_json::json!([callee])
            || site["callee_provider"] != mir["provider_hash"]
            || mir["call_providers"][&callee] != mir["provider_hash"]
            || mir["provider_hash"] != raw.mir_safety["provider_hash"]
            || f.crate_name != raw.crate_name
        {
            return None;
        }
        names.insert(f.def_hash.clone(), format!("f{digest}_b{block}"));
        edges.insert(f.def_hash.clone(), callee.clone());
        f = *definitions.get(callee.as_str())?;
    }
    let mut text = String::from(PRELUDE);
    text.push_str("pub data Site : Type 0 where\n");
    for site in names.values() {
        writeln!(text, "  {site} : Site").ok()?;
    }
    text.push_str("\npub data Runs : Site → ℕ → Type 0 where\n");
    for (caller, callee) in &edges {
        let a = &names[caller];
        let b = names.get(callee)?;
        writeln!(text,"  exit_{a} : Runs {a} zero\n  call_{a} : (n : ℕ) → n < suc n → Runs {b} n → Runs {a} (suc n)").ok()?;
    }
    text.push_str("\npub run : (n : ℕ) → (s : Site) → Runs s n\n");
    for site in names.values() {
        writeln!(text, "run zero {site} = exit_{site}").ok()?;
    }
    for (caller, callee) in &edges {
        let a = &names[caller];
        let b = names.get(callee)?;
        writeln!(text, "run (suc n) {a} = call_{a} n (smaller n) (run n {b})").ok()?;
    }
    let root = names.get(&raw.def_hash)?;
    writeln!(
        text,
        "\npub mir_cfg_returns : (n : ℕ) → Runs {root} n\nmir_cfg_returns n = run n {root}"
    )
    .ok()?;
    Some(text)
}
