//! Termination of synchronous MIR. Every switch arm must return, regardless
//! of the discriminant. Sharing a successor does not duplicate its proof.
mod finite;
use super::*;
use contracts_frontend_rust::RustExtractionReport;
use contracts_schema::is_valid_sha256_hex;
use serde::Deserialize;
use std::fmt::Write;

pub const THEOREM: &str = "obligations.mir_cfg_returns";

// Keep ordinary graph proofs independent of the checked arithmetic rules.
fn rules(guards: bool) -> String {
    let mut text = if guards {
        String::from(include_str!("termination/masked.antt"))
    } else {
        String::from("from Prim.Native.Nat use ℕ, ◌<◌, ◌≤◌, ◌-◌\n")
    };
    text.push_str(
        "
pub data Flow : Type 0 where
  finished : ℕ → Flow
  jump : ℕ → Flow → Flow
  branch : ℕ → Flow → Flow → Flow
  invoke : ℕ → Flow → Flow → Flow
  unsignedSub : ℕ → ℕ → Flow → Flow
  guardedSub : ℕ → ℕ → ℕ → Flow → Flow → Flow
",
    );
    if guards {
        text.push_str(
            "  shift : ℕ → ℕ → ℕ → Flow → Flow
  maskNeg : ℕ → ℕ → ℕ → Flow → Flow
",
        );
    }
    text.push_str("
pub data Returns : Flow → Type 0 where
  atEnd : (b : ℕ) → Returns (finished b)
  atJump : (b : ℕ) → {x : Flow} → Returns x → Returns (jump b x)
  atCall : (b : ℕ) → {callee cont : Flow} → Returns callee → Returns cont → Returns (invoke b callee cont)
  atUnsignedSub : (b limit : ℕ) → {x : Flow} → ((a z : ℕ) → a ≤ limit → z ≤ limit → (a - z) ≤ limit) → Returns x → Returns (unsignedSub b limit x)
  atGuardedSub : (b bound minuend : ℕ) → {x y : Flow} → ((v : ℕ) → v < bound → v ≤ minuend) → Returns x → Returns y → Returns (guardedSub b bound minuend x y)
  atBranch : (b : ℕ) → {x y : Flow} → Returns x → Returns y → Returns (branch b x y)
");
    if guards {
        text.push_str("  atShift : (b n width : ℕ) → {x : Flow} → n < width → Returns x → Returns (shift b n width x)
  atMaskNeg : (b m sign : ℕ) → {x : Flow} → ((v : ℕ) → Masked m v → v < sign) → Returns x → Returns (maskNeg b m sign x)
");
    }
    text.push('\n');
    text
}

// Each compiler row contains the block index and then all successors.
// Visit from START_BLOCK to reject both dangling and unreachable rows.
// An iterative traversal also bounds host stack use on malformed input.
fn postorder(rows: &[Vec<u32>]) -> Option<Vec<(u32, &[u32])>> {
    let mut graph = BTreeMap::new();
    for row in rows {
        let (&id, edges) = row.split_first()?;
        if graph.insert(id, edges).is_some() {
            return None;
        }
    }
    let mut done = BTreeSet::new();
    let mut active = BTreeSet::new();
    let mut stack = vec![(0, false)];
    let mut order = Vec::new();
    while let Some((id, returning)) = stack.pop() {
        let edges = *graph.get(&id)?;
        if returning {
            active.remove(&id);
            done.insert(id);
            order.push((id, edges));
        } else if !done.contains(&id) {
            if !active.insert(id) {
                return None;
            }
            stack.push((id, true));
            stack.extend(edges.iter().rev().map(|&next| (next, false)));
        }
    }
    (order.len() == rows.len()).then_some(order)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Graph {
    blocks: Vec<Vec<u32>>,
    calls: Vec<Call>,
    guarded_subtractions: Vec<GuardedSubtraction>,
    // Only the finite graph can supply a checked intrinsic wrapper.
    #[serde(skip)]
    saturating: BTreeMap<u32, u128>,
    #[serde(skip)]
    guards: BTreeMap<u32, Guard>,
}

enum Guard {
    Shift { amount: u32, width: u32 },
    Negation { mask: u64, sign: u64 },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GuardedSubtraction {
    block: u32,
    bound: u64,
    minuend: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    block: u32,
    callee: String,
}

impl Graph {
    fn read(raw: &RawRustFunction) -> Option<Self> {
        let mir = &raw.mir_safety;
        let cfg = Self::deserialize(&mir["termination_cfg"]).ok()?;
        if !is_valid_sha256_hex(mir["mir_sha256"].as_str()?)
            || Some(cfg.blocks.len() as u64) != mir["block_count"].as_u64()
            || !super::super::source::primitive_body(raw)
        {
            return None;
        }
        // Only the direct false edge of the entry comparison may reach
        // the checked subtraction. Its normal successor still needs proof.
        if !cfg.guarded_subtractions.is_empty() {
            let [guard] = cfg.guarded_subtractions.as_slice() else {
                return None;
            };
            let entry = cfg.blocks.iter().find(|row| row.first() == Some(&0))?;
            let [0, checked, other] = entry.as_slice() else {
                return None;
            };
            if *checked != guard.block
                || checked == other
                || guard.bound == 0
                || guard.bound - 1 > guard.minuend
                || cfg
                    .calls
                    .iter()
                    .any(|c| c.block == 0 || c.block == *checked)
                || !cfg
                    .blocks
                    .iter()
                    .any(|row| row.len() == 2 && row[0] == *checked)
                || cfg.blocks.iter().any(|row| {
                    row.first() != Some(&0) && row.iter().skip(1).any(|id| id == checked)
                })
            {
                return None;
            }
        }
        if cfg.calls.is_empty() {
            return super::super::source::primitive_leaf(raw).then_some(cfg);
        }
        // Independently reconcile the direct-call edges with the compiler's
        // safety and call-site inventories. No display paths participate.
        let hashes = cfg
            .calls
            .iter()
            .map(|c| c.callee.as_str())
            .collect::<BTreeSet<_>>();
        let declared = mir["delegated_def_hashes"]
            .as_array()?
            .iter()
            .map(Value::as_str)
            .collect::<Option<BTreeSet<_>>>()?;
        let blocks = cfg
            .calls
            .iter()
            .map(|c| (u64::from(c.block), c.callee.as_str()))
            .collect::<BTreeSet<_>>();
        let sites = mir["call_sites"].as_array()?;
        let observed = sites
            .iter()
            .map(|s| {
                let hash = s["callee_def_hash"].as_str()?;
                let provider = s["callee_provider"].as_str()?;
                if provider.is_empty()
                    || mir["provider_hash"] != provider
                    || mir["call_providers"][hash] != provider
                {
                    return None;
                }
                Some((s["block"].as_u64()?, hash))
            })
            .collect::<Option<BTreeSet<_>>>()?;
        if hashes != declared
            || hashes.contains("")
            || sites.len() != cfg.calls.len()
            || blocks
                .iter()
                .map(|(id, _)| id)
                .collect::<BTreeSet<_>>()
                .len()
                != cfg.calls.len()
            || blocks != observed
            || raw
                .dependencies
                .iter()
                .any(|d| !hashes.contains(d.def_hash.as_str()))
        {
            return None;
        }
        Some(cfg)
    }

    fn emit(
        &self,
        text: &mut String,
        prefix: &str,
        functions: &BTreeMap<&str, String>,
    ) -> Option<()> {
        let mut calls = self
            .calls
            .iter()
            .map(|c| (c.block, c.callee.as_str()))
            .collect::<BTreeMap<_, _>>();
        for (id, edges) in postorder(&self.blocks)? {
            let (flow, proof) = if id == 0 && !self.guarded_subtractions.is_empty() {
                let GuardedSubtraction { bound, minuend, .. } =
                    self.guarded_subtractions.first()?;
                let [checked, other] = edges else { return None };
                writeln!(
                    text,
                    "pub {prefix}safe : (v : ℕ) → v < {bound} → v ≤ {minuend}\n{prefix}safe v h = omega\n"
                ).unwrap();
                (
                    format!("guardedSub {id} {bound} {minuend} {prefix}bb{checked} {prefix}bb{other}"),
                    format!("atGuardedSub {id} {bound} {minuend} {prefix}safe {prefix}ret{checked} {prefix}ret{other}"),
                )
            } else if let Some(guard) = self.guards.get(&id) {
                let [next] = edges else { return None };
                let (value, bound, step, rule, proof) = match *guard {
                    Guard::Shift { amount, width } => (
                        u64::from(amount),
                        u64::from(width),
                        "shift",
                        "atShift",
                        format!("{prefix}fits{id}"),
                    ),
                    Guard::Negation { mask, sign } => (
                        mask,
                        sign,
                        "maskNeg",
                        "atMaskNeg",
                        format!("(safeNeg {mask} {sign} {prefix}fits{id})"),
                    ),
                };
                writeln!(
                    text,
                    "pub {prefix}fits{id} : {value} < {bound}\n{prefix}fits{id} = omega\n"
                )
                .ok()?;
                (
                    format!("{step} {id} {value} {bound} {prefix}bb{next}"),
                    format!("{rule} {id} {value} {bound} {proof} {prefix}ret{next}"),
                )
            } else if let Some(limit) = self.saturating.get(&id) {
                let [next] = edges else { return None };
                writeln!(
                    text,
                    "pub {prefix}fits{id} : (a z : ℕ) → a ≤ {limit} → z ≤ {limit} → (a - z) ≤ {limit}\n{prefix}fits{id} a z ha hz = omega\n"
                ).unwrap();
                (
                    format!("unsignedSub {id} {limit} {prefix}bb{next}"),
                    format!("atUnsignedSub {id} {limit} {prefix}fits{id} {prefix}ret{next}"),
                )
            } else if let Some(callee) = calls.remove(&id) {
                let [next] = edges else { return None };
                let name = functions.get(callee)?;
                (
                    format!("invoke {id} {name}bb0 {prefix}bb{next}"),
                    format!("atCall {id} {name}ret0 {prefix}ret{next}"),
                )
            } else {
                match edges {
                    [] => (format!("finished {id}"), format!("atEnd {id}")),
                    [x] => (
                        format!("jump {id} {prefix}bb{x}"),
                        format!("atJump {id} {prefix}ret{x}"),
                    ),
                    [rest @ .., last] => {
                        let mut flow = format!("{prefix}bb{last}");
                        let mut proof = format!("{prefix}ret{last}");
                        for x in rest.iter().rev() {
                            flow = format!("branch {id} {prefix}bb{x} ({flow})");
                            proof = format!("atBranch {id} {prefix}ret{x} ({proof})");
                        }
                        (flow, proof)
                    }
                }
            };
            writeln!(
                text,
                "abbrev pub {prefix}bb{id} : Flow\n{prefix}bb{id} = {flow}\n"
            )
            .unwrap();
            writeln!(
                text,
                "pub {prefix}ret{id} : Returns {prefix}bb{id}\n{prefix}ret{id} = {proof}\n"
            )
            .unwrap();
        }
        calls.is_empty().then_some(())
    }
}

// Expand only exact local Item instances from this same rustc invocation.
// Every included body has its own return proof in the caller project.
// Repeated or recursive definitions must never pick an arbitrary callee.
fn source(raw: &RawRustFunction, report: Option<&RustExtractionReport>) -> Option<String> {
    let root = Graph::read(raw)?;
    let mut definitions = BTreeMap::new();
    if !root.calls.is_empty() {
        for f in &report?.extraction.functions {
            if definitions.insert(f.def_hash.as_str(), f).is_some() {
                return None;
            }
        }
    }
    let mut text = rules(false);
    let mut functions = BTreeMap::new();
    let mut active = BTreeSet::new();
    let mut stack = vec![(raw, root, false)];
    while let Some((f, cfg, returning)) = stack.pop() {
        let hash = f.def_hash.as_str();
        if functions.contains_key(hash) {
            continue;
        }
        if returning {
            let digest = f.mir_safety["mir_sha256"].as_str()?;
            let prefix = format!("f{}_{}_", functions.len(), digest);
            cfg.emit(&mut text, &prefix, &functions)?;
            functions.insert(hash, prefix);
            active.remove(hash);
        } else {
            if !active.insert(hash) {
                return None;
            }
            let mut children = Vec::new();
            for call in &cfg.calls {
                let callee = *definitions.get(call.callee.as_str())?;
                if callee.is_generic || callee.crate_name != raw.crate_name {
                    return None;
                }
                children.push((callee, Graph::read(callee)?, false));
            }
            stack.push((f, cfg, true));
            stack.extend(children);
        }
    }
    let root = functions.get(raw.def_hash.as_str())?;
    writeln!(
        text,
        "pub mir_cfg_returns : Returns {root}bb0\nmir_cfg_returns = {root}ret0"
    )
    .unwrap();
    Some(text)
}

pub(crate) fn calls(raw: &RawRustFunction, report: &RustExtractionReport) -> Option<String> {
    if raw.mir_safety["loop_progress"]["ranked"]["recursive_call"].is_object() {
        return super::ranked::recursion(raw, report);
    }
    if raw.mir_safety["termination_cfg"]["calls"]
        .as_array()?
        .is_empty()
    {
        return None;
    }
    // A local call chain can end at a concrete generic or dependency
    // instance. Keep this choice in one place for fresh and cached proofs.
    source(raw, Some(report)).or_else(|| finite::source(raw))
}

// The static graph has no rows for asserts or exhaustive unreachable
// defaults. For a closed byte operation we can instead prove Returns over
// the union of all its compiler paths. Merging successors may introduce
// extra paths, so postorder still has to reject cycles and dangling edges.
fn transaction(raw: &RawRustFunction) -> Option<String> {
    let mir = &raw.mir_safety;
    if !mir.get("termination_cfg")?.is_null()
        || !super::super::source::primitive_leaf(raw)
        || !is_valid_sha256_hex(mir["mir_sha256"].as_str()?)
        || !mir["non_exhaustive_unreachables"].as_array()?.is_empty()
    {
        return None;
    }
    let paths = super::super::functional::return_paths(raw)?;
    let mut edges = BTreeMap::<u32, BTreeSet<u32>>::new();
    let mut exits = BTreeSet::new();
    for path in paths {
        exits.insert(*path.last()?);
        for step in path.windows(2) {
            edges.entry(step[0]).or_default().insert(step[1]);
        }
    }
    for id in exits {
        if edges.insert(id, BTreeSet::new()).is_some() {
            return None;
        }
    }
    let graph = Graph {
        blocks: edges
            .into_iter()
            .map(|(id, next)| std::iter::once(id).chain(next).collect())
            .collect(),
        calls: vec![],
        guarded_subtractions: vec![],
        saturating: BTreeMap::new(),
        guards: BTreeMap::new(),
    };
    let digest = contracts_schema::canonical_json_sha256(&(
        &raw.def_hash,
        &mir["mir_sha256"],
        &mir["functional_facts"]["transaction"],
    ))
    .ok()?;
    let prefix = format!("f_{digest}_");
    let mut text = rules(false);
    graph.emit(&mut text, &prefix, &BTreeMap::new())?;
    writeln!(
        text,
        "pub mir_cfg_returns : Returns {prefix}bb0\nmir_cfg_returns = {prefix}ret0"
    )
    .unwrap();
    Some(text)
}

pub(in crate::rust_mir) fn project(
    raw: &RawRustFunction,
    calls: Option<String>,
) -> Option<AnTTProjectInput> {
    // Complete local call graphs must go through calls() above. Otherwise
    // an earlier rank check without the report could generate a different
    // project than the one replayed with the report.
    let text = calls
        .or_else(|| source(raw, None))
        .or_else(|| transaction(raw))
        .or_else(|| {
            raw.mir_safety["termination_cfg"]
                .is_null()
                .then(|| finite::source(raw))?
        })
        .or_else(|| super::ranked::loops(raw))?;
    let mut project = AnTTProjectInput::new("obligations");
    project.add_file("src/Lib.antt", text);
    project.show_theorem(THEOREM);
    Some(project)
}

pub(crate) fn check<E: AnTTExecutor>(
    raw: &RawRustFunction,
    calls: Option<String>,
    engine: &VerificationEngine<E>,
) -> Result<CheckedProgress, VerifyError> {
    let Some(project) = project(raw, calls) else {
        return without_kernel(ProofStatus::Unproved, Vec::new());
    };
    let receipt = engine.executor().execute(&project)?;
    super::check_project(&receipt, &project)?;
    Ok((
        build_progress_record(ProofStatus::Proved, Vec::new())?,
        Some(receipt),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_incomplete_or_cyclic_graphs() {
        for rows in [
            vec![],
            vec![vec![]],
            vec![vec![1]],
            vec![vec![0, 1]],
            vec![vec![0], vec![0]],
            vec![vec![0], vec![1]],
            vec![vec![0, 1, 2], vec![1], vec![2, 0]],
            vec![vec![0, 0]],
        ] {
            assert!(postorder(&rows).is_none());
        }
    }
}
