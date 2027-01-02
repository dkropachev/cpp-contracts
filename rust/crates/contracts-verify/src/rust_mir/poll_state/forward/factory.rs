//! A first poll is admissible only for a live state. Resolve every normal
//! return of the wrapper constructor, including calls that forward a
//! helper's complete return value. No forward declaration seeds this proof.
use super::*;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Factory {
    wrapper: String,
    state: String,
    field: usize,
    poll: String,
    poll_provider: String,
    variants: usize,
    constructors: Vec<Constructor>,
    wraps: Vec<Wrap>,
    forward: Option<Call>,
    returns: Vec<usize>,
    unreachable: Vec<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Constructor {
    block: usize,
    local: usize,
    variant: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Wrap {
    block: usize,
    local: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    block: usize,
    callee: String,
    provider: String,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    Empty,
    Temp(usize, usize),
    Wrapped(usize),
    Forwarded,
}

impl Factory {
    // Track a temporary and the return slot separately. Different branches
    // may set different variants before joining at the same return.
    fn exits(&self, raw: &RawRustFunction, terminal: usize) -> Option<BTreeSet<(usize, usize)>> {
        let mir = &raw.mir_safety;
        let cfg: Vec<Vec<usize>> = serde_json::from_value(mir["poll_cfg"].clone()).ok()?;
        let mut edges = BTreeMap::new();
        for row in &cfg {
            let (&bb, next) = row.split_first()?;
            if edges.insert(bb, next).is_some() {
                return None;
            }
        }
        if mir["block_count"] != cfg.len() || cfg.len() > 512 || self.returns.is_empty() {
            return None;
        }
        let mut constructs = BTreeMap::new();
        let mut wraps = BTreeMap::new();
        for c in &self.constructors {
            if c.local == 0
                || c.variant >= self.variants
                || c.variant == terminal
                || !edges.contains_key(&c.block)
                || constructs.insert(c.block, c).is_some()
            {
                return None;
            }
        }
        for w in &self.wraps {
            if !edges.contains_key(&w.block) || wraps.insert(w.block, w.local).is_some() {
                return None;
            }
        }
        let returns: BTreeSet<_> = self.returns.iter().copied().collect();
        let unreachable: BTreeSet<_> = self.unreachable.iter().copied().collect();
        if !returns.is_disjoint(&unreachable)
            || returns.len() != self.returns.len()
            || unreachable.len() != self.unreachable.len()
            || !returns
                .union(&unreachable)
                .all(|bb| edges.get(bb).is_some_and(|out| out.is_empty()))
        {
            return None;
        }
        if let Some(f) = &self.forward {
            if !constructs.is_empty()
                || !wraps.is_empty()
                || f.provider.is_empty()
                || f.provider != mir["provider_hash"]
                || f.callee == raw.def_hash
            {
                return None;
            }
            let [next] = *edges.get(&f.block)? else {
                return None;
            };
            if !mir["interaction_sites"].as_array()?.iter().any(|site| {
                site["block"] == f.block
                    && site["caller"] == raw.def_hash
                    && site["callee"] == f.callee
                    && site["provider"] == f.provider
                    && site["kind"] == "call"
                    && site["cleanup"] == false
                    && site["normal"] == *next
            }) {
                return None;
            }
        }
        let mut stack = vec![(0, Slot::Empty)];
        let mut seen = BTreeSet::new();
        let mut visited = BTreeSet::new();
        let mut exits = BTreeSet::new();
        while let Some((bb, mut slot)) = stack.pop() {
            if !seen.insert((bb, slot)) {
                continue;
            }
            visited.insert(bb);
            if let Some(c) = constructs.get(&bb) {
                if slot != Slot::Empty {
                    return None;
                }
                slot = Slot::Temp(c.local, c.variant);
            }
            if let Some(local) = wraps.get(&bb) {
                let Slot::Temp(source, tag) = slot else {
                    return None;
                };
                if source != *local {
                    return None;
                }
                slot = Slot::Wrapped(tag);
            }
            if self.forward.as_ref().is_some_and(|f| f.block == bb) {
                if slot != Slot::Empty {
                    return None;
                }
                slot = Slot::Forwarded;
            }
            let next = edges.get(&bb)?;
            if returns.contains(&bb) {
                match slot {
                    Slot::Wrapped(tag) => {
                        exits.insert((bb, tag));
                    }
                    Slot::Forwarded => (),
                    _ => return None,
                }
            } else if !unreachable.contains(&bb) {
                if next.is_empty() {
                    return None;
                }
                stack.extend(next.iter().map(|&n| (n, slot)));
            }
        }
        (visited.len() == edges.len() && (self.forward.is_some() || !exits.is_empty()))
            .then_some(exits)
    }
}

fn project(
    input: &AnTTProjectInput,
    exits: &BTreeSet<(usize, usize)>,
    digest: &str,
) -> Option<AnTTProjectInput> {
    let mut result = input.clone();
    let text = result.files.get_mut("src/Lib.antt")?;
    let name = format!("poll_entry_{digest}");
    let claim = format!("\npub {name} : (x : Construction) → active (created x) ≡ true\n");
    if exits.is_empty() {
        // The result slot is exactly the checked helper's return place.
        let helper = input.shown_theorems.first()?.strip_prefix("obligations.")?;
        text.push_str(&claim);
        writeln!(text, "{name} x = {helper} x").ok()?;
    } else {
        text.push_str("\npub data Construction : Type 0 where\n");
        let mut tags = String::from("\nabbrev pub created : Construction → State\n");
        let mut proof = claim;
        for (bb, tag) in exits {
            let label = format!("built{tag}_bb{bb}");
            writeln!(text, "  {label} : Construction").ok()?;
            writeln!(tags, "created {label} = tag{tag}").ok()?;
            writeln!(proof, "{name} {label} = refl").ok()?;
        }
        text.push_str(&tags);
        text.push_str(&proof);
    }
    result.shown_theorems.clear();
    result.show_theorem(format!("obligations.{name}"));
    Some(result)
}

pub(super) struct Witness {
    pub(super) target: String,
    pub(super) provider: String,
    pub(super) wrapper: String,
    pub(super) poll: String,
    pub(super) mapped: bool,
    pub(super) forwarding: String,
    pub(super) project: AnTTProjectInput,
    depth: usize,
}

pub(super) fn attach<E: AnTTExecutor>(
    report: &RustExtractionReport,
    verdicts: &mut [TargetVerdict],
    engine: Option<&VerificationEngine<E>>,
    polls: &BTreeMap<&str, Protocol<'_>>,
) -> Result<BTreeMap<String, Witness>, VerifyError> {
    if polls.is_empty() {
        return Ok(BTreeMap::new());
    }
    let mut pending = BTreeMap::new();
    for unit in &report.units {
        let raw = &report.extraction.functions[unit.function_index];
        let mir = &raw.mir_safety;
        let Some(facts) = mir.get("poll_factory") else {
            continue;
        };
        let f: Factory = serde_json::from_value(facts.clone())
            .map_err(|e| VerifyError::RustMir(format!("invalid future constructor: {e}")))?;
        let Some(poll) = polls.get(f.poll.as_str()) else {
            continue;
        };
        if raw.is_unsafe
            || mir["has_unsafe_syntax"] != false
            || !mir["mir_sha256"].as_str().is_some_and(is_valid_sha256_hex)
            || mir["provider_hash"] != f.poll_provider
            || poll.provider != f.poll_provider
            || f.wrapper != poll.path.wrapper
            || f.state != poll.path.state
            || f.field != poll.path.field
            || f.variants != poll.machine.variant_count
        {
            continue;
        }
        let Some(exits) = f.exits(raw, poll.machine.terminal) else {
            continue;
        };
        if pending
            .insert(raw.def_hash.as_str(), (raw, &unit.id, f, exits))
            .is_some()
        {
            return Err(VerifyError::IntegrityViolation(
                "ambiguous future constructor".into(),
            ));
        }
    }
    // Only a checked callee may justify another call. A cycle or missing
    // definition stays unresolved regardless of extraction order.
    let mut checked = BTreeMap::<String, Witness>::new();
    while !pending.is_empty() {
        let before = pending.len();
        let mut deferred = BTreeMap::new();
        for (hash, (raw, id, f, exits)) in pending {
            let protocol = &polls[f.poll.as_str()];
            let poll_id = protocol.id;
            let (input, depth) = if let Some(call) = &f.forward {
                let Some(helper) = checked.get(call.callee.as_str()) else {
                    deferred.insert(hash, (raw, id, f, exits));
                    continue;
                };
                // Bound the cumulative size of the embedded helper proofs.
                if helper.poll != f.poll || helper.depth >= 32 {
                    continue;
                }
                (&helper.project, helper.depth + 1)
            } else {
                (&protocol.project, 0)
            };
            let Some(v) = verdicts
                .iter_mut()
                .find(|v| v.target_id == *id && v.proof_status.is_discharged())
            else {
                continue;
            };
            let mir = &raw.mir_safety;
            let digest = canonical_json_sha256(&(
                id,
                hash,
                &mir["mir_sha256"],
                &mir["poll_factory"],
                &mir["poll_cfg"],
                &mir["interaction_sites"],
                poll_id,
                &input.shown_theorems,
            ))?;
            let p = project(input, &exits, &digest)
                .ok_or_else(|| VerifyError::RustMir("invalid constructor project".into()))?;
            if let Some(engine) = engine {
                let receipt = engine.executor().execute(&p)?;
                check_project(&receipt, &p)?;
                v.theorem_names.extend_from_slice(&p.shown_theorems);
                v.conjunct_receipts.push(receipt);
                v.diagnostic.get_or_insert_with(String::new).push_str(&format!(". MIR constructor: field {} is live on every normal return for poll {poll_id}. Caller polling discipline remains open", f.field));
            } else if !recorded(v, &p)? {
                continue;
            }
            checked.insert(
                hash.to_owned(),
                Witness {
                    target: id.clone(),
                    provider: f.poll_provider,
                    wrapper: f.wrapper,
                    poll: f.poll,
                    mapped: protocol.path.map_err_block.is_some(),
                    forwarding: protocol.project.shown_theorems[0].clone(),
                    project: p,
                    depth,
                },
            );
        }
        if deferred.len() == before {
            break;
        }
        pending = deferred;
    }
    Ok(checked)
}
