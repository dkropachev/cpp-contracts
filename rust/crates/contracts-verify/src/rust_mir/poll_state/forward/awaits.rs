//! A local, normal-flow invariant of a compiler-generated await. The
//! dependency's constructor and forwarding proofs are checked again before
//! deriving this call-site theorem. No exit or progress verdict changes.
use super::*;
use crate::rust_mir::poll_dispatch;
use serde_json::Value;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Snapshot {
    stage: String,
    def_hash: String,
    provider: String,
    mir_sha256: String,
    block_count: usize,
    cfg: Vec<Vec<usize>>,
    dispatch: Vec<(usize, usize)>,
    interaction_sites: Vec<Value>,
    sites: Vec<Site>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Site {
    variant: usize,
    field: usize,
    saved: usize,
    wrapper: String,
    constructor: Call,
    into_future: Call,
    store: usize,
    pin: Call,
    context: Vec<usize>,
    poll: Call,
    switch: usize,
    fallback: usize,
    pending: Vec<usize>,
    ready: Vec<usize>,
    resume: Vec<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    block: usize,
    callee: String,
    provider: String,
}

struct Graph<'a> {
    edges: BTreeMap<usize, &'a [usize]>,
    incoming: BTreeMap<usize, Vec<usize>>,
    calls: BTreeMap<usize, &'a Value>,
    dispatch: BTreeMap<usize, usize>,
}

impl Snapshot {
    fn graph(&self, child: &Value, parent: &RawRustFunction) -> Option<Graph<'_>> {
        let mir = &child["mir_safety"];
        if self.stage != "mir_drops_elaborated_and_const_checked"
            || child["stage"] != "optimized_mir"
            || child["parent_hash"] != parent.def_hash
            || child["def_hash"] != self.def_hash
            || self.def_hash.is_empty()
            || self.provider.is_empty()
            || mir["provider_hash"] != self.provider
            || parent.mir_safety["provider_hash"] != self.provider
            || !is_valid_sha256_hex(&self.mir_sha256)
            || !mir["mir_sha256"].as_str().is_some_and(is_valid_sha256_hex)
            || self.block_count != self.cfg.len()
        {
            return None;
        }
        let mut edges = BTreeMap::new();
        let mut incoming = BTreeMap::<usize, Vec<usize>>::new();
        for row in &self.cfg {
            let (&bb, next) = row.split_first()?;
            if edges.insert(bb, next).is_some() {
                return None;
            }
            for &target in next {
                incoming.entry(target).or_default().push(bb);
            }
        }
        let mut seen = BTreeSet::new();
        let mut todo = vec![0];
        while let Some(bb) = todo.pop() {
            if seen.insert(bb) {
                todo.extend_from_slice(edges.get(&bb)?);
            }
        }
        if seen.len() != self.block_count {
            return None;
        }
        let (&other, tags) = edges.get(&0)?.split_last()?;
        if !edges.get(&other)?.is_empty() || tags.len() != self.dispatch.len() {
            return None;
        }
        let mut dispatch = BTreeMap::new();
        for (&(tag, bb), &target) in self.dispatch.iter().zip(tags) {
            if target != bb || dispatch.insert(tag, bb).is_some() {
                return None;
            }
        }
        let mut calls = BTreeMap::new();
        for site in &self.interaction_sites {
            if site["caller"] != self.def_hash || site["cleanup"] != false {
                continue;
            }
            let bb = usize::try_from(site["block"].as_u64()?).ok()?;
            if calls.insert(bb, site).is_some() {
                return None;
            }
        }
        Some(Graph {
            edges,
            incoming,
            calls,
            dispatch,
        })
    }
}

impl Graph<'_> {
    fn linear(&self, from: usize, to: usize) -> bool {
        self.edges.get(&from).is_some_and(|v| *v == [to])
    }

    fn only_from(&self, target: usize, source: usize) -> bool {
        self.incoming.get(&target).is_some_and(|v| v == &[source])
    }

    fn resolved(&self, call: &Call, to: usize) -> bool {
        self.linear(call.block, to)
            && self.only_from(to, call.block)
            && !call.callee.is_empty()
            && !call.provider.is_empty()
            && self.calls.get(&call.block).is_some_and(|s| {
                s["kind"] == "call"
                    && s["normal"] == to
                    && s["callee"] == call.callee
                    && s["provider"] == call.provider
            })
    }

    fn branch(&self, switch: usize, path: &[usize]) -> Option<usize> {
        let mut prev = switch;
        for &bb in path {
            if !self.only_from(bb, prev) || (prev != switch && !self.linear(prev, bb)) {
                return None;
            }
            prev = bb;
        }
        path.last().copied()
    }

    fn agrees(&self, s: &Site) -> Option<()> {
        let &[resume] = s.resume.as_slice() else {
            return None;
        };
        let pin = s.pin.block;
        let incoming = self.incoming.get(&pin)?;
        if s.variant < 3
            || !s.context.is_empty()
            || self.dispatch.get(&s.variant) != Some(&resume)
            || !self.only_from(resume, 0)
            || !self.linear(resume, pin)
            || !self.resolved(&s.constructor, s.into_future.block)
            || !self.resolved(&s.into_future, s.store)
            || !self.linear(s.store, pin)
            || incoming.len() != 2
            || !incoming.contains(&s.store)
            || !incoming.contains(&resume)
            || !self.resolved(&s.pin, s.poll.block)
            || !self.resolved(&s.poll, s.switch)
        {
            return None;
        }
        let pending = self.branch(s.switch, &s.pending)?;
        let ready = self.branch(s.switch, &s.ready)?;
        let arms = *self.edges.get(&s.switch)?;
        let drop = self.calls.get(&ready)?;
        // A drop instruction proves consumption on the Ready path. Its
        // destructor may still fail, and unknown glue stays unresolved.
        if arms.len() != 3
            || arms[2] != s.fallback
            || s.pending[0] == s.ready[0]
            || !arms[..2].contains(&s.pending[0])
            || !arms[..2].contains(&s.ready[0])
            || !self.edges.get(&s.fallback)?.is_empty()
            || !self.edges.get(&pending)?.is_empty()
            || !matches!(drop["kind"].as_str(), Some("glue" | "unknown-drop"))
            || !self.linear(ready, usize::try_from(drop["normal"].as_u64()?).ok()?)
        {
            return None;
        }
        Some(())
    }
}

// Use the two predecessors of the pin block as the base and step of
// the invariant. It is lawful to enter initially, and to return from a
// suspension exactly while the poll leaves the field active.
fn project(entry: &factory::Witness, site: &Site, digest: &str) -> Option<AnTTProjectInput> {
    let mut result = entry.project.clone();
    let text = result.files.get_mut("src/Lib.antt")?;
    let initial = entry
        .project
        .shown_theorems
        .first()?
        .strip_prefix("obligations.")?;
    let forwarding = entry.forwarding.strip_prefix("obligations.")?;
    let name = format!("await_poll_{digest}");
    let first = format!("store_bb{}", site.store);
    let resume = format!("resume_bb{}", site.resume.first()?);
    let drop = format!("drop_bb{}", site.ready.last()?);
    let pending = format!("suspend_bb{}", site.pending.last()?);
    let (law, args, adapt) = if entry.mapped {
        (
            "(adapt : Signal → Signal) → ((s : Signal) → mayPoll (adapt s) ≡ mayPoll s) → ",
            "adapt law ",
            "adapt",
        )
    } else {
        ("", "", "identityTag")
    };
    text.insert_str(0, "from std.Path use sym, ◌∙◌\n");
    writeln!(
        text,
        "
pub data Edge : Type 0 where
  {first} : Construction → Edge
  {resume} : Observation → Edge

pub data Destination : Type 0 where
  {pending} : Destination
  {drop} : Destination
  noEdge : Destination

abbrev pub destination : Signal → Destination
destination waiting = {pending}
destination complete = {drop}
destination noResult = noEdge

abbrev pub returnsToPin : Destination → Bool
returnsToPin {pending} = true
returnsToPin {drop} = false
returnsToPin noEdge = false

abbrev pub identityTag : Signal → Signal
identityTag s = s

pub canResume : (s : Signal) → returnsToPin (destination s) ≡ mayPoll s
canResume waiting = refl
canResume complete = refl
canResume noResult = refl

abbrev pub enabled : (Signal → Signal) → Edge → Bool
enabled f ({first} c) = true
enabled f ({resume} x) = returnsToPin (destination (f (forwarded (outcome x))))

abbrev pub liveOnEntry : Edge → Bool
liveOnEntry ({first} c) = active (created c)
liveOnEntry ({resume} x) = fieldLive (outcome x)

pub {name} : {law}(e : Edge) → enabled {adapt} e ≡ liveOnEntry e
{name} {args}({first} c) = sym ({initial} c)
{name} {args}({resume} x) = canResume ({adapt} (forwarded (outcome x))) ∙ {forwarding} {args}x"
    )
    .ok()?;
    result.shown_theorems.clear();
    result.show_theorem(format!("obligations.{name}"));
    Some(result)
}

// Optimized MIR uses different block numbers. Cross-check the exact
// identities and multiplicity instead of attempting to align blocks.
// A second untracked poll (including one on a cleanup edge) is ambiguous.
fn complete(snapshot: &Snapshot, mir: &Value) -> bool {
    let Some(after) = mir["interaction_sites"].as_array() else {
        return false;
    };
    let mut expected = BTreeMap::new();
    for site in &snapshot.sites {
        for call in [&site.poll, &site.constructor] {
            let (provider, count) = expected
                .entry(call.callee.as_str())
                .or_insert((call.provider.as_str(), 0usize));
            if *provider != call.provider {
                return false;
            }
            *count += 1;
        }
    }
    for edges in [&snapshot.interaction_sites, after] {
        let mut remaining = expected.clone();
        for edge in edges {
            if edge["caller"] != snapshot.def_hash {
                continue;
            }
            let Some(callee) = edge["callee"].as_str() else {
                continue;
            };
            let Some((provider, count)) = remaining.get_mut(callee) else {
                continue;
            };
            if edge["provider"] != *provider
                || edge["cleanup"] != false
                || edge["kind"] != "call"
                || *count == 0
            {
                return false;
            }
            *count -= 1;
        }
        if remaining.values().any(|(_, count)| *count != 0) {
            return false;
        }
    }
    true
}

pub(in crate::rust_mir) fn check_awaits<E: AnTTExecutor>(
    reports: &[RustExtractionReport],
    verdicts: &mut [TargetVerdict],
    dependencies: &BTreeSet<String>,
    engine: &VerificationEngine<E>,
) -> Result<Vec<poll_dispatch::Report>, VerifyError> {
    let mut dispatch = Vec::new();
    if dependencies.is_empty() {
        return Ok(dispatch);
    }
    let mut entries = BTreeMap::new();
    for report in reports {
        if report.units.is_empty() || !report.units.iter().all(|u| dependencies.contains(&u.id)) {
            continue;
        }
        for (hash, proof) in protocols::<E>(report, verdicts, None)? {
            if entries.insert(hash, proof).is_some() {
                return Err(VerifyError::IntegrityViolation(
                    "ambiguous await constructor".into(),
                ));
            }
        }
    }
    if entries.is_empty() {
        return Ok(dispatch);
    }
    let definitions = poll_dispatch::Definitions::new(reports, dependencies);
    // Multiple verdicts for a target cannot identify one proof environment.
    let mut rows = BTreeMap::new();
    for (index, v) in verdicts.iter().enumerate() {
        rows.entry(v.target_id.clone())
            .and_modify(|row| *row = None)
            .or_insert(Some(index));
    }
    for report in reports {
        for unit in &report.units {
            let parent = &report.extraction.functions[unit.function_index];
            if parent.is_unsafe
                || parent.mir_safety["has_unsafe_syntax"] != false
                || dependencies.contains(&unit.id)
                || !matches!(rows.get(&unit.id), Some(Some(_)))
            {
                continue;
            }
            let Some(children) = parent.mir_safety["coroutine_bodies"].as_array() else {
                continue;
            };
            for child in children {
                let mir = &child["mir_safety"];
                let Some(facts) = mir.get("await_protocol") else {
                    continue;
                };
                if mir["has_unsafe_syntax"] != false {
                    continue;
                }
                let snapshot: Snapshot = serde_json::from_value(facts.clone())
                    .map_err(|e| VerifyError::RustMir(format!("invalid await evidence: {e}")))?;
                let Some(graph) = snapshot.graph(child, parent) else {
                    continue;
                };
                let mut variants = BTreeSet::new();
                let mut saved = BTreeSet::new();
                if !complete(&snapshot, mir)
                    || !snapshot.sites.iter().all(|s| {
                        variants.insert(s.variant)
                            && saved.insert(s.saved)
                            && graph.agrees(s).is_some()
                    })
                {
                    continue;
                }
                let instances =
                    poll_dispatch::Inventory::new(&report.extraction, &snapshot.def_hash, mir)?;
                for s in &snapshot.sites {
                    let Some(entry) = entries.get(&s.constructor.callee) else {
                        continue;
                    };
                    let Some(&Some(index)) = rows.get(&entry.target) else {
                        continue;
                    };
                    if s.wrapper != entry.wrapper
                        || s.poll.callee != entry.poll
                        || s.constructor.provider != entry.provider
                        || s.poll.provider != entry.provider
                    {
                        continue;
                    }
                    let digest = canonical_json_sha256(&(
                        &unit.id,
                        &parent.def_hash,
                        &parent.mir_safety["mir_sha256"],
                        &mir["mir_sha256"],
                        &mir["interaction_sites"],
                        facts,
                        s.variant,
                        s.field,
                        s.saved,
                        &entry.target,
                        &entry.project.shown_theorems,
                    ))?;
                    let p = project(entry, s, &digest)
                        .ok_or_else(|| VerifyError::RustMir("invalid await project".into()))?;
                    let receipt = engine.executor().execute(&p)?;
                    check_project(&receipt, &p)?;
                    // Keep this local use of the constructor guarantee with
                    // its source. A failed caller never acquires proof credit.
                    let v = &mut verdicts[index];
                    v.theorem_names.extend_from_slice(&p.shown_theorems);
                    v.conjunct_receipts.push(receipt);
                    let request = poll_dispatch::Request {
                        owner: &unit.id,
                        instances: &instances,
                        child: &snapshot.def_hash,
                        provider: &snapshot.provider,
                        block: s.poll.block,
                        wrapper: &entry.poll,
                        dependency: &entry.provider,
                        mir,
                        inventory: &report.extraction,
                        proof: &p.shown_theorems[0],
                    };
                    dispatch.extend(definitions.check(request, v, engine)?);
                    let premise = if entry.mapped {
                        " assuming Poll::map_err preserves the tag"
                    } else {
                        ""
                    };
                    v.diagnostic.get_or_insert_with(String::new).push_str(&format!(
                        ". MIR await in {} (coroutine {}, suspension {}, field {}, saved local {}): first poll starts live, Pending resumes the same field and Ready enters drop{premise}. Unwind, destruction, cancellation and progress remain open",
                        unit.id,snapshot.def_hash,s.variant,s.field,s.saved));
                }
            }
        }
    }
    Ok(dispatch)
}
