//! A local ordering property of normal Poll::Pending returns. Checking
//! registration never discharges a wake, response, or termination goal.
pub mod resolution;
use super::*;
use crate::model::TargetVerdict;
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex};
use serde::Deserialize;
use std::fmt::Write;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Transfers {
    context: usize,
    blocks: Vec<Block>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Block {
    block: usize,
    ops: Vec<Vec<Value>>,
    call: Option<Call>,
    test: Option<usize>,
    slot: Option<Slot>,
    dispose: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Slot {
    state: String,
    adt: String,
    provider: String,
    tag: usize,
    field: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    definition: String,
    provider: String,
    resolved: Option<String>,
    resolved_provider: Option<String>,
    role: String,
    dest: usize,
    args: Vec<Option<usize>>,
}

fn index(n: &Value) -> Option<usize> {
    n.as_u64()?.try_into().ok()
}

struct Graph<'a> {
    flow: &'a [Value],
    blocks: BTreeMap<usize, &'a Block>,
    predecessors: BTreeMap<usize, Vec<usize>>,
    sites: BTreeMap<usize, &'a Value>,
}

impl<'a> Graph<'a> {
    fn read(raw: &'a RawRustFunction, rows: &'a [Block]) -> Option<Self> {
        let mir = &raw.mir_safety;
        let flow = raw.synchronization.as_array()?;
        let blocks: BTreeMap<_, _> = rows.iter().map(|b| (b.block, b)).collect();
        if blocks.len() != rows.len() || index(&mir["block_count"])? != blocks.len() {
            return None;
        }
        let mut sites = BTreeMap::new();
        for site in mir["interaction_sites"].as_array()? {
            if site["caller"] == raw.def_hash
                && site["cleanup"] == false
                && sites.insert(index(&site["block"])?, site).is_some()
            {
                return None;
            }
        }
        // Reconstruct normal reachability from the separate synchronization CFG.
        // Missing arms can conceal an unregistered return or a lost wake.
        let mut predecessors = BTreeMap::from([(0, vec![])]);
        let mut stack = vec![0];
        while let Some(bb) = stack.pop() {
            let b = flow.get(bb)?;
            if !blocks.contains_key(&bb) || b["block"] != bb || b["cleanup"] != false {
                return None;
            }
            for target in b["successors"].as_array()? {
                let next = index(target)?;
                if !flow.get(next)?["cleanup"].as_bool()? {
                    predecessors
                        .entry(next)
                        .or_insert_with(|| {
                            stack.push(next);
                            vec![]
                        })
                        .push(bb);
                }
            }
        }
        (predecessors.len() == blocks.len() && predecessors.get(&0)?.is_empty()).then_some(Self {
            flow,
            blocks,
            predecessors,
            sites,
        })
    }

    fn call(&self, bb: usize) -> Option<(&Call, usize)> {
        let c = self.blocks.get(&bb)?.call.as_ref()?;
        let b = self.flow.get(bb)?;
        let site = self.sites.get(&bb)?;
        let normal = index(&b["normal"])?;
        let resolved = c.resolved.as_deref()?;
        let provider = c.resolved_provider.as_deref()?;
        if c.dest == 0
            || c.definition.is_empty()
            || c.provider.is_empty()
            || provider.is_empty()
            || resolved.is_empty()
            || b["def_hash"] != c.definition
            || site["normal"] != normal
            || b["successors"][0] != normal
            || !self.blocks.contains_key(&normal)
            || b["successors"]
                .as_array()?
                .iter()
                .skip(1)
                .any(|n| index(n).is_none_or(|x| self.blocks.contains_key(&x)))
            || (resolved == c.definition && provider != c.provider)
        {
            return None;
        }
        // The interaction inventory expands mem::drop into drop glue. The
        // direct FnDef is still independently present in the CFG above.
        let ok = if c.role == "drop" {
            c.definition == resolved
                && site["kind"] == "glue"
                && is_valid_sha256_hex(site["shim"].as_str()?)
        } else {
            matches!(site["kind"].as_str()?, "call" | "checked")
                && site["callee"] == resolved
                && site["provider"] == provider
        };
        ok.then_some((c, normal))
    }

    // Require a unique entry prefix for every assignment of Pending.
    // The return epilogue may be shared with arbitrary Ready paths.
    fn path(&self, context: usize, mut bb: usize) -> Option<Vec<Event>> {
        let mut prefix = Vec::new();
        while bb != 0 {
            if prefix.len() >= self.blocks.len() {
                return None;
            }
            prefix.push(bb);
            let [prev] = self.predecessors.get(&bb)?.as_slice() else {
                return None;
            };
            bb = *prev;
        }
        let mut trace = Trace::new(context);
        let mut seen = BTreeSet::new();
        loop {
            if !seen.insert(bb) {
                return None;
            }
            let block = self.blocks.get(&bb)?;
            let b = self.flow.get(bb)?;
            for op in &block.ops {
                trace.transfer(bb, op)?;
            }
            let expected = prefix.pop();
            let next = match b["kind"].as_str()? {
                "call" => {
                    let (call, next) = self.call(bb)?;
                    trace.invoke(bb, call, b["event"].as_str())?;
                    next
                }
                "goto" => {
                    let [target] = b["successors"].as_array()?.as_slice() else {
                        return None;
                    };
                    index(target)?
                }
                "switch" => trace.branch(bb, block.test?, expected, b)?,
                "return" if expected.is_none() && b["successors"].as_array()?.is_empty() => {
                    trace.steps.push(Event::Return(bb));
                    return Some(trace.steps);
                }
                _ => return None,
            };
            if expected.is_some_and(|n| n != next) {
                return None;
            }
            bb = next;
        }
    }
}

#[derive(Clone, Copy)]
enum Origin {
    Context(usize),
    Source(usize),
    Fresh(usize),
    Mutex,
    Guard(usize),
    State(usize),
    Tag(usize),
    Slot(usize, usize, usize),
    Prior(usize),
    Flag(bool),
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, Deserialize)]
enum Event {
    Lookup(usize, usize, usize),
    Clone(usize, usize, usize),
    Guard(usize, usize),
    Borrow(usize, usize, usize),
    Select(usize, usize, usize),
    Replace(usize, usize, usize, usize, usize, usize),
    Release(usize, usize),
    Discard(usize, usize),
    Pending(usize),
    Return(usize),
}

struct Trace {
    locals: BTreeMap<usize, Origin>,
    steps: Vec<Event>,
}

impl Trace {
    fn new(cx: usize) -> Self {
        Self {
            locals: BTreeMap::from([(cx, Origin::Context(cx))]),
            steps: vec![],
        }
    }

    fn transfer(&mut self, bb: usize, op: &[Value]) -> Option<()> {
        use Origin::*;
        let (kind, args) = op.split_first()?;
        let get = |s: &Value| self.locals.get(&index(s)?).copied();
        let (dst, value) = match (kind.as_str()?, args) {
            ("pending", []) => {
                self.steps.push(Event::Pending(bb));
                return Some(());
            }
            ("clear", [d]) => {
                self.locals.remove(&index(d)?);
                return Some(());
            }
            ("flag", [d, v]) => (d, Flag(v.as_bool()?)),
            ("input", [d]) => (d, Mutex),
            ("borrow", [d, s]) => (d, get(s)?),
            ("move", [d, s]) => (d, self.locals.remove(&index(s)?)?),
            ("tag", [d, s]) => {
                let State(state) = get(s)? else { return None };
                (d, Tag(state))
            }
            ("field", [d, s, v, i]) => {
                let State(state) = get(s)? else { return None };
                (d, Slot(state, index(v)?, index(i)?))
            }
            _ => return None,
        };
        let dst = index(dst)?;
        if dst == 0 {
            return None;
        }
        self.locals.insert(dst, value);
        Some(())
    }

    fn branch(
        &mut self,
        bb: usize,
        test: usize,
        expected: Option<usize>,
        b: &Value,
    ) -> Option<usize> {
        let (arms, otherwise) = switch(b)?;
        match *self.locals.get(&test)? {
            Origin::Flag(flag) => Some(arms.get(&usize::from(flag)).copied().unwrap_or(otherwise)),
            Origin::Tag(state) => {
                let next = expected?;
                if next == otherwise {
                    return None;
                }
                let tag = arms.into_iter().find(|(_, target)| *target == next)?.0;
                self.steps.push(Event::Select(bb, state, tag));
                Some(next)
            }
            _ => None,
        }
    }

    fn invoke(&mut self, bb: usize, c: &Call, event: Option<&str>) -> Option<()> {
        use Origin::*;
        let d = c.dest;
        let mut take = |arg: &Option<usize>| self.locals.remove(&(*arg)?);
        let (step, value) = match (c.role.as_str(), c.args.as_slice()) {
            ("context", [s]) if event == Some("context-waker") => {
                let Context(cx) = take(s)? else { return None };
                (Event::Lookup(bb, cx, d), Some(Source(d)))
            }
            ("clone", [s]) => {
                let Source(w) = take(s)? else { return None };
                (Event::Clone(bb, w, d), Some(Fresh(d)))
            }
            ("guard", [s]) if matches!(take(s)?, Mutex) => (Event::Guard(bb, d), Some(Guard(d))),
            ("deref", [s]) => {
                let Guard(g) = take(s)? else { return None };
                (Event::Borrow(bb, g, d), Some(State(d)))
            }
            ("replace", [s, v]) => {
                let Slot(state, tag, field) = take(s)? else {
                    return None;
                };
                let Fresh(fresh) = take(v)? else { return None };
                (
                    Event::Replace(bb, state, tag, field, fresh, d),
                    Some(Prior(d)),
                )
            }
            ("drop", [s]) => match take(s)? {
                Guard(g) if event == Some("mutex-drop") => (Event::Release(bb, g), None),
                Prior(old) if event.is_none() => (Event::Discard(bb, old), None),
                _ => return None,
            },
            _ => return None,
        };
        self.steps.push(step);
        self.locals.remove(&d);
        if let Some(origin) = value {
            self.locals.insert(d, origin);
        }
        Some(())
    }
}

// Print the actual origins separately from the proof term. In particular,
// a different field variant, guard or displaced waker must not unify.
fn theorem(steps: &[Event], context: usize, name: &str) -> Option<String> {
    use Event::*;
    let [Lookup(l, cx, source), Clone(c, w, fresh), Guard(a, g), Borrow(b, owner, state), Select(s, view, tag), Replace(put, base, variant, field, new, old), Release(r, guard), Discard(d, prior), Pending(p), Return(end)] =
        steps
    else {
        return None;
    };
    if cx != &context
        || w != source
        || owner != g
        || view != state
        || base != state
        || variant != tag
        || new != fresh
        || guard != g
        || prior != old
    {
        return None;
    }
    Some(format!(
        "
pub {name} : Registered {context}
  (lookupAt {l} {cx} {source} (cloneAt {c} {w} {fresh} (guardAt {a} {g}
    (borrowAt {b} {owner} {state} (selectAt {s} {view} {tag}
      (replaceAt {put} {base} {variant} {field} {new} {old}
        (releaseAt {r} {guard} (discardAt {d} {prior} (pendingAt {p} (returnAt {end}))))))))))
{name} = fromContext {context} {l} {source} {c} {fresh}
  (underGuard {fresh} {a} {g} {b} {state} {s} {tag} {put} {field} {old}
    (inOrder {g} {old} {r} {d} {p} {end}))
"
    ))
}

/// An auxiliary obligation reconstructed from the compiler inventory. Keep
/// the origin trace so report consumers can regenerate the whole project.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Registration {
    observation_sha256: String,
    context: usize,
    paths: BTreeMap<usize, Vec<Event>>,
    slots: BTreeMap<usize, Slot>,
}

impl Registration {
    pub fn extract(raw: &RawRustFunction, target: &str) -> Option<Self> {
        Self::prepare(raw, target).map(|(observation, _)| observation)
    }

    fn prepare(raw: &RawRustFunction, target: &str) -> Option<(Self, AnTTProjectInput)> {
        let mir = &raw.mir_safety;
        let facts = mir.get("waker_registration")?;
        if raw.is_unsafe
            || raw.is_async
            || !raw.coroutines.is_empty()
            || mir["has_unsafe_block"] != false
            || mir["has_unsafe_syntax"] != false
            || mir["is_acyclic"] != true
            || !mir["mir_sha256"].as_str().is_some_and(is_valid_sha256_hex)
            || mir["provider_hash"].as_str().is_none_or(str::is_empty)
        {
            return None;
        }
        let transfers = Transfers::deserialize(facts).ok()?;
        let graph = Graph::read(raw, &transfers.blocks)?;
        let context = transfers.context;
        if context == 0 || context > raw.parameters.len() {
            return None;
        }
        let mut slots = BTreeMap::new();
        let mut paths = BTreeMap::new();
        for block in &transfers.blocks {
            for op in &block.ops {
                if op.first()?.as_str()? == "pending" {
                    let path = graph.path(context, block.block)?;
                    if let [_, _, Event::Guard(bb, _), ..] = path.as_slice() {
                        if let Some(slot) = &graph.blocks.get(bb)?.slot {
                            slots.insert(block.block, slot.clone());
                        }
                    }
                    paths.insert(block.block, path);
                }
            }
        }
        if paths.is_empty() {
            return None;
        }
        let observation_sha256 = canonical_json_sha256(&(
            &raw.def_hash,
            &mir["provider_hash"],
            &mir["mir_sha256"],
            facts,
            &raw.synchronization,
            &mir["interaction_sites"],
        ))
        .ok()?;
        let observation = Self {
            observation_sha256,
            context,
            paths,
            slots,
        };
        // Only store obligations for complete traces in the supported fragment.
        let project = observation.project(target)?;
        Some((observation, project))
    }

    fn project(&self, target: &str) -> Option<AnTTProjectInput> {
        if self.paths.is_empty()
            || self.context == 0
            || !is_valid_sha256_hex(&self.observation_sha256)
        {
            return None;
        }
        let digest = canonical_json_sha256(&(target, self)).ok()?;
        let mut project = AnTTProjectInput::new("obligations");
        let mut text = String::from(include_str!("registration.antt"));
        for (block, path) in &self.paths {
            if !matches!(path.as_slice(), [.., Event::Pending(bb), Event::Return(_)] if bb == block)
            {
                return None;
            }
            if let Some(slot) = self.slots.get(block) {
                if !matches!(path.as_slice(), [_, _, _, _, _, Event::Replace(_, _, tag, field, _, _), ..]
                    if *tag == slot.tag && *field == slot.field && !slot.adt.is_empty() && !slot.provider.is_empty())
                {
                    return None;
                }
            }
            let name = format!("pending_registration_{digest}_{block}");
            writeln!(text, "{}", theorem(path, self.context, &name)?).ok()?;
            project.show_theorem(format!("obligations.{name}"));
        }
        project.add_file("src/Lib.antt", text);
        Some(project)
    }

    /// A registration proof cannot replace any other dimension of the scorecard.
    pub fn matches(&self, target: &str, receipt: &contracts_antt::AnTTReceipt) -> bool {
        self.project(target).is_some_and(|project| {
            project.shown_theorems == receipt.dual_kernel.shown_theorems
                && check_project(receipt, &project).is_ok()
        })
    }
}

pub(in crate::rust_mir) fn attach<E: AnTTExecutor>(
    raw: &RawRustFunction,
    v: &mut TargetVerdict,
    engine: &VerificationEngine<E>,
) -> Result<(), VerifyError> {
    if let Some((_, project)) = Registration::prepare(raw, &v.target_id) {
        record(v, engine, project,
            ". On normal Pending returns, the cloned context waker replaces the guarded field before the guard and then the prior value are dropped. Wake delivery remains open")?;
    }
    if let Some((_, project)) = resolution::Resolution::prepare(raw, &v.target_id) {
        record(v, engine, project,
            ". For the selected guarded variant, normal execution writes a different variant and drops the guard before waking exactly the displaced Some value. None skips wake. Delivery and reachability remain open")?;
    }
    Ok(())
}

fn record<E: AnTTExecutor>(
    v: &mut TargetVerdict,
    engine: &VerificationEngine<E>,
    project: AnTTProjectInput,
    summary: &str,
) -> Result<(), VerifyError> {
    let receipt = engine.executor().execute(&project)?;
    check_project(&receipt, &project)?;
    v.theorem_names.extend(project.shown_theorems);
    v.conjunct_receipts.push(receipt);
    v.diagnostic
        .get_or_insert_with(String::new)
        .push_str(summary);
    Ok(())
}

fn switch(b: &Value) -> Option<(BTreeMap<usize, usize>, usize)> {
    let mut arms = BTreeMap::new();
    let mut edges = Vec::new();
    for case in b["cases"].as_array()? {
        let target = index(&case["target"])?;
        if arms.insert(index(&case["value"])?, target).is_some() {
            return None;
        }
        edges.push(target);
    }
    let otherwise = index(&b["otherwise"])?;
    edges.push(otherwise);
    if edges != Vec::<usize>::deserialize(&b["successors"]).ok()? {
        return None;
    }
    Some((arms, otherwise))
}
