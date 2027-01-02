//! Completion of a nested chain of cooperative awaits. The only leaf is a
//! PollFn whose concrete capture space the compiler wrapper can exhaust.
//! A callback, a Future impl or a destructor without code remains open.
use super::*;
use contracts_schema::canonical_json_sha256;
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::fmt::Write;

pub const GOAL: &str = "CompletedOrCancelled";
pub const PREMISES: [&str; 3] = [
    "runnable_eventually_polled",
    "wake_eventually_delivered",
    "external_call_eventually_completes",
];

// The scorecard distinguishes these from scheduling-only proofs and also
// checks that an otherwise valid receipt belongs to this compiler target.
pub const THEOREM_COUNT: usize = 2 + PREMISES.len();

pub fn theorems(target: &str) -> [String; THEOREM_COUNT] {
    let suffix = contracts_schema::sha256_bytes(target.as_bytes());
    [
        format!("obligations.completed_or_cancelled_{suffix}"),
        "obligations.release_on_exit".into(),
        "obligations.missing_wake_return".into(),
        "obligations.missing_delivery".into(),
        "obligations.missing_schedule".into(),
    ]
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Machine {
    width: usize,
    rows: Vec<Row>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Row {
    state: usize,
    next: usize,
    ready: bool,
    path: Vec<usize>,
    wakes: Vec<Wake>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Wake {
    block: usize,
    callee: String,
}

#[derive(Serialize)]
struct Frame<'a> {
    owner: &'a str,
    child: &'a str,
    enter: Vec<usize>,
    resume: Vec<usize>,
    pending: Vec<usize>,
    ready: Vec<usize>,
    cancel: Vec<usize>,
    release: Vec<&'a Value>,
    owned: BTreeSet<usize>,
    ready_drops: BTreeSet<usize>,
    cancel_drops: BTreeSet<usize>,
}

struct Graph<'a>(&'a [Value]);

fn integer(n: &Value) -> Option<usize> {
    n.as_u64()?.try_into().ok()
}

impl<'a> Graph<'a> {
    fn at(&self, i: usize) -> Option<&'a Value> {
        let b = self.0.get(i)?;
        (integer(&b["block"]) == Some(i) && b["cleanup"] == false).then_some(b)
    }

    fn arm(&self, bb: usize, tag: u64) -> Option<usize> {
        let b = self.at(bb)?;
        if b["kind"] != "switch" {
            return None;
        }
        let mut cases = BTreeMap::new();
        for c in b["cases"].as_array()? {
            if cases
                .insert(c["value"].as_u64()?, integer(&c["target"])?)
                .is_some()
            {
                return None;
            }
        }
        cases
            .get(&tag)
            .copied()
            .or_else(|| integer(&b["otherwise"]))
    }

    // Track the context argument through rustc's ResumeTy wrapping,
    // reborrows and moves. The callback must wake this poll's task.
    fn dispatch(
        &self,
        tag: u64,
        frame: usize,
        role: &BTreeMap<usize, &str>,
        leaf: bool,
    ) -> Option<Vec<usize>> {
        let mut pc = self.arm(0, tag)?;
        let mut path = vec![0];
        let mut seen = BTreeSet::from([0]);
        let mut context = BTreeSet::from([2usize]);
        let mut calls = Vec::new();
        let expected = match (tag, leaf) {
            (0, true) => &["poll_fn", "into_future", "pin", "poll"][..],
            (0, false) => &["into_future", "pin", "poll"][..],
            _ => &["pin", "poll"][..],
        };
        let mut pinned = None;
        loop {
            let i = *path.last()?;
            let b = self.at(i)?;
            for op in b["ownership"]["statements"].as_array()? {
                if op[0] == "partial" {
                    return None;
                }
                let Some(dest) = integer(&op[1]) else {
                    if tag != 0
                        || !matches!(op[0].as_str()?, "compute" | "assign")
                        || op[1][0] != frame
                        || op[1][1] != 3
                    {
                        return None;
                    }
                    continue;
                };
                let carried = op[2].as_array().is_some_and(|args| {
                    args.len() == 1
                        && matches!(args[0][0].as_str(), Some("read" | "move" | "exclusive"))
                        && integer(&args[0][1]).is_some_and(|x| context.contains(&x))
                });
                context.remove(&dest);
                if carried {
                    context.insert(dest);
                }
            }
            if i != 0 {
                pc = match b["kind"].as_str()? {
                    "goto" => integer(b["successors"].as_array()?.first()?)?,
                    "call" | "poll" => {
                        let r = *role.get(&i)?;
                        calls.push(r);
                        if r == "pin" {
                            if b["saved_pin"]["frame"] != frame {
                                return None;
                            }
                            pinned = Some(integer(&b["saved_pin"]["local"])?);
                        }
                        if r == "poll" {
                            let args = b["ownership"]["inputs"].as_array()?;
                            return (calls == expected
                                && b["kind"] == "poll"
                                && args.len() == 2
                                && args[0] == json!(["move", pinned?])
                                && args[1][0] == "move"
                                && context.contains(&integer(&args[1][1])?))
                            .then_some(path);
                        }
                        context.remove(&integer(&b["ownership"]["term"]["dest"])?);
                        integer(&b["normal"])?
                    }
                    _ => return None,
                };
            }
            if !seen.insert(pc) {
                return None;
            }
            path.push(pc);
        }
    }

    // Only drops of exactly the initialized fields and inert frame bookkeeping
    // can intervene between an outcome and the caller observing it.
    fn finish(
        &self,
        mut pc: usize,
        frame: usize,
        result: Option<(&str, u64)>,
    ) -> Option<(Vec<usize>, BTreeSet<usize>)> {
        let mut dropped = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut path = Vec::new();
        while seen.insert(pc) {
            let b = self.at(pc)?;
            path.push(pc);
            for op in b["ownership"]["statements"].as_array()? {
                match op[0].as_str()? {
                    "clear" => (),
                    "state" if op[1] == json!([frame]) && op[2] == result?.1 => (),
                    "assign" | "compute" | "Pending" | "Ready"
                        if result.is_some() && op[1].is_u64() => {}
                    _ => return None,
                }
            }
            pc = match b["kind"].as_str()? {
                "goto" => integer(b["successors"].as_array()?.first()?)?,
                "drop" => {
                    let f = integer(&b["field"])?;
                    if b["variant"] != 3
                        || b["ownership"]["term"]["drop"] != json!([frame, 3, f])
                        || !dropped.insert(f)
                    {
                        return None;
                    }
                    integer(&b["normal"])?
                }
                "return" => {
                    if let Some((name, tag)) = result {
                        if b["result_variant"] != name || b["saved_variant"] != tag {
                            return None;
                        }
                    }
                    return Some((path, dropped));
                }
                _ => return None,
            };
        }
        None
    }
}

fn frame(c: &Value) -> Option<Frame<'_>> {
    let [(suspend, 3, resume)]: [(u64, u64, u64); 1] = poll::resumptions(c)?.try_into().ok()?
    else {
        return None;
    };
    let response = &c["response"];
    let poll = Graph(c["poll_blocks"].as_array()?);
    let drops = Graph(c["drop_blocks"].as_array()?);
    let layout = &c["layout"];
    if layout["captures"]
        .as_array()?
        .iter()
        .any(|f| f["needs_drop"] != false)
        || layout["variants"].as_array()?.len() != 4
        || poll.arm(0, 3)? as u64 != resume
    {
        return None;
    }
    let mut roles = BTreeMap::new();
    let mut pin = None;
    for call in response["calls"].as_array()? {
        let i = integer(&call["block"])?;
        let b = poll.at(i)?;
        let role = call["role"].as_str()?;
        if call["callee"] != b["def_hash"] || roles.insert(i, role).is_some() {
            return None;
        }
        if role == "pin" {
            pin = Some(&b["saved_pin"]);
        }
    }
    let pin = pin?;
    let root = integer(&pin["frame"])?;
    let leaf = response["leaf"].as_bool()?;
    let enter = poll.dispatch(0, root, &roles, leaf)?;
    let resume = poll.dispatch(3, root, &roles, leaf)?;
    if enter.last() != resume.last()
        || pin["variant"] != 3
        || !roles.keys().all(|i| enter.contains(i))
    {
        return None;
    }
    let fields = response["fields"].as_array()?;
    let live = layout["variants"][3].as_array()?;
    if fields.len() != live.len() || fields.iter().filter(|f| f["awaited"] == true).count() != 1 {
        return None;
    }
    let mut expected = BTreeSet::new();
    let mut release = Vec::new();
    for (i, f) in fields.iter().enumerate() {
        let init = integer(&f["init"])?;
        if f["slot"] != i || !enter.contains(&init) || resume.contains(&init) {
            return None;
        }
        let index = integer(&live[i])?;
        let slot = layout["saved"].as_array()?.get(index)?;
        let needs = slot["needs_drop"].as_bool()?;
        if needs {
            expected.insert(i);
        }
        if f["awaited"] == true {
            if pin["field"] != i
                || pin["saved"] != index
                || pin["type"] != slot["type"]
                || pin["needs_drop"] != needs
                || needs == leaf
            {
                return None;
            }
        } else {
            if !needs || f["release"]["destructor"].as_str()?.is_empty() {
                return None;
            }
            release.push(f);
        }
    }
    let b = poll.at(*enter.last()?)?;
    let case = |out: &str| {
        let branch = &b["poll_cases"][out];
        let switch = integer(&b["normal"])?;
        let pc = poll.arm(switch, branch["tag"].as_u64()?)?;
        (pc == integer(&branch["target"])?).then_some(pc)
    };
    let (pending, early) = poll.finish(case("pending")?, root, Some(("Pending", 3)))?;
    if !early.is_empty() {
        return None;
    }
    if *pending.last()? as u64 != suspend {
        return None;
    }
    let (ready, ready_drops) = poll.finish(case("ready")?, root, Some(("Ready", 1)))?;
    let (cancel, cancel_drops) = drops.finish(drops.arm(0, 3)?, 1, None)?;
    if ready_drops != expected || cancel_drops != expected {
        return None;
    }
    for tag in [0, 1] {
        if !drops.finish(drops.arm(0, tag)?, 1, None)?.1.is_empty() {
            return None;
        }
    }
    Some(Frame {
        owner: c["def_hash"].as_str()?,
        child: response["awaited"].as_str()?,
        enter,
        resume,
        pending,
        ready,
        cancel,
        release,
        owned: expected,
        ready_drops,
        cancel_drops,
    })
}

impl Machine {
    fn read(closure: &Value) -> Option<Self> {
        let machine = Self::deserialize(&closure["machine"]).ok()?;
        let graph = Graph(closure["blocks"].as_array()?);
        if machine.width > 6 || machine.rows.len() != 1 << machine.width {
            return None;
        }
        for (i, row) in machine.rows.iter().enumerate() {
            if row.state != i
                || row.next >= machine.rows.len()
                || row.path.first() != Some(&0)
                || graph.at(*row.path.last()?)?["kind"] != "return"
                || row.wakes.len() > 1
                || (row.ready && !row.wakes.is_empty())
            {
                return None;
            }
            let mut wake = row.wakes.iter();
            for pair in row.path.windows(2) {
                let b = graph.at(pair[0])?;
                if !b["successors"].as_array()?.contains(&json!(pair[1])) {
                    return None;
                }
                if b["event"] == "wake-ref" {
                    let w = wake.next()?;
                    if w.block != pair[0] || b["def_hash"] != w.callee {
                        return None;
                    }
                }
            }
            if wake.next().is_some() {
                return None;
            }
        }
        Some(machine)
    }

    // Universally quantify the initial Boolean vector. A rejected vector
    // need not be constructible by every caller, so even a concrete lasso
    // in this model leaves the program obligation open rather than violated.
    fn audit(&self, target: &str) -> Option<crate::temporal::OmissionWitnessReport> {
        use crate::temporal::{
            check_fair_leads_to_with_omissions, FairnessPremise, FiniteModel, StateId,
        };
        let initial = StateId(0);
        let returned = StateId(1);
        let cancelled = StateId(2);
        let mut graph = FiniteModel::new(target, initial);
        graph.mark_terminal(returned);
        graph.mark_terminal(cancelled);
        for row in &self.rows {
            let runnable = StateId(3 + 3 * row.state);
            let entered = StateId(runnable.0 + 1);
            let issued = StateId(runnable.0 + 2);
            graph.add_transition(initial, "select", runnable);
            graph.add_transition(runnable, "stutter", runnable);
            graph.add_transition(runnable, "cancel", cancelled);
            if row.ready {
                graph.add_transition(runnable, "poll", returned);
            } else {
                graph.add_transition(runnable, "poll", entered);
                graph.add_transition(entered, "stutter", entered);
                if row.wakes.is_empty() {
                    graph.add_transition(entered, "cancel", cancelled);
                } else {
                    graph.add_transition(entered, "wake_returns", issued);
                    graph.add_transition(issued, "stutter", issued);
                    graph.add_transition(issued, "cancel", cancelled);
                    graph.add_transition(issued, "deliver", StateId(3 + 3 * row.next));
                }
            }
        }
        for (premise, event) in PREMISES.iter().zip(["poll", "deliver", "wake_returns"]) {
            graph.add_fairness(FairnessPremise::new(
                *premise,
                premise_temporal_formula(premise)?,
                [event],
            ));
        }
        check_fair_leads_to_with_omissions(
            &graph,
            |x| x == initial,
            |x| x == returned || x == cancelled,
        )
        .ok()
    }
}

fn extract(raw: &RawRustFunction) -> Option<(Vec<Frame<'_>>, Machine)> {
    if !raw.is_async
        || raw.is_unsafe
        || raw.mir_safety["has_unsafe_block"] != false
        || raw.coroutines.is_empty()
    {
        return None;
    }
    let mut nested = vec![&raw.mir_safety];
    while let Some(mir) = nested.pop() {
        if mir["has_unsafe_block"] != false {
            return None;
        }
        for kind in ["coroutine_bodies", "closures"] {
            for child in mir[kind].as_array()? {
                nested.push(&child["mir_safety"]);
            }
        }
    }
    let mut by_id = BTreeMap::new();
    let mut current = None;
    for c in &raw.coroutines {
        let key = c["def_hash"].as_str()?;
        if key.is_empty()
            || by_id.insert(key, c).is_some()
            || (c["outer"].as_bool()? && current.replace(key).is_some())
        {
            return None;
        }
    }
    let mut frames = Vec::new();
    while let Some(c) = by_id.remove(current?) {
        let f = frame(c)?;
        let children = c["closures"].as_array()?;
        current = Some(f.child);
        frames.push(f);
        if c["response"]["leaf"].as_bool()? {
            let [child] = children.as_slice() else {
                return None;
            };
            if !by_id.is_empty()
                || child["def_hash"] != current?
                || child["parent_hash"] != c["def_hash"]
            {
                return None;
            }
            return Some((frames, Machine::read(child)?));
        }
        if !children.is_empty() {
            return None;
        }
    }
    None
}

fn evaluate(
    raw: &RawRustFunction,
    premises: &[String],
) -> Result<(AnTTProjectInput, String), String> {
    let (frames, machine) = extract(raw)
        .ok_or("unsupported or incomplete poll, child, resume or cancellation paths")?;
    let target = contracts_frontend_rust::rust_definition_id(
        &raw.crate_name,
        &raw.def_hash,
        &raw.qualified_name,
    )
    .map_err(|e| e.to_string())?;
    let release = frames
        .iter()
        .flat_map(|f| f.release.iter())
        .collect::<Vec<_>>();
    for marker in &release {
        if marker["release"]["sets_flag"] != true {
            return Err(format!(
                "unreleased guard on Ready and cancellation {marker}"
            ));
        }
    }
    let audit = machine
        .audit(&target)
        .ok_or("failed to construct temporal model")?;
    let paths = json!({"frames":frames,"callback":machine});
    if audit.full_report.status != ProofStatus::Conditional || !audit.all_premises_necessary {
        return Err(format!(
            "wake or response is missing or cyclic {} {paths}",
            json!(audit.full_report.lasso)
        ));
    }
    for p in PREMISES {
        if !premises.iter().any(|s| s == p) {
            return Err(format!(
                "missing {p}, counterexample {}",
                json!(audit.omissions[p].lasso)
            ));
        }
    }
    if premises != PREMISES {
        return Err("expected the canonical three scheduling and wake service premises".into());
    }
    let digest = canonical_json_sha256(&(&target, &raw.coroutines, &paths, &audit))
        .map_err(|e| e.to_string())?;
    let project =
        kernel(&target, &digest, &machine, &frames).ok_or("no finite MIR response derivation")?;
    let detail =
        json!({"fairness":premises,"omissions":audit.omissions,"paths":paths,"digest":digest});
    Ok((project, detail.to_string()))
}

pub(super) fn project(raw: &RawRustFunction, premises: &[String]) -> Option<AnTTProjectInput> {
    evaluate(raw, premises).ok().map(|(p, _)| p)
}

pub(super) fn explanation(raw: &RawRustFunction, premises: &[String]) -> String {
    match evaluate(raw, premises) {
        Ok((_, detail)) => detail,
        Err(reason) => reason,
    }
}

// The step function is total over the extracted poll states. After a
// Pending poll the next observed event depends on that row's successor.
// Construct each response derivation using the actual sequence of edges.
fn kernel(
    target: &str,
    digest: &str,
    machine: &Machine,
    frames: &[Frame<'_>],
) -> Option<AnTTProjectInput> {
    let names = theorems(target);
    let theorem = names[0].strip_prefix("obligations.")?;
    let mut text = String::from(
        "pub mod Temporal
from Prim.Native.Nat use ℕ, zero
from std.Bool use Bool, true, false
from std.Path use ◌≡◌, refl
from obligations.Temporal use Leads, Choice, cases, compose, now, propagate

pub data State : Type 0 where
",
    );
    let state = |i| format!("s{i}_{digest}");
    for row in &machine.rows {
        writeln!(text, "  {} : State", state(row.state)).ok()?;
    }
    text.push_str(
        "
pub data Action : Type 0 where
  finished : Action
  invoke : State → Action

abbrev pub step : State → Action
",
    );
    for row in &machine.rows {
        let action = if row.ready {
            "finished".into()
        } else if !row.wakes.is_empty() {
            format!("invoke {}", state(row.next))
        } else {
            return None;
        };
        writeln!(text, "step {} = {action}", state(row.state)).ok()?;
    }
    write!(
        text,
        "
abbrev pub afterPoll : (State → ℕ → Type 0) → (ℕ → Type 0) → Action → ℕ → Type 0
afterPoll entered done finished = done
afterPoll entered done (invoke next) = entered next

pub remain : {{P : ℕ → Type 0}} → Leads P P
remain t x = now x

pub advance : {{A B C X D : ℕ → Type 0}} →
  Leads A B → Leads B (Choice C D) → Leads C (Choice X D) → Leads X D → Leads A D
advance complete deliver schedule rest =
  compose complete (compose deliver (cases (compose schedule (cases rest remain)) remain))

pub {theorem} : (entered issued runnable : State → ℕ → Type 0) → (done : ℕ → Type 0) →
  ((s : State) → Leads (entered s) (issued s)) →
  ((s : State) → Leads (issued s) (Choice (runnable s) done)) →
  ((s : State) → Leads (runnable s) (Choice (afterPoll entered done (step s)) done)) →
  (s : State) → Leads (runnable s) done
"
    )
    .ok()?;
    for row in &machine.rows {
        let mut seen = BTreeSet::new();
        let mut r = row;
        let mut proof = String::new();
        while !r.ready {
            if !seen.insert(r.state) {
                return None;
            }
            let s = state(r.next);
            write!(
                proof,
                "(advance (complete {s}) (deliver {s}) (schedule {s}) "
            )
            .ok()?;
            r = machine.rows.get(r.next)?;
        }
        proof.push_str("remain");
        proof.push_str(&")".repeat(seen.len()));
        let s = state(row.state);
        writeln!(text,"{theorem} entered issued runnable done complete deliver schedule {s} = compose (schedule {s}) (cases {proof} remain)").ok()?;
    }

    // Compare the observed effects at each exit with the required effects
    // from the *saved layout*. Slot order is irrelevant because the
    // recognized guards each own a distinct exclusive borrow.
    text.push_str(
        "
pub data Effects : Type 0 where
  none : Effects
  child : ℕ → Effects → Effects
  writeFlag : ℕ → Bool → Effects → Effects

pub data Exit : Type 0 where
",
    );
    let mut exits = Vec::new();
    for (i, frame) in frames.iter().enumerate() {
        let effects = |slots: &BTreeSet<usize>, required: bool| {
            let mut tail = "none".to_string();
            for slot in slots.iter().rev() {
                if let Some(marker) = frame.release.iter().find(|f| f["slot"] == *slot) {
                    let value = required || marker["release"]["sets_flag"] == true;
                    tail = format!("(writeFlag {slot} {value} {tail})");
                } else {
                    tail = format!("(child {slot} {tail})");
                }
            }
            tail
        };
        for (outcome, path, observed) in [
            ("ready", &frame.ready, &frame.ready_drops),
            ("cancel", &frame.cancel, &frame.cancel_drops),
        ] {
            let name = format!("{outcome}_{i}_bb{}_{}", path.last()?, digest);
            writeln!(text, "  {name} : Exit").ok()?;
            exits.push((name, effects(&frame.owned, true), effects(observed, false)));
        }
    }
    for (name, expected) in [("required", true), ("observed", false)] {
        writeln!(text, "\nabbrev pub {name} : Exit → Effects").ok()?;
        for (exit, layout, drops) in &exits {
            writeln!(
                text,
                "{name} {exit} = {}",
                if expected { layout } else { drops }
            )
            .ok()?;
        }
    }
    text.push_str(
        "
pub release_on_exit : (e : Exit) → observed e ≡ required e
",
    );
    for (exit, _, _) in exits {
        writeln!(text, "release_on_exit {exit} = refl").ok()?;
    }
    text.push_str("
abbrev pub Always : ℕ → Type 0
Always t = true ≡ true

abbrev pub Never : ℕ → Type 0
Never t = false ≡ true

-- In each omission trace the active prefix is continuously enabled. The
-- two retained services are identities, and the next poll never happens.
pub missing_wake_return : (Leads Never Never → Leads Never Never → Leads Always Never) → false ≡ true
missing_wake_return claim = propagate (claim remain remain) (λ t x. x) zero refl

pub missing_delivery : (Leads Always Always → Leads Never Never → Leads Always Never) → false ≡ true
missing_delivery claim = propagate (claim remain remain) (λ t x. x) zero refl

pub missing_schedule : (Leads Always Always → Leads Always Always → Leads Always Never) → false ≡ true
missing_schedule claim = propagate (claim remain remain) (λ t x. x) zero refl
");
    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("asynchronous/Temporal", "src/Temporal.antt")
        .ok()?;
    project.add_file("src/Lib.antt", text);
    for name in names {
        project.show_theorem(name);
    }
    Some(project)
}
