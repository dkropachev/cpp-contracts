//! A poll returning Pending must restore an active variant. A subsequent
//! poll is permitted only after Pending. This is a partial correctness
//! property of normal control flow, independent of progress and unwind.
mod forward;
pub(super) use forward::{check_awaits, compose};

use super::*;
use crate::{
    engine::{AnTTExecutor, VerificationEngine},
    model::TargetVerdict,
};
use contracts_frontend_rust::RawRustFunction;
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Machine {
    terminal: usize,
    variant_count: usize,
    take: usize,
    dispatch: usize,
    starts: Vec<usize>,
    constructors: Vec<(usize, usize)>,
    blocks: Vec<Block>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Block {
    block: usize,
    actions: Vec<Action>,
    kind: Kind,
    next: Vec<usize>,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Action {
    Set(usize),
    Restore(usize),
    Ready(bool),
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Panic,
    Unreachable,
    Return,
    Step,
}

#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq)]
enum Outcome {
    Ready(usize),
    Pending(usize),
    Panic,
}

impl Machine {
    // Reconcile *all* successors, even when losing one edge would
    // preserve the set of reachable block numbers.
    fn agrees(&self, cfg: &[Vec<usize>]) -> bool {
        let mut edges = BTreeMap::new();
        for row in cfg {
            let Some((bb, next)) = row.split_first() else {
                return false;
            };
            if edges.insert(*bb, next).is_some() {
                return false;
            }
        }
        if edges.remove(&0) != Some(&[self.take][..])
            || edges.remove(&self.take) != Some(&[self.dispatch][..])
        {
            return false;
        }
        let Some(branches) = edges.remove(&self.dispatch) else {
            return false;
        };
        if self.starts.len() != self.variant_count
            || self.starts.iter().any(|bb| !branches.contains(bb))
        {
            return false;
        }
        for b in &self.blocks {
            if edges.remove(&b.block) != Some(b.next.as_slice()) {
                return false;
            }
        }
        edges.is_empty()
            && branches.iter().all(|bb| {
                self.blocks.iter().any(|b| {
                    b.block == *bb
                        && (self.starts.contains(bb) || matches!(b.kind, Kind::Unreachable))
                })
            })
    }

    // The wrapper resolves the first discriminant. Explore every arm of
    // every later switch, even if data flow would rule some of them out.
    // A loop without an exit cannot by itself discharge a state.
    fn exits(&self) -> Option<BTreeSet<(usize, usize, Outcome)>> {
        let n = self.starts.len();
        let blocks: BTreeMap<_, _> = self.blocks.iter().map(|b| (b.block, b)).collect();
        let constructors: BTreeMap<_, _> = self.constructors.iter().copied().collect();
        if !(2..=32).contains(&n)
            || self.terminal >= n
            || blocks.len() > 512
            || blocks.len() != self.blocks.len()
            || blocks.contains_key(&self.dispatch)
            || constructors.len() != self.constructors.len()
            || constructors.values().any(|&v| v >= n)
        {
            return None;
        }
        let mut restored = BTreeSet::new();
        let mut visited = BTreeSet::new();
        let mut cases = BTreeSet::new();
        for (input, &start) in self.starts.iter().enumerate() {
            let mut seen = BTreeSet::new();
            let mut stack = vec![(start, self.terminal, None)];
            let before = cases.len();
            while let Some((bb, mut state, mut ready)) = stack.pop() {
                if !seen.insert((bb, state, ready)) {
                    continue;
                }
                visited.insert(bb);
                let b = blocks.get(&bb)?;
                for a in &b.actions {
                    match *a {
                        Action::Set(i) if i < n => state = i,
                        Action::Restore(l) => {
                            state = *constructors.get(&l)?;
                            restored.insert(l);
                        }
                        Action::Ready(r) if ready.is_none() => ready = Some(r),
                        _ => return None,
                    }
                }
                let exit = match (&b.kind, b.next.is_empty()) {
                    (Kind::Step, false) => {
                        stack.extend(b.next.iter().map(|&next| (next, state, ready)));
                        continue;
                    }
                    (Kind::Unreachable, true) => continue,
                    (Kind::Panic, true) if input == self.terminal => Outcome::Panic,
                    (Kind::Return, true)
                        if input != self.terminal && ready? == (state == self.terminal) =>
                    {
                        if state == self.terminal {
                            Outcome::Ready(state)
                        } else {
                            Outcome::Pending(state)
                        }
                    }
                    _ => return None,
                };
                cases.insert((input, bb, exit));
            }
            if cases.len() == before {
                return None;
            }
        }
        (restored.len() == constructors.len()
            && blocks.iter().all(|(bb, b)| {
                visited.contains(bb)
                    || (matches!(b.kind, Kind::Unreachable)
                        && b.next.is_empty()
                        && b.actions.is_empty())
            })
            && cases.iter().any(|c| matches!(c.2, Outcome::Pending(_)))
            && cases.iter().any(|c| matches!(c.2, Outcome::Ready(_))))
        .then_some(cases)
    }

    fn project(&self, digest: &str) -> Option<AnTTProjectInput> {
        let cases = self.exits()?;
        let mut text = String::from(
            "from std.Bool use Bool, true, false
from std.Path use ◌≡◌, refl

pub data State : Type 0 where
",
        );
        for i in 0..self.starts.len() {
            writeln!(text, "  tag{i} : State").ok()?;
        }
        text.push_str("\nabbrev pub active : State → Bool\n");
        for i in 0..self.starts.len() {
            writeln!(text, "active tag{i} = {}", i != self.terminal).ok()?;
        }
        text.push_str(
            "
abbrev pub ended : Bool → Bool
ended true = false
ended false = true

pub data Action : Type 0 where
  restore : State → Action
  finish : State → Action
  trapped : Action

abbrev pub legal : Bool → Action → Bool
legal true (restore s) = active s
legal true (finish s) = ended (active s)
legal true trapped = false
legal false (restore s) = false
legal false (finish s) = false
legal false trapped = true

pub data Observation : Type 0 where
",
        );
        let mut input = String::from("\nabbrev pub initial : Observation → State\n");
        let mut output = String::from("\nabbrev pub outcome : Observation → Action\n");
        let name = format!("poll_state_{digest}");
        let mut proof = format!(
            "\npub {name} : (x : Observation) → legal (active (initial x)) (outcome x) ≡ true\n"
        );
        for (i, (from, bb, out)) in cases.iter().enumerate() {
            let label = format!("exit{i}_bb{bb}");
            writeln!(text, "  {label} : Observation").ok()?;
            writeln!(input, "initial {label} = tag{from}").ok()?;
            let result = match out {
                Outcome::Ready(v) => format!("finish tag{v}"),
                Outcome::Pending(v) => format!("restore tag{v}"),
                Outcome::Panic => "trapped".to_string(),
            };
            writeln!(output, "outcome {label} = {result}").ok()?;
            writeln!(proof, "{name} {label} = refl").ok()?;
        }
        text.push_str(&input);
        text.push_str(&output);
        text.push_str(&proof);
        let mut project = AnTTProjectInput::new("obligations");
        project.add_file("src/Lib.antt", text);
        project.show_theorem(format!("obligations.{name}"));
        Some(project)
    }
}

fn state_project(
    raw: &RawRustFunction,
    target: &str,
) -> Result<Option<(Machine, AnTTProjectInput)>, VerifyError> {
    let mir = &raw.mir_safety;
    let Some(facts) = mir.get("poll_state") else {
        return Ok(None);
    };
    if raw.is_unsafe
        || mir["has_unsafe_syntax"] != false
        || !mir["mir_sha256"].as_str().is_some_and(is_valid_sha256_hex)
        || mir["provider_hash"].as_str().is_none_or(str::is_empty)
    {
        return Ok(None);
    }
    let machine: Machine = serde_json::from_value(facts.clone())
        .map_err(|e| VerifyError::RustMir(format!("invalid poll state evidence: {e}")))?;
    let cfg: Vec<Vec<usize>> = serde_json::from_value(mir["poll_cfg"].clone())
        .map_err(|e| VerifyError::RustMir(format!("invalid normal poll graph: {e}")))?;
    if mir["block_count"] != cfg.len() || !machine.agrees(&cfg) {
        return Err(VerifyError::IntegrityViolation(format!(
            "incomplete poll state graph for {}",
            target
        )));
    }
    let digest = canonical_json_sha256(&(
        &target,
        &raw.def_hash,
        &mir["provider_hash"],
        &mir["mir_sha256"],
        facts,
        cfg,
    ))?;
    let Some(project) = machine.project(&digest) else {
        return Ok(None);
    };
    Ok(Some((machine, project)))
}

pub(super) fn attach<E: AnTTExecutor>(
    raw: &RawRustFunction,
    v: &mut TargetVerdict,
    engine: &VerificationEngine<E>,
) -> Result<(), VerifyError> {
    let Some((machine, project)) = state_project(raw, &v.target_id)? else {
        return Ok(());
    };
    let receipt = engine.executor().execute(&project)?;
    check_project(&receipt, &project)?;
    v.theorem_names.extend(project.shown_theorems);
    v.conjunct_receipts.push(receipt);
    v.diagnostic.get_or_insert_with(String::new).push_str(&format!(
        ". MIR poll state: Pending restores a live variant and Ready leaves terminal variant {}. Direct panic branch excluded for live inputs only. Initial state, no polling after Ready and delegated exits remain caller obligations",machine.terminal));
    Ok(())
}
