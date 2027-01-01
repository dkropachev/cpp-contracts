//! Replay closed MIR traces against complete sequence contracts. Concrete replay
//! can refute a claim. Only the quantified equation can prove it.
use super::*;
use crate::vc::{ConcreteCounterexample, ConcreteValue, VcKind};
use contracts_ir::BlockId;
use serde::Deserialize;
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    arity: usize,
    input_type: String,
    result_type: String,
    mutable: bool,
    record_fields: Vec<String>,
    trace: Trace,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Trace {
    kind: Kind,
    path: Vec<u32>,
    events: Vec<Event>,
}

#[derive(Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Slice,
    Vector,
    Record,
    Iterator,
}

#[derive(Deserialize)]
struct Event {
    block: u32,
    statement: usize,
    #[serde(flatten)]
    op: Op,
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "lowercase", deny_unknown_fields)]
enum Op {
    Check {
        index: usize,
    },
    Index {
        index: usize,
        trait_method: String,
        implementation: String,
    },
    Read {
        index: usize,
    },
    Write {
        index: usize,
        value: Source,
    },
    Advance {
        trait_method: String,
        implementation: String,
    },
    Pack {
        fields: Vec<Source>,
    },
    Return {
        value: Source,
    },
}

#[derive(Deserialize, Copy, Clone)]
#[serde(rename_all = "lowercase")]
enum Source {
    Constant(u8),
    Parameter(usize),
    Read(usize),
}

enum Contract {
    Copy,
    Next,
    Read(usize),
    Replace(usize),
}

struct Goal<'a> {
    root: &'a str,
    input: Option<&'a str>,
    contract: Contract,
    // Exact record size, or minimum length of a slice/vector. The rest is
    // universally quantified, never truncated to a finite test case.
    prefix: usize,
}

fn goal<'a>(
    raw: &'a RawRustFunction,
    meta: &ContractMetadata,
    fact: &Evidence,
    clause: &str,
) -> Option<Goal<'a>> {
    if raw.is_async
        || raw.is_unsafe
        || raw.is_generic
        || !raw.coroutines.is_empty()
        || !raw.cleanups.is_empty()
        || raw.mir_safety["has_unsafe_block"] != false
        || raw.mir_safety["is_acyclic"] != true
        || raw.mir_safety["has_normal_return"] != true
        || !contracts_schema::is_valid_sha256_hex(raw.mir_safety["mir_sha256"].as_str()?)
        || meta.exits.is_some()
        || meta.ordering.is_some()
        || meta.unsafe_boundary.is_some()
        || meta.progress.is_some()
        || meta.decreases.is_some()
        || !meta.excluded_derives.is_empty()
    {
        return None;
    }
    let names = raw.mir_safety["param_names"].as_array()?;
    let root = names.first()?.as_str()?;
    if names.len() != fact.arity || root.is_empty() || root == "result" {
        return None;
    }
    let input = names.get(1).and_then(Value::as_str);
    let modifies = fact.mutable && meta.modifies == [root];
    let (contract, prefix) = match fact.trace.kind {
        Kind::Record
            if !fact.mutable
                && fact.arity == 1
                && meta.requires.is_empty()
                && meta.modifies.is_empty()
                && clause == "(result==copy_of(arg0))" =>
        {
            (Contract::Copy, fact.record_fields.len())
        }
        Kind::Iterator
            if modifies
                && fact.arity == 1
                && meta.requires.is_empty()
                && clause
                    == format!("((result==old({root}.get(0)))&&({root}==old({root}.tail())))") =>
        {
            (Contract::Next, 0)
        }
        Kind::Slice | Kind::Vector => {
            let [requirement] = meta.requires.as_slice() else {
                return None;
            };
            let pre: String = requirement.split_whitespace().collect();
            let bound = pre
                .strip_prefix(&format!("({root}.len>="))
                .or_else(|| pre.strip_prefix(&format!("({root}.len()>=")))?
                .strip_suffix(')')?
                .parse::<usize>()
                .ok()?;
            // This is a syntax budget. A larger lower bound stays unsupported.
            if !(1..=64).contains(&bound) {
                return None;
            }
            let contract = if fact.arity == 1 && !fact.mutable && meta.modifies.is_empty() {
                Contract::Read((0..bound).find(|i| clause == format!("(result=={root}[{i}])"))?)
            } else if fact.arity == 2 && modifies {
                let x = input?;
                if x.is_empty() || x == "result" || x == root {
                    return None;
                }
                Contract::Replace((0..bound).find(|i| {
                    clause == format!("((result==old({root}[{i}]))&&replaced({root}[{i}],{x}))")
                })?)
            } else {
                return None;
            };
            (contract, bound)
        }
        _ => return None,
    };
    Some(Goal {
        root,
        input,
        contract,
        prefix,
    })
}

fn cells(values: impl DoubleEndedIterator<Item = String>, tail: &str) -> String {
    values
        .rev()
        .fold(tail.into(), |xs, x| format!("(push {x} {xs})"))
}

fn byte(
    value: Source,
    reads: &BTreeMap<usize, (String, u8)>,
    input: Option<u8>,
) -> Option<(String, u8)> {
    match value {
        Source::Constant(n) => Some((n.to_string(), n)),
        Source::Parameter(2) => Some(("incoming".into(), input?)),
        Source::Read(i) => reads.get(&i).cloned(),
        _ => None,
    }
}

fn bindings(name: &str, data: &[u8], record_fields: &[String]) -> BTreeMap<String, ConcreteValue> {
    let mut fields = BTreeMap::new();
    if record_fields.is_empty() {
        fields.insert(
            format!("{name}.len"),
            ConcreteValue::int(data.len() as i128),
        );
    }
    for (i, n) in data.iter().enumerate() {
        let label = match record_fields.get(i) {
            Some(field) => format!("{name}.{field}"),
            None => format!("{name}[{i}]"),
        };
        fields.insert(label, ConcreteValue::int(i128::from(*n)));
    }
    fields
}

// All symbolic variables must be distinguishable from one another and
// from every literal in the observed body, including packed fields.
fn fresh_values(trace: &Trace) -> impl DoubleEndedIterator<Item = u8> {
    let mut used = [false; 256];
    let mut reserve = |source: &Source| {
        if let Source::Constant(value) = source {
            used[usize::from(*value)] = true;
        }
    };
    for event in &trace.events {
        match &event.op {
            Op::Write { value, .. } | Op::Return { value } => reserve(value),
            Op::Pack { fields } => fields.iter().for_each(&mut reserve),
            _ => {}
        }
    }
    (1..=u8::MAX).filter(move |value| !used[usize::from(*value)])
}

struct Replay {
    equation: String,
    witness: Option<ConcreteCounterexample>,
    premises: Vec<ActiveBoundary>,
}

fn lower(
    raw: &RawRustFunction,
    target: &str,
    meta: &ContractMetadata,
    fact: &Evidence,
    goal: &Goal<'_>,
) -> Option<Replay> {
    let trace = &fact.trace;
    let record = trace.kind == Kind::Record;
    let iter = trace.kind == Kind::Iterator;
    let n = goal.prefix;
    if record == fact.record_fields.is_empty()
        || fact.input_type.is_empty()
        || fact.result_type.is_empty()
        || n > 64
        || raw.mir_safety["block_count"].as_u64()? as usize != trace.path.len()
        || trace.path.first() != Some(&0)
        || !trace
            .path
            .iter()
            .all(|&bb| (bb as usize) < trace.path.len())
        || trace
            .path
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            != trace.path.len()
        || trace.events.is_empty()
        || trace.events.len() > 128
    {
        return None;
    }
    let old = if iter {
        "initial".to_string()
    } else {
        cells(
            (0..n).map(|i| format!("(env {i})")),
            if record { "empty" } else { "suffix" },
        )
    };
    // Distinct small values fit every unsigned type. This replay can refute
    // a mutation, but only the symbolic equation can establish the result.
    let mut values = fresh_values(trace);
    let before = (0..if iter { 2 } else { n })
        .map(|_| values.next())
        .collect::<Option<Vec<_>>>()?;
    let input = if goal.input.is_some() {
        Some(values.next_back()?)
    } else {
        None
    };
    let mut after = before.clone();
    let mut state = old.clone();
    let mut reads = BTreeMap::new();
    let mut steps = BTreeMap::new();
    let mut pack = None;
    let mut writes = vec![];
    let mut safe = "true".to_owned();
    let mut result = None;
    let mut returned = vec![];
    let mut bounds_failure = None;
    let mut premises = vec![];
    let mut previous = (0, 0);
    for (id, event) in trace.events.iter().enumerate() {
        let pos = trace.path.iter().position(|&bb| bb == event.block)?;
        let here = (pos, event.statement);
        if here < previous || result.is_some() {
            return None;
        }
        previous = here;
        if let Op::Index {
            implementation,
            trait_method,
            ..
        }
        | Op::Advance {
            implementation,
            trait_method,
        } = &event.op
        {
            if implementation.is_empty()
                || trait_method.is_empty()
                || implementation == trait_method
            {
                return None;
            }
            let boundary_id = format!("rust-sysroot-{implementation}");
            if !premises
                .iter()
                .any(|p: &ActiveBoundary| p.boundary_id == boundary_id)
            {
                premises.push(ActiveBoundary {
                    boundary_id,
                    category: "external".into(),
                    reason: format!("resolved rustc trait item {trait_method} to {implementation}"),
                    assumption_text: if iter {
                        "SliceIter::next returns the first remaining reference and consumes exactly that cell if present."
                    } else {
                        "Vec indexing borrows the specified initialized slot without other effects and returns normally for an in-bounds usize index."
                    }.into(),
                });
            }
        }
        if let Op::Index { index, .. }
        | Op::Check { index }
        | Op::Read { index }
        | Op::Write { index, .. } = &event.op
        {
            if iter {
                return None;
            }
            safe = format!("({safe} && within {state} {index})");
            if *index >= n && bounds_failure.is_none() {
                // The failing guard stops execution before the access.
                bounds_failure = Some((event.block, event.statement, *index, pos, after.clone()));
            }
        }
        match &event.op {
            Op::Index { .. } if trace.kind == Kind::Vector => {}
            Op::Check { .. } if trace.kind == Kind::Slice => {}
            Op::Read { index } => {
                let observed = after.get(*index).copied().unwrap_or_default();
                reads.insert(id, (format!("(read_cell {state} {index})"), observed));
            }
            Op::Write { index, value } if matches!(goal.contract, Contract::Replace(_)) => {
                let (x, actual) = byte(*value, &reads, input)?;
                state = format!("(write_cell {state} {index} {x})");
                if let Some(slot) = after.get_mut(*index) {
                    *slot = actual;
                }
                writes.push(*index);
            }
            Op::Advance { .. } if iter => {
                let token = after.first().copied();
                if token.is_some() {
                    after.remove(0);
                }
                steps.insert(id, (format!("(first_cell {state})"), token));
                state = format!("(remaining {state})");
            }
            Op::Pack { fields } if record && fields.len() == n && pack.is_none() => {
                let values = fields
                    .iter()
                    .map(|&s| byte(s, &reads, input))
                    .collect::<Option<Vec<_>>>()?;
                let packed = cells(values.iter().map(|(v, _)| v.clone()), "empty");
                pack = Some((
                    id,
                    format!("(packed 0 0 {packed})"),
                    values.into_iter().map(|(_, x)| x).collect::<Vec<_>>(),
                ));
            }
            Op::Return { value } if pos + 1 == trace.path.len() => {
                result = Some(match (value, &goal.contract) {
                    (Source::Read(i), Contract::Copy) => {
                        let (slot, expr, data) = pack.take()?;
                        if slot != *i {
                            return None;
                        }
                        returned = data;
                        expr
                    }
                    (Source::Read(i), Contract::Next) => {
                        let (expr, token) = steps.remove(i)?;
                        returned.extend(token);
                        expr
                    }
                    (_, Contract::Replace(_) | Contract::Read(_)) => {
                        let (x, value) = byte(*value, &reads, input)?;
                        returned.push(value);
                        format!("(integer {x})")
                    }
                    _ => return None,
                });
            }
            _ => return None,
        }
        if state.len() + safe.len() > 65536 {
            return None;
        }
    }
    let mut expected_after = before.clone();
    let (expected, expected_return, footprint) = match goal.contract {
        Contract::Copy => (format!("(packed 0 0 {old})"), before.clone(), vec![]),
        Contract::Next => {
            let first = expected_after.remove(0);
            ("(first_cell initial)".into(), vec![first], vec![])
        }
        Contract::Read(i) => (format!("(integer (env {i}))"), vec![before[i]], vec![]),
        Contract::Replace(i) => {
            expected_after[i] = input?;
            (format!("(integer (env {i}))"), vec![before[i]], vec![i])
        }
    };
    let body = match goal.contract {
        Contract::Next => "(remaining initial)".to_string(),
        Contract::Replace(k) => cells(
            (0..n).map(|i| {
                if i == k {
                    "incoming".into()
                } else {
                    format!("(env {i})")
                }
            }),
            "suffix",
        ),
        _ => old,
    };
    let actual_writes = cells(writes.iter().map(ToString::to_string), "empty");
    let expected_writes = cells(footprint.iter().map(ToString::to_string), "empty");
    let expected_observation = if iter {
        "next_spec initial".to_owned()
    } else {
        format!("observed true {expected} {body} {expected_writes}")
    };
    let equation = format!(
        "observed {safe} {} {state} {actual_writes} ≡ {expected_observation}",
        result?
    );
    let mut path = trace.path.as_slice();
    let failure = if let Some((bb, stmt, i, pos, before_failure)) = bounds_failure {
        after = before_failure;
        path = &trace.path[..=pos];
        Some((
            VcKind::Assertion,
            format!("bb{bb}[{stmt}]: index {i} is outside input of length {n}"),
        ))
    } else if after != expected_after || writes != footprint {
        Some((VcKind::ModifiesFrame, format!("expected cells {expected_after:?}, writes {footprint:?}, observed {after:?}, writes {writes:?}")))
    } else if returned != expected_return {
        Some((
            VcKind::Postcondition,
            format!("expected return {expected_return:?}, observed {returned:?}"),
        ))
    } else {
        None
    };
    let witness = failure.map(|(kind, explanation)| {
        let mut bindings_after = bindings(goal.root, &after, &fact.record_fields);
        if kind != VcKind::Assertion {
            if record {
                bindings_after.extend(bindings("result", &returned, &fact.record_fields));
            } else {
                bindings_after.insert(
                    "result".into(),
                    returned
                        .first()
                        .map_or(ConcreteValue::Null, |x| ConcreteValue::int(i128::from(*x))),
                );
            }
        }
        ConcreteCounterexample {
            vc_id: format!("{target}/{}", kind.as_str()),
            vc_kind: kind,
            inputs: goal
                .input
                .zip(input)
                .map(|(name, x)| (name.into(), ConcreteValue::int(i128::from(x))))
                .into_iter()
                .collect(),
            field_inputs: bindings(goal.root, &before, &fact.record_fields),
            intermediate_bindings: bindings_after,
            cfg_path: path.iter().map(|bb| BlockId(*bb)).collect(),
            violated_clause: meta.ensures[0].clone(),
            source_span: Some(raw.source.clone()),
            explanation,
        }
    });
    Some(Replay {
        equation,
        witness,
        premises,
    })
}

pub(super) fn plan(
    raw: &RawRustFunction,
    target: &str,
    meta: &ContractMetadata,
    observation: &Value,
    clause: &str,
) -> Option<structured::Plan> {
    let evidence = Evidence::deserialize(observation).ok()?;
    let goal = goal(raw, meta, &evidence, clause)?;
    let replay = lower(raw, target, meta, &evidence, &goal)?;
    Some(structured::Plan {
        kind: match evidence.trace.kind {
            Kind::Record => structured::Kind::Projection,
            Kind::Slice => structured::Kind::Slice,
            Kind::Vector => structured::Kind::Vector,
            Kind::Iterator => structured::Kind::Iterator,
        },
        observation: observation.clone(),
        equation: replay.equation,
        premises: replay.premises,
        witness: replay.witness,
    })
}
