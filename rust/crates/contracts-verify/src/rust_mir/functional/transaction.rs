//! Partition arbitrary input slices by the exact boundaries in the annotation
//! and in the MIR switches. Generate one quantified equality, with an open
//! suffix on the last case. A concrete execution can only *refute* it.
use super::*;
pub(super) mod rollback;
use crate::vc::{ConcreteCounterexample, ConcreteValue, VcKind};
use contracts_ir::BlockId;
use serde::Deserialize;
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    width: usize,
    tree: Tree,
}

#[derive(Deserialize)]
#[serde(tag = "edge", rename_all = "lowercase", deny_unknown_fields)]
enum Tree {
    Branch {
        block: u32,
        at_least: usize,
        yes: Box<Tree>,
        no: Box<Tree>,
    },
    Exit {
        path: Vec<u32>,
        required: usize,
        writes: Vec<Write>,
        ok: bool,
        payload: Byte,
    },
}

#[derive(Deserialize, Debug)]
#[serde(deny_unknown_fields)]
struct Write {
    block: u32,
    statement: usize,
    effect: Effect,
}

#[derive(Deserialize, Debug)]
#[serde(rename_all = "lowercase", deny_unknown_fields)]
enum Effect {
    Consume(usize),
    Store { index: usize, value: Byte },
    Replace(Vec<Byte>),
}

#[derive(Deserialize, Debug, Copy, Clone, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Byte {
    Input(usize),
    Initial(usize),
    Constant(u8),
}

#[derive(Debug, PartialEq, Eq)]
struct Exit {
    ok: bool,
    payload: Byte,
    consumed: usize,
    output: Vec<Byte>,
}

struct Case {
    clause: String,
    expected: Exit,
}

// The macro parenthesizes every binary expression. Split only at its root,
// so nesting another condition cannot suppress an obligation.
fn split<'a>(expr: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let body = expr.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 0usize;
    for (i, ch) in body.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.checked_sub(1)?,
            _ if depth == 0 && body[i..].starts_with(op) => {
                return Some((&body[..i], &body[i + op.len()..]));
            }
            _ => {}
        }
    }
    None
}

fn byte(expr: &str, input: &str, output: Option<&str>, n: usize, width: usize) -> Option<Byte> {
    if let Ok(x) = expr.parse::<u8>() {
        return (expr == x.to_string()).then_some(Byte::Constant(x));
    }
    if let Some(i) = (0..n).find(|i| expr == format!("old({input}[{i}])")) {
        return Some(Byte::Input(i));
    }
    let out = output?;
    (0..width)
        .find(|i| expr == format!("old({out}[{i}])"))
        .map(Byte::Initial)
}

fn post(mut expr: &str, input: &str, output: Option<&str>, n: usize, width: usize) -> Option<Exit> {
    let mut result = None;
    let mut consumed = None;
    let mut cells = vec![None; width];
    let parse = |s| byte(s, input, output, n, width);
    loop {
        let pair = split(expr, "&&");
        let (lhs, rhs) = split(pair.map_or(expr, |(_, rhs)| rhs), "==")?;
        if lhs == "result" && result.is_none() {
            let (ok, payload) = if let Some(body) = rhs.strip_prefix("ok(") {
                (true, body)
            } else {
                (false, rhs.strip_prefix("err(")?)
            };
            result = Some((ok, parse(payload.strip_suffix(')')?)?));
        } else if lhs == input && consumed.is_none() {
            consumed =
                Some((0..=n).find(|k| rhs == format!("old({input}{})", ".tail()".repeat(*k)))?);
        } else {
            let out = output?;
            if lhs == out && rhs == format!("old({out})") && cells.iter().all(Option::is_none) {
                cells = (0..width).map(|i| Some(Byte::Initial(i))).collect();
            } else {
                let i = (0..width).find(|i| lhs == format!("{out}[{i}]"))?;
                if cells[i].replace(parse(rhs)?).is_some() {
                    return None;
                }
            }
        }
        let Some((rest, _)) = pair else { break };
        expr = rest;
    }
    let (ok, payload) = result?;
    Some(Exit {
        ok,
        payload,
        consumed: consumed?,
        output: cells.into_iter().collect::<Option<_>>()?,
    })
}

fn cases(mut clause: &str, input: &str, output: Option<&str>, width: usize) -> Option<Vec<Case>> {
    let mut clauses = Vec::new();
    while let Some((rest, part)) = split(clause, "&&") {
        if clauses.len() >= 16 {
            return None;
        }
        clauses.push(part);
        clause = rest;
    }
    let bound = clauses.len();
    clauses.push(clause);
    if bound > 16 || width > 16 || output.is_some() != (width > 0) {
        return None;
    }
    let mut cases: BTreeMap<usize, Case> = BTreeMap::new();
    for part in clauses {
        let inner = part.strip_prefix('(')?.strip_suffix(')')?;
        let (guard, expr) = split(inner, "==>").or_else(|| split(part, "==>"))?;
        let clause = part.to_owned();
        let n = (0..=bound).find(|&n| {
            let op = if n == bound { ">=" } else { "==" };
            guard == format!("(old({input}.len()){op}{n})")
        })?;
        let expected = post(expr, input, output, n, width)?;
        if cases.insert(n, Case { clause, expected }).is_some() {
            return None;
        }
    }
    Some(cases.into_values().collect())
}

fn cells(values: impl DoubleEndedIterator<Item = String>, tail: &str) -> String {
    values
        .rev()
        .fold(tail.into(), |rest, val| format!("(push {val} {rest})"))
}

impl Byte {
    fn term(self) -> String {
        match self {
            Self::Constant(x) => x.to_string(),
            Self::Initial(i) => format!("(env {i})"),
            Self::Input(i) => format!("(read_cell input {i})"),
        }
    }

    fn checked(self, required: usize, width: usize) -> Option<Self> {
        match self {
            Self::Input(i) if i >= required => None,
            Self::Initial(i) if i >= width => None,
            _ => Some(self),
        }
    }
}

impl Exit {
    fn term(&self, required: usize, output: String) -> String {
        let safe = match required {
            0 => "true".into(),
            n => format!("(within input {})", n - 1),
        };
        let rest = (0..self.consumed).fold("input".to_owned(), |s, _| format!("(remaining {s})"));
        format!(
            "(ended {safe} {} {} {} {rest} {output})",
            self.ok,
            self.payload.term(),
            self.consumed
        )
    }
}

struct Leaf<'a> {
    path: &'a [u32],
    writes: &'a [Write],
    actual: Exit,
    required: usize,
}

impl Tree {
    // Reconstruct the write sequence into a whole-array expression for the
    // kernels and a separate vector used only for concrete counterexamples.
    fn lower<'a>(
        &'a self,
        width: usize,
        guards: &mut Vec<u32>,
        depth: &mut usize,
        leaves: &mut Vec<Leaf<'a>>,
    ) -> Option<String> {
        let Self::Exit {
            path,
            required,
            writes,
            ok,
            payload,
        } = self
        else {
            let Self::Branch {
                block,
                at_least,
                yes,
                no,
            } = self
            else {
                return None;
            };
            if !(1..=16).contains(at_least) || guards.len() >= 16 {
                return None;
            }
            *depth = (*depth).max(*at_least);
            guards.push(*block);
            let success = yes.lower(width, guards, depth, leaves)?;
            let failure = no.lower(width, guards, depth, leaves)?;
            guards.pop();
            return Some(format!(
                "(cond (within input {}) {success} {failure})",
                at_least - 1
            ));
        };
        let mut blocks = path.iter();
        if *required > 16
            || path.first() != Some(&0)
            || path.len() > 256
            || writes.len() > 64
            || path.iter().enumerate().any(|(i, b)| path[..i].contains(b))
            || guards.iter().any(|b| !blocks.any(|v| v == b))
        {
            return None;
        }
        let mut actual = Exit {
            ok: *ok,
            payload: payload.checked(*required, width)?,
            consumed: 0,
            output: (0..width).map(Byte::Initial).collect(),
        };
        let mut output = cells(actual.output.iter().map(|b| b.term()), "empty");
        let mut previous = None;
        for w in writes {
            let site = (path.iter().position(|&b| b == w.block)?, w.statement);
            if previous.replace(site).is_some_and(|p| p >= site) {
                return None;
            }
            match &w.effect {
                Effect::Consume(n) if *n <= *required => actual.consumed = *n,
                Effect::Store { index, value } => {
                    *actual.output.get_mut(*index)? = value.checked(*required, width)?;
                    output = format!("(write_cell {output} {index} {})", value.term());
                }
                Effect::Replace(xs) if xs.len() == width => {
                    for x in xs {
                        x.checked(*required, width)?;
                    }
                    actual.output.clone_from(xs);
                    output = cells(xs.iter().map(|x| x.term()), "empty");
                }
                _ => return None,
            }
        }
        let term = actual.term(*required, output);
        leaves.push(Leaf {
            path,
            writes,
            actual,
            required: *required,
        });
        Some(term)
    }

    fn leaf_index(&self, length: usize) -> usize {
        match self {
            Self::Exit { .. } => 0,
            Self::Branch {
                at_least, yes, no, ..
            } if length < *at_least => yes.count() + no.leaf_index(length),
            Self::Branch { yes, .. } => yes.leaf_index(length),
        }
    }

    fn count(&self) -> usize {
        match self {
            Self::Exit { .. } => 1,
            Self::Branch { yes, no, .. } => yes.count() + no.count(),
        }
    }
}

fn bindings(name: &str, bytes: &[u8]) -> BTreeMap<String, ConcreteValue> {
    let mut fields = BTreeMap::from([(
        format!("{name}.len"),
        ConcreteValue::int(bytes.len() as i128),
    )]);
    for (i, x) in bytes.iter().enumerate() {
        fields.insert(format!("{name}[{i}]"), ConcreteValue::int(i128::from(*x)));
    }
    fields
}

// Pick a distinguishing valuation after comparing symbolic sources. No
// concrete input is used to build the equality checked by the kernels.
fn refute(
    raw: &RawRustFunction,
    target: &str,
    case: &Case,
    leaf: &Leaf<'_>,
    n: usize,
) -> Option<ConcreteCounterexample> {
    let names = raw.mir_safety["param_names"].as_array()?;
    let input = names.first()?.as_str()?;
    let out = names.get(1).and_then(Value::as_str);
    let actual = &leaf.actual;
    let expected = &case.expected;
    let mut used = [false; 256];
    for exit in [actual, expected] {
        for x in exit.output.iter().chain([&exit.payload]) {
            if let Byte::Constant(c) = x {
                used[usize::from(*c)] = true;
            }
        }
    }
    let mut values = (1..=u8::MAX).filter(|&x| !used[usize::from(x)]);
    let bytes: Vec<_> = values.by_ref().take(n).collect();
    let before: Vec<_> = values.take(actual.output.len()).collect();
    let value = |x: &Byte| match x {
        Byte::Constant(x) => *x,
        Byte::Initial(i) => before[*i],
        Byte::Input(i) => bytes[*i],
    };
    let describe = |e: &Exit| {
        format!(
            "{}({}), consumed {}, output {:?}",
            if e.ok { "Ok" } else { "Err" },
            value(&e.payload),
            e.consumed,
            e.output.iter().map(value).collect::<Vec<_>>()
        )
    };
    let mut fields = bindings(input, &bytes);
    let mut after = bindings(input, &bytes[actual.consumed..]);
    if let Some(out) = out {
        fields.extend(bindings(out, &before));
        after.extend(bindings(
            out,
            &actual.output.iter().map(value).collect::<Vec<_>>(),
        ));
    }
    after.insert(
        "result.is_ok".into(),
        ConcreteValue::Bool { value: actual.ok },
    );
    after.insert(
        "result.payload".into(),
        ConcreteValue::int(i128::from(value(&actual.payload))),
    );
    let kind = if (actual.ok, actual.payload) != (expected.ok, expected.payload) {
        VcKind::Postcondition
    } else {
        VcKind::ModifiesFrame
    };
    Some(ConcreteCounterexample {
        vc_id: format!("{target}/{}/length-{n}", kind.as_str()),
        vc_kind: kind,
        inputs: BTreeMap::new(),
        field_inputs: fields,
        intermediate_bindings: after,
        cfg_path: leaf.path.iter().map(|b| BlockId(*b)).collect(),
        violated_clause: case.clause.clone(),
        source_span: Some(raw.source.clone()),
        explanation: format!(
            "input length {n}, expected {}, observed {}, MIR writes {:?}",
            describe(expected),
            describe(actual),
            leaf.writes
        ),
    })
}

// Supply *all* compiler paths to the separate termination proof, including
// both length edges even when one is infeasible under an earlier test. Only
// compiler-resolved constants (fixed indices and known Result tags) choose a
// successor without branching. This uses neither the contract nor a verdict.
pub(in crate::rust_mir) fn return_paths(raw: &RawRustFunction) -> Option<Vec<Vec<u32>>> {
    let fact = Evidence::deserialize(&raw.mir_safety["functional_facts"]["transaction"]).ok()?;
    if fact.width > 16 {
        return None;
    }
    let mut leaves = Vec::new();
    let mut depth = 0;
    fact.tree
        .lower(fact.width, &mut Vec::new(), &mut depth, &mut leaves)?;
    for n in 0..=depth {
        if leaves.get(fact.tree.leaf_index(n))?.required > n {
            return None;
        }
    }
    Some(leaves.into_iter().map(|leaf| leaf.path.to_vec()).collect())
}

pub(super) fn plan(
    raw: &RawRustFunction,
    target: &str,
    meta: &ContractMetadata,
    observation: &Value,
    clause: &str,
) -> Option<structured::Plan> {
    if observation.is_null()
        || raw.is_generic
        || !super::super::source::primitive_leaf(raw)
        || !raw.mir_safety["non_exhaustive_unreachables"]
            .as_array()?
            .is_empty()
        || !meta.requires.is_empty()
        || meta.exits.is_some()
        || meta.ordering.is_some()
        || meta.unsafe_boundary.is_some()
        || meta.progress.is_some()
        || meta.decreases.is_some()
        || !meta.excluded_derives.is_empty()
    {
        return None;
    }
    let fact = Evidence::deserialize(observation).ok()?;
    let names = raw.mir_safety["param_names"]
        .as_array()?
        .iter()
        .map(Value::as_str)
        .collect::<Option<Vec<_>>>()?;
    let input = *names.first()?;
    let out = names.get(1).copied();
    if names.len() > 2
        || names.iter().any(|s| s.is_empty() || *s == "result")
        || out == Some(input)
        || meta.modifies != names
    {
        return None;
    }
    let cases = cases(clause, input, out, fact.width)?;
    let bound = cases.len() - 1;
    let mut depth = bound;
    let mut leaves = Vec::new();
    let actual = fact
        .tree
        .lower(fact.width, &mut Vec::new(), &mut depth, &mut leaves)?;
    let mut witness = None;
    for n in 0..=depth {
        let leaf = leaves.get(fact.tree.leaf_index(n))?;
        if leaf.required > n {
            return None;
        }
        let case = &cases[n.min(bound)];
        if witness.is_none() && case.expected != leaf.actual {
            witness = Some(refute(raw, target, case, leaf, n)?);
        }
    }
    let mut expected = String::new();
    for (n, case) in cases.iter().enumerate().rev() {
        let e = &case.expected;
        let term = e.term(0, cells(e.output.iter().map(|b| b.term()), "empty"));
        expected = if n == bound {
            term
        } else {
            format!("(cond (within input {n}) {expected} {term})")
        };
    }
    Some(structured::Plan {
        kind: structured::Kind::Transaction {
            depth,
            returns_sha256: super::super::progress::termination::project(raw, None).and_then(|p| {
                p.files
                    .get("src/Lib.antt")
                    .map(|s| contracts_schema::sha256_bytes(s.as_bytes()))
            }),
        },
        observation: observation.clone(),
        equation: format!("{actual} ≡ {expected}"),
        witness,
        premises: Vec::new(),
    })
}

fn exit_prelude(imports: &str) -> String {
    format!("pub mod Structured\n\
         {imports}from Prim.Native.Nat use ℕ\n\
         from std.Bool use Bool, cond, true, false\n\
         from std.Path use refl, ◌≡◌\n\
         from obligations.Structured use Cells, empty, push, within, read_cell, write_cell, remaining\n\n\
         pub data Exit : Type 0 where\n  ended : Bool → Bool → ℕ → ℕ → Cells → Cells → Exit\n\n")
}

pub(super) fn source(name: &str, equation: &str, depth: usize) -> String {
    let prelude = exit_prelude("");
    let mut source =
        format!("{prelude}pub {name} : (input : Cells) → (env : ℕ → ℕ) → {equation}\n");
    for n in 0..=depth {
        let pattern = cells(
            (0..n).map(|i| format!("x{i}")),
            if n == depth { "rest" } else { "empty" },
        );
        source.push_str(&format!("{name} {pattern} env = refl\n"));
    }
    source
}
