//! The MIR fragment used in registration. Every call and drop in the normal
//! paths is consumed explicitly. Unsupported statements and operands fail closed.

use super::LOCK_REGISTRY;
use crate::Result;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn items(v: &Value) -> Result<&[Value]> {
    v.as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "missing MIR sequence".into())
}

pub(super) fn index(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or_else(|| "invalid MIR index".into())
}

/// The compiler emits operands and exit routes separately. Joins by block
/// number alone would let a changed call target or drop place go unnoticed.
pub(super) fn validate(
    row: &Value,
    method: &str,
    methods: &BTreeMap<&str, (&str, &Value)>,
) -> Result<()> {
    let blocks = items(&row["cleanup_effects"]["blocks"])?;
    let [exit] = items(&row["boundaries"]["exit_flow"])? else {
        return Err(format!("ambiguous exit projection in {method}"));
    };
    // The lock helper has no destructor. Its exit graph may be omitted.
    let flow = if exit.is_null() && method == LOCK_REGISTRY {
        None
    } else {
        let flow = items(exit)?;
        if flow.len() != blocks.len() {
            return Err(format!("different registration projections in {method}"));
        }
        Some(flow)
    };
    let mut sites = BTreeMap::new();
    for site in items(&row["boundaries"]["calls"])? {
        if site["body"] == 1 && sites.insert(index(&site["block"])?, site).is_some() {
            return Err("duplicate registration call site".into());
        }
    }
    for (pc, b) in blocks.iter().enumerate() {
        let successors = items(&b["successors"])?;
        let cleanup = b["cleanup"].as_bool().ok_or("missing MIR cleanup flag")?;
        if b["block"] != pc
            || successors
                .iter()
                .any(|s| index(s).map_or(true, |i| i >= blocks.len()))
        {
            return Err(format!("invalid registration edges in {method} at {pc}"));
        }
        if let Some(flow) = flow {
            let edge = &flow[pc];
            let kind = if b["kind"] == "unwind" {
                "resume"
            } else {
                b["kind"].as_str().ok_or("missing block kind")?
            };
            if edge["kind"] != kind
                || ["cleanup", "successors", "normal"]
                    .iter()
                    .any(|&k| b[k] != edge[k])
            {
                return Err(format!("changed registration edges in {method} at {pc}"));
            }
            if matches!(kind, "drop" | "call") {
                let next = index(&edge["normal"])?;
                let expected = match &edge["unwind"] {
                    Value::Number(_) if !cleanup => {
                        let target = index(&edge["unwind"])?;
                        if blocks
                            .get(target)
                            .is_none_or(|block| block["cleanup"] != true)
                        {
                            return Err("invalid registration unwind".into());
                        }
                        json!([next, target])
                    }
                    value if (cleanup && value == "abort") || (!cleanup && value == "resume") => {
                        json!([next])
                    }
                    _ => return Err("unaccounted registration unwind".into()),
                };
                if edge["successors"] != expected {
                    return Err("changed registration cleanup continuation".into());
                }
            }
            if kind == "drop"
                && (edge["type"] != b["drop_type"]
                    || b.get("place")
                        .is_some_and(|place| place != &json!([b["local"]]))
                    || edge["place"] != format!("_{}", index(&b["local"])?))
            {
                return Err(format!("wrong registration drop in {method} at {pc}"));
            }
        }
        if b["kind"] == "call" {
            let callee = b["callee"].as_str().ok_or("missing registration callee")?;
            let name = if b["crate"] == "scylla" {
                format!("scylla::{callee}")
            } else {
                callee.to_owned()
            };
            let site = sites.remove(&pc).ok_or("missing registration call")?;
            if site["name"] != name
                || site["target"] != b["def_hash"]
                || site["crate"] != b["crate"]
                || b["def_hash"].as_str().is_none_or(str::is_empty)
            {
                return Err(format!("different registration call in {method} at {pc}"));
            }
            if let Some(&(key, _)) = methods.get(callee) {
                if b["def_hash"] != key {
                    return Err(format!("different registry target at {callee}"));
                }
            }
        }
    }
    if !sites.is_empty() {
        return Err("unmatched registration calls".into());
    }
    // Exit indices are now in range. Reject disconnected extra operations.
    let mut pending = vec![0];
    let mut seen = BTreeSet::new();
    while let Some(pc) = pending.pop() {
        if seen.insert(pc) {
            let b = blocks.get(pc).ok_or("missing registration entry")?;
            for target in items(&b["successors"])? {
                pending.push(index(target)?);
            }
        }
    }
    if seen.len() != blocks.len() {
        return Err("unreachable registration operations".into());
    }
    validate_cleanup(blocks)
}

// A normal edge from a destructor must stay in cleanup and must lead to
// resume. Reject cycles, including a second release of the same lock.
fn validate_cleanup(blocks: &[Value]) -> Result<()> {
    let mut incoming = vec![Vec::new(); blocks.len()];
    let mut pending = vec![0; blocks.len()];
    let mut done = Vec::new();
    for (pc, b) in blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b["cleanup"] == true)
    {
        let successors = items(&b["successors"])?;
        if b.get("statements").is_some_and(|v| v != &json!([])) {
            return Err("changed registration cleanup operands".into());
        }
        match b["kind"].as_str() {
            Some("unwind") if successors.is_empty() => done.push(pc),
            Some("switch" | "drop") if !successors.is_empty() => {
                if b["kind"] == "switch" {
                    switch_targets(b)?;
                }
                pending[pc] = successors.len();
                for target in successors {
                    incoming[index(target)?].push(pc);
                }
            }
            _ => return Err("unexpected operation in registration cleanup".into()),
        }
    }
    while let Some(pc) = done.pop() {
        for &source in &incoming[pc] {
            pending[source] -= 1;
            if pending[source] == 0 {
                done.push(source);
            }
        }
    }
    if pending.iter().any(|&count| count > 0) {
        return Err("nonterminating registration cleanup".into());
    }
    Ok(())
}

fn switch_targets(b: &Value) -> Result<&[Value]> {
    let targets = items(&b["successors"])?;
    let cases = items(&b["cases"])?;
    if cases.len() + 1 != targets.len()
        || b["otherwise"] != targets[cases.len()]
        || cases
            .iter()
            .enumerate()
            .any(|(i, c)| c["value"] != i || c["target"] != targets[i])
    {
        return Err("wrong registration switch targets".into());
    }
    Ok(targets)
}

pub(super) fn cleanup_drop(
    blocks: &[Value],
    flow: &[Value],
    pc: usize,
    local: usize,
    ty: &str,
) -> Result<usize> {
    let block = blocks.get(pc).ok_or("missing registration landing pad")?;
    if block["kind"] != "drop"
        || block["cleanup"] != true
        || block["drop_type"] != ty
        || block["local"] != local
        || flow[pc]["unwind"] != "abort"
    {
        return Err(format!("wrong registration drop {ty}"));
    }
    index(&block["normal"])
}

#[derive(Clone)]
pub(super) struct Path<'a> {
    blocks: &'a [Value],
    pc: usize,
    locals: BTreeMap<usize, Value>,
    pending_write: Option<(Value, Value)>,
    visited: BTreeSet<usize>,
}

impl<'a> Path<'a> {
    pub(super) fn new(graph: &'a Value, arguments: usize) -> Result<Self> {
        if graph["arguments"] != arguments {
            return Err("wrong registration arguments".into());
        }
        let locals = (1..=arguments)
            .zip([json!("self"), json!("input")])
            .collect();
        Ok(Self {
            blocks: items(&graph["blocks"])?,
            pc: 0,
            locals,
            pending_write: None,
            visited: BTreeSet::new(),
        })
    }

    // A place substitutes its base local's current origin and preserves
    // projections. Dereferencing a reborrow recovers the original place.
    fn place(&self, raw: &Value) -> Result<Value> {
        let (base, fields) = items(raw)?.split_first().ok_or("empty MIR place")?;
        let origin = self
            .locals
            .get(&index(base)?)
            .ok_or("use of uninitialized or moved registration local")?;
        let mut path = vec![origin.clone()];
        for field in fields {
            if field == "*" && path.len() == 1 && path[0].get("mut").is_some() {
                path = items(&path[0]["mut"])?.to_vec();
            } else {
                path.push(field.clone());
            }
        }
        Ok(Value::Array(path))
    }

    // Only moves can transfer an owned value. In these bodies the one
    // copied operand is the stopped flag read from the borrowed registry.
    fn read(&mut self, expr: &Value) -> Result<Value> {
        if expr.is_boolean() || expr == "unit" {
            return Ok(expr.clone());
        }
        let fields = expr
            .as_object()
            .ok_or("unsupported registration operand")?
            .len();
        if fields == 1 {
            for key in ["ref", "mut"] {
                if let Some(place) = expr.get(key) {
                    return Ok(json!({(key): self.place(place)?}));
                }
            }
            if let Some(source) = expr.get("move") {
                let place = items(source)?;
                let base = index(place.first().ok_or("empty MIR move")?)?;
                let value = self
                    .locals
                    .remove(&base)
                    .ok_or("moved uninitialized registration local")?;
                if place.len() == 1 {
                    return Ok(value);
                }
                if source == &json!([base, "Some", 0]) && value == "next" {
                    return Ok(json!(["next", "Some", 0]));
                }
                return Err("unexpected projected move".into());
            }
            if let Some(source) = expr.get("copy") {
                let place = self.place(source)?;
                if place == json!(["registry", "*", ".stopped"]) {
                    return Ok(place);
                }
                return Err("guard was not moved or invalid registration copy".into());
            }
            if expr.get("function").is_some() {
                return Ok(expr.clone());
            }
        }
        if fields == 2 && expr.get("closure").is_some() && expr["captures"] == json!([]) {
            return Ok(expr.clone());
        }
        if fields == 2 && expr.get("tag").is_some() {
            return Ok(json!({"tag":self.place(&expr["tag"])?, "variants":expr["variants"]}));
        }
        let key = if fields == 2 && expr.get("operation").is_some() {
            "args"
        } else if fields == 3 && expr.get("type").is_some() && expr.get("variant").is_some() {
            "fields"
        } else {
            return Err("unsupported registration expression".into());
        };
        let mut result = expr.clone();
        result[key] = self.arguments(&expr[key])?;
        Ok(result)
    }

    fn arguments(&mut self, operands: &Value) -> Result<Value> {
        let values: Result<Vec<_>> = items(operands)?.iter().map(|v| self.read(v)).collect();
        Ok(Value::Array(values?))
    }

    pub(super) fn expect_write(&mut self, place: Value, value: Value) {
        self.pending_write = Some((place, value));
    }

    // A landing pad drops the original destination local of each creating
    // call. Its value must still be there at every possible unwinding call.
    pub(super) fn holds(&self, bindings: &[(usize, &str)]) -> Result<()> {
        for &(pc, symbol) in bindings {
            let local = index(&self.blocks[pc]["dest"])?;
            if self.locals.get(&local).is_none_or(|v| v != symbol) {
                return Err(format!(
                    "registration {symbol} is no longer in its cleanup local"
                ));
            }
        }
        Ok(())
    }

    fn enter(&mut self, kind: &str) -> Result<&'a Value> {
        let pc = self.pc;
        let b = self
            .blocks
            .get(pc)
            .ok_or("missing normal registration block")?;
        if b["cleanup"] != false
            || b["kind"] != kind
            || b["block"] != pc
            || !self.visited.insert(pc)
        {
            return Err(format!("expected normal {kind} at block {pc}"));
        }
        for stmt in items(&b["statements"])? {
            if let Some(clear) = stmt.get("clear") {
                if stmt != &json!({"clear":clear}) {
                    return Err("ambiguous registration assignment".into());
                }
                self.locals.remove(&index(clear)?);
            } else {
                if stmt.as_object().is_none_or(|obj| obj.len() != 2) {
                    return Err("unsupported registration statement".into());
                }
                let value = self.read(&stmt["value"])?;
                if let [local] = items(&stmt["dest"])? {
                    self.locals.insert(index(local)?, value);
                } else if self.pending_write.take() != Some((self.place(&stmt["dest"])?, value)) {
                    return Err("unexpected registration write".into());
                }
            }
        }
        if self.pending_write.is_some() {
            return Err("spawn still enabled".into());
        }
        Ok(b)
    }

    pub(super) fn call(
        &mut self,
        krate: &str,
        callee: &str,
        expected: Value,
        result: &str,
    ) -> Result<usize> {
        let pc = self.pc;
        let b = self.enter("call")?;
        if b["crate"] != krate
            || b["callee"] != callee
            || self.arguments(&b["args"])? != expected
            || b["successors"][0] != b["normal"]
        {
            return Err(format!("wrong call or operands for {callee} at block {pc}"));
        }
        self.pc = index(&b["normal"])?;
        self.locals.insert(index(&b["dest"])?, json!(result));
        Ok(pc)
    }

    pub(super) fn release(&mut self, origin: impl Into<Value>, ty: &str) -> Result<usize> {
        let pc = self.pc;
        let b = self.enter("drop")?;
        let local = index(&b["local"])?;
        if b["place"] != json!([local])
            || b["drop_type"] != ty
            || self.locals.remove(&local) != Some(origin.into())
        {
            return Err(format!("wrong registration drop {ty}"));
        }
        self.pc = index(&b["normal"])?;
        Ok(pc)
    }

    pub(super) fn jump(&mut self) -> Result<()> {
        let b = self.enter("goto")?;
        let [next] = items(&b["successors"])? else {
            return Err("invalid registration jump".into());
        };
        self.pc = index(next)?;
        Ok(())
    }

    fn split(mut self, expected: Value, boolean: bool) -> Result<(Self, Self)> {
        let b = self.enter("switch")?;
        let targets = switch_targets(b)?;
        if b["boolean"] != boolean
            || self.read(&b["discr"])? != expected
            || targets.len() != if boolean { 2 } else { 3 }
        {
            return Err("different registration branch".into());
        }
        if !boolean {
            let impossible = self
                .blocks
                .get(index(&b["otherwise"])?)
                .ok_or("missing Option fallback")?;
            if impossible["kind"] != "unreachable"
                || impossible["cleanup"] != false
                || impossible["statements"] != json!([])
            {
                return Err("reachable invalid Option tag".into());
            }
        }
        let mut first = self.clone();
        first.pc = index(&targets[0])?;
        self.pc = index(&targets[1])?;
        Ok((first, self))
    }

    pub(super) fn test(self, expected: Value) -> Result<(Self, Self)> {
        self.split(expected, true)
    }

    pub(super) fn option(self, source: &str) -> Result<(Self, Self)> {
        self.split(
            json!({"tag":[source],"variants":[{"name":"None","tag":0},{"name":"Some","tag":1}]}),
            false,
        )
    }

    pub(super) fn restart(&self, header: &Self, live: &[&str]) -> Result<()> {
        if self.pc != header.pc
            || live.iter().any(|&origin| {
                !header
                    .locals
                    .iter()
                    .any(|(k, v)| v == origin && self.locals.get(k) == Some(v))
            })
        {
            return Err("wrong abort loop".into());
        }
        Ok(())
    }

    pub(super) fn finish(mut self, expected: Value) -> Result<()> {
        let b = self.enter("return")?;
        if b["successors"] != json!([]) || self.locals.get(&0) != Some(&expected) {
            return Err(format!("wrong registration return at block {}", self.pc));
        }
        Ok(())
    }
}
