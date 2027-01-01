//! Independent symbolic executions of typed HIR and two concrete MIRs.
//! No execution, result or branch decision from one endpoint is used
//! to construct another. Compare their observable trees for all inputs.
use contracts_antt::AnTTProjectInput;
use contracts_schema::canonical_json_sha256;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

// A destructor is an interaction, not a presumed successful call. Keeping
// both continuations makes equality independent of the destructor choice.
// A store is never erased, even if another store overwrites the same cell.
const PRELUDE: &str = r#"from Prim.Native.Nat use ℕ, bit_and, bit_or, bit_xor
from native.Bool use eqb, ltb, leb
from std.Bool use cond
from std.Path use ◌≡◌, refl

pub data Observation : Type 0 where
  returned : ℕ → ℕ → Observation
  resumed aborted : ℕ → Observation
  wrote : ℕ → Observation → Observation
  dropped : ℕ → Observation → Observation → Observation
"#;

fn index(v: &Value) -> Option<usize> {
    v.as_u64()?.try_into().ok()
}

fn storage_marker(stmt: &Value) -> Option<(&Value, bool)> {
    stmt.get("storage_live")
        .map(|slot| (slot, true))
        .or_else(|| stmt.get("storage_dead").map(|slot| (slot, false)))
}

// As in rustc's always_storage_live_locals, even a marker on a different
// branch prevents a temporary from being implicitly live at entry.
fn initial_storage(g: &Value) -> Option<Vec<bool>> {
    let mut live = vec![true; g["types"].as_array()?.len()];
    let args = index(&g["arguments"])?;
    for block in g["blocks"].as_array()? {
        for stmt in block["statements"].as_array()? {
            if let Some((n, _)) = storage_marker(stmt) {
                let slot = index(n)?;
                if slot <= args || stmt.as_object()?.len() != 1 {
                    return None;
                }
                *live.get_mut(slot)? = false;
            }
        }
    }
    Some(live)
}

fn binary(op: &str, ty: &str, a: String, b: String) -> Option<String> {
    if a.len() + b.len() > 4096 {
        return None;
    }
    let unsigned = matches!(ty, "u8" | "u16" | "u32" | "u64" | "u128" | "usize");
    Some(match op {
        "|" | "BitOr" => format!("(bit_or {a} {b})"),
        "&" | "BitAnd" => format!("(bit_and {a} {b})"),
        "^" | "BitXor" => format!("(bit_xor {a} {b})"),
        "==" | "Eq" => format!("(cond (eqb {a} {b}) 1 0)"),
        "!=" | "Ne" => format!("(cond (eqb {a} {b}) 0 1)"),
        "<" | "Lt" if unsigned => format!("(cond (ltb {a} {b}) 1 0)"),
        ">" | "Gt" if unsigned => format!("(cond (ltb {b} {a}) 1 0)"),
        "<=" | "Le" if unsigned => format!("(cond (leb {a} {b}) 1 0)"),
        ">=" | "Ge" if unsigned => format!("(cond (leb {b} {a}) 1 0)"),
        _ => return None,
    })
}

#[derive(Clone, Default)]
struct State {
    values: BTreeMap<usize, String>,
    live: Vec<bool>,
    reached: BTreeSet<usize>,
    cell: Option<usize>,
    memory: String,
    owner: Option<usize>,
}

impl State {
    fn init(endpoint: &Value, hir: bool) -> Option<Self> {
        let mut state = Self {
            memory: "0".into(),
            ..Self::default()
        };
        if !hir {
            state.live = initial_storage(endpoint)?;
        }
        let signature = endpoint["signature"].as_array()?;
        let mut bound = BTreeSet::new();
        for (arg, parameter) in signature.iter().enumerate().skip(1) {
            let slot = if hir {
                let binding = &endpoint["parameters"][arg - 1];
                if binding["type"] != parameter["type"] {
                    return None;
                }
                index(&binding["binding"]["local"])?
            } else {
                arg
            };
            if !bound.insert(slot) {
                return None;
            }
            let value = format!("(env {arg})");
            match parameter["role"].as_str()? {
                "scalar" => {
                    state.values.insert(slot, value);
                }
                "cell" if state.cell.is_none() => {
                    state.cell = Some(slot);
                    state.memory = value;
                }
                "owner" if state.owner.is_none() => state.owner = Some(arg),
                _ => return None,
            }
        }
        Some(state)
    }

    fn end(&self, result: &str) -> String {
        format!("(returned {result} {})", self.memory)
    }

    fn unwind(&self, unwinds: bool) -> String {
        let action = if unwinds { "resumed" } else { "aborted" };
        format!("({action} {})", self.memory)
    }

    fn source_exit(&self, result: &str, unwinds: bool) -> String {
        let ret = self.end(result);
        match self.owner {
            Some(arg) => format!("(dropped {arg} {ret} {})", self.unwind(unwinds)),
            None => ret,
        }
    }

    fn expr(&self, e: &Value) -> Option<String> {
        if let Some(n) = e.get("local") {
            self.values.get(&index(n)?).cloned()
        } else if let Some(p) = e.get("deref") {
            (self.cell == Some(index(&p["local"])?)).then(|| self.memory.clone())
        } else if let Some(n) = e.get("literal") {
            Some(
                n.as_bool()
                    .map(u64::from)
                    .or_else(|| n.as_u64())?
                    .to_string(),
            )
        } else if let Some(tmp) = e.get("temporary") {
            self.expr(tmp)
        } else {
            binary(
                e["binary"].as_str()?,
                e["left"]["type"].as_str()?,
                self.expr(&e["left"])?,
                self.expr(&e["right"])?,
            )
        }
    }

    // A continuation contains the remaining statements and block tail.
    // Explicit return discards the entire stack, triggering lexical cleanup.
    fn hir(mut self, mut todo: Vec<&Value>, unwinds: bool, budget: &mut usize) -> Option<String> {
        let mut stores = Vec::new();
        let tail = loop {
            let node = todo.pop()?;
            *budget = budget.checked_sub(1)?;
            if let Some(statements) = node.get("statements") {
                if !node["tail"].is_null() {
                    todo.push(&node["tail"]);
                }
                todo.extend(statements.as_array()?.iter().rev());
            } else if let Some(binding) = node.get("let") {
                let val = self.expr(&node["init"])?;
                self.values.insert(index(&binding["local"])?, val);
            } else if let Some(place) = node.get("assign") {
                if self.cell != Some(index(&place["deref"]["local"])?) {
                    return None;
                }
                self.memory = self.expr(&node["value"])?;
                stores.push(self.memory.clone());
            } else if let Some(result) = node.get("return") {
                break self.source_exit(&self.expr(result)?, unwinds);
            } else if let Some(condition) = node.get("if") {
                let flag = self.expr(condition)?;
                let mut yes = todo.clone();
                yes.push(&node["then"]);
                if !node["else"].is_null() {
                    todo.push(&node["else"]);
                }
                let t = self.clone().hir(yes, unwinds, budget)?;
                let f = self.hir(todo, unwinds, budget)?;
                break format!("(cond (eqb {flag} 0) {f} {t})");
            } else if todo.is_empty() {
                break self.source_exit(&self.expr(node)?, unwinds);
            } else {
                return None;
            }
        };
        Some(with_writes(stores, tail))
    }

    fn live_slot(&self, local: &Value) -> Option<usize> {
        let slot = index(local)?;
        self.live.get(slot)?.then_some(slot)
    }

    fn live_local(&self, place: &Value) -> Option<usize> {
        let [local] = place.as_array()?.as_slice() else {
            return None;
        };
        self.live_slot(local)
    }

    fn is_cell(&self, place: &Value) -> Option<bool> {
        let [local, deref] = place.as_array()?.as_slice() else {
            return Some(false);
        };
        Some(self.cell == Some(self.live_slot(local)?) && deref == "*")
    }

    fn operand(&mut self, op: &Value) -> Option<String> {
        if let Some(b) = op.as_bool() {
            return Some(u8::from(b).to_string());
        }
        if let Some(p) = op.get("copy").or_else(|| op.get("move")) {
            if self.is_cell(p)? {
                return Some(self.memory.clone());
            }
            let slot = self.live_local(p)?;
            if op.get("move").is_some() {
                return self.values.remove(&slot);
            }
            return self.values.get(&slot).cloned();
        }
        if let Some(n) = op.get("bits") {
            return Some(n.as_u64()?.to_string());
        }
        let obj = op.as_object()?;
        let (ty, n) = obj.iter().next()?;
        if obj.len() != 1 || !matches!(ty.as_str(), "u8" | "u32" | "u64" | "usize") {
            return None;
        }
        Some(n.as_u64()?.to_string())
    }

    fn assign(&mut self, statement: &Value, stores: &mut Vec<String>) -> Option<()> {
        let p = &statement["dest"];
        let expr = &statement["value"];
        let value = if let Some(operation) = expr.get("operation") {
            let [a, b] = expr["args"].as_array()?.as_slice() else {
                return None;
            };
            binary(
                operation.as_str()?,
                expr["type"].as_str()?,
                self.operand(a)?,
                self.operand(b)?,
            )?
        } else {
            self.operand(expr)?
        };
        if self.is_cell(p)? {
            stores.push(value.clone());
            self.memory = value;
        } else {
            let slot = self.live_local(p)?;
            if self.cell == Some(slot) || self.owner == Some(slot) {
                return None;
            }
            self.values.insert(slot, value);
        }
        Some(())
    }

    fn mir(mut self, g: &Value, bb: usize, cleanup: bool, budget: &mut usize) -> Option<String> {
        *budget = budget.checked_sub(1)?;
        let block = &g["blocks"][bb];
        if !self.reached.insert(bb) || index(&block["block"])? != bb || block["cleanup"] != cleanup
        {
            return None;
        }
        let mut stores = Vec::new();
        for stmt in block["statements"].as_array()? {
            *budget = budget.checked_sub(1)?;
            if let Some((n, live)) = storage_marker(stmt) {
                // Reallocating a live slot discards its previous contents.
                // A second StorageDead on the same slot is a no-op.
                let slot = index(n)?;
                *self.live.get_mut(slot)? = live;
                self.values.remove(&slot);
            } else if stmt["value"] == "unit" && g["types"][self.live_local(&stmt["dest"])?] == "()"
            {
                continue;
            } else {
                self.assign(stmt, &mut stores)?;
            }
        }
        let successors = block["successors"].as_array()?;
        let tail = match block["kind"].as_str()? {
            "return" if !cleanup && successors.is_empty() && self.owner.is_none() => {
                self.end(self.values.get(&0)?)
            }
            "unwind" if cleanup && successors.is_empty() => self.unwind(true),
            "goto" if successors.len() == 1 => {
                self.mir(g, index(&successors[0])?, cleanup, budget)?
            }
            "switch" if block["boolean"] == true => {
                let [case] = block["cases"].as_array()?.as_slice() else {
                    return None;
                };
                if case["value"] != 0
                    || successors.len() != 2
                    || successors[0] != case["target"]
                    || successors[1] != block["otherwise"]
                {
                    return None;
                }
                let flag = self.operand(&block["discr"])?;
                let t = self
                    .clone()
                    .mir(g, index(&block["otherwise"])?, cleanup, budget)?;
                let f = self.mir(g, index(&case["target"])?, cleanup, budget)?;
                format!("(cond (eqb {flag} 0) {f} {t})")
            }
            "drop" if !cleanup => {
                let arg = self.owner.take()?;
                if self.live_local(&block["place"])? != arg
                    || block["drop_type"] != g["types"][arg]
                    || successors.first()? != &block["normal"]
                {
                    return None;
                }
                let panic = &block["on_panic"];
                let unwinds = g["unwinds"].as_bool()?;
                let failure = match panic.as_str() {
                    Some("resume") if unwinds && successors.len() == 1 => self.unwind(true),
                    Some("unreachable") if !unwinds && successors.len() == 1 => self.unwind(false),
                    None if unwinds && successors.len() == 2 && successors[1] == *panic => {
                        self.clone().mir(g, index(panic)?, true, budget)?
                    }
                    _ => return None,
                };
                let ret = self.mir(g, index(&block["normal"])?, false, budget)?;
                format!("(dropped {arg} {ret} {failure})")
            }
            _ => return None,
        };
        Some(with_writes(stores, tail))
    }
}

fn with_writes(stores: Vec<String>, tail: String) -> String {
    stores
        .into_iter()
        .rev()
        .fold(tail, |next, value| format!("(wrote {value} {next})"))
}

/// Generate three independent equalities bound to a fresh compiler inventory.
/// Absence of a translation is *not* a proof of elimination.
pub fn project(build: &str, row: &Value, unwinds: bool) -> Result<AnTTProjectInput, String> {
    let pair = &row["pair"];
    let source = &pair["source"];
    let input = &pair["mir"];
    let optimized = &pair["optimized"];
    if row["local_item"] != true
        || pair["instance_id"] != row["instance_id"]
        || source["instance_id"] != row["instance_id"]
        || source["def_hash"] != row["def_hash"]
        || !contracts_schema::is_valid_sha256_hex(build)
        || row["instance_id"].as_str().is_none_or(str::is_empty)
        || row["def_hash"].as_str().is_none_or(str::is_empty)
        || !row["inlined"].as_array().is_some_and(Vec::is_empty)
    {
        return Err("unmatched instance or inline site".into());
    }
    let argc = source["parameters"]
        .as_array()
        .ok_or("missing parameters")?
        .len();
    let signature = source["signature"].as_array().ok_or("missing signature")?;
    if signature.len() != argc + 1 || signature[0]["role"] != "scalar" {
        return Err("invalid source signature".into());
    }
    for (g, query, phase) in [
        (
            input,
            "mir_drops_elaborated_and_const_checked",
            "Runtime(PostCleanup)",
        ),
        (optimized, "instance_mir", "Runtime(Optimized)"),
    ] {
        if g["instance_id"] != row["instance_id"]
            || g["def_hash"] != row["def_hash"]
            || g["query"] != query
            || g["signature"] != source["signature"]
            || g["arguments"] != argc
            || g["body_hash"].as_str().is_none_or(str::is_empty)
            || g["phase"] != phase
            || g["unwinds"] != unwinds
            || !g["closures"].as_array().is_some_and(Vec::is_empty)
            || !g["inlined"].as_array().is_some_and(Vec::is_empty)
        {
            return Err(format!(
                "wrong identity, phase, unwind mode or inline scope in {query}"
            ));
        }
    }
    for (slot, ty) in signature.iter().enumerate() {
        if input["types"][slot] != ty["type"]
            || optimized["types"][slot] != ty["type"]
            || !input["layouts"][slot].is_object()
            || input["layouts"][slot] != optimized["layouts"][slot]
        {
            return Err(format!("changed type or layout at slot {slot}"));
        }
    }
    // Bound expansion independently. No loop can be erased by running out of fuel.
    let src = State::init(source, true)
        .and_then(|s| s.hir(vec![&source["body"]], unwinds, &mut 256))
        .ok_or("unsupported HIR")?;
    let execute = |graph| State::init(graph, false).and_then(|s| s.mir(graph, 0, false, &mut 256));
    let pre = execute(input).ok_or("unsupported pre-optimization MIR")?;
    let post = execute(optimized).ok_or("unsupported optimized MIR")?;
    let digest = canonical_json_sha256(&(build, row)).map_err(|e| e.to_string())?;
    let mut ant = AnTTProjectInput::new("mir_refinement");
    let mut proof = PRELUDE.to_string();
    for (stage, left, right) in [
        ("lower", &src, &pre),
        ("optimize", &pre, &post),
        ("compose", &src, &post),
    ] {
        let theorem = format!("{stage}_{digest}");
        writeln!(
            proof,
            "\npub {theorem} : (env : ℕ → ℕ) → {left} ≡ {right}\n{theorem} env = refl"
        )
        .unwrap();
        ant.show_theorem(format!("mir_refinement.{theorem}"));
    }
    ant.add_file("src/Lib.antt", proof);
    Ok(ant)
}
