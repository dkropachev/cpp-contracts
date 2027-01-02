//! Check the continuations of a dynamic pointee drop. This is a property
//! of compiler-generated glue. The dynamic target and the effects of
//! the allocator and destructor remain open.
use super::*;
use contracts_antt::AnTTProjectInput;
use std::fmt::Write;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoxCleanup {
    pub shim: String,
    pub trace: Option<Value>,
    pub theorem: Option<String>,
    pub diagnostic: Option<String>,
}

// Compiler identities on the shim graph must agree with those obtained
// from the projected owner and the trait implementation in isolation.
fn matches_instance(edge: &Value, id: &Value, inv: &RawDriverExtraction) -> Check<()> {
    let definition = text(id, "definition")?;
    let symbol = text(id, "symbol")?;
    text(id, "substitution")?;
    text(id, "provider")?;
    if edge["callee"] != definition
        || id["emitted"] != emitted(inv, symbol, definition)
        || [
            "provider",
            "symbol",
            "substitution",
            "emitted",
            "trait_item",
            "drop_type",
        ]
        .iter()
        .any(|k| edge[k] != id[k])
    {
        return Err("inconsistent shim or destructor identity");
    }
    Ok(())
}

struct Graph<'a> {
    blocks: Edges<'a>,
    edges: Edges<'a>,
    trace: &'a Value,
    inventory: &'a RawDriverExtraction,
}

impl<'a> Graph<'a> {
    fn load(
        trace: &'a Value,
        incoming: &[&Value],
        outgoing: &[&'a Value],
        inv: &'a RawDriverExtraction,
    ) -> Check<Self> {
        let n = block(trace, "block_count")?;
        let blocks = index(array(trace, "blocks")?.iter(), n)?;
        let edges = index(outgoing.iter().copied(), n)?;
        let glue = &trace["glue"];
        let method = &trace["destructor"];
        text(trace, "box_def")?;
        text(trace, "drop_trait")?;
        if !is_valid_sha256_hex(text(trace, "shim")?)
            || !is_valid_sha256_hex(text(trace, "mir_sha256")?)
            || glue["drop_type"] != text(trace, "box_type")?
            || method["trait_item"] != text(trace, "drop_method")?
            || n != blocks.len()
            || incoming.is_empty()
        {
            return Err("missing or unbound box glue");
        }
        for edge in incoming {
            if edge["kind"] != "glue" {
                return Err("mismatched box glue caller");
            }
            matches_instance(edge, glue, inv)?;
        }
        Ok(Self {
            blocks,
            edges,
            trace,
            inventory: inv,
        })
    }

    fn interaction(&self, bb: usize, kind: &str, selected: &str) -> Check<(&Value, &Value)> {
        let row = *self.blocks.get(&bb).ok_or("missing block")?;
        let edge = *self.edges.get(&bb).ok_or("missing drop or call")?;
        if row["kind"] != kind
            || edge["kind"] != selected
            || ["cleanup", "normal", "unwind"]
                .iter()
                .any(|k| row[k] != edge[k])
        {
            return Err("shim terminator differs from interaction");
        }
        let effect = unique(array(row, "statements")?.iter())?;
        Ok((row, effect))
    }

    // Only direct calls into a terminal block qualify. No additional
    // effects, back edges or unobserved cleanup blocks are permitted.
    fn tail(&self, bb: usize, cleaning: bool, owner: usize) -> Check<Tail> {
        let (call, copy) = self.interaction(bb, "call", "destructor")?;
        let receiver = block(call, "receiver")?;
        let dest = block(call, "dest")?;
        let target = block(call, "normal")?;
        let end = *self.blocks.get(&target).ok_or("missing terminal block")?;
        let method = &self.trace["destructor"];
        if copy["kind"] != "copy"
            || copy["source"] != owner
            || copy["dest"] != receiver
            || call["cleanup"] != cleaning
            || call["callee"] != *method
            || call["box_type"] != self.trace["box_type"]
            || array(call, "successors")? != [target]
            || end["cleanup"] != cleaning
            || !array(end, "statements")?.is_empty()
            || !array(end, "successors")?.is_empty()
        {
            return Err("wrong box receiver, method or continuation");
        }
        matches_instance(self.edges[&bb], method, self.inventory)?;
        let (phase, normal, unwind) = match (cleaning, text(end, "kind")?, text(call, "unwind")?) {
            (false, "return", "resume") => ("ordinary", "returned", "resumed"),
            (true, "resume", "abort") => ("cleaning", "resumed", "terminated"),
            _ => return Err("incorrect box cleanup exit"),
        };
        let method_id = method_name(&call["callee"])?;
        let src = block(copy, "source")?;
        let tmp = block(copy, "dest")?;
        Ok(Tail {
            term: format!(
                "(invoke {bb} {phase} {src} {tmp} {receiver} {method_id} {normal} {unwind})"
            ),
            receiver,
            target,
            dest,
        })
    }

    fn goal(&self) -> Check<Goal> {
        let entry = block(self.trace, "entry")?;
        let owner = block(self.trace, "argument")?;
        let pointee = text(self.trace, "pointee")?;
        let path = array(self.trace, "field_path")?;
        let (drop, read) = self.interaction(entry, "drop", "unknown-drop")?;
        let pointer = block(drop, "pointer")?;
        let normal = block(drop, "normal")?;
        let cleanup = block(drop, "unwind")?;
        let src = block(read, "source")?;
        let tmp = block(read, "dest")?;
        if entry != 0
            || owner != 1
            || read["kind"] != "transmute"
            || array(read, "fields")? != path
            || path.len() != 2
            || path[0] == path[1]
            || path.iter().any(|id| id.as_str().is_none_or(str::is_empty))
            || read["pointee"] != pointee
            || drop["pointee"] != pointee
            || src != owner
            || tmp != pointer
            || drop["cleanup"] != false
            || array(drop, "successors")? != [normal, cleanup]
        {
            return Err("invalid dynamic drop projection or continuations");
        }
        let a = self.tail(normal, false, owner)?;
        let b = self.tail(cleanup, true, owner)?;
        let covered = BTreeSet::from([entry, normal, cleanup, a.target, b.target]);
        let locals = BTreeSet::from([0, owner, pointer, a.receiver, a.dest, b.receiver, b.dest]);
        if covered.len() != 5
            || self.blocks.keys().ne(covered.iter())
            || self.edges.len() != 3
            || locals.len() != 7
        {
            return Err("unaccounted block, aliased local or duplicate drop");
        }
        let method = method_name(&self.trace["destructor"])?;
        Ok(Goal {
            proposition: format!(
                "Once {owner} {method} (projectField {src} {tmp} {pointer} {normal} {cleanup} {} {})",
                a.term, b.term
            ),
            witness: format!(
                "both {owner} {pointer} {normal} {cleanup} {} {} {method}",
                a.receiver, b.receiver
            ),
            method,
        })
    }
}

fn method_name(method: &Value) -> Check<String> {
    canonical_json_sha256(method)
        .map(|digest| format!("method_{digest}"))
        .map_err(|_| "invalid destructor")
}

struct Tail {
    term: String,
    receiver: usize,
    target: usize,
    dest: usize,
}

struct Goal {
    proposition: String,
    witness: String,
    method: String,
}

// Index all shim uses, including the shims reached from another shim.
// A disconnected trace cannot obtain a theorem by naming a real caller.
#[derive(Default)]
struct Uses<'a> {
    incoming: Vec<&'a Value>,
    outgoing: Vec<&'a Value>,
    captures: Vec<&'a Value>,
}

pub(super) fn check<E: AnTTExecutor>(
    report: &mut Report,
    concrete: &Value,
    inv: &RawDriverExtraction,
    verdict: &mut TargetVerdict,
    engine: &VerificationEngine<E>,
) -> Result<(), VerifyError> {
    let Some(inner) = &report.inner else {
        return Ok(());
    };
    if !report.unknown_drop
        && concrete["box_cleanup"]
            .as_array()
            .is_some_and(Vec::is_empty)
    {
        return Ok(());
    }
    let mut uses = BTreeMap::<&str, Uses<'_>>::new();
    let mut candidates = BTreeSet::new();
    for edge in &report.interactions {
        if let Some(id) = edge["shim"].as_str() {
            uses.entry(id).or_default().incoming.push(edge);
        }
        if let Some(caller) = edge["caller"].as_str() {
            uses.entry(caller).or_default().outgoing.push(edge);
            if edge["kind"] == "unknown-drop" && caller != inner.definition {
                candidates.insert(caller);
            }
        }
    }
    for capture in concrete["box_cleanup"].as_array().into_iter().flatten() {
        if let Some(id) = capture["shim"].as_str() {
            candidates.insert(id);
            uses.entry(id).or_default().captures.push(capture);
        }
    }
    if candidates.is_empty() {
        return Ok(());
    }
    let mut todo = vec![inner.definition.as_str()];
    let mut seen = BTreeSet::new();
    while let Some(id) = todo.pop() {
        if seen.insert(id) {
            if let Some(group) = uses.get(id) {
                todo.extend(group.outgoing.iter().filter_map(|e| e["shim"].as_str()));
            }
        }
    }

    let mut project = AnTTProjectInput::new("obligations");
    let mut methods = BTreeSet::new();
    let mut proofs = String::new();
    for id in candidates {
        let group = &uses[id];
        let trace = unique(group.captures.iter().copied()).ok();
        let mut result = BoxCleanup {
            shim: id.to_owned(),
            trace: trace.cloned(),
            theorem: None,
            diagnostic: None,
        };
        let goal = || {
            if !report.unknown_drop || !seen.contains(id) {
                return Err("unlinked dynamic drop");
            }
            let trace = trace.ok_or("no unique box glue trace for this unresolved drop")?;
            Graph::load(trace, &group.incoming, &group.outgoing, inv)?.goal()
        };
        match goal() {
            Err(reason) => result.diagnostic = Some(reason.into()),
            Ok(g) => {
                let digest = canonical_json_sha256(&(
                    &report.theorem,
                    trace,
                    &group.incoming,
                    &group.outgoing,
                ))?;
                let name = format!("box_cleanup_{digest}");
                writeln!(
                    proofs,
                    "\npub {name} : {}\n{name} = {}",
                    g.proposition, g.witness
                )
                .unwrap();
                methods.insert(g.method);
                let theorem = format!("obligations.{name}");
                project.show_theorem(theorem.clone());
                result.theorem = Some(theorem);
            }
        }
        report.box_cleanup.push(result);
    }
    if !methods.is_empty() {
        let mut source =
            String::from("from Prim.Native.Nat use ℕ\n\npub data Method : Type 0 where\n");
        for method in methods {
            writeln!(source, "  {method} : Method").unwrap();
        }
        source.push_str(include_str!("box_cleanup.antt"));
        source.push_str(&proofs);
        project.add_file("src/Lib.antt", source);
        let receipt = engine.executor().execute(&project)?;
        check_project(&receipt, &project)?;
        verdict.theorem_names.extend(project.shown_theorems);
        verdict.conjunct_receipts.push(receipt);
    }
    Ok(())
}
