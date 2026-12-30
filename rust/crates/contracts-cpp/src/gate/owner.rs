//! Reviewed structural translation of the holder operations. Debug hooks
//! have no ownership effect under the explicit intrusive-list premise.
use super::{fail, Result};
use crate::project::GateMethodsCheckConfig;
use contracts_schema::{read_regular_to_string, strict_contained_path};
use contracts_verify::ownership::{self, Action, Rule};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

fn operations(debug: bool) -> Vec<(usize, Rule, Vec<Action>)> {
    use Action::*;
    vec![
        (123, Rule::Acquire, vec![ThrowIfClosed, Enter]),
        (if debug { 191 } else { 201 }, Rule::Preserve, vec![]),
        (if debug { 197 } else { 202 }, Rule::Preserve, vec![]),
        (207, Rule::Detach, vec![Save, Clear]),
        (219, Rule::Empty, vec![Clear]),
        (223, Rule::Acquire, vec![ThrowIfClosed, Enter]),
        (233, Rule::Copy, vec![CopyPeer, Retain]),
        (243, Rule::Move, vec![CopyPeer, ClearPeer]),
        (248, Rule::Release, vec![Save, Clear, LeaveSaved]),
        (
            258,
            Rule::CopyAssign,
            vec![IfDifferent, Save, Clear, LeaveSaved, CopyPeer, Retain],
        ),
        (
            274,
            Rule::MoveAssign,
            vec![UnlessSelf, Save, Clear, LeaveSaved, CopyPeer, ClearPeer],
        ),
        (284, Rule::Release, vec![Save, Clear, LeaveSaved]),
        (293, Rule::Acquire, vec![ThrowIfClosed, Enter]),
        (300, Rule::TryAcquire, vec![IfOpen, Enter]),
    ]
}

fn children(n: &Value) -> impl Iterator<Item = &Value> {
    n["inner"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|n| n["kind"] != "FullComment")
}

pub(super) fn shape(n: &Value) -> Result<String> {
    if n.as_object()
        .is_some_and(|o| o.is_empty() || (o.len() == 1 && n["id"] == "0x0"))
    {
        return Ok("missing".into());
    }
    let kind = n["kind"]
        .as_str()
        .ok_or_else(|| fail("missing Clang node kind"))?;
    let kind = kind.strip_prefix("CXX").unwrap_or(kind);
    let mut out = kind.strip_suffix("Expr").unwrap_or(kind).to_owned();
    if let Some(name) = [
        &n["name"],
        &n["opcode"],
        &n["castKind"],
        &n["member"],
        &n["referencedDecl"]["name"],
        &n["anyInit"]["name"],
    ]
    .iter()
    .find_map(|x| x.as_str().filter(|s| !s.is_empty()))
    {
        out.push(':');
        out.push_str(name);
    }
    let args = children(n).map(shape).collect::<Result<Vec<_>>>()?;
    if !args.is_empty() {
        out.push('(');
        out.push_str(&args.join(","));
        out.push(')');
    }
    Ok(out)
}

pub(super) fn lower(
    root: &Path,
    cfg: &GateMethodsCheckConfig,
    gate: &Value,
    templates: &[Value],
    header: &Path,
    terms: &mut BTreeMap<String, String>,
) -> Result<()> {
    let holder = children(gate)
        .find(|n| n["name"] == "holder" && n["completeDefinition"] == true)
        .ok_or_else(|| fail("missing holder"))?;
    let debug = children(holder).any(|n| n["kind"] == "FieldDecl" && n["name"] == "_link");
    let shapes_raw = read_regular_to_string(&strict_contained_path(root, &cfg.owner_shapes)?)?;
    let shapes: BTreeMap<String, String> = serde_json::from_str(&shapes_raw)?;
    let mut candidates = children(gate).chain(children(holder)).collect::<Vec<_>>();
    for node in templates {
        if node["loc"]["file"].as_str().map(Path::new) != Some(header) {
            return Err(fail("misplaced callback definition"));
        }
        candidates.push(node);
    }
    for line in operations(debug)
        .iter()
        .map(|op| op.0)
        .chain([357, 374, 392])
    {
        let mut matches = candidates.iter().filter(|n| n["loc"]["line"] == line);
        let node = matches
            .next()
            .ok_or_else(|| fail(format!("missing gate operation at {line}")))?;
        let suffix = if debug { "debug" } else { "normal" };
        let expected = shapes
            .get(&line.to_string())
            .or_else(|| shapes.get(&format!("{line}-{suffix}")));
        if matches.next().is_some() || expected != Some(&shape(node)?) {
            return Err(fail(format!("unexpected gate operation at {line}")));
        }
    }
    for (line, _, actions) in operations(debug) {
        terms.insert(format!("owner_{line}"), ownership::lower(&actions));
    }
    Ok(())
}

pub(super) fn targets(
    sidecar: &contracts_sidecar::SidecarFile,
    profile: &str,
) -> Result<Vec<Value>> {
    let mut result = vec![];
    let debug = profile.ends_with("-debug");
    for (line, rule, actions) in operations(debug) {
        let block = block_at(sidecar, profile, line)?;
        result.push(json!({
            "target_id": block.bind.id,
            "name": block.qualified_name,
            "owner": block.bind.owner,
            "rule": rule,
            "effects": actions,
            "contract_sha256": block.block_sha256,
            "theorems": [format!("transfer_{line}")]
        }));
    }
    Ok(result)
}

pub(super) fn block_at<'a>(
    sidecar: &'a contracts_sidecar::SidecarFile,
    profile: &str,
    line: usize,
) -> Result<&'a contracts_sidecar::TargetBlock> {
    let mut found = sidecar.target_blocks.iter().filter(|t| {
        t.bind.owner.line == line
            && t.bind.owner.file == sidecar.source_relpath
            && t.status == contracts_schema::AnnotationStatus::Ready
            && t.effective_profiles.iter().any(|p| p == profile)
    });
    let target = found
        .next()
        .ok_or_else(|| fail(format!("missing owner at {line} in {profile}")))?;
    if found.next().is_some() {
        return Err(fail(format!("ambiguous owner at {line}")));
    }
    Ok(target)
}

pub(super) fn emit(
    programs: &BTreeMap<String, String>,
    input: &mut contracts_antt::AnTTProjectInput,
    src: &mut String,
) -> Result<()> {
    src.push_str(ownership::PRELUDE);
    let debug = programs.contains_key("owner_191");
    for (line, rule, _) in operations(debug) {
        let name = format!("owner_{line}");
        let term = programs
            .get(&name)
            .ok_or_else(|| fail(format!("missing program {name}")))?;
        let equation = rule.equation(&name);
        src.push_str(&format!("\nabbrev {name} : Code\n{name} = {term}\npub transfer_{line} : {equation}\ntransfer_{line} = refl\n"));
        input.show_theorem(format!("gate_methods.transfer_{line}"));
    }
    Ok(())
}
