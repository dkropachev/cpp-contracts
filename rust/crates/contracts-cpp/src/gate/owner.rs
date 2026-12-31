//! Reviewed structural translation of the holder operations. Debug hooks
//! have no ownership effect under the explicit intrusive-list premise.
use super::{fail, Result};
use crate::project::GateMethodsCheckConfig;
use contracts_schema::{read_regular_to_string, strict_contained_path};
use contracts_verify::ownership::{self, Action, Rule};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Policy {
    record: String,
    debug_field: String,
    pointer: String,
    counter: String,
    acquire: String,
    attempt: String,
    closed: String,
    detach: String,
    release: String,
    leave: String,
    throw_closed: String,
    debug_hooks: Vec<String>,
    requirements: Vec<Requirement>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Requirement {
    line: usize,
    mode: String,
    shape: String,
    rule: Option<Rule>,
}

pub(super) type Effects = BTreeMap<usize, (Rule, Vec<Action>)>;

fn peel(mut n: &Value) -> &Value {
    while matches!(
        n["kind"].as_str(),
        Some(
            "ImplicitCastExpr"
                | "ExprWithCleanups"
                | "MaterializeTemporaryExpr"
                | "CXXBindTemporaryExpr"
                | "CXXFunctionalCastExpr"
                | "ParenExpr"
        )
    ) {
        n = &n["inner"][0];
    }
    n
}

fn member_call(n: &Value) -> Option<&str> {
    let call = peel(n);
    (call["kind"] == "CXXMemberCallExpr")
        .then(|| call["inner"][0]["name"].as_str())
        .flatten()
}

fn callee(n: &Value) -> Option<&str> {
    let call = peel(n);
    (call["kind"] == "CallExpr")
        .then(|| peel(&call["inner"][0])["referencedDecl"]["name"].as_str())
        .flatten()
}

impl Policy {
    fn field(&self, n: &Value, field: &str) -> bool {
        let n = peel(n);
        n["kind"] == "MemberExpr" && n["name"] == field && n["referencedMemberDecl"].is_string()
    }

    fn assignment(&self, rhs: &Value, actions: &mut Vec<Action>) -> Result<()> {
        use Action::*;
        let rhs = peel(rhs);
        if rhs["kind"] == "CXXNullPtrLiteralExpr" {
            actions.push(Clear);
        } else if self.field(rhs, &self.pointer) && peel(&rhs["inner"][0])["kind"] == "DeclRefExpr"
        {
            actions.push(CopyPeer);
        } else if member_call(rhs) == Some(&self.detach)
            && callee(&rhs["inner"][0]["inner"][0]) == Some("move")
        {
            actions.extend([CopyPeer, ClearPeer]);
        } else if rhs["opcode"] != "&" || rhs["inner"][0]["kind"] != "DeclRefExpr" {
            return Err(fail("unsupported ownership assignment"));
        }
        Ok(())
    }

    // Interpret the restricted AST after exact structural validation. Helper calls
    // compose with separately verified detach, release and acquisition obligations.
    fn visit(&self, node: &Value, actions: &mut Vec<Action>) -> Result<()> {
        use Action::*;
        let n = peel(node);
        let first = &n["inner"][0];
        let second = &n["inner"][1];
        match n["kind"].as_str().unwrap_or_default() {
            "CompoundStmt" | "CXXConstructorDecl" | "CXXDestructorDecl" | "CXXMethodDecl" => {
                for child in children(n) {
                    self.visit(child, actions)?;
                }
            }
            "ParmVarDecl" => (),
            "CXXCtorInitializer" if n["anyInit"]["name"] == self.debug_field => (),
            "CXXCtorInitializer" if n["anyInit"]["name"] == self.pointer => {
                self.assignment(first, actions)?
            }
            "BinaryOperator" if n["opcode"] == "=" && self.field(first, &self.pointer) => {
                self.assignment(second, actions)?
            }
            "UnaryOperator"
                if n["opcode"] == "++"
                    && self.field(first, &self.counter)
                    && self.field(&peel(first)["inner"][0], &self.pointer) =>
            {
                actions.push(Retain)
            }
            "IfStmt" => {
                let test = peel(first);
                if test["opcode"] == "!"
                    && member_call(&test["inner"][0]) == Some(&self.attempt)
                    && member_call(&second["inner"][0]) == Some(&self.throw_closed)
                {
                    actions.extend([ThrowIfClosed, Enter]);
                    return Ok(());
                }
                if test["opcode"] == "!=" {
                    let lhs = peel(&test["inner"][0]);
                    let rhs = peel(&test["inner"][1]);
                    if lhs["opcode"] == "&" && rhs["kind"] == "CXXThisExpr" {
                        actions.push(UnlessSelf);
                    } else if self.field(lhs, &self.pointer) && self.field(rhs, &self.pointer) {
                        actions.push(IfDifferent);
                    } else {
                        return Err(fail("unsupported assignment guard"));
                    }
                } else if test["kind"] == "DeclStmt"
                    && member_call(&test["inner"][0]["inner"][0]) == Some(&self.detach)
                {
                    actions.extend([Save, Clear]);
                } else if !self.field(test, &self.pointer) && test["kind"] != "DeclRefExpr" {
                    return Err(fail("unsupported ownership guard"));
                }
                let body = children(n)
                    .last()
                    .ok_or_else(|| fail("missing guarded body"))?;
                self.visit(body, actions)?;
            }
            "DeclStmt" => {
                let init = peel(&first["inner"][0]);
                if callee(init) != Some("exchange")
                    || !self.field(&init["inner"][1], &self.pointer)
                    || peel(&init["inner"][2])["kind"] != "CXXNullPtrLiteralExpr"
                {
                    return Err(fail("unsupported exchange"));
                }
                actions.extend([Save, Clear]);
            }
            "CXXMemberCallExpr" => {
                let name = member_call(n).ok_or_else(|| fail("unresolved member call"))?;
                if name == self.acquire {
                    actions.extend([ThrowIfClosed, Enter]);
                } else if name == self.release {
                    actions.extend([Save, Clear, LeaveSaved]);
                } else if name == self.leave {
                    actions.push(LeaveSaved);
                } else if !self.debug_hooks.iter().any(|h| h == name) {
                    return Err(fail(format!("unsupported ownership call {name}")));
                }
            }
            "ReturnStmt" => {
                let val = peel(first);
                match val["kind"].as_str() {
                    Some("DeclRefExpr") => (),
                    Some("UnaryOperator") if val["opcode"] == "*" => (),
                    Some("CXXConstructExpr") if val["inner"][0]["opcode"] == "*" => {
                        actions.extend([ThrowIfClosed, Enter])
                    }
                    Some("ConditionalOperator")
                        if member_call(&val["inner"][0]) == Some(&self.closed)
                            && callee(&val["inner"][2]) == Some("make_optional") =>
                    {
                        actions.extend([IfOpen, Enter])
                    }
                    _ => return Err(fail("unsupported ownership return")),
                }
            }
            _ => return Err(fail(format!("unsupported ownership AST {}", shape(n)?))),
        }
        Ok(())
    }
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
) -> Result<Effects> {
    let raw = read_regular_to_string(&strict_contained_path(root, &cfg.owner_shapes)?)?;
    let policy: Policy = serde_json::from_str(&raw)?;
    let holder = children(gate)
        .find(|n| n["name"] == policy.record && n["completeDefinition"] == true)
        .ok_or_else(|| fail("missing ownership record"))?;
    let debug =
        children(holder).any(|n| n["kind"] == "FieldDecl" && n["name"] == policy.debug_field);
    let mut effects = Effects::new();
    let mut candidates = children(gate).chain(children(holder)).collect::<Vec<_>>();
    for node in templates {
        if node["loc"]["file"].as_str().map(Path::new) != Some(header) {
            return Err(fail("misplaced callback definition"));
        }
        candidates.push(node);
    }
    for req in &policy.requirements {
        match req.mode.as_str() {
            "debug" if !debug => continue,
            "normal" if debug => continue,
            "normal" | "debug" | "all" => (),
            _ => return Err(fail("unknown owner profile selector")),
        }
        let line = req.line;
        let mut matches = candidates.iter().filter(|n| n["loc"]["line"] == line);
        let node = matches
            .next()
            .ok_or_else(|| fail(format!("missing gate operation at {line}")))?;
        if matches.next().is_some() || req.shape != shape(node)? {
            return Err(fail(format!(
                "unsupported or ambiguous ownership AST at {line}"
            )));
        }
        if let Some(rule) = req.rule {
            let mut actions = vec![];
            if !policy.debug_hooks.iter().any(|name| node["name"] == *name) {
                policy.visit(node, &mut actions)?;
            }
            terms.insert(format!("owner_{line}"), ownership::lower(&actions));
            if effects.insert(line, (rule, actions)).is_some() {
                return Err(fail("duplicate ownership requirement"));
            }
        }
    }
    if effects.is_empty() {
        return Err(fail("empty ownership requirements"));
    }
    Ok(effects)
}

pub(super) fn targets(
    sidecar: &contracts_sidecar::SidecarFile,
    profile: &str,
    effects: &Effects,
) -> Result<Vec<Value>> {
    let mut result = vec![];
    for (&line, (rule, actions)) in effects {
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
    effects: &Effects,
    programs: &BTreeMap<String, String>,
    input: &mut contracts_antt::AnTTProjectInput,
    src: &mut String,
) -> Result<()> {
    src.push_str(ownership::PRELUDE);
    for (line, (rule, _)) in effects {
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
