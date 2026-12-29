//! Recognize one direct loop edge and the whole callee. A user-defined
//! conversion, temporary destructor or receiver access after dispatch could
//! change the lifetime argument, so do not peel arbitrary AST wrappers.
use super::Rule;
use contracts_sidecar::TargetBlock;
use serde_json::Value as V;
use std::path::Path;

fn kids(n: &V) -> &[V] {
    n["inner"].as_array().map(Vec::as_slice).unwrap_or_default()
}
fn only<'a>(n: &'a V, kind: &str) -> Option<&'a V> {
    let [v] = kids(n) else { return None };
    (v["kind"] == kind).then_some(v)
}
fn unique<'a>(n: &'a V, kind: &str, name: &str) -> Option<&'a V> {
    let mut it = kids(n)
        .iter()
        .filter(|v| v["kind"] == kind && v["name"] == name && v["isImplicit"] != true);
    let v = it.next()?;
    (it.next().is_none() && v["id"].is_string()).then_some(v)
}
fn method<'a>(rec: &'a V, t: &TargetBlock, header: &Path) -> Option<(&'a V, &'a V, &'a V)> {
    let m = unique(rec, "CXXMethodDecl", t.qualified_name.rsplit("::").next()?)?;
    let owner = &t.bind.owner;
    let mut nodes = kids(m).iter().filter(|v| v["kind"] != "FullComment");
    let param = nodes.next()?;
    let body = nodes.next()?;
    let loc = &m["loc"];
    (nodes.next().is_none()
        && param["kind"] == "ParmVarDecl"
        && param["id"].is_string()
        && body["kind"] == "CompoundStmt"
        && m["virtual"] != true
        && m["storageClass"] != "static"
        && loc["line"] == owner.line
        && loc["col"] == owner.column?
        && loc["offset"] == owner.offset?
        && loc
            .get("file")
            .is_none_or(|f| f == header.to_str().unwrap_or_default())
        && m["type"]["qualType"].as_str()?.starts_with("void (")
        && m["type"]["qualType"].as_str()?.ends_with(") noexcept")
        && t.bind.canonical_signature.ends_with(") noexcept"))
    .then_some((m, param, body))
}
fn member(n: &V, field: &V) -> Option<()> {
    (n["kind"] == "MemberExpr"
        && n["referencedMemberDecl"] == field["id"]
        && only(n, "CXXThisExpr").is_some())
    .then_some(())
}
fn base(n: &V) -> Option<&V> {
    if n["kind"] == "ImplicitCastExpr"
        && matches!(n["castKind"].as_str()?, "NoOp" | "UncheckedDerivedToBase")
    {
        let [v] = kids(n) else { return None };
        Some(v)
    } else {
        Some(n)
    }
}
fn refers(n: &V, decl: &V) -> bool {
    n["kind"] == "DeclRefExpr" && decl["id"].is_string() && n["referencedDecl"]["id"] == decl["id"]
}
fn call<'a>(n: &'a V, name: &str) -> Option<&'a V> {
    let f = only(n, "MemberExpr")?;
    let [receiver] = kids(f) else { return None };
    (n["kind"] == "CXXMemberCallExpr" && f["name"] == name).then_some(base(receiver)?)
}
fn dispatch(body: &V, param: &V, guard: &V, callback: &V, rule: &Rule, bytes: &[u8]) -> Option<()> {
    let [detach, test] = kids(body) else {
        return None;
    };
    let [cond, yes] = kids(test) else { return None };
    if call(detach, &rule.detach)?["kind"] != "CXXThisExpr"
        || test["kind"] != "IfStmt"
        || cond["kind"] != "ExprWithCleanups"
        || yes["kind"] != "CompoundStmt"
        || guard["type"]["qualType"] != "bool"
    {
        return None;
    }
    let neg = only(cond, "UnaryOperator")?;
    let exchange = only(neg, "CallExpr")?;
    let [driver, dest, value] = kids(exchange) else {
        return None;
    };
    let decl = only(driver, "DeclRefExpr")?;
    let r = &decl["range"];
    let start = r["begin"]["offset"].as_u64()? as usize;
    let end = (r["end"]["offset"]
        .as_u64()?
        .checked_add(r["end"]["tokLen"].as_u64()?)?) as usize;
    if neg["opcode"] != "!"
        || exchange["type"]["qualType"] != "bool"
        || driver["castKind"] != "FunctionToPointerDecay"
        || decl["referencedDecl"]["name"] != "exchange"
        || decl["foundReferencedDecl"]["kind"] != "FunctionTemplateDecl"
        || bytes.get(start..end)? != b"std::exchange"
        || value["kind"] != "MaterializeTemporaryExpr"
        || only(value, "CXXBoolLiteralExpr")?["value"] != true
    {
        return None;
    }
    member(dest, guard)?;
    let invoke = only(yes, "CXXOperatorCallExpr")?;
    let [op, target, arg] = kids(invoke) else {
        return None;
    };
    member(base(target)?, callback)?;
    let f = only(op, "DeclRefExpr")?;
    (op["castKind"] == "FunctionToPointerDecay"
        && f["referencedDecl"]["name"] == "operator()"
        && invoke["type"]["qualType"] == "void"
        && refers(arg, param))
    .then_some(())
}

// The claim starts at the final loop. The list's construction and arbitrary
// statements before the loop are deliberately outside this check.
fn iteration(body: &V, param: &V, callee: &V) -> Option<()> {
    let loop_node = kids(body).last()?;
    let [test, block] = kids(loop_node) else {
        return None;
    };
    let [select, invoke] = kids(block) else {
        return None;
    };
    let item = only(select, "VarDecl")?;
    let list = call(only(test, "CXXMemberCallExpr")?, "empty")?;
    let front = call(only(item, "CXXMemberCallExpr")?, "front")?;
    let [member, arg] = kids(invoke) else {
        return None;
    };
    (loop_node["kind"] == "WhileStmt"
        && test["kind"] == "UnaryOperator"
        && test["opcode"] == "!"
        && block["kind"] == "CompoundStmt"
        && select["kind"] == "DeclStmt"
        && item["type"]["qualType"].as_str()?.ends_with(" &")
        && list["referencedDecl"]["kind"] == "VarDecl"
        && refers(front, &list["referencedDecl"])
        && invoke["kind"] == "CXXMemberCallExpr"
        && member["kind"] == "MemberExpr"
        && member["referencedMemberDecl"] == callee["id"]
        && refers(only(member, "DeclRefExpr")?, item)
        && refers(base(arg)?, param))
    .then_some(())
}

pub(super) fn extract(
    header: &Path,
    ast: &str,
    rule: &Rule,
    callee: &TargetBlock,
    caller: &TargetBlock,
) -> Option<()> {
    let rec: V = serde_json::from_str(ast).ok()?;
    let (outer, _) = caller.qualified_name.rsplit_once("::")?;
    let (inner, _) = callee.qualified_name.rsplit_once("::")?;
    let nested = inner.strip_prefix(outer)?.strip_prefix("::")?;
    if rec["kind"] != "CXXRecordDecl"
        || rec["name"] != outer.rsplit("::").next()?
        || rec["loc"]["file"] != header.to_str()?
        || rec["completeDefinition"] != true
    {
        return None;
    }
    let receiver = unique(&rec, "CXXRecordDecl", nested)?;
    let guard = unique(receiver, "FieldDecl", &rule.guard)?;
    let callback = unique(receiver, "FieldDecl", &rule.callback)?;
    let (target, parameter, body) = method(receiver, callee, header)?;
    dispatch(
        body,
        parameter,
        guard,
        callback,
        rule,
        &contracts_schema::read_regular_bytes(header).ok()?,
    )?;
    let (_, arg, loop_body) = method(&rec, caller, header)?;
    iteration(loop_body, arg, target)
}
