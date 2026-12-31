//! Restricted Clang JSON -> Lifetime.Code translation. Cells are logical
//! addresses, not ABI offsets. Only the optional tag is observed by readers.
use super::{fail, Result};
use crate::project::{GateMethodsCheckConfig, PilotSpec};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

// Keep these declarations in the same Clang invocation as the source.
// Only then can we compare the resolved declaration IDs across both ASTs.
pub(super) const STANDARD_PROVIDERS: &str = r#"
namespace contracts_gate_providers {
    using ::std::exchange;
    using ::std::make_optional;
    using ::std::move;
    using ::std::nullopt;
}
"#;

fn check_standard_calls(gate: &Value, providers: &Value) -> Result<()> {
    let mut bindings = BTreeSet::new();
    let mut using = None;
    for decl in children(providers) {
        match decl["kind"].as_str() {
            Some("UsingDecl") => using = decl["name"].as_str(),
            Some("UsingShadowDecl") => {
                let target = &decl["target"];
                let Some((name, id)) = target["name"].as_str().zip(target["id"].as_str()) else {
                    return Err(fail("unresolved standard using declaration"));
                };
                let kind = if name == "nullopt" {
                    "VarDecl"
                } else {
                    "FunctionTemplateDecl"
                };
                if target["kind"] != kind
                    || using.and_then(|n| n.strip_prefix("::std::")) != Some(name)
                {
                    return Err(fail("unexpected standard provider declaration"));
                }
                bindings.insert((name, id));
            }
            _ => return Err(fail("unexpected standard provider namespace member")),
        }
    }
    fn check(node: &Value, bindings: &BTreeSet<(&str, &str)>) -> Result<()> {
        if node["kind"] == "DeclRefExpr" {
            let decl = &node["referencedDecl"];
            if decl["name"] == "nullopt"
                && !decl["id"]
                    .as_str()
                    .is_some_and(|id| bindings.contains(&("nullopt", id)))
            {
                return Err(fail("unverified std::nullopt declaration"));
            }
            if let Some(name @ ("exchange" | "make_optional" | "move")) = decl["name"].as_str() {
                let found = &node["foundReferencedDecl"];
                if decl["kind"] != "FunctionDecl"
                    || found["kind"] != "FunctionTemplateDecl"
                    || !found["id"]
                        .as_str()
                        .is_some_and(|id| bindings.contains(&(name, id)))
                {
                    return Err(fail(format!("unverified std::{name} declaration")));
                }
            }
        }
        for child in children(node) {
            check(child, bindings)?;
        }
        Ok(())
    }
    check(gate, &bindings)
}

fn children(n: &Value) -> &[Value] {
    n["inner"].as_array().map(Vec::as_slice).unwrap_or_default()
}

pub(super) fn unique<'a>(parent: &'a Value, kind: &str, name: &str) -> Result<&'a Value> {
    let mut found = children(parent)
        .iter()
        .filter(|n| n["kind"] == kind && n["name"] == name);
    match (found.next(), found.next()) {
        (Some(one), None) => Ok(one),
        _ => Err(fail(format!("expected one {kind} {name}"))),
    }
}

struct Bindings<'a> {
    count: &'a Value,
    stopped: &'a Value,
    opened: Option<&'a Value>,
}

impl Bindings<'_> {
    fn shape(&self, n: &Value) -> Result<String> {
        let kind = n["kind"].as_str().ok_or_else(|| fail("missing AST kind"))?;
        let label = match kind {
            "MemberExpr" => match n["name"].as_str() {
                Some("_count") if n["referencedMemberDecl"] == self.count["id"] => "count",
                Some("_stopped") if n["referencedMemberDecl"] == self.stopped["id"] => "stopped",
                Some("operator bool") => "engaged",
                Some("set_value") => "signal",
                Some("get_future") => "attach",
                _ => return Err(fail("unrecognized gate member")),
            },
            "DeclRefExpr" => match n["referencedDecl"]["name"].as_str() {
                Some("opened")
                    if self
                        .opened
                        .is_some_and(|v| n["referencedDecl"]["id"] == v["id"]) =>
                {
                    "opened"
                }
                Some("operator->") => "arrow",
                Some("operator=") => "assign",
                Some("make_optional") => "optional",
                Some("assert_fail") => "abort",
                _ => return Err(fail("unexpected reference in gate method")),
            },
            "CXXThisExpr" => "this",
            "ImplicitCastExpr" | "CXXFunctionalCastExpr" => match n["castKind"].as_str() {
                Some(
                    "LValueToRValue" | "NoOp" | "UserDefinedConversion" | "FunctionToPointerDecay",
                ) if children(n).len() == 1 => return self.shape(&children(n)[0]),
                Some("IntegralToBoolean") => "nonzero",
                Some("PointerToBoolean") => "pointer",
                Some("ArrayToPointerDecay") => "decay",
                _ => return Err(fail("unsupported conversion")),
            },
            "UnaryOperator" | "BinaryOperator" => match n["opcode"].as_str() {
                Some("!") => "not",
                Some("&&") => "and",
                Some("++") => "inc",
                Some("--") => "dec",
                _ => return Err(fail("unsupported gate operator")),
            },
            "VarDecl"
                if n["type"]["qualType"] == "bool"
                    && n["name"] == "opened"
                    && n.get("storageClass").is_none() =>
            {
                "local"
            }
            "CXXTemporaryObjectExpr"
                if n["type"]["desugaredQualType"]
                    .as_str()
                    .is_some_and(|s| s.ends_with("::promise<>") || s == "promise<>") =>
            {
                "promise"
            }
            "IntegerLiteral" if n["value"] == "0" => "zero",
            "IntegerLiteral" if n["value"] == "158" => "line",
            "CXXMemberCallExpr" => "call",
            "CXXOperatorCallExpr" => "op",
            "CompoundStmt" => "block",
            "ReturnStmt" => "return",
            "IfStmt" => "if",
            "DeclStmt" => "declare",
            "ExprWithCleanups"
            | "CXXBindTemporaryExpr"
            | "MaterializeTemporaryExpr"
            | "ParenExpr"
                if children(n).len() == 1 =>
            {
                return self.shape(&children(n)[0])
            }
            "StringLiteral" | "DoStmt" | "AttributedStmt" | "UnlikelyAttr" | "CallExpr"
            | "PredefinedExpr" => kind,
            _ => return Err(fail(format!("unsupported gate AST node {kind}"))),
        };
        if children(n).is_empty() {
            return Ok(label.to_string());
        }
        let args = children(n)
            .iter()
            .map(|c| self.shape(c))
            .collect::<Result<Vec<_>>>()?;
        Ok(format!("{label}({})", args.join(",")))
    }
}

const ASSERT_OPEN: &str = concat!(
    "DoStmt(block(if(not(and(not(call(engaged(stopped(this)))),pointer(decay(StringLiteral)))),",
    "AttributedStmt(UnlikelyAttr,block(CallExpr(abort,decay(StringLiteral),decay(StringLiteral),",
    "line,decay(PredefinedExpr(StringLiteral))))))),nonzero(zero))"
);

const SIGNAL: &str = "sequence (require (cell (literal 56))) (sequence (require (negate (cell (literal 64)))) (write (literal 64) (literal 1)))";
const COUNT: &str = "(cell (literal 16))";
const TAG: &str = "(cell (literal 56))";
const EMPTY: &str = "(negate (nonzero (cell (literal 16))))";

fn translate(shape: &str) -> Result<String> {
    let code = match shape {
        "return(count(this))" => format!("finish 1 {COUNT} (literal 0)"),
        "return(call(engaged(stopped(this))))" => format!("finish 1 {TAG} (literal 0)"),
        "declare(local(not(call(engaged(stopped(this))))))" => format!("write (literal 4) (negate {TAG})"),
        "if(opened,block(inc(count(this))))" => format!("branch (cell (literal 4)) (write (literal 16) (add 18446744073709551616 {COUNT} (literal 1))) skip"),
        "return(opened)" => "finish 1 (cell (literal 4)) (literal 0)".into(),
        "dec(count(this))" => format!("write (literal 16) (subtract 18446744073709551616 {COUNT} (literal 1))"),
        "if(and(not(nonzero(count(this))),call(engaged(stopped(this)))),block(call(signal(op(arrow,stopped(this))))))" =>
            format!("branch (select {EMPTY} {TAG} (literal 0)) ({SIGNAL}) skip"),
        ASSERT_OPEN => format!("assertion (negate {TAG})"),
        "op(assign,stopped(this),CallExpr(optional,promise))" =>
            "sequence (write (literal 56) (literal 1)) (sequence (write (literal 64) (literal 0)) (write (literal 65) (literal 0)))".into(),
        "if(not(nonzero(count(this))),block(call(signal(op(arrow,stopped(this))))))" =>
            format!("branch {EMPTY} ({SIGNAL}) skip"),
        "return(call(attach(op(arrow,stopped(this)))))" =>
            format!("sequence (require {TAG}) (sequence (require (negate (cell (literal 65)))) (sequence (write (literal 65) (literal 1)) (finish 1 (cell (literal 65)) (literal 0))))"),
        _ => return Err(fail(format!("unsupported gate statement: {shape}"))),
    };
    Ok(code)
}

pub(super) fn lower(
    policy_json: &str,
    cfg: &GateMethodsCheckConfig,
    pilot: &PilotSpec,
    ast: &[u8],
    header: &Path,
) -> Result<(BTreeMap<String, String>, super::owner::Effects)> {
    let mut record = None;
    let mut providers = None;
    let mut templates = Vec::new();
    for item in serde_json::Deserializer::from_slice(ast).into_iter::<Value>() {
        let node = item?;
        if node["kind"] == "NamespaceDecl" && node["name"] == "contracts_gate_providers" {
            if providers.replace(node).is_some() {
                return Err(fail("ambiguous standard provider namespace"));
            }
            continue;
        }
        if node["kind"] == "FunctionTemplateDecl"
            && matches!(
                node["name"].as_str(),
                Some("invoke_func_with_gate" | "with_gate" | "try_with_gate")
            )
        {
            templates.push(node);
            continue;
        }
        if node["kind"] == "CXXRecordDecl"
            && node["completeDefinition"] == true
            && node["name"] == "gate"
        {
            if record.is_some() || node["loc"]["file"].as_str().map(Path::new) != Some(header) {
                return Err(fail("ambiguous or misplaced gate definition"));
            }
            record = Some(node);
        }
    }
    let gate = record.ok_or_else(|| fail("no gate definition in header"))?;
    check_standard_calls(
        &gate,
        &providers.ok_or_else(|| fail("missing standard provider namespace"))?,
    )?;
    let copy_decl = contracts_exec::declaration::DeletedMember {
        kind: &cfg.deleted_copy.kind,
        name: &cfg.deleted_copy.name,
        signature: &cfg.deleted_copy.signature,
        line: cfg.deleted_copy.line,
        column: cfg.deleted_copy.column,
        offset: cfg.deleted_copy.offset,
    };
    copy_decl.check(&gate)?;
    let count = unique(&gate, "FieldDecl", "_count")?;
    let stopped = unique(&gate, "FieldDecl", "_stopped")?;
    if count["type"]["desugaredQualType"] != "unsigned long"
        || !stopped["type"]["desugaredQualType"]
            .as_str()
            .is_some_and(|s| s.starts_with("std::optional<") && s.ends_with("promise<>>"))
    {
        return Err(fail("unexpected gate field types"));
    }
    let mut terms = BTreeMap::new();
    for anchor in &pilot.required_anchors {
        let method = unique(&gate, "CXXMethodDecl", &anchor.name)?;
        let signature = match anchor.name.as_str() {
            "get_count" => "size_t () const noexcept",
            "is_closed" => "bool () const noexcept",
            "try_enter" => "bool () noexcept",
            "leave" => "void () noexcept",
            "close" => "future<> () noexcept",
            _ => return Err(fail("unknown gate anchor")),
        };
        if method["loc"]["line"] != anchor.line || method["type"]["qualType"] != signature {
            return Err(fail(format!("source binding drift for {}", anchor.name)));
        }
        let body = &method["inner"][0];
        if body["kind"] != "CompoundStmt"
            || children(method)[1..]
                .iter()
                .any(|n| n["kind"] != "FullComment")
        {
            return Err(fail("expected a single gate method body"));
        }
        let opened = (anchor.name == "try_enter").then_some(&body["inner"][0]["inner"][0]);
        let env = Bindings {
            count,
            stopped,
            opened,
        };
        let mut statements = children(body)
            .iter()
            .map(|s| translate(&env.shape(s)?))
            .collect::<Result<Vec<_>>>()?;
        if anchor.name == "leave" {
            statements.push("finish 1 (literal 0) (literal 0)".into());
        }
        let term = statements
            .into_iter()
            .rev()
            .reduce(|tail, stmt| format!("sequence ({stmt}) ({tail})"))
            .ok_or_else(|| fail("empty gate method"))?;
        terms.insert(anchor.name.clone(), term);
    }
    let effects = super::owner::lower(policy_json, &gate, &templates, header, &mut terms)?;
    Ok((terms, effects))
}
