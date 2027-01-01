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
    using ::std::rethrow_exception;
    using ::std::make_exception_ptr;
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
                let kind = match name {
                    "nullopt" => "VarDecl",
                    "rethrow_exception" => "FunctionDecl",
                    _ => "FunctionTemplateDecl",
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
            if let Some(name @ ("nullopt" | "rethrow_exception")) = decl["name"].as_str() {
                if !decl["id"]
                    .as_str()
                    .is_some_and(|id| bindings.contains(&(name, id)))
                {
                    return Err(fail(format!("unverified std::{name} declaration")));
                }
            }
            if let Some(name @ ("exchange" | "make_optional" | "move" | "make_exception_ptr")) =
                decl["name"].as_str()
            {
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

const READ_CLOSED: &str = "return(call(engaged(stopped(this))))";
const OPENED: &str = "declare(local(not(call(engaged(stopped(this))))))";
const ENTER_IF_OPEN: &str = "if(opened,block(inc(count(this))))";
const RETURN_OPENED: &str = "return(opened)";
const DECREMENT: &str = "dec(count(this))";
const SIGNAL_IF_DRAINED: &str = "if(and(not(nonzero(count(this))),call(engaged(stopped(this)))),block(call(signal(op(arrow,stopped(this))))))";

// The project selects exact statement shapes. Independently check the
// effect on the open and closed paths using the same steps as translation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Provider {
    Counter,
    Attempt,
    Closed,
    Leave,
}

#[derive(Clone, Copy)]
enum Returned {
    Open,
    Closed,
}

#[derive(Default)]
struct Effects {
    saved_open: bool,
    returned: Option<Returned>,
    increments_when_open: usize,
    decrements: usize,
    signals_on_last: bool,
    unsupported: bool,
}

impl Effects {
    fn provider(&self) -> Option<Provider> {
        if self.unsupported {
            return None;
        }
        let no_release = self.decrements == 0 && !self.signals_on_last;
        match self.returned {
            Some(Returned::Open) if no_release && self.increments_when_open == 1 => {
                Some(Provider::Attempt)
            }
            Some(Returned::Closed) if no_release && self.increments_when_open == 0 => {
                Some(Provider::Closed)
            }
            None if self.decrements == 1
                && self.signals_on_last
                && self.increments_when_open == 0 =>
            {
                Some(Provider::Leave)
            }
            _ => None,
        }
    }
}

fn translate(shape: &str, effects: &mut Effects) -> Result<String> {
    if effects.returned.is_some() {
        return Err(fail("unsupported operation after return"));
    }
    let code = match shape {
        "return(count(this))" => {
            effects.unsupported = true;
            format!("finish 1 {COUNT} (literal 0)")
        }
        READ_CLOSED => {
            effects.returned = Some(Returned::Closed);
            format!("finish 1 {TAG} (literal 0)")
        }
        OPENED => {
            effects.saved_open = true;
            format!("write (literal 4) (negate {TAG})")
        }
        ENTER_IF_OPEN => {
            effects.unsupported |= !effects.saved_open;
            effects.increments_when_open += 1;
            format!("branch (cell (literal 4)) (write (literal 16) (add 18446744073709551616 {COUNT} (literal 1))) skip")
        }
        RETURN_OPENED => {
            effects.unsupported |= !effects.saved_open;
            effects.returned = Some(Returned::Open);
            "finish 1 (cell (literal 4)) (literal 0)".into()
        }
        DECREMENT => {
            effects.decrements += 1;
            format!("write (literal 16) (subtract 18446744073709551616 {COUNT} (literal 1))")
        }
        SIGNAL_IF_DRAINED => {
            effects.unsupported |= effects.decrements != 1 || effects.signals_on_last;
            effects.signals_on_last = true;
            format!("branch (select {EMPTY} {TAG} (literal 0)) ({SIGNAL}) skip")
        }
        _ => {
            effects.unsupported = true;
            translate_other(shape)?
        }
    };
    Ok(code)
}

fn translate_other(shape: &str) -> Result<String> {
    let code = match shape {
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

pub(super) struct Lowered {
    pub programs: BTreeMap<String, String>,
    pub effects: super::owner::Effects,
    pub callbacks: Vec<super::owner::Callback>,
}

pub(super) fn lower(
    policy_json: &str,
    cfg: &GateMethodsCheckConfig,
    pilot: &PilotSpec,
    ast: &[u8],
    header: &Path,
) -> Result<Lowered> {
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
    let mut roles = BTreeMap::new();
    let count_id = count["id"]
        .as_str()
        .ok_or_else(|| fail("missing counter declaration ID"))?;
    roles.insert(count_id, (Provider::Counter, Vec::new()));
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
        let shapes = children(body)
            .iter()
            .map(|s| env.shape(s))
            .collect::<Result<Vec<_>>>()?;
        let mut effects = Effects::default();
        let mut statements = shapes
            .iter()
            .map(|s| translate(s, &mut effects))
            .collect::<Result<Vec<_>>>()?;
        if let Some(role) = effects.provider() {
            if !cfg
                .contracts
                .iter()
                .any(|c| c.name == anchor.name && !c.theorems.is_empty())
            {
                return Err(fail("missing provider theorems"));
            }
            let id = method["id"]
                .as_str()
                .ok_or_else(|| fail("missing provider declaration ID"))?;
            roles.insert(id, (role, shapes));
        }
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
    let (effects, callbacks) =
        super::owner::lower(policy_json, &gate, &templates, header, &roles, &mut terms)?;
    #[cfg(test)]
    check_integrity(policy_json, &gate, &templates, header, &roles, &effects);
    Ok(Lowered {
        programs: terms,
        effects,
        callbacks,
    })
}

// Negative checks on the actual extracted inputs. Only the unmodified
// extraction can supply proof evidence. No target source or policy is written.
#[cfg(test)]
fn check_integrity(
    policy_json: &str,
    record: &Value,
    templates: &[Value],
    header: &Path,
    roles: &BTreeMap<&str, (Provider, Vec<String>)>,
    effects: &super::owner::Effects,
) {
    use contracts_verify::ownership::Rule;
    use serde_json::json;
    let policy: Value = serde_json::from_str(policy_json).unwrap();
    let rejected =
        |candidate: &Value, ast: &Value, providers: &BTreeMap<&str, (Provider, Vec<String>)>| {
            super::owner::lower(
                &candidate.to_string(),
                ast,
                templates,
                header,
                providers,
                &mut BTreeMap::new(),
            )
            .is_err()
        };
    assert!(!rejected(&policy, record, roles));
    let mut checks = 0;
    for (line, (rule, _)) in effects {
        let mut omitted = policy.clone();
        omitted["requirements"]
            .as_array_mut()
            .unwrap()
            .retain(|r| r["line"] != *line);
        assert!(
            rejected(&omitted, record, roles),
            "omitted ownership operation {line}"
        );
        for wrong in [
            Value::Null,
            json!(if *rule == Rule::Empty {
                Rule::Copy
            } else {
                Rule::Empty
            }),
        ] {
            let mut changed = policy.clone();
            for r in changed["requirements"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .filter(|r| r["line"] == *line)
            {
                r["rule"] = wrong.clone();
            }
            assert!(
                rejected(&changed, record, roles),
                "incorrect ownership rule {line}"
            );
        }
        let mut changed = record.clone();
        assert_eq!(toggle_exception(&mut changed, *line), 1);
        assert!(
            rejected(&policy, &changed, roles),
            "changed exception specification {line}"
        );
        checks += 4;
    }
    for (key, (role, _)) in roles {
        let mut altered = roles.clone();
        altered.get_mut(key).unwrap().0 = if *role == Provider::Counter {
            Provider::Leave
        } else {
            Provider::Counter
        };
        assert!(
            rejected(&policy, record, &altered),
            "substituted ownership provider"
        );
        checks += 1;
    }
    eprintln!("checked {checks} ownership integrity controls");
}

#[cfg(test)]
fn toggle_exception(node: &mut Value, line: usize) -> usize {
    if node["loc"]["line"] == line && node["isImplicit"] != true && node["mangledName"].is_string()
    {
        let ty = &mut node["type"]["qualType"];
        let old = ty.as_str().unwrap();
        *ty = Value::String(
            old.strip_suffix(" noexcept")
                .map_or_else(|| format!("{old} noexcept"), str::to_owned),
        );
        return 1;
    }
    node.get_mut("inner")
        .and_then(Value::as_array_mut)
        .into_iter()
        .flatten()
        .map(|child| toggle_exception(child, line))
        .sum()
}
