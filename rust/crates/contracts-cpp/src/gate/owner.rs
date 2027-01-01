//! Reviewed structural translation of the holder operations. Debug hooks
//! have no ownership effect under the explicit intrusive-list premise.
use super::{fail, lower::Provider, Result};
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
    provider_shapes: ProviderShapes,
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
struct ProviderShapes {
    attempt: Vec<String>,
    leave: Vec<String>,
    closed: Vec<String>,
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

fn inner(n: &Value) -> &[Value] {
    n["inner"].as_array().map(Vec::as_slice).unwrap_or_default()
}

fn peel(mut n: &Value) -> &Value {
    while let [child] = inner(n) {
        match n["kind"].as_str() {
            Some("ImplicitCastExpr" | "CXXFunctionalCastExpr")
                if matches!(
                    n["castKind"].as_str(),
                    Some(
                        "LValueToRValue"
                            | "NoOp"
                            | "NullToPointer"
                            | "FunctionToPointerDecay"
                            | "BuiltinFnToFnPtr"
                            | "ConstructorConversion"
                            | "UncheckedDerivedToBase"
                    )
                ) => {}
            Some(
                "ExprWithCleanups"
                | "MaterializeTemporaryExpr"
                | "CXXBindTemporaryExpr"
                | "ParenExpr",
            ) => (),
            _ => break,
        }
        n = child;
    }
    n
}

fn is_this(n: &Value) -> bool {
    peel(n)["kind"] == "CXXThisExpr"
}

fn unary(n: &Value, op: &str) -> bool {
    n["kind"] == "UnaryOperator" && n["opcode"] == op && inner(n).len() == 1
}

fn deref_this(n: &Value) -> bool {
    unary(n, "*") && is_this(&n["inner"][0])
}

fn refers_to(n: &Value, var: &Value) -> bool {
    let n = peel(n);
    n["kind"] == "DeclRefExpr" && var["id"].is_string() && n["referencedDecl"]["id"] == var["id"]
}

fn member(n: &Value, name: &str) -> bool {
    let n = peel(n);
    n["kind"] == "MemberExpr" && n["name"] == name && inner(n).len() == 1
}

fn receiver(n: &Value) -> &Value {
    peel(&n["inner"][0]["inner"][0])
}

fn call(n: &Value, name: &str) -> bool {
    n["kind"] == "CXXMemberCallExpr" && inner(n).len() == 1 && member(&n["inner"][0], name)
}

fn this_call(n: &Value, name: &str) -> bool {
    call(n, name) && is_this(receiver(n))
}

// lower::check_standard_calls checks each template ID against the resolved
// global std declarations before any ownership effects are translated.
fn standard_call(n: &Value, name: &str, arity: usize) -> bool {
    let function = peel(&n["inner"][0]);
    n["kind"] == "CallExpr"
        && inner(n).len() == arity + 1
        && function["kind"] == "DeclRefExpr"
        && function["referencedDecl"]["name"] == name
}

fn local(n: &Value) -> Result<&Value> {
    let var = &n["inner"][0];
    if n["kind"] != "DeclStmt"
        || inner(n).len() != 1
        || var["kind"] != "VarDecl"
        || var["init"] != "c"
        || var.get("storageClass").is_some()
        || inner(var).len() != 1
    {
        return Err(fail("unsupported ownership local"));
    }
    Ok(var)
}

fn branch(n: &Value, declaration: bool) -> Result<(&Value, &[Value])> {
    let count = if declaration { 3 } else { 2 };
    let items = inner(n);
    if n["kind"] != "IfStmt"
        || n["hasElse"] == true
        || n["hasInit"] == true
        || (n["hasVar"] == true) != declaration
        || items.len() != count
        || items[count - 1]["kind"] != "CompoundStmt"
    {
        return Err(fail("unsupported ownership branch"));
    }
    Ok((&items[count - 2], inner(&items[count - 1])))
}

fn pointer_guard(n: &Value) -> Result<&Value> {
    if n["kind"] != "ImplicitCastExpr" || n["castKind"] != "PointerToBoolean" || inner(n).len() != 1
    {
        return Err(fail("unsupported ownership pointer guard"));
    }
    Ok(peel(&n["inner"][0]))
}

fn returned(n: &Value) -> Result<&Value> {
    if n["kind"] != "ReturnStmt" || inner(n).len() != 1 {
        return Err(fail("unsupported ownership return"));
    }
    Ok(peel(&n["inner"][0]))
}

fn check_throw(gate: &Value, name: &str) -> Result<()> {
    let method = super::lower::unique(gate, "CXXMethodDecl", name)?;
    let [body, attr] = children(method).collect::<Vec<_>>()[..] else {
        return Err(fail("missing non-returning exception provider"));
    };
    let rethrow = peel(&body["inner"][0]);
    let call = peel(&rethrow["inner"][1]);
    let member = &call["inner"][0];
    let factory_name = member["name"]
        .as_str()
        .ok_or_else(|| fail("missing exception factory"))?;
    let factory = super::lower::unique(gate, "CXXMethodDecl", factory_name)?;
    if method["type"]["qualType"] != "void () const"
        || attr["kind"] != "CXX11NoReturnAttr"
        || body["kind"] != "CompoundStmt"
        || inner(body).len() != 1
        || !standard_call(rethrow, "rethrow_exception", 1)
        || !this_call(call, factory_name)
        || member["referencedMemberDecl"] != factory["id"]
        || factory["type"]["qualType"] != "std::exception_ptr () const"
    {
        return Err(fail("unsupported ownership exception provider"));
    }
    let block = &factory["inner"][0];
    if block["kind"] != "CompoundStmt" || inner(block).len() != 1 {
        return Err(fail("unsupported exception factory body"));
    }
    let make = returned(&block["inner"][0])?;
    let exception = peel(&make["inner"][1]);
    if !standard_call(make, "make_exception_ptr", 1)
        || exception["kind"] != "CXXTemporaryObjectExpr"
        || !inner(exception).is_empty()
    {
        return Err(fail("unsupported exception construction"));
    }
    Ok(())
}

impl Policy {
    // A policy may select the shape of a helper, but cannot remove its proof or
    // redirect a call to a different declaration with the same spelling.
    fn validate_bindings(
        &self,
        gate: &Value,
        holder: &Value,
        templates: &[Value],
        selected: &BTreeMap<usize, (&Value, Option<Rule>)>,
        roles: &BTreeMap<&str, (Provider, Vec<String>)>,
    ) -> Result<()> {
        let mut bindings = BTreeMap::new();
        let mut bind = |record: &Value, kind: &str, name: &str, expected: Option<Rule>| {
            let decl = super::lower::unique(record, kind, name)?;
            let id = decl["id"]
                .as_str()
                .ok_or_else(|| fail("missing declaration ID"))?;
            if bindings.insert(name.to_owned(), id.to_owned()).is_some() {
                return Err(fail(format!("ambiguous ownership role {name}")));
            }
            if let Some(expected) = expected {
                let rule = selected.get(&line_of(decl)?).and_then(|(_, rule)| *rule);
                if rule != Some(expected) {
                    return Err(fail(format!(
                        "missing or incorrect ownership rule for {name}"
                    )));
                }
            }
            Ok(())
        };
        bind(holder, "FieldDecl", &self.pointer, None)?;
        bind(gate, "CXXMethodDecl", &self.acquire, Some(Rule::Acquire))?;
        bind(holder, "CXXMethodDecl", &self.detach, Some(Rule::Detach))?;
        bind(holder, "CXXMethodDecl", &self.release, Some(Rule::Release))?;
        for hook in &self.debug_hooks {
            bind(holder, "CXXMethodDecl", hook, Some(Rule::Preserve))?;
        }
        bind(gate, "CXXMethodDecl", &self.throw_closed, None)?;
        let providers = [
            ("FieldDecl", &self.counter, Provider::Counter),
            ("CXXMethodDecl", &self.attempt, Provider::Attempt),
            ("CXXMethodDecl", &self.leave, Provider::Leave),
            ("CXXMethodDecl", &self.closed, Provider::Closed),
        ];
        for (kind, name, _) in providers {
            bind(gate, kind, name, None)?;
        }
        for (_, name, role) in providers {
            let expected: &[String] = match role {
                Provider::Counter => &[],
                Provider::Attempt => &self.provider_shapes.attempt,
                Provider::Leave => &self.provider_shapes.leave,
                Provider::Closed => &self.provider_shapes.closed,
            };
            if !roles
                .get(bindings[name].as_str())
                .is_some_and(|(observed, shapes)| *observed == role && shapes == expected)
            {
                return Err(fail(format!("incorrect ownership provider for {name}")));
            }
        }
        let acquire = super::lower::unique(gate, "CXXMethodDecl", &self.acquire)?;
        if acquire["type"]["qualType"] != "void ()" {
            return Err(fail("unsupported acquisition signature"));
        }
        check_throw(gate, &self.throw_closed)?;

        // Derive the coverage obligation from explicit owner operations and
        // factories in the live AST, including the constructor used by factories.
        let operations = children(holder).filter(|n| {
            n["isImplicit"] != true
                && matches!(
                    n["kind"].as_str(),
                    Some("CXXConstructorDecl" | "CXXMethodDecl" | "CXXDestructorDecl")
                )
        });
        let optional = format!("std::optional<{}>", self.record);
        let factories = children(gate).filter(|n| {
            n["kind"] == "CXXMethodDecl"
                && n["type"]["qualType"]
                    .as_str()
                    .and_then(|ty| ty.split_once(" ("))
                    .is_some_and(|(result, _)| result == self.record || result == optional)
        });
        for node in operations.chain(factories).chain(templates) {
            if !selected.contains_key(&line_of(node)?) {
                return Err(fail(format!(
                    "missing ownership requirement for {}",
                    node["name"]
                )));
            }
        }
        for (node, rule) in selected.values() {
            if rule.is_some() {
                validate_references(node, &bindings)?;
            }
        }
        Ok(())
    }

    fn own_pointer(&self, n: &Value) -> bool {
        member(n, &self.pointer) && is_this(&peel(n)["inner"][0])
    }

    fn debug_call(&self, n: &Value) -> bool {
        self.debug_hooks.iter().any(|name| this_call(n, name))
    }

    // The only operations abstracted by the debug-list premise are an empty
    // hook, a call on the debug field, or inserting *this via the live pointer.
    fn debug_body(&self, body: &[Value]) -> Result<()> {
        let valid = match body {
            [] => true,
            [n] if n["kind"] == "CXXMemberCallExpr" => {
                inner(n).len() == 1
                    && member(receiver(n), &self.debug_field)
                    && is_this(&receiver(n)["inner"][0])
            }
            [n] => {
                let (test, statements) = branch(n, false)?;
                let [insert] = statements else {
                    return Err(fail("unsupported debug hook body"));
                };
                let list = receiver(insert);
                self.own_pointer(pointer_guard(test)?)
                    && insert["kind"] == "CXXMemberCallExpr"
                    && inner(insert).len() == 2
                    && deref_this(&insert["inner"][1])
                    && list["kind"] == "MemberExpr"
                    && list["name"] != self.counter
                    && self.own_pointer(&list["inner"][0])
            }
            _ => false,
        };
        if !valid {
            return Err(fail("unsupported debug hook body"));
        }
        Ok(())
    }

    fn transfer(&self, expr: &Value, peer: &Value, actions: &mut Vec<Action>) -> Result<bool> {
        let rhs = peel(expr);
        if peer["type"]["qualType"] == format!("const {} &", self.record)
            && member(rhs, &self.pointer)
            && refers_to(&rhs["inner"][0], peer)
        {
            actions.push(Action::CopyPeer);
            Ok(false)
        } else if peer["type"]["qualType"] == format!("{} &&", self.record)
            && call(rhs, &self.detach)
            && standard_call(receiver(rhs), "move", 1)
            && refers_to(&receiver(rhs)["inner"][1], peer)
        {
            actions.extend([Action::CopyPeer, Action::ClearPeer]);
            Ok(true)
        } else {
            Err(fail("unsupported ownership transfer"))
        }
    }

    fn finish_transfer(&self, stmt: &Value, moved: bool, actions: &mut Vec<Action>) -> Result<()> {
        if moved {
            if !self.debug_call(stmt) {
                return Err(fail("unsupported move hook"));
            }
        } else {
            let (test, body) = branch(stmt, false)?;
            let [inc, hook] = body else {
                return Err(fail("unsupported retain body"));
            };
            let counter = &inc["inner"][0];
            if !self.own_pointer(pointer_guard(test)?)
                || !unary(inc, "++")
                || !member(counter, &self.counter)
                || !self.own_pointer(&peel(counter)["inner"][0])
                || !self.debug_call(hook)
            {
                return Err(fail("unsupported retain operands"));
            }
            actions.push(Action::Retain);
        }
        Ok(())
    }

    fn assignment(&self, param: &Value, body: &[Value], actions: &mut Vec<Action>) -> Result<Rule> {
        let [guard, ret] = body else {
            return Err(fail("unsupported assignment body"));
        };
        let (test, statements) = branch(guard, false)?;
        if test["kind"] != "BinaryOperator"
            || test["opcode"] != "!="
            || inner(test).len() != 2
            || !deref_this(returned(ret)?)
        {
            return Err(fail("unsupported assignment guard or return"));
        }
        let lhs = peel(&test["inner"][0]);
        let rhs = peel(&test["inner"][1]);
        let move_guard = unary(lhs, "&") && refers_to(&lhs["inner"][0], param) && is_this(rhs);
        if move_guard {
            actions.push(Action::UnlessSelf);
        } else if member(lhs, &self.pointer)
            && refers_to(&lhs["inner"][0], param)
            && self.own_pointer(rhs)
        {
            actions.push(Action::IfDifferent);
        } else {
            return Err(fail("unsupported assignment operands"));
        }
        let [release, assign, hook] = statements else {
            return Err(fail("unsupported guarded assignment"));
        };
        if !this_call(release, &self.release)
            || assign["kind"] != "BinaryOperator"
            || assign["opcode"] != "="
            || inner(assign).len() != 2
            || !self.own_pointer(&assign["inner"][0])
        {
            return Err(fail("unsupported assignment destination"));
        }
        actions.extend([Action::Save, Action::Clear, Action::LeaveSaved]);
        let moved = self.transfer(&assign["inner"][1], param, actions)?;
        if moved != move_guard {
            return Err(fail("assignment guard does not match transfer"));
        }
        self.finish_transfer(hook, moved, actions)?;
        Ok(if moved {
            Rule::MoveAssign
        } else {
            Rule::CopyAssign
        })
    }

    // Accept only whole method bodies. A projection of a guard is sound only
    // when every statement under it and both of its continuations are known.
    fn visit(&self, node: &Value, actions: &mut Vec<Action>) -> Result<Rule> {
        use Action::*;
        let mut parts = children(node).collect::<Vec<_>>();
        let block = parts
            .pop()
            .filter(|n| n["kind"] == "CompoundStmt")
            .ok_or_else(|| fail("missing ownership method body"))?;
        let body = inner(block);
        let name = node["name"]
            .as_str()
            .ok_or_else(|| fail("missing operation name"))?;
        let param = if parts
            .first()
            .is_some_and(|n| n["kind"] == "ParmVarDecl" && inner(n).is_empty())
        {
            Some(parts.remove(0))
        } else {
            None
        };
        if node["kind"] == "CXXConstructorDecl" {
            let init = parts
                .first()
                .ok_or_else(|| fail("missing pointer initializer"))?;
            if init["kind"] != "CXXCtorInitializer"
                || init["anyInit"]["name"] != self.pointer
                || inner(init).len() != 1
                || parts.len() > 2
            {
                return Err(fail("unsupported pointer initializer"));
            }
            if let Some(debug) = parts.get(1) {
                let expr = &debug["inner"][0];
                if debug["kind"] != "CXXCtorInitializer"
                    || debug["anyInit"]["name"] != self.debug_field
                    || inner(debug).len() != 1
                    || expr["kind"] != "CXXConstructExpr"
                    || !inner(expr).is_empty()
                {
                    return Err(fail("unsupported debug initializer"));
                }
            }
            let rhs = peel(&init["inner"][0]);
            return match (param, body) {
                (None, []) if rhs["kind"] == "CXXNullPtrLiteralExpr" => {
                    actions.push(Clear);
                    Ok(Rule::Empty)
                }
                (Some(p), [acquire, hook])
                    if unary(rhs, "&")
                        && p["type"]["qualType"]
                            .as_str()
                            .is_some_and(|ty| ty.ends_with(" &"))
                        && refers_to(&rhs["inner"][0], p)
                        && call(acquire, &self.acquire)
                        && self.own_pointer(receiver(acquire))
                        && self.debug_call(hook) =>
                {
                    let ty = p["type"]["qualType"].as_str().unwrap_or_default();
                    if node["type"]["qualType"] != format!("void ({ty})") {
                        return Err(fail("unsupported throwing constructor signature"));
                    }
                    actions.extend([ThrowIfClosed, Enter]);
                    Ok(Rule::Acquire)
                }
                (Some(p), [stmt]) => {
                    let moved = self.transfer(rhs, p, actions)?;
                    self.finish_transfer(stmt, moved, actions)?;
                    Ok(if moved { Rule::Move } else { Rule::Copy })
                }
                _ => Err(fail("unsupported ownership constructor")),
            };
        }
        if !parts.is_empty() {
            return Err(fail("unsupported ownership declaration"));
        }
        if let Some(p) = param {
            if name != "operator=" {
                return Err(fail("unsupported ownership parameter"));
            }
            return self.assignment(p, body, actions);
        }
        if self.debug_hooks.iter().any(|h| h == name) {
            self.debug_body(body)?;
            return Ok(Rule::Preserve);
        }
        let observed = match body {
            [stmt] if name == self.acquire => {
                let (test, then) = branch(stmt, false)?;
                if !unary(test, "!")
                    || !this_call(&test["inner"][0], &self.attempt)
                    || !matches!(then, [throw] if this_call(throw, &self.throw_closed))
                {
                    return Err(fail("unsupported acquisition guard"));
                }
                actions.extend([ThrowIfClosed, Enter]);
                Rule::Acquire
            }
            [stmt] if name == self.release => {
                let (test, then) = branch(stmt, true)?;
                let var = local(&stmt["inner"][0])?;
                if !this_call(&var["inner"][0], &self.detach)
                    || !refers_to(pointer_guard(test)?, var)
                    || !matches!(then, [leave] if call(leave, &self.leave) && refers_to(receiver(leave), var))
                {
                    return Err(fail("unsupported release guard"));
                }
                actions.extend([Save, Clear, LeaveSaved]);
                Rule::Release
            }
            [decl, guard, ret] if name == self.detach => {
                let var = local(decl)?;
                let exchange = peel(&var["inner"][0]);
                let (test, then) = branch(guard, false)?;
                if !standard_call(exchange, "exchange", 2)
                    || !self.own_pointer(&exchange["inner"][1])
                    || peel(&exchange["inner"][2])["kind"] != "CXXNullPtrLiteralExpr"
                    || !refers_to(pointer_guard(test)?, var)
                    || !matches!(then, [hook] if self.debug_call(hook))
                    || !refers_to(returned(ret)?, var)
                {
                    return Err(fail("unsupported detach operation"));
                }
                actions.extend([Save, Clear]);
                Rule::Detach
            }
            [release]
                if node["kind"] == "CXXDestructorDecl" && this_call(release, &self.release) =>
            {
                actions.extend([Save, Clear, LeaveSaved]);
                Rule::Release
            }
            [ret] if node["kind"] == "CXXMethodDecl" => {
                let value = returned(ret)?;
                let first = &value["inner"][0];
                let empty = peel(&value["inner"][1]);
                let create = peel(&value["inner"][2]);
                if value["kind"] == "CXXConstructExpr"
                    && value["type"]["qualType"] == self.record
                    && inner(value).len() == 1
                    && deref_this(first)
                {
                    if node["type"]["qualType"] != format!("{} ()", self.record) {
                        return Err(fail("unsupported throwing factory signature"));
                    }
                    actions.extend([ThrowIfClosed, Enter]);
                    Rule::Acquire
                } else if value["kind"] == "ConditionalOperator"
                    && inner(value).len() == 3
                    && this_call(first, &self.closed)
                    && empty["kind"] == "CXXConstructExpr"
                    && empty["ctorType"]["qualType"] == "void (nullopt_t) noexcept"
                    && inner(empty).len() == 1
                    && empty["inner"][0]["kind"] == "CXXConstructExpr"
                    && inner(&empty["inner"][0]).len() == 1
                    && empty["inner"][0]["inner"][0]["kind"] == "DeclRefExpr"
                    && empty["inner"][0]["inner"][0]["referencedDecl"]["name"] == "nullopt"
                    && standard_call(create, "make_optional", 1)
                    && deref_this(&create["inner"][1])
                {
                    actions.extend([IfOpen, Enter]);
                    Rule::TryAcquire
                } else {
                    return Err(fail("unsupported ownership factory"));
                }
            }
            _ => return Err(fail("unsupported ownership operation")),
        };
        Ok(observed)
    }
}

fn line_of(node: &Value) -> Result<usize> {
    node["loc"]["line"]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| fail("missing ownership declaration line"))
}

fn validate_references(node: &Value, bindings: &BTreeMap<String, String>) -> Result<()> {
    if node["kind"] == "MemberExpr" {
        if let Some(id) = node["name"].as_str().and_then(|name| bindings.get(name)) {
            if node["referencedMemberDecl"] != *id {
                return Err(fail(format!(
                    "ownership declaration mismatch for {}",
                    node["name"]
                )));
            }
        }
    }
    for child in children(node) {
        validate_references(child, bindings)?;
    }
    Ok(())
}

pub(super) fn children(n: &Value) -> impl Iterator<Item = &Value> {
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

pub(super) struct Callback {
    pub location: Value,
    pub transfers: Vec<usize>,
}

fn contains_node(n: &Value, matches: &impl Fn(&Value) -> bool) -> bool {
    matches(n) || children(n).any(|child| contains_node(child, matches))
}

// Connect each reviewed wrapper to the transfers used by its live definition.
// A wrapper taking an existing resource does not establish acquisition.
fn callback_links(
    selected: &BTreeMap<usize, (&Value, Option<Rule>)>,
    templates: &[Value],
) -> Result<Vec<Callback>> {
    let calls = |node: &Value, decl: &Value| {
        decl["id"].is_string()
            && contains_node(node, &|v| {
                v["kind"] == "MemberExpr" && v["referencedMemberDecl"] == decl["id"]
            })
    };
    let unique = |kind: &str, rule| {
        let mut found = selected.iter().filter(|(_, (n, r))| {
            n["kind"] == kind
                && *r == Some(rule)
                && (rule != Rule::Acquire || templates.iter().any(|t| calls(t, n)))
        });
        match (found.next(), found.next()) {
            (Some((&line, (node, _))), None) => Ok((line, *node)),
            _ => Err(fail(format!(
                "missing or ambiguous callback transfer {rule:?}"
            ))),
        }
    };
    let (moved, _) = unique("CXXConstructorDecl", Rule::Move)?;
    let (released, _) = unique("CXXDestructorDecl", Rule::Release)?;
    let (acquired, factory) = unique("CXXMethodDecl", Rule::Acquire)?;
    let mut callbacks = templates
        .iter()
        .filter(|n| contains_node(n, &|v| v["kind"] == "LambdaExpr"));
    let callback = callbacks
        .next()
        .ok_or_else(|| fail("missing callback capture"))?;
    if callbacks.next().is_some() || !callback["id"].is_string() || !factory["id"].is_string() {
        return Err(fail("ambiguous callback capture or missing declaration ID"));
    }
    templates
        .iter()
        .map(|node| {
            let mut transfers = vec![];
            let calls_factory = calls(node, factory);
            if node["id"] != callback["id"] {
                if !calls_factory
                    || !contains_node(node, &|v| {
                        v["kind"] == "UnresolvedLookupExpr"
                            && v["lookups"]
                                .as_array()
                                .is_some_and(|xs| xs.len() == 1 && xs[0]["id"] == callback["id"])
                    })
                {
                    return Err(fail("missing callback or acquisition edge"));
                }
                transfers.push(acquired);
            } else if calls_factory {
                return Err(fail("unexpected acquisition in capture"));
            }
            transfers.extend([moved, released]);
            Ok(Callback {
                location: node["loc"].clone(),
                transfers,
            })
        })
        .collect()
}

pub(super) fn lower(
    policy_json: &str,
    gate: &Value,
    templates: &[Value],
    header: &Path,
    roles: &BTreeMap<&str, (Provider, Vec<String>)>,
    terms: &mut BTreeMap<String, String>,
) -> Result<(Effects, Vec<Callback>)> {
    let policy: Policy = serde_json::from_str(policy_json)?;
    let holder = children(gate)
        .find(|n| n["name"] == policy.record && n["completeDefinition"] == true)
        .ok_or_else(|| fail("missing ownership record"))?;
    let debug =
        children(holder).any(|n| n["kind"] == "FieldDecl" && n["name"] == policy.debug_field);
    let mut selected = BTreeMap::new();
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
        if req.rule.is_none() != (node["kind"] == "FunctionTemplateDecl") {
            return Err(fail(format!("invalid ownership rule at {line}")));
        }
        if selected.insert(line, (*node, req.rule)).is_some() {
            return Err(fail("duplicate ownership requirement"));
        }
    }
    policy.validate_bindings(gate, holder, templates, &selected, roles)?;
    let callbacks = callback_links(&selected, templates)?;
    let mut effects = Effects::new();
    for (line, (node, rule)) in selected {
        if let Some(rule) = rule {
            let mut actions = vec![];
            if policy.visit(node, &mut actions)? != rule {
                return Err(fail(format!(
                    "ownership rule disagrees with operation at {line}"
                )));
            }
            // Only acquisition models an exceptional exit. Other operations
            // cannot reuse the transfer proof if they can unwind.
            let signature = node["type"]["qualType"]
                .as_str()
                .ok_or_else(|| fail("missing ownership signature"))?;
            if signature.ends_with(" noexcept") == (rule == Rule::Acquire) {
                return Err(fail(format!(
                    "unsupported ownership exception specification at {line}"
                )));
            }
            terms.insert(format!("owner_{line}"), ownership::lower(&actions));
            effects.insert(line, (rule, actions));
        }
    }
    if effects.is_empty() {
        return Err(fail("empty ownership requirements"));
    }
    Ok((effects, callbacks))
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
