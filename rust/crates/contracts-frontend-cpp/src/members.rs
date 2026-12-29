//! Restricted, side-effect-free member projections. Reject calls, unrelated
//! receivers, volatile reads, implicit narrowing and ambiguous definitions.
use contracts_sidecar::TargetBlock;
use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Predicate {
    Field(String),
    Not(Box<Predicate>),
    And(Box<Predicate>, Box<Predicate>),
    Or(Box<Predicate>, Box<Predicate>),
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Read {
    Field(String),
    Predicate(Predicate),
    Arithmetic {
        left: String,
        op: String,
        right: String,
        width: u32,
    },
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Initial {
    Parameter(usize),
    Zero,
    Bool(bool),
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Member {
    Getter(Read),
    Cleanup {
        callee: String,
        unless_minus_one: Option<String>,
    },
    Constructor {
        parameters: Vec<String>,
        fields: BTreeMap<String, Initial>,
    },
}

pub fn scalar(ty: &str) -> bool {
    matches!(
        ty,
        "bool"
            | "char"
            | "unsigned char"
            | "short"
            | "unsigned short"
            | "int"
            | "unsigned int"
            | "long"
            | "unsigned long"
            | "unsigned long long"
    )
}
fn ty(n: &Value) -> Option<&str> {
    n["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| n["type"]["qualType"].as_str())
}
fn children(n: &Value) -> &[Value] {
    n["inner"].as_array().map(Vec::as_slice).unwrap_or_default()
}
fn one(n: &Value) -> Option<&Value> {
    let [x] = children(n) else { return None };
    Some(x)
}
fn load(n: &Value) -> Option<&Value> {
    if n["kind"] != "ImplicitCastExpr" || n["castKind"] != "LValueToRValue" || !scalar(ty(n)?) {
        return None;
    }
    let value = one(n)?;
    (ty(value)?.trim_start_matches("const ") == ty(n)?).then_some(value)
}
fn field(n: &Value) -> Option<String> {
    let member = load(n)?;
    if member["kind"] != "MemberExpr"
        || member["isArrow"] != true
        || one(member)?["kind"] != "CXXThisExpr"
        || member["referencedMemberDecl"].as_str()?.is_empty()
    {
        return None;
    }
    Some(member["name"].as_str()?.into())
}
// Restrict both operands to total reads of initialized booleans. This
// allows short-circuiting to be erased without hiding effects or traps.
fn predicate(n: &Value) -> Option<Predicate> {
    if ty(n)? != "bool" {
        return None;
    }
    match n["kind"].as_str()? {
        "ImplicitCastExpr" => Some(Predicate::Field(field(n)?)),
        "ParenExpr" => predicate(one(n)?),
        "UnaryOperator" if n["opcode"] == "!" => {
            Some(Predicate::Not(Box::new(predicate(one(n)?)?)))
        }
        "BinaryOperator" => {
            let [a, b] = children(n) else {
                return None;
            };
            let (a, b) = (Box::new(predicate(a)?), Box::new(predicate(b)?));
            match n["opcode"].as_str()? {
                "&&" => Some(Predicate::And(a, b)),
                "||" => Some(Predicate::Or(a, b)),
                _ => None,
            }
        }
        _ => None,
    }
}
fn read(n: &Value) -> Option<Read> {
    match n["kind"].as_str()? {
        "ImplicitCastExpr" => Some(Read::Field(field(n)?)),
        _ if ty(n)? == "bool" => Some(Read::Predicate(predicate(n)?)),
        "BinaryOperator" => {
            let [a, b] = children(n) else { return None };
            let op = n["opcode"].as_str()?;
            if !matches!(op, "+" | "-" | "*") || ty(a)? != ty(n)? || ty(b)? != ty(n)? {
                return None;
            }
            let width = match ty(n)? {
                "unsigned int" => 32,
                "unsigned long" | "unsigned long long" => 64,
                _ => return None,
            };
            Some(Read::Arithmetic {
                left: field(a)?,
                op: op.into(),
                right: field(b)?,
                width,
            })
        }
        _ => None,
    }
}

fn constructor(nodes: &[Value]) -> Option<Member> {
    let (body, initializers) = nodes.split_last()?;
    if body["kind"] != "CompoundStmt" || !children(body).is_empty() {
        return None;
    }
    let mut parameters = Vec::new();
    let mut ids = Vec::new();
    let mut fields = BTreeMap::new();
    for n in initializers {
        match n["kind"].as_str()? {
            "ParmVarDecl" if scalar(ty(n)?) => {
                parameters.push(n["name"].as_str()?.to_owned());
                ids.push(n["id"].as_str()?);
            }
            "CXXCtorInitializer" if n["anyInit"]["kind"] == "FieldDecl" => {
                let f = &n["anyInit"];
                let value = one(n)?;
                if !scalar(ty(f)?) || ty(f)? != ty(value)? {
                    return None;
                }
                let initial = match value["kind"].as_str()? {
                    "CXXBoolLiteralExpr" => Initial::Bool(value["value"].as_bool()?),
                    "IntegerLiteral" if value["value"] == "0" => Initial::Zero,
                    "ImplicitCastExpr"
                        if value["castKind"] == "IntegralCast"
                            && one(value)?["kind"] == "IntegerLiteral"
                            && one(value)?["value"] == "0" =>
                    {
                        Initial::Zero
                    }
                    _ => {
                        let reference = load(value)?;
                        if reference["kind"] != "DeclRefExpr" {
                            return None;
                        }
                        let id = reference["referencedDecl"]["id"].as_str()?;
                        Initial::Parameter(ids.iter().position(|x| *x == id)?)
                    }
                };
                if fields.insert(f["name"].as_str()?.into(), initial).is_some() {
                    return None;
                }
            }
            _ => return None,
        }
    }
    (!fields.is_empty()).then_some(Member::Constructor { parameters, fields })
}

// Only the call event is checked. A destructor may also have implicit
// base and member teardown, which is outside this projection.
fn cleanup(n: &Value) -> Option<Member> {
    let body = one(n)?;
    if body["kind"] != "CompoundStmt" {
        return None;
    }
    let statement = one(body)?;
    if statement["kind"] == "CXXMemberCallExpr" {
        let target = one(statement)?;
        if target["kind"] != "MemberExpr"
            || one(target)?["kind"] != "CXXThisExpr"
            || target["isArrow"] != true
        {
            return None;
        }
        return Some(Member::Cleanup {
            callee: target["name"].as_str()?.into(),
            unless_minus_one: None,
        });
    }
    let [test, then] = children(statement) else {
        return None;
    };
    if statement["kind"] != "IfStmt"
        || test["kind"] != "BinaryOperator"
        || test["opcode"] != "!="
        || then["kind"] != "CompoundStmt"
    {
        return None;
    }
    let [left, right] = children(test) else {
        return None;
    };
    if ty(left)? != "int"
        || right["kind"] != "UnaryOperator"
        || right["opcode"] != "-"
        || ty(right)? != "int"
        || one(right)?["kind"] != "IntegerLiteral"
        || one(right)?["value"] != "1"
    {
        return None;
    }
    let call = one(then)?;
    let [target, arg] = children(call) else {
        return None;
    };
    let reference = one(target)?;
    if call["kind"] != "CallExpr"
        || target["kind"] != "ImplicitCastExpr"
        || target["castKind"] != "FunctionToPointerDecay"
        || reference["kind"] != "DeclRefExpr"
        || reference["referencedDecl"]["kind"] != "FunctionDecl"
        || field(left)? != field(arg)?
        || load(left)?["referencedMemberDecl"] != load(arg)?["referencedMemberDecl"]
    {
        return None;
    }
    Some(Member::Cleanup {
        callee: reference["referencedDecl"]["name"].as_str()?.into(),
        unless_minus_one: Some(field(left)?),
    })
}

fn receiver_matches(n: &Value, record: &str) -> bool {
    if n["kind"] == "CXXThisExpr" {
        return ty(n)
            .is_some_and(|t| t.trim_start_matches("const ").strip_suffix(" *") == Some(record));
    }
    !children(n).is_empty() && children(n).iter().all(|c| receiver_matches(c, record))
}

pub fn lower(block: &TargetBlock, node: &Value) -> Option<Member> {
    if node["isImplicit"] == true
        || (node["kind"] != "CXXMethodDecl" && node["mangledName"].as_str()?.is_empty())
        || node["name"].as_str()? != block.qualified_name.rsplit("::").next()?
        || block.bind.qualifiers.is_static
    {
        return None;
    }
    match node["kind"].as_str()? {
        "CXXMethodDecl" => {
            let mut executable = children(node).iter().filter(|c| c["kind"] != "FullComment");
            let body = executable.next()?;
            if executable.next().is_some() {
                return None;
            }
            let ret = one(body)?;
            let expression = one(ret)?;
            // A non-dependent read in a template definition need not have
            // an emitted symbol. Require the exact qualified receiver there.
            if node["mangledName"].as_str().is_none_or(str::is_empty)
                && !receiver_matches(expression, block.qualified_name.rsplit_once("::")?.0)
            {
                return None;
            }
            let (result, signature) = block.bind.canonical_signature.split_once(" (")?;
            if body["kind"] != "CompoundStmt"
                || ret["kind"] != "ReturnStmt"
                || !signature.starts_with(')')
                || ty(expression)? != result
                || !scalar(result)
            {
                return None;
            }
            Some(Member::Getter(read(expression)?))
        }
        "CXXConstructorDecl" => {
            let nodes = children(node);
            let executable = if nodes.last().is_some_and(|n| n["kind"] == "FullComment") {
                &nodes[..nodes.len() - 1]
            } else {
                nodes
            };
            constructor(executable)
        }
        "CXXDestructorDecl" => cleanup(node),
        _ => None,
    }
}

/// The namespace filter produces a stream of separate JSON objects. Decode
/// one declaration at a time and retain only selected source locations.
pub fn extract(
    root: &std::path::Path,
    ast: &str,
    targets: &[&TargetBlock],
) -> Result<BTreeMap<String, Member>, serde_json::Error> {
    let mut wanted = BTreeMap::new();
    for t in targets {
        let loc = &t.bind.owner;
        if let (Some(col), Some(offset)) = (loc.column, loc.offset) {
            wanted
                .entry((root.join(&loc.file), loc.line as u64, col, offset))
                .and_modify(|slot| *slot = None)
                .or_insert(Some(*t));
        }
    }
    // A cheap file prefilter avoids deserializing unrelated Clang trees.
    // It may only exclude a candidate. Always check the parsed location.
    let mut files = BTreeMap::<_, Vec<_>>::new();
    for (path, _, _, offset) in wanted.keys() {
        files
            .entry(path.as_path())
            .or_default()
            .push(format!("\"offset\": {offset},"));
    }
    let mut found = BTreeMap::new();
    let mut seen = std::collections::BTreeSet::new();
    for part in ast.split_inclusive("\n}\n") {
        let Some((_, rest)) = part.split_once("\"file\": \"") else {
            continue;
        };
        let Some((f, _)) = rest.split_once('"') else {
            continue;
        };
        let Some(offsets) = files.get(std::path::Path::new(f)) else {
            continue;
        };
        if !offsets.iter().any(|s| part.contains(s)) {
            continue;
        }
        let decl: Value = serde_json::from_str(part)?;
        let Some(file) = decl["loc"]["file"].as_str() else {
            continue;
        };
        let path = std::path::Path::new(file);
        if !path.starts_with(root) {
            continue;
        }
        let mut stack = vec![&decl];
        while let Some(n) = stack.pop() {
            let loc = &n["loc"];
            if loc["file"].as_str().is_some_and(|f| f != file) {
                continue;
            }
            if matches!(
                n["kind"].as_str(),
                Some("CXXMethodDecl" | "CXXConstructorDecl" | "CXXDestructorDecl")
            ) {
                if let (Some(line), Some(col), Some(offset)) = (
                    loc["line"].as_u64(),
                    loc["col"].as_u64(),
                    loc["offset"].as_u64(),
                ) {
                    if let Some(Some(block)) = wanted.get(&(path.to_owned(), line, col, offset)) {
                        let id = &block.bind.id;
                        if !seen.insert(id.clone()) {
                            found.remove(id);
                        } else if let Some(member) = lower(block, n) {
                            found.insert(id.clone(), member);
                        }
                    }
                }
            } else {
                stack.extend(children(n));
            }
        }
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn booleans_reject_effectful_rhs_and_unrelated_receivers() {
        let value = json!({"kind":"ImplicitCastExpr","type":{"qualType":"bool"},"castKind":"LValueToRValue",
            "inner":[{"kind":"MemberExpr","type":{"qualType":"const bool"},"isArrow":true,
            "name":"valid","referencedMemberDecl":"id","inner":[{"kind":"CXXThisExpr","type":{"qualType":"const packet *"}}]}]});
        let mut test = json!({"kind":"BinaryOperator","type":{"qualType":"bool"},"opcode":"||","inner":[value,value]});
        assert!(matches!(predicate(&test), Some(Predicate::Or(..))));
        assert!(receiver_matches(&test, "packet"));
        assert!(!receiver_matches(&test, "other"));
        test["inner"][1]["kind"] = json!("CallExpr");
        assert!(predicate(&test).is_none());
    }
    #[test]
    fn cleanup_checks_the_receiver_and_rejects_extra_calls() {
        let mut body = json!({"inner":[{"kind":"CompoundStmt","inner":[
            {"kind":"CXXMemberCallExpr","inner":[{"kind":"MemberExpr","name":"release","isArrow":true,"inner":[{"kind":"CXXThisExpr"}]}]}
        ]}]});
        assert_eq!(
            cleanup(&body),
            Some(Member::Cleanup {
                callee: "release".into(),
                unless_minus_one: None
            })
        );
        let calls = body["inner"][0]["inner"].as_array_mut().unwrap();
        calls.push(calls[0].clone());
        assert!(cleanup(&body).is_none());
        body["inner"][0]["inner"].as_array_mut().unwrap().pop();
        body["inner"][0]["inner"][0]["inner"][0]["inner"][0]["kind"] = json!("DeclRefExpr");
        assert!(cleanup(&body).is_none());
    }

    #[test]
    fn reads_require_this_and_no_conversion_or_effects() {
        let mut x = json!({"kind":"ImplicitCastExpr","castKind":"LValueToRValue","type":{"qualType":"unsigned int"},"inner":[{"kind":"MemberExpr","name":"bits","referencedMemberDecl":"id","type":{"qualType":"const unsigned int"},"isArrow":true,"inner":[{"kind":"CXXThisExpr"}]}]});
        assert_eq!(read(&x), Some(Read::Field("bits".into())));
        for (path, value) in [
            ("/inner/0/type/qualType", "volatile unsigned int"),
            ("/inner/0/inner/0/kind", "CallExpr"),
            ("/castKind", "IntegralCast"),
        ] {
            let mut y = x.clone();
            *y.pointer_mut(path).unwrap() = json!(value);
            assert!(read(&y).is_none());
        }
        x["inner"]
            .as_array_mut()
            .unwrap()
            .push(json!({"kind":"ExprWithCleanups"}));
        assert!(read(&x).is_none());
    }
}
