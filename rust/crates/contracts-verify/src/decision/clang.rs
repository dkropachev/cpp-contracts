//! Lower a single-expression, non-virtual instance method on an unsigned
//! octet field. Resolve field and enum references within one Clang dump.
use super::{Expr, Rule};
use contracts_sidecar::{BinaryOp, TargetBlock};
use serde_json::Value;
use std::{collections::BTreeMap, path::Path};

fn children(n: &Value) -> &[Value] {
    n["inner"].as_array().map(Vec::as_slice).unwrap_or_default()
}
fn one(n: &Value) -> Option<&Value> {
    let [a] = children(n) else { return None };
    Some(a)
}
fn ty(n: &Value) -> Option<&str> {
    n["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| n["type"]["qualType"].as_str())
}
fn literal(n: &Value) -> Option<u8> {
    n["value"].as_str()?.parse().ok()
}
struct Context<'a> {
    receiver: &'a str,
    field_id: &'a str,
    constants: BTreeMap<&'a str, u8>,
}

impl Context<'_> {
    fn expression(&self, n: &Value) -> Option<Expr> {
        use BinaryOp::*;
        let lower = |child| self.expression(child);
        match n["kind"].as_str()? {
            "ParenExpr" => lower(one(n)?),
            "ConditionalOperator" if ty(n)? == "bool" => {
                let [test, yes, no] = children(n) else {
                    return None;
                };
                Some(Expr::Select(
                    Box::new(lower(test)?),
                    Box::new(lower(yes)?),
                    Box::new(lower(no)?),
                ))
            }
            "UnaryOperator" if n["opcode"] == "!" => Some(Expr::Not(Box::new(lower(one(n)?)?))),
            "IntegerLiteral" if ty(n)? == "int" => Some(Expr::Value(literal(n)?.into())),
            "CXXBoolLiteralExpr" => Some(Expr::Value(n["value"].as_bool()?.into())),
            "ImplicitCastExpr" => {
                let v = one(n)?;
                match (n["castKind"].as_str()?, ty(n)?) {
                    ("IntegralCast", "int") => lower(v),
                    ("IntegralToBoolean", "bool") => Expr::binary(Ne, lower(v)?, Expr::Value(0)),
                    ("LValueToRValue", "unsigned char")
                        if v["kind"] == "MemberExpr"
                            && v["referencedMemberDecl"] == self.field_id
                            && v["isArrow"] == true
                            && ty(v)?.trim_start_matches("const ") == "unsigned char"
                            && one(v)?["kind"] == "CXXThisExpr"
                            && ty(one(v)?)?
                                .trim_start_matches("const ")
                                .strip_suffix(" *")?
                                == self.receiver =>
                    {
                        Some(Expr::Field)
                    }
                    _ => None,
                }
            }
            "DeclRefExpr" if n["referencedDecl"]["kind"] == "EnumConstantDecl" => Some(
                Expr::Value((*self.constants.get(n["referencedDecl"]["id"].as_str()?)?).into()),
            ),
            "BinaryOperator" => {
                let [a, b] = children(n) else { return None };
                let op = match n["opcode"].as_str()? {
                    "==" => Eq,
                    "!=" => Ne,
                    "<" => Lt,
                    "<=" => Le,
                    ">" => Gt,
                    ">=" => Ge,
                    "&&" => And,
                    "||" => Or,
                    "&" if ty(n)? == "int" => BitAnd,
                    _ => return None,
                };
                Expr::binary(op, lower(a)?, lower(b)?)
            }
            _ => None,
        }
    }
}

fn namespace(n: &Value, header: &Path, t: &TargetBlock, rule: &Rule) -> Option<Expr> {
    let (receiver, method) = t.qualified_name.rsplit_once("::")?;
    let (namespace, record) = receiver.rsplit_once("::")?;
    if n["kind"] != "NamespaceDecl"
        || n["name"] != namespace.rsplit("::").next()?
        || Path::new(n["loc"]["file"].as_str()?) != header
    {
        return None;
    }
    let mut constants = BTreeMap::new();
    for d in children(n).iter().filter(|d| d["kind"] == "EnumDecl") {
        for enumerator in children(d)
            .iter()
            .filter(|e| e["kind"] == "EnumConstantDecl")
        {
            let Some(init) = one(enumerator) else {
                continue;
            };
            let init = if init["castKind"] == "IntegralCast" {
                one(init)?
            } else {
                init
            };
            if init["kind"] == "ConstantExpr" {
                if let Some(value) = literal(init) {
                    constants.insert(enumerator["id"].as_str()?, value);
                }
            }
        }
    }
    let mut records = children(n).iter().filter(|d| {
        d["kind"] == "CXXRecordDecl" && d["name"] == record && d["completeDefinition"] == true
    });
    let r = records.next()?;
    if records.next().is_some() || r["tagUsed"] == "union" {
        return None;
    }
    let mut fields = children(r)
        .iter()
        .filter(|f| f["kind"] == "FieldDecl" && f["name"] == rule.field);
    let field = fields.next()?;
    if fields.next().is_some() || ty(field) != Some("unsigned char") {
        return None;
    }
    let bits = if field["isBitfield"] == true {
        let size = one(field)?;
        if size["kind"] != "ConstantExpr" {
            return None;
        }
        literal(size)?
    } else {
        8
    };
    if rule.bits != bits {
        return None;
    }
    let ctx = Context {
        receiver,
        field_id: field["id"].as_str()?,
        constants,
    };
    let loc = &t.bind.owner;
    let mut methods = children(r).iter().filter(|f| {
        f["kind"] == "CXXMethodDecl"
            && f["name"] == method
            && f["loc"]["line"] == loc.line
            && f["loc"]["col"].as_u64() == loc.column
            && f["loc"]["offset"].as_u64() == loc.offset
    });
    let m = methods.next()?;
    if loc.column.is_none()
        || loc.offset.is_none()
        || methods.next().is_some()
        || m["virtual"] == true
        || m["isImplicit"] == true
        || m["storageClass"] == "static"
        || !matches!(
            ty(m)?,
            "bool ()" | "bool () const" | "bool () noexcept" | "bool () const noexcept"
        )
        || ty(m)? != t.bind.canonical_signature
    {
        return None;
    }
    for elem in [r, m] {
        if let Some(path) = elem["loc"]["file"].as_str() {
            if Path::new(path) != header {
                return None;
            }
        }
    }
    let body = one(m)?;
    let ret = one(body)?;
    if body["kind"] != "CompoundStmt" || ret["kind"] != "ReturnStmt" || ty(one(ret)?)? != "bool" {
        return None;
    }
    ctx.expression(one(ret)?)
}

pub(super) fn lower(
    header: &Path,
    ast: &str,
    t: &TargetBlock,
    rule: &Rule,
) -> Result<Option<Expr>, serde_json::Error> {
    let mut found = None;
    for item in serde_json::Deserializer::from_str(ast).into_iter::<Value>() {
        if let Some(expr) = namespace(&item?, header, t, rule) {
            if found.is_some() {
                return Ok(None);
            }
            found = Some(expr);
        }
    }
    Ok(found)
}
