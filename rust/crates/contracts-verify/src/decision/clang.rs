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
    field_type: &'a str,
    signed_octet: bool,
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
                    ("IntegralCast", "int") if !self.signed_octet => lower(v),
                    ("IntegralToBoolean", "bool") if !self.signed_octet => {
                        Expr::binary(Ne, lower(v)?, Expr::Value(0))
                    }
                    ("LValueToRValue", t)
                        if t == self.field_type
                            && v["kind"] == "MemberExpr"
                            && v["referencedMemberDecl"] == self.field_id
                            && v["isArrow"] == true
                            && ty(v)?.trim_start_matches("const ") == self.field_type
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
                    "<" if !self.signed_octet => Lt,
                    "<=" if !self.signed_octet => Le,
                    ">" if !self.signed_octet => Gt,
                    ">=" if !self.signed_octet => Ge,
                    "&&" => And,
                    "||" => Or,
                    "&" if !self.signed_octet && ty(n)? == "int" => BitAnd,
                    _ => return None,
                };
                Expr::binary(op, lower(a)?, lower(b)?)
            }
            _ => None,
        }
    }
}

fn collect_enums<'a>(
    nodes: &'a [Value],
    prefixes: &[String],
    constants: &mut BTreeMap<&'a str, u8>,
    octet_enums: &mut BTreeMap<String, Option<bool>>,
) {
    for d in nodes.iter().filter(|d| d["kind"] == "EnumDecl") {
        let fixed_ty = d["fixedUnderlyingType"]["desugaredQualType"]
            .as_str()
            .or_else(|| d["fixedUnderlyingType"]["qualType"].as_str());
        let signed_octet = match fixed_ty {
            Some("unsigned char") => Some(false),
            Some("char") => Some(true),
            _ => None,
        };
        if let Some(is_signed) = signed_octet {
            if let Some(name) = d["name"].as_str().filter(|s| !s.is_empty()) {
                for key in std::iter::once(name.to_owned())
                    .chain(prefixes.iter().map(|p| format!("{p}::{name}")))
                {
                    octet_enums
                        .entry(key)
                        .and_modify(|slot| *slot = None)
                        .or_insert(Some(is_signed));
                }
            }
        }
        let max_val = if signed_octet == Some(true) {
            i8::MAX as u8
        } else {
            u8::MAX
        };
        let mut next: Option<u8> = Some(0);
        for enumerator in children(d)
            .iter()
            .filter(|e| e["kind"] == "EnumConstantDecl")
        {
            let inits: Vec<_> = children(enumerator)
                .iter()
                .filter(|c| c["kind"] != "FullComment")
                .collect();
            let value = match inits.as_slice() {
                [] => next,
                [init] => {
                    let init = if init["castKind"] == "IntegralCast" {
                        one(init)
                    } else {
                        Some(*init)
                    };
                    init.filter(|n| n["kind"] == "ConstantExpr")
                        .and_then(literal)
                }
                _ => None,
            }
            .filter(|v| *v <= max_val);
            if let Some(v) = value {
                if let Some(id) = enumerator["id"].as_str() {
                    constants.insert(id, v);
                }
                next = v.checked_add(1).filter(|n| *n <= max_val);
            } else {
                next = None;
            }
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
    let mut octet_enums = BTreeMap::new();
    let ns_prefixes = [namespace.to_owned()];
    collect_enums(children(n), &ns_prefixes, &mut constants, &mut octet_enums);
    let mut records = children(n).iter().filter(|d| {
        d["kind"] == "CXXRecordDecl" && d["name"] == record && d["completeDefinition"] == true
    });
    let r = records.next()?;
    if records.next().is_some() || r["tagUsed"] == "union" {
        return None;
    }
    let rec_prefixes = [record.to_owned(), receiver.to_owned()];
    collect_enums(children(r), &rec_prefixes, &mut constants, &mut octet_enums);
    let mut fields = children(r)
        .iter()
        .filter(|f| f["kind"] == "FieldDecl" && f["name"] == rule.field);
    let field = fields.next()?;
    if fields.next().is_some() {
        return None;
    }
    let field_ty = ty(field)?;
    let unqualified_field_ty = field_ty.trim_start_matches("const ");
    let signed_octet = if field_ty == "unsigned char" {
        false
    } else if !field_ty.contains("volatile") {
        (*octet_enums.get(unqualified_field_ty)?)?
    } else {
        return None;
    };
    let bits = if field["isBitfield"] == true {
        if signed_octet {
            return None;
        }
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
        field_type: unqualified_field_ty,
        signed_octet,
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
    let body_nodes: Vec<_> = children(m)
        .iter()
        .filter(|c| c["kind"] != "FullComment")
        .collect();
    let [body] = body_nodes.as_slice() else {
        return None;
    };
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decision::check;
    use serde_json::json;

    #[test]
    fn scoped_uint8_enum_decisions_lower_and_reject_wider_or_overflowing_enums() {
        let sidecar = r#"
//@ target seastar::ws::parser::is_closed() const noexcept
//@ bind {"canonical_signature": "bool () const noexcept", "id": "clang:parser_closed", "owner": {"column": 10, "file": "include/parser.hh", "line": 20, "offset": 400}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._cstate == 1)
//@ throws false
//@ modifies nothing
bool c1(const void* self) noexcept;
"#;
        let parsed = contracts_sidecar::parse_sidecar_str(
            "include/parser.hh.contracts.hpp",
            sidecar,
            Some("include/parser.hh"),
        )
        .unwrap();
        let target = &parsed.target_blocks[0];
        let rule = Rule {
            authority: "Parser connection state machine".into(),
            target_id: "clang:parser_closed".into(),
            field: "_cstate".into(),
            bits: 8,
            accepted: vec![1],
        };
        let header = Path::new("/repo/include/parser.hh");
        let make_ast = |underlying: &str, valid_val: Option<u64>, field_ty: &str| {
            let valid_inner = match valid_val {
                Some(v) => json!([{"kind": "ConstantExpr", "value": v.to_string()}]),
                None => json!([]),
            };
            let lhs = json!({
                "kind": "ImplicitCastExpr",
                "castKind": "LValueToRValue",
                "type": {"qualType": field_ty},
                "inner": [{
                    "kind": "MemberExpr",
                    "name": "_cstate",
                    "isArrow": true,
                    "referencedMemberDecl": "f_cstate",
                    "type": {"qualType": format!("const {field_ty}")},
                    "inner": [{
                        "kind": "CXXThisExpr",
                        "type": {"qualType": "const seastar::ws::parser *"}
                    }]
                }]
            });
            let method = json!({
                "kind": "CXXMethodDecl",
                "name": "is_closed",
                "loc": {"line": 20, "col": 10, "offset": 400},
                "type": {"qualType": "bool () const noexcept"},
                "inner": [{
                    "kind": "CompoundStmt",
                    "inner": [{
                        "kind": "ReturnStmt",
                        "inner": [{
                            "kind": "BinaryOperator",
                            "type": {"qualType": "bool"},
                            "opcode": "==",
                            "inner": [
                                lhs,
                                {
                                    "kind": "DeclRefExpr",
                                    "referencedDecl": {"id": "e_closed", "kind": "EnumConstantDecl"}
                                }
                            ]
                        }]
                    }]
                }]
            });
            json!({
                "kind": "NamespaceDecl",
                "name": "ws",
                "loc": {"file": "/repo/include/parser.hh", "line": 1, "col": 1, "offset": 1},
                "inner": [{
                    "kind": "CXXRecordDecl",
                    "name": "parser",
                    "completeDefinition": true,
                    "inner": [
                        {
                            "kind": "EnumDecl",
                            "name": "state",
                            "fixedUnderlyingType": {"desugaredQualType": underlying, "qualType": "uint8_t"},
                            "inner": [
                                {"kind": "EnumConstantDecl", "id": "e_valid", "name": "valid", "inner": valid_inner},
                                {"kind": "EnumConstantDecl", "id": "e_closed", "name": "closed"}
                            ]
                        },
                        {
                            "kind": "FieldDecl",
                            "id": "f_cstate",
                            "name": "_cstate",
                            "type": {"qualType": field_ty}
                        },
                        method
                    ]
                }]
            })
        };

        // Valid uint8_t scoped enum with implicit 0, 1 enumerators passes all 256 cases.
        let ast = serde_json::to_string(&make_ast("unsigned char", None, "state")).unwrap();
        let checked = check(rule.clone(), target, header, &ast).unwrap();
        assert_eq!(checked.cases, 256);
        assert!(checked.counterexamples.is_empty());

        // Wider underlying type (unsigned short) is rejected.
        let wider = serde_json::to_string(&make_ast("unsigned short", None, "state")).unwrap();
        assert!(check(rule.clone(), target, header, &wider).is_err());

        // Enumerator value overflowing u8 (valid = 255 -> closed = 256) is rejected.
        let overflow = serde_json::to_string(&make_ast("unsigned char", Some(255), "state")).unwrap();
        assert!(check(rule.clone(), target, header, &overflow).is_err());

        // Signed char scoped enum (`enum class ctclass : char`) passes equality checks
        // when enumerator values fit in 0..=127, and rejects values > 127 or ordering ops.
        let char_ast = serde_json::to_string(&make_ast("char", None, "state")).unwrap();
        let char_checked = check(rule.clone(), target, header, &char_ast).unwrap();
        assert_eq!(char_checked.cases, 256);
        assert!(char_checked.counterexamples.is_empty());

        let char_overflow = serde_json::to_string(&make_ast("char", Some(127), "state")).unwrap();
        assert!(check(rule.clone(), target, header, &char_overflow).is_err());

        let mut char_lt = make_ast("char", None, "state");
        char_lt["inner"][0]["inner"][2]["inner"][0]["inner"][0]["inner"][0]["opcode"] = json!("<");
        assert!(check(rule.clone(), target, header, &serde_json::to_string(&char_lt).unwrap()).is_err());

        // Unrelated namespace enum with matching short name is rejected.
        let foreign = serde_json::to_string(&make_ast("unsigned char", None, "other::state")).unwrap();
        assert!(check(rule, target, header, &foreign).is_err());
    }
}
