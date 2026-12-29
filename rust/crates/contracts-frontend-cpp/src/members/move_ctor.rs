//! Restricted move-constructor lowering for RAII ownership transfers such as
//! `T(T&& x) noexcept : _p(x._p) { x._p = nullptr; }`.
//!
//! Only built-in scalar/pointer field copies paired with built-in literal
//! resets of those exact fields on the rvalue-reference parameter are accepted.
use super::{
    children, has_this, integer_literal, is_nullptr_literal, one, scalar, strip_noop,
    strip_top_const, ty, value_type, Initial, Member,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

fn param_member_name<'a>(expr: &'a Value, param_id: &str) -> Option<&'a str> {
    let cur = strip_noop(expr);
    let (member_name, base) = match cur["kind"].as_str()? {
        "MemberExpr" => {
            if cur["isArrow"] != false || cur["referencedMemberDecl"].as_str()?.is_empty() {
                return None;
            }
            (cur["name"].as_str()?, strip_noop(one(cur)?))
        }
        "CXXDependentScopeMemberExpr" => {
            if cur["isArrow"] != false {
                return None;
            }
            (cur["member"].as_str()?, strip_noop(one(cur)?))
        }
        _ => return None,
    };
    if member_name.is_empty()
        || base["kind"] != "DeclRefExpr"
        || base["referencedDecl"]["id"].as_str()? != param_id
    {
        return None;
    }
    Some(member_name)
}

fn is_param_field_copy(init_expr: &Value, param_id: &str, field_name: &str, field_ty: &str) -> bool {
    let unwrapped = if init_expr["kind"] == "ParenListExpr" {
        let Some(inner) = one(init_expr) else {
            return false;
        };
        strip_noop(inner)
    } else {
        strip_noop(init_expr)
    };
    let member_node = if unwrapped["kind"] == "ImplicitCastExpr"
        && unwrapped["castKind"] == "LValueToRValue"
    {
        let Some(inner) = one(unwrapped) else {
            return false;
        };
        if ty(unwrapped).is_none_or(|t| t.contains("volatile") || strip_top_const(t) != field_ty) {
            return false;
        }
        strip_noop(inner)
    } else {
        unwrapped
    };
    if let Some(mty) = ty(member_node) {
        if mty.contains("volatile")
            || (mty != "<dependent type>" && strip_top_const(mty) != field_ty)
        {
            return false;
        }
    }
    param_member_name(member_node, param_id) == Some(field_name)
}

fn parse_reset_literal(rhs: &Value, field_ty: &str) -> Option<Initial> {
    let cur = strip_noop(rhs);
    if !scalar(field_ty) {
        return is_nullptr_literal(cur).then_some(Initial::Zero);
    }
    if field_ty == "bool" {
        if cur["kind"] == "CXXBoolLiteralExpr" {
            return Some(Initial::Bool(cur["value"].as_bool()?));
        }
        return None;
    }
    let v = integer_literal(cur)?;
    Some(if v == 0 {
        Initial::Zero
    } else {
        Initial::Literal(v)
    })
}

fn references_transferred_field(node: &Value, param_id: &str, fields: &BTreeSet<String>) -> bool {
    if let Some(name) = param_member_name(node, param_id) {
        if fields.contains(name) {
            return true;
        }
    }
    children(node)
        .iter()
        .any(|c| references_transferred_field(c, param_id, fields))
}

pub(super) fn extract(nodes: &[Value]) -> Option<Member> {
    let (body, prefix) = nodes.split_last()?;
    if body["kind"] != "CompoundStmt" || children(body).is_empty() {
        return None;
    }
    let mut param: Option<(&str, &str)> = None;
    let mut copied: BTreeMap<String, String> = BTreeMap::new();
    let mut seen_fields: BTreeSet<String> = BTreeSet::new();
    let mut siblings: Vec<&Value> = Vec::new();
    for n in prefix {
        match n["kind"].as_str()? {
            "ParmVarDecl" => {
                if param.is_some() {
                    return None;
                }
                let pname = n["name"].as_str().filter(|s| !s.is_empty())?;
                let pid = n["id"].as_str().filter(|s| !s.is_empty())?;
                let pty = ty(n)?;
                if !pty.ends_with(" &&") || pty.contains("volatile") {
                    return None;
                }
                param = Some((pname, pid));
            }
            "CXXCtorInitializer" => {
                if n["isDelegating"] == true {
                    return None;
                }
                let (_, pid) = param?;
                if n["anyInit"]["kind"] == "FieldDecl" {
                    let f = &n["anyInit"];
                    let fname = f["name"].as_str().filter(|s| !s.is_empty())?;
                    if !seen_fields.insert(fname.to_owned()) {
                        return None;
                    }
                    let raw_f_ty = ty(f)?;
                    if !raw_f_ty.contains("volatile") {
                        let f_ty = strip_top_const(raw_f_ty);
                        if value_type(f_ty)
                            && one(n)
                                .is_some_and(|val| is_param_field_copy(val, pid, fname, f_ty))
                        {
                            copied.insert(fname.to_owned(), f_ty.to_owned());
                            continue;
                        }
                    }
                }
                if has_this(n) {
                    return None;
                }
                siblings.push(n);
            }
            _ => return None,
        }
    }
    let (param_name, param_id) = param?;
    if copied.is_empty() {
        return None;
    }
    let mut transfers: BTreeMap<String, Initial> = BTreeMap::new();
    for stmt in children(body) {
        let cur = strip_noop(stmt);
        if cur["kind"] != "BinaryOperator" || cur["opcode"] != "=" {
            return None;
        }
        let [lhs, rhs] = children(cur) else {
            return None;
        };
        let fname = param_member_name(lhs, param_id)?;
        let f_ty = copied.get(fname)?;
        let reset = parse_reset_literal(rhs, f_ty)?;
        if transfers.insert(fname.to_owned(), reset).is_some() {
            return None;
        }
    }
    if transfers.is_empty() {
        return None;
    }
    let transferred_names: BTreeSet<String> = transfers.keys().cloned().collect();
    if siblings
        .iter()
        .any(|s| references_transferred_field(s, param_id, &transferred_names))
    {
        return None;
    }
    Some(Member::MoveConstructor {
        param: param_name.to_owned(),
        transfers,
    })
}
