//! Lower a single-expression, non-virtual instance method on an unsigned
//! octet field. Resolve field and enum references within one Clang dump.
use super::{Expr, Rule};
use contracts_sidecar::{BinaryOp, TargetBlock};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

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
enum FieldAccess<'a> {
    Direct {
        field_id: &'a str,
    },
    AnonUnionCommonInitial {
        anon_union_field_id: &'a str,
        variant_field_id: &'a str,
        leaf_field_id: &'a str,
    },
}

struct Context<'a> {
    receiver: &'a str,
    access: FieldAccess<'a>,
    field_type: &'a str,
    is_enum: bool,
    signed_octet: bool,
    constants: BTreeMap<&'a str, u8>,
    helper_method_ids: BTreeSet<&'a str>,
}

impl Context<'_> {
    fn is_this_receiver(&self, n: &Value) -> bool {
        n["kind"] == "CXXThisExpr"
            && ty(n)
                .and_then(|t| t.trim_start_matches("const ").strip_suffix(" *"))
                == Some(self.receiver)
    }

    fn is_field_load(&self, n: &Value) -> bool {
        if n["kind"] != "ImplicitCastExpr"
            || n["castKind"] != "LValueToRValue"
            || ty(n) != Some(self.field_type)
        {
            return false;
        }
        let Some(v) = one(n) else { return false };
        if v["kind"] != "MemberExpr"
            || ty(v).map(|t| t.trim_start_matches("const ")) != Some(self.field_type)
        {
            return false;
        }
        match self.access {
            FieldAccess::Direct { field_id } => {
                v["referencedMemberDecl"] == field_id
                    && v["isArrow"] == true
                    && one(v).is_some_and(|this| self.is_this_receiver(this))
            }
            FieldAccess::AnonUnionCommonInitial {
                anon_union_field_id,
                variant_field_id,
                leaf_field_id,
            } => {
                if v["referencedMemberDecl"] != leaf_field_id || v["isArrow"] != false {
                    return false;
                }
                let Some(u) = one(v) else { return false };
                if u["kind"] != "MemberExpr"
                    || u["isArrow"] != false
                    || u["referencedMemberDecl"] != variant_field_id
                {
                    return false;
                }
                let Some(a) = one(u) else { return false };
                a["kind"] == "MemberExpr"
                    && a["isArrow"] == true
                    && a["name"].as_str().unwrap_or_default().is_empty()
                    && a["referencedMemberDecl"] == anon_union_field_id
                    && one(a).is_some_and(|this| self.is_this_receiver(this))
            }
        }
    }

    fn switch_case_value(&self, n: &Value) -> Option<u8> {
        let max_val = if self.signed_octet {
            i8::MAX as u8
        } else {
            u8::MAX
        };
        match n["kind"].as_str()? {
            "ConstantExpr" => {
                let inner = one(n)?;
                match inner["kind"].as_str()? {
                    "DeclRefExpr" if inner["referencedDecl"]["kind"] == "EnumConstantDecl" => {
                        self.constants.get(inner["referencedDecl"]["id"].as_str()?).copied()
                    }
                    "IntegerLiteral" if !self.is_enum => literal(n).filter(|v| *v <= max_val),
                    _ => None,
                }
            }
            "DeclRefExpr" if n["referencedDecl"]["kind"] == "EnumConstantDecl" => {
                self.constants.get(n["referencedDecl"]["id"].as_str()?).copied()
            }
            "IntegerLiteral" if !self.is_enum => literal(n).filter(|v| *v <= max_val),
            _ => None,
        }
    }

    fn lower_switch(&self, stmt: &Value) -> Option<Expr> {
        let [cond, switch_body] = children(stmt) else {
            return None;
        };
        if switch_body["kind"] != "CompoundStmt" {
            return None;
        }
        let cond_expr = self.expression(cond)?;
        if cond_expr != Expr::Field {
            return None;
        }
        let mut cases = BTreeMap::<u8, bool>::new();
        let mut default_ret: Option<bool> = None;
        let body_stmts = children(switch_body);
        if body_stmts.is_empty() {
            return None;
        }
        for arm in body_stmts {
            let mut pending_cases = Vec::new();
            let mut has_default = false;
            let mut cur = arm;
            loop {
                match cur["kind"].as_str()? {
                    "CaseStmt" => {
                        let [val_node, sub] = children(cur) else {
                            return None;
                        };
                        pending_cases.push(self.switch_case_value(val_node)?);
                        cur = sub;
                    }
                    "DefaultStmt" => {
                        if has_default || default_ret.is_some() {
                            return None;
                        }
                        has_default = true;
                        cur = one(cur)?;
                    }
                    _ => break,
                }
            }
            if pending_cases.is_empty() && !has_default {
                return None;
            }
            if cur["kind"] != "ReturnStmt" {
                return None;
            }
            let ret_expr = one(cur)?;
            if ret_expr["kind"] != "CXXBoolLiteralExpr" {
                return None;
            }
            let ret_val = ret_expr["value"].as_bool()?;
            for v in pending_cases {
                if cases.insert(v, ret_val).is_some() {
                    return None;
                }
            }
            if has_default {
                default_ret = Some(ret_val);
            }
        }
        let def = default_ret?;
        let mut expr: Option<Expr> = None;
        for (v, ret) in cases {
            if ret != def {
                let eq = Expr::binary(BinaryOp::Eq, Expr::Field, Expr::Value(v.into()))?;
                expr = Some(match expr {
                    None => eq,
                    Some(prev) => Expr::binary(BinaryOp::Or, prev, eq)?,
                });
            }
        }
        match (expr, def) {
            (None, false) => Some(Expr::Value(0)),
            (None, true) => Some(Expr::Value(1)),
            (Some(disj), false) => Some(disj),
            (Some(disj), true) => Some(Expr::Not(Box::new(disj))),
        }
    }

    fn expression(&self, n: &Value) -> Option<Expr> {
        use BinaryOp::*;
        let lower = |child| self.expression(child);
        if self.is_field_load(n) {
            return Some(Expr::Field);
        }
        match n["kind"].as_str()? {
            "ParenExpr" => lower(one(n)?),
            "CXXMemberCallExpr" => {
                let [callee] = children(n) else { return None };
                if callee["kind"] == "MemberExpr"
                    && callee["isArrow"] == true
                    && ty(n)? == self.field_type
                    && self
                        .helper_method_ids
                        .contains(callee["referencedMemberDecl"].as_str()?)
                    && one(callee).is_some_and(|this| self.is_this_receiver(this))
                {
                    Some(Expr::Field)
                } else {
                    None
                }
            }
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

// Clang accounts for properties such as reference members and non-standard
// subobjects that cannot be inferred from just access labels and bases.
fn plain_layout(rec: &Value) -> bool {
    rec["kind"] == "CXXRecordDecl"
        && rec["completeDefinition"] == true
        && rec["definitionData"]["isStandardLayout"] == true
        && rec["bases"].as_array().is_none_or(Vec::is_empty)
        && !has_layout_attribute(rec)
}

fn has_layout_attribute(node: &Value) -> bool {
    children(node).iter().any(|c| {
        matches!(
            c["kind"].as_str(),
            Some("AlignedAttr" | "MaxFieldAlignmentAttr" | "PackedAttr" | "NoUniqueAddressAttr")
        )
    })
}

fn resolve_variant_record<'a>(r: &'a Value, receiver: &str, variant_ty: &str) -> Option<&'a Value> {
    let clean = variant_ty
        .trim_start_matches("struct ")
        .trim_start_matches("class ");
    let mut found = None;
    for d in children(r) {
        if d["kind"] != "CXXRecordDecl" || d["completeDefinition"] != true {
            continue;
        }
        let Some(name) = d["name"].as_str().filter(|s| !s.is_empty()) else {
            continue;
        };
        if clean == name || clean == format!("{receiver}::{name}") {
            if found.is_some() {
                return None;
            }
            found = Some(d);
        }
    }
    found
}

fn resolve_anon_union_common_initial<'a>(
    r: &'a Value,
    receiver: &str,
    variant_name: &str,
    leaf_name: &str,
    octet_enums: &BTreeMap<String, Option<bool>>,
) -> Option<(FieldAccess<'a>, &'a str, bool, bool)> {
    // Reject if a direct field on `r` shadows `variant_name`.
    if children(r)
        .iter()
        .any(|f| f["kind"] == "FieldDecl" && f["name"] == variant_name)
    {
        return None;
    }
    let mut matching_unions = Vec::new();
    let rec_children = children(r);
    for (idx, d) in rec_children.iter().enumerate() {
        if d["kind"] != "CXXRecordDecl"
            || d["tagUsed"] != "union"
            || d["completeDefinition"] != true
            || !d["name"].as_str().unwrap_or_default().is_empty()
        {
            continue;
        }
        if children(d)
            .iter()
            .any(|f| f["kind"] == "FieldDecl" && f["name"] == variant_name)
        {
            matching_unions.push((idx, d));
        }
    }
    let [(union_idx, union_decl)] = matching_unions.as_slice() else {
        return None;
    };
    if !plain_layout(union_decl) {
        return None;
    }
    // Locate the implicit anonymous-union FieldDecl immediately following the union record.
    let anon_field = rec_children.get(union_idx + 1).filter(|f| {
        f["kind"] == "FieldDecl"
            && f["isImplicit"] == true
            && f["name"].as_str().unwrap_or_default().is_empty()
            && ty(f).is_some_and(|t| t.contains("(anonymous union at "))
    })?;
    let anon_union_field_id = anon_field["id"].as_str()?;

    let union_fields: Vec<&Value> = children(union_decl)
        .iter()
        .filter(|f| f["kind"] == "FieldDecl")
        .collect();
    if union_fields.is_empty() {
        return None;
    }
    let mut target_variant_id: Option<&'a str> = None;
    let mut target_leaf_id: Option<&'a str> = None;
    let mut common_ty: Option<&'a str> = None;

    for uf in union_fields {
        let uf_ty = ty(uf)?;
        if uf_ty.contains("volatile") {
            return None;
        }
        let variant_rec = resolve_variant_record(r, receiver, uf_ty)?;
        if !plain_layout(variant_rec)
            || !matches!(variant_rec["tagUsed"].as_str(), Some("struct" | "class"))
            || has_layout_attribute(uf)
        {
            return None;
        }
        let first_field = children(variant_rec)
            .iter()
            .find(|c| c["kind"] == "FieldDecl")?;
        if first_field["name"] != leaf_name
            || first_field["isBitfield"] == true
            || has_layout_attribute(first_field)
        {
            return None;
        }
        let first_ty = ty(first_field)?;
        if first_ty.contains("volatile") {
            return None;
        }
        let unqual = first_ty.trim_start_matches("const ");
        match common_ty {
            None => common_ty = Some(unqual),
            Some(prev) if prev == unqual => {}
            Some(_) => return None,
        }
        if uf["name"] == variant_name {
            if target_variant_id.is_some() {
                return None;
            }
            target_variant_id = Some(uf["id"].as_str()?);
            target_leaf_id = Some(first_field["id"].as_str()?);
        }
    }
    let field_type = common_ty?;
    let (is_enum, signed_octet) = if field_type == "unsigned char" {
        (false, false)
    } else {
        (true, (*octet_enums.get(field_type)?)?)
    };
    Some((
        FieldAccess::AnonUnionCommonInitial {
            anon_union_field_id,
            variant_field_id: target_variant_id?,
            leaf_field_id: target_leaf_id?,
        },
        field_type,
        is_enum,
        signed_octet,
    ))
}

fn collect_helper_methods<'a>(r: &'a Value, ctx: &Context<'a>) -> BTreeSet<&'a str> {
    let mut helpers = BTreeSet::new();
    for m in children(r) {
        if m["kind"] != "CXXMethodDecl"
            || m["virtual"] == true
            || m["isImplicit"] == true
            || m["storageClass"] == "static"
        {
            continue;
        }
        let Some(sig) = ty(m) else { continue };
        let sig_ok = sig == format!("{} () const", ctx.field_type)
            || sig == format!("{} () const noexcept", ctx.field_type);
        if !sig_ok {
            continue;
        }
        let body_nodes: Vec<_> = children(m)
            .iter()
            .filter(|c| c["kind"] != "FullComment")
            .collect();
        let [body] = body_nodes.as_slice() else {
            continue;
        };
        if body["kind"] != "CompoundStmt" {
            continue;
        }
        let Some(ret) = one(body) else { continue };
        if ret["kind"] != "ReturnStmt" {
            continue;
        }
        let Some(expr) = one(ret) else { continue };
        if ctx.is_field_load(expr) {
            if let Some(id) = m["id"].as_str() {
                helpers.insert(id);
            }
        }
    }
    helpers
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
    let (access, unqualified_field_ty, is_enum, signed_octet, bits) =
        if let Some((variant_name, leaf_name)) = rule.field.split_once('.') {
            if leaf_name.contains('.') {
                return None;
            }
            let (access, field_ty, is_enum, signed_octet) = resolve_anon_union_common_initial(
                r,
                receiver,
                variant_name,
                leaf_name,
                &octet_enums,
            )?;
            (access, field_ty, is_enum, signed_octet, 8u8)
        } else {
            let mut fields = children(r)
                .iter()
                .filter(|f| f["kind"] == "FieldDecl" && f["name"] == rule.field);
            let field = fields.next()?;
            if fields.next().is_some() {
                return None;
            }
            let field_ty = ty(field)?;
            let unqualified_field_ty = field_ty.trim_start_matches("const ");
            let (is_enum, signed_octet) = if field_ty == "unsigned char" {
                (false, false)
            } else if !field_ty.contains("volatile") {
                (true, (*octet_enums.get(unqualified_field_ty)?)?)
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
            (
                FieldAccess::Direct {
                    field_id: field["id"].as_str()?,
                },
                unqualified_field_ty,
                is_enum,
                signed_octet,
                bits,
            )
        };
    if rule.bits != bits {
        return None;
    }
    let mut ctx = Context {
        receiver,
        access,
        field_type: unqualified_field_ty,
        is_enum,
        signed_octet,
        constants,
        helper_method_ids: BTreeSet::new(),
    };
    ctx.helper_method_ids = collect_helper_methods(r, &ctx);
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
    if body["kind"] != "CompoundStmt" {
        return None;
    }
    let stmt = one(body)?;
    match stmt["kind"].as_str()? {
        "ReturnStmt" => {
            let expr = one(stmt)?;
            if ty(expr)? != "bool" {
                return None;
            }
            ctx.expression(expr)
        }
        "SwitchStmt" => ctx.lower_switch(stmt),
        _ => None,
    }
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

    #[test]
    fn common_initial_field_needs_clang_layout_evidence() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("layout.cc");
        for (variant, expected) in [
            ("unsigned char tag; long data;", true),
            ("unsigned char tag; int& data;", false),
            ("alignas(8) unsigned char tag;", false),
            ("[[no_unique_address]] unsigned char tag;", false),
        ] {
            let program = format!(
                "struct Packet {{
                    struct A {{ unsigned char tag; }};
                    struct B {{ {variant} }};
                    union {{ A a; B b; }};
                }};"
            );
            std::fs::write(&src, program).unwrap();
            let out = std::process::Command::new("clang++")
                .args(["-std=c++23", "-fsyntax-only", "-Xclang", "-ast-dump=json",
                       "-Xclang", "-ast-dump-filter=Packet"])
                .arg(&src)
                .output()
                .unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            let ast: Value = serde_json::from_slice(&out.stdout).unwrap();
            let field = resolve_anon_union_common_initial(
                &ast, "Packet", "a", "tag", &BTreeMap::new(),
            );
            assert_eq!(field.is_some(), expected, "{variant}");
        }
    }

    #[test]
    fn switch_over_common_initial_sequence_anon_union_and_helper_method() {
        let sidecar = r#"
//@ target seastar::internal::io_request::is_read() const
//@ bind {"canonical_signature": "bool () const", "id": "clang:io_is_read", "owner": {"column": 10, "file": "include/io_request.hh", "line": 30, "offset": 600}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == (self._read.op == 0 || self._read.op == 1 || self._read.op == 5 || self._read.op == 6)
//@ throws false
//@ modifies nothing
bool c1(const void* self);
"#;
        let parsed = contracts_sidecar::parse_sidecar_str(
            "include/io_request.hh.contracts.hpp",
            sidecar,
            Some("include/io_request.hh"),
        )
        .unwrap();
        let target = &parsed.target_blocks[0];
        let rule = Rule {
            authority: "io_request::operation (read=0, readv=1, recv=5, recvmsg=6)".into(),
            target_id: "clang:io_is_read".into(),
            field: "_read.op".into(),
            bits: 8,
            accepted: vec![0, 1, 5, 6],
        };
        let header = Path::new("/repo/include/io_request.hh");

        let make_ast = |write_first_field: &str, include_default: bool, duplicate_case: bool, virtual_helper: bool, write_has_base: bool| {
            let mut write_rec = json!({
                "kind": "CXXRecordDecl",
                "name": "write_op",
                "tagUsed": "struct",
                "completeDefinition": true,
                "definitionData": {"isStandardLayout": true},
                "inner": [
                    {"kind": "FieldDecl", "id": "f_w_op", "name": write_first_field, "type": {"qualType": "operation"}},
                    {"kind": "FieldDecl", "id": "f_w_fd", "name": "fd", "type": {"qualType": "int"}}
                ]
            });
            if write_has_base {
                write_rec["bases"] = json!([{"type": {"qualType": "base"}}]);
            }
            let case_node = |id: &str, val: &str, sub: Value| {
                json!({
                    "kind": "CaseStmt",
                    "inner": [
                        {
                            "kind": "ConstantExpr",
                            "value": val,
                            "inner": [{"kind": "DeclRefExpr", "referencedDecl": {"id": id, "kind": "EnumConstantDecl"}}]
                        },
                        sub
                    ]
                })
            };
            let ret_true = json!({"kind": "ReturnStmt", "inner": [{"kind": "CXXBoolLiteralExpr", "value": true}]});
            let ret_false = json!({"kind": "ReturnStmt", "inner": [{"kind": "CXXBoolLiteralExpr", "value": false}]});
            let mut switch_arms = vec![case_node(
                "e_read",
                "0",
                case_node(
                    "e_readv",
                    "1",
                    case_node("e_recvmsg", "6", case_node("e_recv", "5", ret_true.clone())),
                ),
            )];
            if duplicate_case {
                switch_arms.push(case_node("e_read", "0", ret_false.clone()));
            }
            if include_default {
                switch_arms.push(json!({"kind": "DefaultStmt", "inner": [ret_false]}));
            }
            let anon_member = json!({
                "kind": "MemberExpr",
                "name": "",
                "isArrow": true,
                "referencedMemberDecl": "f_anon_u",
                "type": {"qualType": "const seastar::internal::io_request::(anonymous union at /repo/include/io_request.hh:10:5)"},
                "inner": [{
                    "kind": "CXXThisExpr",
                    "type": {"qualType": "const seastar::internal::io_request *"}
                }]
            });
            let op_load = json!({
                "kind": "ImplicitCastExpr",
                "castKind": "LValueToRValue",
                "type": {"qualType": "operation"},
                "inner": [{
                    "kind": "MemberExpr",
                    "name": "op",
                    "isArrow": false,
                    "referencedMemberDecl": "f_r_op",
                    "type": {"qualType": "const operation"},
                    "inner": [{
                        "kind": "MemberExpr",
                        "name": "_read",
                        "isArrow": false,
                        "referencedMemberDecl": "f_u_read",
                        "type": {"qualType": "const read_op"},
                        "inner": [anon_member]
                    }]
                }]
            });
            let mut opcode_fn = json!({
                "kind": "CXXMethodDecl",
                "id": "m_opcode",
                "name": "opcode",
                "type": {"qualType": "operation () const"},
                "inner": [{
                    "kind": "CompoundStmt",
                    "inner": [{
                        "kind": "ReturnStmt",
                        "inner": [op_load]
                    }]
                }]
            });
            if virtual_helper {
                opcode_fn["virtual"] = json!(true);
            }
            let is_read_fn = json!({
                "kind": "CXXMethodDecl",
                "name": "is_read",
                "loc": {"line": 30, "col": 10, "offset": 600},
                "type": {"qualType": "bool () const"},
                "inner": [{
                    "kind": "CompoundStmt",
                    "inner": [{
                        "kind": "SwitchStmt",
                        "inner": [
                            {
                                "kind": "CXXMemberCallExpr",
                                "type": {"qualType": "operation"},
                                "inner": [{
                                    "kind": "MemberExpr",
                                    "name": "opcode",
                                    "isArrow": true,
                                    "referencedMemberDecl": "m_opcode",
                                    "inner": [{
                                        "kind": "CXXThisExpr",
                                        "type": {"qualType": "const seastar::internal::io_request *"}
                                    }]
                                }]
                            },
                            {"kind": "CompoundStmt", "inner": switch_arms}
                        ]
                    }]
                }]
            });
            json!({
                "kind": "NamespaceDecl",
                "name": "internal",
                "loc": {"file": "/repo/include/io_request.hh", "line": 1, "col": 1, "offset": 1},
                "inner": [{
                    "kind": "CXXRecordDecl",
                    "name": "io_request",
                    "completeDefinition": true,
                    "definitionData": {"isStandardLayout": true},
                    "inner": [
                        {
                            "kind": "EnumDecl",
                            "name": "operation",
                            "fixedUnderlyingType": {"qualType": "char"},
                            "inner": [
                                {"kind": "EnumConstantDecl", "id": "e_read", "name": "read"},
                                {"kind": "EnumConstantDecl", "id": "e_readv", "name": "readv"},
                                {"kind": "EnumConstantDecl", "id": "e_write", "name": "write"},
                                {"kind": "EnumConstantDecl", "id": "e_writev", "name": "writev"},
                                {"kind": "EnumConstantDecl", "id": "e_fdatasync", "name": "fdatasync"},
                                {"kind": "EnumConstantDecl", "id": "e_recv", "name": "recv"},
                                {"kind": "EnumConstantDecl", "id": "e_recvmsg", "name": "recvmsg"}
                            ]
                        },
                        {
                            "kind": "CXXRecordDecl",
                            "name": "read_op",
                            "tagUsed": "struct",
                            "completeDefinition": true,
                            "definitionData": {"isStandardLayout": true},
                            "inner": [
                                {"kind": "FieldDecl", "id": "f_r_op", "name": "op", "type": {"qualType": "operation"}},
                                {"kind": "FieldDecl", "id": "f_r_fd", "name": "fd", "type": {"qualType": "int"}}
                            ]
                        },
                        write_rec,
                        {
                            "kind": "CXXRecordDecl",
                            "tagUsed": "union",
                            "completeDefinition": true,
                            "definitionData": {"isStandardLayout": true},
                            "inner": [
                                {"kind": "FieldDecl", "id": "f_u_read", "name": "_read", "type": {"qualType": "read_op"}},
                                {"kind": "FieldDecl", "id": "f_u_write", "name": "_write", "type": {"qualType": "write_op"}}
                            ]
                        },
                        {
                            "kind": "FieldDecl",
                            "id": "f_anon_u",
                            "isImplicit": true,
                            "type": {"qualType": "seastar::internal::io_request::(anonymous union at /repo/include/io_request.hh:10:5)"}
                        },
                        opcode_fn,
                        is_read_fn
                    ]
                }]
            })
        };

        let ok_ast = serde_json::to_string(&make_ast("op", true, false, false, false)).unwrap();
        let checked = check(rule.clone(), target, header, &ok_ast).unwrap();
        assert_eq!(checked.cases, 256);
        assert!(checked.counterexamples.is_empty());

        // The variant names and field types alone do not establish a common
        // initial sequence. Exercise the non-selected variant as well.
        for index in [1, 2, 3] {
            let mut ast = make_ast("op", true, false, false, false);
            ast["inner"][0]["inner"][index]["definitionData"] = json!({});
            assert!(check(rule.clone(), target, header, &ast.to_string()).is_err());
        }
        for attr in ["AlignedAttr", "NoUniqueAddressAttr", "PackedAttr", "MaxFieldAlignmentAttr"] {
            let mut ast = make_ast("op", true, false, false, false);
            ast["inner"][0]["inner"][2]["inner"][0]["inner"] = json!([{"kind": attr}]);
            assert!(check(rule.clone(), target, header, &ast.to_string()).is_err());
        }

        // Mismatched first field across union variants breaks common-initial-sequence.
        let bad_cis = serde_json::to_string(&make_ast("tag", true, false, false, false)).unwrap();
        assert!(check(rule.clone(), target, header, &bad_cis).is_err());

        // Missing default branch is rejected.
        let no_default = serde_json::to_string(&make_ast("op", false, false, false, false)).unwrap();
        assert!(check(rule.clone(), target, header, &no_default).is_err());

        // Duplicate case label is rejected.
        let dup_case = serde_json::to_string(&make_ast("op", true, true, false, false)).unwrap();
        assert!(check(rule.clone(), target, header, &dup_case).is_err());

        // Virtual helper method is rejected.
        let virt_helper = serde_json::to_string(&make_ast("op", true, false, true, false)).unwrap();
        assert!(check(rule.clone(), target, header, &virt_helper).is_err());

        // Non-standard-layout variant with base class is rejected.
        let bad_layout = serde_json::to_string(&make_ast("op", true, false, false, true)).unwrap();
        assert!(check(rule.clone(), target, header, &bad_layout).is_err());

        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
            let project = checked.project(&Value::Null).unwrap();
            let receipt = contracts_antt::AnTTRunner::discover()
                .unwrap()
                .verify_project(&project)
                .unwrap();
            assert_eq!(receipt.verdict, contracts_antt::DualKernelVerdict::Passed);
            assert_eq!(receipt.dual_kernel.axioms_none_count, 1024);
        }
    }
}
