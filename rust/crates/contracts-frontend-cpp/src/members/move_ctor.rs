//! Restricted move-constructor and `std::exchange` lowering for RAII ownership
//! transfers such as:
//! - `T(T&& x) noexcept : _p(x._p) { x._p = nullptr; }`
//! - `T(T&& x) noexcept : _p(std::exchange(x._p, nullptr)) {}`
//! - `T release() noexcept { return std::exchange(_n, 0); }`
//!
//! Only built-in scalar/pointer field transfers paired with built-in literal
//! resets (or same-typed parameter replacements for `ExchangeField`) are
//! accepted. Any candidate using `std::exchange` records the exact source
//! offsets of its `exchange` references so `libclang` must verify every call
//! resolves to system-header `::std::exchange` before promotion.
use super::{
    children, has_this, integer_literal, is_nullptr_literal, is_return_deref_this, load_with,
    member_path, one, receiver_matches_mode, scalar, single_return_stmt, strip_noop,
    strip_top_const, ty, value_type, Initial, Member,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct ExchangeCandidate {
    pub member: Member,
    pub sites: Vec<(String, u64)>,
}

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

fn unwrap_temp_and_noop(mut n: &Value) -> &Value {
    loop {
        n = strip_noop(n);
        if matches!(
            n["kind"].as_str(),
            Some("MaterializeTemporaryExpr" | "ExprWithCleanups" | "ParenListExpr" | "InitListExpr")
        ) {
            if let Some(inner) = one(n) {
                n = inner;
                continue;
            }
        }
        return n;
    }
}

fn parse_reset_literal(rhs: &Value, field_ty: &str) -> Option<Initial> {
    let cur = unwrap_temp_and_noop(rhs);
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

/// Extract `(callee_offset, arg0, arg1)` from a `std::<expected_name>(arg0, arg1)`
/// call candidate. Caller MUST verify via `libclang` that `(owner_file, callee_offset)`
/// resolves to system-header `::std::<expected_name>`.
fn parse_std_util_call<'a>(expr: &'a Value, expected_name: &str) -> Option<(u64, &'a Value, &'a Value)> {
    let call = unwrap_temp_and_noop(expr);
    if call["kind"] != "CallExpr" {
        return None;
    }
    let [callee, arg0, arg1] = children(call) else {
        return None;
    };
    let callee_inner = if callee["kind"] == "ImplicitCastExpr"
        && callee["castKind"] == "FunctionToPointerDecay"
    {
        strip_noop(one(callee)?)
    } else {
        strip_noop(callee)
    };
    let ok = match callee_inner["kind"].as_str()? {
        "DeclRefExpr" => {
            callee_inner["referencedDecl"]["kind"] == "FunctionDecl"
                && callee_inner["referencedDecl"]["name"] == expected_name
        }
        "UnresolvedLookupExpr" => {
            callee_inner["name"] == expected_name && callee_inner["usesADL"] == false
        }
        _ => false,
    };
    if !ok {
        return None;
    }
    let offset = callee_inner["range"]["end"]["offset"].as_u64()?;
    Some((offset, arg0, arg1))
}

fn parse_exchange_call(expr: &Value) -> Option<(u64, &Value, &Value)> {
    parse_std_util_call(expr, "exchange")
}

fn parse_param_exchange_init(
    init_expr: &Value,
    param_id: &str,
    field_name: &str,
    field_ty: &str,
) -> Option<(u64, Initial)> {
    let (offset, arg0, arg1) = parse_exchange_call(init_expr)?;
    let arg0 = strip_noop(arg0);
    if let Some(mty) = ty(arg0) {
        if mty.contains("volatile")
            || (mty != "<dependent type>" && strip_top_const(mty) != field_ty)
        {
            return None;
        }
    }
    if param_member_name(arg0, param_id) != Some(field_name) {
        return None;
    }
    let reset = parse_reset_literal(arg1, field_ty)?;
    Some((offset, reset))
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

pub(super) fn extract(nodes: &[Value], owner_file: &str) -> Option<ExchangeCandidate> {
    let (body, prefix) = nodes.split_last()?;
    if body["kind"] != "CompoundStmt" {
        return None;
    }
    let mut param: Option<(&str, &str)> = None;
    let mut copied: BTreeMap<String, String> = BTreeMap::new();
    let mut transfers: BTreeMap<String, Initial> = BTreeMap::new();
    let mut sites: Vec<(String, u64)> = Vec::new();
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
                        if value_type(f_ty) {
                            if let Some(val) = one(n) {
                                if is_param_field_copy(val, pid, fname, f_ty) {
                                    copied.insert(fname.to_owned(), f_ty.to_owned());
                                    continue;
                                }
                                if !owner_file.is_empty() {
                                    if let Some((offset, reset)) =
                                        parse_param_exchange_init(val, pid, fname, f_ty)
                                    {
                                        transfers.insert(fname.to_owned(), reset);
                                        sites.push((owner_file.to_owned(), offset));
                                        continue;
                                    }
                                }
                            }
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
    Some(ExchangeCandidate {
        member: Member::MoveConstructor {
            param: param_name.to_owned(),
            transfers,
        },
        sites,
    })
}

/// Lower `T m(...) noexcept { return std::exchange(self.<f>, <lit|param>); }`
/// for built-in scalar/pointer fields. Always records a `std::exchange` site
/// that must be verified via `libclang` before promotion.
pub(super) fn extract_exchange_field(
    nodes: &[Value],
    record: &str,
    result_ty: &str,
    templated: bool,
    owner_file: &str,
) -> Option<ExchangeCandidate> {
    if owner_file.is_empty() || !value_type(result_ty) {
        return None;
    }
    let (body, params) = nodes.split_last()?;
    let ret = single_return_stmt(body)?;
    let expr = one(ret)?;
    let mut parameters = Vec::new();
    let mut param_ids: Vec<Option<(&str, &str)>> = Vec::new();
    for p in params {
        if p["kind"] != "ParmVarDecl" {
            return None;
        }
        let pty = ty(p)?;
        if !value_type(pty) && !pty.ends_with(" &") && !pty.ends_with(" &&") {
            return None;
        }
        parameters.push(p["name"].as_str().unwrap_or_default().to_owned());
        param_ids.push(value_type(pty).then(|| (p["id"].as_str().unwrap_or_default(), pty)));
    }
    let (offset, arg0, arg1) = parse_exchange_call(expr)?;
    let arg0 = strip_noop(arg0);
    if !has_this(arg0) || !receiver_matches_mode(arg0, record, templated) {
        return None;
    }
    let field_ty = ty(arg0)?;
    if field_ty.contains("volatile") || strip_top_const(field_ty) != result_ty {
        return None;
    }
    let field = member_path(arg0)?;
    let replacement = if let Some(lit) = parse_reset_literal(arg1, result_ty) {
        lit
    } else {
        let arg1_inner = unwrap_temp_and_noop(arg1);
        let decl_ref = if let Some(loaded) = load_with(arg1_inner, value_type) {
            loaded
        } else {
            arg1_inner
        };
        if decl_ref["kind"] != "DeclRefExpr" {
            return None;
        }
        let id = decl_ref["referencedDecl"]["id"].as_str()?;
        let idx = param_ids.iter().position(|slot| {
            slot.is_some_and(|(pid, pty)| !pid.is_empty() && pid == id && pty == result_ty)
        })?;
        Initial::Parameter(idx)
    };
    Some(ExchangeCandidate {
        member: Member::ExchangeField {
            field,
            parameters,
            replacement,
        },
        sites: vec![(owner_file.to_owned(), offset)],
    })
}

fn is_this_ne_addr_of_param(cond: &Value, param_id: &str, record: &str, templated: bool) -> bool {
    let cond = strip_noop(cond);
    let (a, b) = if cond["kind"] == "BinaryOperator" && cond["opcode"] == "!=" {
        let [a, b] = children(cond) else {
            return false;
        };
        (a, b)
    } else if cond["kind"] == "CXXOperatorCallExpr" {
        // Inside class templates when `operator!=` templates are visible in scope,
        // Clang represents `this != &param` as a dependent `CXXOperatorCallExpr`.
        // Since both operands are built-in pointers (`CXXThisExpr` and built-in
        // `UnaryOperator("&")`), C++ always resolves this to built-in pointer `!=`.
        let [callee, a, b] = children(cond) else {
            return false;
        };
        let callee_inner = strip_noop(callee);
        if callee_inner["kind"] != "UnresolvedLookupExpr" || callee_inner["name"] != "operator!=" {
            return false;
        }
        (a, b)
    } else {
        return false;
    };
    let is_this = |n: &Value| {
        let n = strip_noop(n);
        n["kind"] == "CXXThisExpr" && receiver_matches_mode(n, record, templated)
    };
    let is_addr_param = |n: &Value| {
        let n = strip_noop(n);
        n["kind"] == "UnaryOperator"
            && n["opcode"] == "&"
            && one(n).map(strip_noop).is_some_and(|inner| {
                inner["kind"] == "DeclRefExpr"
                    && inner["referencedDecl"]["id"].as_str() == Some(param_id)
            })
    };
    (is_this(a) && is_addr_param(b)) || (is_addr_param(a) && is_this(b))
}

/// Lower `T& operator=(T&& o) noexcept { std::swap(self.<f>, o.<f>); return *this; }`
/// (with optional `if (this != &o)` guard) or `void swap(T&/T&& o) { std::swap(self.<f>, o.<f>); }`
/// for built-in non-volatile scalar/pointer fields. Always records a `std::swap`
/// site that must be verified via `libclang` before promotion.
pub(super) fn extract_swap_field(
    nodes: &[Value],
    record: &str,
    fluent: bool,
    templated: bool,
    owner_file: &str,
) -> Option<ExchangeCandidate> {
    if owner_file.is_empty() {
        return None;
    }
    let [param, body] = nodes else {
        return None;
    };
    if param["kind"] != "ParmVarDecl" || body["kind"] != "CompoundStmt" {
        return None;
    }
    let param_name = param["name"].as_str().filter(|s| !s.is_empty())?;
    let param_id = param["id"].as_str().filter(|s| !s.is_empty())?;
    let param_ty = ty(param)?;
    if param_ty.contains("volatile")
        || param_ty.starts_with("const ")
        || !(param_ty.ends_with(" &&") || param_ty.ends_with(" &"))
    {
        return None;
    }
    let stmts = children(body);
    let swap_stmt = if fluent {
        let [s, ret] = stmts else {
            return None;
        };
        if !is_return_deref_this(ret, record, templated) {
            return None;
        }
        s
    } else {
        let [s] = stmts else {
            return None;
        };
        s
    };
    let call_stmt = if swap_stmt["kind"] == "IfStmt" {
        if swap_stmt["hasElse"] == true {
            return None;
        }
        let [cond, then_stmt] = children(swap_stmt) else {
            return None;
        };
        if !is_this_ne_addr_of_param(cond, param_id, record, templated) {
            return None;
        }
        if then_stmt["kind"] == "CompoundStmt" {
            one(then_stmt)?
        } else {
            then_stmt
        }
    } else {
        swap_stmt
    };
    let (offset, arg0, arg1) = parse_std_util_call(call_stmt, "swap")?;
    let try_pair = |self_arg: &Value, other_arg: &Value| -> Option<String> {
        let s = strip_noop(self_arg);
        let o = strip_noop(other_arg);
        if !has_this(s) || !receiver_matches_mode(s, record, templated) {
            return None;
        }
        let s_ty = ty(s)?;
        if s_ty.contains("volatile") || !value_type(s_ty) {
            return None;
        }
        let fname = member_path(s)?;
        if fname.contains('.') {
            return None;
        }
        if let Some(o_ty) = ty(o) {
            if o_ty.contains("volatile") || (o_ty != "<dependent type>" && o_ty != s_ty) {
                return None;
            }
        }
        (param_member_name(o, param_id) == Some(fname.as_str())).then_some(fname)
    };
    let field = try_pair(arg0, arg1).or_else(|| try_pair(arg1, arg0))?;
    Some(ExchangeCandidate {
        member: Member::SwapField {
            param: param_name.to_owned(),
            field,
        },
        sites: vec![(owner_file.to_owned(), offset)],
    })
}

fn is_operator_assign_callee(callee: &Value) -> bool {
    let inner = if callee["kind"] == "ImplicitCastExpr"
        && callee["castKind"] == "FunctionToPointerDecay"
    {
        let Some(c) = one(callee) else {
            return false;
        };
        strip_noop(c)
    } else {
        strip_noop(callee)
    };
    match inner["kind"].as_str() {
        Some("DeclRefExpr") => inner["referencedDecl"]["name"] == "operator=",
        Some("UnresolvedLookupExpr") => inner["name"] == "operator=",
        _ => false,
    }
}

/// Lower RAII move-assignment operators of the form:
/// ```cpp
/// T& operator=(T&& x) noexcept {
///     if (this != &x) {
///         _p = x._p;                 // paired with x._p = nullptr;
///         _n = std::exchange(x._n, 0);
///         _other = std::move(x._other); // non-interfering sibling field
///     }
///     return *this;
/// }
/// ```
/// Requires `&self != &x` at contract verification time. Any `std::exchange`
/// call records its source offset for `libclang` verification before promotion.
pub(super) fn extract_move_assign(
    nodes: &[Value],
    record: &str,
    fluent: bool,
    templated: bool,
    owner_file: &str,
) -> Option<ExchangeCandidate> {
    let [param, body] = nodes else {
        return None;
    };
    if param["kind"] != "ParmVarDecl" || body["kind"] != "CompoundStmt" {
        return None;
    }
    let param_name = param["name"].as_str().filter(|s| !s.is_empty())?;
    let param_id = param["id"].as_str().filter(|s| !s.is_empty())?;
    let param_ty = ty(param)?;
    if param_ty.contains("volatile")
        || param_ty.starts_with("const ")
        || !param_ty.ends_with(" &&")
    {
        return None;
    }
    let stmts = children(body);
    let if_stmt = if fluent {
        let [s, ret] = stmts else {
            return None;
        };
        if !is_return_deref_this(ret, record, templated) {
            return None;
        }
        s
    } else {
        let [s] = stmts else {
            return None;
        };
        s
    };
    if if_stmt["kind"] != "IfStmt" || if_stmt["hasElse"] == true {
        return None;
    }
    let [cond, then_stmt] = children(if_stmt) else {
        return None;
    };
    if !is_this_ne_addr_of_param(cond, param_id, record, templated) {
        return None;
    }
    let then_stmts = if then_stmt["kind"] == "CompoundStmt" {
        children(then_stmt)
    } else {
        std::slice::from_ref(then_stmt)
    };
    let mut copied: BTreeMap<String, String> = BTreeMap::new();
    let mut transfers: BTreeMap<String, Initial> = BTreeMap::new();
    let mut sites: Vec<(String, u64)> = Vec::new();
    let mut assigned_self_fields: BTreeSet<String> = BTreeSet::new();
    let mut siblings: Vec<&Value> = Vec::new();
    for stmt in then_stmts {
        let cur = unwrap_temp_and_noop(stmt);
        if cur["kind"] == "BinaryOperator" && cur["opcode"] == "=" {
            let [lhs, rhs] = children(cur) else {
                return None;
            };
            let lhs_clean = strip_noop(lhs);
            if let Some(fname) = param_member_name(lhs_clean, param_id) {
                let f_ty = copied.remove(fname)?;
                let reset = parse_reset_literal(rhs, &f_ty)?;
                if transfers.insert(fname.to_owned(), reset).is_some() {
                    return None;
                }
                continue;
            }
            if !has_this(lhs_clean) || !receiver_matches_mode(lhs_clean, record, templated) {
                return None;
            }
            let fname = member_path(lhs_clean)?;
            if fname.contains('.') || !assigned_self_fields.insert(fname.clone()) {
                return None;
            }
            if let Some(raw_f_ty) = ty(lhs_clean) {
                if !raw_f_ty.contains("volatile") {
                    let f_ty = strip_top_const(raw_f_ty);
                    if value_type(f_ty) {
                        if is_param_field_copy(rhs, param_id, &fname, f_ty) {
                            copied.insert(fname, f_ty.to_owned());
                            continue;
                        }
                        if !owner_file.is_empty() {
                            if let Some((offset, reset)) =
                                parse_param_exchange_init(rhs, param_id, &fname, f_ty)
                            {
                                transfers.insert(fname, reset);
                                sites.push((owner_file.to_owned(), offset));
                                continue;
                            }
                        }
                    }
                }
            }
            if has_this(rhs) {
                return None;
            }
            siblings.push(rhs);
        } else if cur["kind"] == "CXXOperatorCallExpr" {
            let [callee, lhs, rhs] = children(cur) else {
                return None;
            };
            if !is_operator_assign_callee(callee) {
                return None;
            }
            let lhs_clean = strip_noop(lhs);
            if !has_this(lhs_clean) || !receiver_matches_mode(lhs_clean, record, templated) {
                return None;
            }
            let fname = member_path(lhs_clean)?;
            if fname.contains('.') || !assigned_self_fields.insert(fname) || has_this(rhs) {
                return None;
            }
            siblings.push(rhs);
        } else {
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
    Some(ExchangeCandidate {
        member: Member::MoveAssign {
            param: param_name.to_owned(),
            transfers,
        },
        sites,
    })
}
