//! Emit a clause-specific equality over the finite Lifetime semantics.
//! Member names are used only for matching and never enter AnTT source.
mod direct;
mod empty;
mod field_model;
pub use field_model::field_model;
use contracts_frontend_cpp::members::{
    copyable_value_type, enum_like_type, lvalue_ref_type, scalar, unsigned_scalar, value_type,
    Initial, Member, Predicate, Read,
};
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Equation {
    pub clause: String,
    pub(crate) code: String,
    result: String,
    pub(crate) fields: Vec<String>,
}

fn ident(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn uint_lit(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()) && s.parse::<u128>().is_ok()
}

fn initial_values(clause: &str) -> Option<std::collections::BTreeMap<&str, &str>> {
    let mut expected = std::collections::BTreeMap::new();
    for item in clause.split(" && ") {
        let (field, value) = item.strip_prefix("self.")?.split_once(" == ")?;
        let is_old_field = value
            .strip_prefix("old(self.")
            .and_then(|s| s.strip_suffix(')'))
            .is_some_and(field_path);
        let is_addr_of = value.strip_prefix('&').is_some_and(ident);
        if !field_path(field)
            || !(ident(value) || uint_lit(value) || is_old_field || is_addr_of)
            || expected.insert(field, value).is_some()
        {
            return None;
        }
    }
    Some(expected)
}

fn void_ptr_cast_param(param: &str, ret: &str) -> bool {
    value_type(ret)
        && !scalar(ret)
        && (param == "void *" || (param == "const void *" && ret.starts_with("const ")))
}

fn update_clause(clause: &str) -> Option<(&str, char, &str)> {
    let (lhs, rhs) = clause.strip_prefix("self.")?.split_once(" == ")?;
    if !field_path(lhs) {
        return None;
    }
    let rest = rhs.strip_prefix(&format!("old(self.{lhs}) "))?;
    let (op, delta) = if let Some(d) = rest.strip_prefix("+ ") {
        ('+', d)
    } else {
        ('-', rest.strip_prefix("- ")?)
    };
    if ident(delta) || uint_lit(delta) {
        Some((lhs, op, delta))
    } else {
        None
    }
}

fn update_clauses(clause: &str) -> Option<std::collections::BTreeMap<&str, (char, &str)>> {
    let mut expected = std::collections::BTreeMap::new();
    for item in clause.split(" && ") {
        let (lhs, op, delta) = update_clause(item)?;
        if expected.insert(lhs, (op, delta)).is_some() {
            return None;
        }
    }
    (!expected.is_empty()).then_some(expected)
}

fn field_path(s: &str) -> bool {
    !s.is_empty() && s.split('.').all(ident)
}

fn preserved_fields(clause: &str) -> Option<Vec<String>> {
    let mut fields = Vec::new();
    for item in clause.split(" && ") {
        let (lhs, rhs) = item.split_once(" == ")?;
        let path = lhs.strip_prefix("self.")?;
        if !field_path(path) || rhs != format!("old(self.{path})") {
            return None;
        }
        if fields.iter().any(|f| f == path) {
            return None;
        }
        fields.push(path.to_owned());
    }
    (!fields.is_empty()).then_some(fields)
}

fn preserved_values(clause: &str) -> Option<Vec<&str>> {
    let mut names = Vec::new();
    for item in clause.split(" && ") {
        let (lhs, rhs) = item.split_once(" == ")?;
        if !ident(lhs) || rhs != format!("old({lhs})") || names.contains(&lhs) {
            return None;
        }
        names.push(lhs);
    }
    (!names.is_empty()).then_some(names)
}

fn preserved_values_for_target(t: &TargetBlock, clause: &str) -> bool {
    let Some(names) = preserved_values(clause) else {
        return false;
    };
    matches!(t.modifies().as_slice(), [m] if m.text == "nothing")
        && names
            .into_iter()
            .all(|name| t.stub.params.iter().any(|p| p.name == name))
}

fn split_signature(sig: &str) -> Option<(&str, &str)> {
    let mut angle = 0usize;
    let bytes = sig.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => angle += 1,
            b'>' => angle = angle.saturating_sub(1),
            b'(' if angle == 0 => {
                let rest = &sig[i..];
                if rest.starts_with("(anonymous")
                    || rest.starts_with("(unnamed ")
                    || rest.starts_with("(lambda at ")
                {
                    if let Some(close) = rest.find(')') {
                        i += close + 1;
                        continue;
                    }
                }
                return Some((sig[..i].trim_end(), &sig[i + 1..]));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn split_params_and_suffix(rest: &str) -> Option<(&str, &str)> {
    let mut angle = 0usize;
    let mut paren = 0usize;
    for (i, b) in rest.bytes().enumerate() {
        match b {
            b'<' => angle += 1,
            b'>' => angle = angle.saturating_sub(1),
            b'(' => paren += 1,
            b')' => {
                if angle == 0 && paren == 0 {
                    return Some((&rest[..i], &rest[i + 1..]));
                }
                paren = paren.saturating_sub(1);
            }
            _ => {}
        }
    }
    None
}

fn move_transfer_clauses(clause: &str) -> Option<(String, std::collections::BTreeMap<String, String>)> {
    let parts: Vec<&str> = clause.split(" && ").map(str::trim).collect();
    let (pairs, rem) = parts.as_chunks::<2>();
    if pairs.is_empty() || !rem.is_empty() {
        return None;
    }
    let mut param_name: Option<String> = None;
    let mut out = std::collections::BTreeMap::new();
    for pair in pairs {
        let (copy_lhs, copy_rhs) = pair[0].split_once(" == ")?;
        let field = copy_lhs.trim().strip_prefix("self.")?;
        if !ident(field) {
            return None;
        }
        let old_inner = copy_rhs.trim().strip_prefix("old(")?.strip_suffix(')')?;
        let (p1, f1) = old_inner.split_once('.')?;
        if !ident(p1) || p1 == "self" || p1 == "result" || f1 != field {
            return None;
        }
        let (reset_lhs, reset_rhs) = pair[1].split_once(" == ")?;
        let (p2, f2) = reset_lhs.trim().split_once('.')?;
        if p2 != p1 || f2 != field {
            return None;
        }
        let rhs = reset_rhs.trim();
        if !(matches!(rhs, "nullptr" | "0" | "true" | "false") || uint_lit(rhs)) {
            return None;
        }
        match &param_name {
            None => param_name = Some(p1.to_owned()),
            Some(prev) if prev != p1 => return None,
            _ => {}
        }
        if out.insert(field.to_owned(), rhs.to_owned()).is_some() {
            return None;
        }
    }
    Some((param_name?, out))
}

fn exchange_field_clause(clause: &str) -> Option<(&str, &str)> {
    let (ret_part, set_part) = clause.split_once(" && ")?;
    let field = ret_part
        .trim()
        .strip_prefix("result == old(self.")?
        .strip_suffix(')')?;
    if !field_path(field) {
        return None;
    }
    let (lhs, rhs) = set_part.trim().split_once(" == ")?;
    if lhs.trim().strip_prefix("self.") != Some(field) {
        return None;
    }
    let rhs = rhs.trim();
    if matches!(rhs, "nullptr" | "0" | "true" | "false") || uint_lit(rhs) || ident(rhs) {
        Some((field, rhs))
    } else {
        None
    }
}

fn swap_field_clause(clause: &str) -> Option<(&str, &str)> {
    let (p1, p2) = clause.split_once(" && ")?;
    let (l1, r1) = p1.trim().split_once(" == ")?;
    let field = l1.trim().strip_prefix("self.")?;
    if !ident(field) {
        return None;
    }
    let inner1 = r1.trim().strip_prefix("old(")?.strip_suffix(')')?;
    let (param, f1) = inner1.split_once('.')?;
    if !ident(param) || param == "self" || param == "result" || f1 != field {
        return None;
    }
    let (l2, r2) = p2.trim().split_once(" == ")?;
    let (p2_name, f2) = l2.trim().split_once('.')?;
    if p2_name != param || f2 != field || r2.trim() != format!("old(self.{field})") {
        return None;
    }
    Some((param, field))
}

fn if_nonnull_deref_clause(rhs: &str) -> Option<(&str, &str, &str)> {
    let inner = rhs.strip_prefix('(')?.strip_suffix(')')?;
    let (cond, branches) = inner.split_once(" ? ")?;
    let ptr = cond.trim().strip_prefix("self.")?.strip_suffix(" != nullptr")?;
    if !field_path(ptr) {
        return None;
    }
    let (then_b, else_b) = branches.split_once(" : ")?;
    let (t_ptr, member) = then_b.trim().strip_prefix("self.")?.split_once("->")?;
    if t_ptr != ptr || !ident(member) {
        return None;
    }
    let else_s = else_b.trim();
    if matches!(else_s, "0" | "nullptr" | "true" | "false") || uint_lit(else_s) {
        Some((ptr, member, else_s))
    } else {
        None
    }
}

fn split_top_level_params(list: &str) -> Option<Vec<&str>> {
    if list.is_empty() {
        return Some(Vec::new());
    }
    let mut out = Vec::new();
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut start = 0usize;
    let bytes = list.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => angle += 1,
            b'>' => angle = angle.checked_sub(1)?,
            b'(' => paren += 1,
            b')' => paren = paren.checked_sub(1)?,
            b',' if angle == 0 && paren == 0 => {
                out.push(list[start..i].trim());
                i += 1;
                while i < bytes.len() && bytes[i] == b' ' {
                    i += 1;
                }
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if angle != 0 || paren != 0 {
        return None;
    }
    out.push(list[start..].trim());
    Some(out)
}

pub fn candidate(t: &TargetBlock) -> bool {
    let mut parts = t.qualified_name.rsplit("::");
    let name = parts.next();
    fn strip_tpl(s: &str) -> &str {
        s.split('<').next().unwrap_or(s)
    }
    let constructor = name.map(strip_tpl) == parts.next().map(strip_tpl);
    t.ensures().iter().any(|c| {
        if name.is_some_and(|n| n.starts_with('~')) {
            return c.text == "resources_released(self)";
        }
        if constructor {
            let Some((list, _)) = t
                .bind
                .canonical_signature
                .strip_prefix("void (")
                .and_then(split_params_and_suffix)
            else {
                return false;
            };
            if initial_values(&c.text).is_some() {
                return true;
            }
            return split_top_level_params(list)
                .is_some_and(|ps| ps.len() == 1 && ps[0].ends_with(" &&"))
                && move_transfer_clauses(&c.text).is_some();
        }
        let inert_params = |list: &str| {
            split_top_level_params(list).is_some_and(|params| {
                params.into_iter().all(|p| {
                    p == "..."
                        || value_type(p)
                        || enum_like_type(p)
                        || p.ends_with(" &")
                        || p.ends_with(" &&")
                })
            })
        };
        // Empty-body void no-op methods/functions ensuring `self.f == old(self.f)`,
        // whole receiver/parameter preservation `x == old(x)`, or `true` on a
        // 0-argument free function (`t.stub.params.is_empty()`) with `modifies nothing`.
        if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
            if ret == "void"
                && split_params_and_suffix(rest).is_some_and(|(list, _)| inert_params(list))
                && (preserved_fields(&c.text).is_some()
                    || preserved_values_for_target(t, &c.text)
                    || (c.text == "true"
                        && t.stub.params.is_empty()
                        && rest.starts_with(')')
                        && matches!(t.modifies().as_slice(), [m] if m.text == "nothing")))
            {
                return true;
            }
        }
        // `std::swap(self.f, other.f)` swap or fluent move-assignment methods.
        if !t.bind.qualifiers.is_static
            && !t.bind.qualifiers.is_const
            && swap_field_clause(&c.text).is_some()
        {
            if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
                if (ret == "void" || lvalue_ref_type(ret))
                    && split_params_and_suffix(rest).is_some_and(|(list, _)| {
                        split_top_level_params(list).is_some_and(|ps| {
                            ps.len() == 1
                                && !ps[0].starts_with("const ")
                                && (ps[0].ends_with(" &") || ps[0].ends_with(" &&"))
                        })
                    })
                {
                    return true;
                }
            }
        }
        // RAII move assignment (`if (this != &x) { ... } return *this;`) requiring `&self != &x`.
        if !t.bind.qualifiers.is_static
            && !t.bind.qualifiers.is_const
            && move_transfer_clauses(&c.text).is_some_and(|(param, _)| {
                t.requires()
                    .iter()
                    .any(|req| req.text == format!("&self != &{param}"))
            })
        {
            if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
                if (ret == "void" || lvalue_ref_type(ret))
                    && split_params_and_suffix(rest).is_some_and(|(list, _)| {
                        split_top_level_params(list).is_some_and(|ps| {
                            ps.len() == 1
                                && !ps[0].starts_with("const ")
                                && ps[0].ends_with(" &&")
                        })
                    })
                {
                    return true;
                }
            }
        }
        // `return std::exchange(self.f, val)` ensuring `result == old(self.f) && self.f == val`.
        if !t.bind.qualifiers.is_static
            && !t.bind.qualifiers.is_const
            && exchange_field_clause(&c.text).is_some()
        {
            if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
                if value_type(ret)
                    && split_params_and_suffix(rest).is_some_and(|(list, _)| inert_params(list))
                {
                    return true;
                }
            }
        }
        // Simple void or fluent setters ensuring `self.f == val`, or unsigned field updates.
        if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
            if ret == "void" || lvalue_ref_type(ret) {
                if let Some((list, _)) = split_params_and_suffix(rest) {
                    let params_ok = split_top_level_params(list).is_some_and(|params| {
                        params.into_iter().all(|p| {
                            value_type(p)
                                || copyable_value_type(p)
                                || p.ends_with(" &")
                                || p.ends_with(" &&")
                        })
                    });
                    if params_ok
                        && (initial_values(&c.text).is_some()
                            || update_clauses(&c.text).is_some())
                    {
                        return true;
                    }
                }
            }
        }
        if matches!(c.text.as_str(), "result" | "!result") {
            if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
                if ret == "bool"
                    && split_params_and_suffix(rest).is_some_and(|(list, _)| inert_params(list))
                {
                    return true;
                }
            }
        }
        // Non-null string literal return (`const char* what() const noexcept { return "..."; }`).
        if c.text == "result != nullptr" {
            if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
                if ret == "const char *"
                    && split_params_and_suffix(rest).is_some_and(|(list, _)| inert_params(list))
                {
                    return true;
                }
            }
        }
        let Some(rhs) = c.text.strip_prefix("result == ") else {
            return false;
        };
        // Returning `*this` with zero or inert parameters (e.g. trivial `operator=` returning `*this`).
        if rhs == "self" && !t.bind.qualifiers.is_static {
            if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
                if lvalue_ref_type(ret)
                    && split_params_and_suffix(rest).is_some_and(|(list, _)| inert_params(list))
                {
                    return true;
                }
            }
        }
        // Constant nullptr pointer return (`return nullptr;`).
        if rhs == "nullptr" {
            if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
                if value_type(ret)
                    && !scalar(ret)
                    && split_params_and_suffix(rest).is_some_and(|(list, _)| inert_params(list))
                {
                    return true;
                }
            }
        }
        // Constant return with zero or inert parameters (`return 1;`, `[](const T&) { return true; }`, enum constants).
        if matches!(rhs, "true" | "false") || uint_lit(rhs) {
            if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
                if (scalar(ret) || (enum_like_type(ret) && uint_lit(rhs)))
                    && split_params_and_suffix(rest).is_some_and(|(list, _)| inert_params(list))
                {
                    return true;
                }
            }
        }
        // Conditional exclusive acquisition: `result == (old(self.z) == 0 && !old(self.b))`.
        if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
            if ret == "bool" && rest.starts_with(')') && !t.bind.qualifiers.is_static {
                if let Some((lhs, rhs)) = rhs
                    .strip_prefix("(old(self.")
                    .and_then(|s| s.strip_suffix("))"))
                    .and_then(|s| s.split_once(") == 0 && !old(self."))
                {
                    if ident(lhs) && ident(rhs) && lhs != rhs {
                        return true;
                    }
                }
            }
        }
        // Member or free scalar-field equality operators (`operator==` / `operator!=`).
        if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
            if ret == "bool" {
                if let Some((param_ty, _)) = split_params_and_suffix(rest) {
                    if !param_ty.is_empty() {
                        let inner = rhs
                            .strip_prefix('(')
                            .and_then(|s| s.strip_suffix(')'))
                            .unwrap_or(rhs);
                        let is_field_cmp = inner.split(" && ").all(|conj| {
                            let words: Vec<_> = conj.split_whitespace().collect();
                            matches!(words.as_slice(), [l, "==" | "!=", r]
                                if l.split_once('.').is_some_and(|(a, b)| ident(a) && ident(b))
                                && r.split_once('.').is_some_and(|(a, b)| ident(a) && ident(b)))
                        });
                        if is_field_cmp {
                            return true;
                        }
                    }
                }
            }
        }
        // 1-parameter scalar comparison against constant(s) (`param == k`, `param < k`,
        // or `param == k1 || param == k2`).
        if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
            if ret == "bool" {
                if let Some((param_ty, _)) = split_params_and_suffix(rest) {
                    if !param_ty.is_empty() && !param_ty.contains(',') && scalar(param_ty) {
                        let inner = rhs
                            .strip_prefix('(')
                            .and_then(|s| s.strip_suffix(')'))
                            .unwrap_or(rhs);
                        let words: Vec<_> = inner.split_whitespace().collect();
                        if matches!(
                            words.as_slice(),
                            [p, "==" | "!=" | "<" | "<=" | ">" | ">=", k]
                                if ident(p) && uint_lit(k)
                        ) {
                            return true;
                        }
                        if inner.contains(" || ")
                            && inner.split(" || ").all(|part| {
                                let w: Vec<_> = part.split_whitespace().collect();
                                matches!(w.as_slice(), [p, "==", k] if ident(p) && uint_lit(k))
                            })
                        {
                            return true;
                        }
                    }
                }
            }
        }
        // 1-parameter unsigned left-shift / power-of-two scaling (`n << 10` / `n * 1024`).
        if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
            if let Some((param_ty, _)) = split_params_and_suffix(rest) {
                if !param_ty.is_empty()
                    && !param_ty.contains(',')
                    && unsigned_scalar(ret)
                    && unsigned_scalar(param_ty)
                {
                    let inner = rhs
                        .strip_prefix('(')
                        .and_then(|s| s.strip_suffix(')'))
                        .unwrap_or(rhs);
                    let words: Vec<_> = inner.split_whitespace().collect();
                    if matches!(words.as_slice(), [p, "<<" | "*", k] if ident(p) && uint_lit(k)) {
                        return true;
                    }
                }
            }
        }
        // 1-parameter value-field or reference-field projection (`result == lk.hash`, `result == req.content`).
        if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
            if value_type(ret) || lvalue_ref_type(ret) {
                if let Some((list, _)) = split_params_and_suffix(rest) {
                    if let Some(params) = split_top_level_params(list) {
                        let param_ok = if lvalue_ref_type(ret) {
                            params.len() == 1 && lvalue_ref_type(params[0])
                        } else {
                            params.len() == 1 && inert_params(list)
                        };
                        if param_ok {
                            if let Some((p, f)) = rhs.split_once('.') {
                                if p != "self" && ident(p) && ident(f) {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        // Scalar parameter projection or void* -> T* static_cast projection.
        if let Some((ret, rest)) = split_signature(&t.bind.canonical_signature) {
            if ident(rhs) {
                if let Some((list, _)) = split_params_and_suffix(rest) {
                    if let Some(params) = split_top_level_params(list) {
                        if scalar(ret)
                            && !params.is_empty()
                            && inert_params(list)
                            && params.contains(&ret)
                        {
                            return true;
                        }
                        if params.len() == 1 && void_ptr_cast_param(params[0], ret) {
                            return true;
                        }
                    }
                }
            }
        }
        if !split_signature(&t.bind.canonical_signature).is_some_and(|(r, rest)| {
            rest.starts_with(')') && (value_type(r) || lvalue_ref_type(r) || copyable_value_type(r))
        }) {
            return false;
        }
        if rhs == "self" {
            return !t.bind.qualifiers.is_static
                && split_signature(&t.bind.canonical_signature)
                    .is_some_and(|(r, _)| lvalue_ref_type(r));
        }
        if matches!(rhs, "true" | "false") || uint_lit(rhs) {
            return true;
        }
        if if_nonnull_deref_clause(rhs).is_some() {
            return true;
        }
        let inner = rhs
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .unwrap_or(rhs);
        let field = |x: &str| x.strip_prefix("self.").is_some_and(ident);
        let field_path = |x: &str| {
            x.strip_prefix("self.")
                .is_some_and(|p| !p.is_empty() && p.split('.').all(ident))
        };
        let addr_field_path = |x: &str| {
            x.strip_prefix("&self.")
                .is_some_and(|p| !p.is_empty() && p.split('.').all(ident))
        };
        let deref_field_path = |x: &str| {
            x.strip_prefix("*self.")
                .is_some_and(|p| {
                    !p.is_empty()
                        && p.split('.').all(ident)
                        && t.requires()
                            .iter()
                            .any(|req| req.text == format!("self.{p} != nullptr"))
                })
        };
        let deref_member_path = |x: &str| {
            x.strip_prefix("self.")
                .and_then(|s| s.split_once("->"))
                .is_some_and(|(p, m)| {
                    !p.is_empty()
                        && p.split('.').all(ident)
                        && ident(m)
                        && t.requires()
                            .iter()
                            .any(|req| req.text == format!("self.{p} != nullptr"))
                })
        };
        if inner.contains("&&") || inner.contains("||") {
            return inner
                .split(" && ")
                .flat_map(|s| s.split(" || "))
                .map(|part| part.trim().trim_start_matches(['!', '(']).trim_end_matches(')').trim())
                .all(|atom| {
                    let words: Vec<_> = atom.split_whitespace().collect();
                    match words.as_slice() {
                        [x] => field(x),
                        [x, "==" | "!=", "0" | "nullptr"] => field_path(x),
                        [x, ">", "0"] => field_path(x),
                        _ => false,
                    }
                });
        }
        let words: Vec<_> = inner.split_whitespace().collect();
        match words.as_slice() {
            [x] => {
                field(x.trim_start_matches('!'))
                    || field_path(x)
                    || addr_field_path(x)
                    || deref_field_path(x)
                    || deref_member_path(x)
            }
            [x, "+" | "-" | "*", k] if uint_lit(k) => field_path(x),
            [x, "+" | "-" | "*", y] => field_path(x) && field_path(y),
            [x, "==" | "!=" | ">", "0"] => field_path(x) || deref_member_path(x),
            [x, "==" | "!=", "nullptr"] => field_path(x),
            [x, "==" | "!=" | "<" | "<=" | ">" | ">=", k] if uint_lit(k) => {
                field_path(x) || deref_member_path(x)
            }
            [x, "==" | "!=" | "<" | "<=" | ">" | ">=", y] => field_path(x) && field_path(y),
            [x, "%", m] => field_path(x) && m.parse::<u128>().is_ok_and(|v| v > 1 && v.is_power_of_two()),
            _ => false,
        }
    })
}

// Each field gets one stable slot even when referenced more than once.
fn field_slot(f: &str, fields: &mut Vec<String>) -> usize {
    4 * (1 + fields.iter().position(|x| x == f).unwrap_or_else(|| {
        fields.push(f.to_owned());
        fields.len() - 1
    }))
}

fn boolean(p: &Predicate, fields: &mut Vec<String>) -> (String, String, String) {
    match p {
        Predicate::Field(f) => {
            let slot = field_slot(f, fields);
            (
                format!("self.{f}"),
                format!("cell (literal {slot})"),
                format!("m {slot}"),
            )
        }
        Predicate::Null(f) => {
            let slot = field_slot(f, fields);
            (
                format!("self.{f} == nullptr"),
                format!("equal (cell (literal {slot})) (literal 0)"),
                format!("bit (eqb (m {slot}) 0)"),
            )
        }
        Predicate::NonNull(f) => {
            let slot = field_slot(f, fields);
            (
                format!("self.{f} != nullptr"),
                format!("nonzero (cell (literal {slot}))"),
                format!("bit (truth (m {slot}))"),
            )
        }
        Predicate::Zero(f) => {
            let slot = field_slot(f, fields);
            (
                format!("self.{f} == 0"),
                format!("equal (cell (literal {slot})) (literal 0)"),
                format!("bit (eqb (m {slot}) 0)"),
            )
        }
        Predicate::NonZero(f) => {
            let slot = field_slot(f, fields);
            (
                format!("self.{f} != 0"),
                format!("nonzero (cell (literal {slot}))"),
                format!("bit (truth (m {slot}))"),
            )
        }
        Predicate::GtZero(f) => {
            let slot = field_slot(f, fields);
            (
                format!("self.{f} > 0"),
                format!("nonzero (cell (literal {slot}))"),
                format!("bit (truth (m {slot}))"),
            )
        }
        Predicate::Not(x) => {
            let (clause, term, value) = boolean(x, fields);
            (
                format!("!{clause}"),
                format!("negate ({term})"),
                format!("bit (not (truth ({value})))"),
            )
        }
        Predicate::And(l, r) | Predicate::Or(l, r) => {
            let (a, x, u) = boolean(l, fields);
            let (b, y, v) = boolean(r, fields);
            let (op, term) = if matches!(p, Predicate::And(..)) {
                ("&&", "both")
            } else {
                ("||", "either")
            };
            (
                format!("({a} {op} {b})"),
                format!("{term} ({x}) ({y})"),
                format!("bit (truth ({u}) {op} truth ({v}))"),
            )
        }
    }
}

fn write_sequence(
    parameters: &[String],
    writes: &std::collections::BTreeMap<String, Initial>,
    clause: &str,
) -> Option<(String, String, Vec<String>)> {
    let mut expected = initial_values(clause)?;
    let mut body = "skip".to_owned();
    let mut result = "m".to_owned();
    let mut names = Vec::new();
    for (index, (key, value)) in writes.iter().enumerate() {
        let slot = 4 * (index + 1);
        names.push(key.clone());
        let (name, expr, term) = match value {
            Initial::Parameter(i) => (
                parameters.get(*i)?.clone(),
                format!("input {i}"),
                format!("args {i}"),
            ),
            Initial::AddressOfParameter(i) => (
                format!("&{}", parameters.get(*i)?),
                format!("input {i}"),
                format!("args {i}"),
            ),
            Initial::Zero => ("0".to_owned(), "literal 0".into(), "0".into()),
            Initial::Bool(b) => (
                if *b { "true" } else { "false" }.to_owned(),
                format!("literal {}", u8::from(*b)),
                u8::from(*b).to_string(),
            ),
            Initial::Literal(v) => (v.to_string(), format!("literal {v}"), v.to_string()),
            Initial::Field(src) => {
                if writes.len() != 1 || src == key {
                    return None;
                }
                names.push(src.clone());
                (
                    format!("old(self.{src})"),
                    "cell (literal 8)".into(),
                    "m 8".into(),
                )
            }
        };
        if expected.remove(key.as_str()).is_some_and(|want| match value {
            Initial::Zero => !matches!(want, "0" | "nullptr"),
            _ => name != want,
        }) {
            return None;
        }
        body = format!("sequence ({body}) (write (literal {slot}) ({expr}))");
        result = format!("put ({result}) {slot} ({term})");
    }
    if !expected.is_empty() {
        return None;
    }
    Some((body, result, names))
}

fn constructor_postcondition(t: &TargetBlock) -> String {
    t.ensures()
        .iter()
        .map(|c| c.text.as_str())
        .collect::<Vec<_>>()
        .join(" && ")
}

/// Prefer a single equation for all constructor postconditions. If
/// another predicate is outside this model, keep the individual equation
/// as partial evidence. Only constructor_contract can establish the frame.
pub fn member_equation(t: &TargetBlock, member: &Member) -> Option<Equation> {
    if matches!(member, Member::Constructor { .. }) {
        if let Some(eq) = equation(member, &constructor_postcondition(t)) {
            return Some(eq);
        }
    }
    t.ensures()
        .into_iter()
        .find_map(|c| equation_for_target(t, member, &c.text))
}

pub fn equation_for_target(t: &TargetBlock, member: &Member, clause: &str) -> Option<Equation> {
    if matches!(member, Member::NoOp) && clause == "true" {
        if t.stub.params.is_empty()
            && split_signature(&t.bind.canonical_signature)
                .is_some_and(|(ret, rest)| ret == "void" && rest.starts_with(')'))
            && matches!(t.modifies().as_slice(), [m] if m.text == "nothing")
        {
            return Some(Equation {
                clause: clause.into(),
                code: "skip".into(),
                result: "m".into(),
                fields: vec![],
            });
        }
        return None;
    }
    let required_nonnull = match member {
        Member::Getter(Read::DerefField(f)) => Some(f.as_str()),
        Member::Getter(Read::DerefMemberField { ptr, .. })
        | Member::Getter(Read::DerefMemberCompareConst { ptr, .. }) => Some(ptr.as_str()),
        _ => None,
    };
    if let Some(f) = required_nonnull {
        if !t
            .requires()
            .iter()
            .any(|req| req.text == format!("self.{f} != nullptr"))
        {
            return None;
        }
    }
    if let Member::MoveAssign { param, .. } = member {
        if !t
            .requires()
            .iter()
            .any(|req| req.text == format!("&self != &{param}"))
        {
            return None;
        }
    }
    equation(member, clause)
}

pub fn equation(member: &Member, clause: &str) -> Option<Equation> {
    let (code, result, fields) = match member {
        Member::Cleanup {
            unless_minus_one, ..
        } => {
            if clause != "resources_released(self)" {
                return None;
            }
            // Slot 4 is the sentinel test, slot 8 is the call event. The
            // callee effect is an explicit premise of interpreting this as release.
            let call = "write (literal 8) (literal 1)";
            if let Some(f) = unless_minus_one {
                (
                    format!("branch (cell (literal 4)) skip ({call})"),
                    "cond (truth (m 4)) m (put m 8 1)".into(),
                    vec![f.clone()],
                )
            } else {
                (call.into(), "put m 8 1".into(), vec![])
            }
        }
        Member::Getter(read) => {
            let (expr, want, fields) = match read {
                Read::Field(f) | Read::EnumField(f) | Read::RefField(f) | Read::CopyField(f)
                    if clause == format!("result == self.{f}") =>
                {
                    ("cell (literal 4)".into(), "m 4".into(), vec![f.clone()])
                }
                Read::NonNullStringLiteral if clause == "result != nullptr" => {
                    ("literal 1".into(), "1".into(), vec![])
                }
                Read::NullPtr if clause == "result == nullptr" => {
                    ("literal 0".into(), "0".into(), vec![])
                }
                Read::SelfRef if clause == "result == self" => {
                    ("literal 4".into(), "4".into(), vec![])
                }
                Read::AddrOfField(f) if clause == format!("result == &self.{f}") => {
                    ("literal 4".into(), "4".into(), vec![f.clone()])
                }
                Read::DerefField(f) if clause == format!("result == *self.{f}") => {
                    return Some(Equation {
                        clause: clause.into(),
                        code: "branch (nonzero (cell (literal 4))) (finish 1 (cell (cell (literal 4))) (literal 0)) (pointer_guard (literal 0))".into(),
                        result: "cond (truth (bit (truth (m 4)))) (put (put (put m 0 1) 1 (m (m 4))) 3 0) (put m 0 6)".into(),
                        fields: vec![f.clone()],
                    });
                }
                Read::DerefMemberField { ptr, member }
                    if clause == format!("result == self.{ptr}->{member}") =>
                {
                    return Some(Equation {
                        clause: clause.into(),
                        code: "branch (nonzero (cell (literal 4))) (finish 1 (cell (cell (literal 4))) (literal 0)) (pointer_guard (literal 0))".into(),
                        result: "cond (truth (bit (truth (m 4)))) (put (put (put m 0 1) 1 (m (m 4))) 3 0) (put m 0 6)".into(),
                        fields: vec![ptr.clone()],
                    });
                }
                Read::DerefMemberCompareConst {
                    ptr,
                    member,
                    value,
                    op,
                } if clause == format!("result == (self.{ptr}->{member} {op} {value})") => {
                    let (expr, want) = match op.as_str() {
                        "==" => (
                            format!("equal (cell (cell (literal 4))) (literal {value})"),
                            format!("bit (eqb (m (m 4)) {value})"),
                        ),
                        "!=" => (
                            format!("negate (equal (cell (cell (literal 4))) (literal {value}))"),
                            format!("bit (not (truth (bit (eqb (m (m 4)) {value}))))"),
                        ),
                        "<" => (
                            format!("less (cell (cell (literal 4))) (literal {value})"),
                            format!("bit (ltb (m (m 4)) {value})"),
                        ),
                        "<=" => (
                            format!("less_equal (cell (cell (literal 4))) (literal {value})"),
                            format!("bit (leb (m (m 4)) {value})"),
                        ),
                        ">" => (
                            format!("less (literal {value}) (cell (cell (literal 4)))"),
                            format!("bit (ltb {value} (m (m 4)))"),
                        ),
                        ">=" => (
                            format!("less_equal (literal {value}) (cell (cell (literal 4)))"),
                            format!("bit (leb {value} (m (m 4)))"),
                        ),
                        _ => return None,
                    };
                    return Some(Equation {
                        clause: clause.into(),
                        code: format!(
                            "branch (nonzero (cell (literal 4))) (finish 1 ({expr}) (literal 0)) (pointer_guard (literal 0))"
                        ),
                        result: format!(
                            "cond (truth (bit (truth (m 4)))) (put (put (put m 0 1) 1 ({want})) 3 0) (put m 0 6)"
                        ),
                        fields: vec![ptr.clone()],
                    });
                }
                Read::IfNonNullDerefMember {
                    ptr,
                    member,
                    else_val,
                } => {
                    let rhs = clause.strip_prefix("result == ")?;
                    let (want_ptr, want_member, want_else) = if_nonnull_deref_clause(rhs)?;
                    if want_ptr != ptr || want_member != member {
                        return None;
                    }
                    let else_ok = match want_else {
                        "0" | "nullptr" | "false" => *else_val == 0,
                        "true" => *else_val == 1,
                        other => other.parse::<u128>().ok() == Some(*else_val),
                    };
                    if !else_ok {
                        return None;
                    }
                    return Some(Equation {
                        clause: clause.into(),
                        code: format!(
                            "branch (nonzero (cell (literal 4))) (finish 1 (cell (cell (literal 4))) (literal 0)) (finish 1 (literal {else_val}) (literal 0))"
                        ),
                        result: format!(
                            "cond (truth (bit (truth (m 4)))) (put (put (put m 0 1) 1 (m (m 4))) 3 0) (put (put (put m 0 1) 1 {else_val}) 3 0)"
                        ),
                        fields: vec![ptr.clone()],
                    });
                }
                Read::Constant { value, is_bool } => {
                    let matches_clause = if *is_bool {
                        let b = *value != 0;
                        clause == format!("result == {b}")
                            || (b && clause == "result")
                            || (!b && clause == "!result")
                    } else {
                        clause == format!("result == {value}")
                    };
                    if !matches_clause {
                        return None;
                    }
                    (format!("literal {value}"), value.to_string(), vec![])
                }
                Read::Parameter { name, index } if clause == format!("result == {name}") => (
                    format!("input {index}"),
                    format!("args {index}"),
                    vec![],
                ),
                Read::CompareZero { field, op } => {
                    let expected = match op.as_str() {
                        "==" => format!("result == (self.{field} == 0)"),
                        "!=" => format!("result == (self.{field} != 0)"),
                        ">" => format!("result == (self.{field} > 0)"),
                        _ => return None,
                    };
                    let alt_nonzero = op == ">" && clause == format!("result == (self.{field} != 0)");
                    if clause != expected && !alt_nonzero {
                        return None;
                    }
                    match op.as_str() {
                        "==" => (
                            "equal (cell (literal 4)) (literal 0)".into(),
                            "bit (eqb (m 4) 0)".into(),
                            vec![field.clone()],
                        ),
                        "!=" | ">" => (
                            "nonzero (cell (literal 4))".into(),
                            "bit (truth (m 4))".into(),
                            vec![field.clone()],
                        ),
                        _ => return None,
                    }
                }
                Read::CompareConst { field, value, op } => {
                    if clause != format!("result == (self.{field} {op} {value})") {
                        return None;
                    }
                    let (expr, want) = match op.as_str() {
                        "==" => (
                            format!("equal (cell (literal 4)) (literal {value})"),
                            format!("bit (eqb (m 4) {value})"),
                        ),
                        "!=" => (
                            format!("negate (equal (cell (literal 4)) (literal {value}))"),
                            format!("bit (not (truth (bit (eqb (m 4) {value}))))"),
                        ),
                        "<" => (
                            format!("less (cell (literal 4)) (literal {value})"),
                            format!("bit (ltb (m 4) {value})"),
                        ),
                        "<=" => (
                            format!("less_equal (cell (literal 4)) (literal {value})"),
                            format!("bit (leb (m 4) {value})"),
                        ),
                        ">" => (
                            format!("less (literal {value}) (cell (literal 4))"),
                            format!("bit (ltb {value} (m 4))"),
                        ),
                        ">=" => (
                            format!("less_equal (literal {value}) (cell (literal 4))"),
                            format!("bit (leb {value} (m 4))"),
                        ),
                        _ => return None,
                    };
                    (expr, want, vec![field.clone()])
                }
                Read::CompareFields { left, right, op } if left != right => {
                    if clause != format!("result == (self.{left} {op} self.{right})") {
                        return None;
                    }
                    let (expr, want) = match op.as_str() {
                        "==" => (
                            "equal (cell (literal 4)) (cell (literal 8))".into(),
                            "bit (eqb (m 4) (m 8))".into(),
                        ),
                        "!=" => (
                            "negate (equal (cell (literal 4)) (cell (literal 8)))".into(),
                            "bit (not (truth (bit (eqb (m 4) (m 8)))))".into(),
                        ),
                        "<" => (
                            "less (cell (literal 4)) (cell (literal 8))".into(),
                            "bit (ltb (m 4) (m 8))".into(),
                        ),
                        "<=" => (
                            "less_equal (cell (literal 4)) (cell (literal 8))".into(),
                            "bit (leb (m 4) (m 8))".into(),
                        ),
                        ">" => (
                            "less (cell (literal 8)) (cell (literal 4))".into(),
                            "bit (ltb (m 8) (m 4))".into(),
                        ),
                        ">=" => (
                            "less_equal (cell (literal 8)) (cell (literal 4))".into(),
                            "bit (leb (m 8) (m 4))".into(),
                        ),
                        _ => return None,
                    };
                    (expr, want, vec![left.clone(), right.clone()])
                }
                Read::ParamCompareConst {
                    name,
                    index,
                    value,
                    op,
                } => {
                    if clause != format!("result == ({name} {op} {value})") {
                        return None;
                    }
                    let (expr, want) = match op.as_str() {
                        "==" => (
                            format!("equal (input {index}) (literal {value})"),
                            format!("bit (eqb (args {index}) {value})"),
                        ),
                        "!=" => (
                            format!("negate (equal (input {index}) (literal {value}))"),
                            format!("bit (not (truth (bit (eqb (args {index}) {value}))))"),
                        ),
                        "<" => (
                            format!("less (input {index}) (literal {value})"),
                            format!("bit (ltb (args {index}) {value})"),
                        ),
                        "<=" => (
                            format!("less_equal (input {index}) (literal {value})"),
                            format!("bit (leb (args {index}) {value})"),
                        ),
                        ">" => (
                            format!("less (literal {value}) (input {index})"),
                            format!("bit (ltb {value} (args {index}))"),
                        ),
                        ">=" => (
                            format!("less_equal (literal {value}) (input {index})"),
                            format!("bit (leb {value} (args {index}))"),
                        ),
                        _ => return None,
                    };
                    (expr, want, vec![])
                }
                Read::ParamCompareAny {
                    name,
                    index,
                    values,
                } => {
                    if values.len() < 2 {
                        return None;
                    }
                    let expected_inner = values
                        .iter()
                        .map(|v| format!("{name} == {v}"))
                        .collect::<Vec<_>>()
                        .join(" || ");
                    if clause != format!("result == ({expected_inner})") {
                        return None;
                    }
                    let first = values[0];
                    let mut expr = format!("equal (input {index}) (literal {first})");
                    let mut want = format!("bit (eqb (args {index}) {first})");
                    for &v in &values[1..] {
                        expr = format!("either ({expr}) (equal (input {index}) (literal {v}))");
                        want = format!(
                            "bit (truth ({want}) || truth (bit (eqb (args {index}) {v})))"
                        );
                    }
                    (expr, want, vec![])
                }
                Read::ParamShiftLeft {
                    name,
                    index,
                    shift,
                    width,
                } => {
                    let factor = 1u128.checked_shl(*shift)?;
                    let modulus = 1u128.checked_shl(*width)?;
                    let ok = clause == format!("result == ({name} << {shift})")
                        || clause == format!("result == {name} << {shift}")
                        || clause == format!("result == ({name} * {factor})")
                        || clause == format!("result == {name} * {factor}");
                    if !ok {
                        return None;
                    }
                    (
                        format!("multiply {modulus} (input {index}) (literal {factor})"),
                        format!("(args {index} * {factor}) % {modulus}"),
                        vec![],
                    )
                }
                Read::ParamField { param, field }
                    if clause == format!("result == {param}.{field}") =>
                {
                    ("input 0".into(), "args 0".into(), vec![field.clone()])
                }
                Read::CompareNullPtr { field, is_not_null } => {
                    let expected = if *is_not_null {
                        format!("result == (self.{field} != nullptr)")
                    } else {
                        format!("result == (self.{field} == nullptr)")
                    };
                    if clause != expected {
                        return None;
                    }
                    if *is_not_null {
                        (
                            "nonzero (cell (literal 4))".into(),
                            "bit (truth (m 4))".into(),
                            vec![field.clone()],
                        )
                    } else {
                        (
                            "equal (cell (literal 4)) (literal 0)".into(),
                            "bit (eqb (m 4) 0)".into(),
                            vec![field.clone()],
                        )
                    }
                }
                Read::MaskPowerOfTwo { field, modulus }
                    if clause == format!("result == (self.{field} % {modulus})") =>
                {
                    (
                        format!("convert {modulus} (cell (literal 4))"),
                        format!("m 4 % {modulus}"),
                        vec![field.clone()],
                    )
                }
                Read::FieldCompareParam {
                    param,
                    pairs,
                    negated,
                } => {
                    if pairs.is_empty() || (*negated && pairs.len() != 1) {
                        return None;
                    }
                    let op = if *negated { "!=" } else { "==" };
                    let expected_inner = pairs
                        .iter()
                        .map(|(lf, rf)| format!("self.{lf} {op} {param}.{rf}"))
                        .collect::<Vec<_>>()
                        .join(" && ");
                    if clause != format!("result == ({expected_inner})") {
                        return None;
                    }
                    let fields: Vec<String> = pairs.iter().map(|(lf, _)| lf.clone()).collect();
                    if *negated {
                        (
                            "negate (equal (cell (literal 4)) (input 0))".into(),
                            "bit (not (truth (bit (eqb (m 4) (args 0)))))".into(),
                            fields,
                        )
                    } else {
                        let mut code = "equal (cell (literal 4)) (input 0)".to_owned();
                        let mut want = "bit (eqb (m 4) (args 0))".to_owned();
                        for i in 1..pairs.len() {
                            let slot = 4 * (i + 1);
                            code = format!("both ({code}) (equal (cell (literal {slot})) (input {i}))");
                            want = format!(
                                "bit (truth ({want}) && truth (bit (eqb (m {slot}) (args {i}))))"
                            );
                        }
                        (code, want, fields)
                    }
                }
                Read::ParamFieldCompare {
                    left_param,
                    right_param,
                    fields,
                    negated,
                } => {
                    if fields.is_empty() || (*negated && fields.len() != 1) {
                        return None;
                    }
                    let op = if *negated { "!=" } else { "==" };
                    let expected_inner = fields
                        .iter()
                        .map(|f| format!("{left_param}.{f} {op} {right_param}.{f}"))
                        .collect::<Vec<_>>()
                        .join(" && ");
                    if clause != format!("result == ({expected_inner})") {
                        return None;
                    }
                    let n = fields.len();
                    if *negated {
                        (
                            "negate (equal (input 0) (input 1))".into(),
                            "bit (not (truth (bit (eqb (args 0) (args 1)))))".into(),
                            fields.clone(),
                        )
                    } else {
                        let mut code = format!("equal (input 0) (input {n})");
                        let mut want = format!("bit (eqb (args 0) (args {n}))");
                        for i in 1..n {
                            let r = n + i;
                            code = format!("both ({code}) (equal (input {i}) (input {r}))");
                            want = format!(
                                "bit (truth ({want}) && truth (bit (eqb (args {i}) (args {r}))))"
                            );
                        }
                        (code, want, fields.clone())
                    }
                }
                Read::Predicate(p) => {
                    let mut fields = Vec::new();
                    let (rhs, term, value) = boolean(p, &mut fields);
                    if clause != format!("result == {rhs}") {
                        return None;
                    }
                    (term, value, fields)
                }
                Read::Arithmetic {
                    left,
                    op,
                    right,
                    width,
                } if left != right
                    && clause == format!("result == self.{left} {op} self.{right}") =>
                {
                    let modulus = 1u128.checked_shl(*width)?;
                    let (name, calc) = match op.as_str() {
                        "+" => ("add", "m 4 + m 8".into()),
                        "-" => ("subtract", format!("m 4 + {modulus} - m 8")),
                        "*" => ("multiply", "m 4 * m 8".into()),
                        _ => return None,
                    };
                    (
                        format!("{name} {modulus} (cell (literal 4)) (cell (literal 8))"),
                        format!("({calc}) % {modulus}"),
                        vec![left.clone(), right.clone()],
                    )
                }
                Read::ArithmeticConst {
                    field,
                    op,
                    value,
                    width,
                } if clause == format!("result == self.{field} {op} {value}") => {
                    let modulus = 1u128.checked_shl(*width)?;
                    let (name, calc) = match op.as_str() {
                        "+" => ("add", format!("m 4 + {value}")),
                        "-" => ("subtract", format!("m 4 + {modulus} - {value}")),
                        "*" => ("multiply", format!("m 4 * {value}")),
                        _ => return None,
                    };
                    (
                        format!("{name} {modulus} (cell (literal 4)) (literal {value})"),
                        format!("({calc}) % {modulus}"),
                        vec![field.clone()],
                    )
                }
                _ => return None,
            };
            (
                format!("finish 1 ({expr}) (literal 0)"),
                format!("put (put (put m 0 1) 1 ({want})) 3 0"),
                fields,
            )
        }
        Member::Constructor { parameters, fields } => write_sequence(parameters, fields, clause)?,
        Member::MoveConstructor { param, transfers } | Member::MoveAssign { param, transfers } => {
            let (want_param, expected) = move_transfer_clauses(clause)?;
            if want_param != *param || expected.is_empty() || transfers.is_empty() {
                return None;
            }
            let mut body = "skip".to_owned();
            let mut result = "m".to_owned();
            let mut names = Vec::new();
            let mut matched = 0usize;
            for (index, (field, reset)) in transfers.iter().enumerate() {
                let s_self = 4 * (2 * index + 1);
                let s_src = 4 * (2 * index + 2);
                let (expr, term, valid_rhs): (String, String, Vec<String>) = match reset {
                    Initial::Zero => (
                        "literal 0".into(),
                        "0".into(),
                        vec!["0".into(), "nullptr".into()],
                    ),
                    Initial::Bool(b) => {
                        let n = if *b { "1" } else { "0" };
                        (format!("literal {n}"), n.into(), vec![b.to_string()])
                    }
                    Initial::Literal(v) => {
                        (format!("literal {v}"), v.to_string(), vec![v.to_string()])
                    }
                    _ => return None,
                };
                if let Some(want_rhs) = expected.get(field.as_str()) {
                    if !valid_rhs.iter().any(|r| r == want_rhs) {
                        return None;
                    }
                    matched += 1;
                }
                names.push(field.clone());
                body = format!(
                    "sequence ({body}) (sequence (write (literal {s_self}) (cell (literal {s_src}))) (write (literal {s_src}) ({expr})))"
                );
                result = format!("put (put ({result}) {s_self} (m {s_src})) {s_src} {term}");
            }
            if matched != expected.len() {
                return None;
            }
            if matches!(member, Member::MoveAssign { .. }) {
                (
                    format!("branch (input 0) ({body}) skip"),
                    format!("cond (truth (args 0)) ({result}) m"),
                    names,
                )
            } else {
                (body, result, names)
            }
        }
        Member::ExchangeField {
            field,
            parameters,
            replacement,
        } => {
            let (want_field, want_rhs) = exchange_field_clause(clause)?;
            if want_field != field {
                return None;
            }
            let (expr, term, valid_rhs): (String, String, Vec<String>) = match replacement {
                Initial::Zero => (
                    "literal 0".into(),
                    "0".into(),
                    vec!["0".into(), "nullptr".into()],
                ),
                Initial::Bool(b) => {
                    let n = if *b { "1" } else { "0" };
                    (format!("literal {n}"), n.into(), vec![b.to_string()])
                }
                Initial::Literal(v) => (format!("literal {v}"), v.to_string(), vec![v.to_string()]),
                Initial::Parameter(i) => (
                    format!("input {i}"),
                    format!("args {i}"),
                    vec![parameters.get(*i)?.clone()],
                ),
                _ => return None,
            };
            if !valid_rhs.iter().any(|r| r == want_rhs) {
                return None;
            }
            (
                format!("cleanup (finish 1 (cell (literal 4)) (literal 0)) (write (literal 4) ({expr}))"),
                format!("put (put (put (put (put (put (put (put (put m 0 1) 1 (m 4)) 3 0) 0 0) 4 ({term})) 0 1) 1 (m 4)) 2 (m 2)) 3 0"),
                vec![field.clone()],
            )
        }
        Member::SwapField { param, field } => {
            let (want_param, want_field) = swap_field_clause(clause)?;
            if want_param != param || want_field != field {
                return None;
            }
            (
                "sequence (sequence (write (literal 12) (cell (literal 4))) (write (literal 4) (cell (literal 8)))) (write (literal 8) (cell (literal 12)))".into(),
                "put (put (put m 12 (m 4)) 4 (m 8)) 8 (m 4)".into(),
                vec![field.clone()],
            )
        }
        Member::Setter {
            parameters,
            assignments,
        } => write_sequence(parameters, assignments, clause)?,
        Member::UpdateFields {
            parameters,
            updates,
        } => {
            let mut expected = update_clauses(clause)?;
            if updates.is_empty() {
                return None;
            }
            let mut body = "skip".to_owned();
            let mut result = "m".to_owned();
            let mut names = Vec::new();
            for (index, upd) in updates.iter().enumerate() {
                let slot = 4 * (index + 1);
                names.push(upd.field.clone());
                let (delta_name, expr, term) = match &upd.delta {
                    Initial::Parameter(i) => (
                        parameters.get(*i)?.clone(),
                        format!("input {i}"),
                        format!("args {i}"),
                    ),
                    Initial::Zero => ("0".to_owned(), "literal 0".into(), "0".into()),
                    Initial::Literal(v) => (v.to_string(), format!("literal {v}"), v.to_string()),
                    Initial::Bool(_) | Initial::Field(_) | Initial::AddressOfParameter(_) => {
                        return None;
                    }
                };
                if let Some((op, want_delta)) = expected.remove(upd.field.as_str()) {
                    if upd.subtract != (op == '-') || want_delta != delta_name {
                        return None;
                    }
                }
                let modulus = 1u128.checked_shl(upd.width)?;
                let (op_name, calc) = if upd.subtract {
                    ("subtract", format!("m {slot} + {modulus} - {term}"))
                } else {
                    ("add", format!("m {slot} + {term}"))
                };
                body = format!(
                    "sequence ({body}) (write (literal {slot}) ({op_name} {modulus} (cell (literal {slot})) ({expr})))"
                );
                result = format!("put ({result}) {slot} (({calc}) % {modulus})");
            }
            if !expected.is_empty() {
                return None;
            }
            (body, result, names)
        }
        Member::ConditionalSet {
            zero_field,
            bool_field,
        } => {
            if clause != format!("result == (old(self.{zero_field}) == 0 && !old(self.{bool_field}))")
            {
                return None;
            }
            (
                "branch (both (negate (cell (literal 4))) (negate (cell (literal 8)))) \
                 (sequence (write (literal 8) (literal 1)) (finish 1 (literal 1) (literal 0))) \
                 (finish 1 (literal 0) (literal 0))"
                    .into(),
                "cond (truth (bit (truth (bit (not (truth (m 4)))) && truth (bit (not (truth (m 8))))))) \
                 (put (put (put (put m 8 1) 0 1) 1 1) 3 0) \
                 (put (put (put m 0 1) 1 0) 3 0)"
                    .into(),
                vec![zero_field.clone(), bool_field.clone()],
            )
        }
        Member::EmptyDestructor => {
            if clause != "resources_released(self)" {
                return None;
            }
            ("skip".into(), "m".into(), vec![])
        }
        Member::NoOp => {
            let fields = if let Some(fields) = preserved_fields(clause) {
                fields
            } else if preserved_values(clause).is_some() {
                vec![]
            } else {
                return None;
            };
            ("skip".into(), "m".into(), fields)
        }
    };
    Some(Equation {
        clause: clause.into(),
        code,
        result,
        fields,
    })
}

pub fn source_text(evidence: &serde_json::Value, code: &str) -> Result<String, crate::VerifyError> {
    let digest = contracts_schema::canonical_json_sha256(evidence)?;
    let library = contracts_antt::find_library("lifetime/Lifetime")
        .ok_or_else(|| crate::VerifyError::IntegrityViolation("missing lifetime library".into()))?;
    Ok(format!(
        "-- {digest}\nfrom std.Path use ◌≡◌, refl\n{}\n{code}",
        library.content
    ))
}

fn singleton(clauses: Vec<&contracts_sidecar::ContractClause>, expected: &str) -> bool {
    matches!(clauses.as_slice(), [clause] if clause.text == expected)
}

/// The complete direct-read scalar fragment used by `getter_backend`.
/// In the Lifetime state, slots 0..=3 are control, return and exception
/// metadata. The theorem fixes the whole post-state and leaves every object
/// and external slot unchanged.
pub fn pure_projection(t: &TargetBlock, field: &str) -> bool {
    read_contract(t, field, None)
}

/// A named guard restricts callers only. The read theorem must still
/// establish the result for every initialized field value.
pub(crate) fn read_contract(t: &TargetBlock, field: &str, guard: Option<&str>) -> bool {
    !field.contains('.') && getter_contract(t, &format!("result == self.{field}"), guard)
}

pub(crate) fn getter_contract(t: &TargetBlock, post: &str, guard: Option<&str>) -> bool {
    let Some((result, suffix)) = t.bind.canonical_signature.split_once(" ()") else {
        return false;
    };
    scalar(result) && pure_getter(t, post, guard, suffix)
}

pub(crate) fn reference_contract(
    t: &TargetBlock,
    field: &str,
    suffix: &str,
    guard: Option<&str>,
) -> bool {
    ident(field) && pure_getter(t, &format!("result == self.{field}"), guard, suffix)
}

pub(crate) fn pure_getter(t: &TargetBlock, post: &str, guard: Option<&str>, suffix: &str) -> bool {
    t.bind.template_context.is_empty() && getter_clauses(t, post, guard, suffix)
}

/// The primary definition returns a scalar, pointer or direct field reference
/// without a dependent conversion. Specializations with different bodies are separate
/// definitions and need their own evidence.
pub fn primary_read_contract(
    t: &TargetBlock,
    member: &Member,
    eq: &Equation,
    read: &contracts_frontend_cpp::members::PrimaryRead,
) -> bool {
    let Some((_, suffix)) = t.bind.canonical_signature.split_once("()") else {
        return false;
    };
    let guards: Vec<_> = t.antt_decls.iter().map(|d| d.name.as_str()).collect();
    read.matches(t, member)
        && !t.bind.template_context.is_empty()
        && match member {
            Member::Getter(Read::DerefField(field)) => {
                direct::dereference_requirements(t, &guards, field)
                    && getter_frame(t, &eq.clause, suffix, guards.len() + 1)
            }
            _ => getter_requirements(t, &eq.clause, &guards, suffix),
        }
        && (!matches!(member, Member::Getter(Read::RefField(_) | Read::DerefField(_)))
            || matches!(t.stub.params.as_slice(), [p]
                if p.name == "self" && p.is_ref && p.is_const == t.bind.qualifiers.is_const))
        && equation(member, &eq.clause).is_some_and(|actual| {
            actual.code == eq.code && actual.result == eq.result && actual.fields == eq.fields
        })
}

/// The selected method must be independent of substitution. Rebuild the
/// equation so a different return value cannot reuse the same evidence.
pub fn primary_boolean_contract(
    t: &TargetBlock,
    member: &Member,
    eq: &Equation,
    method: &contracts_frontend_cpp::members::PrimaryBoolean,
) -> bool {
    let Some(suffix) = t.bind.canonical_signature.strip_prefix("bool ()") else {
        return false;
    };
    let guards: Vec<_> = t.antt_decls.iter().map(|d| d.name.as_str()).collect();
    method.matches(t, member)
        && !t.bind.template_context.is_empty()
        && matches!(t.stub.params.as_slice(), [p] if p.name == "self" && p.is_ref && p.is_const == t.bind.qualifiers.is_const)
        && getter_requirements(t, &eq.clause, &guards, suffix)
        && equation(member, &eq.clause).is_some_and(|actual| {
            actual.code == eq.code && actual.result == eq.result && actual.fields == eq.fields
        })
}

/// The whole modeled frame is unchanged. Only named fields declared on
/// the primary receiver may occur in a field preservation clause.
pub fn primary_empty_contract(
    t: &TargetBlock,
    member: &Member,
    eq: &Equation,
    method: &contracts_frontend_cpp::members::PrimaryEmpty,
) -> bool {
    if !matches!(member, Member::NoOp)
        || !method.matches(t, &eq.fields)
        || t.bind.ownership.as_deref() != Some("definition")
        || t.bind.template_context.is_empty()
        || !matches!(t.stub.params.as_slice(), [p] if p.name == "self")
        || !singleton(t.throws(), "false")
        || !equation(member, &eq.clause).is_some_and(|a| {
            a.fields == eq.fields && a.code == eq.code && a.result == eq.result
        })
    {
        return false;
    }
    if !t.antt_decls.is_empty() {
        return empty::guarded(t, eq);
    }
    t.clauses.len() == 4
        && singleton(t.requires(), "true")
        && singleton(t.modifies(), "nothing")
        && singleton(t.ensures(), &eq.clause)
        && (!eq.fields.is_empty() || eq.clause == "self == old(self)")
}

fn getter_clauses(t: &TargetBlock, post: &str, guard: Option<&str>, suffix: &str) -> bool {
    getter_requirements(t, post, guard.as_slice(), suffix)
}

pub(crate) fn guard_name(name: &str) -> bool {
    ident(name) && !name.as_bytes()[0].is_ascii_digit()
        && !matches!(name, "true" | "false" | "self" | "result" | "exception")
}

pub(crate) fn bool_constant_contract(t: &TargetBlock, post: &str, guards: &[&str]) -> bool {
    t.bind.template_context.is_empty()
        && t.bind.canonical_signature.strip_prefix("bool ()")
            .is_some_and(|suffix| getter_requirements(t, post, guards, suffix))
}

fn getter_requirements(t: &TargetBlock, post: &str, guards: &[&str], suffix: &str) -> bool {
    direct::preconditions(t, guards) && getter_frame(t, post, suffix, guards.len().max(1))
}

fn getter_frame(t: &TargetBlock, post: &str, suffix: &str, requirements: usize) -> bool {
    let q = &t.bind.qualifiers;
    // Clang CXCursor_ExceptionSpecificationKind None and BasicNoexcept.
    let signature_matches = matches!(
        (q.is_const, q.exception_specification, suffix),
        (false, 0, "")
            | (true, 0, " const")
            | (false, 4, " noexcept")
            | (true, 4, " const noexcept")
    );
    signature_matches
        && !q.is_static
        && q.ref_qualifier == "none"
        && t.bind.ownership.as_deref() == Some("definition")
        && t.bind.template_parameters.is_empty()
        && t.is_pure
        && t.clauses.len() == 3 + requirements
        && singleton(t.ensures(), post)
        && singleton(t.throws(), "false")
        && singleton(t.modifies(), "nothing")
}

/// Unlike a projected constructor equation, the contract must describe
/// every initialized slot of a receiver with no unmodeled subobjects.
pub fn constructor_contract(
    t: &TargetBlock,
    member: &Member,
    eq: &Equation,
    evidence: &contracts_frontend_cpp::members::CompleteConstructor,
) -> bool {
    let Member::Constructor { parameters, fields } = member else {
        return false;
    };
    let q = &t.bind.qualifiers;
    let writes = t.modifies();
    if !evidence.matches(t, member)
        || t.status != contracts_schema::AnnotationStatus::Ready
        || q.is_static
        || q.is_const
        || q.ref_qualifier != "none"
        || t.bind.ownership.as_deref() != Some("definition")
        || t.is_pure
        || !t.antt_decls.is_empty()
        || t.clauses.len() != 2 + writes.len() + t.ensures().len()
        || !singleton(t.requires(), "true")
        || !singleton(t.throws(), "false")
        || constructor_postcondition(t) != eq.clause
        || !t
            .stub
            .params
            .iter()
            .map(|p| p.name.as_str())
            .eq(std::iter::once("self").chain(parameters.iter().map(String::as_str)))
        || initial_values(&eq.clause).is_none_or(|v| v.len() != fields.len())
    {
        return false;
    }
    // Equal cardinality plus membership of every declared field rules
    // out omissions, repeated destinations and mixed whole-object frames.
    let frame = matches!(writes.as_slice(), [c] if c.text == "self")
        || (writes.len() == fields.len()
            && fields.keys().all(|name| {
                writes.iter().any(|c| c.text.strip_prefix("self.") == Some(name.as_str()))
            }));
    frame
        && equation(member, &eq.clause).is_some_and(|actual| {
            actual.code == eq.code && actual.result == eq.result && actual.fields == eq.fields
        })
}

// The arithmetic theorem covers all word values. Preserve the explicit
// ordering premise for the non-wrapping interpretation of the result.
fn ordered_difference(t: &TargetBlock, member: &Member, eq: &Equation) -> bool {
    let Member::Getter(Read::Arithmetic {
        left,
        op,
        right,
        width,
    }) = member
    else {
        return false;
    };
    let Some((result, suffix)) = t.bind.canonical_signature.split_once(" ()") else {
        return false;
    };
    op == "-"
        && left != right
        && guard_name(left)
        && guard_name(right)
        && matches!(
            (result, *width),
            ("unsigned int", 32) | ("unsigned long" | "unsigned long long", 64)
        )
        && t.bind.qualifiers.is_const
        && matches!(t.stub.params.as_slice(), [p] if p.name == "self" && p.is_ref && p.is_const)
        && singleton(t.requires(), &format!("self.{right} <= self.{left}"))
        && getter_frame(t, &eq.clause, suffix, 1)
        && equation(member, &eq.clause).is_some_and(|actual| {
            actual.code == eq.code && actual.result == eq.result && actual.fields == eq.fields
        })
}

/// Check the entire sidecar against the selected Lifetime equation.
/// Caller preconditions remain obligations at each call site.
pub fn pure_source_contract(t: &TargetBlock, member: &Member, eq: &Equation) -> bool {
    if t.bind.ownership.as_deref() != Some("definition")
        || !t.bind.template_context.is_empty()
        || !t.bind.template_parameters.is_empty()
        || t.bind.qualifiers.ref_qualifier != "none"
        || !singleton(t.throws(), "false")
    {
        return false;
    }
    if matches!(member, Member::NoOp) && !t.antt_decls.is_empty() {
        return empty::guarded(t, eq);
    }
    if matches!(member, Member::Setter { .. }) || !t.antt_decls.is_empty() {
        return direct::complete(t, member, eq);
    }
    if matches!(member, Member::Getter(Read::Arithmetic { .. }))
        && !singleton(t.requires(), "true")
    {
        return ordered_difference(t, member, eq);
    }
    if let Member::ConditionalSet {
        zero_field,
        bool_field,
    } = member
    {
        let q = &t.bind.qualifiers;
        if q.is_static
            || q.is_const
            || !matches!(
                (q.exception_specification, t.bind.canonical_signature.as_str()),
                (0, "bool ()") | (4, "bool () noexcept")
            )
            || !singleton(
                t.requires(),
                &format!("!(self.{bool_field} && self.{zero_field} > 0)"),
            )
            || !singleton(t.modifies(), &format!("self.{bool_field}"))
            || t.clauses.len() != 7
        {
            return false;
        }
        let expected: std::collections::BTreeSet<String> = [
            format!("!(self.{bool_field} && self.{zero_field} > 0)"),
            format!("result == (old(self.{zero_field}) == 0 && !old(self.{bool_field}))"),
            format!("result ==> (self.{bool_field} && self.{zero_field} == 0)"),
            format!(
                "!result ==> (self.{bool_field} == old(self.{bool_field}) && self.{zero_field} == old(self.{zero_field}))"
            ),
        ]
        .into_iter()
        .collect();
        let actual: std::collections::BTreeSet<String> =
            t.ensures().into_iter().map(|c| c.text.clone()).collect();
        return t.ensures().len() == 4 && actual == expected;
    }
    if !singleton(t.requires(), "true") || !singleton(t.modifies(), "nothing") {
        return false;
    }
    let inert_params = |list: &str| {
        split_top_level_params(list).is_some_and(|ps| {
            ps.into_iter().all(|p| {
                value_type(p) || enum_like_type(p) || p.ends_with(" &") || p.ends_with(" &&")
            })
        })
    };
    if matches!(member, Member::NoOp) {
        let ensures = t.ensures();
        return !ensures.is_empty()
            && t.clauses.len() == 3 + ensures.len()
            && ensures.iter().all(|c| {
                preserved_fields(&c.text).is_some()
                    || preserved_values_for_target(t, &c.text)
            })
            && split_signature(&t.bind.canonical_signature).is_some_and(|(ret, rest)| {
                ret == "void"
                    && split_params_and_suffix(rest).is_some_and(|(list, _)| inert_params(list))
            });
    }
    if !matches!(member, Member::Getter(_))
        || !t.is_pure
        || t.clauses.len() != 4
        || !singleton(t.ensures(), &eq.clause)
    {
        return false;
    }
    let Some((result, rest)) = split_signature(&t.bind.canonical_signature) else {
        return false;
    };
    let Some((params, suffix)) = split_params_and_suffix(rest) else {
        return false;
    };
    let q = &t.bind.qualifiers;
    let suffix_ok = matches!(
        (q.is_const, q.exception_specification, suffix),
        (false, 0, "")
            | (true, 0, " const")
            | (false, 4, " noexcept")
            | (true, 4, " const noexcept")
    );
    if !suffix_ok {
        return false;
    }
    match member {
        Member::Getter(Read::Parameter { index, .. }) => {
            split_top_level_params(params).is_some_and(|ps| {
                (scalar(result) && ps.get(*index) == Some(&result) && inert_params(params))
                    || (*index == 0
                        && ps.len() == 1
                        && void_ptr_cast_param(ps[0], result))
            })
        }
        Member::Getter(Read::ParamCompareConst { .. } | Read::ParamCompareAny { .. }) => {
            result == "bool" && !params.is_empty() && !params.contains(',') && scalar(params)
        }
        Member::Getter(Read::ParamShiftLeft { .. }) => {
            !q.is_const
                && unsigned_scalar(result)
                && !params.is_empty()
                && !params.contains(',')
                && unsigned_scalar(params)
        }
        Member::Getter(Read::ParamField { .. }) => {
            split_top_level_params(params).is_some_and(|ps| {
                ps.len() == 1
                    && ((value_type(result) && inert_params(params))
                        || (lvalue_ref_type(result) && lvalue_ref_type(ps[0])))
            })
        }
        Member::Getter(Read::Constant { is_bool, .. }) => {
            (scalar(result) || (!is_bool && enum_like_type(result))) && inert_params(params)
        }
        Member::Getter(Read::NonNullStringLiteral) => {
            result == "const char *" && inert_params(params)
        }
        Member::Getter(Read::NullPtr) => {
            value_type(result) && !scalar(result) && inert_params(params)
        }
        Member::Getter(Read::SelfRef) => {
            params.is_empty() && !q.is_static && lvalue_ref_type(result)
        }
        Member::Getter(Read::FieldCompareParam { .. }) => {
            !q.is_static && result == "bool" && !params.is_empty() && !params.contains(',')
        }
        Member::Getter(Read::ParamFieldCompare { .. }) => {
            !q.is_const && result == "bool" && params.contains(", ")
        }
        Member::Getter(Read::EnumField(_)) => {
            params.is_empty() && !q.is_static && enum_like_type(result)
        }
        Member::Getter(Read::CopyField(_)) => {
            params.is_empty() && !q.is_static && copyable_value_type(result)
        }
        Member::Getter(Read::RefField(_)) => {
            params.is_empty() && !q.is_static && lvalue_ref_type(result)
        }
        Member::Getter(_) => params.is_empty() && !q.is_static && value_type(result),
        _ => false,
    }
}

impl Equation {
    pub fn theorem(&self, index: usize) -> String {
        format!("\npub member_{index} : (args frame : ℕ → ℕ) →\n    let m = put frame 0 0 in\n    run ({}) args m ≡ {}\nmember_{index} args frame = refl\n",self.code,self.result)
    }
}

#[test]
fn clause_and_order_must_match() {
    let sub = Member::Getter(Read::Arithmetic {
        left: "length".into(),
        right: "used".into(),
        op: "-".into(),
        width: 32,
    });
    assert!(equation(&sub, "result == self.length - self.used").is_some());
    assert!(equation(&sub, "result == self.used - self.length").is_none());
    assert!(equation(&sub, "result == self.length + self.used").is_none());
    let ctor = Member::Constructor {
        parameters: vec!["value".into()],
        fields: std::collections::BTreeMap::from([("x".into(), Initial::Parameter(0))]),
    };
    assert!(equation(&ctor, "self.x == value").is_some());
    assert!(equation(&ctor, "self.x == 0").is_none());
    assert!(equation(&ctor, "self.x == value && self.missing == false").is_none());
    assert!(equation(&ctor, "self.x == value && self.x == value").is_none());
    let negation = Member::Getter(Read::Predicate(Predicate::Not(Box::new(Predicate::Field(
        "ready".into(),
    )))));
    assert!(equation(&negation, "result == !self.ready").is_some());
    assert!(equation(&negation, "result == self.ready").is_none());
    let f = Box::new(Predicate::Field("ready".into()));
    let guard = Member::Getter(Read::Predicate(Predicate::And(
        f.clone(),
        Box::new(Predicate::Not(f)),
    )));
    let eq = equation(&guard, "result == (self.ready && !self.ready)").unwrap();
    assert_eq!(eq.fields, ["ready"]);
    assert!(equation(&guard, "result == (self.ready || !self.ready)").is_none());

    let c16 = Member::Getter(Read::Constant {
        value: 16,
        is_bool: false,
    });
    assert!(equation(&c16, "result == 16").is_some());
    assert!(equation(&c16, "result == 17").is_none());

    let id0 = Member::Getter(Read::Parameter {
        name: "x".into(),
        index: 0,
    });
    assert!(equation(&id0, "result == x").is_some());
    assert!(equation(&id0, "result == y").is_none());

    let cmp = Member::Getter(Read::CompareZero {
        field: "ip".into(),
        op: "==".into(),
    });
    assert!(equation(&cmp, "result == (self.ip == 0)").is_some());
    assert!(equation(&cmp, "result == (self.ip != 0)").is_none());

    let msk = Member::Getter(Read::MaskPowerOfTwo {
        field: "_id".into(),
        modulus: 65536,
    });
    assert!(equation(&msk, "result == (self._id % 65536)").is_some());
    assert!(equation(&msk, "result == (self._id % 32768)").is_none());

    let set = Member::Setter {
        parameters: vec![],
        assignments: std::collections::BTreeMap::from([("_skip".into(), Initial::Bool(true))]),
    };
    assert!(equation(&set, "self._skip == true").is_some());
    assert!(equation(&set, "self._skip == false").is_none());

    assert!(equation(&Member::NoOp, "self._g == old(self._g)").is_some());
    assert!(equation(
        &Member::NoOp,
        "self._a == old(self._a) && self._b == old(self._b)"
    )
    .is_some());
    assert!(equation(&Member::NoOp, "self._a == old(self._b)").is_none());
    assert!(equation(&Member::NoOp, "self._a == 0").is_none());

    let c_false = Member::Getter(Read::Constant {
        value: 0,
        is_bool: true,
    });
    assert!(equation(&c_false, "!result").is_some());
    assert!(equation(&c_false, "result == false").is_some());
    assert!(equation(&c_false, "result").is_none());

    let c_true = Member::Getter(Read::Constant {
        value: 1,
        is_bool: true,
    });
    assert!(equation(&c_true, "result").is_some());
    assert!(equation(&c_true, "result == true").is_some());
    assert!(equation(&c_true, "!result").is_none());

    let copy = Member::Getter(Read::CopyField("_info.addr".into()));
    assert!(equation(&copy, "result == self._info.addr").is_some());
    assert!(equation(&copy, "result == self._info.server").is_none());

    let ptr_nn = Member::Getter(Read::CompareNullPtr {
        field: "_impl".into(),
        is_not_null: true,
    });
    assert!(equation(&ptr_nn, "result == (self._impl != nullptr)").is_some());
    assert!(equation(&ptr_nn, "result == (self._impl == nullptr)").is_none());
    let ptr_eq = Member::Getter(Read::CompareNullPtr {
        field: "_impl".into(),
        is_not_null: false,
    });
    assert!(equation(&ptr_eq, "result == (self._impl == nullptr)").is_some());
    assert!(equation(&ptr_eq, "result == (self._impl != nullptr)").is_none());

    let cs = Member::ConditionalSet {
        zero_field: "_readers".into(),
        bool_field: "_writer".into(),
    };
    let cs_eq = equation(
        &cs,
        "result == (old(self._readers) == 0 && !old(self._writer))",
    )
    .unwrap();
    assert!(equation(
        &cs,
        "result == (old(self._writer) == 0 && !old(self._readers))"
    )
    .is_none());
    let sm_sidecar = r#"
//@ target seastar::shared_mutex::try_lock() noexcept
//@ bind {"canonical_signature": "bool () noexcept", "id": "clang:sm_try_lock", "owner": {"column": 10, "file": "include/sm.hh", "line": 10, "offset": 100}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires !(self._writer && self._readers > 0)
//@ ensures !(self._writer && self._readers > 0)
//@ ensures result == (old(self._readers) == 0 && !old(self._writer))
//@ ensures result ==> (self._writer && self._readers == 0)
//@ ensures !result ==> (self._writer == old(self._writer) && self._readers == old(self._readers))
//@ throws false
//@ modifies self._writer
bool c_sm(void* self) noexcept;
"#;
    let parsed_sm = contracts_sidecar::parse_sidecar_str(
        "include/sm.hh.contracts.hpp",
        sm_sidecar,
        Some("include/sm.hh"),
    )
    .unwrap();
    let sm_block = &parsed_sm.target_blocks[0];
    assert!(candidate(sm_block));
    // A leading negation may wrap a group, not just a field. Retain
    // the candidate for exact comparison with the extracted equation.
    for (rhs, expected) in [
        ("!(self.required && !self.present)", true),
        ("!(self.count == 0 || self.ptr != nullptr)", true),
        ("!(self.required && !other.present)", false),
    ] {
        let mut block = sm_block.clone();
        block.clauses.retain(|c| c.text.starts_with("result == (old("));
        block.clauses[0].text = format!("result == {rhs}");
        assert_eq!(candidate(&block), expected, "{rhs}");
    }
    assert!(pure_source_contract(sm_block, &cs, &cs_eq));
    for i in 0..sm_block.clauses.len() {
        let mut mutated = sm_block.clone();
        mutated.clauses[i].text = "true".into();
        assert!(!pure_source_contract(&mutated, &cs, &cs_eq));
        mutated.clauses.remove(i);
        assert!(!pure_source_contract(&mutated, &cs, &cs_eq));
    }

    let cc_eq = Member::Getter(Read::CompareConst {
        field: "_id".into(),
        value: 1,
        op: "==".into(),
    });
    let cc_eq_res = equation(&cc_eq, "result == (self._id == 1)").unwrap();
    assert!(equation(&cc_eq, "result == (self._id != 1)").is_none());
    assert!(equation(&cc_eq, "result == (self._id == 2)").is_none());

    let cc_ne = Member::Getter(Read::CompareConst {
        field: "_id".into(),
        value: 3,
        op: "!=".into(),
    });
    let cc_ne_res = equation(&cc_ne, "result == (self._id != 3)").unwrap();
    assert!(equation(&cc_ne, "result == (self._id == 3)").is_none());

    let cc_lt = Member::Getter(Read::CompareConst {
        field: "_id".into(),
        value: 5,
        op: "<".into(),
    });
    let cc_lt_res = equation(&cc_lt, "result == (self._id < 5)").unwrap();
    assert!(equation(&cc_lt, "result == (self._id <= 5)").is_none());

    let cf_eq = Member::Getter(Read::CompareFields {
        left: "_begin".into(),
        right: "_end".into(),
        op: "==".into(),
    });
    let cf_eq_res = equation(&cf_eq, "result == (self._begin == self._end)").unwrap();
    assert!(equation(&cf_eq, "result == (self._end == self._begin)").is_none());
    assert!(equation(&cf_eq, "result == (self._begin != self._end)").is_none());

    let cf_ne = Member::Getter(Read::CompareFields {
        left: "_head".into(),
        right: "_tail".into(),
        op: "!=".into(),
    });
    let cf_ne_res = equation(&cf_ne, "result == (self._head != self._tail)").unwrap();
    assert!(equation(&cf_ne, "result == (self._head == self._tail)").is_none());

    let cf_ge = Member::Getter(Read::CompareFields {
        left: "_available".into(),
        right: "_burst_limit".into(),
        op: ">=".into(),
    });
    let cf_ge_res = equation(&cf_ge, "result == (self._available >= self._burst_limit)").unwrap();
    assert!(equation(&cf_ge, "result == (self._available > self._burst_limit)").is_none());

    let pcc_eq = Member::Getter(Read::ParamCompareConst {
        name: "b".into(),
        index: 0,
        value: 0,
        op: "==".into(),
    });
    let pcc_eq_res = equation(&pcc_eq, "result == (b == 0)").unwrap();
    assert!(equation(&pcc_eq, "result == (b != 0)").is_none());

    let pcc_lt = Member::Getter(Read::ParamCompareConst {
        name: "n".into(),
        index: 0,
        value: 8,
        op: "<".into(),
    });
    let pcc_lt_res = equation(&pcc_lt, "result == (n < 8)").unwrap();
    assert!(equation(&pcc_lt, "result == (n <= 8)").is_none());

    let null_or = Member::Getter(Read::Predicate(Predicate::Or(
        Box::new(Predicate::Null("_name".into())),
        Box::new(Predicate::Null("_info".into())),
    )));
    let null_or_res = equation(
        &null_or,
        "result == (self._name == nullptr || self._info == nullptr)",
    )
    .unwrap();
    assert!(equation(
        &null_or,
        "result == (self._name != nullptr || self._info == nullptr)",
    )
    .is_none());

    let zero_and = Member::Getter(Read::Predicate(Predicate::And(
        Box::new(Predicate::Zero("_a".into())),
        Box::new(Predicate::Zero("_b".into())),
    )));
    let zero_and_res = equation(&zero_and, "result == (self._a == 0 && self._b == 0)").unwrap();
    assert!(equation(&zero_and, "result == (self._a != 0 && self._b == 0)").is_none());

    let gt_zero_and = Member::Getter(Read::Predicate(Predicate::And(
        Box::new(Predicate::GtZero("_weight".into())),
        Box::new(Predicate::GtZero("_size".into())),
    )));
    let gt_zero_and_res =
        equation(&gt_zero_and, "result == (self._weight > 0 && self._size > 0)").unwrap();
    assert!(equation(&gt_zero_and, "result == (self._weight == 0 && self._size > 0)").is_none());

    let upd_add = Member::UpdateFields {
        parameters: vec!["data".into(), "size".into()],
        updates: vec![contracts_frontend_cpp::members::FieldUpdate {
            field: "_size".into(),
            delta: Initial::Parameter(1),
            subtract: false,
            width: 64,
        }],
    };
    let upd_add_res = equation(&upd_add, "self._size == old(self._size) + size").unwrap();
    assert!(equation(&upd_add, "self._size == old(self._size) - size").is_none());

    let upd_dec = Member::UpdateFields {
        parameters: vec![],
        updates: vec![contracts_frontend_cpp::members::FieldUpdate {
            field: "_pending".into(),
            delta: Initial::Literal(1),
            subtract: true,
            width: 32,
        }],
    };
    let upd_dec_res = equation(&upd_dec, "self._pending == old(self._pending) - 1").unwrap();
    assert!(equation(&upd_dec, "self._pending == old(self._pending) + 1").is_none());

    let upd_multi = Member::UpdateFields {
        parameters: vec!["len".into()],
        updates: vec![
            contracts_frontend_cpp::members::FieldUpdate {
                field: "ops".into(),
                delta: Initial::Literal(1),
                subtract: false,
                width: 64,
            },
            contracts_frontend_cpp::members::FieldUpdate {
                field: "bytes".into(),
                delta: Initial::Parameter(0),
                subtract: false,
                width: 64,
            },
        ],
    };
    let upd_multi_res = equation(
        &upd_multi,
        "self.ops == old(self.ops) + 1 && self.bytes == old(self.bytes) + len",
    )
    .unwrap();
    assert!(equation(
        &upd_multi,
        "self.ops == old(self.ops) + 1 && self.bytes == old(self.bytes) - len",
    )
    .is_none());

    let copy_set = Member::Setter {
        parameters: vec![],
        assignments: std::collections::BTreeMap::from([(
            "_tail".into(),
            Initial::Field("_head".into()),
        )]),
    };
    let copy_set_res = equation(&copy_set, "self._tail == old(self._head)").unwrap();
    assert!(equation(&copy_set, "self._tail == old(self._tail)").is_none());

    let subfield_set = Member::Setter {
        parameters: vec!["value".into()],
        assignments: std::collections::BTreeMap::from([(
            "_cfg.strict_o_direct".into(),
            Initial::Parameter(0),
        )]),
    };
    assert!(equation(&subfield_set, "self._cfg.strict_o_direct == value").is_some());
    assert!(equation(&subfield_set, "self._cfg.other == value").is_none());

    let multi_cmp = Member::Getter(Read::FieldCompareParam {
        param: "o".into(),
        pairs: vec![
            ("_chunk".into(), "_chunk".into()),
            ("_item_index".into(), "_item_index".into()),
        ],
        negated: false,
    });
    let multi_cmp_res = equation(
        &multi_cmp,
        "result == (self._chunk == o._chunk && self._item_index == o._item_index)",
    )
    .unwrap();
    assert!(equation(&multi_cmp, "result == (self._chunk == o._chunk)").is_none());

    let arith_const = Member::Getter(Read::ArithmeticConst {
        field: "_id".into(),
        op: "-".into(),
        value: 1,
        width: 32,
    });
    let arith_const_res = equation(&arith_const, "result == self._id - 1").unwrap();
    assert!(equation(&arith_const, "result == self._id + 1").is_none());
    assert!(equation(&arith_const, "result == self._id - 2").is_none());

    // Concrete templated value types (including commas inside `<...>`) are accepted
    // by `candidate` and `pure_source_contract`, while dependent parameters are rejected.
    let dur_getter_sc = r#"
//@ target seastar::disk_config_params::latency_goal() const noexcept
//@ bind {"canonical_signature": "std::chrono::duration<double, std::ratio<1, 1>> () const noexcept", "id": "clang:dur_get", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._latency_goal
//@ throws false
//@ modifies nothing
void c1(const void* self) noexcept;

//@ target seastar::reactor::mark_idle(std::chrono::time_point<seastar::lowres_clock, std::chrono::duration<long, std::ratio<1, 1000>>>) noexcept
//@ bind {"canonical_signature": "void (std::chrono::time_point<seastar::lowres_clock, std::chrono::duration<long, std::ratio<1, 1000>>>) noexcept", "id": "clang:tp_set", "owner": {"column": 1, "file": "include/a.hh", "line": 2, "offset": 10}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures self._idle == tp
//@ throws false
//@ modifies self._idle
void c2(void* self, int tp) noexcept;

//@ target seastar::box::dep() const noexcept
//@ bind {"canonical_signature": "type-parameter-0-0 () const noexcept", "id": "clang:dep_get", "owner": {"column": 1, "file": "include/a.hh", "line": 3, "offset": 20}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._x
//@ throws false
//@ modifies nothing
void c3(const void* self) noexcept;
"#;
    let parsed_tv = contracts_sidecar::parse_sidecar_str(
        "include/a.hh.contracts.hpp",
        dur_getter_sc,
        Some("include/a.hh"),
    )
    .unwrap();
    let dur_blk = &parsed_tv.target_blocks[0];
    let tp_set_blk = &parsed_tv.target_blocks[1];
    let dep_blk = &parsed_tv.target_blocks[2];
    assert!(candidate(dur_blk));
    assert!(candidate(tp_set_blk));
    assert!(!candidate(dep_blk));
    let copy_m = Member::Getter(Read::CopyField("_latency_goal".into()));
    let copy_eq = equation(&copy_m, "result == self._latency_goal").unwrap();
    assert!(pure_source_contract(dur_blk, &copy_m, &copy_eq));
    assert!(!pure_source_contract(dep_blk, &copy_m, &copy_eq));

    let shl_m = Member::Getter(Read::ParamShiftLeft {
        name: "n".into(),
        index: 0,
        shift: 10,
        width: 64,
    });
    let shl_res = equation(&shl_m, "result == n * 1024").unwrap();
    assert!(equation(&shl_m, "result == (n << 10)").is_some());
    assert!(equation(&shl_m, "result == n * 512").is_none());

    let any_m = Member::Getter(Read::ParamCompareAny {
        name: "family".into(),
        index: 0,
        values: vec![2, 10],
    });
    let any_res = equation(&any_m, "result == (family == 2 || family == 10)").unwrap();
    assert!(equation(&any_m, "result == (family == 2 || family == 11)").is_none());

    let pfield_m = Member::Getter(Read::ParamField {
        param: "lk".into(),
        field: "hash".into(),
    });
    let pfield_res = equation(&pfield_m, "result == lk.hash").unwrap();
    assert!(equation(&pfield_m, "result == lk.other").is_none());

    let p2_m = Member::Getter(Read::Parameter {
        name: "used".into(),
        index: 1,
    });
    let p2_res = equation(&p2_m, "result == used").unwrap();

    let noop_self_res = equation(&Member::NoOp, "self == old(self)").unwrap();
    let noop_param_res = equation(&Member::NoOp, "arg0 == old(arg0) && arg1 == old(arg1)").unwrap();
    assert!(equation(&Member::NoOp, "true").is_none());
    assert!(equation(&Member::NoOp, "arg0 == old(arg1)").is_none());
    assert!(equation(&Member::NoOp, "false").is_none());

    // Whole receiver / parameter preservation candidates & negative controls.
    let noop_sc = r#"
//@ target demo::fn_nop(const demo::x *, const demo::x *)
//@ bind {"canonical_signature": "void (const demo::x *, const demo::x *)", "id": "clang:noop_ok", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": true}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures arg0 == old(arg0) && arg1 == old(arg1)
//@ throws false
//@ modifies nothing
void c1(const void* arg0, const void* arg1);

//@ target demo::fn_bad(const demo::x *)
//@ bind {"canonical_signature": "void (const demo::x *)", "id": "clang:noop_ghost", "owner": {"column": 1, "file": "include/a.hh", "line": 2, "offset": 10}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": true}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures ghost == old(ghost)
//@ throws false
//@ modifies nothing
void c2(const void* arg0);
"#;
    let parsed_noop = contracts_sidecar::parse_sidecar_str(
        "include/a.hh.contracts.hpp",
        noop_sc,
        Some("include/a.hh"),
    )
    .unwrap();
    assert!(candidate(&parsed_noop.target_blocks[0]));
    assert!(pure_source_contract(
        &parsed_noop.target_blocks[0],
        &Member::NoOp,
        &noop_param_res,
    ));
    assert!(!candidate(&parsed_noop.target_blocks[1]));
    assert!(!pure_source_contract(
        &parsed_noop.target_blocks[1],
        &Member::NoOp,
        &noop_self_res,
    ));

    // Static variadic SFINAE probe (`static bool check(...)`) stays a valid candidate.
    let sfinae_sc = r#"
//@ target seastar::internal::has_broken::check()
//@ bind {"canonical_signature": "bool (...)", "id": "clang:sfinae_chk", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": true}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures !result
//@ throws false
//@ modifies nothing
bool c1(...);
"#;
    let parsed_sfinae = contracts_sidecar::parse_sidecar_str(
        "include/a.hh.contracts.hpp",
        sfinae_sc,
        Some("include/a.hh"),
    )
    .unwrap();
    assert!(candidate(&parsed_sfinae.target_blocks[0]));

    // Template-aware split_signature & split_params_and_suffix handle `()` inside `<...>`.
    let fn_ref_sc = r#"
//@ target demo::reg::get_fn() const
//@ bind {"canonical_signature": "const std::function<demo::val ()> &() const", "id": "clang:fn_ref", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self._f
//@ throws false
//@ modifies nothing
const void* c1(const void* self);
"#;
    let parsed_fn_ref = contracts_sidecar::parse_sidecar_str(
        "include/a.hh.contracts.hpp",
        fn_ref_sc,
        Some("include/a.hh"),
    )
    .unwrap();
    let fn_ref_m = Member::Getter(Read::RefField("_f".into()));
    let fn_ref_eq = equation(&fn_ref_m, "result == self._f").unwrap();
    assert!(candidate(&parsed_fn_ref.target_blocks[0]));
    assert!(pure_source_contract(
        &parsed_fn_ref.target_blocks[0],
        &fn_ref_m,
        &fn_ref_eq,
    ));

    let u16_shift_m = Member::Getter(Read::ArithmeticConst {
        field: "frag".into(),
        op: "*".into(),
        value: 8,
        width: 16,
    });
    let u16_shift_res = equation(&u16_shift_m, "result == self.frag * 8").unwrap();

    // PR #429: AddressOfParameter ctor, ref-returning ParamField, and void* static_cast Parameter.
    let addr_ctor_m = Member::Constructor {
        parameters: vec!["server".into(), "entry".into()],
        fields: std::collections::BTreeMap::from([
            ("_entry".into(), Initial::AddressOfParameter(1)),
            ("_server".into(), Initial::AddressOfParameter(0)),
        ]),
    };
    let addr_ctor_res =
        equation(&addr_ctor_m, "self._server == &server && self._entry == &entry").unwrap();
    assert!(equation(&addr_ctor_m, "self._server == server && self._entry == &entry").is_none());

    let pr429_sc = r#"
//@ target demo::ref_content(demo::request &) noexcept
//@ bind {"canonical_signature": "demo::sstring &(demo::request &) noexcept", "id": "clang:pr429_ref", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == req.content
//@ throws false
//@ modifies nothing
void* c1(void* req) noexcept;

//@ target demo::bad_val_ref(demo::request) noexcept
//@ bind {"canonical_signature": "demo::sstring &(demo::request) noexcept", "id": "clang:pr429_bad_ref", "owner": {"column": 1, "file": "include/a.hh", "line": 2, "offset": 10}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == req.content
//@ throws false
//@ modifies nothing
void* c2(void* req) noexcept;

//@ target demo::unwrap_ptr(void *)
//@ bind {"canonical_signature": "demo::session *(void *)", "id": "clang:pr429_ptr", "owner": {"column": 1, "file": "include/a.hh", "line": 3, "offset": 20}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": true}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == ptr
//@ throws false
//@ modifies nothing
void* c3(void* ptr);

//@ target demo::bad_const_drop(const void *)
//@ bind {"canonical_signature": "demo::session *(const void *)", "id": "clang:pr429_bad_ptr", "owner": {"column": 1, "file": "include/a.hh", "line": 4, "offset": 30}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": true}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == ptr
//@ throws false
//@ modifies nothing
void* c4(const void* ptr);
"#;
    let parsed_pr429 = contracts_sidecar::parse_sidecar_str(
        "include/a.hh.contracts.hpp",
        pr429_sc,
        Some("include/a.hh"),
    )
    .unwrap();
    let ref_pf_m = Member::Getter(Read::ParamField {
        param: "req".into(),
        field: "content".into(),
    });
    let ref_pf_res = equation(&ref_pf_m, "result == req.content").unwrap();
    assert!(candidate(&parsed_pr429.target_blocks[0]));
    assert!(pure_source_contract(
        &parsed_pr429.target_blocks[0],
        &ref_pf_m,
        &ref_pf_res,
    ));
    assert!(!candidate(&parsed_pr429.target_blocks[1]));
    assert!(!pure_source_contract(
        &parsed_pr429.target_blocks[1],
        &ref_pf_m,
        &ref_pf_res,
    ));

    let ptr_p_m = Member::Getter(Read::Parameter {
        name: "ptr".into(),
        index: 0,
    });
    let ptr_p_res = equation(&ptr_p_m, "result == ptr").unwrap();
    assert!(candidate(&parsed_pr429.target_blocks[2]));
    assert!(pure_source_contract(
        &parsed_pr429.target_blocks[2],
        &ptr_p_m,
        &ptr_p_res,
    ));
    assert!(!candidate(&parsed_pr429.target_blocks[3]));
    assert!(!pure_source_contract(
        &parsed_pr429.target_blocks[3],
        &ptr_p_m,
        &ptr_p_res,
    ));

    // PR #430: NonNullStringLiteral, NullPtr, SelfRef (incl. anonymous namespace),
    // AddrOfField, and enum Constant returns.
    let pr430_sc = r#"
//@ target demo::err::what() const noexcept
//@ bind {"canonical_signature": "const char *() const noexcept", "id": "clang:pr430_what", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result != nullptr
//@ throws false
//@ modifies nothing
const char* c1(const void* self) noexcept;

//@ target demo::task::waiting() noexcept
//@ bind {"canonical_signature": "demo::task *() noexcept", "id": "clang:pr430_null", "owner": {"column": 1, "file": "include/a.hh", "line": 2, "offset": 10}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == nullptr
//@ throws false
//@ modifies nothing
void* c2(void* self) noexcept;

//@ target demo::(anonymous)::iter::operator++() noexcept
//@ bind {"canonical_signature": "demo::(anonymous namespace)::iter &() noexcept", "id": "clang:pr430_self", "owner": {"column": 1, "file": "include/a.hh", "line": 3, "offset": 20}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == self
//@ throws false
//@ modifies nothing
void* c3(void* self) noexcept;

//@ target demo::box::addr() const noexcept
//@ bind {"canonical_signature": "const void *() const noexcept", "id": "clang:pr430_addr", "owner": {"column": 1, "file": "include/a.hh", "line": 4, "offset": 30}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == &self._in
//@ throws false
//@ modifies nothing
const void* c4(const void* self) noexcept;

//@ target demo::idle(int) noexcept
//@ bind {"canonical_signature": "demo::idle_res (int) noexcept", "id": "clang:pr430_enum", "owner": {"column": 1, "file": "include/a.hh", "line": 5, "offset": 40}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ pure
//@ requires true
//@ ensures result == 0
//@ throws false
//@ modifies nothing
int c5(int x) noexcept;
"#;
    let parsed_pr430 = contracts_sidecar::parse_sidecar_str(
        "include/a.hh.contracts.hpp",
        pr430_sc,
        Some("include/a.hh"),
    )
    .unwrap();
    let str_m = Member::Getter(Read::NonNullStringLiteral);
    let str_res = equation(&str_m, "result != nullptr").unwrap();
    assert!(equation(&str_m, "result == nullptr").is_none());
    assert!(candidate(&parsed_pr430.target_blocks[0]));
    assert!(pure_source_contract(&parsed_pr430.target_blocks[0], &str_m, &str_res));

    let null_m = Member::Getter(Read::NullPtr);
    let null_res = equation(&null_m, "result == nullptr").unwrap();
    assert!(equation(&null_m, "result != nullptr").is_none());
    assert!(candidate(&parsed_pr430.target_blocks[1]));
    assert!(pure_source_contract(&parsed_pr430.target_blocks[1], &null_m, &null_res));

    let self_m = Member::Getter(Read::SelfRef);
    let self_res = equation(&self_m, "result == self").unwrap();
    assert!(equation(&self_m, "result == 4").is_none());
    assert!(candidate(&parsed_pr430.target_blocks[2]));
    assert!(pure_source_contract(&parsed_pr430.target_blocks[2], &self_m, &self_res));

    let addr_m = Member::Getter(Read::AddrOfField("_in".into()));
    let addr_res = equation(&addr_m, "result == &self._in").unwrap();
    assert!(equation(&addr_m, "result == self._in").is_none());
    assert!(candidate(&parsed_pr430.target_blocks[3]));
    assert!(pure_source_contract(&parsed_pr430.target_blocks[3], &addr_m, &addr_res));

    let enum_m = Member::Getter(Read::Constant {
        value: 0,
        is_bool: false,
    });
    let enum_res = equation(&enum_m, "result == 0").unwrap();
    assert!(candidate(&parsed_pr430.target_blocks[4]));
    assert!(pure_source_contract(&parsed_pr430.target_blocks[4], &enum_m, &enum_res));

    let empty_dtor_res = equation(&Member::EmptyDestructor, "resources_released(self)").unwrap();
    assert!(equation(&Member::EmptyDestructor, "self == old(self)").is_none());

    // PR #433: DerefField requires explicit `self.<f> != nullptr` precondition and
    // emits a pointer-guarded dereference theorem in Lifetime.antt.
    let sc_pr433 = r#"
//@ target demo::holder::get_d() const
//@ bind {"canonical_signature": "const demo::datum &() const", "id": "clang:pr433_ok", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires self._dp != nullptr
//@ ensures result == *self._dp
//@ throws false
//@ modifies nothing
const void* c1(const void* self);

//@ target demo::holder::get_d_unguarded() const
//@ bind {"canonical_signature": "const demo::datum &() const", "id": "clang:pr433_bad", "owner": {"column": 1, "file": "include/a.hh", "line": 2, "offset": 10}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures result == *self._dp
//@ throws false
//@ modifies nothing
const void* c2(const void* self);

//@ target demo::box::operator=(const demo::box<T> &) noexcept
//@ bind {"canonical_signature": "demo::box<T> &(const demo::box<T> &) noexcept", "id": "clang:pr433_self_p", "owner": {"column": 1, "file": "include/a.hh", "line": 3, "offset": 20}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures result == self
//@ throws false
//@ modifies nothing
void* c3(void* self, const void* o) noexcept;
"#;
    let parsed_pr433 =
        contracts_sidecar::parse_sidecar_str("include/a.hh.contracts.hpp", sc_pr433, Some("include/a.hh"))
            .unwrap();
    let deref_m = Member::Getter(Read::DerefField("_dp".into()));
    assert!(candidate(&parsed_pr433.target_blocks[0]));
    assert!(!candidate(&parsed_pr433.target_blocks[1]));
    assert!(candidate(&parsed_pr433.target_blocks[2]));
    let deref_res = equation_for_target(&parsed_pr433.target_blocks[0], &deref_m, "result == *self._dp").unwrap();
    assert!(equation_for_target(&parsed_pr433.target_blocks[1], &deref_m, "result == *self._dp").is_none());
    assert!(!pure_source_contract(&parsed_pr433.target_blocks[0], &deref_m, &deref_res));

    // PR #474: MoveConstructor transfers scalar/pointer fields and resets source.
    let sc_pr474 = r#"
//@ target demo::del::del(demo::del &&) noexcept
//@ bind {"canonical_signature": "void (demo::del &&) noexcept", "id": "clang:pr474_del", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures self._impl == old(x._impl) && x._impl == nullptr
//@ throws false
//@ modifies self
//@ modifies x
void c1(void* self, void* x) noexcept;

//@ target demo::tbuf::tbuf(demo::tbuf<T> &&) noexcept
//@ bind {"canonical_signature": "void (demo::tbuf<T> &&) noexcept", "id": "clang:pr474_tbuf", "owner": {"column": 1, "file": "include/a.hh", "line": 2, "offset": 10}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures self._buffer == old(x._buffer) && x._buffer == nullptr && self._size == old(x._size) && x._size == 0
//@ throws false
//@ modifies self
//@ modifies x
void c2(void* self, void* x) noexcept;
"#;
    let parsed_pr474 =
        contracts_sidecar::parse_sidecar_str("include/a.hh.contracts.hpp", sc_pr474, Some("include/a.hh"))
            .unwrap();
    let mv1 = Member::MoveConstructor {
        param: "x".into(),
        transfers: std::collections::BTreeMap::from([("_impl".into(), Initial::Zero)]),
    };
    let mv2 = Member::MoveConstructor {
        param: "x".into(),
        transfers: std::collections::BTreeMap::from([
            ("_buffer".into(), Initial::Zero),
            ("_size".into(), Initial::Zero),
        ]),
    };
    assert!(candidate(&parsed_pr474.target_blocks[0]));
    assert!(candidate(&parsed_pr474.target_blocks[1]));
    let mv1_res = equation(&mv1, "self._impl == old(x._impl) && x._impl == nullptr").unwrap();
    assert!(equation(&mv1, "self._impl == old(y._impl) && y._impl == nullptr").is_none());
    assert!(equation(&mv1, "self._impl == old(x._impl) && x._impl == true").is_none());
    let mv2_res = equation(
        &mv2,
        "self._buffer == old(x._buffer) && x._buffer == nullptr && self._size == old(x._size) && x._size == 0",
    )
    .unwrap();
    assert!(!pure_source_contract(&parsed_pr474.target_blocks[0], &mv1, &mv1_res));

    // ExchangeField and pointer-guarded DerefMemberField/DerefMemberCompareConst.
    let sc_pr481 = r#"
//@ target demo::sem::release() noexcept
//@ bind {"canonical_signature": "unsigned long () noexcept", "id": "clang:pr481_rel", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures result == old(self._n) && self._n == 0
//@ throws false
//@ modifies self
unsigned long e1(void* self) noexcept;

//@ target demo::sem::swap(unsigned long) noexcept
//@ bind {"canonical_signature": "unsigned long (unsigned long) noexcept", "id": "clang:pr481_swp", "owner": {"column": 1, "file": "include/a.hh", "line": 2, "offset": 10}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures result == old(self._n) && self._n == next
//@ throws false
//@ modifies self
unsigned long e2(void* self, unsigned long next) noexcept;

//@ target demo::lwp::owned() const noexcept
//@ bind {"canonical_signature": "bool () const noexcept", "id": "clang:pr481_own", "owner": {"column": 1, "file": "include/a.hh", "line": 3, "offset": 20}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires self._p != nullptr
//@ ensures result == (self._p->_count == 1)
//@ throws false
//@ modifies nothing
bool e3(const void* self) noexcept;

//@ target demo::lwp::owned_unguarded() const noexcept
//@ bind {"canonical_signature": "bool () const noexcept", "id": "clang:pr481_own_bad", "owner": {"column": 1, "file": "include/a.hh", "line": 4, "offset": 30}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures result == (self._p->_count == 1)
//@ throws false
//@ modifies nothing
bool e4(const void* self) noexcept;

//@ target demo::listener::address() const noexcept
//@ bind {"canonical_signature": "demo::addr () const noexcept", "id": "clang:pr481_adr", "owner": {"column": 1, "file": "include/a.hh", "line": 5, "offset": 40}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires self._entry != nullptr
//@ ensures result == self._entry->addr
//@ throws false
//@ modifies nothing
int e5(const void* self) noexcept;
"#;
    let parsed_pr481 = contracts_sidecar::parse_sidecar_str(
        "include/a.hh.contracts.hpp",
        sc_pr481,
        Some("include/a.hh"),
    )
    .unwrap();
    let ex_zero = Member::ExchangeField {
        field: "_n".into(),
        parameters: vec![],
        replacement: Initial::Zero,
    };
    let ex_param = Member::ExchangeField {
        field: "_n".into(),
        parameters: vec!["next".into()],
        replacement: Initial::Parameter(0),
    };
    let dm_cmp = Member::Getter(Read::DerefMemberCompareConst {
        ptr: "_p".into(),
        member: "_count".into(),
        value: 1,
        op: "==".into(),
    });
    let dm_field = Member::Getter(Read::DerefMemberField {
        ptr: "_entry".into(),
        member: "addr".into(),
    });
    assert!(candidate(&parsed_pr481.target_blocks[0]));
    assert!(candidate(&parsed_pr481.target_blocks[1]));
    assert!(candidate(&parsed_pr481.target_blocks[2]));
    assert!(!candidate(&parsed_pr481.target_blocks[3]));
    assert!(candidate(&parsed_pr481.target_blocks[4]));
    let ex_zero_res = equation_for_target(
        &parsed_pr481.target_blocks[0],
        &ex_zero,
        "result == old(self._n) && self._n == 0",
    )
    .unwrap();
    assert!(equation(&ex_zero, "result == old(self._n) && self._n == 1").is_none());
    let ex_param_res = equation_for_target(
        &parsed_pr481.target_blocks[1],
        &ex_param,
        "result == old(self._n) && self._n == next",
    )
    .unwrap();
    let dm_cmp_res = equation_for_target(
        &parsed_pr481.target_blocks[2],
        &dm_cmp,
        "result == (self._p->_count == 1)",
    )
    .unwrap();
    assert!(equation_for_target(
        &parsed_pr481.target_blocks[3],
        &dm_cmp,
        "result == (self._p->_count == 1)",
    )
    .is_none());
    let dm_field_res = equation_for_target(
        &parsed_pr481.target_blocks[4],
        &dm_field,
        "result == self._entry->addr",
    )
    .unwrap();
    assert!(!pure_source_contract(&parsed_pr481.target_blocks[0], &ex_zero, &ex_zero_res));
    assert!(!pure_source_contract(&parsed_pr481.target_blocks[2], &dm_cmp, &dm_cmp_res));
    assert!(!pure_source_contract(&parsed_pr481.target_blocks[4], &dm_field, &dm_field_res));

    // IfNonNullDerefMember, SwapField, and zero-param NoOp (`ensures true`).
    let sc_pr485 = r#"
//@ target demo::lwp::use_count() const noexcept
//@ bind {"canonical_signature": "long () const noexcept", "id": "clang:pr485_uc", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": true, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures result == (self._p != nullptr ? self._p->_count : 0)
//@ throws false
//@ modifies nothing
long p1(const void* self) noexcept;

//@ target demo::pipe_r::operator=(demo::pipe_r &&) noexcept
//@ bind {"canonical_signature": "demo::pipe_r &(demo::pipe_r &&) noexcept", "id": "clang:pr485_sw", "owner": {"column": 1, "file": "include/a.hh", "line": 2, "offset": 10}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures self._bufp == old(other._bufp) && other._bufp == old(self._bufp)
//@ throws false
//@ modifies self
//@ modifies other
void* p2(void* self, void* other) noexcept;

//@ target demo::ntoh()
//@ bind {"canonical_signature": "void ()", "id": "clang:pr485_nt", "owner": {"column": 1, "file": "include/a.hh", "line": 3, "offset": 20}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures true
//@ throws false
//@ modifies nothing
void p3();

//@ target demo::ntoh_mod()
//@ bind {"canonical_signature": "void ()", "id": "clang:pr485_nt_bad", "owner": {"column": 1, "file": "include/a.hh", "line": 4, "offset": 30}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures true
//@ throws false
//@ modifies self
void p4(void* self);
"#;
    let parsed_pr485 = contracts_sidecar::parse_sidecar_str(
        "include/a.hh.contracts.hpp",
        sc_pr485,
        Some("include/a.hh"),
    )
    .unwrap();
    let cond_deref = Member::Getter(Read::IfNonNullDerefMember {
        ptr: "_p".into(),
        member: "_count".into(),
        else_val: 0,
    });
    let swap_m = Member::SwapField {
        param: "other".into(),
        field: "_bufp".into(),
    };
    assert!(candidate(&parsed_pr485.target_blocks[0]));
    assert!(candidate(&parsed_pr485.target_blocks[1]));
    assert!(candidate(&parsed_pr485.target_blocks[2]));
    assert!(!candidate(&parsed_pr485.target_blocks[3]));
    let cond_deref_res = equation_for_target(
        &parsed_pr485.target_blocks[0],
        &cond_deref,
        "result == (self._p != nullptr ? self._p->_count : 0)",
    )
    .unwrap();
    assert!(equation(&cond_deref, "result == (self._p != nullptr ? self._p->_count : 1)").is_none());
    let swap_res = equation_for_target(
        &parsed_pr485.target_blocks[1],
        &swap_m,
        "self._bufp == old(other._bufp) && other._bufp == old(self._bufp)",
    )
    .unwrap();
    assert!(equation(&swap_m, "self._bufp == old(x._bufp) && x._bufp == old(self._bufp)").is_none());
    let noop_true_res = equation_for_target(&parsed_pr485.target_blocks[2], &Member::NoOp, "true").unwrap();

    // PR #488: MoveAssign (`if (this != &x) { ... } return *this;`) requiring `&self != &x`,
    // and Constructor with `nullptr` for `Initial::Zero`.
    let sc_pr488 = r#"
//@ target demo::tbuf::operator=(demo::tbuf &&) noexcept
//@ bind {"canonical_signature": "demo::tbuf &(demo::tbuf &&) noexcept", "id": "clang:pr488_ma", "owner": {"column": 1, "file": "include/a.hh", "line": 1, "offset": 0}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires &self != &x
//@ ensures self._buffer == old(x._buffer) && x._buffer == nullptr && self._size == old(x._size) && x._size == 0
//@ throws false
//@ modifies self
//@ modifies x
void* q1(void* self, void* x) noexcept;

//@ target demo::tbuf::operator=(demo::tbuf &&) noexcept
//@ bind {"canonical_signature": "demo::tbuf &(demo::tbuf &&) noexcept", "id": "clang:pr488_ma_bad", "owner": {"column": 1, "file": "include/a.hh", "line": 2, "offset": 10}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures self._buffer == old(x._buffer) && x._buffer == nullptr && self._size == old(x._size) && x._size == 0
//@ throws false
//@ modifies self
//@ modifies x
void* q2(void* self, void* x) noexcept;

//@ target demo::fmap::fmap() noexcept
//@ bind {"canonical_signature": "void () noexcept", "id": "clang:pr488_fm", "owner": {"column": 1, "file": "include/a.hh", "line": 3, "offset": 20}, "ownership": "definition", "profiles": {}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "tc"}
//@ status ready
//@ requires true
//@ ensures self._addr == nullptr && self._length == 0
//@ throws false
//@ modifies self
void q3(void* self) noexcept;
"#;
    let parsed_pr488 = contracts_sidecar::parse_sidecar_str(
        "include/a.hh.contracts.hpp",
        sc_pr488,
        Some("include/a.hh"),
    )
    .unwrap();
    let ma_m = Member::MoveAssign {
        param: "x".into(),
        transfers: std::collections::BTreeMap::from([
            ("_buffer".into(), Initial::Zero),
            ("_size".into(), Initial::Zero),
        ]),
    };
    let fm_m = Member::Constructor {
        parameters: vec![],
        fields: std::collections::BTreeMap::from([
            ("_addr".into(), Initial::Zero),
            ("_length".into(), Initial::Zero),
        ]),
    };
    assert!(candidate(&parsed_pr488.target_blocks[0]));
    assert!(!candidate(&parsed_pr488.target_blocks[1]));
    assert!(candidate(&parsed_pr488.target_blocks[2]));
    let ma_res = equation_for_target(
        &parsed_pr488.target_blocks[0],
        &ma_m,
        "self._buffer == old(x._buffer) && x._buffer == nullptr && self._size == old(x._size) && x._size == 0",
    )
    .unwrap();
    assert!(equation_for_target(
        &parsed_pr488.target_blocks[1],
        &ma_m,
        "self._buffer == old(x._buffer) && x._buffer == nullptr && self._size == old(x._size) && x._size == 0",
    )
    .is_none());
    let fm_res = equation_for_target(
        &parsed_pr488.target_blocks[2],
        &fm_m,
        "self._addr == nullptr && self._length == 0",
    )
    .unwrap();

    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
        let mut code = String::new();
        let mut project = contracts_antt::AnTTProjectInput::new("member_cmp_test");
        for (i, eq) in [
            &cc_eq_res,
            &cc_ne_res,
            &cc_lt_res,
            &cf_eq_res,
            &cf_ne_res,
            &cf_ge_res,
            &pcc_eq_res,
            &pcc_lt_res,
            &null_or_res,
            &zero_and_res,
            &gt_zero_and_res,
            &upd_add_res,
            &upd_dec_res,
            &upd_multi_res,
            &copy_set_res,
            &multi_cmp_res,
            &arith_const_res,
            &shl_res,
            &any_res,
            &pfield_res,
            &p2_res,
            &noop_self_res,
            &noop_param_res,
            &u16_shift_res,
            &addr_ctor_res,
            &ref_pf_res,
            &ptr_p_res,
            &str_res,
            &null_res,
            &self_res,
            &addr_res,
            &enum_res,
            &empty_dtor_res,
            &deref_res,
            &mv1_res,
            &mv2_res,
            &ex_zero_res,
            &ex_param_res,
            &dm_cmp_res,
            &dm_field_res,
            &cond_deref_res,
            &swap_res,
            &noop_true_res,
            &ma_res,
            &fm_res,
        ]
        .into_iter()
        .enumerate()
        {
            code.push_str(&eq.theorem(i));
            project.show_theorem(format!("member_cmp_test.member_{i}"));
        }
        let lib = source_text(&serde_json::json!({"test": "cmp"}), &code).unwrap();
        project.add_file("src/Lib.antt", lib);
        let receipt = contracts_antt::AnTTRunner::discover()
            .unwrap()
            .verify_project(&project)
            .unwrap();
        assert_eq!(receipt.verdict, contracts_antt::DualKernelVerdict::Passed);
        assert_eq!(receipt.dual_kernel.axioms_none_count, 45);
    }
}

#[test]
fn ordered_difference_binds_operands_width_frame_and_return() {
    let raw = r#"
//@ target demo::window::remaining() const
//@ bind {"canonical_signature":"unsigned long () const","id":"clang:remaining","owner":{"column":12,"file":"include/window.hh","line":7,"offset":88},"ownership":"definition","profiles":{},"qualifiers":{"const":true,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[],"toolchain":"tc"}
//@ status ready
//@ pure
//@ requires self.used <= self.total
//@ ensures result == self.total - self.used
//@ throws false
//@ modifies nothing
unsigned long remaining(const window& self);
"#;
    let parse = |s: &str| {
        contracts_sidecar::parse_sidecar_str(
            "include/window.hh.contracts.hpp",
            s,
            Some("include/window.hh"),
        )
        .unwrap()
        .target_blocks
        .remove(0)
    };
    let t = parse(raw);
    for (ty, width) in [
        ("unsigned int", 32),
        ("unsigned long", 64),
        ("unsigned long long", 64),
    ] {
        let m = Member::Getter(Read::Arithmetic {
            left: "total".into(),
            op: "-".into(),
            right: "used".into(),
            width,
        });
        let mut eq = equation(&m, "result == self.total - self.used").unwrap();
        let text = raw.replace("unsigned long", ty);
        let target = parse(&text);
        assert!(pure_source_contract(&target, &m, &eq));
        for (from, to) in [
            ("self.used <= self.total", "self.total <= self.used"),
            ("self.used <= self.total", "self.used <= self.capacity"),
            ("self.total - self.used", "self.used - self.total"),
            ("modifies nothing", "modifies self"),
            ("throws false", "throws true"),
            ("//@ pure\n", ""),
            (ty, "int"),
            (
                ty,
                if width == 32 {
                    "unsigned long"
                } else {
                    "unsigned int"
                },
            ),
        ] {
            assert!(
                !pure_source_contract(&parse(&text.replace(from, to)), &m, &eq),
                "{to}"
            );
        }
        eq.fields.reverse();
        assert!(!pure_source_contract(&target, &m, &eq));
        eq.fields.reverse();
        eq.result = "m".into();
        assert!(!pure_source_contract(&target, &m, &eq));
    }
    let m = Member::Getter(Read::Arithmetic {
        left: "total".into(),
        op: "+".into(),
        right: "used".into(),
        width: 64,
    });
    let sum = equation(&m, "result == self.total + self.used").unwrap();
    assert!(!pure_source_contract(&t, &m, &sum));
}
