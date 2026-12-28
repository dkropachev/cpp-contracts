//! The macro emits parenthesized operations. Resolve a small set of typed
//! scalar predicates and leave all other annotations in the raw receipt.

use crate::{SharedParameter, SharedType};

#[derive(Clone, Copy, PartialEq)]
enum Ty<'a> {
    Bool,
    Integer(&'a str),
    Literal(u128),
}

fn scalar(t: &SharedType) -> Option<Ty<'_>> {
    match t {
        SharedType::Bool { .. } => Some(Ty::Bool),
        SharedType::Integer {
            source_type: Some(s),
            ..
        } => Some(Ty::Integer(s)),
        _ => None,
    }
}

fn compatible<'a>(a: Ty<'a>, b: Ty<'a>, width: u16) -> Option<Ty<'a>> {
    match (a, b) {
        (Ty::Literal(n), Ty::Integer(t)) | (Ty::Integer(t), Ty::Literal(n)) => {
            let bits = if &t[1..] == "size" {
                width
            } else {
                t[1..].parse().ok()?
            };
            let available = bits - u16::from(t.starts_with('i'));
            (available == 128 || n < (1u128 << available)).then_some(Ty::Integer(t))
        }
        _ if a == b => Some(a),
        _ => None,
    }
}

fn expression<'a>(
    s: &'a str,
    params: &'a [SharedParameter],
    result: Option<&'a SharedType>,
    width: u16,
    budget: u8,
) -> Option<Ty<'a>> {
    let remaining = budget.checked_sub(1)?;
    let child = |s| expression(s, params, result, width, remaining);
    let mut depth = 0usize;
    let mut outer = true;
    for (i, c) in s.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 && i + 1 != s.len() {
                    outer = false;
                }
            }
            ' ' if depth == 0 => {
                let (op, rhs) = s[i + 1..].split_once(' ')?;
                let common = compatible(child(&s[..i])?, child(rhs)?, width)?;
                return match op {
                    "==" | "!=" => Some(Ty::Bool),
                    "<" | ">" | "<=" | ">=" if matches!(common, Ty::Integer(_)) => Some(Ty::Bool),
                    "&&" | "||" if common == Ty::Bool => Some(Ty::Bool),
                    "&" | "|" | "^" if matches!(common, Ty::Integer(_)) => Some(common),
                    _ => None,
                };
            }
            _ => (),
        }
    }
    if depth != 0 {
        return None;
    }
    if outer && s.starts_with('(') {
        return child(&s[1..s.len() - 1]);
    }
    if let Some(arg) = s.strip_prefix('!') {
        return (child(arg)? == Ty::Bool).then_some(Ty::Bool);
    }
    if let Some((receiver, call)) = s.split_once('.') {
        let (method, value) = call.strip_suffix(')')?.split_once('(')?;
        if !matches!(method, "wrapping_add" | "wrapping_sub" | "wrapping_mul") {
            return None;
        }
        let ty = compatible(child(receiver)?, child(value)?, width)?;
        return matches!(ty, Ty::Integer(_)).then_some(ty);
    }
    if matches!(s, "true" | "false") {
        return Some(Ty::Bool);
    }
    if s == "result" {
        return scalar(result?);
    }
    if let Some(p) = params.iter().find(|p| p.name == s) {
        return scalar(&p.ty);
    }
    let end = s.bytes().take_while(u8::is_ascii_digit).count();
    let value = Ty::Literal(s[..end].parse().ok()?);
    match &s[end..] {
        "" => Some(value),
        t @ ("u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64"
        | "i128" | "isize") => compatible(value, Ty::Integer(t), width),
        _ => None,
    }
}

pub(super) fn predicate(
    text: &str,
    params: &[SharedParameter],
    result: Option<&SharedType>,
    width: u16,
) -> bool {
    expression(text, params, result, width, 64) == Some(Ty::Bool)
}
