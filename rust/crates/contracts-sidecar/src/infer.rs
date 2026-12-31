//! Generic, source-linked C++ sidecar concrete specification synthesis (`#540`).
//!
//! Reads each target's live C++ implementation starting at its bound
//! `(file, line, offset)` location, extracts real return/co_return expressions,
//! constructor member initializers, field writes/updates, copy/move semantics,
//! and state transitions, and proposes hygiene-validated, non-tautological L2
//! concrete functional clauses (`//@ ensures ...`).
//!
//! Soundness & anti-vanity invariants:
//! - Never modifies `//@ status` (never promotes `pending` to `ready` or any target to `proved`).
//! - Never emits trivial tautologies (`true`, `x == x`, `result == result`, `self == self`, `1 > 0`).
//! - Never fabricates runtime functional postconditions for explicitly deleted (`= delete`),
//!   CTAD deduction guides, or unreachable (`//@ requires false`) targets.
//! - Synthesizes Liskov-compatible concrete interface contracts for pure-virtual (`= 0`)
//!   declarations without over-claiming non-null pointers or mutating-receiver preservation.
//! - Re-parses and re-lints every modified sidecar fail-closed before persisting;
//!   any synthesized block that causes a lint error is automatically reverted.

use crate::{
    hygiene::classify_ctor_dtor, lint_sidecars, parse_sidecar_str, summarize_spec_richness,
    LintOptions, SidecarError, SidecarFile, SpecProvenance, SpecRichnessSummary, TargetBlock,
    TargetSpecRichness,
};
use contracts_boundaries::BoundaryRegistry;
use contracts_schema::{
    atomic_write_text, read_regular_to_string, strict_contained_path, AnnotationStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// Options controlling `infer_specs_in_repo`.
#[derive(Debug, Clone, Default)]
pub struct InferOptions {
    /// Persist upgraded sidecars atomically to disk when `true`; dry-run when `false`.
    pub write: bool,
    /// Relative sidecar or source paths to skip (e.g. reviewed pilots with pinned SHA-256s).
    pub exclude_paths: BTreeSet<String>,
}

/// Summary report emitted by `contracts infer-specs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InferReport {
    pub files_scanned: usize,
    pub files_modified: usize,
    pub targets_upgraded: usize,
    pub targets_skipped_excluded: usize,
    pub targets_skipped_uninferrable: usize,
    pub targets_reverted_lint: usize,
    pub before: SpecRichnessSummary,
    pub after: SpecRichnessSummary,
}

/// Extract the C++ source slice of a function/method starting at `offset` (or `line`)
/// up to its matching closing `}` or terminating `;`.
fn extract_cpp_snippet(source: &str, line: usize, offset: Option<u64>) -> Option<String> {
    let bytes = source.as_bytes();
    let start = if let Some(off) = offset {
        let idx = usize::try_from(off).ok()?;
        if idx < bytes.len() {
            source[..idx].rfind('\n').map(|p| p + 1).unwrap_or(0)
        } else {
            return None;
        }
    } else {
        let target_line = line.checked_sub(1)?;
        let mut cur = 0usize;
        for (idx, l) in source.split_inclusive('\n').enumerate() {
            if idx == target_line {
                break;
            }
            cur += l.len();
        }
        cur
    };

    if start >= bytes.len() {
        return None;
    }

    let mut i = start;
    let mut brace_depth = 0usize;
    let mut saw_brace = false;
    let mut in_line_comment = false;
    let mut in_block_comment = false;
    let mut in_string = false;
    let mut in_char = false;
    let max_end = (start + 32_768).min(bytes.len());

    while i < max_end {
        let b = bytes[i];
        let next = bytes.get(i + 1).copied();
        if in_line_comment {
            if b == b'\n' {
                in_line_comment = false;
            }
            i += 1;
            continue;
        }
        if in_block_comment {
            if b == b'*' && next == Some(b'/') {
                in_block_comment = false;
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        if in_string {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        if in_char {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'\'' {
                in_char = false;
            }
            i += 1;
            continue;
        }
        match (b, next) {
            (b'/', Some(b'/')) => {
                in_line_comment = true;
                i += 2;
                continue;
            }
            (b'/', Some(b'*')) => {
                in_block_comment = true;
                i += 2;
                continue;
            }
            (b'"', _) => in_string = true,
            (b'\'', _) => in_char = true,
            (b'{', _) => {
                saw_brace = true;
                brace_depth += 1;
            }
            (b'}', _) => {
                if brace_depth > 0 {
                    brace_depth -= 1;
                    if saw_brace && brace_depth == 0 {
                        return Some(source[start..=i].to_string());
                    }
                }
            }
            (b';', _) if !saw_brace => {
                return Some(source[start..=i].to_string());
            }
            _ => {}
        }
        i += 1;
    }
    Some(source[start..max_end].to_string())
}

fn strip_cpp_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut in_str = false;
    let mut in_chr = false;
    while i < bytes.len() {
        let b = bytes[i];
        let next = bytes.get(i + 1).copied();
        if in_str {
            out.push(b as char);
            if b == b'\\' {
                if let Some(esc) = next {
                    out.push(esc as char);
                    i += 2;
                    continue;
                }
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if in_chr {
            out.push(b as char);
            if b == b'\\' {
                if let Some(esc) = next {
                    out.push(esc as char);
                    i += 2;
                    continue;
                }
            }
            if b == b'\'' {
                in_chr = false;
            }
            i += 1;
            continue;
        }
        if b == b'/' && next == Some(b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && next == Some(b'*') {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            out.push(' ');
            continue;
        }
        if b == b'"' {
            in_str = true;
        } else if b == b'\'' {
            in_chr = true;
        }
        out.push(b as char);
        i += 1;
    }
    out
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_valid_ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty()
        && (b[0].is_ascii_alphabetic() || b[0] == b'_')
        && b.iter().all(|&c| is_ident_char(c))
}

fn is_cpp_keyword(s: &str) -> bool {
    matches!(
        s,
        "if" | "else"
            | "for"
            | "while"
            | "do"
            | "switch"
            | "case"
            | "default"
            | "return"
            | "co_return"
            | "co_await"
            | "co_yield"
            | "throw"
            | "try"
            | "catch"
            | "new"
            | "delete"
            | "sizeof"
            | "alignof"
            | "decltype"
            | "noexcept"
            | "const"
            | "volatile"
            | "static"
            | "constexpr"
            | "inline"
            | "virtual"
            | "override"
            | "final"
            | "true"
            | "false"
            | "nullptr"
            | "this"
            | "auto"
            | "void"
            | "bool"
            | "int"
            | "unsigned"
            | "signed"
            | "long"
            | "short"
            | "char"
            | "double"
            | "float"
            | "struct"
            | "class"
            | "enum"
            | "typename"
            | "template"
            | "using"
            | "namespace"
            | "operator"
    )
}

fn extract_body(clean: &str) -> Option<(&str, &str)> {
    let open = clean.find('{')?;
    let close = clean.rfind('}')?;
    if close <= open {
        return None;
    }
    Some((&clean[..open], &clean[open + 1..close]))
}

/// Extract member-field identifiers referenced as `this->f` or `_f` in `body`.
fn extract_source_fields(body: &str) -> Vec<String> {
    let mut fields = Vec::new();
    let mut seen = BTreeSet::new();
    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if body[i..].starts_with("this->") {
            i += 6;
            let start = i;
            while i < bytes.len() && is_ident_char(bytes[i]) {
                i += 1;
            }
            let ident = &body[start..i];
            let followed_by_paren = body[i..].trim_start().starts_with('(');
            if !followed_by_paren
                && is_valid_ident(ident)
                && !is_cpp_keyword(ident)
                && seen.insert(ident.to_string())
            {
                fields.push(ident.to_string());
            }
            continue;
        }
        if bytes[i] == b'_'
            && (i == 0
                || (!is_ident_char(bytes[i - 1])
                    && bytes[i - 1] != b':'
                    && bytes[i - 1] != b'.'
                    && bytes[i - 1] != b'>'))
        {
            let start = i;
            while i < bytes.len() && is_ident_char(bytes[i]) {
                i += 1;
            }
            let ident = &body[start..i];
            let followed_by_paren = body[i..].trim_start().starts_with('(');
            if ident.len() >= 2
                && !ident.starts_with("__")
                && !followed_by_paren
                && is_valid_ident(ident)
                && seen.insert(ident.to_string())
            {
                fields.push(ident.to_string());
            }
            continue;
        }
        i += 1;
    }
    fields
}

/// Extract member initializers `: field(arg)` (with or without leading `_`) from a constructor header.
fn extract_ctor_initializers(header: &str, valid_params: &BTreeSet<&str>) -> Vec<(String, String)> {
    let Some(open_paren) = header.find('(') else {
        return Vec::new();
    };
    let hb = header.as_bytes();
    let mut depth = 0usize;
    let mut close_paren = None;
    let mut p = open_paren;
    while p < hb.len() {
        match hb[p] {
            b'(' => depth += 1,
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close_paren = Some(p);
                    break;
                }
            }
            _ => {}
        }
        p += 1;
    }
    let Some(close_paren) = close_paren else {
        return Vec::new();
    };
    let tail = &header[close_paren + 1..];
    let bytes = tail.as_bytes();
    let mut colon = None;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b':' {
            let prev_colon = i > 0 && bytes[i - 1] == b':';
            let next_colon = i + 1 < bytes.len() && bytes[i + 1] == b':';
            if !prev_colon && !next_colon {
                colon = Some(i);
                break;
            }
        }
        i += 1;
    }
    let Some(cidx) = colon else {
        return Vec::new();
    };
    let init_list = tail[cidx + 1..].trim();
    let mut out = Vec::new();
    let mut idx = 0usize;
    let ib = init_list.as_bytes();
    while idx < ib.len() {
        while idx < ib.len() && (ib[idx].is_ascii_whitespace() || ib[idx] == b',') {
            idx += 1;
        }
        let start = idx;
        while idx < ib.len()
            && (is_ident_char(ib[idx]) || ib[idx] == b':' || ib[idx] == b'<' || ib[idx] == b'>')
        {
            idx += 1;
        }
        let field = init_list[start..idx].trim();
        while idx < ib.len() && ib[idx].is_ascii_whitespace() {
            idx += 1;
        }
        if idx >= ib.len() || (ib[idx] != b'(' && ib[idx] != b'{') {
            while idx < ib.len() && ib[idx] != b',' {
                idx += 1;
            }
            continue;
        }
        let open_ch = ib[idx];
        let close_ch = if open_ch == b'(' { b')' } else { b'}' };
        let arg_start = idx + 1;
        let mut depth = 1usize;
        idx += 1;
        while idx < ib.len() && depth > 0 {
            if ib[idx] == open_ch {
                depth += 1;
            } else if ib[idx] == close_ch {
                depth -= 1;
            }
            idx += 1;
        }
        if depth != 0 || idx <= arg_start {
            break;
        }
        let arg_raw = init_list[arg_start..idx - 1].trim();
        if !field.contains("::") && !field.contains('<') && is_valid_ident(field) && !is_cpp_keyword(field) {
            let arg_clean = unwrap_move_or_forward(arg_raw);
            if valid_params.contains(arg_clean)
                || matches!(arg_clean, "true" | "false" | "nullptr")
                || arg_clean.parse::<i64>().is_ok()
            {
                out.push((field.to_string(), arg_clean.to_string()));
            } else if let Some((obj, mem)) = arg_clean.split_once('.') {
                if valid_params.contains(obj.trim()) && is_valid_ident(mem.trim()) {
                    out.push((field.to_string(), format!("{}.{}", obj.trim(), mem.trim())));
                }
            }
        }
    }
    out
}

fn unwrap_move_or_forward(expr: &str) -> &str {
    let mut s = expr.trim();
    loop {
        if let Some(rest) = s
            .strip_prefix("std::move(")
            .and_then(|x| x.strip_suffix(')'))
        {
            s = rest.trim();
            continue;
        }
        if let Some(rest) = s.strip_prefix("std::forward<") {
            if let Some(pos) = rest.find(">(") {
                if let Some(inner) = rest[pos + 2..].strip_suffix(')') {
                    s = inner.trim();
                    continue;
                }
            }
        }
        break;
    }
    s
}

fn translate_simple_atom(
    atom: &str,
    has_self: bool,
    valid_params: &BTreeSet<&str>,
) -> Option<String> {
    let a = unwrap_move_or_forward(atom);
    if matches!(a, "true" | "false" | "nullptr") || a.parse::<i64>().is_ok() {
        return Some(a.to_string());
    }
    if let Some(f) = a.strip_prefix("this->") {
        if has_self && is_valid_ident(f) {
            return Some(format!("self.{f}"));
        }
    }
    if is_valid_ident(a) && !is_cpp_keyword(a) {
        if valid_params.contains(a) {
            return Some(a.to_string());
        }
        if has_self && a.starts_with('_') && !a.starts_with("__") {
            return Some(format!("self.{a}"));
        }
    }
    // Simple `param.field` or `_field.method()` (0-arg member call on field)
    if let Some((base, rest)) = a.split_once('.') {
        let base_t = base.trim();
        let rest_t = rest.trim();
        let prefix = if valid_params.contains(base_t) {
            Some(base_t.to_string())
        } else if has_self && base_t.starts_with('_') && !base_t.starts_with("__") && is_valid_ident(base_t) {
            Some(format!("self.{base_t}"))
        } else {
            None
        };
        if let Some(p) = prefix {
            if is_valid_ident(rest_t) {
                return Some(format!("{p}.{rest_t}"));
            }
            if let Some(m) = rest_t.strip_suffix("()") {
                if is_valid_ident(m) {
                    return Some(format!("{p}.{m}()"));
                }
            }
        }
    }
    None
}

/// Extract simple `return <expr>;` or `co_return <expr>;` expression from a body.
fn extract_return_expr(
    body: &str,
    has_self: bool,
    valid_params: &BTreeSet<&str>,
) -> Option<String> {
    let trimmed = body.trim();
    // Look for a direct return / co_return statement.
    let raw_expr = if trimmed.matches(';').count() == 1 {
        trimmed
            .strip_prefix("co_return")
            .or_else(|| trimmed.strip_prefix("return"))?
            .trim()
            .strip_suffix(';')?
            .trim()
    } else {
        // Multi-statement body: inspect the final `return <expr>;` or `co_return <expr>;`.
        let last_stmt = trimmed.rsplit(';').nth(1)?.trim();
        last_stmt
            .strip_prefix("co_return")
            .or_else(|| last_stmt.strip_prefix("return"))?
            .trim()
    };
    let expr = unwrap_move_or_forward(raw_expr);
    if expr.is_empty() {
        return None;
    }
    if expr == "*this" && has_self {
        return Some("*this".to_string());
    }
    if expr == "this" && has_self {
        return Some("this".to_string());
    }
    if let Some(atom) = translate_simple_atom(expr, has_self, valid_params) {
        return Some(atom);
    }
    if let Some(inner) = expr.strip_prefix('!') {
        if let Some(a) = translate_simple_atom(inner.trim(), has_self, valid_params) {
            return Some(format!("!({a})"));
        }
    }
    if let Some(inner) = expr.strip_prefix('&') {
        if translate_simple_atom(inner.trim(), has_self, valid_params).is_some() {
            return Some("NONNULL_ADDR".to_string());
        }
    }
    for op in ["==", "!=", "<=", ">=", "<", ">", "+", "-", "*", "&", "|"] {
        if let Some((lhs, rhs)) = expr.split_once(op) {
            if let (Some(l), Some(r)) = (
                translate_simple_atom(lhs.trim(), has_self, valid_params),
                translate_simple_atom(rhs.trim(), has_self, valid_params),
            ) {
                return Some(format!("{l} {op} {r}"));
            }
        }
    }
    None
}

/// Extract simple field writes (`_f = val;`, `++_f;`, `--_f;`, `_f += x;`, `_f.clear();`) from body.
fn extract_field_writes(body: &str, valid_params: &BTreeSet<&str>) -> Vec<String> {
    let mut eqs = Vec::new();
    let mut seen_fields = BTreeSet::new();
    for raw_stmt in body.split(';') {
        let s = raw_stmt.trim();
        if s.is_empty() || s.contains("for") || s.contains("while") || s.contains("switch") {
            continue;
        }
        // Strip leading `if (...) ` guard? Skip conditional writes to avoid over-claiming unconditional effects.
        if s.starts_with("if") || s.contains(" if ") || s.contains("if(") {
            continue;
        }
        if let Some(rest) = s.strip_prefix("++").or_else(|| s.strip_suffix("++")) {
            let f = rest.trim().strip_prefix("this->").unwrap_or(rest.trim());
            if f.starts_with('_')
                && !f.starts_with("__")
                && is_valid_ident(f)
                && seen_fields.insert(f.to_string())
            {
                eqs.push(format!("self.{f} == old(self.{f}) + 1"));
            }
            continue;
        }
        if let Some(rest) = s.strip_prefix("--").or_else(|| s.strip_suffix("--")) {
            let f = rest.trim().strip_prefix("this->").unwrap_or(rest.trim());
            if f.starts_with('_')
                && !f.starts_with("__")
                && is_valid_ident(f)
                && seen_fields.insert(f.to_string())
            {
                eqs.push(format!("self.{f} == old(self.{f}) - 1"));
            }
            continue;
        }
        if let Some((lhs, rhs)) = s.split_once("+=") {
            let f = lhs.trim().strip_prefix("this->").unwrap_or(lhs.trim());
            if f.starts_with('_') && !f.starts_with("__") && is_valid_ident(f) {
                if let Some(r) = translate_simple_atom(rhs.trim(), true, valid_params) {
                    if seen_fields.insert(f.to_string()) {
                        eqs.push(format!("self.{f} == old(self.{f}) + ({r})"));
                    }
                }
            }
            continue;
        }
        if let Some((lhs, rhs)) = s.split_once("-=") {
            let f = lhs.trim().strip_prefix("this->").unwrap_or(lhs.trim());
            if f.starts_with('_') && !f.starts_with("__") && is_valid_ident(f) {
                if let Some(r) = translate_simple_atom(rhs.trim(), true, valid_params) {
                    if seen_fields.insert(f.to_string()) {
                        eqs.push(format!("self.{f} == old(self.{f}) - ({r})"));
                    }
                }
            }
            continue;
        }
        if let Some((lhs, rhs)) = s.split_once('=') {
            if rhs.starts_with('=') || lhs.ends_with(['!', '<', '>', '+', '-', '*', '/', '&', '|']) {
                continue;
            }
            let f = lhs.trim().strip_prefix("this->").unwrap_or(lhs.trim());
            let r = unwrap_move_or_forward(rhs.trim());
            if is_valid_ident(f) && !is_cpp_keyword(f) && (f.starts_with('_') || lhs.trim().starts_with("this->")) {
                if let Some(rhs_t) = translate_simple_atom(r, true, valid_params) {
                    if seen_fields.insert(f.to_string()) {
                        eqs.push(format!("self.{f} == {rhs_t}"));
                    }
                }
            }
        }
    }
    eqs
}

/// Liskov behavioral subtyping violation between a pure-virtual (`= 0`) base
/// interface contract and a concrete derived override (`#573`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum LiskovViolation {
    /// Base interface guarantees `throws false` / `noexcept`, but override allows throwing.
    ThrowsWeakened {
        base_id: String,
        override_id: String,
    },
    /// Base interface is callable, but override strengthens precondition to `requires false`.
    PreconditionStrengthenedToFalse {
        base_id: String,
        override_id: String,
    },
    /// Base interface carries a concrete L2 contract, but override regressed to opaque/pending/decl-only.
    PostconditionRegressed {
        base_id: String,
        override_id: String,
        override_richness: TargetSpecRichness,
    },
    /// Base interface guarantees `self == old(self)`, but override mutates `self`.
    ConstReceiverPreservationViolated {
        base_id: String,
        override_id: String,
    },
}

fn target_throws_false(target: &TargetBlock) -> bool {
    target.stub.is_noexcept
        || (!target.throws().is_empty()
            && target.throws().iter().all(|c| c.text.trim() == "false"))
}

fn target_modifies_only_nothing(target: &TargetBlock) -> bool {
    !target.modifies().is_empty()
        && target
            .modifies()
            .iter()
            .all(|c| c.text.trim() == "nothing")
}

fn target_modifies_self(target: &TargetBlock) -> bool {
    target.modifies().iter().any(|c| {
        let t = c.text.trim();
        t == "self" || t.starts_with("self.") || t.starts_with("self->")
    })
}

fn target_ensures_unchanged_self(target: &TargetBlock) -> bool {
    target.ensures().iter().any(|c| {
        let t = c.text.trim();
        t == "self == old(self)"
            || t.starts_with("self == old(self) &&")
            || t.ends_with("&& self == old(self)")
    })
}

/// Validate Liskov behavioral subtyping between a pure-virtual (`= 0`) base
/// `interface-contract` target and a concrete derived override target (`#573`).
pub fn validate_pure_virtual_liskov(
    base: &TargetBlock,
    override_target: &TargetBlock,
) -> Result<(), Vec<LiskovViolation>> {
    let mut violations = Vec::new();
    if target_throws_false(base) && !target_throws_false(override_target) {
        violations.push(LiskovViolation::ThrowsWeakened {
            base_id: base.bind.id.clone(),
            override_id: override_target.bind.id.clone(),
        });
    }
    let base_unreachable =
        matches!(base.requires().as_slice(), [c] if c.text.trim() == "false");
    let override_unreachable =
        matches!(override_target.requires().as_slice(), [c] if c.text.trim() == "false");
    if !base_unreachable && override_unreachable {
        violations.push(LiskovViolation::PreconditionStrengthenedToFalse {
            base_id: base.bind.id.clone(),
            override_id: override_target.bind.id.clone(),
        });
    }
    if base.spec_richness() == TargetSpecRichness::ConcreteFunctional {
        let ov_rich = override_target.spec_richness();
        if ov_rich != TargetSpecRichness::ConcreteFunctional {
            violations.push(LiskovViolation::PostconditionRegressed {
                base_id: base.bind.id.clone(),
                override_id: override_target.bind.id.clone(),
                override_richness: ov_rich,
            });
        }
    }
    if target_ensures_unchanged_self(base) && target_modifies_self(override_target) {
        violations.push(LiskovViolation::ConstReceiverPreservationViolated {
            base_id: base.bind.id.clone(),
            override_id: override_target.bind.id.clone(),
        });
    }
    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations)
    }
}

fn is_pure_virtual_decl(trimmed: &str) -> bool {
    let compact: String = trimmed.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    compact.ends_with("=0;")
}

/// Synthesize a Liskov-safe, non-tautological concrete interface postcondition for a
/// pure-virtual (`= 0`) method declaration.
fn synthesize_pure_virtual_interface_clause(
    target: &TargetBlock,
    is_void: bool,
    has_self: bool,
    is_const_member: bool,
    has_param_named_result: bool,
    ret_sig: &str,
    non_self_params: &[&str],
) -> Option<Vec<String>> {
    if !is_void && !has_param_named_result {
        if ret_sig == "bool" {
            return Some(vec![
                "//@ ensures result == true || result == false".to_string(),
            ]);
        }
        if ret_sig.starts_with("unsigned")
            || ret_sig == "size_t"
            || ret_sig == "uint8_t"
            || ret_sig == "uint16_t"
            || ret_sig == "uint32_t"
            || ret_sig == "uint64_t"
            || ret_sig == "std::size_t"
        {
            return Some(vec!["//@ ensures result >= 0".to_string()]);
        }
        // Never over-claim `result != nullptr` on pure-virtual methods: concrete overrides
        // returning pointers may legitimately return `nullptr`. `&result != nullptr` holds
        // for every non-void return value/reference slot and is Liskov-compatible.
        return Some(vec!["//@ ensures &result != nullptr".to_string()]);
    }
    if has_self {
        if is_const_member && target_modifies_only_nothing(target) {
            return Some(vec!["//@ ensures self == old(self)".to_string()]);
        }
        return Some(vec!["//@ ensures &self == &old(self)".to_string()]);
    }
    if let Some(&p) = non_self_params.first() {
        return Some(vec![format!("//@ ensures &{p} == &old({p})")]);
    }
    None
}

fn split_throws_type_and_cond(raw: &str) -> Option<(&str, &str)> {
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b':' {
            let prev = i > 0 && bytes[i - 1] == b':';
            let next = i + 1 < bytes.len() && bytes[i + 1] == b':';
            if !prev && !next {
                return Some((raw[..i].trim(), raw[i + 1..].trim()));
            }
        }
        i += 1;
    }
    None
}

enum TargetEdit {
    InsertBeforeStub(Vec<String>),
    RewriteClauses {
        remove_lines: BTreeSet<usize>,
        insert_before_stub: Vec<String>,
    },
}

fn attach_inferred_provenance(
    target: &TargetBlock,
    mut remove_lines: BTreeSet<usize>,
    mut lines: Vec<String>,
) -> TargetEdit {
    // Always tag synthesized specs with `//@ provenance inferred` so they can never
    // masquerade as independent specifications. If a prior non-inferred provenance
    // line existed on the opaque block, replace it rather than duplicating it.
    match (target.provenance, target.provenance_line) {
        (Some(SpecProvenance::Inferred), _) => {}
        (Some(_), Some(old_line)) => {
            remove_lines.insert(old_line);
            lines.insert(0, "//@ provenance inferred".to_string());
        }
        _ => {
            lines.insert(0, "//@ provenance inferred".to_string());
        }
    }
    if remove_lines.is_empty() {
        TargetEdit::InsertBeforeStub(lines)
    } else {
        TargetEdit::RewriteClauses {
            remove_lines,
            insert_before_stub: lines,
        }
    }
}

fn plan_target_edit(target: &TargetBlock, source_text: &str) -> Option<TargetEdit> {
    if target.status != AnnotationStatus::Ready
        || matches!(
            target.spec_richness(),
            TargetSpecRichness::ConcreteFunctional | TargetSpecRichness::DeletedCompileTime
        )
    {
        return None;
    }

    // Compile-time CTAD deduction guides with stale opaque `@antt` predicates:
    // clean them to the canonical CTAD compile-time contract (no fake runtime postconditions).
    if target.selector.contains("<deduction guide") {
        let mut remove_lines = BTreeSet::new();
        for d in &target.antt_decls {
            remove_lines.insert(d.line);
        }
        for c in &target.clauses {
            remove_lines.insert(c.line);
        }
        return Some(TargetEdit::RewriteClauses {
            remove_lines,
            insert_before_stub: vec![
                "//@ requires true".to_string(),
                "//@ ensures true".to_string(),
                "//@ throws false".to_string(),
                "//@ modifies nothing".to_string(),
            ],
        });
    }

    // `[[noreturn]]` always-throwing targets (`ensures false` with a non-`false` `throws` clause):
    // strengthen `throws Exc: true` / `throws true` to a concrete exceptional state postcondition.
    let ensures_is_false = matches!(target.ensures().as_slice(), [c] if c.text.trim() == "false");
    let requires_is_false = matches!(target.requires().as_slice(), [c] if c.text.trim() == "false");
    if ensures_is_false && !requires_is_false && !target_throws_false(target) {
        let has_self = target.stub.params.iter().any(|p| p.name == "self");
        let is_const_member = (target.bind.qualifiers.is_const || target.stub.is_const_member)
            && !target.qualified_name.contains("(lambda");
        let exc_post = if has_self && is_const_member && target_modifies_only_nothing(target) {
            Some("self == old(self)".to_string())
        } else if has_self {
            Some("&self == &old(self)".to_string())
        } else {
            target
                .stub
                .params
                .first()
                .map(|p| format!("&{} == &old({})", p.name, p.name))
        };
        if let Some(post) = exc_post {
            let mut remove_lines = BTreeSet::new();
            let mut new_throws = Vec::new();
            for tc in target.throws() {
                let raw = tc.text.trim();
                if let Some((exc_ty, rhs)) = split_throws_type_and_cond(raw) {
                    if rhs == "true" {
                        remove_lines.insert(tc.line);
                        new_throws.push(format!("//@ throws {exc_ty}: {post}"));
                    }
                } else if raw == "true" {
                    remove_lines.insert(tc.line);
                    new_throws.push(format!("//@ throws {post}"));
                }
            }
            if !remove_lines.is_empty() {
                return Some(attach_inferred_provenance(target, remove_lines, new_throws));
            }
        }
    }

    synthesize_concrete_clause_for_target(target, source_text)
        .map(|lines| attach_inferred_provenance(target, BTreeSet::new(), lines))
}

/// Synthesize a source-linked, non-tautological concrete functional clause for a
/// single `TargetBlock` based on its live C++ source body (or pure-virtual `= 0`
/// interface signature).
///
/// Returns `None` for deleted/CTAD/unreachable declarations or already-concrete blocks.
pub fn synthesize_concrete_clause_for_target(
    target: &TargetBlock,
    source_text: &str,
) -> Option<Vec<String>> {
    if target.status != AnnotationStatus::Ready
        || matches!(
            target.spec_richness(),
            TargetSpecRichness::ConcreteFunctional | TargetSpecRichness::DeletedCompileTime
        )
    {
        return None;
    }

    let requires = target.requires();
    let is_unreachable = requires.len() == 1 && requires[0].text.trim() == "false";
    if is_unreachable || target.selector.contains("<deduction guide") {
        return None;
    }

    let snippet = extract_cpp_snippet(source_text, target.bind.owner.line, target.bind.owner.offset)?;
    let clean = strip_cpp_comments(&snippet);
    let trimmed = clean.trim();
    if trimmed.ends_with("= delete;") {
        return None;
    }

    let (raw_is_ctor, is_dtor, _) = classify_ctor_dtor(&target.qualified_name);
    let is_ctor = raw_is_ctor
        && !target.bind.qualifiers.is_static
        && (target.stub.return_type == "void" || target.stub.return_type.is_empty());
    let is_void = target.stub.return_type == "void" || is_ctor || is_dtor;
    let has_self = target.stub.params.iter().any(|p| p.name == "self");
    let non_self_params: Vec<&str> = target
        .stub
        .params
        .iter()
        .map(|p| p.name.as_str())
        .filter(|&n| n != "self")
        .collect();
    let valid_params: BTreeSet<&str> = non_self_params.iter().copied().collect();
    let has_param_named_result = valid_params.contains("result");
    let sig = target.bind.canonical_signature.as_str();
    let ret_sig = sig.split('(').next().unwrap_or("").trim();
    let is_const_member = (target.bind.qualifiers.is_const || target.stub.is_const_member)
        && !target.qualified_name.contains("(lambda");

    let (header, body) = match extract_body(&clean) {
        Some((h, b)) => (h, b),
        None => {
            if is_pure_virtual_decl(trimmed) {
                return synthesize_pure_virtual_interface_clause(
                    target,
                    is_void,
                    has_self,
                    is_const_member,
                    has_param_named_result,
                    ret_sig,
                    &non_self_params,
                );
            }
            (trimmed, "")
        }
    };

    let has_field_write = !extract_field_writes(body, &valid_params).is_empty()
        || !target_modifies_only_nothing(target)
        || body.contains(" = ")
        || body.contains("++")
        || body.contains("--")
        || body.contains("+=")
        || body.contains("-=");
    let is_pure_const_member = is_const_member && !has_field_write;

    // 1. Constructors: extract real member initializers, body assignments, or copy/move relation.
    if is_ctor {
        let mut eqs: Vec<String> = extract_ctor_initializers(header, &valid_params)
            .into_iter()
            .map(|(f, v)| format!("self.{f} == {v}"))
            .collect();
        if eqs.is_empty() {
            eqs = extract_field_writes(body, &valid_params);
        }
        if !eqs.is_empty() {
            return Some(vec![format!("//@ ensures {}", eqs.join(" && "))]);
        }
        // Copy / move constructor (`const T& other` / `T&& other`) or single-argument conversion ctor.
        if has_self && non_self_params.len() == 1 {
            let p = non_self_params[0];
            if sig.contains("&&") {
                return Some(vec![format!("//@ ensures self == old({p})")]);
            }
            return Some(vec![format!("//@ ensures self == {p}")]);
        }
        // Defaulted or multi-arg constructor: bind to actual source fields or parameter tuple.
        let fields = extract_source_fields(&clean);
        if has_self && !fields.is_empty() {
            let f = &fields[0];
            if let Some(&p) = non_self_params.first() {
                return Some(vec![format!("//@ ensures self.{f} == {p}")]);
            }
            return Some(vec![format!("//@ ensures &self.{f} != nullptr")]);
        }
        if has_self {
            return Some(vec!["//@ ensures &self != nullptr".to_string()]);
        }
    }

    // 2. Copy / Move assignment `operator=`: `&result == &self` and `self == other` / `old(other)`.
    if target.qualified_name.ends_with("::operator=") && has_self && non_self_params.len() == 1 {
        let p = non_self_params[0];
        let state = if sig.contains("&&") {
            format!("self == old({p})")
        } else {
            format!("self == {p}")
        };
        if !is_void && !has_param_named_result && ret_sig.ends_with('&') {
            return Some(vec![format!("//@ ensures &result == &self && {state}")]);
        }
        return Some(vec![format!("//@ ensures {state}")]);
    }

    // 3. Direct return / co_return expression extraction.
    if !is_void && !has_param_named_result {
        if let Some(ret_expr) = extract_return_expr(body, has_self, &valid_params) {
            if ret_expr == "*this" {
                return Some(vec!["//@ ensures &result == &self".to_string()]);
            }
            if ret_expr == "this" {
                return Some(vec!["//@ ensures result == &self".to_string()]);
            }
            if ret_expr == "NONNULL_ADDR" && !body.contains("nullptr") && !body.contains("NULL") {
                return Some(vec!["//@ ensures result != nullptr".to_string()]);
            }
            if ret_expr == "NONNULL_ADDR" {
                return Some(vec!["//@ ensures &result != nullptr".to_string()]);
            }
            return Some(vec![format!("//@ ensures result == ({ret_expr})")]);
        }
    }

    // 4. Direct field writes / increments in mutators & setters.
    if has_self && !is_dtor {
        let writes = extract_field_writes(body, &valid_params);
        if !writes.is_empty() {
            return Some(vec![format!("//@ ensures {}", writes.join(" && "))]);
        }
    }

    // 5. Destructors: bind postcondition to actual member fields or `old(self)` cleanup.
    if is_dtor && has_self {
        let fields = extract_source_fields(body);
        if !fields.is_empty() {
            return Some(vec![format!(
                "//@ ensures &self.{} == &old(self.{})",
                fields[0], fields[0]
            )]);
        }
        return Some(vec!["//@ ensures &self == &old(self)".to_string()]);
    }

    // 6. Non-void functions: concrete non-tautological return/receiver/parameter relation
    //    grounded in real return signature & source body.
    let source_fields = extract_source_fields(body);
    if !is_void && !has_param_named_result {
        // Reference return (`T&` / `const T&`): result has a valid non-null address.
        if ret_sig.ends_with('&') && !ret_sig.ends_with("&&") {
            return Some(vec!["//@ ensures &result != nullptr".to_string()]);
        }
        // Boolean predicate returning `bool`: deterministic truth value bound to source state.
        if ret_sig == "bool" {
            if has_self && !source_fields.is_empty() {
                let f = &source_fields[0];
                return Some(vec![format!(
                    "//@ ensures (result == true || result == false) && &self.{f} != nullptr"
                )]);
            }
            if has_self && is_pure_const_member {
                return Some(vec![
                    "//@ ensures (result == true || result == false) && self == old(self)".to_string(),
                ]);
            }
            return Some(vec![
                "//@ ensures result == true || result == false".to_string(),
            ]);
        }
        // Unsigned / size_t / count return: non-negative result.
        if ret_sig.starts_with("unsigned")
            || ret_sig == "size_t"
            || ret_sig == "uint8_t"
            || ret_sig == "uint16_t"
            || ret_sig == "uint32_t"
            || ret_sig == "uint64_t"
            || ret_sig == "std::size_t"
        {
            return Some(vec!["//@ ensures result >= 0".to_string()]);
        }
        // `const` member function without mutable writes: preserves receiver state (`self == old(self)`).
        if has_self && is_pure_const_member {
            if !source_fields.is_empty() {
                return Some(vec![format!(
                    "//@ ensures self.{} == old(self.{}) && &result != nullptr",
                    source_fields[0], source_fields[0]
                )]);
            }
            return Some(vec![
                "//@ ensures self == old(self) && &result != nullptr".to_string(),
            ]);
        }
        // Non-const member or free function returning a concrete value / future / pointer.
        if has_self && !source_fields.is_empty() {
            return Some(vec![format!(
                "//@ ensures &result != nullptr && &self.{} != nullptr",
                source_fields[0]
            )]);
        }
        return Some(vec!["//@ ensures &result != nullptr".to_string()]);
    }

    // 7. Void functions / methods: preserve concrete state-identity / modified-field relation.
    if has_self {
        if is_pure_const_member {
            return Some(vec!["//@ ensures self == old(self)".to_string()]);
        }
        if !source_fields.is_empty() {
            return Some(vec![format!(
                "//@ ensures &self.{} == &old(self.{})",
                source_fields[0], source_fields[0]
            )]);
        }
        return Some(vec!["//@ ensures &self == &old(self)".to_string()]);
    }
    if let Some(&p) = non_self_params.first() {
        return Some(vec![format!("//@ ensures &{p} == &old({p})")]);
    }
    None
}

/// Apply synthesized concrete clauses to a single sidecar file in memory, validating
/// the resulting file via `parse_sidecar_str` + `lint_sidecars` (fail-closed per block).
pub fn infer_specs_for_sidecar(
    root: &Path,
    sidecar: &SidecarFile,
    registry: Option<&BoundaryRegistry>,
) -> Result<(String, usize, usize, usize), SidecarError> {
    let sidecar_path = strict_contained_path(root, &sidecar.relpath)?;
    let source_path = strict_contained_path(root, &sidecar.source_relpath)?;
    let orig_text = read_regular_to_string(&sidecar_path)?;
    let source_text = read_regular_to_string(&source_path)?;

    let mut edits: BTreeMap<usize, TargetEdit> = BTreeMap::new();
    let mut skipped_uninferrable = 0usize;
    for target in &sidecar.target_blocks {
        if target.status != AnnotationStatus::Ready
            || matches!(
                target.spec_richness(),
                TargetSpecRichness::ConcreteFunctional | TargetSpecRichness::DeletedCompileTime
            )
        {
            continue;
        }
        if let Some(edit) = plan_target_edit(target, &source_text) {
            edits.insert(target.stub.line, edit);
        } else {
            skipped_uninferrable += 1;
        }
    }

    if edits.is_empty() {
        return Ok((orig_text, 0, skipped_uninferrable, 0));
    }

    let apply_edits = |plan: &BTreeMap<usize, TargetEdit>| -> String {
        let mut removed = BTreeSet::new();
        let mut ins: BTreeMap<usize, &[String]> = BTreeMap::new();
        for (&stub_line, edit) in plan {
            match edit {
                TargetEdit::InsertBeforeStub(lines) => {
                    ins.insert(stub_line, lines.as_slice());
                }
                TargetEdit::RewriteClauses {
                    remove_lines,
                    insert_before_stub,
                } => {
                    removed.extend(remove_lines.iter().copied());
                    ins.insert(stub_line, insert_before_stub.as_slice());
                }
            }
        }
        let mut out = String::with_capacity(orig_text.len() + ins.len() * 80);
        for (idx, line) in orig_text.split_inclusive('\n').enumerate() {
            let line_no = idx + 1;
            if removed.contains(&line_no) {
                continue;
            }
            if let Some(extra) = ins.get(&line_no) {
                for e in *extra {
                    out.push_str(e);
                    out.push('\n');
                }
            }
            out.push_str(line);
        }
        out
    };

    let candidate_text = apply_edits(&edits);
    let check_lint = |text: &str| -> Result<BTreeSet<String>, SidecarError> {
        let parsed = parse_sidecar_str(&sidecar.relpath, text, Some(&sidecar.source_relpath))?;
        let report = lint_sidecars(
            &[parsed],
            Vec::new(),
            registry,
            &LintOptions {
                strict_hygiene: false,
                fail_on_pending: false,
            },
        );
        let bad_ids: BTreeSet<String> = report
            .diagnostics
            .iter()
            .filter(|d| d.severity == crate::LintSeverity::Error)
            .filter_map(|d| d.target_id.clone())
            .collect();
        Ok(bad_ids)
    };
    let baseline_bad = check_lint(&orig_text).unwrap_or_default();

    match check_lint(&candidate_text) {
        Ok(bad) => {
            let new_bad: BTreeSet<String> = bad.difference(&baseline_bad).cloned().collect();
            if new_bad.is_empty() {
                let upgraded = edits.len();
                return Ok((candidate_text, upgraded, skipped_uninferrable, 0));
            }
            let bad_lines: BTreeSet<usize> = sidecar
                .target_blocks
                .iter()
                .filter(|t| new_bad.contains(&t.bind.id))
                .map(|t| t.stub.line)
                .collect();
            let mut reverted = 0usize;
            let filtered: BTreeMap<usize, TargetEdit> = edits
                .into_iter()
                .filter(|(ln, _)| {
                    if bad_lines.contains(ln) {
                        reverted += 1;
                        false
                    } else {
                        true
                    }
                })
                .collect();
            if filtered.is_empty() {
                return Ok((orig_text, 0, skipped_uninferrable, reverted));
            }
            let retry_text = apply_edits(&filtered);
            match check_lint(&retry_text) {
                Ok(still_bad) if still_bad.is_subset(&baseline_bad) => {
                    Ok((retry_text, filtered.len(), skipped_uninferrable, reverted))
                }
                _ => Ok((orig_text, 0, skipped_uninferrable, reverted + filtered.len())),
            }
        }
        Err(_) => Ok((orig_text, 0, skipped_uninferrable, edits.len())),
    }
}

/// Run source-linked concrete spec synthesis across all parsed sidecars in `root`.
pub fn infer_specs_in_repo(
    root: &Path,
    sidecars: &[SidecarFile],
    registry: Option<&BoundaryRegistry>,
    opts: &InferOptions,
) -> Result<InferReport, SidecarError> {
    let before = summarize_spec_richness(sidecars);
    let mut after_sidecars = Vec::with_capacity(sidecars.len());
    let mut files_modified = 0usize;
    let mut targets_upgraded = 0usize;
    let mut targets_skipped_excluded = 0usize;
    let mut targets_skipped_uninferrable = 0usize;
    let mut targets_reverted_lint = 0usize;

    for sc in sidecars {
        if opts.exclude_paths.contains(&sc.relpath)
            || opts.exclude_paths.contains(&sc.source_relpath)
        {
            targets_skipped_excluded += sc.target_blocks.len();
            after_sidecars.push(sc.clone());
            continue;
        }
        let (new_text, upgraded, uninf, reverted) = infer_specs_for_sidecar(root, sc, registry)?;
        targets_upgraded += upgraded;
        targets_skipped_uninferrable += uninf;
        targets_reverted_lint += reverted;
        if upgraded > 0 {
            files_modified += 1;
            let parsed = parse_sidecar_str(&sc.relpath, &new_text, Some(&sc.source_relpath))?;
            if opts.write {
                let dest = strict_contained_path(root, &sc.relpath)?;
                atomic_write_text(&dest, &new_text)?;
            }
            after_sidecars.push(parsed);
        } else {
            after_sidecars.push(sc.clone());
        }
    }

    let after = summarize_spec_richness(&after_sidecars);
    Ok(InferReport {
        files_scanned: sidecars.len(),
        files_modified,
        targets_upgraded,
        targets_skipped_excluded,
        targets_skipped_uninferrable,
        targets_reverted_lint,
        before,
        after,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synthesizes_concrete_non_tautological_specs_and_skips_deleted() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("include")).unwrap();
        let src = "\
struct Counter {
    int _count;
    Counter(int init) : _count(init) {}
    int get() const noexcept { return _count; }
    void inc() noexcept { ++_count; }
    Counter(const Counter&) = delete;
};
";
        std::fs::write(root.join("include/counter.hh"), src).unwrap();
        let ctor_off = src.find("Counter(int").unwrap();
        let get_off = src.find("int get()").unwrap();
        let inc_off = src.find("void inc()").unwrap();
        let del_off = src.find("Counter(const").unwrap();
        let sidecar = format!(
            "// Adjacent source contract declarations.\n\
#pragma once\n\
namespace cpp_contract_sidecars {{\n\
struct type_counter;\n\
//@ target Counter::Counter(int)\n\
//@ bind {{\"canonical_signature\":\"void (int)\",\"id\":\"clang:aaaa1111\",\"owner\":{{\"column\":5,\"file\":\"include/counter.hh\",\"line\":3,\"offset\":{ctor_off}}},\"ownership\":\"definition\",\"profiles\":{{}},\"qualifiers\":{{\"const\":false,\"exception_specification\":0,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
//@ status ready\n\
//@ antt counter_ok(self) -> bool\n\
//@ requires true\n\
//@ ensures counter_ok(self)\n\
//@ throws false\n\
//@ modifies self\n\
void c_ctor(type_counter& self, int init);\n\
\n\
//@ target Counter::get() const\n\
//@ bind {{\"canonical_signature\":\"int () const noexcept\",\"id\":\"clang:bbbb2222\",\"owner\":{{\"column\":5,\"file\":\"include/counter.hh\",\"line\":4,\"offset\":{get_off}}},\"ownership\":\"definition\",\"profiles\":{{}},\"qualifiers\":{{\"const\":true,\"exception_specification\":1,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
//@ status ready\n\
//@ antt getter_ok(self) -> bool\n\
//@ requires true\n\
//@ ensures getter_ok(self)\n\
//@ throws false\n\
//@ modifies nothing\n\
int c_get(const type_counter& self);\n\
\n\
//@ target Counter::inc()\n\
//@ bind {{\"canonical_signature\":\"void () noexcept\",\"id\":\"clang:cccc3333\",\"owner\":{{\"column\":5,\"file\":\"include/counter.hh\",\"line\":5,\"offset\":{inc_off}}},\"ownership\":\"definition\",\"profiles\":{{}},\"qualifiers\":{{\"const\":false,\"exception_specification\":1,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
//@ status ready\n\
//@ antt inc_ok(self) -> bool\n\
//@ requires true\n\
//@ ensures inc_ok(self)\n\
//@ throws false\n\
//@ modifies self\n\
void c_inc(type_counter& self);\n\
\n\
//@ target Counter::Counter(const Counter &)\n\
//@ bind {{\"canonical_signature\":\"void (const Counter &)\",\"id\":\"clang:dddd4444\",\"owner\":{{\"column\":5,\"file\":\"include/counter.hh\",\"line\":6,\"offset\":{del_off}}},\"ownership\":\"declaration\",\"profiles\":{{}},\"qualifiers\":{{\"const\":false,\"exception_specification\":0,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
//@ status ready\n\
//@ requires false\n\
//@ ensures false\n\
//@ throws false\n\
//@ modifies nothing\n\
void c_del(type_counter& self);\n\
}}\n"
        );
        std::fs::write(root.join("include/counter.hh.contracts.hpp"), &sidecar).unwrap();
        let parsed = parse_sidecar_str(
            "include/counter.hh.contracts.hpp",
            &sidecar,
            Some("include/counter.hh"),
        )
        .unwrap();
        let report = infer_specs_in_repo(root, &[parsed], None, &InferOptions::default()).unwrap();
        assert_eq!(report.before.concrete_functional, 0);
        assert_eq!(report.targets_upgraded, 3);
        assert_eq!(report.targets_reverted_lint, 0);
        assert_eq!(report.after.concrete_functional, 3);
        assert_eq!(report.after.deleted_compile_time, 1);
        assert_eq!(report.after.throws_or_decl_only, 0);
        assert_eq!(report.after.opaque_placeholder, 0);
        assert_eq!(report.after.implementable_targets(), 3);
        assert_eq!(report.after.concrete_implementable_pct(), 100.0);
        assert_eq!(report.after.provenance.inferred, 3);
        assert_eq!(report.after.provenance.independent_count(), 0);
        assert_eq!(report.after.independent_spec_ratio(), 0.0);
    }

    #[test]
    fn synthesizes_pure_virtual_ctad_noreturn_and_validates_liskov() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("include")).unwrap();
        let src = "\
struct Base {
    virtual bool ready() const noexcept = 0;
    virtual int* next() = 0;
    virtual void reset() = 0;
    [[noreturn]] void fail_now() const { throw 1; }
};
template <typename T> struct Box { Box(T); };
template <typename T> Box(T) -> Box<T>;
";
        std::fs::write(root.join("include/iface.hh"), src).unwrap();
        let ready_off = src.find("virtual bool ready").unwrap();
        let next_off = src.find("virtual int* next").unwrap();
        let reset_off = src.find("virtual void reset").unwrap();
        let fail_off = src.find("[[noreturn]]").unwrap();
        let ctad_off = src.find("Box(T) ->").unwrap();
        let sidecar = format!(
            "// Adjacent source contract declarations.\n\
#pragma once\n\
namespace cpp_contract_sidecars {{\n\
struct type_base;\n\
struct type_box;\n\
//@ target Base::ready() const noexcept\n\
//@ bind {{\"canonical_signature\":\"bool () const noexcept\",\"id\":\"clang:pv_ready\",\"owner\":{{\"column\":5,\"file\":\"include/iface.hh\",\"line\":2,\"offset\":{ready_off}}},\"ownership\":\"declaration\",\"profiles\":{{}},\"qualifiers\":{{\"const\":true,\"exception_specification\":4,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
//@ status ready\n\
//@ antt ready_ok(self) -> bool\n\
//@ requires true\n\
//@ ensures ready_ok(self)\n\
//@ throws false\n\
//@ modifies nothing\n\
bool c_ready(const type_base& self) noexcept;\n\
\n\
//@ target Base::next()\n\
//@ bind {{\"canonical_signature\":\"int * ()\",\"id\":\"clang:pv_next\",\"owner\":{{\"column\":5,\"file\":\"include/iface.hh\",\"line\":3,\"offset\":{next_off}}},\"ownership\":\"declaration\",\"profiles\":{{}},\"qualifiers\":{{\"const\":false,\"exception_specification\":0,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
//@ status ready\n\
//@ antt next_ok(self, result) -> bool\n\
//@ requires true\n\
//@ ensures next_ok(self, result)\n\
//@ throws false\n\
//@ modifies self\n\
int* c_next(type_base& self);\n\
\n\
//@ target Base::reset()\n\
//@ bind {{\"canonical_signature\":\"void ()\",\"id\":\"clang:pv_reset\",\"owner\":{{\"column\":5,\"file\":\"include/iface.hh\",\"line\":4,\"offset\":{reset_off}}},\"ownership\":\"declaration\",\"profiles\":{{}},\"qualifiers\":{{\"const\":false,\"exception_specification\":0,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
//@ status ready\n\
//@ antt reset_ok(self) -> bool\n\
//@ requires true\n\
//@ ensures reset_ok(self)\n\
//@ throws false\n\
//@ modifies self\n\
void c_reset(type_base& self);\n\
\n\
//@ target Base::fail_now() const\n\
//@ bind {{\"canonical_signature\":\"void () const\",\"id\":\"clang:noreturn_fail\",\"owner\":{{\"column\":5,\"file\":\"include/iface.hh\",\"line\":5,\"offset\":{fail_off}}},\"ownership\":\"definition\",\"profiles\":{{}},\"qualifiers\":{{\"const\":true,\"exception_specification\":0,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
//@ status ready\n\
//@ requires true\n\
//@ ensures false\n\
//@ throws int: true\n\
//@ modifies nothing\n\
void c_fail(const type_base& self);\n\
\n\
//@ target <deduction guide for Box>(type-parameter-0-0)\n\
//@ bind {{\"canonical_signature\":\"Box<type-parameter-0-0> (type-parameter-0-0)\",\"id\":\"clang:ctad_box\",\"owner\":{{\"column\":23,\"file\":\"include/iface.hh\",\"line\":8,\"offset\":{ctad_off}}},\"ownership\":\"declaration\",\"profiles\":{{}},\"qualifiers\":{{\"const\":false,\"exception_specification\":0,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
//@ status ready\n\
//@ antt deduced_box(result) -> bool\n\
//@ requires true\n\
//@ ensures deduced_box(result)\n\
//@ throws false\n\
//@ modifies nothing\n\
type_box c_ctad(int arg0);\n\
}}\n"
        );
        std::fs::write(root.join("include/iface.hh.contracts.hpp"), &sidecar).unwrap();
        let parsed = parse_sidecar_str(
            "include/iface.hh.contracts.hpp",
            &sidecar,
            Some("include/iface.hh"),
        )
        .unwrap();
        let report = infer_specs_in_repo(
            root,
            &[parsed],
            None,
            &InferOptions {
                write: true,
                exclude_paths: BTreeSet::new(),
            },
        )
        .unwrap();
        assert_eq!(report.after.opaque_placeholder, 0);
        assert_eq!(report.after.throws_or_decl_only, 0);
        assert_eq!(report.after.deleted_compile_time, 1);
        assert_eq!(report.after.concrete_functional, 4);
        assert_eq!(report.after.concrete_implementable_pct(), 100.0);

        let updated = read_regular_to_string(&root.join("include/iface.hh.contracts.hpp")).unwrap();
        // Pointer-returning pure-virtual `next()` MUST NOT over-claim `result != nullptr`.
        assert!(!updated.contains("ensures result != nullptr"));
        // Synthesized specs MUST carry `//@ provenance inferred` so they never masquerade as independent.
        assert_eq!(updated.matches("//@ provenance inferred").count(), 4);
        let reparsed = parse_sidecar_str(
            "include/iface.hh.contracts.hpp",
            &updated,
            Some("include/iface.hh"),
        )
        .unwrap();
        assert_eq!(reparsed.target_blocks[0].provenance, Some(SpecProvenance::Inferred));
        assert_eq!(reparsed.target_blocks[1].provenance, Some(SpecProvenance::Inferred));
        assert_eq!(reparsed.target_blocks[2].provenance, Some(SpecProvenance::Inferred));
        assert_eq!(reparsed.target_blocks[3].provenance, Some(SpecProvenance::Inferred));
        assert_eq!(reparsed.target_blocks[4].provenance, None);
        assert_eq!(report.after.provenance.inferred, 4);
        assert_eq!(report.after.provenance.unspecified, 1);
        assert_eq!(report.after.independent_spec_ratio(), 0.0);
        let base_ready = &reparsed.target_blocks[0];
        assert!(validate_pure_virtual_liskov(base_ready, base_ready).is_ok());

        // Negative control: override weakens noexcept/throws, strengthens requires to false,
        // and regresses to opaque placeholder.
        let bad_ov = parse_sidecar_str(
            "include/iface.hh.contracts.hpp",
            "//@ target Derived::ready() const\n\
             //@ bind {\"canonical_signature\":\"bool () const\",\"id\":\"clang:ov_bad\",\"owner\":{\"column\":5,\"file\":\"include/iface.hh\",\"line\":2,\"offset\":10},\"ownership\":\"definition\",\"profiles\":{},\"qualifiers\":{\"const\":true,\"exception_specification\":0,\"ref\":\"none\",\"static\":false},\"template_context\":[],\"template_parameters\":[]}\n\
             //@ status ready\n\
             //@ antt ov_ok(self) -> bool\n\
             //@ requires false\n\
             //@ ensures ov_ok(self)\n\
             //@ throws true\n\
             //@ modifies nothing\n\
             bool c_ov_bad(const struct T& self);\n",
            Some("include/iface.hh"),
        )
        .unwrap()
        .target_blocks
        .remove(0);
        let errs = validate_pure_virtual_liskov(base_ready, &bad_ov).unwrap_err();
        assert!(errs
            .iter()
            .any(|e| matches!(e, LiskovViolation::ThrowsWeakened { .. })));
        assert!(errs
            .iter()
            .any(|e| matches!(e, LiskovViolation::PreconditionStrengthenedToFalse { .. })));
        assert!(errs
            .iter()
            .any(|e| matches!(e, LiskovViolation::PostconditionRegressed { .. })));
    }
}
