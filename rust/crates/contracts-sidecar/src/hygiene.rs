//! Full C++ sidecar contract soundness and anti-boilerplate linter (`contracts lint`).
//!
//! Enforces:
//! - Zero-boilerplate denylist (placeholder/mechanical predicate names and trivial
//!   `ensures true` on non-CTAD ready targets).
//! - Constructor `//@ requires` must not reference uninitialized `self`.
//! - Destructors and explicit unconditional `noexcept` stubs must declare `//@ throws false`.
//! - `//@ pure` must not combine with `//@ throws true` or non-`nothing` `//@ modifies`.
//! - `const` member stubs must not declare `//@ modifies self`.
//! - Non-const pointer-reference (`*&`) and move-constructor `&&` parameters must not
//!   declare `//@ modifies nothing`.
//! - `//@ antt` / `//@ model` predicate calls in `@requires`/`@ensures`/`@throws`/`@invariant`
//!   must reference declared predicates with exact arity; `result` must never appear in
//!   `//@ requires` or in `void`-returning targets.
//! - Integration with `contracts-boundaries`: boundary-crossing targets cannot claim
//!   unconditional `proved` and are audited against cataloged boundary assumptions.
//! - Structured `LintDiagnostic` convertible to human `file:line`, JSON, Markdown, and
//!   SARIF v2.1.0.

use contracts_boundaries::{BoundaryMatcher, BoundaryRegistry};
use contracts_schema::{to_pretty_canonical_json_string, AnnotationStatus, ProofStatus};
use rayon::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::sync::OnceLock;

use crate::error::SidecarError;
use crate::parser::{
    find_param_list_parens, parse_progress_clause_text, parse_resource_bound_clause_text,
    parse_untrusted_clause_text, ClauseKind, SidecarFile, TargetBlock, TypeBlock,
};

/// Diagnostic severity level (aligned with SARIF v2.1.0 `level`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LintSeverity {
    Error,
    Warning,
    Note,
}

impl LintSeverity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
            Self::Note => "note",
        }
    }
}

/// Structured lint diagnostic emitted by `contracts-sidecar::hygiene`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LintDiagnostic {
    pub severity: LintSeverity,
    pub rule_id: String,
    pub file: String,
    pub line: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_selector: Option<String>,
    pub message: String,
}

/// Options controlling `contracts lint` strictness and boundary checks.
#[derive(Debug, Clone, Default)]
pub struct LintOptions {
    /// Enable extended boilerplate suffix denylist, boundary predicate enforcement,
    /// and promote warnings to errors.
    pub strict_hygiene: bool,
    /// Fail on any target with `//@ status pending`.
    pub fail_on_pending: bool,
}

/// Aggregate lint report across one or more sidecar files.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LintReport {
    pub schema_version: u32,
    pub kind: String,
    pub status: String,
    pub strict_hygiene: bool,
    pub fail_on_pending: bool,
    pub files_checked: usize,
    pub targets_checked: usize,
    pub ready_targets: usize,
    pub pending_targets: usize,
    /// Always `ProofStatus::Unproved` — linting never discharges proofs.
    pub proof_status: ProofStatus,
    pub error_count: usize,
    pub warning_count: usize,
    pub note_count: usize,
    pub diagnostics: Vec<LintDiagnostic>,
}

impl LintReport {
    pub fn passed(&self) -> bool {
        self.error_count == 0
    }
}

/// Always-banned boilerplate predicate substrings/suffixes.
pub const CORE_BOILERPLATE_DENYLIST: &[&str] = &[
    "postcondition_holds",
    "state_well_formed",
    "result_well_formed",
    "_updated(",
    "_observed(",
    "_future_scheduled(",
    "_ctor_established(",
    "_effect(",
    "_dtor_reclaimed(",
    "_continuation_step(",
    "_sink_step(",
];

/// Extended mechanical boilerplate suffixes enforced under `--strict-hygiene`.
pub const STRICT_BOILERPLATE_DENYLIST: &[&str] = &[
    "_post(",
    "_returns(",
    "_completed(",
    "_holds(",
    "_value(",
    "_initialized_contract(",
    "_destroyed_resources_released(",
    "_produced(",
    "_effected(",
    "_applied(",
    "_handle_ref(",
    "_quantity(",
    "_snapshot(",
];

/// Clang unconditional `ExceptionSpecificationType` values:
/// `EST_DynamicNone = 1`, `EST_BasicNoexcept = 4`, `EST_NoexceptTrue = 7`.
/// Dependent (`5`), unevaluated (`6`), and uninstantiated (`9`) are NEVER treated as unconditional noexcept!
const UNCONDITIONAL_NOEXCEPT_SPECS: &[i64] = &[1, 4, 7];

const BUILTIN_CONTRACT_FUNCS: &[&str] = &[
    "old",
    "owns",
    "borrowed",
    "sizeof",
    "alignof",
    "bounded_by_mask",
    "acquire_load",
    "release_store",
    "emits_value",
    "calls_at_most_once",
    "calls_at_least_once",
    "no_access_after",
];

const CALLABLE_PARAM_HINTS: &[&str] = &[
    "function",
    "noncopyable_function",
    "callback",
    "dn_callback",
    "func",
    "fn",
    "handler",
    "adjuster",
    "visitor",
    "pred",
    "action",
    "op",
    "log_writer",
    "subscription",
];

fn smart_ptr_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\b(?:std::)?(?:unique_ptr|shared_ptr|lw_shared_ptr|foreign_ptr)<[^<>]*>")
            .expect("valid smart ptr regex")
    })
}

fn callback_217_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\bcallback_contract_217(?:_[A-Za-z0-9_]+)?\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)")
            .expect("valid callback_217 regex")
    })
}

fn model_decl_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^([A-Za-z_][A-Za-z0-9_]*)\(([^()]*)\)\s*->\s*(bool|integer)\s*=").expect("valid model regex")
    })
}

fn throws_typed_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^\s*([A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*(?:\s+[A-Za-z_][A-Za-z0-9_]*)*)\s*:(.*)$")
            .expect("valid throws regex")
    })
}

/// Extract the owner class prefix and final method/function name from `qualified_name`,
/// handling nested templates, `operator()`, and lambdas accurately.
pub fn split_owner_and_fn(qualified_name: &str) -> (String, String) {
    let trimmed = qualified_name.trim();
    // Split on top-level `::` (outside `<...>` and `(...)`)
    let bytes = trimmed.as_bytes();
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut last_sep: Option<usize> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => angle += 1,
            b'>' => angle = angle.saturating_sub(1),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b':' if angle == 0 && paren == 0 && i + 1 < bytes.len() && bytes[i + 1] == b':' => {
                last_sep = Some(i);
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }
    match last_sep {
        Some(pos) => (
            trimmed[..pos].trim().to_string(),
            trimmed[pos + 2..].trim().to_string(),
        ),
        None => (String::new(), trimmed.to_string()),
    }
}

fn strip_template_suffix(name: &str) -> &str {
    name.split('<').next().unwrap_or(name).trim()
}

pub(crate) fn classify_ctor_dtor(qualified_name: &str) -> (bool, bool, String) {
    let (owner_prefix, fn_name) = split_owner_and_fn(qualified_name);
    if fn_name.starts_with('~') {
        return (false, true, owner_prefix);
    }
    if owner_prefix.is_empty() || owner_prefix.contains("(lambda at ") {
        return (false, false, owner_prefix);
    }
    let (_, owner_short) = split_owner_and_fn(&owner_prefix);
    let is_ctor = !owner_short.is_empty()
        && strip_template_suffix(&fn_name) == strip_template_suffix(&owner_short);
    (is_ctor, false, owner_prefix)
}

/// Return `true` iff `expr` contains a bare identifier `target_ident` (not inside
/// quotes, and not preceded by `.`, `->`, or `::`).
fn contains_bare_identifier(expr: &str, target_ident: &str) -> bool {
    let bytes = expr.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    while i < n {
        let c = bytes[i];
        if c == b'"' || c == b'\'' {
            let q = c;
            i += 1;
            while i < n && bytes[i] != q {
                if bytes[i] == b'\\' {
                    i += 1;
                }
                i += 1;
            }
            i = (i + 1).min(n);
            continue;
        }
        if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if &expr[start..i] == target_ident {
                // Check previous non-whitespace char: reject `.ident`, `->ident`, `::ident`.
                let prev = expr[..start].trim_end();
                let is_member_or_qualified =
                    prev.ends_with('.') || prev.ends_with("->") || prev.ends_with("::");
                if !is_member_or_qualified {
                    return true;
                }
            }
            continue;
        }
        i += 1;
    }
    false
}

/// Extract all bare function/predicate calls `(name, arity)` from a contract expression,
/// skipping string/char literals, method calls (`obj.m()` / `obj->m()`), qualified
/// calls (`ns::f()`), and built-in contract operators (`old`, `owns`, `borrowed`, etc.).
fn extract_bare_calls(expr: &str) -> Vec<(&str, usize)> {
    let bytes = expr.as_bytes();
    let n = bytes.len();
    let mut calls: Vec<(&str, usize)> = Vec::new();
    // Record calls in opening order. Only the innermost bare call at this
    // depth counts arguments, even inside qualified calls or grouping parens.
    let mut active: Vec<(usize, usize)> = Vec::new();
    let mut depth = 0usize;
    let mut i = 0usize;
    while i < n {
        let c = bytes[i];
        if c == b')' {
            if active.last().is_some_and(|&(d, _)| d == depth) {
                active.pop();
            }
            depth = depth.saturating_sub(1);
            i += 1;
            continue;
        }
        if let Some(&(d, index)) = active.last() {
            if d == depth && !c.is_ascii_whitespace() {
                let arity = &mut calls[index].1;
                *arity = (*arity).max(1) + usize::from(c == b',');
            }
        }
        if c == b'(' {
            depth += 1;
        }
        if c == b'"' || c == b'\'' {
            let q = c;
            i += 1;
            while i < n && bytes[i] != q {
                if bytes[i] == b'\\' {
                    i += 1;
                }
                i += 1;
            }
            i = (i + 1).min(n);
            continue;
        }
        if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &expr[start..i];
            let mut j = i;
            while j < n && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < n && bytes[j] == b'(' {
                let prev = expr[..start].trim_end();
                let is_qualified =
                    prev.ends_with('.') || prev.ends_with("->") || prev.ends_with("::");
                depth += 1;
                if !is_qualified && !BUILTIN_CONTRACT_FUNCS.contains(&ident) {
                    active.push((depth, calls.len()));
                    calls.push((ident, 0));
                }
                i = j + 1;
            }
            continue;
        }
        i += 1;
    }
    calls
}

fn extract_signature_params(sig: &str) -> &str {
    match find_param_list_parens(sig) {
        Some((open, close)) if open < close => &sig[open + 1..close],
        _ => "",
    }
}

/// Repeatedly strip whitespace and a single outer pair of matching balanced parentheses.
fn strip_outer_balanced_parens(mut expr: &str) -> &str {
    loop {
        expr = expr.trim();
        let bytes = expr.as_bytes();
        if bytes.len() >= 2 && bytes[0] == b'(' && bytes[bytes.len() - 1] == b')' {
            let mut depth = 0usize;
            let mut wraps_entire = true;
            for (idx, &b) in bytes.iter().enumerate() {
                match b {
                    b'(' => depth += 1,
                    b')' => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 && idx + 1 < bytes.len() {
                            wraps_entire = false;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if wraps_entire && depth == 0 {
                expr = &expr[1..bytes.len() - 1];
                continue;
            }
        }
        return expr;
    }
}

/// Split a comma-separated `//@ modifies` clause at top-level commas (outside `(...)` and `[...]`).
fn split_modifies_targets(expr: &str) -> Vec<&str> {
    let mut targets = Vec::new();
    let bytes = expr.as_bytes();
    let mut start = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    for (idx, &b) in bytes.iter().enumerate() {
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b',' if paren == 0 && bracket == 0 => {
                let piece = expr[start..idx].trim();
                if !piece.is_empty() {
                    targets.push(piece);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = expr[start..].trim();
    if !tail.is_empty() {
        targets.push(tail);
    }
    targets
}

/// Return `true` iff any target inside a `//@ modifies` clause mutates `self`
/// (e.g. `self`, `self._x`, `self->x`, `other, self`, `*self`, `(*self).x`).
fn modifies_clause_targets_self(expr: &str) -> bool {
    for raw_target in split_modifies_targets(expr) {
        let mut s = raw_target;
        loop {
            let trimmed = strip_outer_balanced_parens(s);
            let stripped = trimmed
                .trim_start_matches(|c: char| c == '*' || c == '&' || c.is_whitespace());
            if stripped == s {
                s = stripped;
                break;
            }
            s = stripped;
        }
        if s == "self"
            || s.starts_with("self.")
            || s.starts_with("self->")
            || s.starts_with("self[")
            || s.starts_with("(*self).")
            || s.starts_with("(*self)->")
            || s.starts_with("(*self)[")
        {
            return true;
        }
    }
    false
}

fn signature_has_callable_param(sig: &str) -> bool {
    let cleaned = smart_ptr_re().replace_all(sig, "SMART_PTR");
    let lower = cleaned.to_ascii_lowercase();
    if CALLABLE_PARAM_HINTS.iter().any(|h| lower.contains(h)) {
        return true;
    }
    if cleaned.contains("type-parameter-") || cleaned.contains("(*)") {
        return true;
    }
    false
}

fn collect_type_predicates(tb: &TypeBlock, out: &mut HashMap<String, usize>) {
    for decl in &tb.antt_decls {
        out.insert(decl.name.clone(), decl.params.len());
    }
    for clause in &tb.clauses {
        if clause.kind == ClauseKind::Model {
            if let Some(caps) = model_decl_re().captures(clause.text.trim()) {
                let name = caps[1].to_string();
                let arity = caps[2]
                    .split(',')
                    .filter(|p| !p.trim().is_empty())
                    .count();
                out.insert(name, arity);
            }
        }
    }
}

fn check_boilerplate(
    text: &str,
    strict_hygiene: bool,
) -> Option<(&'static str, LintSeverity)> {
    for bad in CORE_BOILERPLATE_DENYLIST {
        if text.contains(bad) {
            return Some((bad, LintSeverity::Error));
        }
    }
    if strict_hygiene {
        for bad in STRICT_BOILERPLATE_DENYLIST {
            if text.contains(bad) {
                return Some((bad, LintSeverity::Error));
            }
        }
    }
    None
}

fn strip_throws_prefix(raw: &str) -> &str {
    let trimmed = raw.trim();
    if trimmed == "true" || trimmed == "false" {
        return trimmed;
    }
    // Check `ExceptionType: predicate` (making sure `:` is not part of `::`)
    if let Some(caps) = throws_typed_re().captures(trimmed) {
        let rest = caps.get(2).map(|m| m.as_str()).unwrap_or("");
        if !rest.starts_with(':') {
            return rest.trim();
        }
    }
    trimmed
}

fn has_boundary_marker(sidecar: &SidecarFile, tgt: &TargetBlock, boundary_id: &str) -> bool {
    // Check target clauses, @antt declarations, and file-level @type declarations for
    // explicit #216/#217/#218/#219 or boundary-category predicate tokens.
    let category = boundary_id.split('/').next().unwrap_or("");
    let slug = boundary_id.split('/').nth(1).unwrap_or("");
    let slug_tokens: Vec<&str> = slug
        .split('-')
        .filter(|tok| tok.len() >= 4)
        .collect();

    let matches_text = |text: &str| -> bool {
        let lower = text.to_ascii_lowercase();
        if lower.contains("_216")
            || lower.contains("_217")
            || lower.contains("_218")
            || lower.contains("_219")
            || lower.contains("boundary")
            || lower.contains("ffi")
            || lower.contains("syscall")
            || lower.contains("oom_")
            || lower.contains("progress")
            || lower.contains("callback_contract")
        {
            return true;
        }
        if !category.is_empty() && lower.contains(category) {
            return true;
        }
        slug_tokens.iter().any(|tok| lower.contains(tok))
    };

    if tgt.antt_decls.iter().any(|a| matches_text(&a.raw)) {
        return true;
    }
    if tgt.clauses.iter().any(|c| matches_text(&c.text)) {
        return true;
    }
    for tb in &sidecar.type_blocks {
        if tb.antt_decls.iter().any(|a| matches_text(&a.raw))
            || tb.clauses.iter().any(|c| matches_text(&c.text))
        {
            return true;
        }
    }
    false
}

/// Lint a single parsed `SidecarFile` with optional cross-file type-level `@antt`
/// predicate map and optional `BoundaryRegistry`.
pub fn lint_sidecar(
    sidecar: &SidecarFile,
    repo_type_predicates: &HashMap<String, HashMap<String, usize>>,
    boundary_registry: Option<&BoundaryRegistry>,
    opts: &LintOptions,
) -> Vec<LintDiagnostic> {
    let matcher = prepare_matcher(std::slice::from_ref(sidecar), boundary_registry);
    lint_sidecar_with_matcher(sidecar, repo_type_predicates, matcher.as_ref(), opts)
}

fn prepare_matcher<'a>(
    sidecars: &[SidecarFile],
    registry: Option<&'a BoundaryRegistry>,
) -> Option<BoundaryMatcher<'a>> {
    registry
        .filter(|_| {
            sidecars
                .iter()
                .flat_map(|sc| &sc.target_blocks)
                .any(|tgt| tgt.status == AnnotationStatus::Ready)
        })
        .map(BoundaryMatcher::new)
}

fn lint_sidecar_with_matcher(
    sidecar: &SidecarFile,
    repo_type_predicates: &HashMap<String, HashMap<String, usize>>,
    matcher: Option<&BoundaryMatcher<'_>>,
    opts: &LintOptions,
) -> Vec<LintDiagnostic> {
    let mut diags = Vec::new();
    let file = &sidecar.relpath;

    // File-wide @type @antt/@model declarations
    let mut file_type_preds: HashMap<String, usize> = HashMap::new();
    for tb in &sidecar.type_blocks {
        collect_type_predicates(tb, &mut file_type_preds);

        // Audit @type blocks for boilerplate & predicate arity in @invariant
        for decl in &tb.antt_decls {
            if let Some((bad, sev)) = check_boilerplate(&decl.raw, opts.strict_hygiene) {
                diags.push(LintDiagnostic {
                    severity: sev,
                    rule_id: "hygiene/boilerplate-predicate".to_string(),
                    file: file.clone(),
                    line: decl.line,
                    target_id: Some(tb.type_payload.id.clone()),
                    target_selector: Some(tb.type_payload.cpp.clone()),
                    message: format!(
                        "banned boilerplate marker `{bad}` in //@ antt `{}`",
                        decl.raw
                    ),
                });
            }
        }
        for clause in &tb.clauses {
            if let Some((bad, sev)) = check_boilerplate(&clause.text, opts.strict_hygiene) {
                diags.push(LintDiagnostic {
                    severity: sev,
                    rule_id: "hygiene/boilerplate-predicate".to_string(),
                    file: file.clone(),
                    line: clause.line,
                    target_id: Some(tb.type_payload.id.clone()),
                    target_selector: Some(tb.type_payload.cpp.clone()),
                    message: format!(
                        "banned boilerplate marker `{bad}` in //@ {} `{}`",
                        clause.kind.directive_name(),
                        clause.text
                    ),
                });
            }
            if clause.kind == ClauseKind::Invariant {
                for (name, arity) in extract_bare_calls(&clause.text) {
                    match file_type_preds.get(name) {
                        None => diags.push(LintDiagnostic {
                            severity: LintSeverity::Error,
                            rule_id: "hygiene/undefined-predicate".to_string(),
                            file: file.clone(),
                            line: clause.line,
                            target_id: Some(tb.type_payload.id.clone()),
                            target_selector: Some(tb.type_payload.cpp.clone()),
                            message: format!(
                                "undefined predicate `{name}/{arity}` called in //@ invariant `{}`",
                                clause.text
                            ),
                        }),
                        Some(&expected) if expected != arity => diags.push(LintDiagnostic {
                            severity: LintSeverity::Error,
                            rule_id: "hygiene/antt-arity-mismatch".to_string(),
                            file: file.clone(),
                            line: clause.line,
                            target_id: Some(tb.type_payload.id.clone()),
                            target_selector: Some(tb.type_payload.cpp.clone()),
                            message: format!(
                                "predicate `{name}` declared with arity {expected} but called with {arity} argument(s) in //@ invariant `{}`",
                                clause.text
                            ),
                        }),
                        _ => {}
                    }
                }
            }
        }
    }

    // Build symbolic alias lookup map for resolving stub parameter types
    let alias_map: HashMap<&str, &str> = sidecar
        .preamble
        .aliases
        .iter()
        .map(|a| (a.alias.as_str(), a.cpp_type.as_str()))
        .collect();

    for tgt in &sidecar.target_blocks {
        let tid = Some(tgt.bind.id.clone());
        let sel = Some(tgt.selector.clone());

        if opts.fail_on_pending && tgt.status == AnnotationStatus::Pending {
            diags.push(LintDiagnostic {
                severity: LintSeverity::Error,
                rule_id: "readiness/pending-target".to_string(),
                file: file.clone(),
                line: tgt.status_line,
                target_id: tid.clone(),
                target_selector: sel.clone(),
                message: format!(
                    "target `{}` has //@ status pending (fail-on-pending enabled)",
                    tgt.selector
                ),
            });
        }

        let requires = tgt.requires();
        let ensures = tgt.ensures();
        let throws = tgt.throws();
        let modifies = tgt.modifies();

        // 1. Ready contracts must explicitly state requires, ensures, throws, modifies.
        if tgt.status == AnnotationStatus::Ready {
            for (kind_name, is_empty) in [
                ("requires", requires.is_empty()),
                ("ensures", ensures.is_empty()),
                ("throws", throws.is_empty()),
                ("modifies", modifies.is_empty()),
            ] {
                if is_empty {
                    diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/ready-missing-clauses".to_string(),
                        file: file.clone(),
                        line: tgt.status_line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "ready target `{}` is missing required //@ {kind_name} clause",
                            tgt.selector
                        ),
                    });
                }
            }
        }

        // 2. Boilerplate denylist across @antt, @model, @requires, @ensures, @throws, @invariant.
        for decl in &tgt.antt_decls {
            if let Some((bad, sev)) = check_boilerplate(&decl.raw, opts.strict_hygiene) {
                diags.push(LintDiagnostic {
                    severity: sev,
                    rule_id: "hygiene/boilerplate-predicate".to_string(),
                    file: file.clone(),
                    line: decl.line,
                    target_id: tid.clone(),
                    target_selector: sel.clone(),
                    message: format!(
                        "banned boilerplate marker `{bad}` in //@ antt `{}`",
                        decl.raw
                    ),
                });
            }
        }
        for clause in &tgt.clauses {
            if matches!(
                clause.kind,
                ClauseKind::Model
                    | ClauseKind::Requires
                    | ClauseKind::Ensures
                    | ClauseKind::EnsuresOnThrow
                    | ClauseKind::Throws
                    | ClauseKind::Invariant
            ) {
                if let Some((bad, sev)) = check_boilerplate(&clause.text, opts.strict_hygiene) {
                    diags.push(LintDiagnostic {
                        severity: sev,
                        rule_id: "hygiene/boilerplate-predicate".to_string(),
                        file: file.clone(),
                        line: clause.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "banned boilerplate marker `{bad}` in //@ {} `{}`",
                            clause.kind.directive_name(),
                            clause.text
                        ),
                    });
                }
            }
        }

        // 3. `ensures true` on non-CTAD ready targets (including duplicate `ensures true` and `ensures (true)`).
        let is_ctad = tgt.selector.contains("<deduction guide");
        if tgt.status == AnnotationStatus::Ready
            && !is_ctad
            && !ensures.is_empty()
            && ensures
                .iter()
                .all(|e| strip_outer_balanced_parens(&e.text) == "true")
        {
            diags.push(LintDiagnostic {
                severity: LintSeverity::Error,
                rule_id: "hygiene/trivial-ensures-true".to_string(),
                file: file.clone(),
                line: ensures[0].line,
                target_id: tid.clone(),
                target_selector: sel.clone(),
                message: format!(
                    "non-CTAD ready target `{}` must not use trivial `//@ ensures true`",
                    tgt.selector
                ),
            });
        }

        let (raw_is_ctor, is_dtor, owner_prefix) = classify_ctor_dtor(&tgt.qualified_name);
        // Guard against namespace-named free functions (`namespace foo { int foo(int); }`)
        // or static methods sharing the enclosing type's name.
        let is_ctor = raw_is_ctor
            && !tgt.bind.qualifiers.is_static
            && (tgt.stub.return_type == "void" || tgt.stub.return_type.is_empty());

        // 4. Constructor //@ requires MUST NOT reference uninitialized `self`.
        if is_ctor {
            for req in &requires {
                if contains_bare_identifier(&req.text, "self") {
                    diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/ctor-self-requires".to_string(),
                        file: file.clone(),
                        line: req.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "constructor `{}` //@ requires must not reference uninitialized `self`: `{}`",
                            tgt.selector, req.text
                        ),
                    });
                }
            }
        }

        // 5. Destructors and explicit unconditional noexcept stubs MUST declare //@ throws false.
        let is_unconditional_noexcept = tgt.stub.is_noexcept
            || UNCONDITIONAL_NOEXCEPT_SPECS.contains(&tgt.bind.qualifiers.exception_specification);
        if (is_dtor || is_unconditional_noexcept) && !throws.is_empty() {
            let throws_vals: Vec<&str> = throws.iter().map(|t| t.text.trim()).collect();
            if throws_vals != ["false"] {
                diags.push(LintDiagnostic {
                    severity: LintSeverity::Error,
                    rule_id: "hygiene/dtor-noexcept-throws".to_string(),
                    file: file.clone(),
                    line: throws[0].line,
                    target_id: tid.clone(),
                    target_selector: sel.clone(),
                    message: format!(
                        "destructor or unconditional noexcept target `{}` must declare `//@ throws false`, got {:?}",
                        tgt.selector, throws_vals
                    ),
                });
            }
        }

        // 6. //@ pure MUST NOT combine with //@ throws true or non-`nothing` //@ modifies (or ctor/dtor).
        if tgt.is_pure {
            let pure_line = tgt.pure_line.unwrap_or(tgt.line);
            if is_ctor || is_dtor {
                diags.push(LintDiagnostic {
                    severity: LintSeverity::Error,
                    rule_id: "hygiene/pure-contradiction".to_string(),
                    file: file.clone(),
                    line: pure_line,
                    target_id: tid.clone(),
                    target_selector: sel.clone(),
                    message: format!(
                        "constructor or destructor `{}` cannot be marked `//@ pure`",
                        tgt.selector
                    ),
                });
            }
            for th in &throws {
                if th.text.trim() != "false" {
                    diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/pure-contradiction".to_string(),
                        file: file.clone(),
                        line: th.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "`//@ pure` target `{}` cannot declare `//@ throws {}` (must be `false`)",
                            tgt.selector, th.text
                        ),
                    });
                }
            }
            let modifies_vals: Vec<&str> = modifies.iter().map(|m| m.text.trim()).collect();
            if !modifies_vals.is_empty() && modifies_vals != ["nothing"] {
                diags.push(LintDiagnostic {
                    severity: LintSeverity::Error,
                    rule_id: "hygiene/pure-contradiction".to_string(),
                    file: file.clone(),
                    line: modifies[0].line,
                    target_id: tid.clone(),
                    target_selector: sel.clone(),
                    message: format!(
                        "`//@ pure` target `{}` must declare `//@ modifies nothing`, got {:?}",
                        tgt.selector, modifies_vals
                    ),
                });
            }
        }

        // 7. `const` member stubs MUST NOT declare `//@ modifies self` (or `self.*`, `*self`, `other, self`).
        let stub_self_is_const = tgt
            .stub
            .params
            .first()
            .map(|p| p.name == "self" && p.is_const)
            .unwrap_or(false);
        if tgt.bind.qualifiers.is_const || tgt.stub.is_const_member || stub_self_is_const {
            for m in &modifies {
                let mt = m.text.trim();
                if modifies_clause_targets_self(mt) {
                    diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/const-modifies-self".to_string(),
                        file: file.clone(),
                        line: m.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "`const` member `{}` cannot declare `//@ modifies {}`",
                            tgt.selector, mt
                        ),
                    });
                }
            }
        }

        // 8. Non-const pointer-reference (`*&`) and move-constructor `&&` params MUST NOT declare `//@ modifies nothing`.
        let modifies_is_nothing =
            modifies.len() == 1 && modifies[0].text.trim() == "nothing";
        if modifies_is_nothing {
            let param_section = extract_signature_params(&tgt.bind.canonical_signature);
            let has_ptr_ref_in_sig =
                param_section.contains("*&") || param_section.contains("* &");
            let has_ptr_ref_in_stub = tgt.stub.params.iter().any(|p| {
                let resolved = alias_map
                    .get(p.raw_type.as_str())
                    .copied()
                    .unwrap_or(p.raw_type.as_str());
                resolved.contains("*&") || resolved.contains("* &")
            });
            if has_ptr_ref_in_sig || has_ptr_ref_in_stub {
                diags.push(LintDiagnostic {
                    severity: LintSeverity::Error,
                    rule_id: "hygiene/ptr-ref-modifies-nothing".to_string(),
                    file: file.clone(),
                    line: modifies[0].line,
                    target_id: tid.clone(),
                    target_selector: sel.clone(),
                    message: format!(
                        "target `{}` has a non-const pointer-reference (`*&`) parameter and cannot declare `//@ modifies nothing`",
                        tgt.selector
                    ),
                });
            }

            // Skip unreachable/deleted move constructors (`//@ requires false`)!
            let is_unreachable_deleted = requires.len() == 1
                && strip_outer_balanced_parens(&requires[0].text) == "false";
            if is_ctor && !is_unreachable_deleted {
                let has_rvalue_in_sig = param_section.contains("&&");
                let has_rvalue_in_stub = tgt.stub.params.iter().any(|p| {
                    if p.name == "self" {
                        return false;
                    }
                    let resolved = alias_map
                        .get(p.raw_type.as_str())
                        .copied()
                        .unwrap_or(p.raw_type.as_str());
                    resolved.contains("&&") && !resolved.trim_start().starts_with("const ")
                });
                if has_rvalue_in_sig || has_rvalue_in_stub {
                    diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/move-ctor-modifies-nothing".to_string(),
                        file: file.clone(),
                        line: modifies[0].line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "move constructor `{}` takes an rvalue-reference (`&&`) parameter and cannot declare `//@ modifies nothing`",
                            tgt.selector
                        ),
                    });
                }
            }
        }

        // 9. @antt / @model predicate name & exact arity verification.
        let owner_preds = if owner_prefix.is_empty() {
            None
        } else {
            repo_type_predicates.get(&owner_prefix)
        };
        let mut local_preds = HashMap::new();
        for decl in &tgt.antt_decls {
            local_preds.insert(decl.name.as_str(), decl.params.len());
        }
        for model in tgt.models() {
            if let Some(caps) = model_decl_re().captures(model.text.trim()) {
                let (_, [name, params, _]) = caps.extract();
                let arity = params.split(',').filter(|p| !p.trim().is_empty()).count();
                local_preds.insert(name, arity);
            }
        }

        for clause in &tgt.clauses {
            let expr = match clause.kind {
                ClauseKind::Requires
                | ClauseKind::Ensures
                | ClauseKind::EnsuresOnThrow
                | ClauseKind::Invariant => clause.text.as_str(),
                ClauseKind::Throws => strip_throws_prefix(&clause.text),
                _ => continue,
            };
            for (name, arity) in extract_bare_calls(expr) {
                let expected = local_preds
                    .get(name)
                    .or_else(|| owner_preds.and_then(|preds| preds.get(name)))
                    .or_else(|| file_type_preds.get(name));
                match expected {
                    None => diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/undefined-predicate".to_string(),
                        file: file.clone(),
                        line: clause.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "undefined predicate `{name}/{arity}` called in //@ {} `{}`",
                            clause.kind.directive_name(),
                            clause.text
                        ),
                    }),
                    Some(&expected) if expected != arity => diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/antt-arity-mismatch".to_string(),
                        file: file.clone(),
                        line: clause.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "predicate `{name}` declared with arity {expected} but called with {arity} argument(s) in //@ {} `{}`",
                            clause.kind.directive_name(),
                            clause.text
                        ),
                    }),
                    _ => {}
                }
            }
        }

        // 10. `result` referenced in //@ requires, //@ ensures_on_throw, or in void-returning functions.
        let has_param_named_result = tgt.stub.params.iter().any(|p| p.name == "result");
        if !has_param_named_result {
            for req in &requires {
                if contains_bare_identifier(&req.text, "result") {
                    diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/result-in-requires".to_string(),
                        file: file.clone(),
                        line: req.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "`result` cannot be referenced in //@ requires of `{}`: `{}`",
                            tgt.selector, req.text
                        ),
                    });
                }
            }

            for eot in tgt.ensures_on_throw() {
                if contains_bare_identifier(&eot.text, "result") {
                    diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/result-in-ensures-on-throw".to_string(),
                        file: file.clone(),
                        line: eot.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "`result` cannot be referenced in //@ ensures_on_throw of `{}`: `{}`",
                            tgt.selector, eot.text
                        ),
                    });
                }
            }

            let is_void_return = tgt.stub.return_type == "void" || is_ctor || is_dtor;
            if is_void_return {
                for clause in ensures.iter().chain(throws.iter()) {
                    let expr = if clause.kind == ClauseKind::Throws {
                        strip_throws_prefix(&clause.text)
                    } else {
                        clause.text.as_str()
                    };
                    if contains_bare_identifier(expr, "result") {
                        diags.push(LintDiagnostic {
                            severity: LintSeverity::Error,
                            rule_id: "hygiene/void-result-ref".to_string(),
                            file: file.clone(),
                            line: clause.line,
                            target_id: tid.clone(),
                            target_selector: sel.clone(),
                            message: format!(
                                "void-returning target `{}` cannot reference `result` in //@ {}: `{}`",
                                tgt.selector,
                                clause.kind.directive_name(),
                                clause.text
                            ),
                        });
                    }
                }
            }
        }

        // 11. callback_contract_217 must never attach to non-callable types (including unique_ptr deleters).
        for req in &requires {
            for caps in callback_217_re().captures_iter(&req.text) {
                let arg = &caps[1];
                if arg == "self" {
                    continue;
                }
                let param_cpp = tgt
                    .stub
                    .params
                    .iter()
                    .find(|p| p.name == arg)
                    .map(|p| {
                        let base = p
                            .raw_type
                            .trim_start_matches("const ")
                            .trim_end_matches('&')
                            .trim();
                        alias_map.get(base).copied().unwrap_or(base)
                    })
                    .unwrap_or("");
                let param_trimmed = param_cpp
                    .trim_start_matches("const ")
                    .trim_start_matches("std::")
                    .trim_start_matches("seastar::");
                let is_smart_ptr = param_trimmed.starts_with("unique_ptr<")
                    || param_trimmed.starts_with("shared_ptr<")
                    || param_trimmed.starts_with("lw_shared_ptr<")
                    || param_trimmed.starts_with("foreign_ptr<");
                let sig_has_callable = signature_has_callable_param(&tgt.bind.canonical_signature);
                if is_smart_ptr || !sig_has_callable {
                    diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/callback-on-non-callable".to_string(),
                        file: file.clone(),
                        line: req.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "`callback_contract_217({arg})` attached to non-callable parameter/signature in `{}`",
                            tgt.selector
                        ),
                    });
                }
            }
        }

        // 11b. Validate `//@ progress` C-3 clauses fail-closed (canonical premises & non-empty target state).
        for prog in tgt.progress_clauses() {
            if let Err(reason) = parse_progress_clause_text(&prog.text) {
                diags.push(LintDiagnostic {
                    severity: LintSeverity::Error,
                    rule_id: "hygiene/invalid-progress-clause".to_string(),
                    file: file.clone(),
                    line: prog.line,
                    target_id: tid.clone(),
                    target_selector: sel.clone(),
                    message: format!(
                        "invalid //@ progress clause on `{}`: {reason}",
                        tgt.selector
                    ),
                });
            }
        }

        // 11c. Validate `//@ untrusted` and resource-bound clauses fail-closed (#637).
        for untrusted in tgt.untrusted_clauses() {
            if let Err(reason) = parse_untrusted_clause_text(&untrusted.text) {
                diags.push(LintDiagnostic {
                    severity: LintSeverity::Error,
                    rule_id: "hygiene/invalid-untrusted-clause".to_string(),
                    file: file.clone(),
                    line: untrusted.line,
                    target_id: tid.clone(),
                    target_selector: sel.clone(),
                    message: format!(
                        "invalid //@ untrusted clause on `{}`: {reason}",
                        tgt.selector
                    ),
                });
            }
        }
        for (directive, clauses) in [
            ("max_alloc", tgt.max_alloc_clauses()),
            ("max_entries", tgt.max_entries_clauses()),
            ("max_body_size", tgt.max_body_size_clauses()),
        ] {
            for clause in clauses {
                if let Err(reason) = parse_resource_bound_clause_text(directive, &clause.text) {
                    diags.push(LintDiagnostic {
                        severity: LintSeverity::Error,
                        rule_id: "hygiene/invalid-resource-bound-clause".to_string(),
                        file: file.clone(),
                        line: clause.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "invalid //@ {directive} clause on `{}`: {reason}",
                            tgt.selector
                        ),
                    });
                }
            }
        }

        // 12. Boundary registry integration (`contracts-boundaries`).
        if let Some(matcher) = matcher.filter(|_| tgt.status == AnnotationStatus::Ready) {
            let target_names = [tgt.qualified_name.clone(), tgt.selector.clone()];
            let source_files = std::slice::from_ref(&sidecar.source_relpath);
            for entry in matcher.match_target(&target_names, source_files, None, Path::new(".")) {
                if !has_boundary_marker(sidecar, tgt, &entry.id) {
                    let sev = if opts.strict_hygiene {
                        LintSeverity::Error
                    } else {
                        LintSeverity::Warning
                    };
                    diags.push(LintDiagnostic {
                        severity: sev,
                        rule_id: "boundary/missing-boundary-predicate".to_string(),
                        file: file.clone(),
                        line: tgt.line,
                        target_id: tid.clone(),
                        target_selector: sel.clone(),
                        message: format!(
                            "boundary-crossing target `{}` matches cataloged boundary `{}` (strongest guarantee: `{}`) but carries no explicit boundary predicate/assumption marker",
                            tgt.selector, entry.id, entry.strongest_achievable_guarantee
                        ),
                    });
                }
            }
        }
    }

    diags
}

/// Lint a collection of parsed sidecars in parallel using `rayon`, combining
/// cross-file `//@ type` `@antt` declarations and optional extra diagnostics
/// (e.g. parse errors).
pub fn lint_sidecars(
    sidecars: &[SidecarFile],
    initial_diagnostics: Vec<LintDiagnostic>,
    boundary_registry: Option<&BoundaryRegistry>,
    opts: &LintOptions,
) -> LintReport {
    lint_with_context(sidecars, &[], initial_diagnostics, boundary_registry, opts)
}

/// Use the same declaration order as a full scan. Only selected files
/// contribute hygiene checks, diagnostics and readiness totals.
pub fn lint_with_context(
    sidecars: &[SidecarFile],
    context: &[SidecarFile],
    initial_diagnostics: Vec<LintDiagnostic>,
    boundary_registry: Option<&BoundaryRegistry>,
    opts: &LintOptions,
) -> LintReport {
    let mut declarations: Vec<_> = sidecars.iter().chain(context).collect();
    declarations.sort_by(|a, b| a.relpath.cmp(&b.relpath));
    // Build repo-wide map of `//@ type` cpp name -> { antt_name -> arity }.
    let mut repo_type_predicates: HashMap<String, HashMap<String, usize>> = HashMap::new();
    for sc in declarations {
        for tb in &sc.type_blocks {
            let entry = repo_type_predicates
                .entry(tb.type_payload.cpp.clone())
                .or_default();
            collect_type_predicates(tb, entry);
        }
    }

    let matcher = prepare_matcher(sidecars, boundary_registry);
    let per_file: Vec<Vec<LintDiagnostic>> = sidecars
        .par_iter()
        .map(|sc| lint_sidecar_with_matcher(sc, &repo_type_predicates, matcher.as_ref(), opts))
        .collect();

    let mut diagnostics = initial_diagnostics;
    for list in per_file {
        diagnostics.extend(list);
    }

    // In strict hygiene mode, promote any remaining warnings to errors.
    if opts.strict_hygiene {
        for d in &mut diagnostics {
            if d.severity == LintSeverity::Warning {
                d.severity = LintSeverity::Error;
            }
        }
    }

    // Deterministic ordering: file, line, rule_id, message.
    diagnostics.sort_by(|a, b| {
        (&a.file, a.line, &a.rule_id, &a.message).cmp(&(&b.file, b.line, &b.rule_id, &b.message))
    });

    let mut targets_checked = 0usize;
    let mut ready_targets = 0usize;
    let mut pending_targets = 0usize;
    for sc in sidecars {
        targets_checked += sc.target_blocks.len();
        for tgt in &sc.target_blocks {
            match tgt.status {
                AnnotationStatus::Ready => ready_targets += 1,
                AnnotationStatus::Pending => pending_targets += 1,
            }
        }
    }

    let error_count = diagnostics
        .iter()
        .filter(|d| d.severity == LintSeverity::Error)
        .count();
    let warning_count = diagnostics
        .iter()
        .filter(|d| d.severity == LintSeverity::Warning)
        .count();
    let note_count = diagnostics
        .iter()
        .filter(|d| d.severity == LintSeverity::Note)
        .count();

    LintReport {
        schema_version: 1,
        kind: "sidecar-lint".to_string(),
        status: if error_count == 0 {
            "passed".to_string()
        } else {
            "failed".to_string()
        },
        strict_hygiene: opts.strict_hygiene,
        fail_on_pending: opts.fail_on_pending,
        files_checked: sidecars.len(),
        targets_checked,
        ready_targets,
        pending_targets,
        proof_status: ProofStatus::Unproved,
        error_count,
        warning_count,
        note_count,
        diagnostics,
    }
}

/// Render `LintReport` as human-readable `file:line` diagnostics.
pub fn render_lint_human(report: &LintReport) -> String {
    let mut out = String::new();
    for d in &report.diagnostics {
        out.push_str(&format!(
            "{}:{}: [{}] [{}] {}\n",
            d.file,
            d.line,
            d.severity.as_str().to_uppercase(),
            d.rule_id,
            d.message
        ));
    }
    out.push_str(&format!(
        "Lint {}: {} file(s), {} target(s) (ready={}, pending={}, proof_status={}), {} error(s), {} warning(s)\n",
        report.status.to_uppercase(),
        report.files_checked,
        report.targets_checked,
        report.ready_targets,
        report.pending_targets,
        report.proof_status,
        report.error_count,
        report.warning_count,
    ));
    out
}

/// Render `LintReport` as Markdown.
pub fn render_lint_markdown(report: &LintReport) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "# Sidecar Contract Lint: {}\n\n",
        report.status.to_uppercase()
    ));
    out.push_str("| Metric | Value |\n| --- | --- |\n");
    out.push_str(&format!("| Files Checked | `{}` |\n", report.files_checked));
    out.push_str(&format!(
        "| Targets Checked | `{}` |\n",
        report.targets_checked
    ));
    out.push_str(&format!(
        "| Annotation Readiness | `ready={}, pending={}` |\n",
        report.ready_targets, report.pending_targets
    ));
    out.push_str(&format!("| Proof Status | `{}` |\n", report.proof_status));
    out.push_str(&format!("| Errors | `{}` |\n", report.error_count));
    out.push_str(&format!("| Warnings | `{}` |\n", report.warning_count));

    if !report.diagnostics.is_empty() {
        out.push_str("\n## Diagnostics\n\n");
        out.push_str("| Severity | Rule | Location | Message |\n| --- | --- | --- | --- |\n");
        for d in &report.diagnostics {
            let escaped = d.message.replace('|', "\\|");
            out.push_str(&format!(
                "| `{}` | `{}` | `{}:{}` | {} |\n",
                d.severity.as_str(),
                d.rule_id,
                d.file,
                d.line,
                escaped
            ));
        }
    }
    out
}

/// Render `LintReport` as canonical pretty-printed JSON.
pub fn render_lint_json(report: &LintReport) -> Result<String, SidecarError> {
    Ok(to_pretty_canonical_json_string(report)?)
}

/// Render `LintReport` as SARIF v2.1.0 JSON.
pub fn render_lint_sarif(report: &LintReport) -> Result<String, SidecarError> {
    let mut seen_rules = BTreeSet::new();
    let mut rules: Vec<Value> = Vec::new();
    let mut results: Vec<Value> = Vec::new();

    // Group rule descriptions deterministically
    let rule_descriptions: BTreeMap<&str, &str> = BTreeMap::from([
        (
            "parse/sidecar-syntax",
            "Sidecar syntax, binding JSON, or structural validation error",
        ),
        (
            "readiness/pending-target",
            "Target annotation status is pending while --fail-on-pending is enabled",
        ),
        (
            "hygiene/ready-missing-clauses",
            "Ready contract must declare explicit requires, ensures, throws, and modifies",
        ),
        (
            "hygiene/boilerplate-predicate",
            "Banned boilerplate or mechanical 1:1 predicate name",
        ),
        (
            "hygiene/trivial-ensures-true",
            "Non-CTAD ready target uses trivial `ensures true` postcondition",
        ),
        (
            "hygiene/ctor-self-requires",
            "Constructor @requires references uninitialized `self`",
        ),
        (
            "hygiene/dtor-noexcept-throws",
            "Destructor or unconditional noexcept function must declare `@throws false`",
        ),
        (
            "hygiene/pure-contradiction",
            "`@pure` function contradicts `@throws` or `@modifies`",
        ),
        (
            "hygiene/const-modifies-self",
            "`const` member function cannot declare `@modifies self`",
        ),
        (
            "hygiene/ptr-ref-modifies-nothing",
            "Non-const pointer-reference (`*&`) parameter cannot declare `@modifies nothing`",
        ),
        (
            "hygiene/move-ctor-modifies-nothing",
            "Move constructor (`&&`) cannot declare `@modifies nothing`",
        ),
        (
            "hygiene/undefined-predicate",
            "Contract clause calls an undeclared predicate",
        ),
        (
            "hygiene/antt-arity-mismatch",
            "Contract clause calls an `@antt`/`@model` predicate with wrong argument count",
        ),
        (
            "hygiene/result-in-requires",
            "`result` referenced inside `@requires` precondition",
        ),
        (
            "hygiene/result-in-ensures-on-throw",
            "`result` referenced inside `@ensures_on_throw` exceptional postcondition",
        ),
        (
            "hygiene/void-result-ref",
            "`result` referenced in a `void`-returning target",
        ),
        (
            "hygiene/callback-on-non-callable",
            "`callback_contract_217` attached to a non-callable parameter",
        ),
        (
            "boundary/missing-boundary-predicate",
            "Boundary-crossing target lacks explicit boundary predicate/assumption marker",
        ),
    ]);

    for d in &report.diagnostics {
        if seen_rules.insert(d.rule_id.clone()) {
            let desc = rule_descriptions
                .get(d.rule_id.as_str())
                .copied()
                .unwrap_or("Sidecar contract lint rule");
            rules.push(json!({
                "id": d.rule_id,
                "shortDescription": { "text": desc },
            }));
        }
        let mut props = serde_json::Map::new();
        if let Some(ref tid) = d.target_id {
            props.insert("target_id".to_string(), json!(tid));
        }
        if let Some(ref sel) = d.target_selector {
            props.insert("target_selector".to_string(), json!(sel));
        }
        results.push(json!({
            "ruleId": d.rule_id,
            "level": d.severity.as_str(),
            "message": { "text": d.message },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": d.file },
                    "region": { "startLine": d.line.max(1) },
                }
            }],
            "properties": props,
        }));
    }

    let sarif = json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "contracts-sidecar",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/dkropachev/cpp-contracts",
                    "rules": rules,
                }
            },
            "properties": {
                "status": report.status,
                "files_checked": report.files_checked,
                "targets_checked": report.targets_checked,
                "ready_targets": report.ready_targets,
                "pending_targets": report.pending_targets,
                "proof_status": report.proof_status,
            },
            "results": results,
        }]
    });

    Ok(to_pretty_canonical_json_string(&sarif)?)
}

#[cfg(test)]
mod tests {
    use super::extract_bare_calls;

    #[test]
    fn nested_calls_keep_opening_order_and_direct_argument_counts() {
        assert_eq!(
            extract_bare_calls(
                r#"f (g(), (a,b), old(g(')')), obj.m(h("x\",y"),x), ns::x(a,b), p->y(z()))"#
            ),
            [("f", 6), ("g", 0), ("g", 1), ("h", 1), ("z", 0)]
        );
        assert_eq!(
            extract_bare_calls(") g( ) f(,g(, ,),h(\"truncated\\"),
            [("g", 0), ("f", 3), ("g", 3), ("h", 1)]
        );
        let deep = format!("{}x{}", "f(".repeat(4096), ",y)".repeat(4096));
        assert_eq!(extract_bare_calls(&deep), vec![("f", 2); 4096]);
    }
}
