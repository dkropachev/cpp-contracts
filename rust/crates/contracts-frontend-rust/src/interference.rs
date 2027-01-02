//! Static AST `cfg`-support extractor, 5-edge Feature Interference Matrix (FIM),
//! minimal sound build-plan generator, and consumer/user-specific usage slicer
//! (`#185`, `#339`).
//!
//! # Soundness & Honesty Invariants
//! - Dead-feature elimination is NEVER assumed from `contracts.toml`; it is
//!   computed directly from pre-expansion Rust source tokens + `Cargo.toml`
//!   feature graphs + `build.rs` / `CARGO_FEATURE_*` fail-closed checks.
//! - If a crate contains `build.rs` or runtime `CARGO_FEATURE_*` env reads,
//!   its features are conservatively coupled into an opaque component.
//! - Feature partitioning and interference planning NEVER grant proof credit on
//!   their own (`proof_status == ProofStatus::Unproved` until real compiler
//!   extraction + dual-kernel verification runs on every planned build).

use contracts_schema::{
    canonical_json_sha256, FeatureEquivalenceMode, FeatureStrategy, FeaturesConfig, ProofStatus,
    UsageConfig,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};

use crate::coverage::{DependencyGraph, ProfileCoverage};
use crate::error::RustFrontendError;
use crate::features::{feature_probe, CargoUnitGraph, FeatureRequest, FeatureSpace};

/// Schema version for Feature Interference Matrix reports.
pub const FIM_SCHEMA_VERSION: u32 = 1;

/// Kind string for Feature Interference Matrix reports.
pub const FIM_KIND: &str = "rust-feature-interference-matrix";

/// Kind string for FIM-derived build plans.
pub const BUILD_PLAN_KIND: &str = "rust-feature-build-plan";

/// Kind string for user-specific verification shrink slices.
pub const USAGE_SLICE_KIND: &str = "rust-usage-verification-slice";

// ============================================================================
// 1. Pre-Expansion Rust Source Lexer & `cfg` / Item-Scope Extractor
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokKind {
    Ident(String),
    Str(String),
    Punct(char),
}

#[derive(Debug, Clone)]
struct Token {
    kind: TokKind,
    line: usize,
}

#[cfg(test)]
std::thread_local! {
    static LEX_RUST_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Lex Rust source into tokens while accurately skipping line/nested-block
/// comments, string literals, raw strings (`r#"..."#`), byte/c strings, and
/// char literals so `#[cfg(...)]` scanning never triggers false positives.
fn lex_rust(src: &str) -> Vec<Token> {
    #[cfg(test)]
    LEX_RUST_CALLS.with(|c| c.set(c.get() + 1));
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut out = Vec::new();

    while i < n {
        let b = bytes[i];
        // Whitespace
        if b.is_ascii_whitespace() {
            if b == b'\n' {
                line += 1;
            }
            i += 1;
            continue;
        }
        // Line comment
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i < n && depth > 0 {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if bytes[i] == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < n && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string: r#"..."#, br#"..."#, cr#"..."#
        let raw_start = if b == b'r' {
            Some(i + 1)
        } else if (b == b'b' || b == b'c') && i + 1 < n && bytes[i + 1] == b'r' {
            Some(i + 2)
        } else {
            None
        };
        if let Some(mut j) = raw_start {
            let mut hashes = 0usize;
            while j < n && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < n && bytes[j] == b'"' {
                let tok_line = line;
                j += 1;
                let content_start = j;
                let mut content_end = n;
                while j < n {
                    if bytes[j] == b'\n' {
                        line += 1;
                        j += 1;
                    } else if bytes[j] == b'"' {
                        let mut k = j + 1;
                        let mut h = 0usize;
                        while h < hashes && k < n && bytes[k] == b'#' {
                            h += 1;
                            k += 1;
                        }
                        if h == hashes {
                            content_end = j;
                            j = k;
                            break;
                        }
                        j += 1;
                    } else {
                        j += 1;
                    }
                }
                let s = String::from_utf8_lossy(&bytes[content_start..content_end]).into_owned();
                out.push(Token {
                    kind: TokKind::Str(s),
                    line: tok_line,
                });
                i = j;
                continue;
            }
        }
        // Byte/C string prefix: b"...", c"..."
        if (b == b'b' || b == b'c') && i + 1 < n && bytes[i + 1] == b'"' {
            i += 1;
            // fall through to normal string below
        }
        // Normal string literal
        if bytes[i] == b'"' {
            let tok_line = line;
            i += 1;
            let mut s = String::new();
            while i < n && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < n {
                    let esc = bytes[i + 1];
                    if esc == b'\n' {
                        line += 1;
                    }
                    s.push(esc as char);
                    i += 2;
                } else {
                    if bytes[i] == b'\n' {
                        line += 1;
                    }
                    s.push(bytes[i] as char);
                    i += 1;
                }
            }
            if i < n {
                i += 1;
            }
            out.push(Token {
                kind: TokKind::Str(s),
                line: tok_line,
            });
            continue;
        }
        // Byte char literal: b'x'
        if b == b'b' && i + 1 < n && bytes[i + 1] == b'\'' {
            i += 2;
            if i < n && bytes[i] == b'\\' {
                i += 2;
            }
            while i < n && bytes[i] != b'\'' && bytes[i] != b'\n' {
                i += 1;
            }
            if i < n && bytes[i] == b'\'' {
                i += 1;
            }
            continue;
        }
        // Char literal vs lifetime: `'x'` or `'\n'` vs `'static`
        if b == b'\'' {
            if i + 1 < n && bytes[i + 1] == b'\\' {
                // Escaped char literal
                i += 2;
                while i < n && bytes[i] != b'\'' && bytes[i] != b'\n' {
                    i += 1;
                }
                if i < n && bytes[i] == b'\'' {
                    i += 1;
                }
                continue;
            }
            if i + 2 < n && bytes[i + 2] == b'\'' {
                // Single ASCII char literal `'a'`
                i += 3;
                continue;
            }
            // Check multi-byte UTF-8 char literal
            if let Some(ch) = src[i + 1..].chars().next() {
                let after = i + 1 + ch.len_utf8();
                if after < n && bytes[after] == b'\'' {
                    i = after + 1;
                    continue;
                }
            }
            // Otherwise it's a lifetime token — skip the tick and let ident be lexed
            i += 1;
            continue;
        }
        // Identifier (including raw ident `r#foo`)
        if b == b'r' && i + 1 < n && bytes[i + 1] == b'#' && i + 2 < n && (bytes[i + 2].is_ascii_alphabetic() || bytes[i + 2] == b'_') {
            let tok_line = line;
            i += 2;
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(Token {
                kind: TokKind::Ident(src[start..i].to_string()),
                line: tok_line,
            });
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let tok_line = line;
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(Token {
                kind: TokKind::Ident(src[start..i].to_string()),
                line: tok_line,
            });
            continue;
        }
        // Punctuation we care about
        let ch = b as char;
        if matches!(
            ch,
            '#' | '!' | '[' | ']' | '(' | ')' | '{' | '}' | ',' | '=' | ';' | ':' | '<' | '>'
        ) {
            out.push(Token {
                kind: TokKind::Punct(ch),
                line,
            });
        }
        i += 1;
    }

    out
}

/// Parsed Boolean `cfg(...)` predicate AST.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CfgPredicate {
    Feature(String),
    Not(Box<CfgPredicate>),
    All(Vec<CfgPredicate>),
    Any(Vec<CfgPredicate>),
    Other(String),
}

impl CfgPredicate {
    /// True if this predicate can ONLY be satisfied under `#[cfg(test)]`, `doctest`,
    /// `miri`, or `docsrs` (i.e. dead in normal `--lib` builds).
    pub fn is_non_lib_only(&self) -> bool {
        match self {
            Self::Other(name) => matches!(name.as_str(), "test" | "doctest" | "miri" | "docsrs"),
            Self::All(items) => items.iter().any(Self::is_non_lib_only),
            Self::Any(items) => !items.is_empty() && items.iter().all(Self::is_non_lib_only),
            Self::Not(_) | Self::Feature(_) => false,
        }
    }

    /// Collect all positive/referenced feature names and all negated feature names.
    pub fn collect_features(
        &self,
        under_not: bool,
        referenced: &mut BTreeSet<String>,
        negated: &mut BTreeSet<String>,
    ) {
        match self {
            Self::Feature(f) => {
                referenced.insert(f.clone());
                if under_not {
                    negated.insert(f.clone());
                }
            }
            Self::Not(inner) => inner.collect_features(!under_not, referenced, negated),
            Self::All(items) | Self::Any(items) => {
                for item in items {
                    item.collect_features(under_not, referenced, negated);
                }
            }
            Self::Other(_) => {}
        }
    }

    /// Render a compact canonical predicate string for diagnostics.
    pub fn render(&self) -> String {
        match self {
            Self::Feature(f) => format!("feature=\"{f}\""),
            Self::Not(inner) => format!("not({})", inner.render()),
            Self::All(items) => format!(
                "all({})",
                items
                    .iter()
                    .map(Self::render)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Any(items) => format!(
                "any({})",
                items
                    .iter()
                    .map(Self::render)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Other(s) => s.clone(),
        }
    }
}

fn parse_cfg_predicate(tokens: &[Token]) -> CfgPredicate {
    fn parse_one(tokens: &[Token], pos: &mut usize) -> CfgPredicate {
        if *pos >= tokens.len() {
            return CfgPredicate::Other(String::new());
        }
        let TokKind::Ident(ref name) = tokens[*pos].kind else {
            *pos += 1;
            return CfgPredicate::Other("?".into());
        };
        let ident = name.clone();
        *pos += 1;

        // `feature = "foo"` or `key = "val"`
        if *pos < tokens.len() && tokens[*pos].kind == TokKind::Punct('=') {
            *pos += 1;
            let val = if *pos < tokens.len() {
                match &tokens[*pos].kind {
                    TokKind::Str(s) => {
                        *pos += 1;
                        s.clone()
                    }
                    TokKind::Ident(s) => {
                        *pos += 1;
                        s.clone()
                    }
                    _ => String::new(),
                }
            } else {
                String::new()
            };
            if ident == "feature" {
                return CfgPredicate::Feature(val);
            }
            return CfgPredicate::Other(format!("{ident}=\"{val}\""));
        }

        // `all(...)`, `any(...)`, `not(...)`
        if *pos < tokens.len() && tokens[*pos].kind == TokKind::Punct('(') {
            *pos += 1;
            let mut args = Vec::new();
            while *pos < tokens.len() && tokens[*pos].kind != TokKind::Punct(')') {
                if tokens[*pos].kind == TokKind::Punct(',') {
                    *pos += 1;
                    continue;
                }
                args.push(parse_one(tokens, pos));
            }
            if *pos < tokens.len() && tokens[*pos].kind == TokKind::Punct(')') {
                *pos += 1;
            }
            return match ident.as_str() {
                "all" => CfgPredicate::All(args),
                "any" => CfgPredicate::Any(args),
                "not" => CfgPredicate::Not(Box::new(
                    args.into_iter()
                        .next()
                        .unwrap_or_else(|| CfgPredicate::Other(String::new())),
                )),
                _ => CfgPredicate::Other(ident),
            };
        }

        CfgPredicate::Other(ident)
    }

    let mut pos = 0usize;
    parse_one(tokens, &mut pos)
}

/// Find matching closing bracket/paren index for `open_idx`.
fn find_matching(tokens: &[Token], open_idx: usize, open: char, close: char) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, tok) in tokens.iter().enumerate().skip(open_idx) {
        if tok.kind == TokKind::Punct(open) {
            depth += 1;
        } else if tok.kind == TokKind::Punct(close) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

/// One observed `cfg` guard site in a crate source file, attributed to an AST item scope.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CfgGuardSite {
    pub crate_name: String,
    pub file: String,
    pub line: usize,
    pub scope_id: String,
    pub predicate: String,
    pub features: Vec<String>,
    pub negated_features: Vec<String>,
    pub is_test_only: bool,
    /// Optional `(trait_name, self_type)` when this guard attaches to a `impl Trait for Type`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trait_impl_head: Option<(String, String)>,
}

/// Per-crate AST `cfg`-support certificate produced from pre-expansion source inspection.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrateCfgSupport {
    pub package_name: String,
    pub source_files_scanned: usize,
    pub has_build_script: bool,
    pub opaque_env_feature_reads: Vec<String>,
    pub active_lib_features: Vec<String>,
    pub negated_lib_features: Vec<String>,
    pub test_only_features: Vec<String>,
    pub guard_sites: Vec<CfgGuardSite>,
}

#[derive(Debug, Clone)]
struct ScopeFrame {
    scope_id: String,
    brace_depth: usize,
    is_test_scope: bool,
    /// Features guarding this enclosing scope itself (e.g. `#[cfg(feature = "a")] mod m { ... }`).
    enclosing_features: BTreeSet<String>,
}

/// Inspect the Rust item header starting at `start` (after attributes/visibility)
/// and return `(scope_label, optional (trait_name, self_type))`.
fn describe_next_item(tokens: &[Token], mut i: usize) -> Option<(String, Option<(String, String)>)> {
    let n = tokens.len();
    // Skip nested attributes, `pub(...)`, `async`, `unsafe`, `const`, `extern "..."`, `default`
    while i < n {
        match &tokens[i].kind {
            TokKind::Punct('#') => {
                if i + 1 < n && tokens[i + 1].kind == TokKind::Punct('[') {
                    if let Some(end) = find_matching(tokens, i + 1, '[', ']') {
                        i = end + 1;
                        continue;
                    }
                }
                break;
            }
            TokKind::Ident(w) if matches!(w.as_str(), "pub") => {
                i += 1;
                if i < n && tokens[i].kind == TokKind::Punct('(') {
                    if let Some(end) = find_matching(tokens, i, '(', ')') {
                        i = end + 1;
                    }
                }
            }
            TokKind::Ident(w)
                if matches!(w.as_str(), "async" | "unsafe" | "default" | "move") =>
            {
                i += 1;
            }
            TokKind::Ident(w) if w == "extern" => {
                i += 1;
                if i < n && matches!(tokens[i].kind, TokKind::Str(_)) {
                    i += 1;
                }
            }
            TokKind::Ident(w) if w == "const" => {
                // `const fn` vs `const FOO:`
                if i + 1 < n && matches!(&tokens[i + 1].kind, TokKind::Ident(next) if next == "fn")
                {
                    i += 1;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    if i >= n {
        return None;
    }

    let TokKind::Ident(kw) = &tokens[i].kind else {
        return None;
    };
    match kw.as_str() {
        "struct" | "enum" | "union" | "trait" | "fn" | "mod" | "type" | "const" | "static" => {
            if let Some(Token {
                kind: TokKind::Ident(name),
                ..
            }) = tokens.get(i + 1)
            {
                return Some((format!("{kw}:{name}"), None));
            }
            None
        }
        "use" => {
            // Collect first 3 idents of use path
            let mut parts = Vec::new();
            let mut j = i + 1;
            while j < n && tokens[j].kind != TokKind::Punct(';') && parts.len() < 4 {
                if let TokKind::Ident(id) = &tokens[j].kind {
                    parts.push(id.clone());
                }
                j += 1;
            }
            Some((format!("use:{}", parts.join("::")), None))
        }
        "impl" => {
            // Scan `impl [<...>] [Trait] [for Type]` until `{` or `where`
            let mut j = i + 1;
            if j < n && tokens[j].kind == TokKind::Punct('<') {
                let mut depth = 0usize;
                while j < n {
                    if tokens[j].kind == TokKind::Punct('<') {
                        depth += 1;
                    } else if tokens[j].kind == TokKind::Punct('>') {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            j += 1;
                            break;
                        }
                    }
                    j += 1;
                }
            }
            let mut before_for = Vec::new();
            let mut after_for = Vec::new();
            let mut saw_for = false;
            let mut angle_depth = 0usize;
            while j < n {
                match &tokens[j].kind {
                    TokKind::Punct('{') | TokKind::Punct(';') if angle_depth == 0 => break,
                    TokKind::Ident(w) if w == "where" && angle_depth == 0 => break,
                    TokKind::Ident(w) if w == "for" && angle_depth == 0 => {
                        saw_for = true;
                    }
                    TokKind::Punct('<') => angle_depth += 1,
                    TokKind::Punct('>') => angle_depth = angle_depth.saturating_sub(1),
                    TokKind::Ident(id) if angle_depth == 0 => {
                        if saw_for {
                            after_for.push(id.clone());
                        } else {
                            before_for.push(id.clone());
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            if saw_for {
                let tr = before_for.join("::");
                let ty = after_for.join("::");
                let label = format!("impl:{tr}:for:{ty}");
                Some((label, Some((tr, ty))))
            } else {
                let ty = before_for.join("::");
                Some((format!("impl:{ty}"), None))
            }
        }
        _ => {
            // Could be a macro invocation like `impl_strict_type!(Type, ...)` or a struct field `name:`
            if i + 1 < n && tokens[i + 1].kind == TokKind::Punct('!') {
                // Capture macro name + first ident argument if present
                let mut first_arg = String::new();
                if i + 2 < n && matches!(tokens[i + 2].kind, TokKind::Punct('(') | TokKind::Punct('{')) {
                    let mut k = i + 3;
                    let mut parts = Vec::new();
                    while k < n && parts.len() < 3 {
                        match &tokens[k].kind {
                            TokKind::Ident(id) => parts.push(id.clone()),
                            TokKind::Punct(':') => {}
                            _ => break,
                        }
                        k += 1;
                    }
                    first_arg = parts.join("::");
                }
                return Some((format!("macro:{kw}!({first_arg})"), None));
            }
            if i + 1 < n && tokens[i + 1].kind == TokKind::Punct(':') {
                return Some((format!("field:{kw}"), None));
            }
            None
        }
    }
}

/// Analyze one Rust source file for all `#[cfg]`, `#[cfg_attr]`, `cfg!`, and
/// `CARGO_FEATURE_*` occurrences with item-level scope attribution.
pub fn scan_rust_file_cfgs(
    package_name: &str,
    rel_file: &str,
    source: &str,
) -> (Vec<CfgGuardSite>, Vec<String>) {
    scan_cfg_tokens(package_name, rel_file, &lex_rust(source))
}

fn scan_cfg_tokens(
    package_name: &str,
    rel_file: &str,
    tokens: &[Token],
) -> (Vec<CfgGuardSite>, Vec<String>) {
    let n = tokens.len();
    let mut guards = Vec::new();
    let mut opaque_env = Vec::new();

    // Detect `CARGO_FEATURE_` or `CARGO_CFG_` string literals (used in `env!` / `option_env!` / `std::env::var`).
    for tok in tokens {
        if let TokKind::Str(ref s) = tok.kind {
            if s.starts_with("CARGO_FEATURE_") || s.starts_with("CARGO_CFG_") {
                opaque_env.push(format!("{rel_file}:{}:{s}", tok.line));
            }
        }
    }

    // Track brace depth & enclosing AST scopes.
    let mut brace_depth = 0usize;
    let mut scopes: Vec<ScopeFrame> = vec![ScopeFrame {
        scope_id: format!("{package_name}::{rel_file}"),
        brace_depth: 0,
        is_test_scope: false,
        enclosing_features: BTreeSet::new(),
    }];

    // Pending outer attributes applying to the next item/field/block.
    let mut pending_test = false;
    let mut pending_features: BTreeSet<String> = BTreeSet::new();
    let mut pending_item_label: Option<String> = None;

    let mut i = 0usize;
    while i < n {
        // Inner/outer attribute: `#[...]` or `#![...]`
        if tokens[i].kind == TokKind::Punct('#') {
            let is_inner = i + 1 < n && tokens[i + 1].kind == TokKind::Punct('!');
            let bracket_idx = if is_inner { i + 2 } else { i + 1 };
            if bracket_idx < n && tokens[bracket_idx].kind == TokKind::Punct('[') {
                if let Some(close_idx) = find_matching(tokens, bracket_idx, '[', ']') {
                    let attr_tokens = &tokens[bracket_idx + 1..close_idx];
                    if let Some(Token {
                        kind: TokKind::Ident(attr_name),
                        line,
                    }) = attr_tokens.first()
                    {
                        if (attr_name == "cfg" || attr_name == "cfg_attr")
                            && attr_tokens.len() >= 3
                            && attr_tokens[1].kind == TokKind::Punct('(')
                        {
                            if let Some(p_close) = find_matching(attr_tokens, 1, '(', ')') {
                                let inner_args = &attr_tokens[2..p_close];
                                let pred_slice = if attr_name == "cfg_attr" {
                                    // Predicate is up to the first top-level comma
                                    let mut depth = 0usize;
                                    let mut comma_pos = inner_args.len();
                                    for (idx, t) in inner_args.iter().enumerate() {
                                        match t.kind {
                                            TokKind::Punct('(') => depth += 1,
                                            TokKind::Punct(')') => depth = depth.saturating_sub(1),
                                            TokKind::Punct(',') if depth == 0 => {
                                                comma_pos = idx;
                                                break;
                                            }
                                            _ => {}
                                        }
                                    }
                                    &inner_args[..comma_pos]
                                } else {
                                    inner_args
                                };

                                let pred = parse_cfg_predicate(pred_slice);
                                let mut referenced = BTreeSet::new();
                                let mut negated = BTreeSet::new();
                                pred.collect_features(false, &mut referenced, &mut negated);
                                let enclosing_test = scopes.iter().any(|s| s.is_test_scope);
                                let is_test_only = enclosing_test || pred.is_non_lib_only();

                                // A false cfg_attr predicate removes the attribute, leaving
                                // the annotated item (or the whole crate for #!) in the build.
                                let gates_scope = attr_name == "cfg" && is_test_only;
                                if is_inner {
                                    if let Some(top) = scopes.last_mut() {
                                        top.is_test_scope |= gates_scope;
                                        if !is_test_only {
                                            top.enclosing_features
                                                .extend(referenced.iter().cloned());
                                        }
                                    }
                                } else if gates_scope {
                                    pending_test = true;
                                } else if !is_test_only {
                                    pending_features.extend(referenced.iter().cloned());
                                }

                                if !referenced.is_empty() {
                                    let parent_scope = scopes
                                        .last()
                                        .map(|s| s.scope_id.as_str())
                                        .unwrap_or(rel_file);
                                    let (item_desc, trait_head) = if is_inner {
                                        (None, None)
                                    } else {
                                        match describe_next_item(tokens, close_idx + 1) {
                                            Some((lbl, th)) => (Some(lbl), th),
                                            None => (None, None),
                                        }
                                    };

                                    // Compute exact item scope:
                                    // - For fields/variants inside a struct/enum, keep the parent struct/enum scope
                                    //   so two cfg-guarded fields in the SAME struct DO interfere!
                                    // - For methods inside an inherent impl or items at module scope,
                                    //   qualify by the specific item so independent methods do NOT falsely interfere!
                                    let scope_id = match item_desc.as_deref() {
                                        Some(lbl) if lbl.starts_with("field:") => {
                                            parent_scope.to_string()
                                        }
                                        Some(_) if parent_scope.contains("::struct:") || parent_scope.contains("::enum:") => {
                                            parent_scope.to_string()
                                        }
                                        Some(lbl) => format!("{parent_scope}::{lbl}"),
                                        None => parent_scope.to_string(),
                                    };

                                    // Merge any enclosing scope features so nested `#[cfg(a)] mod { #[cfg(b)] ... }`
                                    // records the exact interaction `(a, b)`!
                                    let mut all_feats = referenced.clone();
                                    for sf in &scopes {
                                        all_feats.extend(sf.enclosing_features.iter().cloned());
                                    }

                                    guards.push(CfgGuardSite {
                                        crate_name: package_name.to_string(),
                                        file: rel_file.to_string(),
                                        line: *line,
                                        scope_id,
                                        predicate: pred.render(),
                                        features: all_feats.into_iter().collect(),
                                        negated_features: negated.into_iter().collect(),
                                        is_test_only,
                                        trait_impl_head: trait_head,
                                    });
                                }
                            }
                        }
                    }
                    i = close_idx + 1;
                    continue;
                }
            }
        }

        // `cfg!(...)` macro invocation
        if matches!(&tokens[i].kind, TokKind::Ident(id) if id == "cfg")
            && i + 2 < n
            && tokens[i + 1].kind == TokKind::Punct('!')
            && tokens[i + 2].kind == TokKind::Punct('(')
        {
            if let Some(p_close) = find_matching(tokens, i + 2, '(', ')') {
                let pred = parse_cfg_predicate(&tokens[i + 3..p_close]);
                let mut referenced = BTreeSet::new();
                let mut negated = BTreeSet::new();
                pred.collect_features(false, &mut referenced, &mut negated);
                let is_test_only =
                    scopes.iter().any(|s| s.is_test_scope) || pred.is_non_lib_only();
                if !referenced.is_empty() {
                    let parent_scope = scopes
                        .last()
                        .map(|s| s.scope_id.as_str())
                        .unwrap_or(rel_file);
                    let mut all_feats = referenced;
                    for sf in &scopes {
                        all_feats.extend(sf.enclosing_features.iter().cloned());
                    }
                    guards.push(CfgGuardSite {
                        crate_name: package_name.to_string(),
                        file: rel_file.to_string(),
                        line: tokens[i].line,
                        scope_id: parent_scope.to_string(),
                        predicate: format!("cfg!({})", pred.render()),
                        features: all_feats.into_iter().collect(),
                        negated_features: negated.into_iter().collect(),
                        is_test_only,
                        trait_impl_head: None,
                    });
                }
                i = p_close + 1;
                continue;
            }
        }

        // Track item keywords to name brace scopes (`struct Foo {`, `impl Bar {`, `fn baz(...) {`, `mod m {`)
        if let TokKind::Ident(ref kw) = tokens[i].kind {
            if matches!(
                kw.as_str(),
                "struct" | "enum" | "union" | "trait" | "impl" | "fn" | "mod"
            ) {
                if let Some((lbl, _)) = describe_next_item(tokens, i) {
                    pending_item_label = Some(lbl);
                }
            }
        }

        // Brace push/pop
        if tokens[i].kind == TokKind::Punct('{') {
            brace_depth += 1;
            let parent_id = scopes
                .last()
                .map(|s| s.scope_id.clone())
                .unwrap_or_else(|| format!("{package_name}::{rel_file}"));
            let child_id = match pending_item_label.take() {
                Some(lbl) => format!("{parent_id}::{lbl}"),
                None => parent_id,
            };
            scopes.push(ScopeFrame {
                scope_id: child_id,
                brace_depth,
                is_test_scope: pending_test,
                enclosing_features: std::mem::take(&mut pending_features),
            });
            pending_test = false;
        } else if tokens[i].kind == TokKind::Punct('}') {
            if scopes.len() > 1 && scopes.last().is_some_and(|s| s.brace_depth == brace_depth) {
                scopes.pop();
            }
            brace_depth = brace_depth.saturating_sub(1);
            pending_item_label = None;
            pending_test = false;
            pending_features.clear();
        } else if tokens[i].kind == TokKind::Punct(';') {
            pending_item_label = None;
            pending_test = false;
            pending_features.clear();
        }

        i += 1;
    }

    (guards, opaque_env)
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), RustFrontendError> {
    if !dir.is_dir() {
        return Ok(());
    }
    let mut entries: Vec<_> = fs::read_dir(dir)
        .map_err(|source| RustFrontendError::Io {
            path: dir.to_path_buf(),
            source,
        })?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|source| RustFrontendError::Io {
            path: dir.to_path_buf(),
            source,
        })?;
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let p = entry.path();
        let meta = fs::symlink_metadata(&p).map_err(|source| RustFrontendError::Io {
            path: p.clone(),
            source,
        })?;
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            collect_rs_files(&p, out)?;
        } else if meta.is_file() && p.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(p);
        }
    }
    Ok(())
}

/// Extract out-of-line `mod <name>;` declarations that are gated by a test-only
/// `#[cfg(...)]` attribute (e.g. `#[cfg(test)] mod value_tests;`), resolving the
/// candidate child file paths according to Rust's module resolution rules.
fn find_test_only_child_modules(file_path: &Path, tokens: &[Token]) -> Vec<PathBuf> {
    let n = tokens.len();
    let mut out = Vec::new();
    let mut pending_test = false;
    let mut pending_path_attr: Option<String> = None;
    let mut brace_depth = 0usize;
    let mut test_brace_depths: Vec<usize> = Vec::new();

    let parent_dir = file_path.parent().unwrap_or_else(|| Path::new("."));
    let stem = file_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let is_mod_root = matches!(stem, "lib" | "main" | "mod");

    let mut i = 0usize;
    while i < n {
        if tokens[i].kind == TokKind::Punct('#')
            && i + 1 < n
            && tokens[i + 1].kind == TokKind::Punct('[')
        {
            if let Some(close_idx) = find_matching(tokens, i + 1, '[', ']') {
                let attr = &tokens[i + 2..close_idx];
                if let Some(Token {
                    kind: TokKind::Ident(name),
                    ..
                }) = attr.first()
                {
                    if name == "cfg" && attr.len() >= 3 && attr[1].kind == TokKind::Punct('(') {
                        if let Some(p_close) = find_matching(attr, 1, '(', ')') {
                            let pred = parse_cfg_predicate(&attr[2..p_close]);
                            if pred.is_non_lib_only() {
                                pending_test = true;
                            }
                        }
                    } else if name == "path"
                        && attr.len() >= 3
                        && attr[1].kind == TokKind::Punct('=')
                    {
                        if let TokKind::Str(ref p) = attr[2].kind {
                            pending_path_attr = Some(p.clone());
                        }
                    }
                }
                i = close_idx + 1;
                continue;
            }
        }

        if tokens[i].kind == TokKind::Punct('{') {
            brace_depth += 1;
            if pending_test {
                test_brace_depths.push(brace_depth);
                pending_test = false;
            }
            pending_path_attr = None;
            i += 1;
            continue;
        }
        if tokens[i].kind == TokKind::Punct('}') {
            if test_brace_depths.last() == Some(&brace_depth) {
                test_brace_depths.pop();
            }
            brace_depth = brace_depth.saturating_sub(1);
            pending_test = false;
            pending_path_attr = None;
            i += 1;
            continue;
        }

        // `mod <ident>;`
        if matches!(&tokens[i].kind, TokKind::Ident(w) if w == "mod")
            && i + 2 < n
            && tokens[i + 2].kind == TokKind::Punct(';')
        {
            if let TokKind::Ident(ref mod_name) = tokens[i + 1].kind {
                if pending_test || !test_brace_depths.is_empty() {
                    if let Some(ref custom) = pending_path_attr {
                        out.push(parent_dir.join(custom));
                    } else if is_mod_root {
                        out.push(parent_dir.join(format!("{mod_name}.rs")));
                        out.push(parent_dir.join(mod_name).join("mod.rs"));
                    } else {
                        out.push(parent_dir.join(stem).join(format!("{mod_name}.rs")));
                        out.push(parent_dir.join(stem).join(mod_name).join("mod.rs"));
                        out.push(parent_dir.join(format!("{mod_name}.rs")));
                    }
                }
            }
            pending_test = false;
            pending_path_attr = None;
            i += 3;
            continue;
        }

        if tokens[i].kind == TokKind::Punct(';') {
            pending_test = false;
            pending_path_attr = None;
        }
        i += 1;
    }

    out
}

/// Scan all `.rs` files under `<pkg_dir>/src` and check for `<pkg_dir>/build.rs`
/// to build a `CrateCfgSupport` certificate for one workspace crate.
pub fn analyze_crate_cfg_support(
    workspace_root: &Path,
    package_name: &str,
    package_dir: &Path,
) -> Result<CrateCfgSupport, RustFrontendError> {
    let has_build_script = package_dir.join("build.rs").is_file();
    let src_dir = package_dir.join("src");
    let mut rs_files = Vec::new();
    collect_rs_files(&src_dir, &mut rs_files)?;
    for extra_dir in ["examples", "benches"] {
        let d = package_dir.join(extra_dir);
        if d.is_dir() {
            collect_rs_files(&d, &mut rs_files)?;
        }
    }
    rs_files.sort();

    // Share each file's tokens between both scans. A later file may declare
    // an earlier one as test-only, so defer classification until all are read.
    let mut scans = Vec::with_capacity(rs_files.len());
    let mut test_only_files: BTreeSet<PathBuf> = BTreeSet::new();
    for file in &rs_files {
        let text = fs::read_to_string(file).map_err(|source| RustFrontendError::Io {
            path: file.clone(),
            source,
        })?;
        let tokens = lex_rust(&text);
        for child in find_test_only_child_modules(file, &tokens) {
            if let Ok(canon) = child.canonicalize() {
                test_only_files.insert(canon);
            }
            test_only_files.insert(child);
        }
        let rel = file
            .strip_prefix(workspace_root)
            .unwrap_or(file)
            .to_string_lossy()
            .replace('\\', "/");
        scans.push(scan_cfg_tokens(package_name, &rel, &tokens));
    }
    // Also mark any files inside a directory whose `mod.rs` is test-only (e.g. `.../tests/mod.rs`)
    let test_dirs: Vec<PathBuf> = test_only_files
        .iter()
        .filter(|p| p.file_name().and_then(|n| n.to_str()) == Some("mod.rs"))
        .filter_map(|p| p.parent().map(Path::to_path_buf))
        .collect();

    let mut guard_sites = Vec::new();
    let mut opaque_env = BTreeSet::new();
    let mut active_lib = BTreeSet::new();
    let mut negated_lib = BTreeSet::new();
    let mut test_only = BTreeSet::new();

    for (file, (sites, envs)) in rs_files.iter().zip(scans) {
        let canon = file.canonicalize().unwrap_or_else(|_| file.clone());
        let file_is_test_only = test_only_files.contains(file)
            || test_only_files.contains(&canon)
            || test_dirs
                .iter()
                .any(|d| file.starts_with(d) || canon.starts_with(d));

        if !file_is_test_only {
            opaque_env.extend(envs);
        }
        for mut site in sites {
            if file_is_test_only {
                site.is_test_only = true;
            }
            if site.is_test_only {
                test_only.extend(site.features.iter().cloned());
            } else {
                active_lib.extend(site.features.iter().cloned());
                negated_lib.extend(site.negated_features.iter().cloned());
            }
            guard_sites.push(site);
        }
    }

    // Remove features from test_only if they are also used in lib code
    let pure_test_only: Vec<String> = test_only.difference(&active_lib).cloned().collect();

    Ok(CrateCfgSupport {
        package_name: package_name.to_string(),
        source_files_scanned: rs_files.len(),
        has_build_script,
        opaque_env_feature_reads: opaque_env.into_iter().collect(),
        active_lib_features: active_lib.into_iter().collect(),
        negated_lib_features: negated_lib.into_iter().collect(),
        test_only_features: pure_test_only,
        guard_sites,
    })
}

// ============================================================================
// 2. 5-Edge Feature Interference Matrix (FIM)
// ============================================================================

/// Specific reason two active features share an interference edge in the FIM.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum InterferenceReason {
    /// Both features appear in the same `#[cfg]` / `#[cfg_attr]` / `cfg!` predicate.
    CfgCoPredicate { file: String, predicate: String },
    /// Both features guard inside the same AST item (struct/enum/fn/impl).
    SameItemScope { scope_id: String, file: String },
    /// Both features guard `impl Trait for Type` for the same trait and self type.
    TraitCoherence { trait_name: String, self_type: String },
    /// Live `cargo --unit-graph` shows feature unification on a shared non-baseline dependency.
    CargoDependencyUnification {
        shared_crate: String,
        feature_delta: Vec<String>,
    },
    /// Both features mutate Cargo features on the same baseline dependency crate.
    BaselineDependencyMutation {
        baseline_crate: String,
        feature_delta: Vec<String>,
    },
    /// Non-linear Cargo resolution (`U(all) != union U({a})`, e.g. `dep?/feat` weak deps).
    CargoNonLinearActivation { affected_crate: String },
    /// Conservative fail-closed coupling due to `build.rs` or `CARGO_FEATURE_*` env read.
    OpaqueBuildOrEnv { crate_name: String, detail: String },
}

/// One undirected edge in the Feature Interference Matrix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InterferenceEdge {
    pub axis_a: String,
    pub axis_b: String,
    pub reasons: Vec<InterferenceReason>,
}

/// Connected component of mutually interfering active features.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InterferenceComponent {
    pub component_id: String,
    pub axes: Vec<String>,
    pub state_count: usize,
    pub has_negation: bool,
    pub edge_count: usize,
}

/// Observed Cargo baseline dependency mutation triggered by one or more active features.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BaselineDependencyMutation {
    pub crate_id: String,
    pub mutating_axes: Vec<String>,
    pub added_features: Vec<String>,
}

/// Complete, sealed 5-edge Feature Interference Matrix for a Rust workspace (`#185`, `#339`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FeatureInterferenceMatrix {
    pub schema_version: u32,
    pub kind: String,
    pub space_fingerprint: String,
    pub profile: String,
    pub raw_requests_per_profile: usize,
    pub candidate_closures_per_profile: usize,
    /// Features provably referenced in AST `--lib` code or Cargo external deps.
    pub active_axes: Vec<String>,
    /// Declared axes + `--no-default-features` provably dead/forwarding-only.
    pub dead_axes: Vec<String>,
    /// Reduction factor from dead-axis quotient (`2^|dead_axes|`).
    pub dead_axis_reduction_factor: u128,
    /// Size of the effective feature space (`2^|active_axes|`).
    pub effective_space_size: u128,
    /// Active axes appearing under `#[cfg(not(...))]` (non-monotonic).
    pub negated_axes: Vec<String>,
    /// Whether `union(singleton unit graphs) == all_active unit graph` (no weak-dep non-linearity).
    pub cargo_resolution_linear: bool,
    /// Baseline dependency crates whose Cargo features are mutated by optional axes.
    pub baseline_dependency_mutations: Vec<BaselineDependencyMutation>,
    /// Per-crate pre-expansion AST `cfg`-support certificates.
    pub crate_cfg_support: Vec<CrateCfgSupport>,
    /// Canonical interference edges between active axes.
    pub edges: Vec<InterferenceEdge>,
    /// Connected components of the interference graph.
    pub components: Vec<InterferenceComponent>,
    /// Item-level feature footprint (`scope_id -> sorted active axes`).
    pub item_feature_footprints: BTreeMap<String, Vec<String>>,
    /// File-level feature footprint (`rel_file -> sorted active axes`).
    pub file_feature_footprints: BTreeMap<String, Vec<String>>,
    /// Matrix analysis alone NEVER grants proof credit.
    pub proof_status: ProofStatus,
    pub fingerprint: String,
}

type UnitFeatureKey = (String, Vec<String>, String, Option<String>);

/// Summarize a `CargoUnitGraph` into a map `(pkg_id, target_kind, mode, platform) -> features`.
fn unit_feature_map(graph: &CargoUnitGraph) -> BTreeMap<UnitFeatureKey, BTreeSet<String>> {
    let mut map = BTreeMap::new();
    for u in &graph.units {
        let key = (
            u.pkg_id.clone(),
            u.target.kind.clone(),
            u.mode.clone(),
            u.platform.clone(),
        );
        map.entry(key)
            .or_insert_with(BTreeSet::new)
            .extend(u.features.iter().cloned());
    }
    map
}

fn short_pkg_label(pkg_id: &str) -> String {
    pkg_id
        .rsplit_once('#')
        .map(|(_, frag)| frag.to_string())
        .unwrap_or_else(|| pkg_id.to_string())
}

/// Map a crate-local feature name (e.g. `("demo-core", "chrono-04")`) to its
/// canonical active axis in `FeatureSpace`.
///
/// When multiple workspace crates forward the same feature (e.g. `demo-client/chrono-04`
/// forwards to `demo-core/chrono-04`), we canonicalize onto the **leaf effect
/// axis** (the crate that actually references the feature in AST or external deps),
/// so forwarding aliases in wrapper crates are recognized as dead/redundant!
fn canonical_axis_for_local_feature(
    space: &FeatureSpace,
    pkg_name: &str,
    feat_name: &str,
) -> Option<String> {
    let qualified = format!("{pkg_name}/{feat_name}");
    if space.axes.iter().any(|a| a == &qualified) {
        Some(qualified)
    } else {
        None
    }
}

/// Build the complete 5-edge `FeatureInterferenceMatrix` for a Rust workspace.
///
/// When `probe_cargo_unification` is `true`, runs live `cargo --unit-graph` on
/// baseline `∅`, each active singleton `{a}`, and `all-active` to detect Cargo
/// transitive feature unification and weak-dependency non-linearity. These graph
/// requests share one pinned Cargo metadata lookup when any axes are active.
pub fn build_feature_interference_matrix(
    workspace_root: &Path,
    manifest_path: &Path,
    space: &FeatureSpace,
    package_dirs: &BTreeMap<String, PathBuf>,
    profile: &str,
    probe_cargo_unification: bool,
) -> Result<FeatureInterferenceMatrix, RustFrontendError> {
    // 1. Pre-expansion AST `cfg`-support scan of every workspace crate.
    let mut crate_support = Vec::with_capacity(space.packages.len());
    for pkg in &space.packages {
        let dir = package_dirs
            .get(pkg)
            .ok_or_else(|| RustFrontendError::Feature(format!("missing package dir for `{pkg}`")))?;
        crate_support.push(analyze_crate_cfg_support(workspace_root, pkg, dir)?);
    }

    // 2. Identify active axes = (AST `--lib` referenced axes) ∪ (Cargo external-switch axes)
    //    ∪ (all axes of any crate with build.rs or opaque CARGO_FEATURE_* env reads).
    let mut active_set: BTreeSet<String> = space.external_axes.iter().cloned().collect();
    let mut negated_set: BTreeSet<String> = BTreeSet::new();
    let mut opaque_crates: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for cs in &crate_support {
        if cs.has_build_script {
            opaque_crates
                .entry(cs.package_name.clone())
                .or_default()
                .push("crate contains build.rs".to_string());
        }
        for env_read in &cs.opaque_env_feature_reads {
            opaque_crates
                .entry(cs.package_name.clone())
                .or_default()
                .push(format!("opaque env read: {env_read}"));
        }
        for f in &cs.active_lib_features {
            if let Some(axis) = canonical_axis_for_local_feature(space, &cs.package_name, f) {
                active_set.insert(axis);
            }
        }
        for f in &cs.negated_lib_features {
            if let Some(axis) = canonical_axis_for_local_feature(space, &cs.package_name, f) {
                negated_set.insert(axis);
            }
        }
    }

    // Any crate with build.rs or opaque env reads conservatively activates all its declared axes.
    for opaque_pkg in opaque_crates.keys() {
        let prefix = format!("{opaque_pkg}/");
        for axis in &space.axes {
            if axis.starts_with(&prefix) {
                active_set.insert(axis.clone());
            }
        }
    }

    // Dead axes = declared stable axes NOT in `active_set`, PLUS `--no-default-features`
    // if no `/default` axis activates anything in `active_set`.
    let mut dead_axes: Vec<String> = space
        .axes
        .iter()
        .filter(|a| !active_set.contains(*a))
        .cloned()
        .collect();
    let defaults_affect_active = space.axes.iter().any(|axis| {
        axis.ends_with("/default")
            && space
                .implications
                .get(axis)
                .is_some_and(|imp| imp.iter().any(|t| active_set.contains(t)))
    });
    if !defaults_affect_active {
        dead_axes.push("--no-default-features".to_string());
    }
    dead_axes.sort();

    let active_axes: Vec<String> = active_set.iter().cloned().collect();

    // 3. Collect interference edges (map canonical pair (a < b) -> BTreeSet<InterferenceReason>).
    let mut edge_map: BTreeMap<(String, String), BTreeSet<InterferenceReason>> = BTreeMap::new();
    let mut add_edge = |a: &str, b: &str, reason: InterferenceReason| {
        if a == b || !active_set.contains(a) || !active_set.contains(b) {
            return;
        }
        let pair = if a < b {
            (a.to_string(), b.to_string())
        } else {
            (b.to_string(), a.to_string())
        };
        edge_map.entry(pair).or_default().insert(reason);
    };

    // Edge type 5 (conservative): opaque crates couple all of their axes.
    for (opaque_pkg, reasons) in &opaque_crates {
        let prefix = format!("{opaque_pkg}/");
        let pkg_axes: Vec<String> = active_axes
            .iter()
            .filter(|a| a.starts_with(&prefix))
            .cloned()
            .collect();
        let detail = reasons.join("; ");
        for i in 0..pkg_axes.len() {
            for j in (i + 1)..pkg_axes.len() {
                add_edge(
                    &pkg_axes[i],
                    &pkg_axes[j],
                    InterferenceReason::OpaqueBuildOrEnv {
                        crate_name: opaque_pkg.clone(),
                        detail: detail.clone(),
                    },
                );
            }
        }
    }

    // Track per-scope, per-file, and per-trait-head footprints across AST guard sites.
    let mut scope_to_axes: BTreeMap<String, (String, BTreeSet<String>)> = BTreeMap::new();
    let mut file_to_axes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut trait_to_axes: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();

    for cs in &crate_support {
        for site in &cs.guard_sites {
            if site.is_test_only {
                continue;
            }
            let site_axes: Vec<String> = site
                .features
                .iter()
                .filter_map(|f| canonical_axis_for_local_feature(space, &cs.package_name, f))
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();

            // Edge type 1: Boolean `cfg` co-predicate
            if site_axes.len() > 1 {
                for i in 0..site_axes.len() {
                    for j in (i + 1)..site_axes.len() {
                        add_edge(
                            &site_axes[i],
                            &site_axes[j],
                            InterferenceReason::CfgCoPredicate {
                                file: site.file.clone(),
                                predicate: site.predicate.clone(),
                            },
                        );
                    }
                }
            }

            // Accumulate item-scope & file footprints
            let entry = scope_to_axes
                .entry(site.scope_id.clone())
                .or_insert_with(|| (site.file.clone(), BTreeSet::new()));
            entry.1.extend(site_axes.iter().cloned());

            file_to_axes
                .entry(site.file.clone())
                .or_default()
                .extend(site_axes.iter().cloned());

            if let Some((ref tr, ref ty)) = site.trait_impl_head {
                trait_to_axes
                    .entry((tr.clone(), ty.clone()))
                    .or_default()
                    .extend(site_axes.iter().cloned());
            }
        }
    }

    // Edge type 2: Same-item AST scope interference
    for (scope_id, (file, axes)) in &scope_to_axes {
        let list: Vec<&String> = axes.iter().collect();
        for i in 0..list.len() {
            for j in (i + 1)..list.len() {
                add_edge(
                    list[i],
                    list[j],
                    InterferenceReason::SameItemScope {
                        scope_id: scope_id.clone(),
                        file: file.clone(),
                    },
                );
            }
        }
    }

    // Edge type 3: Trait-coherence interference
    for ((trait_name, self_type), axes) in &trait_to_axes {
        let list: Vec<&String> = axes.iter().collect();
        for i in 0..list.len() {
            for j in (i + 1)..list.len() {
                add_edge(
                    list[i],
                    list[j],
                    InterferenceReason::TraitCoherence {
                        trait_name: trait_name.clone(),
                        self_type: self_type.clone(),
                    },
                );
            }
        }
    }

    // Edge type 4: Live Cargo `--unit-graph` transitive dependency feature-unification
    let mut cargo_resolution_linear = true;
    let mut baseline_mutations_map: BTreeMap<String, (BTreeSet<String>, BTreeSet<String>)> =
        BTreeMap::new();

    if probe_cargo_unification && !active_axes.is_empty() {
        let mut probe = feature_probe(manifest_path, &space.packages, profile, None);
        let base_graph = probe(&[], false)?;
        let base_map = unit_feature_map(&base_graph);

        let mut single_maps = Vec::with_capacity(active_axes.len());
        for axis in &active_axes {
            let g = probe(std::slice::from_ref(axis), false)?;
            single_maps.push((axis.clone(), unit_feature_map(&g)));
        }

        let all_graph = probe(&active_axes, false)?;
        let all_map = unit_feature_map(&all_graph);

        // 4a. Check linearity: union(singletons) == all_active
        let mut union_map = base_map.clone();
        for (_, smap) in &single_maps {
            for (k, feats) in smap {
                union_map
                    .entry(k.clone())
                    .or_default()
                    .extend(feats.iter().cloned());
            }
        }
        for (k, all_feats) in &all_map {
            if k.0.starts_with("path+") {
                continue;
            }
            let union_feats = union_map.get(k);
            if union_feats != Some(all_feats) {
                cargo_resolution_linear = false;
                let crate_lbl = short_pkg_label(&k.0);
                // Conservatively couple all active axes when non-linear weak-dep activation occurs
                for i in 0..active_axes.len() {
                    for j in (i + 1)..active_axes.len() {
                        add_edge(
                            &active_axes[i],
                            &active_axes[j],
                            InterferenceReason::CargoNonLinearActivation {
                                affected_crate: crate_lbl.clone(),
                            },
                        );
                    }
                }
            }
        }

        // 4b. Detect baseline dependency mutations (existing external crate gains features)
        for (axis, smap) in &single_maps {
            for (k, base_feats) in &base_map {
                if k.0.starts_with("path+") {
                    continue;
                }
                if let Some(s_feats) = smap.get(k) {
                    let delta: BTreeSet<String> = s_feats.difference(base_feats).cloned().collect();
                    if !delta.is_empty() {
                        let lbl = short_pkg_label(&k.0);
                        let entry = baseline_mutations_map.entry(lbl).or_default();
                        entry.0.insert(axis.clone());
                        entry.1.extend(delta);
                    }
                }
            }
        }
        // Any two features mutating the SAME baseline crate share an edge
        for (crate_id, (axes, added_feats)) in &baseline_mutations_map {
            let list: Vec<&String> = axes.iter().collect();
            let delta_vec: Vec<String> = added_feats.iter().cloned().collect();
            for i in 0..list.len() {
                for j in (i + 1)..list.len() {
                    add_edge(
                        list[i],
                        list[j],
                        InterferenceReason::BaselineDependencyMutation {
                            baseline_crate: crate_id.clone(),
                            feature_delta: delta_vec.clone(),
                        },
                    );
                }
            }
        }

        // 4c. Detect pairwise non-baseline crate unification (shared optional dep whose
        //     feature set differs between singleton A and singleton B)
        for i in 0..single_maps.len() {
            for j in (i + 1)..single_maps.len() {
                let (ref axis_a, ref map_a) = single_maps[i];
                let (ref axis_b, ref map_b) = single_maps[j];
                for (k, feats_a) in map_a {
                    if k.0.starts_with("path+") || base_map.contains_key(k) {
                        continue;
                    }
                    if let Some(feats_b) = map_b.get(k) {
                        if feats_a != feats_b {
                            let delta: Vec<String> = feats_a
                                .symmetric_difference(feats_b)
                                .cloned()
                                .collect();
                            add_edge(
                                axis_a,
                                axis_b,
                                InterferenceReason::CargoDependencyUnification {
                                    shared_crate: short_pkg_label(&k.0),
                                    feature_delta: delta,
                                },
                            );
                        }
                    }
                }
            }
        }
    }

    // 4. Connected components of G = (active_axes, edge_map)
    let mut adj: BTreeMap<String, BTreeSet<String>> = active_axes
        .iter()
        .map(|a| (a.clone(), BTreeSet::new()))
        .collect();
    for (a, b) in edge_map.keys() {
        adj.entry(a.clone()).or_default().insert(b.clone());
        adj.entry(b.clone()).or_default().insert(a.clone());
    }

    let mut visited = BTreeSet::new();
    let mut components = Vec::new();
    for start in &active_axes {
        if !visited.insert(start.clone()) {
            continue;
        }
        let mut comp_axes = Vec::new();
        let mut q = VecDeque::new();
        q.push_back(start.clone());
        while let Some(u) = q.pop_front() {
            comp_axes.push(u.clone());
            if let Some(neighbors) = adj.get(&u) {
                for v in neighbors {
                    if visited.insert(v.clone()) {
                        q.push_back(v.clone());
                    }
                }
            }
        }
        comp_axes.sort();
        let comp_set: BTreeSet<&str> = comp_axes.iter().map(String::as_str).collect();
        let edge_count = edge_map
            .keys()
            .filter(|(a, b)| comp_set.contains(a.as_str()) && comp_set.contains(b.as_str()))
            .count();
        let has_negation = comp_axes.iter().any(|a| negated_set.contains(a));
        let state_count = 1usize.checked_shl(comp_axes.len() as u32).unwrap_or(usize::MAX);
        let component_id = format!("C{}", components.len() + 1);
        components.push(InterferenceComponent {
            component_id,
            axes: comp_axes,
            state_count,
            has_negation,
            edge_count,
        });
    }

    let edges: Vec<InterferenceEdge> = edge_map
        .into_iter()
        .map(|((axis_a, axis_b), reasons)| InterferenceEdge {
            axis_a,
            axis_b,
            reasons: reasons.into_iter().collect(),
        })
        .collect();

    let baseline_dependency_mutations: Vec<BaselineDependencyMutation> = baseline_mutations_map
        .into_iter()
        .map(|(crate_id, (axes, feats))| BaselineDependencyMutation {
            crate_id,
            mutating_axes: axes.into_iter().collect(),
            added_features: feats.into_iter().collect(),
        })
        .collect();

    let item_feature_footprints: BTreeMap<String, Vec<String>> = scope_to_axes
        .into_iter()
        .filter(|(_, (_, axes))| !axes.is_empty())
        .map(|(k, (_, axes))| (k, axes.into_iter().collect()))
        .collect();

    let file_feature_footprints: BTreeMap<String, Vec<String>> = file_to_axes
        .into_iter()
        .filter(|(_, axes)| !axes.is_empty())
        .map(|(k, axes)| (k, axes.into_iter().collect()))
        .collect();

    let dead_axis_reduction_factor = 1u128
        .checked_shl(dead_axes.len() as u32)
        .unwrap_or(u128::MAX);
    let effective_space_size = 1u128
        .checked_shl(active_axes.len() as u32)
        .unwrap_or(u128::MAX);

    let mut fim = FeatureInterferenceMatrix {
        schema_version: FIM_SCHEMA_VERSION,
        kind: FIM_KIND.to_string(),
        space_fingerprint: space.fingerprint.clone(),
        profile: profile.to_string(),
        raw_requests_per_profile: space.requests,
        candidate_closures_per_profile: space.candidate_classes,
        active_axes,
        dead_axes,
        dead_axis_reduction_factor,
        effective_space_size,
        negated_axes: negated_set.into_iter().collect(),
        cargo_resolution_linear,
        baseline_dependency_mutations,
        crate_cfg_support: crate_support,
        edges,
        components,
        item_feature_footprints,
        file_feature_footprints,
        proof_status: ProofStatus::Unproved,
        fingerprint: String::new(),
    };
    fim.fingerprint = canonical_json_sha256(&fim)?;
    Ok(fim)
}

// ============================================================================
// 3. FIM-Driven Build-Plan & Coverage Calculator
// ============================================================================

/// One planned Cargo build configuration generated from the FIM and `contracts.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlannedFeatureBuild {
    pub label: String,
    pub role: String,
    pub request: FeatureRequest,
    pub component_ids: Vec<String>,
}

/// Complete FIM-derived feature verification plan with exact coverage accounting.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FeatureBuildPlan {
    pub schema_version: u32,
    pub kind: String,
    pub fim_fingerprint: String,
    pub profile: String,
    pub strategy: FeatureStrategy,
    pub equivalence_mode: FeatureEquivalenceMode,
    pub raw_space_size: usize,
    pub effective_space_size: u128,
    pub dead_axes_eliminated: usize,
    pub component_states_total: usize,
    pub component_states_planned: usize,
    pub planned_builds: Vec<PlannedFeatureBuild>,
    /// Raw Cargo requests omitted by selection, before proving any equivalence.
    /// Includes the defaults bit and axes the interference analysis set aside.
    pub unplanned_raw_requests: usize,
    /// True iff the planned builds cover 100% of every FIM component's truth table
    /// (or the consumer's exact pinned slice in `UserPinned` mode).
    pub mathematically_complete_for_strategy: bool,
    pub unexamined_component_states: usize,
    pub proof_status: ProofStatus,
    pub fingerprint: String,
}

/// Compute a deterministic, fail-closed build plan from a `FeatureInterferenceMatrix`
/// and `FeaturesConfig` (plus optional `UsageConfig` override).
pub fn plan_feature_builds(
    fim: &FeatureInterferenceMatrix,
    cfg: &FeaturesConfig,
    usage: Option<&UsageConfig>,
) -> Result<FeatureBuildPlan, RustFrontendError> {
    // If `[usage]` pins features, override strategy to `UserPinned`.
    let effective_strategy = match usage {
        Some(u) if u.pin_features => FeatureStrategy::UserPinned,
        _ => cfg.strategy,
    };

    let mut builds: Vec<PlannedFeatureBuild> = Vec::new();
    let mut seen_requests: BTreeSet<FeatureRequest> = BTreeSet::new();
    let mut push_unique = |label: String, role: &str, req: FeatureRequest, comps: Vec<String>| {
        if seen_requests.insert(req.clone()) {
            builds.push(PlannedFeatureBuild {
                label,
                role: role.to_string(),
                request: req,
                component_ids: comps,
            });
        }
    };

    let component_states_total: usize = fim.components.iter().map(|c| c.state_count).sum();
    let component_states_planned: usize;
    let mathematically_complete: bool;

    match effective_strategy {
        FeatureStrategy::UserPinned => {
            let (defaults, feats, label) = match usage {
                Some(u) if u.pin_features => (
                    !u.no_default_features,
                    u.features.clone(),
                    u.consumer_name
                        .clone()
                        .unwrap_or_else(|| "user-pinned".to_string()),
                ),
                _ => (
                    !cfg.no_default_features,
                    cfg.selected.clone(),
                    "user-pinned".to_string(),
                ),
            };
            push_unique(
                label,
                "user-pinned",
                FeatureRequest::canonical(defaults, feats),
                vec!["user-pinned".to_string()],
            );
            component_states_planned = 1;
            mathematically_complete = true;
        }
        FeatureStrategy::InterferenceComponents => {
            for comp in &fim.components {
                if comp.axes.len() > cfg.max_component_size {
                    return Err(RustFrontendError::Feature(format!(
                        "interference component {} has {} coupled features ({:?}), exceeding max_component_size={}",
                        comp.component_id,
                        comp.axes.len(),
                        comp.axes,
                        cfg.max_component_size
                    )));
                }
            }
            // Baseline (∅ with --no-default-features) + default spelling check
            push_unique(
                "baseline-empty".to_string(),
                "baseline",
                FeatureRequest::canonical(false, []),
                fim.components
                    .iter()
                    .map(|c| c.component_id.clone())
                    .collect(),
            );
            push_unique(
                "default".to_string(),
                "default-alias-check",
                FeatureRequest::canonical(true, []),
                vec![],
            );

            // Every non-empty truth assignment of every connected component
            for comp in &fim.components {
                let k = comp.axes.len();
                for mask in 1..(1usize << k) {
                    let selected: Vec<String> = (0..k)
                        .filter(|bit| (mask & (1usize << bit)) != 0)
                        .map(|bit| comp.axes[bit].clone())
                        .collect();
                    let short_names: Vec<String> = selected
                        .iter()
                        .map(|s| s.split('/').next_back().unwrap_or(s).to_string())
                        .collect();
                    let label = format!("{}:{}", comp.component_id, short_names.join("+"));
                    push_unique(
                        label,
                        "component-state",
                        FeatureRequest::canonical(false, selected),
                        vec![comp.component_id.clone()],
                    );
                }
            }

            // Global coherence / integration witness (`all-active`)
            if !fim.active_axes.is_empty() {
                push_unique(
                    "all-active".to_string(),
                    "global-coherence",
                    FeatureRequest::canonical(false, fim.active_axes.iter().cloned()),
                    fim.components
                        .iter()
                        .map(|c| c.component_id.clone())
                        .collect(),
                );
            }

            component_states_planned = component_states_total;
            mathematically_complete = true;
        }
        FeatureStrategy::PerCrateExhaustive => {
            // Group active axes by crate prefix and exhaustively enumerate each crate
            let mut by_crate: BTreeMap<String, Vec<String>> = BTreeMap::new();
            for axis in &fim.active_axes {
                let pkg = axis.split('/').next().unwrap_or(axis).to_string();
                by_crate.entry(pkg).or_default().push(axis.clone());
            }
            push_unique(
                "baseline-empty".to_string(),
                "baseline",
                FeatureRequest::canonical(false, []),
                vec![],
            );
            for (pkg, axes) in &by_crate {
                if axes.len() > cfg.max_component_size {
                    return Err(RustFrontendError::Feature(format!(
                        "crate `{pkg}` has {} active features, exceeding max_component_size={}",
                        axes.len(),
                        cfg.max_component_size
                    )));
                }
                for mask in 1..(1usize << axes.len()) {
                    let selected: Vec<String> = (0..axes.len())
                        .filter(|b| (mask & (1usize << b)) != 0)
                        .map(|b| axes[b].clone())
                        .collect();
                    push_unique(
                        format!("{pkg}:mask-{mask}"),
                        "per-crate-state",
                        FeatureRequest::canonical(false, selected),
                        vec![pkg.clone()],
                    );
                }
            }
            if !fim.active_axes.is_empty() {
                push_unique(
                    "all-active".to_string(),
                    "global-coherence",
                    FeatureRequest::canonical(false, fim.active_axes.iter().cloned()),
                    vec![],
                );
            }
            component_states_planned = component_states_total;
            // Per-crate exhaustive is complete only if no cross-crate interference edges exist
            let has_cross_crate_edge = fim.edges.iter().any(|e| {
                e.axis_a.split('/').next() != e.axis_b.split('/').next()
            });
            mathematically_complete = !has_cross_crate_edge;
        }
        FeatureStrategy::Exhaustive => {
            if fim.active_axes.len() > 20 || fim.effective_space_size > cfg.max_builds_per_profile as u128 {
                return Err(RustFrontendError::Feature(format!(
                    "exhaustive strategy requires {} builds (2^{}), exceeding max_builds_per_profile={}",
                    fim.effective_space_size,
                    fim.active_axes.len(),
                    cfg.max_builds_per_profile
                )));
            }
            let total = fim.effective_space_size as usize;
            for mask in 0..total {
                let selected: Vec<String> = (0..fim.active_axes.len())
                    .filter(|b| (mask & (1usize << b)) != 0)
                    .map(|b| fim.active_axes[b].clone())
                    .collect();
                push_unique(
                    format!("exhaustive-{mask}"),
                    "exhaustive-state",
                    FeatureRequest::canonical(false, selected),
                    vec![],
                );
            }
            component_states_planned = component_states_total;
            mathematically_complete = true;
        }
        FeatureStrategy::TWise => {
            // Greedy deterministic pairwise (t=2) covering array over active_axes.
            // Honestly marks `mathematically_complete = false` whenever any component has size > t.
            let t = cfg.t_wise_strength.unwrap_or(2);
            let k = fim.active_axes.len();
            push_unique(
                "twise-empty".to_string(),
                "t-wise",
                FeatureRequest::canonical(false, []),
                vec![],
            );
            if k > 0 {
                push_unique(
                    "twise-all".to_string(),
                    "t-wise",
                    FeatureRequest::canonical(false, fim.active_axes.iter().cloned()),
                    vec![],
                );
                // Cover all (0,1) and (1,0) pairs via binary bit-column balancing + singletons
                let mut bit_pos = 0usize;
                while (1usize << bit_pos) < k.max(2) {
                    let evens: Vec<String> = (0..k)
                        .filter(|i| ((i >> bit_pos) & 1) == 0)
                        .map(|i| fim.active_axes[i].clone())
                        .collect();
                    let odds: Vec<String> = (0..k)
                        .filter(|i| ((i >> bit_pos) & 1) == 1)
                        .map(|i| fim.active_axes[i].clone())
                        .collect();
                    if !evens.is_empty() {
                        push_unique(
                            format!("twise-b{bit_pos}-0"),
                            "t-wise",
                            FeatureRequest::canonical(false, evens),
                            vec![],
                        );
                    }
                    if !odds.is_empty() {
                        push_unique(
                            format!("twise-b{bit_pos}-1"),
                            "t-wise",
                            FeatureRequest::canonical(false, odds),
                            vec![],
                        );
                    }
                    bit_pos += 1;
                }
            }
            let max_comp = fim
                .components
                .iter()
                .map(|c| c.axes.len())
                .max()
                .unwrap_or(0);
            mathematically_complete = max_comp <= t;
            component_states_planned = if mathematically_complete {
                component_states_total
            } else {
                fim.components
                    .iter()
                    .map(|c| c.state_count.min(1usize << t.min(c.axes.len())))
                    .sum()
            };
        }
        FeatureStrategy::Explicit => {
            push_unique(
                "explicit-selected".to_string(),
                "explicit",
                FeatureRequest::canonical(!cfg.no_default_features, cfg.selected.iter().cloned()),
                vec![],
            );
            component_states_planned = 1.min(component_states_total);
            mathematically_complete = fim.active_axes.is_empty();
        }
    }

    if builds.len() > cfg.max_builds_per_profile {
        return Err(RustFrontendError::Feature(format!(
            "planned {} builds for strategy `{}` which exceeds features.max_builds_per_profile={}",
            builds.len(),
            effective_strategy,
            cfg.max_builds_per_profile
        )));
    }

    let unexamined_component_states = component_states_total.saturating_sub(component_states_planned);

    let mut plan = FeatureBuildPlan {
        schema_version: 1,
        kind: BUILD_PLAN_KIND.to_string(),
        fim_fingerprint: fim.fingerprint.clone(),
        profile: fim.profile.clone(),
        strategy: effective_strategy,
        equivalence_mode: cfg.equivalence_mode,
        raw_space_size: fim.raw_requests_per_profile,
        effective_space_size: fim.effective_space_size,
        dead_axes_eliminated: fim.dead_axes.len(),
        component_states_total,
        component_states_planned,
        unplanned_raw_requests: fim.raw_requests_per_profile.checked_sub(builds.len())
            .ok_or_else(|| RustFrontendError::Feature(
                "distinct planned requests exceed the raw Cargo feature space".into(),
            ))?,
        planned_builds: builds,
        mathematically_complete_for_strategy: mathematically_complete,
        unexamined_component_states,
        proof_status: ProofStatus::Unproved,
        fingerprint: String::new(),
    };
    plan.fingerprint = canonical_json_sha256(&plan)?;
    Ok(plan)
}

// ============================================================================
// 4. User-Specific Verification Shrinking (`UsageSlice`)
// ============================================================================

/// Consumer-scoped verification shrink report produced by intersecting a user's
/// pinned feature set and API entrypoints against the live `ProfileCoverage`
/// `DependencyGraph` and `FeatureInterferenceMatrix`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct UsageVerificationSlice {
    pub schema_version: u32,
    pub kind: String,
    pub consumer_name: String,
    pub profile: String,
    pub pin_features: bool,
    pub requested_features: FeatureRequest,
    pub entrypoints_requested: Vec<String>,
    pub matched_entrypoint_roots: Vec<String>,
    /// Feature-space shrinkage
    pub original_raw_feature_configs: usize,
    pub original_effective_feature_configs: u128,
    pub shrunk_feature_configs: u128,
    pub relevant_active_axes: Vec<String>,
    pub pruned_irrelevant_axes: Vec<String>,
    /// Code & obligation shrinkage
    pub total_workspace_definitions: usize,
    pub reachable_definitions_count: usize,
    pub definition_shrink_percent: f64,
    pub total_workspace_instances: usize,
    pub reachable_instances_count: usize,
    pub instance_shrink_percent: f64,
    pub total_workspace_boundaries: usize,
    pub reachable_boundaries_count: usize,
    pub boundary_shrink_percent: f64,
    pub reachable_crates: Vec<String>,
    pub reachable_definition_names: Vec<String>,
    pub reachable_boundary_edges: Vec<(String, String)>,
    /// Usage slicing narrows scope; it NEVER grants proof credit on its own.
    pub proof_status: ProofStatus,
    pub fingerprint: String,
}

/// Match a user entrypoint selector against a symbol qualified name.
/// Supports exact matches (`"demo_client::session::Session::query_unpaged"`)
/// and trailing `*` prefix wildcards (`"demo_client::session::Session::query*"`).
fn entrypoint_matches(pattern: &str, qualified_name: &str) -> bool {
    if let Some(prefix) = pattern.strip_suffix('*') {
        qualified_name.starts_with(prefix)
    } else {
        qualified_name == pattern
    }
}

/// Parse a downstream consumer's `Cargo.toml` to extract the features it enables
/// on one or more target library crates (`target_crates`).
pub fn extract_consumer_features_from_manifest(
    consumer_manifest: &Path,
    target_crates: &[String],
) -> Result<(bool, Vec<String>), RustFrontendError> {
    let text = fs::read_to_string(consumer_manifest).map_err(|source| RustFrontendError::Io {
        path: consumer_manifest.to_path_buf(),
        source,
    })?;
    let doc: toml::Table = toml::from_str(&text)
        .map_err(|e| RustFrontendError::Feature(format!("parse consumer Cargo.toml: {e}")))?;

    let mut defaults = true;
    let mut features = BTreeSet::new();
    let mut found_any = false;

    for section in ["dependencies", "workspace.dependencies"] {
        let tbl = if section == "dependencies" {
            doc.get("dependencies").and_then(toml::Value::as_table)
        } else {
            doc.get("workspace")
                .and_then(toml::Value::as_table)
                .and_then(|w| w.get("dependencies"))
                .and_then(toml::Value::as_table)
        };
        let Some(deps) = tbl else { continue };
        for (dep_key, spec) in deps {
            let pkg_name = spec
                .as_table()
                .and_then(|t| t.get("package"))
                .and_then(toml::Value::as_str)
                .unwrap_or(dep_key.as_str());
            if !target_crates.iter().any(|c| c == pkg_name) {
                continue;
            }
            found_any = true;
            if let Some(t) = spec.as_table() {
                if let Some(df) = t.get("default-features").and_then(toml::Value::as_bool) {
                    defaults = defaults && df;
                }
                if let Some(arr) = t.get("features").and_then(toml::Value::as_array) {
                    for f in arr.iter().filter_map(toml::Value::as_str) {
                        features.insert(format!("{pkg_name}/{f}"));
                    }
                }
            }
        }
    }

    if !found_any {
        return Err(RustFrontendError::Feature(format!(
            "consumer manifest `{}` does not declare any dependency in {:?}",
            consumer_manifest.display(),
            target_crates
        )));
    }
    Ok((defaults, features.into_iter().collect()))
}

/// Shrink verification obligations (both feature space and call-graph / boundary
/// surface) to a specific user/consumer's feature set and API entrypoints.
///
/// Fails closed if any declared entrypoint matches zero public roots/definitions.
pub fn shrink_verification_for_usage(
    profile: &ProfileCoverage,
    fim: &FeatureInterferenceMatrix,
    usage: &UsageConfig,
) -> Result<UsageVerificationSlice, RustFrontendError> {
    let graph = DependencyGraph::from_profile(profile)?;

    // 1. Resolve starting roots from `usage.entrypoints` (or `usage.crates` if entrypoints empty)
    let mut matched_root_ids: BTreeSet<String> = BTreeSet::new();
    let mut matched_root_names: BTreeSet<String> = BTreeSet::new();

    if !usage.entrypoints.is_empty() {
        for pat in &usage.entrypoints {
            let mut pat_matched = false;
            for (def_id, def) in &profile.definitions {
                if entrypoint_matches(pat, &def.name) {
                    // Prefer public roots when available, or allow direct definition root
                    matched_root_ids.insert(def_id.clone());
                    matched_root_names.insert(def.name.clone());
                    pat_matched = true;
                }
            }
            if !pat_matched {
                return Err(RustFrontendError::Feature(format!(
                    "usage entrypoint `{pat}` matched 0 definitions in profile `{}`",
                    profile.id
                )));
            }
        }
    } else if !usage.crates.is_empty() {
        let wanted: BTreeSet<String> = usage
            .crates
            .iter()
            .map(|c| c.replace('-', "_"))
            .collect();
        for root_id in &graph.roots {
            if let Some(def) = profile.definitions.get(root_id) {
                let crate_prefix = def.name.split("::").next().unwrap_or("");
                if wanted.contains(crate_prefix) {
                    matched_root_ids.insert(root_id.clone());
                    matched_root_names.insert(def.name.clone());
                }
            }
        }
        if matched_root_ids.is_empty() {
            return Err(RustFrontendError::Feature(format!(
                "usage.crates {:?} matched 0 public roots in profile `{}`",
                usage.crates, profile.id
            )));
        }
    } else {
        // Whole-workspace public roots
        for root_id in &graph.roots {
            matched_root_ids.insert(root_id.clone());
            if let Some(def) = profile.definitions.get(root_id) {
                matched_root_names.insert(def.name.clone());
            }
        }
    }

    // 2. Transitive call-graph closure from matched roots.
    //    When `usage.crates` is non-empty, restrict workspace-definition traversal to those
    //    crates so downstream wrapper crates (e.g. `demo_client` implementing a trait from
    //    `demo_core`) do not pull upward into a `demo_core`-only consumer slice.
    let allowed_crate_prefixes: Option<BTreeSet<String>> = if usage.crates.is_empty() {
        None
    } else {
        Some(
            usage
                .crates
                .iter()
                .map(|c| c.replace('-', "_"))
                .collect(),
        )
    };
    let node_allowed = |node_id: &str| -> bool {
        let Some(ref allowed) = allowed_crate_prefixes else {
            return true;
        };
        if let Some(def) = profile.definitions.get(node_id) {
            let prefix = def.name.split("::").next().unwrap_or("");
            allowed.contains(prefix)
        } else if let Some(inst) = profile.instances.get(node_id) {
            let unit_crate = profile
                .invocations
                .get(&inst.unit)
                .map(|inv| inv.crate_name.as_str())
                .unwrap_or("");
            allowed.contains(unit_crate)
        } else {
            true
        }
    };

    let mut reachable_nodes = matched_root_ids.clone();
    let mut pending: Vec<String> = matched_root_ids.iter().cloned().collect();
    while let Some(node) = pending.pop() {
        if let Some(neighbors) = graph.edges.get(&node) {
            for next in neighbors {
                if node_allowed(next) && reachable_nodes.insert(next.clone()) {
                    pending.push(next.clone());
                }
            }
        }
    }

    let mut reachable_defs = BTreeSet::new();
    let mut reachable_insts = 0usize;
    let mut reachable_crates = BTreeSet::new();
    let mut reachable_boundaries: BTreeSet<(String, String)> = BTreeSet::new();

    for node in &reachable_nodes {
        if let Some(def) = profile.definitions.get(node) {
            reachable_defs.insert(def.name.clone());
            if let Some(crate_prefix) = def.name.split("::").next() {
                reachable_crates.insert(crate_prefix.replace('_', "-"));
            }
        } else if profile.instances.contains_key(node) {
            reachable_insts += 1;
        }
        if let Some(b_edges) = graph.boundaries.get(node) {
            reachable_boundaries.extend(b_edges.iter().cloned());
        }
    }

    let mut total_boundaries_set: BTreeSet<(String, String)> = BTreeSet::new();
    for b_edges in graph.boundaries.values() {
        total_boundaries_set.extend(b_edges.iter().cloned());
    }

    // 3. Feature-space shrinkage:
    //    - If `pin_features`: collapses to 1 config (`requested_features`).
    //    - If `!pin_features`: prune any active axis whose AST crate/module footprint
    //      never intersects `reachable_crates` and `reachable_defs`!
    let requested = FeatureRequest::canonical(!usage.no_default_features, usage.features.clone());
    let (shrunk_feature_configs, relevant_active_axes, pruned_irrelevant_axes) =
        if usage.pin_features {
            let active_req: BTreeSet<&str> = requested.features.iter().map(String::as_str).collect();
            let relevant: Vec<String> = fim
                .active_axes
                .iter()
                .filter(|a| active_req.contains(a.as_str()))
                .cloned()
                .collect();
            let pruned: Vec<String> = fim
                .active_axes
                .iter()
                .filter(|a| !active_req.contains(a.as_str()))
                .cloned()
                .collect();
            (1u128, relevant, pruned)
        } else {
            // Determine which active axes touch any reachable crate/module/item
            let mut relevant_set = BTreeSet::new();
            for (scope_id, axes) in &fim.item_feature_footprints {
                // `scope_id` begins with `<pkg>::<rel_file>...`
                let pkg = scope_id.split("::").next().unwrap_or("");
                if !reachable_crates.contains(pkg) {
                    continue;
                }
                // Check if the file's module stem or item name overlaps any reachable definition
                let item_tail = scope_id.rsplit("::").next().unwrap_or("");
                let item_ident = item_tail.split(':').nth(1).unwrap_or(item_tail);
                let hits_reachable = reachable_defs.iter().any(|d| {
                    let pkg_norm = pkg.replace('-', "_");
                    d.starts_with(&format!("{pkg_norm}::"))
                        && (item_ident.is_empty() || d.contains(item_ident))
                });
                if hits_reachable {
                    relevant_set.extend(axes.iter().cloned());
                }
            }
            // Close under FIM interference edges so coupled features stay together soundly,
            // respecting `usage.crates` when the consumer only compiles a subset of workspace crates.
            let axis_in_crate_scope = |axis: &str| -> bool {
                if usage.crates.is_empty() {
                    return true;
                }
                let pkg = axis.split('/').next().unwrap_or(axis);
                usage.crates.iter().any(|c| c == pkg)
            };
            let mut changed = true;
            while changed {
                changed = false;
                for edge in &fim.edges {
                    if relevant_set.contains(&edge.axis_a)
                        && axis_in_crate_scope(&edge.axis_b)
                        && relevant_set.insert(edge.axis_b.clone())
                    {
                        changed = true;
                    }
                    if relevant_set.contains(&edge.axis_b)
                        && axis_in_crate_scope(&edge.axis_a)
                        && relevant_set.insert(edge.axis_a.clone())
                    {
                        changed = true;
                    }
                }
            }
            let relevant: Vec<String> = relevant_set.iter().cloned().collect();
            let pruned: Vec<String> = fim
                .active_axes
                .iter()
                .filter(|a| !relevant_set.contains(*a))
                .cloned()
                .collect();
            let configs = 1u128.checked_shl(relevant.len() as u32).unwrap_or(u128::MAX);
            (configs, relevant, pruned)
        };

    let pct = |kept: usize, total: usize| -> f64 {
        if total == 0 {
            0.0
        } else {
            let shrunk = total.saturating_sub(kept) as f64 / total as f64 * 100.0;
            (shrunk * 100.0).round() / 100.0
        }
    };

    let total_defs = profile.definitions.len();
    let total_insts = profile.instances.len();
    let total_bounds = total_boundaries_set.len();
    let kept_defs = reachable_defs.len();
    let kept_bounds = reachable_boundaries.len();

    let mut slice = UsageVerificationSlice {
        schema_version: 1,
        kind: USAGE_SLICE_KIND.to_string(),
        consumer_name: usage
            .consumer_name
            .clone()
            .unwrap_or_else(|| "consumer-slice".to_string()),
        profile: profile.id.clone(),
        pin_features: usage.pin_features,
        requested_features: requested,
        entrypoints_requested: usage.entrypoints.clone(),
        matched_entrypoint_roots: matched_root_names.into_iter().collect(),
        original_raw_feature_configs: fim.raw_requests_per_profile,
        original_effective_feature_configs: fim.effective_space_size,
        shrunk_feature_configs,
        relevant_active_axes,
        pruned_irrelevant_axes,
        total_workspace_definitions: total_defs,
        reachable_definitions_count: kept_defs,
        definition_shrink_percent: pct(kept_defs, total_defs),
        total_workspace_instances: total_insts,
        reachable_instances_count: reachable_insts,
        instance_shrink_percent: pct(reachable_insts, total_insts),
        total_workspace_boundaries: total_bounds,
        reachable_boundaries_count: kept_bounds,
        boundary_shrink_percent: pct(kept_bounds, total_bounds),
        reachable_crates: reachable_crates.into_iter().collect(),
        reachable_definition_names: reachable_defs.into_iter().collect(),
        reachable_boundary_edges: reachable_boundaries.into_iter().collect(),
        proof_status: ProofStatus::Unproved,
        fingerprint: String::new(),
    };
    slice.fingerprint = canonical_json_sha256(&slice)?;
    Ok(slice)
}

// ============================================================================
// 5. SVH/DPH-Normalized Semantic MIR Invariance Comparison
// ============================================================================

/// Normalize compiler SVH-dependent metadata tokens (`DefPathHash`, `DefId(~ crate[4hex])`,
/// `ExpnHash(Fingerprint(...))`, `type_id`, `provider`, macro span-context `(#NNN)`)
/// so semantic MIR invariance can be checked across dead-`cfg` and orthogonal feature builds.
pub fn normalize_rustc_svh_tokens(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let bytes = input.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;

    while i < n {
        // 1. `DefId(k:n ~ crate[4hex]` -> `DefId(~ crate[H]`
        if input[i..].starts_with("DefId(") {
            if let Some(tilde_rel) = input[i..].find(" ~ ") {
                if tilde_rel < 24 {
                    let after_tilde = i + tilde_rel + 3;
                    if let Some(br_rel) = input[after_tilde..].find('[') {
                        let br = after_tilde + br_rel;
                        if br + 6 <= n
                            && bytes[br + 5] == b']'
                            && bytes[br + 1..br + 5].iter().all(|b| b.is_ascii_hexdigit())
                        {
                            out.push_str("DefId(~ ");
                            out.push_str(&input[after_tilde..br]);
                            out.push_str("[H]");
                            i = br + 6;
                            continue;
                        }
                    }
                }
            }
        }
        // 2. `ExpnHash(Fingerprint(digits, digits))` -> `ExpnHash(<FP>)`
        if input[i..].starts_with("ExpnHash(Fingerprint(") {
            if let Some(end_rel) = input[i..].find("))") {
                if end_rel < 80 {
                    out.push_str("ExpnHash(<FP>)");
                    i += end_rel + 2;
                    continue;
                }
            }
        }
        // 3. Macro span-context ` (#NNN)` at end of diagnostic strings
        if input[i..].starts_with(" (#") {
            let mut j = i + 3;
            while j < n && bytes[j].is_ascii_digit() {
                j += 1;
            }
            if j > i + 3 && j < n && bytes[j] == b')' {
                out.push_str(" (#<SPAN>)");
                i = j + 1;
                continue;
            }
        }
        // 4. Quoted hex DefPathHash `"<1..16 hex>-<1..16 hex>"`
        if bytes[i] == b'"' {
            let mut j = i + 1;
            let mut dash_pos = None;
            let mut valid = true;
            while j < n && bytes[j] != b'"' {
                if bytes[j] == b'-' {
                    if dash_pos.is_some() {
                        valid = false;
                        break;
                    }
                    dash_pos = Some(j);
                } else if !bytes[j].is_ascii_hexdigit() || bytes[j].is_ascii_uppercase() {
                    valid = false;
                    break;
                }
                j += 1;
            }
            if valid && j < n && bytes[j] == b'"' {
                if let Some(dp) = dash_pos {
                    let left = dp - (i + 1);
                    let right = j - (dp + 1);
                    if (8..=16).contains(&left) && (8..=16).contains(&right) {
                        out.push_str("\"<DPH>\"");
                        i = j + 1;
                        continue;
                    }
                }
            }
        }

        let ch = input[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Per-crate semantic MIR invariance summary between two `ProfileCoverage` extractions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrateMirInvariance {
    pub crate_name: String,
    pub crate_hash_equal: bool,
    pub common_definitions: usize,
    pub added_definitions: usize,
    pub removed_definitions: usize,
    pub semantically_modified_common: usize,
    pub modified_samples: Vec<String>,
    pub instances_added: usize,
    pub instances_removed: usize,
}

/// Complete SVH-normalized semantic MIR invariance comparison across two feature builds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProfileMirInvarianceReport {
    pub base_label: String,
    pub other_label: String,
    pub per_crate: Vec<CrateMirInvariance>,
    pub total_semantically_modified_common: usize,
    pub exact_semantic_match: bool,
}

/// Compare two `ProfileCoverage` builds using SVH/DPH-normalized definition semantics.
pub fn compare_profile_mir_invariance(
    base_label: &str,
    base: &ProfileCoverage,
    other_label: &str,
    other: &ProfileCoverage,
) -> Result<ProfileMirInvarianceReport, RustFrontendError> {
    let mut crate_names: BTreeSet<String> = BTreeSet::new();
    let mut base_hashes: BTreeMap<String, String> = BTreeMap::new();
    let mut other_hashes: BTreeMap<String, String> = BTreeMap::new();

    for inv in base.invocations.values() {
        crate_names.insert(inv.crate_name.clone());
        base_hashes.insert(inv.crate_name.clone(), inv.crate_hash.clone());
    }
    for inv in other.invocations.values() {
        crate_names.insert(inv.crate_name.clone());
        other_hashes.insert(inv.crate_name.clone(), inv.crate_hash.clone());
    }

    let canonical_defs = |prof: &ProfileCoverage| -> Result<BTreeMap<String, BTreeMap<String, String>>, RustFrontendError> {
        let mut by_crate: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
        for def in prof.definitions.values() {
            let cname = def.name.split("::").next().unwrap_or(&def.unit).to_string();
            let mut norm_uses: Vec<String> = def
                .uses
                .iter()
                .map(|u| format!("{}:{}", u.kind, normalize_rustc_svh_tokens(&u.detail)))
                .collect();
            norm_uses.sort();
            let norm_err = def
                .lowering_error
                .as_deref()
                .map(normalize_rustc_svh_tokens);
            let payload = serde_json::json!({
                "kind": def.kind,
                "stage": def.stage,
                "visibility": def.visibility,
                "implements": def.implements.is_some(),
                "annotation": def.annotation,
                "outcome": def.outcome,
                "lowering_error": norm_err,
                "uses": norm_uses,
            });
            let digest = canonical_json_sha256(&payload)?;
            by_crate.entry(cname).or_default().insert(def.name.clone(), digest);
        }
        Ok(by_crate)
    };

    let canonical_insts = |prof: &ProfileCoverage| -> BTreeMap<String, BTreeSet<(String, String)>> {
        let mut by_crate: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
        for inst in prof.instances.values() {
            let cname = prof
                .invocations
                .get(&inst.unit)
                .map(|i| i.crate_name.clone())
                .unwrap_or_else(|| inst.unit.clone());
            by_crate
                .entry(cname)
                .or_default()
                .insert((inst.name.clone(), normalize_rustc_svh_tokens(&inst.args)));
        }
        by_crate
    };

    let b_defs = canonical_defs(base)?;
    let o_defs = canonical_defs(other)?;
    let b_insts = canonical_insts(base);
    let o_insts = canonical_insts(other);

    let mut per_crate = Vec::new();
    let mut total_mod = 0usize;
    let mut all_exact = true;

    for cname in crate_names {
        let h_eq = base_hashes.get(&cname) == other_hashes.get(&cname);
        let empty_d = BTreeMap::new();
        let bd = b_defs.get(&cname).unwrap_or(&empty_d);
        let od = o_defs.get(&cname).unwrap_or(&empty_d);

        let mut added = 0usize;
        let mut removed = 0usize;
        let mut common = 0usize;
        let mut modified = Vec::new();

        for (k, bv) in bd {
            match od.get(k) {
                Some(ov) => {
                    common += 1;
                    if bv != ov {
                        modified.push(k.clone());
                    }
                }
                None => removed += 1,
            }
        }
        for k in od.keys() {
            if !bd.contains_key(k) {
                added += 1;
            }
        }

        let empty_i = BTreeSet::new();
        let bi = b_insts.get(&cname).unwrap_or(&empty_i);
        let oi = o_insts.get(&cname).unwrap_or(&empty_i);
        let inst_add = oi.difference(bi).count();
        let inst_rem = bi.difference(oi).count();

        if added > 0 || removed > 0 || !modified.is_empty() || inst_add > 0 || inst_rem > 0 {
            all_exact = false;
        }
        total_mod += modified.len();
        let samples = modified.iter().take(8).cloned().collect();

        per_crate.push(CrateMirInvariance {
            crate_name: cname,
            crate_hash_equal: h_eq,
            common_definitions: common,
            added_definitions: added,
            removed_definitions: removed,
            semantically_modified_common: modified.len(),
            modified_samples: samples,
            instances_added: inst_add,
            instances_removed: inst_rem,
        });
    }

    Ok(ProfileMirInvarianceReport {
        base_label: base_label.to_string(),
        other_label: other_label.to_string(),
        per_crate,
        total_semantically_modified_common: total_mod,
        exact_semantic_match: all_exact,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::features::PackageFeatureSpec;

    #[test]
    fn rust_lexer_and_cfg_scanner_handle_strings_comments_and_item_scopes() {
        let src = r##"
// #[cfg(feature = "fake_in_comment")]
/* #[cfg(feature = "fake_in_block")] /* nested */ */
const S: &str = r#"#[cfg(feature = "fake_in_raw_string")]"#;

pub struct Config {
    #[cfg(feature = "alpha")]
    pub a: u32,
    #[cfg(feature = "beta")]
    pub b: u32,
}

impl Config {
    #[cfg(feature = "gamma")]
    pub fn gamma_only(&self) {}

    #[cfg(feature = "delta")]
    pub fn delta_only(&self) {}
}

#[cfg(any(feature = "eps", feature = "zeta"))]
pub fn shared_helper() {}

#[cfg(not(feature = "gamma"))]
pub fn fallback_gamma() {}

#[cfg(all(test, feature = "test_only_feat"))]
mod tests {}
"##;
        let (guards, envs) = scan_rust_file_cfgs("mycrate", "src/lib.rs", src);
        assert!(envs.is_empty());

        let lib_feats: BTreeSet<String> = guards
            .iter()
            .filter(|g| !g.is_test_only)
            .flat_map(|g| g.features.iter().cloned())
            .collect();
        assert_eq!(
            lib_feats,
            ["alpha", "beta", "gamma", "delta", "eps", "zeta"]
                .into_iter()
                .map(String::from)
                .collect()
        );
        // Strings/comments must NEVER trigger features
        assert!(!lib_feats.contains("fake_in_comment"));
        assert!(!lib_feats.contains("fake_in_block"));
        assert!(!lib_feats.contains("fake_in_raw_string"));
        // test-only feature must be flagged as test_only
        assert!(!lib_feats.contains("test_only_feat"));

        // alpha and beta share `struct:Config` scope -> MUST have identical scope_id
        let alpha_scope = &guards
            .iter()
            .find(|g| g.features == vec!["alpha"])
            .unwrap()
            .scope_id;
        let beta_scope = &guards
            .iter()
            .find(|g| g.features == vec!["beta"])
            .unwrap()
            .scope_id;
        assert_eq!(alpha_scope, beta_scope);

        // gamma_only and delta_only are disjoint methods on `impl Config` -> DISTINCT scopes!
        let gamma_scope = &guards
            .iter()
            .find(|g| g.features == vec!["gamma"] && g.negated_features.is_empty())
            .unwrap()
            .scope_id;
        let delta_scope = &guards
            .iter()
            .find(|g| g.features == vec!["delta"])
            .unwrap()
            .scope_id;
        assert_ne!(gamma_scope, delta_scope);
    }

    #[test]
    fn cfg_attr_does_not_hide_library_items_in_test_scopes() {
        for source in [
            r#"#![cfg_attr(docsrs, feature(doc_cfg))]
               #![cfg_attr(test, allow(dead_code))]
               #[cfg(feature = "live")] pub fn example() {}"#,
            r#"#[cfg_attr(test, allow(dead_code))]
               pub mod api { #[cfg(feature = "live")] pub fn example() {} }"#,
            r#"#[cfg_attr(all(test, feature = "checks"), allow(dead_code))]
               pub mod api { #[cfg(feature = "live")] pub fn example() {} }"#,
        ] {
            let (sites, _) = scan_rust_file_cfgs("demo", "src/lib.rs", source);
            let active: Vec<_> = sites.iter().filter(|site| !site.is_test_only).collect();
            assert_eq!(active.len(), 1, "{sites:?}");
            assert_eq!(active[0].features, ["live"]);
        }
        let (sites, _) = scan_rust_file_cfgs(
            "demo",
            "src/lib.rs",
            r#"#[cfg(test)]
               #[cfg_attr(test, allow(dead_code))]
               mod tests { #[cfg(feature = "checks")] fn example() {} }"#,
        );
        assert_eq!(sites.len(), 1);
        assert!(sites[0].is_test_only);
    }

    #[test]
    fn crate_scan_classifies_guards_after_discovering_later_test_modules() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("src");
        fs::create_dir(&src).unwrap();
        fs::write(
            src.join("cases.rs"),
            r#"#[cfg(feature = "test_flag")]
fn example() { let _ = option_env!("CARGO_FEATURE_TEST_FLAG"); }"#,
        )
        .unwrap();
        fs::write(src.join("empty.rs"), "").unwrap();
        fs::write(
            src.join("lib.rs"),
            r#"#[cfg(test)]
#[path = "cases.rs"]
mod tests;
#[cfg(not(feature = "live"))]
fn fallback() { let _ = option_env!("CARGO_FEATURE_LIVE"); }"#,
        )
        .unwrap();

        LEX_RUST_CALLS.with(|c| c.set(0));
        let support = analyze_crate_cfg_support(tmp.path(), "demo", tmp.path()).unwrap();
        assert_eq!(support.source_files_scanned, 3);
        assert_eq!(
            LEX_RUST_CALLS.with(|c| c.get()),
            3,
            "each package source file must be tokenized exactly once"
        );
        assert_eq!(support.active_lib_features, ["live"]);
        assert_eq!(support.negated_lib_features, ["live"]);
        assert_eq!(support.test_only_features, ["test_flag"]);
        assert_eq!(
            support.opaque_env_feature_reads,
            ["src/lib.rs:5:CARGO_FEATURE_LIVE"]
        );
        let sites: Vec<_> = support
            .guard_sites
            .iter()
            .map(|site| (site.file.as_str(), site.line, site.is_test_only))
            .collect();
        assert_eq!(sites, [("src/cases.rs", 1, true), ("src/lib.rs", 4, false)]);
    }

    #[test]
    fn fim_eliminates_dead_features_and_computes_component_build_plan() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let pkg_dir = root.join("demo");
        fs::create_dir_all(pkg_dir.join("src")).unwrap();
        fs::write(
            pkg_dir.join("src/lib.rs"),
            r#"
#[cfg(any(feature = "tls_a", feature = "tls_b"))]
pub fn connect() {}

#[cfg(feature = "metrics")]
pub fn record() {}
"#,
        )
        .unwrap();

        let mut features = BTreeMap::new();
        features.insert("default".into(), vec![]);
        features.insert("tls_a".into(), vec![]);
        features.insert("tls_b".into(), vec![]);
        features.insert("metrics".into(), vec![]);
        features.insert("unused_alias".into(), vec!["metrics".into()]);
        features.insert("dead_flag".into(), vec![]);

        let spec = PackageFeatureSpec {
            name: "demo".into(),
            package_id: "path+<workspace>/demo#0.1.0".into(),
            features,
            local_deps: BTreeMap::new(),
        };
        let space = FeatureSpace::from_packages(
            &[spec],
            &[],
            "x86_64-unknown-linux-gnu",
            BTreeMap::new(),
        )
        .unwrap();
        let pkg_dirs = BTreeMap::from([("demo".to_string(), pkg_dir)]);

        let fim = build_feature_interference_matrix(
            root,
            &root.join("Cargo.toml"),
            &space,
            &pkg_dirs,
            "dev",
            false,
        )
        .unwrap();

        // 6 declared axes + --no-default-features = 7 bits (128 raw requests),
        // only 3 active (`metrics`, `tls_a`, `tls_b`), 4 dead (`default`, `dead_flag`, `unused_alias`, `--no-default-features`)
        assert_eq!(fim.active_axes.len(), 3);
        assert_eq!(fim.dead_axes.len(), 4);
        assert_eq!(fim.dead_axis_reduction_factor, 16);
        assert_eq!(fim.effective_space_size, 8);
        // 2 components: {metrics} (size 1) and {tls_a, tls_b} (size 2)
        assert_eq!(fim.components.len(), 2);
        assert_eq!(fim.edges.len(), 1);
        assert_eq!(fim.proof_status, ProofStatus::Unproved);

        let cfg = FeaturesConfig {
            packages: vec!["demo".into()],
            exclude: vec![],
            strategy: FeatureStrategy::InterferenceComponents,
            t_wise_strength: None,
            selected: vec![],
            no_default_features: false,
            mutually_exclusive: vec![],
            max_component_size: 6,
            max_builds_per_profile: 32,
            equivalence_mode: FeatureEquivalenceMode::MirAndNormalizedElf,
            target_kinds: vec![],
        };
        let plan = plan_feature_builds(&fim, &cfg, None).unwrap();
        assert!(plan.mathematically_complete_for_strategy);
        assert_eq!(plan.unexamined_component_states, 0);
        // baseline + default + metrics + tls_a + tls_b + tls_a+tls_b + all-active = 7 builds
        assert_eq!(plan.planned_builds.len(), 7);
        assert_eq!(plan.unplanned_raw_requests, fim.raw_requests_per_profile - 7);
        assert!(plan.unplanned_raw_requests > 0);
        assert_eq!(plan.proof_status, ProofStatus::Unproved);

        // User-pinned shrinks to exactly 1 build!
        let usage = UsageConfig {
            consumer_name: Some("svc".into()),
            features: vec!["demo/tls_b".into()],
            no_default_features: true,
            pin_features: true,
            consumer_manifest: None,
            entrypoints: vec![],
            crates: vec![],
        };
        let pinned = plan_feature_builds(&fim, &cfg, Some(&usage)).unwrap();
        assert_eq!(pinned.strategy, FeatureStrategy::UserPinned);
        assert_eq!(pinned.planned_builds.len(), 1);
        assert_eq!(pinned.unplanned_raw_requests, fim.raw_requests_per_profile - 1);
    }

    #[test]
    fn usage_shrinking_and_consumer_manifest_extraction_shrink_features_and_call_graph() {
        use crate::coverage::{CoverageDefinition, CoverageInvocation, CoverageUseEdge};

        // 1. Consumer Cargo.toml parsing
        let tmp = tempfile::tempdir().unwrap();
        let consumer_toml = tmp.path().join("Cargo.toml");
        fs::write(
            &consumer_toml,
            r#"[package]
name = "payments-app"
version = "0.1.0"

[dependencies]
demo-client = { version = "1.0", default-features = false, features = ["rustls", "metrics"] }
"#,
        )
        .unwrap();
        let (defaults, feats) = extract_consumer_features_from_manifest(
            &consumer_toml,
            &["demo-client".to_string(), "demo-core".to_string()],
        )
        .unwrap();
        assert!(!defaults);
        assert_eq!(
            feats,
            vec!["demo-client/metrics".to_string(), "demo-client/rustls".to_string()]
        );

        // 2. Call-graph & unpinned feature shrinking on a synthetic ProfileCoverage + FIM
        let mk_def = |unit: &str, name: &str, vis: Option<&str>, uses: Vec<CoverageUseEdge>| {
            CoverageDefinition {
                source_file: "src/lib.rs".into(),
                unit: unit.to_string(),
                name: name.to_string(),
                kind: "Fn".to_string(),
                stage: "mir_drops_elaborated_and_const_checked".to_string(),
                visibility: vis.map(String::from),
                implements: None,
                expansion: vec![],
                uses,
                lowering_error: None,
                annotation: None,
                outcome: "unproved".to_string(),
                rlib_artifact_sha256: None,
                boundaries: None,
            }
        };

        let mut definitions = BTreeMap::new();
        definitions.insert(
            "d1".to_string(),
            mk_def(
                "demo_client",
                "demo_client::session::Session::query_unpaged",
                Some("pub"),
                vec![
                    CoverageUseEdge {
                        kind: "call".into(),
                        target: Some("d2".into()),
                        detail: "demo_client::network::tls::connect".into(),
                    },
                    CoverageUseEdge {
                        kind: "call".into(),
                        target: None,
                        detail: "tokio::net::TcpStream::connect".into(),
                    },
                ],
            ),
        );
        definitions.insert(
            "d2".to_string(),
            mk_def("demo_client", "demo_client::network::tls::connect", None, vec![]),
        );
        definitions.insert(
            "d3".to_string(),
            mk_def(
                "demo_client",
                "demo_client::observability::metrics::record",
                Some("pub"),
                vec![CoverageUseEdge {
                    kind: "call".into(),
                    target: None,
                    detail: "histogram::Histogram::increment".into(),
                }],
            ),
        );

        let mut invocations = BTreeMap::new();
        invocations.insert(
            "demo_client".to_string(),
            CoverageInvocation {
                crate_hash: "a".repeat(16),
                crate_name: "demo_client".to_string(),
                target_triple: "x86_64-unknown-linux-gnu".to_string(),
                pointer_width: 64,
                opt_level: "0".to_string(),
                debug_assertions: true,
                overflow_checks: true,
                panic: "unwind".to_string(),
                features: vec![],
                mir_stage: "mir_drops_elaborated_and_const_checked".to_string(),
                rustc_args: vec![],
                inputs: BTreeMap::new(),
                imports: BTreeMap::new(),
                rlib_archive_sha256: None,
            },
        );

        let prof = ProfileCoverage {
            id: "dev".to_string(),
            status: "ok".to_string(),
            command: vec![],
            invocations,
            artifacts: vec![],
            definitions,
            instances: BTreeMap::new(),
            reexports: vec![],
            declarations: BTreeMap::new(),
            unsafe_impls: vec![],
            unit_graph: None,
            counts: BTreeMap::new(),
            roots: vec!["d1".to_string(), "d3".to_string()],
            reachable_nodes: 3,
            reachable_boundaries: 2,
            edges: 1,
        };

        let fim = FeatureInterferenceMatrix {
            schema_version: FIM_SCHEMA_VERSION,
            kind: FIM_KIND.to_string(),
            space_fingerprint: "0".repeat(64),
            profile: "dev".to_string(),
            raw_requests_per_profile: 8,
            candidate_closures_per_profile: 4,
            active_axes: vec!["demo-client/metrics".into(), "demo-client/rustls".into()],
            dead_axes: vec!["--no-default-features".into()],
            dead_axis_reduction_factor: 2,
            effective_space_size: 4,
            negated_axes: vec![],
            cargo_resolution_linear: true,
            baseline_dependency_mutations: vec![],
            crate_cfg_support: vec![],
            edges: vec![],
            components: vec![],
            item_feature_footprints: BTreeMap::from([
                ("demo-client::src/network/tls.rs::fn:connect".to_string(), vec!["demo-client/rustls".to_string()]),
                ("demo-client::src/observability/metrics.rs::fn:record".to_string(), vec!["demo-client/metrics".to_string()]),
            ]),
            file_feature_footprints: BTreeMap::new(),
            proof_status: ProofStatus::Unproved,
            fingerprint: "1".repeat(64),
        };

        // Unpinned user slice calling only `query_unpaged`: should keep `d1`+`d2`, drop `d3` and `histogram` boundary,
        // and prune `demo-client/metrics` as usage-irrelevant!
        let usage = UsageConfig {
            consumer_name: Some("query-only".into()),
            features: vec![],
            no_default_features: true,
            pin_features: false,
            consumer_manifest: None,
            entrypoints: vec!["demo_client::session::Session::query_unpaged".into()],
            crates: vec![],
        };
        let slice = shrink_verification_for_usage(&prof, &fim, &usage).unwrap();
        assert_eq!(slice.reachable_definitions_count, 2);
        assert_eq!(slice.reachable_boundaries_count, 1);
        assert_eq!(slice.relevant_active_axes, vec!["demo-client/rustls"]);
        assert_eq!(slice.pruned_irrelevant_axes, vec!["demo-client/metrics"]);
        assert_eq!(slice.shrunk_feature_configs, 2);
        assert_eq!(slice.proof_status, ProofStatus::Unproved);

        // Unknown entrypoint must fail closed!
        let bad_usage = UsageConfig {
            entrypoints: vec!["demo_client::nonexistent::symbol".into()],
            ..usage
        };
        assert!(shrink_verification_for_usage(&prof, &fim, &bad_usage).is_err());

        // SVH normalizer strips DefId hash, ExpnHash, DPH, and span ID
        let normalized = normalize_rustc_svh_tokens(
            r#"DefId(0:787 ~ demo_core[0afd]::frame) ExpnHash(Fingerprint(12, 34)) "307db24abc1f5752-b5be4a0c009dadb5" err (#273)"#,
        );
        assert_eq!(
            normalized,
            r#"DefId(~ demo_core[H]::frame) ExpnHash(<FP>) "<DPH>" err (#<SPAN>)"#
        );
    }
}
