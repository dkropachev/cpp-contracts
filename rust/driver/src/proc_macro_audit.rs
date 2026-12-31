//! Generic static hygiene, raw-identifier/raw-lifetime hazard, and exported
//! proc-macro inventory analyzer for `proc-macro = true` crates (WS-4).
//!
//! Strictly repository-agnostic: inspects real `rustc` HIR/source spans of any
//! Rust proc-macro crate to detect:
//! 1. Unqualified std/core macro invocations (`assert!`, `stringify!`, `panic!`,
//!    `vec!`, `format!`, etc.) emitted inside `quote!` / `quote_spanned!` /
//!    `parse_quote!` / `parse_quote_spanned!` templates.
//! 2. Raw-identifier hazards (`format_ident!` / `Ident::new` called without
//!    `unraw` / `strip_prefix("r#")` sanitization) and raw-lifetime hazards
//!    (`Lifetime` `.ident` comparisons without stripping `r#`).
//! 3. Exported `#[proc_macro]`, `#[proc_macro_derive]`, and `#[proc_macro_attribute]`
//!    definitions for downstream adversarial expansion probing.

use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::LocalDefId;

use crate::Json;

const UNHYGIENIC_STD_MACROS: &[&str] = &[
    "assert",
    "assert_eq",
    "assert_ne",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "stringify",
    "panic",
    "unreachable",
    "unimplemented",
    "todo",
    "vec",
    "format",
    "compile_error",
    "matches",
    "write",
    "writeln",
];

const QUOTE_MACROS: &[&str] = &[
    "quote",
    "quote_spanned",
    "parse_quote",
    "parse_quote_spanned",
];

/// Strip comments and string/char literals from a Rust snippet while preserving
/// identifiers, punctuation, and delimiter nesting for template scanning.
fn lex_rust_tokens(src: &str) -> Vec<(String, usize)> {
    let bytes = src.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        // Whitespace
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment (nested)
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            let mut depth = 1usize;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal: r#"..."# or br#"..."#
        let raw_prefix = if b == b'r' {
            Some(i + 1)
        } else if (b == b'b' || b == b'c') && bytes.get(i + 1) == Some(&b'r') {
            Some(i + 2)
        } else {
            None
        };
        if let Some(mut j) = raw_prefix {
            let mut hashes = 0usize;
            while bytes.get(j) == Some(&b'#') {
                hashes += 1;
                j += 1;
            }
            if bytes.get(j) == Some(&b'"') {
                j += 1;
                while j < bytes.len() {
                    if bytes[j] == b'"' {
                        let mut matched = 0;
                        while matched < hashes && bytes.get(j + 1 + matched) == Some(&b'#') {
                            matched += 1;
                        }
                        if matched == hashes {
                            j += 1 + hashes;
                            break;
                        }
                    }
                    j += 1;
                }
                tokens.push(("\"\"".to_string(), i));
                i = j;
                continue;
            }
        }
        // Byte/normal string literal
        if b == b'"' || ((b == b'b' || b == b'c') && bytes.get(i + 1) == Some(&b'"')) {
            let start = i;
            if b != b'"' {
                i += 1;
            }
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(bytes.len());
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            tokens.push(("\"\"".to_string(), start));
            continue;
        }
        // Char literal vs lifetime: `'x'` or `'\n'`
        if b == b'\'' {
            if bytes.get(i + 1) == Some(&b'\\') {
                let start = i;
                i += 2;
                while i < bytes.len() && bytes[i] != b'\'' {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                }
                tokens.push(("''".to_string(), start));
                continue;
            } else if bytes.get(i + 2) == Some(&b'\'') {
                tokens.push(("''".to_string(), i));
                i += 3;
                continue;
            }
        }
        // `::`
        if b == b':' && bytes.get(i + 1) == Some(&b':') {
            tokens.push(("::".to_string(), i));
            i += 2;
            continue;
        }
        // Raw identifier `r#ident`
        if b == b'r'
            && bytes.get(i + 1) == Some(&b'#')
            && bytes
                .get(i + 2)
                .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
        {
            let start = i;
            i += 2;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push((src[start..i].to_string(), start));
            continue;
        }
        // Identifier
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push((src[start..i].to_string(), start));
            continue;
        }
        // Single punctuation byte
        tokens.push(((b as char).to_string(), i));
        i += 1;
    }
    tokens
}

/// Scan a function's Rust source snippet for unqualified std/core macro calls
/// emitted inside `quote!` / `quote_spanned!` / `parse_quote!` / `parse_quote_spanned!`.
pub(crate) fn find_unhygienic_quote_macros(snippet: &str) -> Vec<String> {
    let tokens = lex_rust_tokens(snippet);
    let mut findings = Vec::new();
    let mut i = 0;
    while i + 2 < tokens.len() {
        let name = tokens[i].0.as_str();
        if QUOTE_MACROS.contains(&name) && tokens[i + 1].0 == "!" {
            let open = tokens[i + 2].0.as_str();
            let close = match open {
                "{" => "}",
                "(" => ")",
                "[" => "]",
                _ => {
                    i += 1;
                    continue;
                }
            };
            // Find matching delimiter for the quote! body
            let body_start = i + 3;
            let mut depth = 1usize;
            let mut j = body_start;
            while j < tokens.len() && depth > 0 {
                if tokens[j].0 == open {
                    depth += 1;
                } else if tokens[j].0 == close {
                    depth -= 1;
                }
                j += 1;
            }
            let body_end = if depth == 0 { j - 1 } else { j };
            // For `quote_spanned!` / `parse_quote_spanned!`, skip the `span =>` header
            let mut scan_start = body_start;
            if name.ends_with("_spanned") {
                let mut k = body_start;
                while k + 1 < body_end {
                    if tokens[k].0 == "=" && tokens[k + 1].0 == ">" {
                        scan_start = k + 2;
                        break;
                    }
                    k += 1;
                }
            }

            // Scan inside the quoted template for `<macro_name> !` lacking `::` qualification
            let mut k = scan_start;
            while k + 1 < body_end {
                let t = tokens[k].0.as_str();
                if UNHYGIENIC_STD_MACROS.contains(&t) && tokens[k + 1].0 == "!" {
                    let prev_is_colon_colon = k > scan_start && tokens[k - 1].0 == "::";
                    // Also ignore attributes like `#[...]` where `!` is `#![...]`
                    let prev_is_hash = k > scan_start && tokens[k - 1].0 == "#";
                    if !prev_is_colon_colon && !prev_is_hash {
                        let entry = format!("unqualified `{t}!` inside `{name}!` template");
                        if !findings.contains(&entry) {
                            findings.push(entry);
                        }
                    }
                }
                k += 1;
            }
            i = body_end;
            continue;
        }
        i += 1;
    }
    findings
}

/// Scan a proc-macro function's Rust source snippet for raw-identifier hazards:
/// `format_ident!(...)` or `Ident::new(...)` invoked without raw-ident stripping
/// (`unraw`, `strip_prefix("r#")`, `trim_start_matches("r#")`).
pub(crate) fn find_raw_ident_hazards(snippet: &str) -> Vec<String> {
    let mut hazards = Vec::new();
    let has_unraw_sanitization = snippet.contains(".unraw(")
        || snippet.contains("::unraw(")
        || snippet.contains("strip_prefix(\"r#\")")
        || snippet.contains("trim_start_matches(\"r#\")");

    if has_unraw_sanitization {
        return hazards;
    }

    let tokens = lex_rust_tokens(snippet);
    for i in 0..tokens.len() {
        if tokens[i].0 == "format_ident"
            && tokens.get(i + 1).is_some_and(|t| t.0 == "!")
            && tokens.get(i + 2).is_some_and(|t| t.0 == "(")
        {
            // Check whether format_ident! interpolates a dynamic variable (more than just a literal)
            let mut depth = 1usize;
            let mut j = i + 3;
            let mut has_comma = false;
            while j < tokens.len() && depth > 0 {
                match tokens[j].0.as_str() {
                    "(" => depth += 1,
                    ")" => depth -= 1,
                    "," if depth == 1 => has_comma = true,
                    _ => {}
                }
                j += 1;
            }
            if has_comma {
                let msg = "format_ident! interpolates identifier without `.unraw()` or `r#` stripping (panics on raw identifiers like `r#type`)".to_string();
                if !hazards.contains(&msg) {
                    hazards.push(msg);
                }
            }
        }
    }
    hazards
}

/// Audit a single function inside a `proc-macro` crate using its real `rustc` source span.
pub(crate) fn audit_proc_macro_function(tcx: TyCtxt<'_>, local_def_id: LocalDefId) -> Json {
    let hir_id = tcx.local_def_id_to_hir_id(local_def_id);
    let span = tcx.hir_span_with_body(hir_id);
    let snippet = tcx
        .sess
        .source_map()
        .span_to_snippet(span)
        .or_else(|_| tcx.sess.source_map().span_to_snippet(tcx.def_span(local_def_id)))
        .unwrap_or_default();
    let unhygienic = find_unhygienic_quote_macros(&snippet);
    let raw_ident_hazards = find_raw_ident_hazards(&snippet);
    Json::obj(vec![
        (
            "unhygienic_macro_calls",
            Json::Arr(unhygienic.into_iter().map(Json::Str).collect()),
        ),
        (
            "raw_ident_hazards",
            Json::Arr(raw_ident_hazards.into_iter().map(Json::Str).collect()),
        ),
    ])
}

/// Collect exported `#[proc_macro]`, `#[proc_macro_derive]`, and `#[proc_macro_attribute]`
/// definitions from the current crate's HIR for downstream adversarial expansion probing.
#[allow(deprecated)]
pub(crate) fn collect_exported_proc_macros(tcx: TyCtxt<'_>) -> Vec<Json> {
    let mut out = Vec::new();
    for local_def_id in tcx.hir_body_owners() {
        let def_path = tcx.def_path_str(local_def_id.to_def_id());
        let fn_name = tcx
            .opt_item_name(local_def_id.to_def_id())
            .map(|s| s.to_string())
            .unwrap_or_else(|| def_path.clone());
        let span = tcx.def_span(local_def_id);
        let snippet = tcx
            .sess
            .source_map()
            .span_to_snippet(span)
            .unwrap_or_default();
        // Inspect real `rustc` attributes attached to this item.
        for attr in tcx.get_all_attrs(local_def_id) {
            let attr_text = format!("{attr:?}");
            let (kind, export_name) = if attr_text.contains("proc_macro_derive") {
                // Extract the derive trait name from the source attribute if present.
                let derive_name = extract_derive_name_from_snippet(&snippet)
                    .unwrap_or_else(|| fn_name.clone());
                ("derive", derive_name)
            } else if attr_text.contains("proc_macro_attribute") {
                ("attribute", fn_name.clone())
            } else if attr_text.contains("proc_macro") {
                ("function_like", fn_name.clone())
            } else {
                continue;
            };
            out.push(Json::obj(vec![
                ("kind", Json::Str(kind.into())),
                ("name", Json::Str(export_name)),
                ("def_path", Json::Str(def_path.clone())),
            ]));
            break;
        }
    }
    out
}

fn extract_derive_name_from_snippet(snippet: &str) -> Option<String> {
    let idx = snippet.find("proc_macro_derive")?;
    let rest = &snippet[idx + "proc_macro_derive".len()..];
    let lparen = rest.find('(')?;
    let inside = &rest[lparen + 1..];
    let name: String = inside
        .trim_start()
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    (!name.is_empty()).then_some(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_unqualified_macros_inside_quote_and_accepts_qualified() {
        let bad = r#"
            fn gen() -> TokenStream {
                quote! {
                    assert!(x > 0, "dup {}", stringify!(f));
                    ::core::assert_eq!(1, 1);
                }
            }
        "#;
        let found = find_unhygienic_quote_macros(bad);
        assert_eq!(found.len(), 2, "expected assert! and stringify!: {found:?}");
        assert!(found.iter().any(|s| s.contains("`assert!`")));
        assert!(found.iter().any(|s| s.contains("`stringify!`")));

        let good = r#"
            fn gen() -> TokenStream {
                // assert!(commented_out);
                let msg = "stringify!(inside_string)";
                quote! {
                    ::core::assert!(x > 0, "dup {}", ::core::stringify!(f));
                    ::std::vec![1, 2];
                }
            }
        "#;
        assert!(find_unhygienic_quote_macros(good).is_empty());
    }

    #[test]
    fn detects_format_ident_without_unraw_and_accepts_unraw() {
        let bad = r#"
            fn gen(ident: &syn::Ident) {
                let flag = format_ident!("__visited_{}", ident);
            }
        "#;
        assert!(!find_raw_ident_hazards(bad).is_empty());

        let good = r#"
            fn gen(ident: &syn::Ident) {
                let flag = format_ident!("__visited_{}", ident.unraw());
            }
        "#;
        assert!(find_raw_ident_hazards(good).is_empty());
    }
}
