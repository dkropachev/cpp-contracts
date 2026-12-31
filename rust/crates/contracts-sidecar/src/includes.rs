//! Transitive C/C++ `#include` closure tracer with fail-closed symlink &
//! path-containment enforcement.
//!
//! - Lexes C/C++ source ignoring `//` line comments, `/* ... */` block comments,
//!   quoted string/char literals, and C++ raw string literals (`R"d(...)d"`).
//! - Resolves `#include <...>` and `#include "..."` recursively against
//!   `include_dirs` and the current file's directory.
//! - Enforces `contracts_schema::fs_safe::strict_contained_path` and
//!   `open_regular_no_symlink` on every resolved repo-contained header (failing
//!   closed on symlinks and path escapes).
//! - Produces deterministic sorted `(relpath, sha256)` closure + combined
//!   `transitive_headers_sha256` digest.

use contracts_schema::{
    canonical_json_sha256, is_normalized_relpath, open_regular_no_symlink, read_regular_bytes,
    reject_symlink_ancestors, sha256_bytes, strict_contained_path,
};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::Path;

use crate::error::SidecarError;

/// Default include search directories under a C++ repository root.
pub const DEFAULT_INCLUDE_DIRS: &[&str] = &["include", "src"];

/// Kind of `#include` delimiter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IncludeDelimiter {
    Angle,
    Quote,
}

/// Raw parsed `#include` directive from a C/C++ source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IncludeDirective {
    pub delimiter: IncludeDelimiter,
    pub target: String,
    pub line: usize,
}

/// Pinned repository-contained header with SHA-256 digest and byte length.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PinnedHeader {
    pub relpath: String,
    pub sha256: String,
    pub size_bytes: u64,
}

/// Deterministic transitive `#include` closure report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TransitiveIncludesResult {
    /// Sorted normalized input root paths.
    pub roots: Vec<String>,
    /// All transitively reachable repo-contained headers (excluding the root when
    /// tracing a single file; excluding the input `roots` set in `external_headers`).
    pub headers: Vec<PinnedHeader>,
    /// Transitive repo-contained headers strictly outside the input `roots` set.
    pub external_headers: Vec<PinnedHeader>,
    /// Deterministic SHA-256 over the sorted `[(relpath, sha256)]` closure.
    pub transitive_headers_sha256: String,
}

/// Extract `#include <...>` and `#include "..."` directives from C/C++ text,
/// accurately ignoring line comments, block comments, string/char literals, and
/// C++ raw string literals.
pub fn parse_include_directives(text: &str) -> Vec<IncludeDirective> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut at_line_start = true;

    while i < n {
        let ch = bytes[i];

        if ch == b'\n' {
            line += 1;
            at_line_start = true;
            i += 1;
            continue;
        }

        // Line comment: // ... \n
        if ch == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Block comment: /* ... */
        if ch == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < n && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    line += 1;
                }
                i += 1;
            }
            i = (i + 2).min(n);
            continue;
        }

        // C++ raw string literal: R"delim(...)delim"
        if ch == b'R' && i + 1 < n && bytes[i + 1] == b'"' {
            let mut d_end = i + 2;
            while d_end < n && bytes[d_end] != b'(' && bytes[d_end] != b'\n' && d_end - (i + 2) <= 16
            {
                d_end += 1;
            }
            if d_end < n && bytes[d_end] == b'(' {
                let delim = &bytes[i + 2..d_end];
                let mut p = d_end + 1;
                let mut closed = false;
                while p < n {
                    if bytes[p] == b'\n' {
                        line += 1;
                    }
                    if bytes[p] == b')' {
                        let after = p + 1;
                        if after + delim.len() < n
                            && &bytes[after..after + delim.len()] == delim
                            && bytes[after + delim.len()] == b'"'
                        {
                            i = after + delim.len() + 1;
                            closed = true;
                            break;
                        }
                    }
                    p += 1;
                }
                at_line_start = false;
                if !closed {
                    i = n;
                }
                continue;
            }
        }

        // C++14 numeric digit separator (e.g. `1'000`, `0xFF'FF`, `0b10'10`),
        // excluding `u8'a'` UTF-8 character literals.
        if ch == b'\'' {
            let is_u8_char_prefix = i >= 2
                && bytes[i - 2] == b'u'
                && bytes[i - 1] == b'8'
                && (i == 2 || !(bytes[i - 3].is_ascii_alphanumeric() || bytes[i - 3] == b'_'));
            if !is_u8_char_prefix
                && i > 0
                && i + 1 < n
                && bytes[i - 1].is_ascii_hexdigit()
                && bytes[i + 1].is_ascii_hexdigit()
            {
                at_line_start = false;
                i += 1;
                continue;
            }
        }

        // String or char literal
        if ch == b'"' || ch == b'\'' {
            let quote = ch;
            at_line_start = false;
            i += 1;
            while i < n {
                if bytes[i] == b'\n' {
                    line += 1;
                    at_line_start = true;
                    i += 1;
                    break;
                }
                if bytes[i] == b'\\' {
                    if i + 1 < n && bytes[i + 1] == b'\n' {
                        line += 1;
                    }
                    i = (i + 2).min(n);
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }

        if at_line_start {
            if ch == b' ' || ch == b'\t' || ch == b'\r' || ch == 0x0c {
                i += 1;
                continue;
            }
            if ch == b'#' {
                let directive_line = line;
                i += 1;
                // Skip horizontal whitespace (and inline block comments) after `#`
                while i < n && (bytes[i] == b' ' || bytes[i] == b'\t') {
                    i += 1;
                }
                if bytes[i..].starts_with(b"include") {
                    let after_inc = i + "include".len();
                    let next_ok = after_inc < n
                        && matches!(bytes[after_inc], b' ' | b'\t' | b'"' | b'<');
                    if next_ok {
                        let mut p = after_inc;
                        while p < n && (bytes[p] == b' ' || bytes[p] == b'\t') {
                            p += 1;
                        }
                        if p < n && (bytes[p] == b'"' || bytes[p] == b'<') {
                            let (delim, close_ch) = if bytes[p] == b'"' {
                                (IncludeDelimiter::Quote, b'"')
                            } else {
                                (IncludeDelimiter::Angle, b'>')
                            };
                            let start = p + 1;
                            let mut end = start;
                            while end < n && bytes[end] != close_ch && bytes[end] != b'\n' {
                                end += 1;
                            }
                            if end < n && bytes[end] == close_ch {
                                let raw_target =
                                    String::from_utf8_lossy(&bytes[start..end]).trim().to_string();
                                if !raw_target.is_empty() {
                                    out.push(IncludeDirective {
                                        delimiter: delim,
                                        target: raw_target,
                                        line: directive_line,
                                    });
                                }
                                i = end + 1;
                                at_line_start = false;
                                continue;
                            }
                        }
                    }
                }
                at_line_start = false;
                continue;
            }
            at_line_start = false;
        }

        i += 1;
    }

    out
}

/// Normalize a POSIX relative path by resolving `.` and `..`.
/// Returns `None` if the path escapes above the repository root (leading `..`),
/// is absolute, contains NUL bytes, or contains backslashes.
fn normalize_posix_relpath(raw: &str) -> Option<String> {
    if raw.is_empty() || raw.contains('\0') || raw.contains('\\') || raw.starts_with('/') {
        return None;
    }
    let mut stack: Vec<&str> = Vec::new();
    for seg in raw.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                stack.pop()?;
            }
            other => stack.push(other),
        }
    }
    if stack.is_empty() {
        return None;
    }
    let joined = stack.join("/");
    if is_normalized_relpath(&joined) {
        Some(joined)
    } else {
        None
    }
}

fn posix_dirname(relpath: &str) -> &str {
    match relpath.rfind('/') {
        Some(idx) => &relpath[..idx],
        None => "",
    }
}

/// Return `true` if any component along `rel` is a symlink OR the target path exists under `root`.
fn candidate_exists_or_symlink(
    root: &Path,
    rel: &str,
    mut cache: Option<&mut HashMap<String, bool>>,
) -> bool {
    if !is_normalized_relpath(rel) {
        return false;
    }
    if let Some(ref map) = cache {
        if let Some(&exists) = map.get(rel) {
            return exists;
        }
    }
    let mut cur = root.to_path_buf();
    let mut exists = true;
    for part in rel.split('/') {
        cur.push(part);
        if let Ok(meta) = fs::symlink_metadata(&cur) {
            if meta.file_type().is_symlink() {
                exists = true;
                break;
            }
        } else {
            exists = false;
            break;
        }
    }
    if let Some(ref mut map) = cache {
        map.insert(rel.to_owned(), exists);
    }
    exists
}

fn resolve_include_target(
    repo_root: &Path,
    current_relpath: &str,
    directive: &IncludeDirective,
    include_dirs: &[String],
    mut exists_cache: Option<&mut HashMap<String, bool>>,
) -> Result<Option<String>, SidecarError> {
    let target = directive.target.trim();
    if target.is_empty() {
        return Ok(None);
    }
    if target.contains('\0') || target.contains('\\') {
        return Err(SidecarError::Integrity {
            path: current_relpath.to_string(),
            message: format!(
                "invalid #include target `{target}` at line {}",
                directive.line
            ),
        });
    }

    match directive.delimiter {
        IncludeDelimiter::Quote => {
            // 1. Resolve relative to current file's directory first.
            let dir = posix_dirname(current_relpath);
            let combined = if dir.is_empty() {
                target.to_string()
            } else {
                format!("{dir}/{target}")
            };
            if target.starts_with('/') {
                return Err(SidecarError::Integrity {
                    path: current_relpath.to_string(),
                    message: format!(
                        "absolute #include path `{target}` escapes repository root at line {}",
                        directive.line
                    ),
                });
            }
            match normalize_posix_relpath(&combined) {
                Some(norm) => {
                    if candidate_exists_or_symlink(repo_root, &norm, exists_cache.as_deref_mut()) {
                        return Ok(Some(norm));
                    }
                }
                None => {
                    // Explicit `..` traversal escaping above repo_root fails closed!
                    return Err(SidecarError::Integrity {
                        path: current_relpath.to_string(),
                        message: format!(
                            "#include \"{target}\" at line {} escapes repository root",
                            directive.line
                        ),
                    });
                }
            }
            // 2. Fall back to configured include_dirs.
            for inc_dir in include_dirs {
                let cleaned = inc_dir.trim_end_matches('/');
                let candidate_raw = if cleaned.is_empty() {
                    target.to_string()
                } else {
                    format!("{cleaned}/{target}")
                };
                match normalize_posix_relpath(&candidate_raw) {
                    Some(norm) => {
                        if candidate_exists_or_symlink(
                            repo_root,
                            &norm,
                            exists_cache.as_deref_mut(),
                        ) {
                            return Ok(Some(norm));
                        }
                    }
                    None => {
                        if target.contains("..") {
                            return Err(SidecarError::Integrity {
                                path: current_relpath.to_string(),
                                message: format!(
                                    "#include \"{target}\" at line {} escapes repository root via include_dir `{inc_dir}`",
                                    directive.line
                                ),
                            });
                        }
                    }
                }
            }
            Ok(None)
        }
        IncludeDelimiter::Angle => {
            if target.starts_with('/') {
                // Absolute system include — not repo-contained, ignore unless traversing.
                return Ok(None);
            }
            for inc_dir in include_dirs {
                let cleaned = inc_dir.trim_end_matches('/');
                let candidate_raw = if cleaned.is_empty() {
                    target.to_string()
                } else {
                    format!("{cleaned}/{target}")
                };
                match normalize_posix_relpath(&candidate_raw) {
                    Some(norm) => {
                        if candidate_exists_or_symlink(
                            repo_root,
                            &norm,
                            exists_cache.as_deref_mut(),
                        ) {
                            return Ok(Some(norm));
                        }
                    }
                    None => {
                        if target.contains("..") {
                            return Err(SidecarError::Integrity {
                                path: current_relpath.to_string(),
                                message: format!(
                                    "#include <{target}> at line {} escapes repository root",
                                    directive.line
                                ),
                            });
                        }
                    }
                }
            }
            Ok(None)
        }
    }
}

/// Trace all repo-contained transitive `#include` headers starting from a single
/// root source/header path (repository-relative POSIX path).
pub fn trace_transitive_includes(
    repo_root: &Path,
    source_relpath: &str,
    include_dirs: &[String],
) -> Result<TransitiveIncludesResult, SidecarError> {
    trace_transitive_includes_many(repo_root, &[source_relpath.to_string()], include_dirs)
}

/// Trace all repo-contained transitive `#include` headers starting from one or more
/// root source/header paths, enforcing `strict_contained_path` + regular-file no-symlink
/// reads on every visited file and handling cycles cleanly.
///
/// Uses a per-walk cache so each unique root/header file is read from disk and parsed for
/// `#include` directives at most once per walk.
pub fn trace_transitive_includes_many(
    repo_root: &Path,
    source_relpaths: &[String],
    include_dirs: &[String],
) -> Result<TransitiveIncludesResult, SidecarError> {
    let mut pinned = BTreeMap::new();
    let mut included_by_any = BTreeSet::new();
    walk_include_edges(
        repo_root,
        source_relpaths.iter().map(String::as_str),
        include_dirs,
        true,
        |rel, bytes| {
            pinned.insert(
                rel.to_owned(),
                PinnedHeader {
                    relpath: rel.to_owned(),
                    sha256: sha256_bytes(bytes),
                    size_bytes: bytes.len() as u64,
                },
            );
        },
        |current, candidate, _| {
            if candidate != current {
                included_by_any.insert(candidate.to_owned());
            }
            Ok(())
        },
    )?;

    let roots_set: BTreeSet<_> = source_relpaths.iter().cloned().collect();
    let headers: Vec<PinnedHeader> = included_by_any
        .iter()
        .filter_map(|rel| pinned.get(rel).cloned())
        .collect();
    let external_headers: Vec<PinnedHeader> = headers
        .iter()
        .filter(|h| !roots_set.contains(&h.relpath))
        .cloned()
        .collect();

    let digest_pairs: Vec<(&str, &str)> = headers
        .iter()
        .map(|h| (h.relpath.as_str(), h.sha256.as_str()))
        .collect();
    let transitive_headers_sha256 = canonical_json_sha256(&json!(digest_pairs))?;

    Ok(TransitiveIncludesResult {
        roots: roots_set.into_iter().collect(),
        headers,
        external_headers,
        transitive_headers_sha256,
    })
}

/// Test membership without producing a digest or materializing the header list.
/// A match stops predicate calls, but every remaining edge must still be checked.
pub fn any_transitive_include_matches(
    repo_root: &Path,
    source_relpath: &str,
    include_dirs: &[String],
    mut matches: impl FnMut(&str) -> bool,
) -> Result<bool, SidecarError> {
    let mut found = false;
    // The root starts in visited, but a non-self cycle can include it as a header.
    let mut tested_root = false;
    walk_include_edges(
        repo_root,
        [source_relpath],
        include_dirs,
        false,
        |_, _| {},
        |current, candidate, first_visit| {
            // Re-verify repeat edges live because the caller's `matches` predicate
            // runs during traversal. First-visit files were just read via
            // `strict_contained_path` + `read_regular_bytes`.
            if !first_visit {
                let cand_full = strict_contained_path(repo_root, candidate)?;
                open_regular_no_symlink(&cand_full)?;
            }
            if !found
                && (first_visit
                    || (!tested_root && candidate == source_relpath && candidate != current))
            {
                tested_root |= candidate == source_relpath;
                found = matches(candidate);
            }
            Ok(())
        },
    )?;
    Ok(found)
}

#[cfg(test)]
std::thread_local! {
    static INCLUDE_FILE_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static INCLUDE_DIRECTIVE_PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn read_and_parse_once(
    repo_root: &Path,
    relpath: &str,
    on_read: &mut impl FnMut(&str, &[u8]),
) -> Result<Vec<IncludeDirective>, SidecarError> {
    let full = strict_contained_path(repo_root, relpath)?;
    let bytes = read_regular_bytes(&full)?;
    #[cfg(test)]
    INCLUDE_FILE_READS.with(|c| c.set(c.get() + 1));
    on_read(relpath, &bytes);
    let text = String::from_utf8_lossy(&bytes);
    #[cfg(test)]
    INCLUDE_DIRECTIVE_PARSES.with(|c| c.set(c.get() + 1));
    Ok(parse_include_directives(&text))
}

fn walk_include_edges<'a>(
    repo_root: &Path,
    source_relpaths: impl IntoIterator<Item = &'a str>,
    include_dirs: &[String],
    cache_path_existence: bool,
    mut on_read: impl FnMut(&str, &[u8]),
    mut visit: impl FnMut(&str, &str, bool) -> Result<(), SidecarError>,
) -> Result<(), SidecarError> {
    reject_symlink_ancestors(repo_root, None)?;
    let root_meta = fs::symlink_metadata(repo_root).map_err(|e| SidecarError::Integrity {
        path: repo_root.display().to_string(),
        message: format!("failed to stat repository root: {e}"),
    })?;
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return Err(SidecarError::Integrity {
            path: repo_root.display().to_string(),
            message: "repository root must be a regular non-symlink directory".to_string(),
        });
    }

    let effective_inc_dirs: Vec<String> = if include_dirs.is_empty() {
        DEFAULT_INCLUDE_DIRS
            .iter()
            .map(|s| (*s).to_string())
            .collect()
    } else {
        include_dirs.to_vec()
    };

    let mut visited = BTreeSet::new();
    let mut stack: Vec<(String, Vec<IncludeDirective>)> = Vec::new();
    let mut exists_cache = cache_path_existence.then(HashMap::new);

    for src in source_relpaths {
        if !is_normalized_relpath(src) {
            return Err(SidecarError::Integrity {
                path: src.to_owned(),
                message: "root source path must be a normalized repository-relative path"
                    .to_string(),
            });
        }
        if visited.insert(src.to_owned()) {
            // Fail closed if root is missing, symlinked, or escapes repo_root,
            // reading and parsing its directives once for the entire walk.
            let directives = read_and_parse_once(repo_root, src, &mut on_read)?;
            if let Some(ref mut map) = exists_cache {
                map.insert(src.to_owned(), true);
            }
            stack.push((src.to_owned(), directives));
        }
    }

    while let Some((current, directives)) = stack.pop() {
        for dir in &directives {
            if let Some(cand_rel) = resolve_include_target(
                repo_root,
                &current,
                dir,
                &effective_inc_dirs,
                exists_cache.as_mut(),
            )? {
                let first_visit = visited.insert(cand_rel.clone());
                if first_visit {
                    let cand_directives = read_and_parse_once(repo_root, &cand_rel, &mut on_read)?;
                    visit(&current, &cand_rel, true)?;
                    stack.push((cand_rel, cand_directives));
                } else {
                    visit(&current, &cand_rel, false)?;
                }
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::TempDir;

    #[test]
    fn per_walk_cache_reads_and_parses_each_unique_file_once_on_diamonds_and_cycles() {
        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        fs::create_dir_all(root.join("include/demo")).unwrap();
        fs::write(
            root.join("include/demo/root.hh"),
            "#include \"a.hh\"\n#include \"b.hh\"\n#include \"a.hh\"\n#include <vector>\n",
        )
        .unwrap();
        fs::write(
            root.join("include/demo/a.hh"),
            "#include \"shared.hh\"\n#include \"b.hh\"\n#include <vector>\n",
        )
        .unwrap();
        fs::write(
            root.join("include/demo/b.hh"),
            "#include \"shared.hh\"\n#include \"root.hh\"\n#include <vector>\n",
        )
        .unwrap();
        fs::write(
            root.join("include/demo/shared.hh"),
            "#include \"a.hh\"\n#include \"shared.hh\"\nint shared();\n",
        )
        .unwrap();

        let inc_dirs = vec!["include".to_string()];

        INCLUDE_FILE_READS.with(|c| c.set(0));
        INCLUDE_DIRECTIVE_PARSES.with(|c| c.set(0));
        let trace = trace_transitive_includes(root, "include/demo/root.hh", &inc_dirs).unwrap();
        let reads = INCLUDE_FILE_READS.with(|c| c.get());
        let parses = INCLUDE_DIRECTIVE_PARSES.with(|c| c.get());

        // 4 unique files (root.hh, a.hh, b.hh, shared.hh): each read and parsed exactly once.
        assert_eq!(reads, 4, "expected 1 read per unique file");
        assert_eq!(parses, 4, "expected 1 directive parse per unique file");

        let headers: Vec<&str> = trace.headers.iter().map(|h| h.relpath.as_str()).collect();
        assert_eq!(
            headers,
            vec![
                "include/demo/a.hh",
                "include/demo/b.hh",
                "include/demo/root.hh",
                "include/demo/shared.hh",
            ]
        );
        let external: Vec<&str> = trace
            .external_headers
            .iter()
            .map(|h| h.relpath.as_str())
            .collect();
        assert_eq!(
            external,
            vec![
                "include/demo/a.hh",
                "include/demo/b.hh",
                "include/demo/shared.hh",
            ]
        );

        // any_transitive_include_matches also reads/parses each unique file at most once.
        INCLUDE_FILE_READS.with(|c| c.set(0));
        INCLUDE_DIRECTIVE_PARSES.with(|c| c.set(0));
        let found = any_transitive_include_matches(
            root,
            "include/demo/root.hh",
            &inc_dirs,
            |rel| rel == "include/demo/shared.hh",
        )
        .unwrap();
        assert!(found);
        assert_eq!(INCLUDE_FILE_READS.with(|c| c.get()), 4);
        assert_eq!(INCLUDE_DIRECTIVE_PARSES.with(|c| c.get()), 4);
    }
}
