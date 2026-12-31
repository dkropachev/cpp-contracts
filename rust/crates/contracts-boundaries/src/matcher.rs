//! Target-name, C++ template-argument-stripped symbol, glob/regex pattern,
//! and source-path boundary matching.

use regex::Regex;
use std::cell::LazyCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;

use crate::model::{BoundaryEntry, BoundaryRegistry};

fn operator_angle_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^\boperator\s*(?:<=>|<<=|>>=|<<|>>|<=|>=|->|<|>)").expect("valid regex")
    })
}

fn scope_sep_ws_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\s*::\s*").expect("valid regex"))
}

/// Exact Python `fnmatch.fnmatchcase` implementation supporting `*`, `?`,
/// `[seq]`, and `[!seq]` character classes without special treatment of `/`.
pub fn fnmatchcase(text: &str, pattern: &str) -> bool {
    let t: Vec<char> = text.chars().collect();
    let p: Vec<char> = pattern.chars().collect();
    fnmatch_slice(&t, &p)
}

fn fnmatch_slice(text: &[char], pat: &[char]) -> bool {
    let (mut ti, mut pi) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_ti: usize = 0;

    while ti < text.len() {
        if pi < pat.len() {
            match pat[pi] {
                '*' => {
                    star_pi = Some(pi);
                    pi += 1;
                    star_ti = ti;
                    continue;
                }
                '?' => {
                    ti += 1;
                    pi += 1;
                    continue;
                }
                '[' => {
                    if let Some((matched, next_pi)) = match_bracket(text[ti], &pat[pi..]) {
                        if matched {
                            ti += 1;
                            pi += next_pi;
                            continue;
                        }
                    } else if text[ti] == '[' {
                        ti += 1;
                        pi += 1;
                        continue;
                    }
                }
                c if c == text[ti] => {
                    ti += 1;
                    pi += 1;
                    continue;
                }
                _ => {}
            }
        }

        if let Some(sp) = star_pi {
            star_ti += 1;
            ti = star_ti;
            pi = sp + 1;
        } else {
            return false;
        }
    }

    while pi < pat.len() && pat[pi] == '*' {
        pi += 1;
    }
    pi == pat.len()
}

fn match_bracket(ch: char, pat: &[char]) -> Option<(bool, usize)> {
    // pat[0] == '['
    let mut i = 1usize;
    if i >= pat.len() {
        return None;
    }
    let negate = if pat[i] == '!' {
        i += 1;
        true
    } else {
        false
    };
    if i < pat.len() && pat[i] == ']' {
        i += 1;
    }
    let start = i;
    while i < pat.len() && pat[i] != ']' {
        i += 1;
    }
    if i >= pat.len() {
        // Unclosed '[' treated literally.
        return None;
    }
    let content_start = if negate { 2 } else { 1 };
    let chars = &pat[content_start..i];
    let _ = start;
    let mut found = false;
    let mut j = 0;
    while j < chars.len() {
        if j + 2 < chars.len() && chars[j + 1] == '-' {
            let lo = chars[j];
            let hi = chars[j + 2];
            if lo <= ch && ch <= hi {
                found = true;
            }
            j += 3;
        } else {
            if chars[j] == ch {
                found = true;
            }
            j += 1;
        }
    }
    let matched = if negate { !found } else { found };
    Some((matched, i + 1))
}

/// Strip balanced (including nested) C++ template argument lists `<...>`.
///
/// Mirrors Seastar `policy.py::_strip_template_args`:
/// - Tracks nested grouping delimiters `(...)`, `[...]`, `{...}` inside template
///   arguments so `<` / `>` inside NTTPs do not corrupt nesting.
/// - Preserves C++ `operator<`, `operator<=`, `operator<<`, `operator>>`,
///   `operator<=>`, `operator->` tokens at depth 0 and skips them inside `<...>`.
/// - Ignores quoted string/char literals and `->` trailing return arrows inside `<...>`.
pub fn strip_template_args(symbol: &str) -> String {
    let mut out = String::with_capacity(symbol.len());
    let bytes = symbol.as_bytes();
    let n = bytes.len();
    let mut depth: usize = 0;
    let mut group_stack: Vec<u8> = Vec::new();
    let mut open_idx: Option<usize> = None;
    let mut i: usize = 0;

    let op_re = operator_angle_re();

    while i < n {
        // Match operator<...> / operator-> at word boundary
        let at_word_boundary = i == 0 || !is_ident_byte(bytes[i - 1]);
        if at_word_boundary && symbol[i..].starts_with("operator") {
            if let Some(m) = op_re.find(&symbol[i..]) {
                if depth == 0 {
                    out.push_str(m.as_str());
                }
                i += m.end();
                continue;
            }
        }

        let ch = symbol[i..].chars().next().expect("valid utf8");
        let ch_len = ch.len_utf8();

        if depth == 0 {
            if ch == '<' {
                open_idx = Some(i);
                depth = 1;
            } else {
                out.push(ch);
            }
            i += ch_len;
            continue;
        }

        // Inside template arguments (depth > 0)
        if ch == '\'' || ch == '"' {
            let quote = ch;
            i += ch_len;
            while i < n {
                let c = symbol[i..].chars().next().expect("valid utf8");
                if c == '\\' && i + 1 < n {
                    i += 1;
                    let esc = symbol[i..].chars().next().expect("valid utf8");
                    i += esc.len_utf8();
                    continue;
                }
                i += c.len_utf8();
                if c == quote {
                    break;
                }
            }
            continue;
        }

        if symbol[i..].starts_with("->") {
            i += 2;
            continue;
        }

        match ch {
            '(' => {
                group_stack.push(b')');
                i += 1;
                continue;
            }
            '[' => {
                group_stack.push(b']');
                i += 1;
                continue;
            }
            '{' => {
                group_stack.push(b'}');
                i += 1;
                continue;
            }
            _ => {}
        }

        if let Some(&expected_close) = group_stack.last() {
            if ch.is_ascii() && (ch as u8) == expected_close {
                group_stack.pop();
            }
            i += ch_len;
            continue;
        }

        if ch == '<' {
            depth += 1;
        } else if ch == '>' {
            depth -= 1;
        }
        i += ch_len;
    }

    if depth > 0 {
        if let Some(idx) = open_idx {
            out.push_str(&symbol[idx..]);
        }
    }
    out
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Produce canonical target-name variants for exact and template-stripped matching.
pub fn target_name_candidates(target_name: &str) -> Vec<String> {
    let raw = target_name.trim();
    if raw.is_empty() {
        return Vec::new();
    }
    let mut candidates = Vec::new();
    let mut add = |val: &str| {
        let cleaned = val.trim();
        if !cleaned.is_empty() && !candidates.iter().any(|c| c == cleaned) {
            candidates.push(cleaned.to_string());
        }
    };

    add(raw);
    if !raw.bytes().any(|b| matches!(b, b':' | b'<')) {
        return candidates;
    }
    let spaced = scope_sep_ws_re().replace_all(raw, "::").into_owned();
    let mut no_leading = spaced.as_str();
    while let Some(rest) = no_leading.strip_prefix("::") {
        no_leading = rest.trim();
    }
    add(no_leading);

    let stripped_raw = strip_template_args(no_leading);
    let stripped_spaced = scope_sep_ws_re()
        .replace_all(&stripped_raw, "::")
        .into_owned();
    let mut stripped_tpl = stripped_spaced.as_str();
    while let Some(rest) = stripped_tpl.strip_prefix("::") {
        stripped_tpl = rest.trim();
    }
    add(stripped_tpl);

    candidates
}

struct Candidate {
    raw: String,
    lower: String,
    chars: Vec<char>,
    lower_chars: Option<Vec<char>>,
}

impl Candidate {
    fn new(raw: String) -> Self {
        let lower = raw.to_lowercase();
        Self {
            chars: raw.chars().collect(),
            lower_chars: (lower != raw).then(|| lower.chars().collect()),
            raw,
            lower,
        }
    }
}

enum Pattern {
    Regex(Regex),
    Glob(Vec<char>, Option<Vec<char>>),
}

struct NameRule {
    id: String,
    patterns: Vec<Pattern>,
}

impl NameRule {
    fn new(entry: &BoundaryEntry) -> Self {
        let mut out_compiled = HashMap::new();
        Self::with_compiled_regexes(entry, &HashMap::new(), &mut out_compiled)
    }

    fn with_compiled_regexes(
        entry: &BoundaryEntry,
        compiled: &HashMap<&str, Regex>,
        out_compiled: &mut HashMap<String, Regex>,
    ) -> Self {
        // Registry validation rejects invalid expressions before verification.
        let patterns = entry
            .target_patterns
            .iter()
            .filter_map(|pattern| match pattern.strip_prefix("re:") {
                Some(re) => {
                    if let Some(existing) = out_compiled.get(re) {
                        Some(Pattern::Regex(existing.clone()))
                    } else if let Some(existing) = compiled.get(re) {
                        out_compiled.insert(re.to_string(), existing.clone());
                        Some(Pattern::Regex(existing.clone()))
                    } else {
                        #[cfg(test)]
                        crate::validate::record_regex_compile();
                        let built = Regex::new(re).ok()?;
                        out_compiled.insert(re.to_string(), built.clone());
                        Some(Pattern::Regex(built))
                    }
                }
                None => {
                    let lower = pattern.to_lowercase();
                    Some(Pattern::Glob(
                        pattern.chars().collect(),
                        (lower != *pattern).then(|| lower.chars().collect()),
                    ))
                }
            })
            .collect();
        Self {
            id: entry.id.to_lowercase(),
            patterns,
        }
    }
    fn matches(&self, candidate: &Candidate) -> bool {
        self.id == candidate.lower
            || self.patterns.iter().any(|p| match p {
                Pattern::Regex(re) => re.is_match(&candidate.raw),
                Pattern::Glob(raw, lower) => {
                    fnmatch_slice(&candidate.chars, raw)
                        || ((candidate.lower_chars.is_some() || lower.is_some())
                            && fnmatch_slice(
                                candidate.lower_chars.as_deref().unwrap_or(&candidate.chars),
                                lower.as_deref().unwrap_or(raw),
                            ))
                }
            })
    }
}

/// Return true on an ID, glob or regex match, including template-stripped names.
pub fn entry_matches_target_name(entry: &BoundaryEntry, target_name: &str) -> bool {
    let rule = NameRule::new(entry);
    target_name_candidates(target_name)
        .into_iter()
        .map(Candidate::new)
        .any(|c| rule.matches(&c))
}

fn extract_generated_relpath(rel_posix: &str, generated_paths: &HashSet<String>) -> Option<String> {
    if generated_paths.contains(rel_posix) {
        return Some(rel_posix.to_string());
    }
    let parts: Vec<&str> = rel_posix.split('/').collect();
    for (idx, part) in parts.iter().enumerate() {
        if *part == "gen" {
            let candidate = parts[idx..].join("/");
            if generated_paths.contains(&candidate) {
                return Some(candidate);
            }
        }
    }
    None
}

fn lexical_normalize(path: &Path) -> Option<PathBuf> {
    let mut out = PathBuf::new();
    let is_abs = path.is_absolute();
    for comp in path.components() {
        match comp {
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::Normal(seg) => out.push(seg),
            Component::ParentDir => {
                if !out.pop() {
                    if !is_abs {
                        return None;
                    }
                } else if is_abs && out.as_os_str().is_empty() {
                    out.push("/");
                }
            }
        }
    }
    Some(out)
}

fn path_to_posix(path: &Path) -> String {
    path.components()
        .filter_map(|c| match c {
            Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect::<Vec<_>>()
        .join("/")
}

/// Normalize a target source file path to a repository-relative POSIX path, fail-closed.
///
/// Handles relative paths staying inside `repo_root`, absolute paths inside `repo_root`,
/// leading-slash repo-root-relative paths (e.g. `/src/net/tls_openssl.cc`), and
/// build-tree `gen/` prefixes for `generated = true` registry sources.
pub fn normalize_target_source_path(
    source_file: &str,
    repo_root: &Path,
    generated_paths: &HashSet<String>,
) -> Result<String, String> {
    if source_file.trim().is_empty() {
        return Err(format!(
            "target source file path must be a nonempty string: {source_file:?}"
        ));
    }
    if source_file.contains('\0') {
        return Err(format!(
            "target source file path must not contain embedded NUL bytes: {source_file:?}"
        ));
    }

    let root = std::fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
    let raw = source_file.trim().replace('\\', "/");

    if raw.starts_with('/') {
        let abs_path = Path::new(&raw);
        let resolved_abs = std::fs::canonicalize(abs_path)
            .ok()
            .or_else(|| lexical_normalize(abs_path))
            .ok_or_else(|| format!("source path could not be resolved: {source_file:?}"))?;

        if let Ok(rel_path) = resolved_abs.strip_prefix(&root) {
            let rel = path_to_posix(rel_path);
            if rel.is_empty() {
                return Err(format!(
                    "source path resolves to repository root directory: {source_file:?}"
                ));
            }
            if let Some(gen) = extract_generated_relpath(&rel, generated_paths) {
                return Ok(gen);
            }
            return Ok(rel);
        }

        // Try leading-slash repo-root-relative form (e.g. `/src/net/tls_openssl.cc`)
        let stripped = raw.trim_start_matches('/');
        if stripped.is_empty() {
            return Err(format!(
                "source path escapes repository root: {source_file:?}"
            ));
        }
        let joined = root.join(stripped);
        let resolved_stripped = std::fs::canonicalize(&joined)
            .ok()
            .or_else(|| lexical_normalize(&joined))
            .ok_or_else(|| format!("source path escapes repository root: {source_file:?}"))?;

        if !resolved_stripped.starts_with(&root) {
            return Err(format!(
                "source path escapes repository root: {source_file:?}"
            ));
        }
        let rel = path_to_posix(
            resolved_stripped
                .strip_prefix(&root)
                .map_err(|_| format!("source path escapes repository root: {source_file:?}"))?,
        );
        if rel.is_empty() {
            return Err(format!(
                "source path escapes repository root: {source_file:?}"
            ));
        }
        if let Some(gen) = extract_generated_relpath(&rel, generated_paths) {
            return Ok(gen);
        }
        if root.join(&rel).exists() {
            return Ok(rel);
        }
        return Err(format!(
            "absolute source path is outside repository root or unresolvable: {source_file:?}"
        ));
    }

    let joined = root.join(&raw);
    let resolved_rel = std::fs::canonicalize(&joined)
        .ok()
        .or_else(|| lexical_normalize(&joined))
        .ok_or_else(|| format!("source path escapes repository root: {source_file:?}"))?;

    if !resolved_rel.starts_with(&root) {
        return Err(format!(
            "source path escapes repository root: {source_file:?}"
        ));
    }
    let rel = path_to_posix(
        resolved_rel
            .strip_prefix(&root)
            .map_err(|_| format!("source path escapes repository root: {source_file:?}"))?,
    );
    if rel.is_empty() {
        return Err(format!(
            "source path resolves to repository root directory: {source_file:?}"
        ));
    }
    if let Some(gen) = extract_generated_relpath(&rel, generated_paths) {
        return Ok(gen);
    }
    Ok(rel)
}

struct Rule {
    name: NameRule,
    has_whole_file: bool,
}

type WholeFileIndex<'a> = HashMap<&'a str, Vec<usize>>;

/// Prepared once for a validated registry. Do not cache normalized paths
/// across lookups. The meaning of a path depends on the live filesystem.
pub struct BoundaryMatcher<'a> {
    registry: &'a BoundaryRegistry,
    rules: Vec<Rule>,
    compiled_regexes: HashMap<String, Regex>,
    scan_budget: AtomicUsize,
    whole_files: OnceLock<WholeFileIndex<'a>>,
    entries_by_id: HashMap<&'a str, &'a BoundaryEntry>,
    generated_paths: HashSet<String>,
}

impl<'a> BoundaryMatcher<'a> {
    pub fn new(registry: &'a BoundaryRegistry) -> Self {
        Self::with_compiled_regexes(registry, &HashMap::new())
    }

    pub(crate) fn with_compiled_regexes(
        registry: &'a BoundaryRegistry,
        compiled: &HashMap<&str, Regex>,
    ) -> Self {
        let mut generated_paths = HashSet::new();
        let mut compiled_regexes = HashMap::with_capacity(compiled.len());
        let mut scan_budget = 0;
        let rules = registry
            .entries
            .iter()
            .map(|entry| {
                let mut has_whole_file = false;
                for source in &entry.sources {
                    if source.generated && !source.path.trim().is_empty() {
                        generated_paths.insert(source.path.clone());
                    }
                    has_whole_file |= source.scope == "whole-file";
                }
                if has_whole_file {
                    scan_budget += entry.sources.len();
                }
                Rule {
                    name: NameRule::with_compiled_regexes(entry, compiled, &mut compiled_regexes),
                    has_whole_file,
                }
            })
            .collect();
        Self {
            registry,
            scan_budget: AtomicUsize::new(scan_budget),
            whole_files: OnceLock::new(),
            rules,
            compiled_regexes,
            entries_by_id: registry
                .entries
                .iter()
                .map(|e| (e.id.as_str(), e))
                .collect(),
            generated_paths,
        }
    }

    pub(crate) fn registry(&self) -> &'a BoundaryRegistry {
        self.registry
    }

    pub(crate) fn compiled_regexes(&self) -> &HashMap<String, Regex> {
        &self.compiled_regexes
    }

    pub(crate) fn normalize_source_path(
        &self,
        source_file: &str,
        repo_root: &Path,
    ) -> Result<String, String> {
        normalize_target_source_path(source_file, repo_root, &self.generated_paths)
    }

    // Wait until single-file queries have scanned the equivalent of a full
    // pass over eligible sources. Cheap early hits can stay on the direct path.
    // The counter only guides setup. OnceLock publishes the registry data.
    fn single_file_index(&self) -> Option<&WholeFileIndex<'a>> {
        if let Some(files) = self.whole_files.get() {
            return Some(files);
        }
        if self.scan_budget.load(Ordering::Relaxed) != 0 {
            return None;
        }
        Some(self.whole_files.get_or_init(|| {
            let mut files = WholeFileIndex::new();
            for (index, entry) in self.registry.entries.iter().enumerate() {
                if !self.rules[index].has_whole_file {
                    continue;
                }
                for source in &entry.sources {
                    if source.scope == "whole-file" {
                        files.entry(&source.path).or_default().push(index);
                    }
                }
            }
            files
        }))
    }

    // Positions are in registry order. A lookup can consume this slice
    // alongside the rule loop without allocating a per-target membership set.
    fn indexed_positions(&self, source_files: &[String], repo_root: &Path) -> Option<&[usize]> {
        let [raw] = source_files else {
            return None;
        };
        let files = self.single_file_index()?;
        if files.is_empty() {
            return Some(&[]);
        }
        let positions = self
            .normalize_source_path(raw, repo_root)
            .ok()
            .and_then(|path| files.get(path.as_str()));
        Some(positions.map_or(&[], Vec::as_slice))
    }

    pub fn match_target(
        &self,
        target_names: &[String],
        source_files: &[String],
        explicit_boundary_id: Option<&str>,
        repo_root: &Path,
    ) -> Vec<&'a BoundaryEntry> {
        let mut matched = Vec::new();
        let mut seen = BTreeSet::new();
        let names: Vec<_> = target_names
            .iter()
            .flat_map(|name| target_name_candidates(name))
            .map(Candidate::new)
            .collect();
        if let Some(entry) = explicit_boundary_id.and_then(|id| self.entries_by_id.get(id).copied())
        {
            matched.push(entry);
            seen.insert(entry.id.as_str());
        }

        // With multiple paths, scan each rule until its first hit instead of
        // walking overlapping lists of positions for every supplied path.
        let indexed = LazyCell::new(|| self.indexed_positions(source_files, repo_root));
        let mut cursor = 0;
        let mut scanned = 0;
        let files = LazyCell::new(|| {
            source_files
                .iter()
                .filter_map(|raw| self.normalize_source_path(raw, repo_root).ok())
                .collect::<HashSet<_>>()
        });
        let mut matches_file = |index: usize, entry: &BoundaryEntry| {
            if let Some(positions) = *indexed {
                while positions.get(cursor).is_some_and(|&pos| pos < index) {
                    cursor += 1;
                }
                return positions.get(cursor) == Some(&index);
            }
            if source_files.is_empty() {
                return false;
            }
            let hit = entry
                .sources
                .iter()
                .position(|s| s.scope == "whole-file" && files.contains(&s.path));
            scanned += hit.map_or(entry.sources.len(), |i| i + 1);
            hit.is_some()
        };
        for (index, entry) in self.registry.entries.iter().enumerate() {
            if seen.contains(entry.id.as_str()) {
                continue;
            }
            let rule = &self.rules[index];
            if names.iter().any(|c| rule.name.matches(c))
                || (rule.has_whole_file && matches_file(index, entry))
            {
                matched.push(entry);
                seen.insert(entry.id.as_str());
            }
        }
        if scanned != 0 && source_files.len() == 1 {
            let mut remaining = self.scan_budget.load(Ordering::Relaxed);
            while remaining != 0 {
                match self.scan_budget.compare_exchange_weak(
                    remaining,
                    remaining.saturating_sub(scanned),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => break,
                    Err(current) => remaining = current,
                }
            }
        }
        matched
    }
}

/// For repeated target lookups, use a single `BoundaryMatcher` per registry.
pub fn match_target_boundaries<'a>(
    registry: &'a BoundaryRegistry,
    target_names: &[String],
    source_files: &[String],
    explicit_boundary_id: Option<&str>,
    repo_root: &Path,
) -> Vec<&'a BoundaryEntry> {
    BoundaryMatcher::new(registry).match_target(
        target_names,
        source_files,
        explicit_boundary_id,
        repo_root,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_registry_toml;

    #[test]
    fn only_repeated_single_file_membership_queries_build_the_index() {
        let mut registry =
            parse_registry_toml(include_str!("../tests/fixtures/native-boundaries.toml")).unwrap();
        let mut symbol = registry.entries[0].clone();
        symbol.id = "ffi/symbol".into();
        symbol.sources[0].scope = "symbol-scoped".into();
        symbol.target_patterns = vec!["symbol".into()];
        registry.entries.push(symbol);
        let matcher = BoundaryMatcher::new(&registry);
        let root = Path::new(".");
        let files = ["src/tls.cc".into(), "other.cc".into()];
        for _ in 0..2 {
            matcher.match_target(&["demo::tls::send".into()], &files[..1], None, root);
            matcher.match_target(&[], &files, None, root);
        }
        assert_eq!(matcher.scan_budget.load(Ordering::Relaxed), 1);
        for indexed in [false, true] {
            let hits = matcher.match_target(&[], &files[..1], None, root);
            assert_eq!(hits, [&registry.entries[0]]);
            assert_eq!(matcher.whole_files.get().is_some(), indexed);
        }
    }

    #[test]
    fn early_whole_file_hits_do_not_trigger_a_full_index_build() {
        let mut registry =
            parse_registry_toml(include_str!("../tests/fixtures/native-boundaries.toml")).unwrap();
        let sources = &mut registry.entries[0].sources;
        let first = sources[0].clone();
        for i in 0..100 {
            let mut source = first.clone();
            source.path = format!("src/z{i:02}.cc");
            sources.push(source);
        }
        let matcher = BoundaryMatcher::new(&registry);
        let root = Path::new(".");
        let files = [first.path];
        let hits = matcher.match_target(&[], &files, None, root);
        assert_eq!(hits, [&registry.entries[0]]);
        let mut report = crate::build_compliant_template(&registry, false);
        report["targets"] = serde_json::json!([{"file":files[0], "verdict":"proved"}]);
        let audit = matcher.evaluate_report(&report, root, false).unwrap();
        assert_eq!(audit.violations[0].code, "forbidden_verdict");
        assert_eq!(matcher.scan_budget.load(Ordering::Relaxed), 99);
        assert!(matcher.whole_files.get().is_none());
    }
}
