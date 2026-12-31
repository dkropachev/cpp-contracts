//! Streaming Clang JSON AST extractor for explicitly deleted C++ declarations.
//!
//! Only declarations explicitly marked `= delete` in C++ source (`explicitlyDeleted: true`
//! and `isImplicit != true`) at the exact bound `(file, line, column, offset)` are admitted.
//! Implicitly deleted special members, defaulted declarations, ambiguous locations, and
//! locations where any AST occurrence is not explicitly deleted are rejected fail-closed.

use crate::CppFrontendError;
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, Cursor};
use std::path::Path;

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct DeletedDeclaration {
    pub kind: String,
    pub name: String,
    pub signature: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mangled_name: Option<String>,
    pub owner_file: String,
    pub line: u64,
    pub column: u64,
    pub offset: u64,
}

/// A source hint only. The bound Clang declaration must still be explicitly
/// deleted. Accept compact and multiline spelling without consuming a body
/// or a neighboring declaration.
pub fn candidate(lines: &[String]) -> bool {
    let mut after_eq = false;
    for line in lines.iter().take(12) {
        let text = line.split_once("//").map_or(line.as_str(), |(prefix, _)| prefix);
        for (i, c) in text.char_indices() {
            if matches!(c, ';' | '{' | '}') {
                return false;
            }
            if after_eq && !c.is_whitespace() {
                let rest = &text[i..];
                if let Some(tail) = rest.strip_prefix("delete") {
                    if !tail.starts_with(|c: char| c.is_alphanumeric() || c == '_') {
                        return true;
                    }
                }
                after_eq = false;
            }
            if c == '=' {
                after_eq = true;
            }
        }
    }
    false
}

/// Check the entire no-call contract independently of the Clang observation.
/// A false postcondition alone says nothing about permitted calls.
pub fn contract_excludes_call(t: &TargetBlock) -> bool {
    t.clauses.len() == 4
        && matches!(t.requires().as_slice(), [c] if c.text == "false")
        && matches!(t.ensures().as_slice(), [c] if c.text == "false")
        && matches!(t.throws().as_slice(), [c] if c.text == "false")
        && matches!(t.modifies().as_slice(), [c] if c.text == "nothing")
}

fn normalize_decl_name(raw: &str) -> &str {
    let trimmed = raw.trim();
    if trimmed.starts_with("operator") {
        trimmed
    } else {
        trimmed.split('<').next().unwrap_or(trimmed)
    }
}

fn decl_name_matches(block: &TargetBlock, node_name: &str) -> bool {
    // qualified_name already omits the argument list. Parentheses may
    // identify an anonymous scope or be part of operator().
    let (_, tail) = contracts_sidecar::hygiene::split_owner_and_fn(&block.qualified_name);
    let expected = normalize_decl_name(&tail);
    let actual = normalize_decl_name(node_name);
    !expected.is_empty() && actual == expected
}

fn is_supported_decl_kind(kind: &str) -> bool {
    matches!(
        kind,
        "CXXConstructorDecl"
            | "CXXMethodDecl"
            | "CXXDestructorDecl"
            | "CXXConversionDecl"
            | "FunctionDecl"
    )
}

fn inspect_chunk(
    root: &Path,
    part: &str,
    files: &BTreeMap<std::path::PathBuf, Vec<String>>,
    wanted: &BTreeMap<(std::path::PathBuf, u64, u64, u64), Option<&TargetBlock>>,
    found: &mut BTreeMap<String, DeletedDeclaration>,
    poisoned: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    let Some((_, rest)) = part.split_once("\"file\": \"") else {
        return Ok(());
    };
    let Some((file_str, _)) = rest.split_once('"') else {
        return Ok(());
    };
    let Some(offsets) = files.get(Path::new(file_str)) else {
        return Ok(());
    };
    if !offsets.iter().any(|marker| part.contains(marker)) {
        return Ok(());
    }

    let decl: Value = crate::ast_json::declaration(part).map_err(|e| {
        CppFrontendError::NativeReplay(format!("invalid Clang JSON AST chunk: {e}"))
    })?;
    let Some(file) = decl["loc"]["file"].as_str() else {
        return Ok(());
    };
    let path = Path::new(file);
    if !path.starts_with(root) {
        return Ok(());
    }

    let mut stack = vec![&decl];
    while let Some(node) = stack.pop() {
        let loc = &node["loc"];
        if loc["file"].as_str().is_some_and(|f| f != file) {
            continue;
        }
        let kind = node["kind"].as_str().unwrap_or_default();
        if is_supported_decl_kind(kind) {
            if let (Some(line), Some(col), Some(offset)) = (
                loc["line"].as_u64(),
                loc["col"].as_u64(),
                loc["offset"].as_u64(),
            ) {
                if let Some(Some(block)) = wanted.get(&(path.to_path_buf(), line, col, offset)) {
                    let id = &block.bind.id;
                    if poisoned.contains(id) {
                        continue;
                    }
                    let node_name = node["name"].as_str().unwrap_or_default();
                    let is_explicitly_deleted = node["explicitlyDeleted"] == true
                        && node["isImplicit"] != true
                        && decl_name_matches(block, node_name);
                    if !is_explicitly_deleted {
                        found.remove(id);
                        poisoned.insert(id.clone());
                        continue;
                    }
                    let signature = node["type"]["desugaredQualType"]
                        .as_str()
                        .or_else(|| node["type"]["qualType"].as_str())
                        .unwrap_or_default()
                        .to_string();
                    let mangled_name = node["mangledName"]
                        .as_str()
                        .filter(|s| !s.is_empty())
                        .map(ToString::to_string);
                    let record = DeletedDeclaration {
                        kind: kind.to_string(),
                        name: node_name.to_string(),
                        signature,
                        mangled_name,
                        owner_file: block.bind.owner.file.clone(),
                        line,
                        column: col,
                        offset,
                    };
                    if let Some(existing) = found.get(id) {
                        // Multiple instantiations at the exact same source location are
                        // allowed only when they agree on declaration kind and normalized name.
                        if existing.kind != record.kind
                            || normalize_decl_name(&existing.name)
                                != normalize_decl_name(&record.name)
                        {
                            found.remove(id);
                            poisoned.insert(id.clone());
                        }
                    } else {
                        found.insert(id.clone(), record);
                    }
                }
            }
        } else if let Some(inner) = node["inner"].as_array() {
            stack.extend(inner.iter());
        }
    }

    Ok(())
}

/// Incremental top-level AST chunk extractor for explicitly deleted C++ declarations.
/// Allows callers to share a single Clang `-ast-dump=json` stream across multiple extractors.
pub struct DeletedExtractor<'a> {
    root: &'a Path,
    wanted: BTreeMap<(std::path::PathBuf, u64, u64, u64), Option<&'a TargetBlock>>,
    files: BTreeMap<std::path::PathBuf, Vec<String>>,
    found: BTreeMap<String, DeletedDeclaration>,
    poisoned: BTreeSet<String>,
}

impl<'a> DeletedExtractor<'a> {
    pub fn new(root: &'a Path, targets: &[&'a TargetBlock]) -> Self {
        let mut wanted: BTreeMap<(std::path::PathBuf, u64, u64, u64), Option<&'a TargetBlock>> =
            BTreeMap::new();
        for t in targets {
            let loc = &t.bind.owner;
            if let (Some(col), Some(offset)) = (loc.column, loc.offset) {
                wanted
                    .entry((root.join(&loc.file), loc.line as u64, col, offset))
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(*t));
            }
        }

        let mut files: BTreeMap<std::path::PathBuf, Vec<String>> = BTreeMap::new();
        for ((path, _, _, offset), slot) in &wanted {
            if slot.is_some() {
                files
                    .entry(path.clone())
                    .or_default()
                    .push(format!("\"offset\": {offset}"));
            }
        }

        Self {
            root,
            wanted,
            files,
            found: BTreeMap::new(),
            poisoned: BTreeSet::new(),
        }
    }

    pub fn feed_chunk(&mut self, part: &str) -> Result<(), CppFrontendError> {
        inspect_chunk(
            self.root,
            part,
            &self.files,
            &self.wanted,
            &mut self.found,
            &mut self.poisoned,
        )
    }

    pub fn finish(self) -> BTreeMap<String, DeletedDeclaration> {
        self.found
    }
}

/// Stream Clang `-ast-dump=json` output one top-level declaration at a time
/// without retaining the full dump in memory.
pub fn extract_from_reader<R: BufRead>(
    root: &Path,
    mut reader: R,
    targets: &[&TargetBlock],
) -> Result<BTreeMap<String, DeletedDeclaration>, CppFrontendError> {
    let mut extractor = DeletedExtractor::new(root, targets);
    let mut chunk = String::new();
    loop {
        let start = chunk.len();
        let n = reader.read_line(&mut chunk).map_err(|e| {
            CppFrontendError::NativeReplay(format!("failed reading Clang JSON AST stream: {e}"))
        })?;
        if n == 0 {
            break;
        }
        let line = &chunk[start..];
        if line == "}\n" || line == "}" {
            extractor.feed_chunk(&chunk)?;
            chunk.clear();
        }
    }
    if !chunk.trim().is_empty() {
        extractor.feed_chunk(&chunk)?;
    }

    Ok(extractor.finish())
}

/// Convenience wrapper over an in-memory Clang JSON AST string.
pub fn extract(
    root: &Path,
    ast: &str,
    targets: &[&TargetBlock],
) -> Result<BTreeMap<String, DeletedDeclaration>, CppFrontendError> {
    extract_from_reader(root, Cursor::new(ast.as_bytes()), targets)
}

#[cfg(test)]
mod tests {
    use super::*;
    use contracts_sidecar::parse_sidecar_str;

    #[test]
    fn deletion_hint_stops_before_neighbors() {
        for signature in ["void f()=delete;", "void f() = // reason\n delete;", "T& operator=(T&&) = delete;"] {
            assert!(candidate(&signature.lines().map(String::from).collect::<Vec<_>>()));
        }
        for signature in ["void f(); void g()= delete;", "void f() {} void g()=delete;",
                          "void f() = deleted_alias;", "void f() // = delete"] {
            assert!(!candidate(&[signature.to_string()]));
        }
    }

    #[test]
    fn false_postcondition_does_not_exclude_a_call() {
        let mut block = make_block("clang:test", "demo::f()", "a.hh", 4, 2, 30);
        assert!(!contract_excludes_call(&block));
        block.clauses[0].text = "false".into();
        assert!(contract_excludes_call(&block));
        for index in 0..4 {
            let mut changed = block.clone();
            changed.clauses[index].text = "other".into();
            assert!(!contract_excludes_call(&changed));
        }
        block.clauses.push(block.clauses[1].clone());
        assert!(!contract_excludes_call(&block));
    }

    #[test]
    fn anonymous_scopes_and_call_operators_preserve_the_leaf_name() {
        for (name, expected) in [
            ("lib::(anonymous)::box::box(const box&)", "box"),
            ("lib::(anonymous)::box::operator=(box&&)", "operator="),
            ("lib::box::operator()(int)", "operator()"),
        ] {
            let block = make_block("clang:test", name, "a.hh", 4, 2, 30);
            assert!(decl_name_matches(&block, expected));
            assert!(!decl_name_matches(&block, "lib"));
        }
    }

    fn make_block(id: &str, qname: &str, file: &str, line: usize, col: u64, offset: u64) -> TargetBlock {
        let sidecar_src = format!(
            r#"#pragma once
namespace cpp_contract_sidecars {{
//@ target {qname}
//@ bind {{"canonical_signature": "void ()", "id": "{id}", "owner": {{"column": {col}, "file": "{file}", "line": {line}, "offset": {offset}}}, "ownership": "definition", "profiles": {{"c++23-dev": {{}}}}, "qualifiers": {{"const": false, "exception_specification": 0, "ref": "none", "static": false}}, "template_context": [], "template_parameters": []}}
//@ status ready
//@ requires true
//@ ensures false
//@ throws false
//@ modifies nothing
void contract_test();
}}
"#
        );
        parse_sidecar_str(&format!("{file}.contracts.hpp"), &sidecar_src, Some(file))
            .unwrap()
            .target_blocks
            .into_iter()
            .next()
            .unwrap()
    }

    #[test]
    fn admits_explicitly_deleted_and_rejects_implicit_defaulted_and_conflicting() {
        let root = Path::new("/source");
        let b_ctor = make_block(
            "clang:ctor",
            "seastar::waiter::waiter(const seastar::waiter &)",
            "include/seastar/core/cv.hh",
            78,
            9,
            2692,
        );
        let b_assign = make_block(
            "clang:assign",
            "seastar::waiter::operator=(const seastar::waiter &)",
            "include/seastar/core/cv.hh",
            79,
            17,
            2740,
        );
        let b_implicit = make_block(
            "clang:implicit",
            "seastar::waiter::waiter(seastar::waiter &&)",
            "include/seastar/core/cv.hh",
            80,
            9,
            2800,
        );
        let b_default = make_block(
            "clang:default",
            "seastar::waiter::waiter()",
            "include/seastar/core/cv.hh",
            76,
            9,
            2628,
        );
        let b_conflict = make_block(
            "clang:conflict",
            "seastar::box::box<T>(const seastar::box<T> &)",
            "include/seastar/core/cv.hh",
            90,
            5,
            3100,
        );

        let ast = r#"{
  "kind": "CXXRecordDecl",
  "loc": {"file": "/source/include/seastar/core/cv.hh", "line": 75, "col": 12, "offset": 2509},
  "name": "waiter",
  "inner": [
    {
      "kind": "CXXConstructorDecl",
      "loc": {"line": 76, "col": 9, "offset": 2628},
      "name": "waiter",
      "type": {"qualType": "void () noexcept"},
      "explicitlyDefaulted": "default"
    },
    {
      "kind": "CXXConstructorDecl",
      "loc": {"line": 78, "col": 9, "offset": 2692},
      "name": "waiter",
      "mangledName": "_ZN7seastar6waiterC1ERKS0_",
      "type": {"qualType": "void (const waiter &)"},
      "explicitlyDeleted": true
    },
    {
      "kind": "CXXMethodDecl",
      "loc": {"line": 79, "col": 17, "offset": 2740},
      "name": "operator=",
      "type": {"qualType": "waiter &(const waiter &)"},
      "explicitlyDeleted": true
    },
    {
      "kind": "CXXConstructorDecl",
      "loc": {"line": 80, "col": 9, "offset": 2800},
      "name": "waiter",
      "type": {"qualType": "void (waiter &&)"},
      "isImplicit": true,
      "explicitlyDeleted": true
    }
  ]
}
{
  "kind": "CXXRecordDecl",
  "loc": {"file": "/source/include/seastar/core/cv.hh", "line": 89, "col": 7, "offset": 3050},
  "name": "box",
  "inner": [
    {
      "kind": "CXXConstructorDecl",
      "loc": {"line": 90, "col": 5, "offset": 3100},
      "name": "box<int>",
      "type": {"qualType": "void (const box<int> &)"},
      "explicitlyDeleted": true
    }
  ]
}
{
  "kind": "CXXRecordDecl",
  "loc": {"file": "/source/include/seastar/core/cv.hh", "line": 89, "col": 7, "offset": 3050},
  "name": "box",
  "inner": [
    {
      "kind": "CXXConstructorDecl",
      "loc": {"line": 90, "col": 5, "offset": 3100},
      "name": "box<long>",
      "type": {"qualType": "void (const box<long> &)"}
    }
  ]
}
"#;

        let targets = [&b_ctor, &b_assign, &b_implicit, &b_default, &b_conflict];
        let found = extract(root, ast, &targets).unwrap();
        assert_eq!(found.len(), 2);
        assert!(found.contains_key("clang:ctor"));
        assert!(found.contains_key("clang:assign"));
        assert!(!found.contains_key("clang:implicit"));
        assert!(!found.contains_key("clang:default"));
        assert!(!found.contains_key("clang:conflict"));
    }

    #[test]
    fn duplicate_target_locations_and_mismatched_names_are_rejected() {
        let root = Path::new("/source");
        let b1 = make_block("clang:a", "seastar::foo::foo()", "include/seastar/a.hh", 10, 5, 100);
        let b2 = make_block("clang:b", "seastar::foo::foo()", "include/seastar/a.hh", 10, 5, 100);
        let b_wrong = make_block("clang:wrong", "seastar::foo::other()", "include/seastar/a.hh", 12, 5, 150);

        let ast = r#"{
  "kind": "CXXRecordDecl",
  "loc": {"file": "/source/include/seastar/a.hh", "line": 9, "col": 1, "offset": 80},
  "name": "foo",
  "inner": [
    {
      "kind": "CXXConstructorDecl",
      "loc": {"line": 10, "col": 5, "offset": 100},
      "name": "foo",
      "type": {"qualType": "void ()"},
      "explicitlyDeleted": true
    },
    {
      "kind": "CXXMethodDecl",
      "loc": {"line": 12, "col": 5, "offset": 150},
      "name": "bar",
      "type": {"qualType": "void ()"},
      "explicitlyDeleted": true
    }
  ]
}
"#;
        let found = extract(root, ast, &[&b1, &b2, &b_wrong]).unwrap();
        assert!(found.is_empty());
    }
}
