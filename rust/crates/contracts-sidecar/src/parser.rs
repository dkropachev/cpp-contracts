//! Byte-exact `*.contracts.hpp` sidecar parser, validator, serializer, and
//! structural preservation verifier.
//!
//! Enforces strict fail-closed validation:
//! - Only `ready` and `pending` are valid `//@ status` values (never `proved`!).
//! - Orphan `//@ status` / `//@ bind` outside `//@ target` blocks (including on
//!   `//@ type` blocks) fail closed.
//! - Every `//@ target` requires exactly one valid `//@ bind` JSON object with
//!   normalized relative `owner.file` matching the adjacent original source file
//!   and strict positive integer `owner.line >= 1`.
//! - Duplicate `target_id`s fail closed on overlapping (or unscoped) profile sets,
//!   while allowing disjoint profile-scoped blocks per `#229`.

use contracts_ir::ExecutionDomain;
use contracts_schema::{
    is_normalized_relpath, sha256_bytes, AnnotationStatus, ALL_PROGRESS_PREMISES,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::OnceLock;

use crate::error::SidecarError;

/// Supported sidecar `//@` directive kinds (clause level).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ClauseKind {
    Requires,
    Ensures,
    EnsuresOnThrow,
    Throws,
    Modifies,
    Ghost,
    Invariant,
    Model,
    LoopInvariant,
    Decreases,
    Progress,
    Untrusted,
    MaxAlloc,
    MaxEntries,
    MaxBodySize,
    Proof,
}

impl ClauseKind {
    pub const fn directive_name(self) -> &'static str {
        match self {
            Self::Requires => "requires",
            Self::Ensures => "ensures",
            Self::EnsuresOnThrow => "ensures_on_throw",
            Self::Throws => "throws",
            Self::Modifies => "modifies",
            Self::Ghost => "ghost",
            Self::Invariant => "invariant",
            Self::Model => "model",
            Self::LoopInvariant => "loop-invariant",
            Self::Decreases => "decreases",
            Self::Progress => "progress",
            Self::Untrusted => "untrusted",
            Self::MaxAlloc => "max_alloc",
            Self::MaxEntries => "max_entries",
            Self::MaxBodySize => "max_body_size",
            Self::Proof => "proof",
        }
    }
}

/// Origin / provenance of a target specification (`//@ provenance <kind>`).
///
/// Prevents mechanically synthesized specs (`inferred`) from masquerading as
/// independently authored specifications (`independent`, `rfc`, `bug-regression`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SpecProvenance {
    /// Automatically synthesized from the implementation source (`contracts infer-specs`).
    Inferred,
    /// Independently authored specification (not mechanically derived from the implementation).
    Independent,
    /// Derived from an external standard / RFC / protocol specification.
    Rfc,
    /// Derived from a real bug report / regression postmortem.
    BugRegression,
}

impl SpecProvenance {
    pub const ALL_NAMES: &'static [&'static str] = &[
        "inferred",
        "independent",
        "rfc",
        "bug-regression",
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Inferred => "inferred",
            Self::Independent => "independent",
            Self::Rfc => "rfc",
            Self::BugRegression => "bug-regression",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim() {
            "inferred" => Some(Self::Inferred),
            "independent" => Some(Self::Independent),
            "rfc" => Some(Self::Rfc),
            "bug-regression" => Some(Self::BugRegression),
            _ => None,
        }
    }

    /// Returns `true` iff this provenance denotes an independent specification
    /// (`independent`, `rfc`, or `bug-regression`), as opposed to `inferred`.
    pub const fn is_independent(self) -> bool {
        matches!(self, Self::Independent | Self::Rfc | Self::BugRegression)
    }
}

impl std::fmt::Display for SpecProvenance {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Aggregated specification provenance counts across parsed sidecar targets.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecProvenanceSummary {
    pub inferred: usize,
    pub independent: usize,
    pub rfc: usize,
    pub bug_regression: usize,
    pub unspecified: usize,
}

impl SpecProvenanceSummary {
    pub fn total(&self) -> usize {
        self.inferred + self.independent + self.rfc + self.bug_regression + self.unspecified
    }

    pub fn independent_count(&self) -> usize {
        self.independent + self.rfc + self.bug_regression
    }

    /// Ratio of explicitly independent specs (`independent` + `rfc` + `bug-regression`)
    /// to total targets in `[0.0, 1.0]`. Unspecified specs are conservatively excluded
    /// from the numerator (fail-closed anti-vanity).
    pub fn independent_ratio(&self) -> f64 {
        let denom = self.total();
        if denom == 0 {
            0.0
        } else {
            self.independent_count() as f64 / denom as f64
        }
    }

    pub fn independent_pct(&self) -> f64 {
        (self.independent_ratio() * 1000.0).round() / 10.0
    }
}

/// Parsed `//@ progress assumes(<p1>, <p2>, ...) eventually(<state>)` clause (#504 C-3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProgressClauseSpec {
    pub assumes: Vec<String>,
    pub eventually: String,
}

fn is_valid_progress_ident(s: &str) -> bool {
    !s.is_empty()
        && s.chars().enumerate().all(|(i, c)| {
            if i == 0 {
                c.is_ascii_alphabetic() || c == '_'
            } else {
                c.is_ascii_alphanumeric() || c == '_'
            }
        })
}

/// Parse and strictly validate a `//@ progress` clause body:
/// `assumes(<p1>, <p2>, ...) eventually(<state>)` (an optional `,` between
/// `assumes(...)` and `eventually(...)` is accepted).
///
/// Fails closed if:
/// - `assumes(...)` is missing or empty,
/// - any premise in `assumes(...)` is unknown, duplicated, or tautological
///   (every premise must be one of the 6 canonical C-3 premises in `ALL_PROGRESS_PREMISES`),
/// - `eventually(...)` is missing, empty, not a valid state identifier, or a
///   trivial boolean tautology (`true` / `false`),
/// - duplicate sub-clauses or unexpected trailing tokens are present.
pub fn parse_progress_clause_text(raw: &str) -> Result<ProgressClauseSpec, String> {
    let mut rest = raw.trim();
    if rest.is_empty() {
        return Err(
            "empty //@ progress clause; expected `assumes(<premise>, ...) eventually(<state>)`"
                .to_string(),
        );
    }

    let mut assumes: Option<Vec<String>> = None;
    let mut eventually: Option<String> = None;

    while !rest.is_empty() {
        let key_end = rest
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(rest.len());
        let key = &rest[..key_end];
        rest = rest[key_end..].trim_start();
        if !rest.starts_with('(') {
            return Err(format!(
                "invalid //@ progress syntax near `{key}`; expected `assumes(...) eventually(...)`"
            ));
        }
        // Match balanced parentheses starting at rest[0] == '('
        let mut depth = 0usize;
        let mut close_idx = None;
        for (idx, ch) in rest.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        close_idx = Some(idx);
                        break;
                    }
                }
                _ => {}
            }
        }
        let close = close_idx
            .ok_or_else(|| format!("unclosed `(` in //@ progress sub-clause `{key}`"))?;
        let inner = rest[1..close].trim();
        rest = rest[close + 1..].trim_start();
        if let Some(after_comma) = rest.strip_prefix(',') {
            rest = after_comma.trim_start();
        }

        match key {
            "assumes" => {
                if assumes.is_some() {
                    return Err("duplicate `assumes(...)` in //@ progress".to_string());
                }
                if inner.is_empty() {
                    return Err(
                        "`assumes(...)` in //@ progress must list at least one canonical C-3 premise"
                            .to_string(),
                    );
                }
                let mut list = Vec::new();
                let mut seen = BTreeSet::new();
                for part in inner.split(',') {
                    let p = part.trim();
                    if p.is_empty() {
                        return Err(
                            "empty premise entry inside `assumes(...)` in //@ progress".to_string(),
                        );
                    }
                    if !ALL_PROGRESS_PREMISES.contains(&p) {
                        return Err(format!(
                            "unknown or non-canonical C-3 progress premise `{p}` (expected one of: {})",
                            ALL_PROGRESS_PREMISES.join(", ")
                        ));
                    }
                    if !seen.insert(p.to_string()) {
                        return Err(format!(
                            "duplicate progress premise `{p}` in `assumes(...)`"
                        ));
                    }
                    list.push(p.to_string());
                }
                assumes = Some(list);
            }
            "eventually" => {
                if eventually.is_some() {
                    return Err("duplicate `eventually(...)` in //@ progress".to_string());
                }
                if inner.is_empty() {
                    return Err(
                        "`eventually(...)` in //@ progress must specify a non-empty target state"
                            .to_string(),
                    );
                }
                if inner == "true" || inner == "false" {
                    return Err(format!(
                        "`eventually({inner})` in //@ progress is a trivial tautology; specify a concrete progress target state"
                    ));
                }
                if !is_valid_progress_ident(inner) {
                    return Err(format!(
                        "invalid target state `{inner}` in `eventually(...)`; expected a single state identifier"
                    ));
                }
                eventually = Some(inner.to_string());
            }
            other => {
                return Err(format!(
                    "unknown sub-clause `{other}` in //@ progress (expected `assumes(...)` and `eventually(...)`)"
                ));
            }
        }
    }

    let assumes = assumes.ok_or_else(|| {
        "//@ progress requires non-empty `assumes(<premise>, ...)`".to_string()
    })?;
    let eventually = eventually.ok_or_else(|| {
        "//@ progress requires non-empty `eventually(<state>)`".to_string()
    })?;
    Ok(ProgressClauseSpec {
        assumes,
        eventually,
    })
}

fn is_valid_taint_source_spec(s: &str) -> bool {
    let mut parts = s.split('.');
    let Some(first) = parts.next() else {
        return false;
    };
    if !is_valid_progress_ident(first) {
        return false;
    }
    if matches!(first, "true" | "false" | "null" | "nullptr" | "result" | "old") {
        return false;
    }
    for seg in parts {
        if !is_valid_progress_ident(seg)
            || matches!(seg, "true" | "false" | "null" | "nullptr" | "result" | "old")
        {
            return false;
        }
    }
    true
}

/// Parse and strictly validate a `//@ untrusted <param1, param2, ...>` taint source clause (#637).
///
/// Fails closed if the list is empty, has empty comma-separated entries, contains an
/// invalid identifier/member path or reserved keyword, or lists duplicate entries.
pub fn parse_untrusted_clause_text(raw: &str) -> Result<Vec<String>, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(
            "empty //@ untrusted clause; expected comma-separated parameter or field names (e.g. `//@ untrusted wire_len, payload`)"
                .to_string(),
        );
    }
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for part in trimmed.split(',') {
        let entry = part.trim();
        if entry.is_empty() {
            return Err(format!(
                "empty entry in //@ untrusted `{trimmed}`; expected comma-separated parameter names"
            ));
        }
        if !is_valid_taint_source_spec(entry) {
            return Err(format!(
                "invalid untrusted source `{entry}` in //@ untrusted `{trimmed}`; expected a C++ parameter or member path"
            ));
        }
        if !seen.insert(entry.to_string()) {
            return Err(format!(
                "duplicate untrusted source `{entry}` in //@ untrusted `{trimmed}`"
            ));
        }
        out.push(entry.to_string());
    }
    Ok(out)
}

/// Parse and validate a resource-bound directive (`//@ max_alloc <expr>`,
/// `//@ max_entries <expr>`, `//@ max_body_size <expr>`).
///
/// Fails closed on empty text or non-positive integer literals.
pub fn parse_resource_bound_clause_text(directive: &str, raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(format!(
            "empty //@ {directive} clause; expected a positive integer bound or expression"
        ));
    }
    if let Ok(val) = trimmed.parse::<i128>() {
        if val <= 0 {
            return Err(format!(
                "//@ {directive} bound must be strictly positive, got {val}"
            ));
        }
    }
    Ok(trimmed.to_string())
}

/// Symbolic C++ type alias in the sidecar preamble:
/// `// symbolic C++ type: <cpp_type>` followed by `struct <alias>;`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeAliasDecl {
    pub alias: String,
    pub cpp_type: String,
    pub line: usize,
}

/// Sidecar file preamble (header comments, `#pragma once`, namespace opening,
/// and symbolic C++ type aliases).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SidecarPreamble {
    pub header_lines: Vec<String>,
    pub aliases: Vec<TypeAliasDecl>,
    pub raw_preamble: String,
    pub preamble_sha256: String,
}

/// Explicit `//@ profiles ...` scope attached to a type or target block (`#229`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProfileScope {
    pub profiles: Vec<String>,
    pub line: usize,
}

/// Canonical owner source location inside `//@ bind` or `//@ type`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OwnerLocation {
    pub file: String,
    pub line: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub column: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub offset: Option<u64>,
}

/// Parsed qualifiers from `//@ bind`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BindQualifiers {
    pub is_const: bool,
    pub is_static: bool,
    pub exception_specification: i64,
    pub ref_qualifier: String,
}

/// Parsed and validated `//@ bind <json>` record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BindRecord {
    pub id: String,
    pub canonical_signature: String,
    pub owner: OwnerLocation,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ownership: Option<String>,
    pub qualifiers: BindQualifiers,
    pub template_context: Vec<Value>,
    pub template_parameters: Vec<Value>,
    pub profiles: BTreeMap<String, Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub toolchain: Option<String>,
    pub raw_json: Value,
    pub raw_text: String,
}

/// Parsed `//@ type <json>` payload.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypePayload {
    pub id: String,
    pub cpp: String,
    pub location: OwnerLocation,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub profiles: Option<Vec<String>>,
    pub raw_json: Value,
    pub raw_text: String,
}

/// Parsed `//@ antt name(p1, p2) -> bool|integer` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnTTDecl {
    pub name: String,
    pub params: Vec<String>,
    pub return_type: String,
    pub raw: String,
    pub line: usize,
}

/// Individual contract clause (`//@ requires`, `//@ ensures`, `//@ throws`,
/// `//@ modifies`, `//@ ghost`, `//@ invariant`, `//@ model`, `//@ loop-invariant`,
/// `//@ proof`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractClause {
    pub kind: ClauseKind,
    pub text: String,
    pub line: usize,
}

/// Parameter inside a generated C++ declaration stub.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StubParam {
    pub raw_type: String,
    pub name: String,
    pub is_const: bool,
    pub is_ref: bool,
}

/// C++ declaration-only stub following an annotation block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CppStub {
    pub declaration: String,
    pub return_type: String,
    pub function_name: String,
    pub params: Vec<StubParam>,
    pub is_const_member: bool,
    pub is_noexcept: bool,
    pub line: usize,
}

/// Parsed `//@ type` block (record invariant / type-level `@antt` declarations).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeBlock {
    pub line: usize,
    pub type_payload: TypePayload,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub profile_scope: Option<ProfileScope>,
    pub effective_profiles: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub domains: Vec<ExecutionDomain>,
    pub antt_decls: Vec<AnTTDecl>,
    pub clauses: Vec<ContractClause>,
    pub stub: CppStub,
    pub raw_text: String,
}

/// Parsed `//@ target` block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetBlock {
    pub line: usize,
    pub selector: String,
    pub qualified_name: String,
    pub status: AnnotationStatus,
    pub status_line: usize,
    pub bind: BindRecord,
    pub bind_line: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub profile_scope: Option<ProfileScope>,
    pub effective_profiles: Vec<String>,
    pub is_pure: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pure_line: Option<usize>,
    #[serde(default)]
    pub allows_wrap: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allows_wrap_line: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub provenance: Option<SpecProvenance>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub provenance_line: Option<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub domains: Vec<ExecutionDomain>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub object_domains: BTreeMap<String, ExecutionDomain>,
    pub antt_decls: Vec<AnTTDecl>,
    pub clauses: Vec<ContractClause>,
    pub stub: CppStub,
    pub block_sha256: String,
    pub raw_text: String,
}

impl TargetBlock {
    pub fn clauses_of(&self, kind: ClauseKind) -> impl Iterator<Item = &ContractClause> {
        self.clauses.iter().filter(move |c| c.kind == kind)
    }

    pub fn requires(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Requires).collect()
    }

    pub fn ensures(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Ensures).collect()
    }

    pub fn ensures_on_throw(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::EnsuresOnThrow).collect()
    }

    pub fn invariants(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Invariant).collect()
    }

    pub fn throws(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Throws).collect()
    }

    pub fn modifies(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Modifies).collect()
    }

    pub fn ghosts(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Ghost).collect()
    }

    pub fn models(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Model).collect()
    }

    pub fn decreases(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Decreases).collect()
    }

    pub fn progress_clauses(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Progress).collect()
    }

    pub fn parsed_progress_clauses(&self) -> Result<Vec<ProgressClauseSpec>, String> {
        self.progress_clauses()
            .into_iter()
            .map(|c| parse_progress_clause_text(&c.text))
            .collect()
    }

    pub fn untrusted_clauses(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::Untrusted).collect()
    }

    /// Return the deduplicated list of untrusted parameter/field names declared across
    /// all `//@ untrusted` directives on this target block.
    pub fn parsed_untrusted_params(&self) -> Result<Vec<String>, String> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for clause in self.untrusted_clauses() {
            for name in parse_untrusted_clause_text(&clause.text)? {
                if seen.insert(name.clone()) {
                    out.push(name);
                }
            }
        }
        Ok(out)
    }

    pub fn max_alloc_clauses(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::MaxAlloc).collect()
    }

    pub fn max_entries_clauses(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::MaxEntries).collect()
    }

    pub fn max_body_size_clauses(&self) -> Vec<&ContractClause> {
        self.clauses_of(ClauseKind::MaxBodySize).collect()
    }

    /// Whether this target block is an explicit compile-time non-callable declaration
    /// (`= delete`: `requires false`, `ensures false`, `throws false`, or a compile-time
    /// CTAD `<deduction guide` without opaque `@antt` placeholders).
    pub fn is_deleted_compile_time(&self) -> bool {
        if self.status != AnnotationStatus::Ready
            || !self.models().is_empty()
            || !self.antt_decls.is_empty()
        {
            return false;
        }
        let is_deleted_contract =
            matches!(self.requires().as_slice(), [c] if c.text.trim() == "false")
                && matches!(self.ensures().as_slice(), [c] if c.text.trim() == "false")
                && matches!(self.throws().as_slice(), [c] if c.text.trim() == "false");
        let is_ctad = self.selector.contains("<deduction guide");
        is_deleted_contract || is_ctad
    }

    /// Classify the L2 specification richness of this target block (anti-vanity metric).
    pub fn spec_richness(&self) -> TargetSpecRichness {
        if self.status != AnnotationStatus::Ready {
            return TargetSpecRichness::Pending;
        }
        if !self.models().is_empty()
            && self.models().iter().any(|m| model_is_non_trivial(&m.text))
        {
            return TargetSpecRichness::ConcreteFunctional;
        }
        let antt_names: std::collections::BTreeSet<&str> =
            self.antt_decls.iter().map(|d| d.name.as_str()).collect();
        let functional: Vec<&ContractClause> = self
            .clauses
            .iter()
            .filter(|c| {
                matches!(
                    c.kind,
                    ClauseKind::Requires
                        | ClauseKind::Ensures
                        | ClauseKind::EnsuresOnThrow
                        | ClauseKind::Invariant
                        | ClauseKind::LoopInvariant
                )
            })
            .collect();
        let has_concrete_functional = functional
            .iter()
            .any(|c| clause_is_concrete_functional(&c.text, &antt_names));
        let has_concrete_throws = self.throws().iter().any(|c| {
            let body = split_throws_type_and_cond(&c.text)
                .map(|(_, rhs)| rhs)
                .unwrap_or(&c.text);
            clause_is_concrete_functional(body, &antt_names)
        });
        if has_concrete_functional || has_concrete_throws {
            return TargetSpecRichness::ConcreteFunctional;
        }
        if self.is_deleted_compile_time() {
            return TargetSpecRichness::DeletedCompileTime;
        }
        if !antt_names.is_empty() {
            TargetSpecRichness::OpaquePlaceholder
        } else {
            TargetSpecRichness::ThrowsOrDeclOnly
        }
    }
}

/// L2 specification richness classification for a sidecar target block.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TargetSpecRichness {
    /// Has at least one concrete functional clause (`model`, or `requires`/`ensures`/`invariant`
    /// expressing a real equation/inequality/state relation beyond opaque `@antt` calls).
    ConcreteFunctional,
    /// Relies solely on opaque `//@ antt` predicate placeholders without concrete functional equations.
    OpaquePlaceholder,
    /// Compile-time-only non-callable declaration (`= delete` / `requires false && ensures false`,
    /// or CTAD deduction guide) excluded from the implementable L2 denominator.
    DeletedCompileTime,
    /// Carries only exception/modifies/declaration metadata (or trivial `true`/`false` clauses).
    ThrowsOrDeclOnly,
    /// Target is still `pending` annotation.
    Pending,
}

/// Aggregated L2 specification richness counts across parsed sidecar files.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecRichnessSummary {
    pub total_targets: usize,
    pub concrete_functional: usize,
    pub opaque_placeholder: usize,
    #[serde(default)]
    pub deleted_compile_time: usize,
    pub throws_or_decl_only: usize,
    pub pending: usize,
    #[serde(default)]
    pub provenance: SpecProvenanceSummary,
}

impl SpecRichnessSummary {
    pub fn concrete_ratio(&self) -> f64 {
        if self.total_targets == 0 {
            0.0
        } else {
            self.concrete_functional as f64 / self.total_targets as f64
        }
    }

    pub fn implementable_targets(&self) -> usize {
        self.total_targets.saturating_sub(self.deleted_compile_time)
    }

    pub fn concrete_implementable_ratio(&self) -> f64 {
        let denom = self.implementable_targets();
        if denom == 0 {
            0.0
        } else {
            self.concrete_functional as f64 / denom as f64
        }
    }

    pub fn concrete_implementable_pct(&self) -> f64 {
        (self.concrete_implementable_ratio() * 1000.0).round() / 10.0
    }

    pub fn independent_spec_ratio(&self) -> f64 {
        self.provenance.independent_ratio()
    }

    pub fn independent_spec_pct(&self) -> f64 {
        self.provenance.independent_pct()
    }
}

/// Aggregate L2 specification richness across all parsed sidecar files.
pub fn summarize_spec_richness(sidecars: &[SidecarFile]) -> SpecRichnessSummary {
    let mut out = SpecRichnessSummary::default();
    for sc in sidecars {
        for target in &sc.target_blocks {
            out.total_targets += 1;
            match target.spec_richness() {
                TargetSpecRichness::ConcreteFunctional => out.concrete_functional += 1,
                TargetSpecRichness::OpaquePlaceholder => out.opaque_placeholder += 1,
                TargetSpecRichness::DeletedCompileTime => out.deleted_compile_time += 1,
                TargetSpecRichness::ThrowsOrDeclOnly => out.throws_or_decl_only += 1,
                TargetSpecRichness::Pending => out.pending += 1,
            }
            match target.provenance {
                Some(SpecProvenance::Inferred) => out.provenance.inferred += 1,
                Some(SpecProvenance::Independent) => out.provenance.independent += 1,
                Some(SpecProvenance::Rfc) => out.provenance.rfc += 1,
                Some(SpecProvenance::BugRegression) => out.provenance.bug_regression += 1,
                None => out.provenance.unspecified += 1,
            }
        }
    }
    out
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

fn is_opaque_antt_call(expr: &str, antt_names: &std::collections::BTreeSet<&str>) -> bool {
    let trimmed = expr.trim().trim_start_matches('!').trim();
    let Some(open) = trimmed.find('(') else {
        return antt_names.contains(trimmed);
    };
    if !trimmed.ends_with(')') {
        return false;
    }
    let callee = trimmed[..open].trim();
    if !antt_names.contains(callee) {
        return false;
    }
    // Ensure the opening paren matches the final closing paren (not `pred(a) && x == 1`).
    let mut depth = 0i32;
    for (idx, ch) in trimmed[open..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return open + idx == trimmed.len() - 1;
                }
            }
            _ => {}
        }
    }
    false
}

/// Exclude constant clauses and simple reflexive equalities from functional
/// coverage. This check makes no claim about the adequacy of other clauses.
pub fn is_trivial_tautology(expr: &str) -> bool {
    let e = expr.trim();
    if e.is_empty() || e == "true" || e == "false" {
        return true;
    }
    if let Some((lhs, rhs)) = e.split_once("==") {
        if !lhs.contains('=') && !rhs.contains('=') && lhs.trim() == rhs.trim() {
            return true;
        }
    }
    false
}

fn model_is_non_trivial(text: &str) -> bool {
    let Some((_, rhs)) = text.split_once('=') else {
        return false;
    };
    let parts = split_top_level_conjuncts(rhs.trim());
    parts.iter().any(|p| !is_trivial_tautology(p))
}

fn clause_is_concrete_functional(text: &str, antt_names: &std::collections::BTreeSet<&str>) -> bool {
    let t = text.trim();
    if is_trivial_tautology(t) {
        return false;
    }
    // Split top-level conjunctions (`&&`) and accept if any conjunct is a non-trivial
    // non-opaque functional relation.
    for part in split_top_level_conjuncts(t) {
        let p = part.trim();
        if is_trivial_tautology(p) || is_opaque_antt_call(p, antt_names) {
            continue;
        }
        if p.contains("==")
            || p.contains("!=")
            || p.contains("<=")
            || p.contains(">=")
            || p.contains('<')
            || p.contains('>')
            || p.contains("result")
            || p.contains("self.")
            || p.contains("old(")
            || p.starts_with("bounded_by_mask(")
            || p.starts_with("acquire_load(")
            || p.starts_with("release_store(")
            || p.starts_with("emits_value(")
            || p.starts_with("calls_at_most_once(")
            || p.starts_with("calls_at_least_once(")
            || p.starts_with("no_access_after(")
        {
            return true;
        }
    }
    false
}

fn split_top_level_conjuncts(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = (depth - 1).max(0),
            b'&' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'&' => {
                out.push(&s[start..i]);
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(&s[start..]);
    out
}

/// Parsed and validated `*.contracts.hpp` sidecar file AST.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SidecarFile {
    pub relpath: String,
    pub source_relpath: String,
    pub preamble: SidecarPreamble,
    pub type_blocks: Vec<TypeBlock>,
    pub target_blocks: Vec<TargetBlock>,
    pub sha256: String,
}

impl SidecarFile {
    /// Select a single target and hash its review inputs. An unrelated target
    /// can change independently. Evidence and caches still bind the entire file.
    pub fn target_review(
        &self,
        id: &str,
        profile: &str,
    ) -> Result<(&TargetBlock, String), SidecarError> {
        let mut matches = self.target_blocks.iter().filter(|block| {
            block.bind.id == id && block.effective_profiles.iter().any(|p| p == profile)
        });
        let (Some(block), None) = (matches.next(), matches.next()) else {
            return Err(SidecarError::Integrity {
                path: self.relpath.clone(),
                message: format!("expected one target {id} in {profile}"),
            });
        };
        let types: Vec<_> = self.type_blocks.iter().map(|ty| &ty.raw_text).collect();
        let digest = contracts_schema::canonical_json_sha256(&(
            &self.source_relpath,
            &self.preamble.raw_preamble,
            types,
            &block.raw_text,
        ))?;
        Ok((block, digest))
    }

    /// Lookup symbolic C++ type spelling for an alias (e.g. `type_0d947bc1096bd65c`).
    pub fn resolve_type_alias(&self, alias: &str) -> Option<&str> {
        self.preamble
            .aliases
            .iter()
            .find(|a| a.alias == alias)
            .map(|a| a.cpp_type.as_str())
    }

    /// Deterministically serialize this `SidecarFile` back to canonical `*.contracts.hpp` text.
    pub fn serialize(&self) -> String {
        let mut out = String::new();
        if self.preamble.header_lines.is_empty() {
            out.push_str(
                "// Adjacent source contract declarations. Implementations remain in the original source.\n",
            );
            out.push_str("#pragma once\n");
            out.push_str("namespace cpp_contract_sidecars {\n");
        } else {
            for line in &self.preamble.header_lines {
                out.push_str(line);
                out.push('\n');
            }
        }
        for alias in &self.preamble.aliases {
            out.push_str("// symbolic C++ type: ");
            out.push_str(&alias.cpp_type.replace('\n', " "));
            out.push('\n');
            out.push_str("struct ");
            out.push_str(&alias.alias);
            out.push_str(";\n");
        }
        let mut first_block = true;
        for tb in &self.type_blocks {
            if first_block {
                out.push('\n');
                first_block = false;
            } else {
                out.push_str("\n\n");
            }
            out.push_str(tb.raw_text.trim_end_matches('\n'));
        }
        for tgt in &self.target_blocks {
            if first_block {
                out.push('\n');
                first_block = false;
            } else {
                out.push_str("\n\n");
            }
            out.push_str(tgt.raw_text.trim_end_matches('\n'));
        }
        out.push_str("\n}\n");
        out
    }
}

#[derive(Debug, Clone)]
struct RawAnnotation {
    text: String,
    line: usize,
}

#[derive(Debug, Clone)]
struct RawBlock {
    annotations: Vec<RawAnnotation>,
    declaration: String,
    decl_line: usize,
    raw_text: String,
}

#[derive(Debug, Clone)]
enum SeenProfiles {
    Unscoped,
    Scoped(BTreeSet<String>),
}

fn antt_decl_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^([A-Za-z_][A-Za-z0-9_]*)\(([^()]*)\)\s*->\s*(bool|integer)(?:\s*=\s*(.*))?$")
            .expect("valid antt regex")
    })
}

fn op_call_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\boperator\s*\(\s*\)").expect("valid operator() regex"))
}

/// Extract the qualified function name (everything before the final function parameter list `(...)`)
/// from a `//@ target` selector, properly preserving `(anonymous)::`, `(lambda at ...)::`,
/// enclosing function scopes `outer(int)::inner(...)`, and `operator()(...)`.
pub fn qualified_name_from_selector(selector: &str) -> String {
    let stripped = selector.trim();
    if stripped.is_empty() {
        return String::new();
    }
    let bytes = stripped.as_bytes();
    let mut i = 0usize;
    let mut angle_depth = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => {
                // Skip template angle brackets except `operator<` / `operator<=` / `operator<<` / `operator<=>`
                let prefix = stripped[..i].trim_end();
                if !prefix.ends_with("operator") && !prefix.ends_with("operator<") {
                    angle_depth += 1;
                }
                i += 1;
            }
            b'>' => {
                angle_depth = angle_depth.saturating_sub(1);
                i += 1;
            }
            b'(' if angle_depth == 0 => {
                // Find the matching closing `)` for this `(`.
                let mut depth = 1usize;
                let mut j = i + 1;
                while j < bytes.len() && depth > 0 {
                    match bytes[j] {
                        b'(' => depth += 1,
                        b')' => depth -= 1,
                        _ => {}
                    }
                    j += 1;
                }
                if depth != 0 {
                    break;
                }
                // Check whether this `(...)` is part of `operator()` followed by `(`
                let before = stripped[..i].trim_end();
                let is_op_call = before.ends_with("operator")
                    && stripped[i + 1..j - 1].trim().is_empty()
                    && stripped[j..].trim_start().starts_with('(');
                // Check whether this `(...)` is part of a `::`-qualified scope prefix
                // such as `(anonymous)::`, `(lambda at ...)::`, or `outer(int)::`.
                let after = &stripped[j..];
                if is_op_call || after.starts_with("::") {
                    i = j;
                    continue;
                }
                let qn = stripped[..i].trim();
                return if qn.is_empty() {
                    stripped.to_string()
                } else {
                    qn.to_string()
                };
            }
            _ => i += 1,
        }
    }
    stripped.to_string()
}

fn parse_err(file: &str, line: usize, message: impl Into<String>) -> SidecarError {
    SidecarError::Parse {
        file: file.to_string(),
        line,
        message: message.into(),
    }
}

fn split_directive(text: &str) -> (&str, &str) {
    let trimmed = text.trim();
    match trimmed.find(char::is_whitespace) {
        Some(idx) => (&trimmed[..idx], trimmed[idx..].trim()),
        None => (trimmed, ""),
    }
}

fn parse_strict_pos_usize(
    val: Option<&Value>,
    file: &str,
    line: usize,
    label: &str,
) -> Result<usize, SidecarError> {
    match val {
        Some(Value::Number(n)) => {
            if let Some(u) = n.as_u64() {
                if u >= 1 {
                    return usize::try_from(u).map_err(|_| {
                        parse_err(file, line, format!("{label} exceeds usize range: {u}"))
                    });
                }
                return Err(parse_err(
                    file,
                    line,
                    format!("{label} must be >= 1, got {u}"),
                ));
            }
            Err(parse_err(
                file,
                line,
                format!("{label} must be a positive integer, got {n}"),
            ))
        }
        Some(other) => Err(parse_err(
            file,
            line,
            format!("{label} must be a strict positive integer >= 1, got {other}"),
        )),
        None => Err(parse_err(
            file,
            line,
            format!("{label} is required and must be a strict positive integer >= 1"),
        )),
    }
}

fn parse_optional_nonneg_u64(
    val: Option<&Value>,
    file: &str,
    line: usize,
    label: &str,
) -> Result<Option<u64>, SidecarError> {
    match val {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Number(n)) => n.as_u64().map(Some).ok_or_else(|| {
            parse_err(
                file,
                line,
                format!("{label} must be a non-negative integer, got {n}"),
            )
        }),
        Some(other) => Err(parse_err(
            file,
            line,
            format!("{label} must be a non-negative integer, got {other}"),
        )),
    }
}

fn parse_owner_location(
    obj: &serde_json::Map<String, Value>,
    expected_source: Option<&str>,
    file: &str,
    line: usize,
    label: &str,
) -> Result<OwnerLocation, SidecarError> {
    let owner_file = obj
        .get("file")
        .and_then(Value::as_str)
        .ok_or_else(|| parse_err(file, line, format!("{label}.file must be a non-empty string")))?;
    if !is_normalized_relpath(owner_file) {
        return Err(parse_err(
            file,
            line,
            format!("{label}.file `{owner_file}` is not a normalized repository-relative path"),
        ));
    }
    if let Some(expected) = expected_source {
        if owner_file != expected {
            return Err(parse_err(
                file,
                line,
                format!(
                    "{label}.file `{owner_file}` does not match adjacent source `{expected}`"
                ),
            ));
        }
    }
    let owner_line = parse_strict_pos_usize(obj.get("line"), file, line, &format!("{label}.line"))?;
    let column =
        parse_optional_nonneg_u64(obj.get("column"), file, line, &format!("{label}.column"))?;
    let offset =
        parse_optional_nonneg_u64(obj.get("offset"), file, line, &format!("{label}.offset"))?;
    Ok(OwnerLocation {
        file: owner_file.to_string(),
        line: owner_line,
        column,
        offset,
    })
}

fn parse_domain_directive(
    raw: &str,
    file: &str,
    line: usize,
    allow_object_scope: bool,
    domains: &mut Vec<ExecutionDomain>,
    object_domains: &mut BTreeMap<String, ExecutionDomain>,
) -> Result<(), SidecarError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(parse_err(
            file,
            line,
            format!(
                "empty //@ domain directive (expected one of: {})",
                ExecutionDomain::ALL_NAMES.join(", ")
            ),
        ));
    }
    if let Some((lhs, rhs)) = trimmed.split_once(':') {
        if !allow_object_scope {
            return Err(parse_err(
                file,
                line,
                "object-scoped //@ domain `<object>: <domain>` is only valid on //@ target blocks",
            ));
        }
        let obj = lhs.trim();
        let valid_obj = !obj.is_empty()
            && obj.split('.').all(|seg| {
                !seg.is_empty()
                    && seg.chars().enumerate().all(|(i, c)| {
                        if i == 0 {
                            c.is_ascii_alphabetic() || c == '_'
                        } else {
                            c.is_ascii_alphanumeric() || c == '_'
                        }
                    })
            });
        if !valid_obj {
            return Err(parse_err(
                file,
                line,
                format!("invalid object identifier `{obj}` in //@ domain"),
            ));
        }
        let parsed = ExecutionDomain::parse(rhs).ok_or_else(|| {
            parse_err(
                file,
                line,
                format!(
                    "unknown execution domain `{}` in //@ domain (expected one of: {})",
                    rhs.trim(),
                    ExecutionDomain::ALL_NAMES.join(", ")
                ),
            )
        })?;
        let canon_obj = if obj == "this" { "self" } else { obj }.to_string();
        if let Some(prev) = object_domains.insert(canon_obj.clone(), parsed) {
            return Err(parse_err(
                file,
                line,
                format!(
                    "duplicate //@ domain for object `{canon_obj}` (already `{prev}`, got `{parsed}`)"
                ),
            ));
        }
        return Ok(());
    }
    let parts: Vec<&str> = trimmed
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|s| !s.is_empty())
        .collect();
    if parts.is_empty() {
        return Err(parse_err(
            file,
            line,
            format!(
                "empty //@ domain directive (expected one of: {})",
                ExecutionDomain::ALL_NAMES.join(", ")
            ),
        ));
    }
    for part in parts {
        let parsed = ExecutionDomain::parse(part).ok_or_else(|| {
            parse_err(
                file,
                line,
                format!(
                    "unknown execution domain `{part}` in //@ domain (expected one of: {})",
                    ExecutionDomain::ALL_NAMES.join(", ")
                ),
            )
        })?;
        if domains.contains(&parsed) {
            return Err(parse_err(
                file,
                line,
                format!("duplicate execution domain `{parsed}` in //@ domain"),
            ));
        }
        domains.push(parsed);
    }
    Ok(())
}

fn parse_profiles_directive(raw: &str, file: &str, line: usize) -> Result<ProfileScope, SidecarError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(parse_err(
            file,
            line,
            "//@ profiles requires at least one profile name",
        ));
    }
    let items: Vec<String> = if trimmed.starts_with('[') {
        let parsed: Value = serde_json::from_str(trimmed).map_err(|e| {
            parse_err(
                file,
                line,
                format!("malformed JSON array in //@ profiles: {e}"),
            )
        })?;
        let arr = parsed.as_array().ok_or_else(|| {
            parse_err(file, line, "//@ profiles JSON must be an array of strings")
        })?;
        let mut out = Vec::with_capacity(arr.len());
        for elem in arr {
            let s = elem.as_str().ok_or_else(|| {
                parse_err(file, line, "//@ profiles entries must be non-empty strings")
            })?;
            out.push(s.trim().to_string());
        }
        out
    } else {
        trimmed
            .split(|c: char| c == ',' || c.is_whitespace())
            .filter(|s| !s.is_empty())
            .map(|s| s.to_string())
            .collect()
    };

    if items.is_empty() {
        return Err(parse_err(
            file,
            line,
            "//@ profiles requires at least one profile name",
        ));
    }
    let mut seen = BTreeSet::new();
    for p in &items {
        if p.is_empty() || p.chars().any(char::is_whitespace) {
            return Err(parse_err(
                file,
                line,
                format!("invalid profile name `{p}` in //@ profiles"),
            ));
        }
        if !seen.insert(p.clone()) {
            return Err(parse_err(
                file,
                line,
                format!("duplicate profile `{p}` in //@ profiles"),
            ));
        }
    }
    Ok(ProfileScope {
        profiles: seen.into_iter().collect(),
        line,
    })
}

fn parse_antt_decl(raw: &str, file: &str, line: usize) -> Result<AnTTDecl, SidecarError> {
    let trimmed = raw.trim();
    let caps = antt_decl_regex().captures(trimmed).ok_or_else(|| {
        parse_err(
            file,
            line,
            format!("invalid //@ antt syntax `{trimmed}`; expected `name(p1, ...) -> bool|integer`"),
        )
    })?;
    if caps.get(4).is_some() {
        return Err(parse_err(
            file,
            line,
            "//@ antt declarations must omit `= body` (use //@ model for defined pure models)",
        ));
    }
    let name = caps[1].to_string();
    let params_raw = caps[2].trim();
    let mut params = Vec::new();
    if !params_raw.is_empty() {
        for p in params_raw.split(',') {
            let pt = p.trim();
            if pt.is_empty()
                || !pt
                    .chars()
                    .enumerate()
                    .all(|(i, c)| if i == 0 { c.is_ascii_alphabetic() || c == '_' } else { c.is_ascii_alphanumeric() || c == '_' })
            {
                return Err(parse_err(
                    file,
                    line,
                    format!("invalid parameter `{pt}` in //@ antt `{trimmed}`"),
                ));
            }
            params.push(pt.to_string());
        }
    }
    let return_type = caps[3].to_string();
    Ok(AnTTDecl {
        name,
        params,
        return_type,
        raw: trimmed.to_string(),
        line,
    })
}

fn parse_model_syntax(raw: &str, file: &str, line: usize) -> Result<(), SidecarError> {
    let trimmed = raw.trim();
    let caps = antt_decl_regex().captures(trimmed).ok_or_else(|| {
        parse_err(
            file,
            line,
            format!("invalid //@ model syntax `{trimmed}`; expected `name(p1, ...) -> bool|integer = expr`"),
        )
    })?;
    match caps.get(4) {
        Some(body) if !body.as_str().trim().is_empty() => Ok(()),
        _ => Err(parse_err(
            file,
            line,
            "//@ model requires a non-empty `= expression` body",
        )),
    }
}

/// Find the `(open_paren, close_paren)` byte offsets of a function parameter list,
/// skipping `operator()` and nested `<...>` templates, and matching balanced parentheses.
pub fn find_param_list_parens(input: &str) -> Option<(usize, usize)> {
    let bytes = input.as_bytes();
    let search_start = op_call_regex().find(input).map(|m| m.end()).unwrap_or(0);

    let mut angle = 0usize;
    let mut open_idx = None;
    let mut i = search_start;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => angle += 1,
            b'>' => angle = angle.saturating_sub(1),
            b'(' if angle == 0 => {
                open_idx = Some(i);
                break;
            }
            _ => {}
        }
        i += 1;
    }

    let open = open_idx?;
    let mut depth = 1usize;
    let mut p = open + 1;
    while p < bytes.len() && depth > 0 {
        match bytes[p] {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((open, p));
                }
            }
            _ => {}
        }
        p += 1;
    }
    None
}

/// Parse trailing function qualifiers strictly after the parameter list's closing `)`.
/// Returns `(is_const_member, is_unconditional_noexcept)`.
fn parse_trailing_qualifiers(tail: &str) -> (bool, bool) {
    let bytes = tail.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut is_const_member = false;
    let mut is_noexcept = false;

    while i < n {
        let ch = bytes[i];
        // Skip parenthesized expressions at top level (e.g. `requires(...)` or unexpected parens)
        if ch == b'(' {
            let mut depth = 1usize;
            i += 1;
            while i < n && depth > 0 {
                match bytes[i] {
                    b'(' => depth += 1,
                    b')' => depth -= 1,
                    _ => {}
                }
                i += 1;
            }
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let tok = &tail[start..i];
            if tok == "const" {
                is_const_member = true;
            } else if tok == "noexcept" {
                let mut j = i;
                while j < n && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < n && bytes[j] == b'(' {
                    let arg_start = j + 1;
                    let mut depth = 1usize;
                    let mut p = arg_start;
                    while p < n && depth > 0 {
                        match bytes[p] {
                            b'(' => depth += 1,
                            b')' => depth -= 1,
                            _ => {}
                        }
                        p += 1;
                    }
                    if depth == 0 {
                        let inner = tail[arg_start..p - 1].trim();
                        if inner == "true" {
                            is_noexcept = true;
                        }
                        i = p;
                        continue;
                    }
                } else {
                    is_noexcept = true;
                }
            }
            continue;
        }
        i += 1;
    }

    (is_const_member, is_noexcept)
}

fn split_head_return_and_name(head: &str) -> (String, String) {
    let trimmed = head.trim();
    match trimmed.rfind(char::is_whitespace) {
        Some(ws) => {
            let mut ret = trimmed[..ws].trim().to_string();
            let mut name = trimmed[ws..].trim();
            // Move C-style attached `*`/`&` from function name onto return type
            // (e.g. `void *foo` -> return_type="void *", function_name="foo").
            let ptr_prefix_len = name
                .bytes()
                .take_while(|b| *b == b'*' || *b == b'&')
                .count();
            if ptr_prefix_len > 0 && ptr_prefix_len < name.len() {
                if !ret.is_empty() && !ret.ends_with('*') && !ret.ends_with('&') {
                    ret.push(' ');
                }
                ret.push_str(&name[..ptr_prefix_len]);
                name = &name[ptr_prefix_len..];
            }
            (ret, name.to_string())
        }
        None => (String::new(), trimmed.to_string()),
    }
}

/// Parse a C++ declaration stub such as
/// `void contract_0938de3bb0289cbfe080(const type_0d947bc1096bd65c& self) noexcept;`
/// or `struct record_10039ebaf1e7d11faa7e;`.
pub fn parse_cpp_stub(declaration: &str, line: usize) -> CppStub {
    let trimmed = declaration.trim();
    let without_semi = trimmed.strip_suffix(';').unwrap_or(trimmed).trim();

    if let Some((open_paren, close_paren)) = find_param_list_parens(without_semi) {
        let head = without_semi[..open_paren].trim();
        let params_str = without_semi[open_paren + 1..close_paren].trim();
        let tail = without_semi[close_paren + 1..].trim();
        let (return_type, function_name) = split_head_return_and_name(head);
        let (is_const_member, is_noexcept) = parse_trailing_qualifiers(tail);
        let params = split_top_level_comma(params_str)
            .into_iter()
            .filter(|p| !p.is_empty())
            .map(|p| parse_stub_param(&p))
            .collect();
        return CppStub {
            declaration: trimmed.to_string(),
            return_type,
            function_name,
            params,
            is_const_member,
            is_noexcept,
            line,
        };
    }

    // Non-function stub (e.g. `struct record_...;`)
    let (return_type, function_name) = split_head_return_and_name(without_semi);
    CppStub {
        declaration: trimmed.to_string(),
        return_type,
        function_name,
        params: Vec::new(),
        is_const_member: false,
        is_noexcept: false,
        line,
    }
}

fn split_top_level_comma(input: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut angle = 0usize;
    let mut paren = 0usize;
    for ch in input.chars() {
        match ch {
            '<' => {
                angle += 1;
                cur.push(ch);
            }
            '>' => {
                angle = angle.saturating_sub(1);
                cur.push(ch);
            }
            '(' => {
                paren += 1;
                cur.push(ch);
            }
            ')' => {
                paren = paren.saturating_sub(1);
                cur.push(ch);
            }
            ',' if angle == 0 && paren == 0 => {
                parts.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    if !cur.trim().is_empty() {
        parts.push(cur.trim().to_string());
    }
    parts
}

fn is_cpp_type_keyword(tok: &str) -> bool {
    matches!(
        tok,
        "const"
            | "volatile"
            | "unsigned"
            | "signed"
            | "long"
            | "short"
            | "int"
            | "char"
            | "void"
            | "bool"
            | "float"
            | "double"
            | "auto"
            | "struct"
            | "class"
            | "enum"
            | "union"
    )
}

fn type_is_const_qualified(raw_type: &str) -> bool {
    // Strip trailing reference qualifiers (`&`, `&&`) and whitespace, then check
    // both west-const (`const Bar`) and east-const (`Bar const`).
    let stripped = raw_type.trim_end().trim_end_matches('&').trim();
    if stripped == "const"
        || stripped.starts_with("const ")
        || stripped.starts_with("const\t")
        || stripped.ends_with(" const")
        || stripped.ends_with("\tconst")
    {
        return true;
    }
    // Handle `Bar const` after `>` (e.g. `Foo<int>const`)
    if let Some(prefix) = stripped.strip_suffix("const") {
        if prefix.ends_with('>') || prefix.ends_with('*') {
            return true;
        }
    }
    false
}

fn parse_stub_param(param: &str) -> StubParam {
    let trimmed = param.trim();
    let bytes = trimmed.as_bytes();

    // Scan trailing identifier characters to separate type (including attached `*`/`&`)
    // from parameter name (e.g. `const Bar &self`, `Bar const& self`, `int x`).
    let mut ident_start = bytes.len();
    while ident_start > 0
        && (bytes[ident_start - 1].is_ascii_alphanumeric() || bytes[ident_start - 1] == b'_')
    {
        ident_start -= 1;
    }

    let tail_ident = &trimmed[ident_start..];
    let before_ident = trimmed[..ident_start].trim();

    let has_valid_name = !before_ident.is_empty()
        && !tail_ident.is_empty()
        && (tail_ident.as_bytes()[0].is_ascii_alphabetic() || tail_ident.as_bytes()[0] == b'_')
        && !is_cpp_type_keyword(tail_ident);

    if has_valid_name {
        let raw_type = before_ident.to_string();
        let is_const = type_is_const_qualified(&raw_type);
        let is_ref = raw_type.trim_end().ends_with('&');
        StubParam {
            raw_type,
            name: tail_ident.to_string(),
            is_const,
            is_ref,
        }
    } else {
        let raw_type = trimmed.to_string();
        let is_const = type_is_const_qualified(&raw_type);
        let is_ref = raw_type.trim_end().ends_with('&');
        StubParam {
            raw_type,
            name: String::new(),
            is_const,
            is_ref,
        }
    }
}

fn record_disjoint_profiles(
    map: &mut HashMap<String, SeenProfiles>,
    id: &str,
    effective_profiles: &[String],
    file: &str,
    line: usize,
    kind_label: &str,
) -> Result<(), SidecarError> {
    if let Some(existing) = map.get_mut(id) {
        match existing {
            SeenProfiles::Unscoped => {
                return Err(parse_err(
                    file,
                    line,
                    format!(
                        "duplicate {kind_label} id `{id}` overlaps an unscoped {kind_label} block"
                    ),
                ));
            }
            SeenProfiles::Scoped(seen) => {
                if effective_profiles.is_empty() {
                    return Err(parse_err(
                        file,
                        line,
                        format!(
                            "duplicate {kind_label} id `{id}` without profile scope overlaps existing scoped profiles"
                        ),
                    ));
                }
                let incoming: BTreeSet<String> = effective_profiles.iter().cloned().collect();
                let overlap: Vec<String> = seen.intersection(&incoming).cloned().collect();
                if !overlap.is_empty() {
                    return Err(parse_err(
                        file,
                        line,
                        format!(
                            "duplicate {kind_label} id `{id}` has overlapping profiles: {}",
                            overlap.join(", ")
                        ),
                    ));
                }
                seen.extend(incoming);
            }
        }
    } else if effective_profiles.is_empty() {
        map.insert(id.to_string(), SeenProfiles::Unscoped);
    } else {
        map.insert(
            id.to_string(),
            SeenProfiles::Scoped(effective_profiles.iter().cloned().collect()),
        );
    }
    Ok(())
}

/// Parse and strictly validate a `*.contracts.hpp` sidecar from string content.
///
/// - `relpath` is the repository-relative path of the sidecar (e.g. `include/seastar/core/gate.hh.contracts.hpp`).
/// - `expected_source_relpath` is the expected adjacent original source path (e.g. `include/seastar/core/gate.hh`).
///   When `Some`, every `//@ bind` `owner.file` and `//@ type` `location.file` MUST match it exactly.
pub fn parse_sidecar_str(
    relpath: &str,
    content: &str,
    expected_source_relpath: Option<&str>,
) -> Result<SidecarFile, SidecarError> {
    let sha256 = sha256_bytes(content.as_bytes());
    let source_relpath = expected_source_relpath
        .map(str::to_string)
        .unwrap_or_else(|| {
            relpath
                .strip_suffix(".contracts.hpp")
                .unwrap_or(relpath)
                .to_string()
        });

    let lines: Vec<&str> = content.lines().collect();

    // 1. Parse preamble lines (before first `//@`) and symbolic type aliases,
    //    and collect raw annotation blocks with their immediately following declarations.
    let mut header_lines = Vec::new();
    let mut aliases = Vec::new();
    let mut preamble_lines = Vec::new();
    let mut seen_first_annotation = false;

    let mut raw_blocks: Vec<RawBlock> = Vec::new();
    let mut cur_annotations: Vec<RawAnnotation> = Vec::new();

    let mut idx = 0usize;
    while idx < lines.len() {
        let line = lines[idx];
        let trimmed_start = line.trim_start();
        if let Some(after) = trimmed_start.strip_prefix("//@") {
            seen_first_annotation = true;
            if after.starts_with("    ") && !cur_annotations.is_empty() {
                if let Some(last) = cur_annotations.last_mut() {
                    last.text.push(' ');
                    last.text.push_str(after.trim());
                }
            } else {
                cur_annotations.push(RawAnnotation {
                    text: after.trim().to_string(),
                    line: idx + 1,
                });
            }
            idx += 1;
            continue;
        }

        if !cur_annotations.is_empty() {
            if line.trim().is_empty() {
                let first = &cur_annotations[0];
                return Err(parse_err(
                    relpath,
                    first.line,
                    format!(
                        "detached annotation block separated by blank line before declaration (`//@ {}`)",
                        first.text
                    ),
                ));
            }
            let start_line = idx + 1;
            let mut decl = line.trim().to_string();
            while !decl.contains(';')
                && idx + 1 < lines.len()
                && !decl.contains('{')
                && !decl.contains('}')
            {
                idx += 1;
                decl.push(' ');
                decl.push_str(lines[idx].trim());
            }
            let block_start = cur_annotations[0].line - 1;
            raw_blocks.push(RawBlock {
                annotations: std::mem::take(&mut cur_annotations),
                declaration: decl,
                decl_line: start_line,
                raw_text: lines[block_start..=idx].join("\n"),
            });
            idx += 1;
            continue;
        }

        if !seen_first_annotation {
            preamble_lines.push(line.to_string());
            if let Some(cpp_type) = line.trim().strip_prefix("// symbolic C++ type:") {
                let cpp_type = cpp_type.trim().to_string();
                let alias_line = idx + 1;
                if idx + 1 < lines.len() {
                    let next_trimmed = lines[idx + 1].trim();
                    if let Some(rest) = next_trimmed.strip_prefix("struct ") {
                        if let Some(alias) = rest.strip_suffix(';') {
                            aliases.push(TypeAliasDecl {
                                alias: alias.trim().to_string(),
                                cpp_type,
                                line: alias_line,
                            });
                            preamble_lines.push(lines[idx + 1].to_string());
                            idx += 2;
                            continue;
                        }
                    }
                }
                header_lines.push(line.to_string());
            } else if !line.trim().is_empty() {
                header_lines.push(line.to_string());
            }
        }
        idx += 1;
    }

    if !cur_annotations.is_empty() {
        let first_line = cur_annotations[0].line;
        return Err(parse_err(
            relpath,
            first_line,
            "detached annotation block without a following C++ declaration stub",
        ));
    }

    let raw_preamble = preamble_lines.join("\n");
    let preamble_sha256 = sha256_bytes(raw_preamble.as_bytes());
    let preamble = SidecarPreamble {
        header_lines,
        aliases,
        raw_preamble,
        preamble_sha256,
    };

    // 2. Validate and convert every raw block into TypeBlock or TargetBlock.
    let mut type_blocks = Vec::new();
    let mut target_blocks = Vec::new();
    let mut seen_target_profiles: HashMap<String, SeenProfiles> = HashMap::new();
    let mut seen_type_profiles: HashMap<String, SeenProfiles> = HashMap::new();

    for rb in raw_blocks {
        let mut grouped: HashMap<&str, Vec<(&str, usize)>> = HashMap::new();
        for ann in &rb.annotations {
            let (key, val) = split_directive(&ann.text);
            if key.is_empty() {
                return Err(parse_err(
                    relpath,
                    ann.line,
                    "empty //@ directive is forbidden",
                ));
            }
            match key {
                "type" | "target" | "profiles" | "bind" | "status" | "provenance" | "domain"
                | "pure" | "allows_wrap" | "modifies" | "throws" | "requires" | "ensures"
                | "ensures_on_throw" | "ghost" | "antt" | "invariant" | "model"
                | "loop-invariant" | "decreases" | "progress" | "untrusted" | "max_alloc"
                | "max_entries" | "max_body_size" | "proof" => {
                    grouped.entry(key).or_default().push((val, ann.line));
                }
                unknown => {
                    return Err(parse_err(
                        relpath,
                        ann.line,
                        format!("unknown sidecar directive `//@ {unknown}`"),
                    ));
                }
            }
        }

        let has_type = grouped.contains_key("type");
        let has_target = grouped.contains_key("target");

        if has_type && has_target {
            return Err(parse_err(
                relpath,
                rb.decl_line,
                "annotation block cannot combine //@ type and //@ target",
            ));
        }

        if has_type {
            // Strictly reject orphan target directives on //@ type blocks!
            for forbidden in [
                "status",
                "provenance",
                "bind",
                "requires",
                "ensures",
                "ensures_on_throw",
                "throws",
                "modifies",
                "pure",
                "allows_wrap",
                "loop-invariant",
                "decreases",
                "progress",
                "untrusted",
                "max_alloc",
                "max_entries",
                "max_body_size",
            ] {
                if let Some(entries) = grouped.get(forbidden) {
                    return Err(parse_err(
                        relpath,
                        entries[0].1,
                        format!("//@ {forbidden} is forbidden on //@ type blocks"),
                    ));
                }
            }

            let type_entries = &grouped["type"];
            if type_entries.len() != 1 {
                return Err(parse_err(
                    relpath,
                    type_entries[1].1,
                    "duplicate //@ type in a single block",
                ));
            }
            let (raw_type_json, type_line) = type_entries[0];
            let parsed_json: Value = serde_json::from_str(raw_type_json).map_err(|e| {
                parse_err(
                    relpath,
                    type_line,
                    format!("malformed //@ type JSON: {e}"),
                )
            })?;
            let obj = parsed_json.as_object().ok_or_else(|| {
                parse_err(relpath, type_line, "//@ type payload must be a JSON object")
            })?;
            let type_id = obj
                .get("id")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .ok_or_else(|| {
                    parse_err(relpath, type_line, "//@ type requires non-empty string `id`")
                })?
                .to_string();
            let cpp = obj
                .get("cpp")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .ok_or_else(|| {
                    parse_err(
                        relpath,
                        type_line,
                        "//@ type requires non-empty string `cpp`",
                    )
                })?
                .to_string();
            let loc_obj = obj.get("location").and_then(Value::as_object).ok_or_else(|| {
                parse_err(
                    relpath,
                    type_line,
                    "//@ type requires a `location` JSON object",
                )
            })?;
            let location =
                parse_owner_location(loc_obj, expected_source_relpath, relpath, type_line, "type.location")?;

            let json_profiles: Option<Vec<String>> = match obj.get("profiles") {
                None => None,
                Some(Value::Array(arr)) => {
                    if arr.is_empty() {
                        return Err(parse_err(
                            relpath,
                            type_line,
                            "//@ type `profiles` array must be non-empty when present",
                        ));
                    }
                    let mut set = BTreeSet::new();
                    for v in arr {
                        let s = v
                            .as_str()
                            .filter(|s| !s.trim().is_empty())
                            .ok_or_else(|| {
                                parse_err(
                                    relpath,
                                    type_line,
                                    "//@ type `profiles` entries must be non-empty strings",
                                )
                            })?;
                        if !set.insert(s.to_string()) {
                            return Err(parse_err(
                                relpath,
                                type_line,
                                format!("duplicate profile `{s}` in //@ type payload"),
                            ));
                        }
                    }
                    Some(set.into_iter().collect())
                }
                Some(_) => {
                    return Err(parse_err(
                        relpath,
                        type_line,
                        "//@ type `profiles` must be an array of strings",
                    ));
                }
            };

            let profile_scope = match grouped.get("profiles") {
                None => None,
                Some(entries) if entries.len() == 1 => {
                    Some(parse_profiles_directive(entries[0].0, relpath, entries[0].1)?)
                }
                Some(entries) => {
                    return Err(parse_err(
                        relpath,
                        entries[1].1,
                        "duplicate //@ profiles in a single //@ type block",
                    ));
                }
            };

            let effective_profiles = match (&profile_scope, &json_profiles) {
                (Some(ps), Some(jp)) => {
                    if ps.profiles != *jp {
                        return Err(parse_err(
                            relpath,
                            ps.line,
                            "//@ profiles conflicts with //@ type JSON `profiles`",
                        ));
                    }
                    ps.profiles.clone()
                }
                (Some(ps), None) => ps.profiles.clone(),
                (None, Some(jp)) => jp.clone(),
                (None, None) => Vec::new(),
            };

            record_disjoint_profiles(
                &mut seen_type_profiles,
                &type_id,
                &effective_profiles,
                relpath,
                type_line,
                "type",
            )?;

            let mut domains = Vec::new();
            let mut unused_obj_domains = BTreeMap::new();
            let mut antt_decls = Vec::new();
            let mut clauses = Vec::new();
            for ann in &rb.annotations {
                let (key, val) = split_directive(&ann.text);
                match key {
                    "type" | "profiles" => {}
                    "domain" => parse_domain_directive(
                        val,
                        relpath,
                        ann.line,
                        false,
                        &mut domains,
                        &mut unused_obj_domains,
                    )?,
                    "antt" => antt_decls.push(parse_antt_decl(val, relpath, ann.line)?),
                    "model" => {
                        parse_model_syntax(val, relpath, ann.line)?;
                        clauses.push(ContractClause {
                            kind: ClauseKind::Model,
                            text: val.to_string(),
                            line: ann.line,
                        });
                    }
                    "invariant" => clauses.push(ContractClause {
                        kind: ClauseKind::Invariant,
                        text: val.to_string(),
                        line: ann.line,
                    }),
                    "ghost" => clauses.push(ContractClause {
                        kind: ClauseKind::Ghost,
                        text: val.to_string(),
                        line: ann.line,
                    }),
                    "proof" => clauses.push(ContractClause {
                        kind: ClauseKind::Proof,
                        text: val.to_string(),
                        line: ann.line,
                    }),
                    _ => {}
                }
            }

            let stub = parse_cpp_stub(&rb.declaration, rb.decl_line);
            type_blocks.push(TypeBlock {
                line: type_line,
                type_payload: TypePayload {
                    id: type_id,
                    cpp,
                    location,
                    profiles: json_profiles,
                    raw_json: parsed_json,
                    raw_text: raw_type_json.to_string(),
                },
                profile_scope,
                effective_profiles,
                domains,
                antt_decls,
                clauses,
                stub,
                raw_text: rb.raw_text,
            });
            continue;
        }

        if !has_target {
            // Reject orphan //@ status, //@ bind, or any other annotation outside //@ target!
            if let Some(entries) = grouped.get("status") {
                return Err(parse_err(
                    relpath,
                    entries[0].1,
                    "orphan //@ status outside a //@ target block",
                ));
            }
            if let Some(entries) = grouped.get("bind") {
                return Err(parse_err(
                    relpath,
                    entries[0].1,
                    "orphan //@ bind outside a //@ target block",
                ));
            }
            let first = &rb.annotations[0];
            return Err(parse_err(
                relpath,
                first.line,
                format!(
                    "orphan annotation block without //@ target or //@ type (`//@ {}`)",
                    first.text
                ),
            ));
        }

        // --- Target block ---
        let target_entries = &grouped["target"];
        if target_entries.len() != 1 {
            return Err(parse_err(
                relpath,
                target_entries[1].1,
                "target block must declare exactly one //@ target",
            ));
        }
        let (selector, target_line) = target_entries[0];
        if selector.is_empty() {
            return Err(parse_err(relpath, target_line, "empty //@ target selector"));
        }

        // Exactly one //@ status: strictly `ready` or `pending` (NEVER `proved`!).
        let status_entries = grouped.get("status").ok_or_else(|| {
            parse_err(
                relpath,
                target_line,
                format!("target `{selector}` is missing required //@ status (ready|pending)"),
            )
        })?;
        if status_entries.len() != 1 {
            return Err(parse_err(
                relpath,
                status_entries[1].1,
                format!("target `{selector}` must declare exactly one //@ status"),
            ));
        }
        let (status_str, status_line) = status_entries[0];
        let status = match status_str {
            "ready" => AnnotationStatus::Ready,
            "pending" => AnnotationStatus::Pending,
            other => {
                return Err(parse_err(
                    relpath,
                    status_line,
                    format!(
                        "invalid //@ status `{other}` for target `{selector}` (must be `ready` or `pending`; proof outcomes such as `proved` are strictly separate)"
                    ),
                ));
            }
        };

        // Exactly one valid //@ bind JSON object.
        let bind_entries = grouped.get("bind").ok_or_else(|| {
            parse_err(
                relpath,
                target_line,
                format!("target `{selector}` requires exactly one //@ bind JSON directive"),
            )
        })?;
        if bind_entries.len() != 1 {
            return Err(parse_err(
                relpath,
                bind_entries[1].1,
                format!("target `{selector}` has duplicate //@ bind directives"),
            ));
        }
        let (raw_bind_json, bind_line) = bind_entries[0];
        let bind_val: Value = serde_json::from_str(raw_bind_json).map_err(|e| {
            parse_err(
                relpath,
                bind_line,
                format!("target `{selector}` has malformed //@ bind JSON: {e}"),
            )
        })?;
        let bind_obj = bind_val.as_object().ok_or_else(|| {
            parse_err(
                relpath,
                bind_line,
                format!("target `{selector}` //@ bind must be a JSON object"),
            )
        })?;
        let target_id = bind_obj
            .get("id")
            .and_then(Value::as_str)
            .filter(|s| !s.trim().is_empty())
            .ok_or_else(|| {
                parse_err(
                    relpath,
                    bind_line,
                    format!("target `{selector}` //@ bind requires non-empty string `id`"),
                )
            })?
            .to_string();

        let owner_obj = bind_obj
            .get("owner")
            .and_then(Value::as_object)
            .ok_or_else(|| {
                parse_err(
                    relpath,
                    bind_line,
                    format!("target `{selector}` //@ bind requires an `owner` JSON object"),
                )
            })?;
        let owner = parse_owner_location(
            owner_obj,
            expected_source_relpath,
            relpath,
            bind_line,
            "bind.owner",
        )?;

        let canonical_signature = match bind_obj.get("canonical_signature") {
            None => String::new(),
            Some(Value::String(s)) => s.clone(),
            Some(other) => {
                return Err(parse_err(
                    relpath,
                    bind_line,
                    format!("bind.canonical_signature must be a string, got {other}"),
                ));
            }
        };

        let ownership = match bind_obj.get("ownership") {
            None | Some(Value::Null) => None,
            Some(Value::String(s)) => Some(s.clone()),
            Some(other) => {
                return Err(parse_err(
                    relpath,
                    bind_line,
                    format!("bind.ownership must be a string, got {other}"),
                ));
            }
        };

        let qualifiers = match bind_obj.get("qualifiers") {
            None => BindQualifiers::default(),
            Some(Value::Object(qobj)) => BindQualifiers {
                is_const: qobj.get("const").and_then(Value::as_bool).unwrap_or(false),
                is_static: qobj.get("static").and_then(Value::as_bool).unwrap_or(false),
                exception_specification: qobj
                    .get("exception_specification")
                    .and_then(Value::as_i64)
                    .unwrap_or(0),
                ref_qualifier: qobj
                    .get("ref")
                    .and_then(Value::as_str)
                    .unwrap_or("none")
                    .to_string(),
            },
            Some(other) => {
                return Err(parse_err(
                    relpath,
                    bind_line,
                    format!("bind.qualifiers must be a JSON object, got {other}"),
                ));
            }
        };

        let template_context = bind_obj
            .get("template_context")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let template_parameters = bind_obj
            .get("template_parameters")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();

        let mut bind_profiles = BTreeMap::new();
        if let Some(p_val) = bind_obj.get("profiles") {
            let p_obj = p_val.as_object().ok_or_else(|| {
                parse_err(
                    relpath,
                    bind_line,
                    format!("target `{selector}` bind.profiles must be a JSON object"),
                )
            })?;
            for (pid, pmeta) in p_obj {
                if pid.trim().is_empty() || !pmeta.is_object() {
                    return Err(parse_err(
                        relpath,
                        bind_line,
                        format!(
                            "target `{selector}` bind.profiles entry `{pid}` must map a non-empty profile ID to an object"
                        ),
                    ));
                }
                bind_profiles.insert(pid.clone(), pmeta.clone());
            }
        }

        let toolchain = bind_obj
            .get("toolchain")
            .and_then(Value::as_str)
            .map(str::to_string);

        // Optional //@ profiles directive reconciled with bind.profiles (#229)
        let profile_scope = match grouped.get("profiles") {
            None => None,
            Some(entries) if entries.len() == 1 => {
                Some(parse_profiles_directive(entries[0].0, relpath, entries[0].1)?)
            }
            Some(entries) => {
                return Err(parse_err(
                    relpath,
                    entries[1].1,
                    "duplicate //@ profiles in a single //@ target block",
                ));
            }
        };

        let effective_profiles: Vec<String> = match &profile_scope {
            Some(ps) => {
                if !bind_profiles.is_empty() {
                    let bind_keys: Vec<String> = bind_profiles.keys().cloned().collect();
                    if ps.profiles != bind_keys {
                        return Err(parse_err(
                            relpath,
                            ps.line,
                            format!(
                                "//@ profiles ({}) does not match bind.profiles ({})",
                                ps.profiles.join(", "),
                                bind_keys.join(", ")
                            ),
                        ));
                    }
                }
                ps.profiles.clone()
            }
            None => bind_profiles.keys().cloned().collect(),
        };

        record_disjoint_profiles(
            &mut seen_target_profiles,
            &target_id,
            &effective_profiles,
            relpath,
            target_line,
            "target",
        )?;

        // Optional //@ provenance: strictly `inferred`, `independent`, `rfc`, or `bug-regression`.
        let (provenance, provenance_line) = match grouped.get("provenance") {
            None => (None, None),
            Some(entries) if entries.len() == 1 => {
                let (prov_str, prov_line) = entries[0];
                let parsed = SpecProvenance::parse(prov_str).ok_or_else(|| {
                    parse_err(
                        relpath,
                        prov_line,
                        format!(
                            "invalid //@ provenance `{prov_str}` for target `{selector}` (expected one of: {})",
                            SpecProvenance::ALL_NAMES.join(", ")
                        ),
                    )
                })?;
                (Some(parsed), Some(prov_line))
            }
            Some(entries) => {
                return Err(parse_err(
                    relpath,
                    entries[1].1,
                    format!("target `{selector}` must declare at most one //@ provenance directive"),
                ));
            }
        };

        // Check //@ pure
        let (is_pure, pure_line) = match grouped.get("pure") {
            None => (false, None),
            Some(entries) if entries.len() == 1 => {
                if !entries[0].0.is_empty() {
                    return Err(parse_err(
                        relpath,
                        entries[0].1,
                        "//@ pure takes no arguments",
                    ));
                }
                (true, Some(entries[0].1))
            }
            Some(entries) => {
                return Err(parse_err(
                    relpath,
                    entries[1].1,
                    "duplicate //@ pure directive",
                ));
            }
        };

        // Check //@ allows_wrap
        let (allows_wrap, allows_wrap_line) = match grouped.get("allows_wrap") {
            None => (false, None),
            Some(entries) if entries.len() == 1 => {
                if !entries[0].0.is_empty() {
                    return Err(parse_err(
                        relpath,
                        entries[0].1,
                        "//@ allows_wrap takes no arguments",
                    ));
                }
                (true, Some(entries[0].1))
            }
            Some(entries) => {
                return Err(parse_err(
                    relpath,
                    entries[1].1,
                    "duplicate //@ allows_wrap directive",
                ));
            }
        };

        // Check //@ proof uniqueness
        if let Some(entries) = grouped.get("proof") {
            if entries.len() > 1 {
                return Err(parse_err(
                    relpath,
                    entries[1].1,
                    "duplicate //@ proof directive",
                ));
            }
        }

        let mut domains = Vec::new();
        let mut object_domains = BTreeMap::new();
        let mut antt_decls = Vec::new();
        let mut clauses = Vec::new();
        for ann in &rb.annotations {
            let (key, val) = split_directive(&ann.text);
            match key {
                "target" | "bind" | "status" | "provenance" | "profiles" | "pure"
                | "allows_wrap" => {}
                "domain" => parse_domain_directive(
                    val,
                    relpath,
                    ann.line,
                    true,
                    &mut domains,
                    &mut object_domains,
                )?,
                "antt" => antt_decls.push(parse_antt_decl(val, relpath, ann.line)?),
                "model" => {
                    parse_model_syntax(val, relpath, ann.line)?;
                    clauses.push(ContractClause {
                        kind: ClauseKind::Model,
                        text: val.to_string(),
                        line: ann.line,
                    });
                }
                "requires" => clauses.push(ContractClause {
                    kind: ClauseKind::Requires,
                    text: val.to_string(),
                    line: ann.line,
                }),
                "ensures" => clauses.push(ContractClause {
                    kind: ClauseKind::Ensures,
                    text: val.to_string(),
                    line: ann.line,
                }),
                "ensures_on_throw" => clauses.push(ContractClause {
                    kind: ClauseKind::EnsuresOnThrow,
                    text: val.to_string(),
                    line: ann.line,
                }),
                "throws" => clauses.push(ContractClause {
                    kind: ClauseKind::Throws,
                    text: val.to_string(),
                    line: ann.line,
                }),
                "modifies" => clauses.push(ContractClause {
                    kind: ClauseKind::Modifies,
                    text: val.to_string(),
                    line: ann.line,
                }),
                "ghost" => clauses.push(ContractClause {
                    kind: ClauseKind::Ghost,
                    text: val.to_string(),
                    line: ann.line,
                }),
                "invariant" => clauses.push(ContractClause {
                    kind: ClauseKind::Invariant,
                    text: val.to_string(),
                    line: ann.line,
                }),
                "loop-invariant" => clauses.push(ContractClause {
                    kind: ClauseKind::LoopInvariant,
                    text: val.to_string(),
                    line: ann.line,
                }),
                "decreases" => clauses.push(ContractClause {
                    kind: ClauseKind::Decreases,
                    text: val.to_string(),
                    line: ann.line,
                }),
                "progress" => {
                    parse_progress_clause_text(val)
                        .map_err(|msg| parse_err(relpath, ann.line, msg))?;
                    clauses.push(ContractClause {
                        kind: ClauseKind::Progress,
                        text: val.to_string(),
                        line: ann.line,
                    });
                }
                "untrusted" => {
                    parse_untrusted_clause_text(val)
                        .map_err(|msg| parse_err(relpath, ann.line, msg))?;
                    clauses.push(ContractClause {
                        kind: ClauseKind::Untrusted,
                        text: val.to_string(),
                        line: ann.line,
                    });
                }
                "max_alloc" => {
                    parse_resource_bound_clause_text("max_alloc", val)
                        .map_err(|msg| parse_err(relpath, ann.line, msg))?;
                    clauses.push(ContractClause {
                        kind: ClauseKind::MaxAlloc,
                        text: val.to_string(),
                        line: ann.line,
                    });
                }
                "max_entries" => {
                    parse_resource_bound_clause_text("max_entries", val)
                        .map_err(|msg| parse_err(relpath, ann.line, msg))?;
                    clauses.push(ContractClause {
                        kind: ClauseKind::MaxEntries,
                        text: val.to_string(),
                        line: ann.line,
                    });
                }
                "max_body_size" => {
                    parse_resource_bound_clause_text("max_body_size", val)
                        .map_err(|msg| parse_err(relpath, ann.line, msg))?;
                    clauses.push(ContractClause {
                        kind: ClauseKind::MaxBodySize,
                        text: val.to_string(),
                        line: ann.line,
                    });
                }
                "proof" => clauses.push(ContractClause {
                    kind: ClauseKind::Proof,
                    text: val.to_string(),
                    line: ann.line,
                }),
                _ => {}
            }
        }

        let stub = parse_cpp_stub(&rb.declaration, rb.decl_line);
        let block_sha256 = sha256_bytes(rb.raw_text.as_bytes());
        let qualified_name = qualified_name_from_selector(selector);

        target_blocks.push(TargetBlock {
            line: target_line,
            selector: selector.to_string(),
            qualified_name,
            status,
            status_line,
            bind: BindRecord {
                id: target_id,
                canonical_signature,
                owner,
                ownership,
                qualifiers,
                template_context,
                template_parameters,
                profiles: bind_profiles,
                toolchain,
                raw_json: bind_val,
                raw_text: raw_bind_json.to_string(),
            },
            bind_line,
            profile_scope,
            effective_profiles,
            is_pure,
            pure_line,
            allows_wrap,
            allows_wrap_line,
            provenance,
            provenance_line,
            domains,
            object_domains,
            antt_decls,
            clauses,
            stub,
            block_sha256,
            raw_text: rb.raw_text,
        });
    }

    Ok(SidecarFile {
        relpath: relpath.to_string(),
        source_relpath,
        preamble,
        type_blocks,
        target_blocks,
        sha256,
    })
}

#[derive(Debug, PartialEq, Eq)]
struct StructuralFingerprint {
    symbolic_aliases: Vec<String>,
    type_lines: Vec<String>,
    target_lines: Vec<String>,
    bind_lines: Vec<String>,
    non_comment_lines: Vec<String>,
}

fn extract_structural_fingerprint(text: &str) -> StructuralFingerprint {
    let mut symbolic_aliases = Vec::new();
    let mut type_lines = Vec::new();
    let mut target_lines = Vec::new();
    let mut bind_lines = Vec::new();
    let mut non_comment_lines = Vec::new();

    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with("// symbolic C++ type:") {
            symbolic_aliases.push(line.to_string());
        } else if trimmed.starts_with("//@ type ") {
            type_lines.push(line.to_string());
        } else if trimmed.starts_with("//@ target ") {
            target_lines.push(line.to_string());
        } else if trimmed.starts_with("//@ bind ") {
            bind_lines.push(line.to_string());
        } else if !trimmed.starts_with("//") {
            non_comment_lines.push(line.to_string());
        }
    }

    StructuralFingerprint {
        symbolic_aliases,
        type_lines,
        target_lines,
        bind_lines,
        non_comment_lines,
    }
}

/// Verify byte-exact structural preservation between `before` and `after` versions
/// of a `*.contracts.hpp` sidecar file.
///
/// Checks exact equality of:
/// - every `// symbolic C++ type: ...` alias comment,
/// - every `//@ type ...` line,
/// - every `//@ target ...` line,
/// - every `//@ bind ...` line, and
/// - every non-comment C++ line (including `#pragma once`, `namespace`, `struct` aliases,
///   `struct record_*`, function declaration stubs, and closing `}`).
///
/// Contract clause edits (`//@ status`, `//@ requires`, `//@ ensures`, `//@ throws`,
/// `//@ modifies`, `//@ antt`, `//@ ghost`, `//@ invariant`, `//@ pure`) are allowed.
pub fn verify_structural_preservation(before: &str, after: &str) -> Result<(), SidecarError> {
    let b = extract_structural_fingerprint(before);
    let a = extract_structural_fingerprint(after);

    if b.symbolic_aliases != a.symbolic_aliases {
        return Err(SidecarError::Preservation {
            message: format!(
                "symbolic C++ type aliases changed (before={} lines, after={} lines)",
                b.symbolic_aliases.len(),
                a.symbolic_aliases.len()
            ),
        });
    }
    if b.type_lines != a.type_lines {
        return Err(SidecarError::Preservation {
            message: format!(
                "//@ type directives changed (before={}, after={})",
                b.type_lines.len(),
                a.type_lines.len()
            ),
        });
    }
    if b.target_lines != a.target_lines {
        return Err(SidecarError::Preservation {
            message: format!(
                "//@ target directives changed (before={}, after={})",
                b.target_lines.len(),
                a.target_lines.len()
            ),
        });
    }
    if b.bind_lines != a.bind_lines {
        return Err(SidecarError::Preservation {
            message: format!(
                "//@ bind directives changed (before={}, after={})",
                b.bind_lines.len(),
                a.bind_lines.len()
            ),
        });
    }
    if b.non_comment_lines != a.non_comment_lines {
        return Err(SidecarError::Preservation {
            message: format!(
                "non-comment C++ stub/structural lines changed (before={}, after={})",
                b.non_comment_lines.len(),
                a.non_comment_lines.len()
            ),
        });
    }
    Ok(())
}

/// Verify monotonic structural preservation when scaffolding inserts new blocks into
/// an existing sidecar: every pre-existing symbolic alias, `//@ type`, `//@ target`,
/// `//@ bind`, non-comment C++ stub, and every `ready` target block MUST remain
/// present byte-exact in `after`.
pub fn verify_monotonic_preservation(
    relpath: &str,
    before: &str,
    after: &str,
) -> Result<(), SidecarError> {
    let b = extract_structural_fingerprint(before);
    let a = extract_structural_fingerprint(after);

    let check_subset = |label: &str, prev: &[String], next: &[String]| -> Result<(), SidecarError> {
        let next_set: BTreeSet<&str> = next.iter().map(String::as_str).collect();
        for item in prev {
            if !next_set.contains(item.as_str()) {
                return Err(SidecarError::Preservation {
                    message: format!("{relpath}: pre-existing {label} was modified or removed: `{item}`"),
                });
            }
        }
        Ok(())
    };

    check_subset("symbolic type alias", &b.symbolic_aliases, &a.symbolic_aliases)?;
    check_subset("//@ type directive", &b.type_lines, &a.type_lines)?;
    check_subset("//@ target directive", &b.target_lines, &a.target_lines)?;
    check_subset("//@ bind directive", &b.bind_lines, &a.bind_lines)?;
    check_subset("C++ stub line", &b.non_comment_lines, &a.non_comment_lines)?;

    // Also verify every pre-existing `ready` block appears verbatim in `after`
    // (normalizing CRLF so CRLF files whose lines were preserved untouched match `raw_text`).
    let parsed_before = parse_sidecar_str(relpath, before, None)?;
    let after_normalized = after.replace("\r\n", "\n");
    for tgt in &parsed_before.target_blocks {
        if tgt.status == AnnotationStatus::Ready
            && !after.contains(&tgt.raw_text)
            && !after_normalized.contains(&tgt.raw_text)
        {
            return Err(SidecarError::Preservation {
                message: format!(
                    "{relpath}: existing ready target `{}` was not preserved byte-exact",
                    tgt.selector
                ),
            });
        }
    }
    Ok(())
}
