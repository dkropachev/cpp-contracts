//! Fail-closed TOML boundary registry loader, validator, and canonical digest.

use contracts_schema::{
    canonical_json_sha256, is_normalized_relpath, open_regular_no_symlink, read_regular_to_string,
    strict_contained_path,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap};
use std::path::Path;
use std::sync::OnceLock;

#[cfg(test)]
thread_local! {
    static TEST_FS_CHECK_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_REGEX_COMPILE_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_test_counters() {
    TEST_FS_CHECK_COUNT.with(|c| c.set(0));
    TEST_REGEX_COMPILE_COUNT.with(|c| c.set(0));
}

#[cfg(test)]
pub(crate) fn test_fs_check_count() -> usize {
    TEST_FS_CHECK_COUNT.with(|c| c.get())
}

#[cfg(test)]
pub(crate) fn test_regex_compile_count() -> usize {
    TEST_REGEX_COMPILE_COUNT.with(|c| c.get())
}

#[cfg(test)]
pub(crate) fn record_regex_compile() {
    TEST_REGEX_COMPILE_COUNT.with(|c| c.set(c.get() + 1));
}

use crate::attestation::validate_external_attestation;
use crate::error::{BoundaryError, PolicyViolation};
use crate::model::{
    BoundaryClass, BoundaryEntry, BoundaryRegistry, ALLOWED_BOUNDARY_VERDICTS, ALL_VERDICTS,
    ANNOTATION_READINESS_STATUSES, ASSUMPTION_CATEGORIES, BOUNDARY_KINDS,
    CORE_ALLOWED_BOUNDARY_VERDICTS, CORE_VERDICTS, NATIVE_CATEGORIES, NATIVE_REGISTRY_KIND,
    REGISTRY_SCHEMA_VERSION, REQUIRED_SEASTAR_ISSUES, SEASTAR_CANONICAL_CATEGORIES,
    SEASTAR_REGISTRY_KIND, SOURCE_SCOPES,
};

fn entry_id_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[a-z0-9][a-z0-9._/-]*$").expect("valid regex"))
}

fn assumption_id_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[a-z][a-z0-9_]*$").expect("valid regex"))
}

fn issue_ref_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^dkropachev/cpp-contracts#[1-9][0-9]*$").expect("valid regex"))
}

/// Summary returned when a boundary registry passes all validations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValidationSummary {
    pub status: String,
    pub schema_version: u32,
    pub kind: String,
    pub registry_sha256: String,
    pub category_count: usize,
    pub entry_count: usize,
    pub unverified_tcb_count: usize,
    pub specification_premise_count: usize,
    pub covered_issues: Vec<String>,
}

impl ValidationSummary {
    pub fn unverified_tcb_count(&self) -> usize {
        self.unverified_tcb_count
    }

    pub fn specification_premise_count(&self) -> usize {
        self.specification_premise_count
    }
}

/// Compute the deterministic canonical JSON SHA-256 digest of a registry.
pub fn registry_digest(registry: &BoundaryRegistry) -> Result<String, BoundaryError> {
    Ok(canonical_json_sha256(registry)?)
}

/// Parse a `boundaries.toml` string into a `BoundaryRegistry` (`deny_unknown_fields`).
pub fn parse_registry_toml(input: &str) -> Result<BoundaryRegistry, BoundaryError> {
    Ok(toml::from_str(input)?)
}

/// Serialize a `BoundaryRegistry` into clean TOML.
pub fn registry_to_toml_string(registry: &BoundaryRegistry) -> Result<String, BoundaryError> {
    Ok(toml::to_string_pretty(registry)?)
}

/// Load a canonical `.toml` boundary registry, refusing symlinks at the file or
/// any ancestor, and validate all invariants fail-closed.
pub fn load_registry(
    path: &Path,
    repo_root: &Path,
    validate_paths: bool,
) -> Result<(BoundaryRegistry, ValidationSummary), BoundaryError> {
    let text = read_regular_to_string(path)?;
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .map(str::to_ascii_lowercase);
    let registry = match ext.as_deref() {
        Some("toml") => parse_registry_toml(&text)?,
        _ => return Err(BoundaryError::UnsupportedExtension(path.display().to_string())),
    };
    let summary = validate_registry(&registry, repo_root, validate_paths)?;
    Ok((registry, summary))
}

fn check_regular_source_file<'a>(
    repo_root: &Path,
    relpath: &'a str,
    label: &str,
    entry_id: &str,
    path_cache: &mut HashMap<&'a str, Result<(), (&'static str, String)>>,
    violations: &mut Vec<PolicyViolation>,
) {
    if !is_normalized_relpath(relpath) {
        violations.push(
            PolicyViolation::new(
                "invalid_source_path",
                format!("{label} must be a normalized repository-relative POSIX path: {relpath:?}"),
            )
            .with_boundary(entry_id),
        );
        return;
    }
    let outcome = path_cache.entry(relpath).or_insert_with(|| {
        #[cfg(test)]
        TEST_FS_CHECK_COUNT.with(|c| c.set(c.get() + 1));
        match strict_contained_path(repo_root, relpath) {
            Ok(full) => match open_regular_no_symlink(&full) {
                Ok(_) => Ok(()),
                Err(err) => {
                    let code = match err {
                        contracts_schema::SchemaError::SymlinkRejected { .. } => {
                            "symlink_source_path"
                        }
                        contracts_schema::SchemaError::PathTraversal { .. } => {
                            "escaped_source_path"
                        }
                        _ => "missing_source_path",
                    };
                    Err((code, err.to_string()))
                }
            },
            Err(err) => {
                let code = match err {
                    contracts_schema::SchemaError::SymlinkRejected { .. } => "symlink_source_path",
                    _ => "escaped_source_path",
                };
                Err((code, err.to_string()))
            }
        }
    });
    if let Err((code, err_msg)) = outcome {
        violations.push(
            PolicyViolation::new(*code, format!("{label} (`{relpath}`): {err_msg}"))
                .with_boundary(entry_id),
        );
    }
}

fn is_allowed_category(id: &str) -> bool {
    NATIVE_CATEGORIES.contains(&id) || SEASTAR_CANONICAL_CATEGORIES.contains(&id)
}

/// Validate a parsed `BoundaryRegistry` fail-closed.
pub fn validate_registry(
    registry: &BoundaryRegistry,
    repo_root: &Path,
    validate_paths: bool,
) -> Result<ValidationSummary, BoundaryError> {
    validate_registry_with_regexes(registry, repo_root, validate_paths, None)
        .map(|(summary, _)| summary)
}

/// Validate a parsed `BoundaryRegistry` fail-closed while deduplicating
/// filesystem checks on shared paths and retaining compiled `re:` target
/// regexes so downstream audit matchers do not recompile them.
pub(crate) fn validate_registry_with_regexes<'a>(
    registry: &'a BoundaryRegistry,
    repo_root: &Path,
    validate_paths: bool,
    existing_regexes: Option<&HashMap<String, Regex>>,
) -> Result<(ValidationSummary, HashMap<&'a str, Regex>), BoundaryError> {
    let mut violations: Vec<PolicyViolation> = Vec::new();
    let mut path_cache: HashMap<&'a str, Result<(), (&'static str, String)>> = HashMap::new();
    let mut compiled_regexes: HashMap<&'a str, Regex> = HashMap::new();
    let mut failed_regexes: HashMap<&'a str, String> = HashMap::new();
    let is_seastar = registry.kind == SEASTAR_REGISTRY_KIND;

    if registry.schema_version != REGISTRY_SCHEMA_VERSION {
        violations.push(PolicyViolation::new(
            "invalid_schema_version",
            format!(
                "schema_version must be {} (got {})",
                REGISTRY_SCHEMA_VERSION, registry.schema_version
            ),
        ));
    }

    if registry.kind != NATIVE_REGISTRY_KIND && registry.kind != SEASTAR_REGISTRY_KIND {
        violations.push(PolicyViolation::new(
            "invalid_registry_kind",
            format!(
                "kind {:?} must be either {:?} or {:?}",
                registry.kind, NATIVE_REGISTRY_KIND, SEASTAR_REGISTRY_KIND
            ),
        ));
    }
    if registry.repository.trim().is_empty() {
        violations.push(PolicyViolation::new(
            "invalid_repository",
            "repository must be a non-empty string",
        ));
    }
    if is_seastar && registry.repository != "dkropachev/seastar" {
        violations.push(PolicyViolation::new(
            "invalid_repository",
            "seastar-boundary-registry repository must be 'dkropachev/seastar'",
        ));
    }
    if registry.scope.policy_statement.trim().is_empty() {
        violations.push(PolicyViolation::new(
            "invalid_scope",
            "scope.policy_statement must be a non-empty string",
        ));
    }

    // Validate verdict_vocabulary if present (required for Seastar canonical registry)
    match &registry.verdict_vocabulary {
        None if is_seastar => {
            violations.push(PolicyViolation::new(
                "invalid_verdict_vocabulary",
                "seastar-boundary-registry requires verdict_vocabulary",
            ));
        }
        Some(vocab) => {
            check_bounded_set(
                &vocab.all,
                CORE_VERDICTS,
                ALL_VERDICTS,
                "verdict_vocabulary.all",
                &mut violations,
            );
            check_bounded_set(
                &vocab.allowed_for_boundaries,
                CORE_ALLOWED_BOUNDARY_VERDICTS,
                ALLOWED_BOUNDARY_VERDICTS,
                "verdict_vocabulary.allowed_for_boundaries",
                &mut violations,
            );
            check_exact_set(
                &vocab.unconditionally_forbidden_for_boundaries,
                &["proved"],
                "verdict_vocabulary.unconditionally_forbidden_for_boundaries",
                &mut violations,
            );
            check_exact_set(
                &vocab.annotation_readiness_separate,
                ANNOTATION_READINESS_STATUSES,
                "verdict_vocabulary.annotation_readiness_separate",
                &mut violations,
            );
        }
        None => {}
    }

    // Validate categories
    let mut declared_category_ids: Vec<&str> = Vec::new();
    let mut declared_category_set: BTreeSet<&str> = BTreeSet::new();
    if registry.categories.is_empty() {
        violations.push(PolicyViolation::new(
            "invalid_categories",
            "categories must be non-empty",
        ));
    } else {
        for cat in &registry.categories {
            if cat.id.trim().is_empty()
                || cat.title.trim().is_empty()
                || cat.description.trim().is_empty()
            {
                violations.push(PolicyViolation::new(
                    "invalid_category_object",
                    format!("category `{}` must have non-empty id, title, and description", cat.id),
                ));
                continue;
            }
            if !is_allowed_category(&cat.id) {
                violations.push(PolicyViolation::new(
                    "unknown_category",
                    format!("category `{}` is not in the permitted boundary category allowlist", cat.id),
                ));
            }
            if !declared_category_set.insert(cat.id.as_str()) {
                violations.push(PolicyViolation::new(
                    "duplicate_category",
                    format!("duplicate category id declared: `{}`", cat.id),
                ));
            }
            declared_category_ids.push(cat.id.as_str());
        }
        if is_seastar && declared_category_ids.as_slice() != SEASTAR_CANONICAL_CATEGORIES {
            violations.push(PolicyViolation::new(
                "missing_or_reordered_categories",
                format!(
                    "categories must exactly match required canonical Seastar categories: {:?}",
                    SEASTAR_CANONICAL_CATEGORIES
                ),
            ));
        }
    }

    // Validate entries
    let mut seen_ids: BTreeSet<&str> = BTreeSet::new();
    let mut entry_ids_in_order: Vec<&str> = Vec::new();
    let mut covered_categories: BTreeSet<&str> = BTreeSet::new();
    let mut covered_issues: BTreeSet<String> = BTreeSet::new();
    let mut ordinary_clang_entry: Option<&BoundaryEntry> = None;

    if registry.entries.is_empty() {
        violations.push(PolicyViolation::new(
            "empty_entries",
            "entries must be a non-empty list",
        ));
    } else {
        for (idx, entry) in registry.entries.iter().enumerate() {
            let entry_id = if entry.id.trim().is_empty() || !entry_id_re().is_match(&entry.id) {
                violations.push(PolicyViolation::new(
                    "invalid_entry_id",
                    format!("entries[{idx}] has invalid id: {:?}", entry.id),
                ));
                format!("entries[{idx}]")
            } else {
                if !seen_ids.insert(entry.id.as_str()) {
                    violations.push(
                        PolicyViolation::new(
                            "duplicate_entry_id",
                            format!("duplicate boundary entry id: `{}`", entry.id),
                        )
                        .with_boundary(&entry.id),
                    );
                }
                entry_ids_in_order.push(entry.id.as_str());
                entry.id.clone()
            };

            if !is_allowed_category(&entry.category)
                || !declared_category_set.contains(entry.category.as_str())
            {
                violations.push(
                    PolicyViolation::new(
                        "unknown_category",
                        format!("unknown or undeclared category: {:?}", entry.category),
                    )
                    .with_boundary(&entry_id),
                );
            } else {
                covered_categories.insert(entry.category.as_str());
            }

            if entry.title.trim().is_empty() {
                violations.push(
                    PolicyViolation::new("empty_title", "title must be a non-empty string")
                        .with_boundary(&entry_id),
                );
            }
            if !BOUNDARY_KINDS.contains(&entry.boundary_kind.as_str()) {
                violations.push(
                    PolicyViolation::new(
                        "invalid_boundary_kind",
                        format!("invalid boundary_kind: {:?}", entry.boundary_kind),
                    )
                    .with_boundary(&entry_id),
                );
            } else if entry.boundary_class == Some(BoundaryClass::SpecificationPremise)
                && entry.boundary_kind != "impossible-unconditional-guarantee"
            {
                violations.push(
                    PolicyViolation::new(
                        "invalid_boundary_class",
                        format!(
                            "boundary_kind {:?} cannot be classified as 'specification-premise' (must be 'unverified-tcb')",
                            entry.boundary_kind
                        ),
                    )
                    .with_boundary(&entry_id),
                );
            }
            if entry.rationale.trim().is_empty() {
                violations.push(
                    PolicyViolation::new("empty_rationale", "rationale must be a non-empty string")
                        .with_boundary(&entry_id),
                );
            }
            if entry.strongest_achievable_guarantee.trim().is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "empty_strongest_guarantee",
                        "strongest_achievable_guarantee must be a non-empty string",
                    )
                    .with_boundary(&entry_id),
                );
            }

            // Validate sources
            if entry.sources.is_empty() {
                violations.push(
                    PolicyViolation::new("empty_sources", "sources must be a non-empty list")
                        .with_boundary(&entry_id),
                );
            } else {
                let mut seen_src: BTreeSet<&str> = BTreeSet::new();
                let mut src_order: Vec<&str> = Vec::new();
                for (s_idx, src) in entry.sources.iter().enumerate() {
                    if !SOURCE_SCOPES.contains(&src.scope.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "invalid_source_scope",
                                format!(
                                    "sources[{s_idx}].scope must be one of {:?}",
                                    SOURCE_SCOPES
                                ),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    if !is_normalized_relpath(&src.path) {
                        violations.push(
                            PolicyViolation::new(
                                "invalid_source_path",
                                format!(
                                    "sources[{s_idx}].path must be a normalized relative POSIX path: {:?}",
                                    src.path
                                ),
                            )
                            .with_boundary(&entry_id),
                        );
                        continue;
                    }
                    if !seen_src.insert(src.path.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "duplicate_source_path",
                                format!("duplicate source path in entry: `{}`", src.path),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    src_order.push(src.path.as_str());

                    if src.generated {
                        if src
                            .generator
                            .as_deref()
                            .map(str::trim)
                            .unwrap_or("")
                            .is_empty()
                        {
                            violations.push(
                                PolicyViolation::new(
                                    "empty_generator",
                                    format!("sources[{s_idx}].generator must be non-empty when generated=true"),
                                )
                                .with_boundary(&entry_id),
                            );
                        }
                        match src.generator_source.as_deref() {
                            Some(gen_src) => {
                                if validate_paths {
                                    check_regular_source_file(
                                        repo_root,
                                        gen_src,
                                        &format!("sources[{s_idx}].generator_source"),
                                        &entry_id,
                                        &mut path_cache,
                                        &mut violations,
                                    );
                                } else if !is_normalized_relpath(gen_src) {
                                    violations.push(
                                        PolicyViolation::new(
                                            "invalid_source_path",
                                            format!(
                                                "sources[{s_idx}].generator_source must be a normalized relative POSIX path: {gen_src:?}"
                                            ),
                                        )
                                        .with_boundary(&entry_id),
                                    );
                                }
                            }
                            None => {
                                violations.push(
                                    PolicyViolation::new(
                                        "invalid_source_keys",
                                        format!("sources[{s_idx}] requires generator_source when generated=true"),
                                    )
                                    .with_boundary(&entry_id),
                                );
                            }
                        }
                    } else {
                        if src.generator.is_some() || src.generator_source.is_some() {
                            violations.push(
                                PolicyViolation::new(
                                    "invalid_source_keys",
                                    format!(
                                        "sources[{s_idx}] must not set generator/generator_source when generated=false"
                                    ),
                                )
                                .with_boundary(&entry_id),
                            );
                        }
                        if validate_paths {
                            check_regular_source_file(
                                repo_root,
                                &src.path,
                                &format!("sources[{s_idx}].path"),
                                &entry_id,
                                &mut path_cache,
                                &mut violations,
                            );
                        }
                    }
                }
                if !src_order.is_sorted() {
                    violations.push(
                        PolicyViolation::new(
                            "unsorted_sources",
                            "sources must be deterministically sorted by path",
                        )
                        .with_boundary(&entry_id),
                    );
                }
            }

            // Validate target_patterns
            if entry.target_patterns.is_empty()
                || entry.target_patterns.iter().any(|p| p.trim().is_empty())
            {
                violations.push(
                    PolicyViolation::new(
                        "invalid_target_patterns",
                        "target_patterns must be a non-empty list of non-empty strings",
                    )
                    .with_boundary(&entry_id),
                );
            } else {
                let mut seen_pat: BTreeSet<&str> = BTreeSet::new();
                for pat in &entry.target_patterns {
                    if !seen_pat.insert(pat.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "duplicate_target_pattern",
                                format!("duplicate target_pattern: `{pat}`"),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    if let Some(re_pat) = pat.strip_prefix("re:") {
                        if existing_regexes.is_some_and(|m| m.contains_key(re_pat))
                            || compiled_regexes.contains_key(re_pat)
                        {
                            continue;
                        }
                        if let Some(err_msg) = failed_regexes.get(re_pat) {
                            violations.push(
                                PolicyViolation::new(
                                    "invalid_target_patterns",
                                    format!("invalid regex target_pattern `{pat}`: {err_msg}"),
                                )
                                .with_boundary(&entry_id),
                            );
                            continue;
                        }
                        #[cfg(test)]
                        record_regex_compile();
                        match Regex::new(re_pat) {
                            Ok(re) => {
                                compiled_regexes.insert(re_pat, re);
                            }
                            Err(err) => {
                                let err_msg = err.to_string();
                                failed_regexes.insert(re_pat, err_msg.clone());
                                violations.push(
                                    PolicyViolation::new(
                                        "invalid_target_patterns",
                                        format!("invalid regex target_pattern `{pat}`: {err_msg}"),
                                    )
                                    .with_boundary(&entry_id),
                                );
                            }
                        }
                    }
                }
            }

            // Validate issues
            if is_seastar && entry.issues.is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "invalid_issues",
                        "issues must be a non-empty list of issue references",
                    )
                    .with_boundary(&entry_id),
                );
            } else if !entry.issues.is_empty() {
                let mut seen_issues: BTreeSet<&str> = BTreeSet::new();
                for issue in &entry.issues {
                    if is_seastar && !issue_ref_re().is_match(issue) {
                        violations.push(
                            PolicyViolation::new(
                                "invalid_issues",
                                format!(
                                    "issue reference `{issue}` must match 'dkropachev/cpp-contracts#<N>'"
                                ),
                            )
                            .with_boundary(&entry_id),
                        );
                    } else if issue.trim().is_empty() {
                        violations.push(
                            PolicyViolation::new(
                                "invalid_issues",
                                "issue reference must not be empty",
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    if !seen_issues.insert(issue.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "duplicate_issue_ref",
                                format!("duplicate issue reference: `{issue}`"),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    covered_issues.insert(issue.clone());
                }
            }

            // Validate required_assumptions
            if entry.required_assumptions.is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "empty_required_assumptions",
                        "required_assumptions must be a non-empty list",
                    )
                    .with_boundary(&entry_id),
                );
            } else {
                let mut seen_aid: BTreeSet<&str> = BTreeSet::new();
                for (a_idx, a) in entry.required_assumptions.iter().enumerate() {
                    if a.id.trim().is_empty() || !assumption_id_re().is_match(&a.id) {
                        violations.push(
                            PolicyViolation::new(
                                "invalid_assumption_id",
                                format!("invalid required_assumption id: {:?}", a.id),
                            )
                            .with_boundary(&entry_id),
                        );
                    } else if !seen_aid.insert(a.id.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "duplicate_assumption_id",
                                format!("duplicate required_assumption id: `{}`", a.id),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    if !ASSUMPTION_CATEGORIES.contains(&a.category.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "invalid_assumption_category",
                                format!("invalid assumption category: {:?}", a.category),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    if a.description.trim().is_empty() {
                        violations.push(
                            PolicyViolation::new(
                                "empty_assumption_description",
                                format!("required_assumptions[{a_idx}].description must be non-empty"),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    if a.discharge_path.trim().is_empty() {
                        violations.push(
                            PolicyViolation::new(
                                "empty_assumption_discharge_path",
                                format!("required_assumptions[{a_idx}].discharge_path must be non-empty"),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                }
            }

            // Validate allowed_verdicts & forbidden_verdicts
            let mut allowed_set: BTreeSet<&str> = BTreeSet::new();
            if entry.allowed_verdicts.is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "invalid_allowed_verdicts",
                        "allowed_verdicts must be a non-empty list of unique strings",
                    )
                    .with_boundary(&entry_id),
                );
            } else {
                for v in &entry.allowed_verdicts {
                    if !allowed_set.insert(v.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "invalid_allowed_verdicts",
                                format!("duplicate verdict `{v}` in allowed_verdicts"),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    if ANNOTATION_READINESS_STATUSES.contains(&v.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "annotation_status_in_allowed_verdicts",
                                format!("annotation readiness status `{v}` is not a proof verdict"),
                            )
                            .with_boundary(&entry_id),
                        );
                    } else if v == "proved" {
                        violations.push(
                            PolicyViolation::new(
                                "proved_in_allowed_verdicts",
                                "unconditional 'proved' is strictly forbidden in allowed_verdicts",
                            )
                            .with_boundary(&entry_id),
                        );
                    } else if !ALLOWED_BOUNDARY_VERDICTS.contains(&v.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "disallowed_boundary_verdict",
                                format!("verdict `{v}` is not permitted in boundary allowed_verdicts"),
                            )
                            .with_boundary(&entry_id),
                        );
                    } else if v == "unexamined"
                        && entry.boundary_kind != "unexamined-configuration-dimension"
                    {
                        violations.push(
                            PolicyViolation::new(
                                "unexamined_on_non_dimension_boundary",
                                "'unexamined' is only allowed for unexamined-configuration-dimension entries",
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                }
            }

            let mut forbidden_set: BTreeSet<&str> = BTreeSet::new();
            if entry.forbidden_verdicts.is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "invalid_forbidden_verdicts",
                        "forbidden_verdicts must be a non-empty list of unique strings",
                    )
                    .with_boundary(&entry_id),
                );
            } else {
                for v in &entry.forbidden_verdicts {
                    if !forbidden_set.insert(v.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "invalid_forbidden_verdicts",
                                format!("duplicate verdict `{v}` in forbidden_verdicts"),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                    if !ALL_VERDICTS.contains(&v.as_str()) {
                        violations.push(
                            PolicyViolation::new(
                                "unknown_forbidden_verdict",
                                format!("unknown verdict in forbidden_verdicts: `{v}`"),
                            )
                            .with_boundary(&entry_id),
                        );
                    }
                }
                if !forbidden_set.contains("proved") {
                    violations.push(
                        PolicyViolation::new(
                            "proved_not_forbidden",
                            "every boundary entry must explicitly include 'proved' in forbidden_verdicts",
                        )
                        .with_boundary(&entry_id),
                    );
                }
                if !allowed_set.is_disjoint(&forbidden_set) {
                    violations.push(
                        PolicyViolation::new(
                            "overlapping_verdict_sets",
                            "allowed_verdicts and forbidden_verdicts must be disjoint",
                        )
                        .with_boundary(&entry_id),
                    );
                }
            }

            // Validate progress_policy
            if entry.progress_policy.discharged_by_safety {
                violations.push(
                    PolicyViolation::new(
                        "progress_discharged_by_safety_in_registry",
                        "progress_policy.discharged_by_safety must strictly be false",
                    )
                    .with_boundary(&entry_id),
                );
            }
            if entry.progress_policy.note.trim().is_empty() {
                violations.push(
                    PolicyViolation::new(
                        "invalid_progress_policy",
                        "progress_policy.note must be a non-empty string",
                    )
                    .with_boundary(&entry_id),
                );
            }

            if entry.id == "compiler/ordinary-clang-seastar-executable" {
                ordinary_clang_entry = Some(entry);
            }
        }

        if !entry_ids_in_order.is_sorted() {
            violations.push(PolicyViolation::new(
                "unsorted_entries",
                "entries must be deterministically sorted by id",
            ));
        }
    }

    if is_seastar {
        let missing_cats: Vec<&str> = SEASTAR_CANONICAL_CATEGORIES
            .iter()
            .copied()
            .filter(|c| !covered_categories.contains(c))
            .collect();
        if !missing_cats.is_empty() {
            violations.push(PolicyViolation::new(
                "uncovered_categories",
                format!("registry is missing entries for required categories: {missing_cats:?}"),
            ));
        }

        let missing_issues: Vec<&str> = REQUIRED_SEASTAR_ISSUES
            .iter()
            .copied()
            .filter(|i| !covered_issues.contains(*i))
            .collect();
        if !missing_issues.is_empty() {
            violations.push(PolicyViolation::new(
                "uncovered_required_issues",
                format!(
                    "registry is missing required upstream issue references: {missing_issues:?}"
                ),
            ));
        }

        match ordinary_clang_entry {
            None => {
                violations.push(PolicyViolation::new(
                    "missing_ordinary_clang_boundary",
                    "registry must include 'compiler/ordinary-clang-seastar-executable'",
                ));
            }
            Some(entry) => {
                if entry.allowed_verdicts != ["unsupported"]
                    || !entry.forbidden_verdicts.iter().any(|v| v == "proved")
                    || !entry.forbidden_verdicts.iter().any(|v| v == "conditional")
                    || !entry
                        .target_patterns
                        .iter()
                        .any(|p| p == "ordinary_clang_seastar_executable")
                    || !entry.is_unverified_tcb()
                {
                    violations.push(
                        PolicyViolation::new(
                            "weakened_ordinary_clang_boundary",
                            "ordinary_clang_seastar_executable must remain strictly 'unsupported' and 'unverified-tcb' (forbidding both 'proved' and 'conditional')",
                        )
                        .with_boundary("compiler/ordinary-clang-seastar-executable"),
                    );
                }
            }
        }
    }

    if !registry.external_attestations.is_empty() {
        let mut seen_att_ids = BTreeSet::new();
        for att in &registry.external_attestations {
            if !seen_att_ids.insert(att.id.as_str()) {
                violations.push(
                    PolicyViolation::new(
                        "duplicate_external_attestation_id",
                        format!("duplicate external attestation id `{}` in boundary registry", att.id),
                    )
                    .with_boundary(att.id.clone()),
                );
            }
            if let Err(err) = validate_external_attestation(att) {
                violations.extend(err.violations().iter().cloned());
            }
        }
    }

    if !violations.is_empty() {
        return Err(BoundaryError::policy_failed(violations));
    }

    Ok((
        ValidationSummary {
            status: "passed".to_string(),
            schema_version: registry.schema_version,
            kind: registry.kind.clone(),
            registry_sha256: registry_digest(registry)?,
            category_count: registry.categories.len(),
            entry_count: registry.entries.len(),
            unverified_tcb_count: registry.unverified_tcb_count(),
            specification_premise_count: registry.specification_premise_count(),
            covered_issues: covered_issues.into_iter().collect(),
        },
        compiled_regexes,
    ))
}

fn check_bounded_set(
    actual: &[String],
    required_subset: &[&str],
    allowed_superset: &[&str],
    label: &str,
    violations: &mut Vec<PolicyViolation>,
) {
    let actual_set: BTreeSet<&str> = actual.iter().map(String::as_str).collect();
    let req_set: BTreeSet<&str> = required_subset.iter().copied().collect();
    let allow_set: BTreeSet<&str> = allowed_superset.iter().copied().collect();
    if actual.len() != actual_set.len()
        || !req_set.is_subset(&actual_set)
        || !actual_set.is_subset(&allow_set)
    {
        violations.push(PolicyViolation::new(
            "invalid_verdict_vocabulary",
            format!(
                "{label} must contain unique entries with required {req_set:?} and subset of {allow_set:?}"
            ),
        ));
    }
}

fn check_exact_set(
    actual: &[String],
    expected: &[&str],
    label: &str,
    violations: &mut Vec<PolicyViolation>,
) {
    let actual_set: BTreeSet<&str> = actual.iter().map(String::as_str).collect();
    let expected_set: BTreeSet<&str> = expected.iter().copied().collect();
    if actual.len() != actual_set.len() || actual_set != expected_set {
        violations.push(PolicyViolation::new(
            "invalid_verdict_vocabulary",
            format!("{label} must contain exact unique entries {expected_set:?}"),
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{build_compliant_template, evaluate_report, parse_registry_toml, BoundaryMatcher};

    #[test]
    fn deduplicates_filesystem_checks_on_shared_source_and_generator_paths() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(root.join("scripts")).unwrap();
        std::fs::write(root.join("src/shared.cc"), "// shared\n").unwrap();
        std::fs::write(root.join("scripts/gen.py"), "# gen\n").unwrap();

        let mut registry =
            parse_registry_toml(include_str!("../tests/fixtures/native-boundaries.toml")).unwrap();
        let mut e1 = registry.entries[0].clone();
        e1.id = "ffi/shared-a".into();
        e1.sources = vec![
            crate::SourceDescriptor {
                path: "gen/out_a.cc".into(),
                generated: true,
                generator: Some("gen.py".into()),
                generator_source: Some("scripts/gen.py".into()),
                scope: "symbol-scoped".into(),
            },
            crate::SourceDescriptor {
                path: "src/shared.cc".into(),
                generated: false,
                generator: None,
                generator_source: None,
                scope: "symbol-scoped".into(),
            },
        ];
        let mut e2 = e1.clone();
        e2.id = "ffi/shared-b".into();
        e2.sources[0].path = "gen/out_b.cc".into();
        let mut e3 = e1.clone();
        e3.id = "ffi/shared-c".into();
        e3.sources[0].path = "gen/out_c.cc".into();
        registry.entries = vec![e1, e2, e3];

        reset_test_counters();
        validate_registry(&registry, root, true).unwrap();
        // 3 entries share `src/shared.cc` and `scripts/gen.py` -> only 2 unique FS checks!
        assert_eq!(test_fs_check_count(), 2);

        // Removing the shared source fails closed and still reports a violation for EVERY entry.
        std::fs::remove_file(root.join("src/shared.cc")).unwrap();
        reset_test_counters();
        let err = validate_registry(&registry, root, true).unwrap_err();
        assert_eq!(test_fs_check_count(), 2);
        let missing: Vec<_> = err
            .violations()
            .iter()
            .filter(|v| v.code == "missing_source_path")
            .collect();
        assert_eq!(missing.len(), 3);
    }

    #[test]
    fn retains_compiled_target_regexes_across_validation_and_audit() {
        let mut registry =
            parse_registry_toml(include_str!("../tests/fixtures/native-boundaries.toml")).unwrap();
        let mut e1 = registry.entries[0].clone();
        e1.id = "ffi/regex-a".into();
        e1.target_patterns = vec!["re:^demo::alpha::.*$".into(), "re:^demo::shared::.*$".into()];
        let mut e2 = e1.clone();
        e2.id = "ffi/regex-b".into();
        e2.target_patterns = vec!["re:^demo::beta::.*$".into(), "re:^demo::shared::.*$".into()];
        registry.entries = vec![e1, e2];

        let mut report = build_compliant_template(&registry, false);
        report["targets"] = serde_json::json!([
            {"name": "demo::alpha::fn1", "verdict": "proved"},
            {"name": "demo::beta::fn2", "verdict": "unsupported"},
            {"name": "demo::shared::fn3", "verdict": "proved"}
        ]);

        // Single evaluate_report compiles each unique regex ONCE across validation + matching.
        reset_test_counters();
        let eval = evaluate_report(&registry, &report, Path::new("."), false).unwrap();
        assert_eq!(test_regex_compile_count(), 3);
        assert_eq!(
            eval.violations
                .iter()
                .filter(|v| v.code == "forbidden_verdict")
                .count(),
            3
        );

        // Prepared BoundaryMatcher compiles once at construction, then ZERO times during evaluate_report.
        reset_test_counters();
        let matcher = BoundaryMatcher::new(&registry);
        assert_eq!(test_regex_compile_count(), 3);
        let eval2 = matcher
            .evaluate_report(&report, Path::new("."), false)
            .unwrap();
        assert_eq!(test_regex_compile_count(), 3);
        assert_eq!(eval.violations, eval2.violations);

        // Invalid regex still fails closed even through a prepared BoundaryMatcher.
        let mut bad_registry = registry.clone();
        bad_registry.entries[0]
            .target_patterns
            .push("re:[unclosed".into());
        let bad_matcher = BoundaryMatcher::new(&bad_registry);
        let err = bad_matcher
            .evaluate_report(&report, Path::new("."), false)
            .unwrap_err();
        assert!(err
            .violations()
            .iter()
            .any(|v| v.code == "invalid_target_patterns"));
    }
}
