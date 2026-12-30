//! Generic multi-profile C++ coverage & unlisted-header policy orchestration.
//!
//! Driven by `<repo>/contracts.toml` and `<repo>/contracts/cpp-project.toml`
//! on top of `contracts_frontend_cpp::coverage_policy::{check_unlisted_headers,
//! combine_configuration_matrix, check_coverage_against_baseline}`.

use contracts_frontend_cpp::compile_commands::ScopeFilter;
use contracts_frontend_cpp::coverage_policy::{
    check_coverage_against_baseline, check_unlisted_headers, combine_configuration_matrix,
    AnnotationBaseline, ConfigurationMatrixReport, CoverageCheckReport, CoverageSnapshot,
    UnlistedHeaderReport,
};
use contracts_frontend_cpp::libclang::ProfileInventory;
use contracts_schema::{
    canonical_json_sha256, load_config, read_regular_to_string, reject_symlink_ancestors,
    sha256_file, strict_contained_path, AnnotationStatus, ProofStatus,
};
use contracts_sidecar::parse_sidecar_str;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::error::CppError;
use crate::project::CppProjectConfig;

/// Verification status of one known unlisted header and its adjacent sidecar.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnlistedHeaderSidecarStatus {
    pub header: String,
    pub header_sha256: String,
    pub sidecar: String,
    pub ready_targets: usize,
    pub pending_targets: usize,
    pub proof_status: ProofStatus,
}

/// Complete multi-profile & unlisted-header policy audit report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CppCoveragePolicyReport {
    pub schema_version: u32,
    pub kind: String,
    pub passed: bool,
    pub proof_status: ProofStatus,
    pub declared_profiles: Vec<String>,
    pub missing_profiles: Vec<String>,
    pub known_unlisted_headers: Vec<UnlistedHeaderSidecarStatus>,
    pub header_policy: UnlistedHeaderReport,
    pub diagnostics: Vec<String>,
    pub fingerprint: String,
}

/// Construct the repository's first-party `ScopeFilter` from `contracts.toml`
/// and `contracts/cpp-project.toml`.
pub fn cpp_scope_filter(repo_root: &Path) -> Result<ScopeFilter, CppError> {
    cpp_scope_filter_with_overlay(repo_root, None)
}

/// Like [`cpp_scope_filter`], loading `contracts.toml` and `cpp-project.toml`
/// from `contracts_dir` when set while anchoring the `ScopeFilter` at `repo_root`.
pub fn cpp_scope_filter_with_overlay(
    repo_root: &Path,
    contracts_dir: Option<&Path>,
) -> Result<ScopeFilter, CppError> {
    let contracts_root = contracts_dir.unwrap_or(repo_root);
    let cfg = load_config(&strict_contained_path(contracts_root, "contracts.toml")?)?;
    let project = CppProjectConfig::load(contracts_root)?;
    let excludes = if !project.coverage.scope_exclude_prefixes.is_empty() {
        project.coverage.scope_exclude_prefixes
    } else {
        let mut ex = cfg.project.exclude_prefixes;
        if !ex.iter().any(|p| p == "contracts") {
            ex.push("contracts".to_string());
        }
        ex
    };
    Ok(ScopeFilter::new(repo_root, cfg.project.source_roots, excludes)?)
}

/// Return the canonical set of known unlisted headers declared in `contracts/cpp-project.toml`.
pub fn cpp_known_unlisted_header_set(repo_root: &Path) -> Result<BTreeSet<String>, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    Ok(project.coverage.unlisted_headers.into_iter().collect())
}

/// Audit the repository's profile declarations in `contracts.toml`, verify all
/// declared known unlisted headers exist as regular non-symlink files with ready
/// adjacent sidecars, and run `contracts_frontend_cpp::coverage_policy::check_unlisted_headers`.
pub fn audit_cpp_coverage_policy(
    repo_root: &Path,
    cmake_listed_headers: Option<&BTreeSet<String>>,
) -> Result<CppCoveragePolicyReport, CppError> {
    audit_cpp_coverage_policy_with_overlay(repo_root, None, cmake_listed_headers)
}

/// Like [`audit_cpp_coverage_policy`], reading `contracts.toml`, `cpp-project.toml`,
/// and unlisted-header sidecars from an optional external `--contracts-dir` overlay.
pub fn audit_cpp_coverage_policy_with_overlay(
    repo_root: &Path,
    contracts_dir: Option<&Path>,
    cmake_listed_headers: Option<&BTreeSet<String>>,
) -> Result<CppCoveragePolicyReport, CppError> {
    reject_symlink_ancestors(repo_root, None)?;
    let contracts_root = contracts_dir.unwrap_or(repo_root);
    if contracts_root != repo_root {
        reject_symlink_ancestors(contracts_root, None)?;
    }

    let cfg = load_config(&strict_contained_path(contracts_root, "contracts.toml")?)?;
    let project = CppProjectConfig::load(contracts_root)?;
    let expected_profiles = project.declared_profiles(&cfg);
    let mut diagnostics = Vec::new();

    let mut missing_profiles = Vec::new();
    for expected in &expected_profiles {
        if !cfg.profiles.contains_key(expected) {
            missing_profiles.push(expected.clone());
            diagnostics.push(format!(
                "contracts.toml missing required declared profile `{expected}`"
            ));
        }
    }

    let mut known_unlisted_headers = Vec::with_capacity(project.coverage.unlisted_headers.len());
    for header_rel in &project.coverage.unlisted_headers {
        let header_path = strict_contained_path(repo_root, header_rel)?;
        let header_sha256 = sha256_file(&header_path)?;
        let sidecar_rel = format!("{header_rel}.contracts.hpp");
        let sidecar_path = strict_contained_path(contracts_root, &sidecar_rel)?;
        let sidecar_text = read_regular_to_string(&sidecar_path)?;
        let parsed = parse_sidecar_str(&sidecar_rel, &sidecar_text, Some(header_rel))?;
        let ready_targets = parsed
            .target_blocks
            .iter()
            .filter(|t| t.status == AnnotationStatus::Ready)
            .count();
        let pending_targets = parsed.target_blocks.len() - ready_targets;
        if ready_targets == 0 {
            diagnostics.push(format!(
                "unlisted header sidecar `{sidecar_rel}` has 0 ready targets"
            ));
        }
        if pending_targets > 0 {
            diagnostics.push(format!(
                "unlisted header sidecar `{sidecar_rel}` has {pending_targets} pending targets"
            ));
        }
        known_unlisted_headers.push(UnlistedHeaderSidecarStatus {
            header: header_rel.clone(),
            header_sha256,
            sidecar: sidecar_rel,
            ready_targets,
            pending_targets,
            proof_status: ProofStatus::Unproved,
        });
    }

    let known_set: BTreeSet<String> = project
        .coverage
        .unlisted_headers
        .iter()
        .cloned()
        .collect();
    let scope = cpp_scope_filter_with_overlay(repo_root, contracts_dir)?;
    let header_policy = match cmake_listed_headers {
        Some(listed) => {
            let mut declared: BTreeSet<String> = listed.clone();
            declared.extend(known_set);
            let mut raw_report = check_unlisted_headers(&scope, &declared)?;
            raw_report
                .discovered_headers
                .retain(|h| !h.ends_with(".contracts.hpp"));
            raw_report
                .unlisted_headers
                .retain(|h| !h.ends_with(".contracts.hpp"));
            raw_report.passed = raw_report.unlisted_headers.is_empty()
                && raw_report.missing_listed_headers.is_empty();
            if !raw_report.unlisted_headers.is_empty() {
                diagnostics.push(format!(
                    "discovered {} unlisted in-scope header(s) outside CMake + known unlisted headers",
                    raw_report.unlisted_headers.len()
                ));
            }
            if !raw_report.missing_listed_headers.is_empty() {
                diagnostics.push(format!(
                    "{} declared header(s) missing on disk",
                    raw_report.missing_listed_headers.len()
                ));
            }
            raw_report
        }
        None => {
            let probe = check_unlisted_headers(&scope, &known_set)?;
            let discovered: BTreeSet<String> = probe
                .discovered_headers
                .into_iter()
                .filter(|h| !h.ends_with(".contracts.hpp"))
                .collect();
            let missing_listed_headers: Vec<String> = project
                .coverage
                .unlisted_headers
                .iter()
                .filter(|h| !discovered.contains(*h))
                .cloned()
                .collect();
            if !missing_listed_headers.is_empty() {
                diagnostics.push(format!(
                    "missing known unlisted header(s): {}",
                    missing_listed_headers.join(", ")
                ));
            }
            let discovered_headers: Vec<String> = discovered.into_iter().collect();
            let passed = missing_listed_headers.is_empty();
            let report_fingerprint = canonical_json_sha256(&(
                passed,
                &discovered_headers,
                &Vec::<String>::new(),
                &missing_listed_headers,
            ))?;
            UnlistedHeaderReport {
                passed,
                discovered_headers,
                unlisted_headers: Vec::new(),
                missing_listed_headers,
                report_fingerprint,
            }
        }
    };

    let passed = diagnostics.is_empty() && header_policy.passed;
    let mut report = CppCoveragePolicyReport {
        schema_version: 1,
        kind: "cpp-coverage-policy".to_string(),
        passed,
        proof_status: ProofStatus::Unproved,
        declared_profiles: cfg.profiles.keys().cloned().collect(),
        missing_profiles,
        known_unlisted_headers,
        header_policy,
        diagnostics,
        fingerprint: String::new(),
    };
    report.fingerprint = canonical_json_sha256(&report)?;
    Ok(report)
}

/// Join per-profile configuration inventories into a multi-profile matrix
/// without collapsing disjoint canonical identities.
pub fn combine_cpp_profile_matrix(
    declared_profiles: &[String],
    reports: &BTreeMap<String, Vec<ProfileInventory>>,
) -> Result<ConfigurationMatrixReport, CppError> {
    Ok(combine_configuration_matrix(declared_profiles, reports)?)
}

/// Compare a current multi-profile `CoverageSnapshot` against an immutable
/// `AnnotationBaseline`, enforcing all declared profiles are present and
/// `proof_status == Unproved`.
pub fn check_cpp_coverage_against_baseline(
    declared_profiles: &[String],
    current: &CoverageSnapshot,
    baseline: &AnnotationBaseline,
) -> Result<CoverageCheckReport, CppError> {
    for expected in declared_profiles {
        if !current.declared_profiles.iter().any(|p| p == expected) {
            return Err(CppError::Coverage(format!(
                "current coverage snapshot omits declared profile `{expected}`"
            )));
        }
    }
    let report = check_coverage_against_baseline(current, baseline)?;
    if report.proof_status != ProofStatus::Unproved {
        return Err(CppError::Coverage(
            "coverage baseline report cannot assert a proved status".to_string(),
        ));
    }
    Ok(report)
}
