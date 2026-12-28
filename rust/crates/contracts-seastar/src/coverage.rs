//! Seastar 6-profile coverage & unlisted-header policy orchestration.
//!
//! Replaces Seastar's `contracts/coverage/header-checks.cmake` and deleted
//! `contracts/coverage/{configure,inventory}.py` scripts on top of
//! `contracts_frontend_cpp::coverage_policy::{check_unlisted_headers,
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

use crate::error::SeastarError;

/// All 6 declared Seastar Linux x86-64 verification profiles.
pub const SEASTAR_DECLARED_PROFILES: &[&str] = &[
    "c++23-dev",
    "c++23-debug",
    "c++23-release",
    "c++26-dev",
    "c++26-debug",
    "c++26-release",
];

/// Seastar's 5 known public library headers omitted from CMake `seastar` SOURCES
/// (formerly enforced by `contracts/coverage/header-checks.cmake`).
pub const SEASTAR_UNLISTED_HEADERS: &[&str] = &[
    "include/seastar/core/when_any.hh",
    "include/seastar/coroutine/maybe_yield.hh",
    "include/seastar/coroutine/parallel_for_each.hh",
    "include/seastar/coroutine/try_future.hh",
    "include/seastar/util/memory-data-sink.hh",
];

/// Verification status of one of Seastar's 5 known unlisted headers and its adjacent sidecar.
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

/// Complete Seastar 6-profile & unlisted-header policy audit report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SeastarCoveragePolicyReport {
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

/// Construct Seastar's first-party `ScopeFilter` (`include/`, `src/`, excluding
/// `include/seastar/testing`, `src/testing`, `build`, `third_party`, `contracts`).
pub fn seastar_scope_filter(seastar_root: &Path) -> Result<ScopeFilter, SeastarError> {
    Ok(ScopeFilter::new(
        seastar_root,
        vec!["include".to_string(), "src".to_string()],
        vec![
            "build".to_string(),
            "third_party".to_string(),
            "contracts".to_string(),
            "include/seastar/testing".to_string(),
            "src/testing".to_string(),
        ],
    )?)
}

/// Return the canonical set of Seastar's 5 known unlisted headers.
pub fn seastar_known_unlisted_header_set() -> BTreeSet<String> {
    SEASTAR_UNLISTED_HEADERS
        .iter()
        .map(|s| (*s).to_string())
        .collect()
}

/// Audit Seastar's 6-profile declaration in `contracts.toml`, verify all 5 known
/// unlisted headers exist as regular non-symlink files with ready adjacent sidecars,
/// and run `contracts_frontend_cpp::coverage_policy::check_unlisted_headers`.
///
/// When `cmake_listed_headers` is `Some(listed)`, every in-scope header on disk
/// must appear in `listed ∪ SEASTAR_UNLISTED_HEADERS` (catching newly added headers
/// omitted from CMake and not yet accounted for). When `None`, validates every
/// discovered in-scope header and verifies the 5 known unlisted headers are present
/// in the discovered set and backed by ready sidecars.
pub fn audit_seastar_coverage_policy(
    seastar_root: &Path,
    cmake_listed_headers: Option<&BTreeSet<String>>,
) -> Result<SeastarCoveragePolicyReport, SeastarError> {
    reject_symlink_ancestors(seastar_root, None)?;

    let cfg = load_config(&strict_contained_path(seastar_root, "contracts.toml")?)?;
    let mut diagnostics = Vec::new();

    let mut missing_profiles = Vec::new();
    for expected in SEASTAR_DECLARED_PROFILES {
        if !cfg.profiles.contains_key(*expected) {
            missing_profiles.push((*expected).to_string());
            diagnostics.push(format!(
                "contracts.toml missing required Seastar profile `{expected}`"
            ));
        }
    }

    let mut known_unlisted_headers = Vec::with_capacity(SEASTAR_UNLISTED_HEADERS.len());
    for header_rel in SEASTAR_UNLISTED_HEADERS {
        let header_path = strict_contained_path(seastar_root, header_rel)?;
        let header_sha256 = sha256_file(&header_path)?;
        let sidecar_rel = format!("{header_rel}.contracts.hpp");
        let sidecar_path = strict_contained_path(seastar_root, &sidecar_rel)?;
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
            header: (*header_rel).to_string(),
            header_sha256,
            sidecar: sidecar_rel,
            ready_targets,
            pending_targets,
            proof_status: ProofStatus::Unproved,
        });
    }

    let scope = seastar_scope_filter(seastar_root)?;
    let header_policy = match cmake_listed_headers {
        Some(listed) => {
            let mut declared: BTreeSet<String> = listed.clone();
            declared.extend(seastar_known_unlisted_header_set());
            let mut raw_report = check_unlisted_headers(&scope, &declared)?;
            // Exclude `.contracts.hpp` sidecars from C++ header accounting.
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
                    "discovered {} unlisted in-scope header(s) outside CMake + known 5 unlisted headers",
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
            // Discover all in-scope non-sidecar headers and verify the 5 known unlisted headers are covered.
            let probe = check_unlisted_headers(&scope, &seastar_known_unlisted_header_set())?;
            let discovered: BTreeSet<String> = probe
                .discovered_headers
                .into_iter()
                .filter(|h| !h.ends_with(".contracts.hpp"))
                .collect();
            let missing_listed_headers: Vec<String> = SEASTAR_UNLISTED_HEADERS
                .iter()
                .filter(|h| !discovered.contains(**h))
                .map(|h| (*h).to_string())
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
    let mut report = SeastarCoveragePolicyReport {
        schema_version: 1,
        kind: "seastar-coverage-policy".to_string(),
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

/// Join per-profile Seastar configuration inventories into a 6-profile matrix
/// without collapsing disjoint canonical identities.
pub fn combine_seastar_profile_matrix(
    reports: &BTreeMap<String, Vec<ProfileInventory>>,
) -> Result<ConfigurationMatrixReport, SeastarError> {
    let declared: Vec<String> = SEASTAR_DECLARED_PROFILES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    Ok(combine_configuration_matrix(&declared, reports)?)
}

/// Compare a current 6-profile Seastar `CoverageSnapshot` against an immutable
/// `AnnotationBaseline`, enforcing all 6 profiles are declared and `proof_status == Unproved`.
pub fn check_seastar_coverage_against_baseline(
    current: &CoverageSnapshot,
    baseline: &AnnotationBaseline,
) -> Result<CoverageCheckReport, SeastarError> {
    for expected in SEASTAR_DECLARED_PROFILES {
        if !current.declared_profiles.iter().any(|p| p == expected) {
            return Err(SeastarError::Coverage(format!(
                "current coverage snapshot omits declared Seastar profile `{expected}`"
            )));
        }
    }
    let report = check_coverage_against_baseline(current, baseline)?;
    if report.proof_status != ProofStatus::Unproved {
        return Err(SeastarError::Coverage(
            "coverage baseline report cannot assert a proved status".to_string(),
        ));
    }
    Ok(report)
}
