//! Generic declarative core-suite & subsystem boundary/sidecar alignment runner.
//!
//! Driven by `[[core_areas]]` and `[suite]` in `<repo>/contracts/cpp-project.toml`.
//! Enforces fail-closed sidecar binding, non-promotion of annotation readiness
//! to proof verdicts, `progress.discharged_by_safety == false`, and 6-axis
//! provenance invalidation (`source`, `contracts`, `dependencies`, `model`,
//! `profile`, `toolchain`).

use contracts_boundaries::load_registry;
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, load_config, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, sha256_file, strict_contained_path, AnnotationStatus,
    ProgressRecord, ProofStatus,
};
use contracts_sidecar::parse_sidecar_str;
use contracts_verify::cpp_engines::asynchronous::{
    assess_async_entry, inspect_async_sidecar, AsyncEntryAssessment, AsyncTraceSupplement,
    DependencyPropagationReport, ShardModel,
};
use contracts_verify::engine::{AnTTExecutor, VerificationEngine};
use contracts_verify::model::{AsyncProgressSpec, VerificationTarget};
use contracts_verify::suite::{
    compute_invalidated_cases, Case, CaseExpectedOutcome, CaseProvenance, InvalidationAxis,
    InvalidationDiff, Suite, SuiteLanguage, SuiteRunReport, SuiteRunner,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::error::CppError;
use crate::harnesses::read_core_fixture;
use crate::project::CppProjectConfig;

/// Digest summary of one verified core-suite sidecar.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoreSidecarRecord {
    pub file: String,
    pub linked_source: String,
    pub fixture: bool,
    pub sha256: String,
    pub proof_status: ProofStatus,
    pub target_count: usize,
    pub ready_count: usize,
    pub pending_count: usize,
}

/// Verified retained anchor entry inside a core-suite alignment report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoreAnchorRecord {
    pub name: String,
    pub canonical_id: String,
    pub file: String,
    pub line: u64,
}

/// Alignment summary for one declared core semantic area.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoreAreaAlignmentRecord {
    pub short_name: String,
    pub canonical_area: String,
    pub is_async_area: bool,
    pub headers: BTreeMap<String, String>,
    pub sidecars: Vec<CoreSidecarRecord>,
    pub retained_anchors: Vec<CoreAnchorRecord>,
    pub status: ProofStatus,
    pub mir_status: ProofStatus,
}

/// Sealed core-suite alignment report.
///
/// Strictly enforces:
/// - `status == ProofStatus::Unproved` (annotation readiness is never proof)
/// - `full_suite_acceptance == false`
/// - `progress.discharged_by_safety == false`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CppCoreSuiteAlignmentReport {
    pub schema_version: u32,
    pub kind: String,
    pub status: ProofStatus,
    pub full_suite_acceptance: bool,
    pub boundary_registry_sha256: String,
    pub boundary_entry_count: usize,
    pub required_areas: Vec<String>,
    pub async_areas: Vec<String>,
    pub invalidation_axes: Vec<InvalidationAxis>,
    pub areas: BTreeMap<String, CoreAreaAlignmentRecord>,
    pub progress: ProgressRecord,
    pub limits: Vec<String>,
    pub fingerprint: String,
}

/// Resolve a short alias or canonical area name against `project.core_areas`.
pub fn resolve_cpp_core_area(
    project: &CppProjectConfig,
    name: &str,
) -> Result<String, CppError> {
    for area in &project.core_areas {
        if area.short_name == name || area.canonical_area == name {
            return Ok(area.canonical_area.clone());
        }
    }
    Err(CppError::Suite(format!(
        "unknown C++ core semantic area `{name}`"
    )))
}

/// Validate that `suite` covers every declared `required_area` with both
/// positive and negative regression fixtures.
pub fn validate_cpp_core_suite(suite: &Suite) -> Result<(), CppError> {
    suite.validate()?;
    let mut pos = BTreeSet::new();
    let mut neg = BTreeSet::new();
    for case in &suite.cases {
        for a in &case.areas {
            if case.expected_outcome == CaseExpectedOutcome::Violated {
                neg.insert(a.as_str());
            } else {
                pos.insert(a.as_str());
            }
        }
    }
    for area in &suite.required_areas {
        if !pos.contains(area.as_str()) {
            return Err(CppError::Suite(format!(
                "core suite missing positive case for `{area}`"
            )));
        }
        if !neg.contains(area.as_str()) {
            return Err(CppError::Suite(format!(
                "core suite missing negative fixture for `{area}`"
            )));
        }
    }
    Ok(())
}

/// Inspect and verify all declared core semantic areas against real headers,
/// adjacent sidecars, core-suite fixture sidecars, and `contracts/boundaries.toml`.
pub fn inspect_cpp_core_suite(
    repo_root: &Path,
) -> Result<CppCoreSuiteAlignmentReport, CppError> {
    reject_symlink_ancestors(repo_root, None)?;

    let cfg = load_config(&strict_contained_path(repo_root, "contracts.toml")?)?;
    let project = CppProjectConfig::load(repo_root)?;
    let boundary_path = strict_contained_path(repo_root, &cfg.boundaries.registry)?;
    let boundary_registry_sha256 = sha256_file(&boundary_path)?;
    let (registry, _) = load_registry(&boundary_path, repo_root, false)?;

    let mut areas = BTreeMap::new();
    let mut required_areas = Vec::with_capacity(project.core_areas.len());
    let mut async_areas = Vec::new();

    for area in &project.core_areas {
        required_areas.push(area.canonical_area.clone());
        if area.is_async {
            async_areas.push(area.canonical_area.clone());
        }

        let mut headers = BTreeMap::new();
        for rel in &area.headers {
            let p = strict_contained_path(repo_root, rel)?;
            headers.insert(rel.clone(), sha256_file(&p)?);
        }

        let mut sidecars = Vec::with_capacity(area.sidecars.len());
        let mut bound_by_id: BTreeMap<String, (String, u64)> = BTreeMap::new();

        for sc in &area.sidecars {
            let (text, sha, fixture) = if let Some(ref fixture_name) = sc.fixture_sidecar {
                let (content, digest) = read_core_fixture(repo_root, fixture_name)?;
                (content, digest, true)
            } else {
                let sc_path = strict_contained_path(repo_root, &sc.sidecar_relpath)?;
                let _src_path = strict_contained_path(repo_root, &sc.source_relpath)?;
                let async_binding = inspect_async_sidecar(&sc_path)?;
                if async_binding.proof_status != ProofStatus::Unproved {
                    return Err(CppError::Suite(format!(
                        "sidecar `{}` cannot assert proved status",
                        sc.sidecar_relpath
                    )));
                }
                let raw = read_regular_to_string(&sc_path)?;
                (raw, async_binding.sidecar_sha256, false)
            };

            let parsed =
                parse_sidecar_str(&sc.sidecar_relpath, &text, Some(&sc.source_relpath))?;
            let ready_count = parsed
                .target_blocks
                .iter()
                .filter(|t| t.status == AnnotationStatus::Ready)
                .count();
            let pending_count = parsed.target_blocks.len() - ready_count;
            if ready_count < sc.min_ready_count {
                return Err(CppError::Suite(format!(
                    "sidecar `{}` lost ready contracts: observed {ready_count} < {}",
                    sc.sidecar_relpath, sc.min_ready_count
                )));
            }
            for target in &parsed.target_blocks {
                bound_by_id.insert(
                    target.bind.id.clone(),
                    (target.bind.owner.file.clone(), target.bind.owner.line as u64),
                );
            }
            sidecars.push(CoreSidecarRecord {
                file: sc.sidecar_relpath.clone(),
                linked_source: sc.source_relpath.clone(),
                fixture,
                sha256: sha,
                proof_status: ProofStatus::Unproved,
                target_count: parsed.target_blocks.len(),
                ready_count,
                pending_count,
            });
        }

        let mut retained_anchors = Vec::with_capacity(area.retained_anchors.len());
        for anchor in &area.retained_anchors {
            if !anchor
                .canonical_id
                .strip_prefix("clang:")
                .is_some_and(is_valid_sha256_hex)
            {
                return Err(CppError::Suite(format!(
                    "non-canonical anchor ID `{}` for `{}`",
                    anchor.canonical_id, anchor.name
                )));
            }
            let (obs_file, obs_line) = bound_by_id.get(&anchor.canonical_id).ok_or_else(|| {
                CppError::Suite(format!(
                    "area `{}` sidecars missing retained canonical anchor `{}` ({})",
                    area.canonical_area, anchor.name, anchor.canonical_id
                ))
            })?;
            if obs_file != &anchor.file || *obs_line != anchor.line {
                return Err(CppError::Suite(format!(
                    "retained anchor `{}` drifted: expected {}:{}, observed {obs_file}:{obs_line}",
                    anchor.name, anchor.file, anchor.line
                )));
            }
            retained_anchors.push(CoreAnchorRecord {
                name: anchor.name.clone(),
                canonical_id: anchor.canonical_id.clone(),
                file: anchor.file.clone(),
                line: anchor.line,
            });
        }

        areas.insert(
            area.canonical_area.clone(),
            CoreAreaAlignmentRecord {
                short_name: area.short_name.clone(),
                canonical_area: area.canonical_area.clone(),
                is_async_area: area.is_async,
                headers,
                sidecars,
                retained_anchors,
                status: ProofStatus::Unproved,
                mir_status: ProofStatus::Unproved,
            },
        );
    }

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "progress obligations require explicit scheduling/fairness premises and separate proofs"
                .to_string(),
        ],
    };
    progress.validate()?;

    let mut report = CppCoreSuiteAlignmentReport {
        schema_version: 1,
        kind: "cpp-core-suite-alignment".to_string(),
        status: ProofStatus::Unproved,
        full_suite_acceptance: false,
        boundary_registry_sha256,
        boundary_entry_count: registry.entries.len(),
        required_areas,
        async_areas,
        invalidation_axes: InvalidationAxis::ALL.to_vec(),
        areas,
        progress,
        limits: vec![
            "anchor and sidecar alignment verifies source/contract bindings across all declared core areas; it proves neither source nor MIR".to_string(),
            "annotation readiness (status=ready) is never promoted to proof verdicts".to_string(),
            "progress stays strictly separate from safety (discharged_by_safety=false)".to_string(),
        ],
        fingerprint: String::new(),
    };
    report.fingerprint = canonical_json_sha256(&report)?;
    Ok(report)
}

/// Build a canonical declarative `contracts_verify::suite::Suite` covering all
/// `project.core_areas` with both positive (conditional) and negative (violated)
/// regression cases.
pub fn build_cpp_core_suite_spec(
    repo_root: &Path,
    profile_id: &str,
) -> Result<Suite, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let mut cases = Vec::with_capacity(project.core_areas.len() * 2);

    for area in &project.core_areas {
        let primary_anchor = area.retained_anchors.first().ok_or_else(|| {
            CppError::Suite(format!(
                "area `{}` has no retained anchor",
                area.canonical_area
            ))
        })?;
        cases.push(Case {
            name: format!("{}-positive", area.short_name),
            target_id: primary_anchor.canonical_id.clone(),
            profile_id: profile_id.to_string(),
            areas: vec![area.canonical_area.clone()],
            expected_outcome: CaseExpectedOutcome::Conditional,
            external_assumptions: vec![format!("project-boundary:{}", area.canonical_area)],
            expected_failed_obligation: None,
        });

        let neg_id = format!(
            "clang:{}",
            sha256_bytes(
                format!("cpp-negative:{}:{profile_id}", area.canonical_area).as_bytes()
            )
        );
        cases.push(Case {
            name: format!("{}-negative", area.short_name),
            target_id: neg_id,
            profile_id: profile_id.to_string(),
            areas: vec![area.canonical_area.clone()],
            expected_outcome: CaseExpectedOutcome::Violated,
            external_assumptions: Vec::new(),
            expected_failed_obligation: Some(format!("{}:invariant", area.canonical_area)),
        });
    }

    let progress_premises = if project.suite.progress_premises.is_empty() {
        vec!["explicit-fair-scheduling-premise".to_string()]
    } else {
        project.suite.progress_premises.clone()
    };

    let suite = Suite {
        name: project.suite.name.clone(),
        language: SuiteLanguage::Cpp,
        required_areas: project
            .core_areas
            .iter()
            .map(|a| a.canonical_area.clone())
            .collect(),
        cases,
        progress_premises,
        scheduling_premises: Vec::new(),
        require_negative_per_area: true,
    };
    validate_cpp_core_suite(&suite)?;
    Ok(suite)
}

/// Run a declarative C++ core suite via `contracts_verify::suite::SuiteRunner`,
/// enforcing all required areas, negative regressions, and strict safety/progress separation.
pub fn run_cpp_core_suite<E: AnTTExecutor>(
    suite: &Suite,
    engine: &VerificationEngine<E>,
    targets: &BTreeMap<(String, String), VerificationTarget>,
    provenances: &BTreeMap<(String, String), CaseProvenance>,
) -> Result<SuiteRunReport, CppError> {
    validate_cpp_core_suite(suite)?;
    let report = SuiteRunner::run(suite, engine, targets, provenances)?;
    if report.progress.discharged_by_safety || report.progress.outcome != ProofStatus::Unproved {
        return Err(CppError::Suite(
            "suite report violated progress.discharged_by_safety == false".to_string(),
        ));
    }
    Ok(report)
}

/// Check 6-axis provenance invalidation (`source`, `contracts`, `dependencies`,
/// `model`, `profile`, `toolchain`) between two `SuiteRunReport`s, refusing stale reuse.
pub fn check_cpp_suite_reusability(
    previous: &SuiteRunReport,
    current: &SuiteRunReport,
) -> Result<InvalidationDiff, CppError> {
    for (label, report) in [("previous", previous), ("current", current)] {
        if report.progress.discharged_by_safety {
            return Err(CppError::Suite(format!(
                "{label} suite report must keep progress.discharged_by_safety == false"
            )));
        }
    }
    let diff = compute_invalidated_cases(previous, current)?;
    let valid_axes: BTreeSet<InvalidationAxis> = InvalidationAxis::ALL.iter().copied().collect();
    for axis in &diff.invalidated_axes {
        if !valid_axes.contains(axis) {
            return Err(CppError::Suite(format!(
                "unexpected invalidation axis `{}`",
                axis.as_str()
            )));
        }
    }
    Ok(diff)
}

/// Wrapper around `contracts_verify::cpp_engines::asynchronous::assess_async_entry`
/// enforcing strict safety/progress separation and non-promotion rules.
#[allow(clippy::too_many_arguments)]
pub fn assess_cpp_async_target(
    profile: &str,
    target_id: &str,
    candidate_safety_status: ProofStatus,
    shard_model: Option<&ShardModel>,
    dependency_propagation: DependencyPropagationReport,
    trace_supplement: Option<&AsyncTraceSupplement>,
    progress_spec: Option<&AsyncProgressSpec>,
    checked_progress_proof: bool,
) -> Result<AsyncEntryAssessment, CppError> {
    let assessment = assess_async_entry(
        profile,
        target_id,
        candidate_safety_status,
        shard_model,
        dependency_propagation,
        trace_supplement,
        progress_spec,
        checked_progress_proof,
    )?;
    if assessment.progress.discharged_by_safety {
        return Err(CppError::Suite(
            "async target assessment violated progress.discharged_by_safety == false".to_string(),
        ));
    }
    Ok(assessment)
}
