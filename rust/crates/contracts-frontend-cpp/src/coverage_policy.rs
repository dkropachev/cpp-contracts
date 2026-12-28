//! Immutable Git `trusted_baseline` coverage policy, fail-closed zero-regression
//! annotation coverage checks, multi-configuration matrix joining, and declarative
//! unlisted-header verification (replacing Seastar's `header-checks.cmake`).

use contracts_schema::{
    canonical_json_sha256, is_normalized_relpath, is_valid_sha256_hex, reject_symlink_ancestors,
    sha256_bytes, AnnotationStatus, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;

use crate::compile_commands::{ScopeFilter, CPP_HEADER_EXTENSIONS};
use crate::error::CppFrontendError;
use crate::libclang::{ProfileInventory, SourceLoc};

/// Baseline schema version.
pub const BASELINE_SCHEMA_VERSION: u32 = 1;

/// Baseline artifact kind.
pub const BASELINE_KIND: &str = "annotation-baseline";

/// Coverage check report artifact kind.
pub const COVERAGE_REPORT_KIND: &str = "annotation-coverage";

/// CI trusted baseline evidence kind.
pub const CI_BASELINE_KIND: &str = "ci-baseline";

/// Explicit epistemic limits always reported alongside coverage checks.
pub const COVERAGE_LIMITS: &[&str] = &[
    "passing policy is not whole-library annotation completeness",
    "ready annotations are not proofs",
    "unobserved files and unexamined configurations remain outside any completeness claim",
];

/// Validate a full 40-character lowercase hexadecimal Git commit SHA.
pub fn is_valid_git_sha(value: &str) -> bool {
    value.len() == 40
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Git repository endpoint in a fork synchronization record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GitRefRecord {
    pub sha: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repository: Option<String>,
}

/// Fork synchronization method descriptor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SynchronizationMethod {
    pub method: String,
}

/// Input fork synchronization record verified against Git history.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForkSynchronizationRecord {
    pub baseline: GitRefRecord,
    pub upstream: GitRefRecord,
    pub synchronization: SynchronizationMethod,
}

/// Verified fork synchronization provenance embedded inside an `AnnotationBaseline`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SynchronizationProvenance {
    pub repository: String,
    pub revision: String,
    pub record_fingerprint: String,
}

/// Scope boundary snapshot recorded in baselines and coverage reports.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageScope {
    pub include_prefixes: Vec<String>,
    #[serde(default)]
    pub exclude_prefixes: Vec<String>,
    pub whole_library_status: String,
}

/// Profile summary entry inside a baseline or coverage snapshot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageProfileSummary {
    pub id: String,
    pub status: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub input_fingerprint: Option<String>,
    pub function_count: usize,
    pub unobserved_source_files: Vec<String>,
}

/// Function entry captured inside an immutable `AnnotationBaseline`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineFunctionEntry {
    pub target_id: String,
    pub profile_id: String,
    pub name: String,
    pub source: SourceLoc,
    pub classification: String,
    pub annotation_status: AnnotationStatus,
    pub input_fingerprint: String,
    pub source_fingerprint: String,
    pub dependency_fingerprint: String,
}

/// Immutable version-controlled annotation baseline (`schema_version: 1`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnnotationBaseline {
    pub schema_version: u32,
    pub kind: String,
    pub synchronization: SynchronizationProvenance,
    pub source_revision: String,
    #[serde(default)]
    pub source_dirty: bool,
    pub scope: CoverageScope,
    pub declared_profiles: Vec<String>,
    pub examined_profiles: Vec<String>,
    pub unexamined_profiles: Vec<String>,
    pub profiles: Vec<CoverageProfileSummary>,
    pub source_files: Vec<String>,
    pub functions: Vec<BaselineFunctionEntry>,
    pub toolchain_fingerprint: String,
    pub baseline_fingerprint: String,
}

#[derive(Serialize)]
struct BaselineSealPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    synchronization: &'a SynchronizationProvenance,
    source_revision: &'a str,
    source_dirty: bool,
    scope: &'a CoverageScope,
    declared_profiles: &'a [String],
    examined_profiles: &'a [String],
    unexamined_profiles: &'a [String],
    profiles: &'a [CoverageProfileSummary],
    source_files: &'a [String],
    functions: &'a [BaselineFunctionEntry],
    toolchain_fingerprint: &'a str,
}

/// Compute the deterministic `baseline_fingerprint` over all fields except `baseline_fingerprint`.
pub fn compute_baseline_fingerprint(
    baseline: &AnnotationBaseline,
) -> Result<String, CppFrontendError> {
    Ok(canonical_json_sha256(&BaselineSealPayload {
        schema_version: baseline.schema_version,
        kind: &baseline.kind,
        synchronization: &baseline.synchronization,
        source_revision: &baseline.source_revision,
        source_dirty: baseline.source_dirty,
        scope: &baseline.scope,
        declared_profiles: &baseline.declared_profiles,
        examined_profiles: &baseline.examined_profiles,
        unexamined_profiles: &baseline.unexamined_profiles,
        profiles: &baseline.profiles,
        source_files: &baseline.source_files,
        functions: &baseline.functions,
        toolchain_fingerprint: &baseline.toolchain_fingerprint,
    })?)
}

/// Seal `baseline.baseline_fingerprint` and validate invariants fail-closed.
pub fn seal_annotation_baseline(
    mut baseline: AnnotationBaseline,
) -> Result<AnnotationBaseline, CppFrontendError> {
    baseline.schema_version = BASELINE_SCHEMA_VERSION;
    baseline.kind = BASELINE_KIND.to_string();
    baseline.baseline_fingerprint = compute_baseline_fingerprint(&baseline)?;
    validate_annotation_baseline(&baseline)?;
    Ok(baseline)
}

/// Fail-closed validation of an `AnnotationBaseline`'s schema and cryptographic seal.
pub fn validate_annotation_baseline(
    baseline: &AnnotationBaseline,
) -> Result<(), CppFrontendError> {
    if baseline.schema_version != BASELINE_SCHEMA_VERSION || baseline.kind != BASELINE_KIND {
        return Err(CppFrontendError::CoveragePolicy(
            "requires schema-1 annotation-baseline".to_string(),
        ));
    }
    if !is_valid_sha256_hex(&baseline.baseline_fingerprint) {
        return Err(CppFrontendError::CoveragePolicy(
            "baseline_fingerprint must be a valid 64-char SHA-256 hex digest".to_string(),
        ));
    }
    let expected = compute_baseline_fingerprint(baseline)?;
    if baseline.baseline_fingerprint != expected {
        return Err(CppFrontendError::CoveragePolicy(format!(
            "baseline fingerprint mismatch: expected {expected}, found {}",
            baseline.baseline_fingerprint
        )));
    }
    Ok(())
}

/// Cryptographic receipt identifying the immutable Git blob from which the baseline was loaded.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CiBaselineEvidence {
    pub schema_version: u32,
    pub kind: String,
    pub revision: String,
    pub path: String,
    pub sha256: String,
    pub trust: String,
}

fn run_git(source_root: &Path, args: &[&str]) -> Result<std::process::Output, CppFrontendError> {
    let safe_dir = format!("safe.directory={}", source_root.display());
    Command::new("git")
        .arg("--no-optional-locks")
        .arg("-c")
        .arg(&safe_dir)
        .arg("-C")
        .arg(source_root)
        .args(args)
        .output()
        .map_err(|source| CppFrontendError::Io {
            path: source_root.to_path_buf(),
            source,
        })
}

fn require_git_commit(source_root: &Path, rev: &str) -> Result<(), CppFrontendError> {
    let out = run_git(source_root, &["cat-file", "-t", rev])?;
    if !out.status.success() || String::from_utf8_lossy(&out.stdout).trim() != "commit" {
        return Err(CppFrontendError::CoveragePolicy(format!(
            "revision `{rev}` must identify an available Git commit object"
        )));
    }
    Ok(())
}

fn require_git_ancestor(
    source_root: &Path,
    ancestor: &str,
    descendant: &str,
    context: &str,
) -> Result<(), CppFrontendError> {
    let out = run_git(
        source_root,
        &["merge-base", "--is-ancestor", ancestor, descendant],
    )?;
    if !out.status.success() {
        return Err(CppFrontendError::CoveragePolicy(format!(
            "{context}: `{ancestor}` is not an ancestor of `{descendant}`"
        )));
    }
    Ok(())
}

/// Validate a fork synchronization record against the Git repository at `source_root`.
///
/// Enforces:
/// - Both `baseline.sha` and `upstream.sha` are full 40-char lowercase Git SHAs.
/// - Non-empty `baseline.repository` and `synchronization.method`.
/// - `upstream.sha` is a Git ancestor of `baseline.sha`, and `baseline.sha` is
///   a Git ancestor of `HEAD`.
pub fn validate_synchronization_ancestor(
    source_root: &Path,
    record: &ForkSynchronizationRecord,
) -> Result<SynchronizationProvenance, CppFrontendError> {
    reject_symlink_ancestors(source_root, None)?;
    let revision = record.baseline.sha.as_str();
    let upstream = record.upstream.sha.as_str();
    let repository = record
        .baseline
        .repository
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            CppFrontendError::CoveragePolicy("invalid fork synchronization record: missing repository".to_string())
        })?;
    if !is_valid_git_sha(revision) || record.synchronization.method.trim().is_empty() {
        return Err(CppFrontendError::CoveragePolicy(
            "invalid fork synchronization record".to_string(),
        ));
    }
    if !is_valid_git_sha(upstream) {
        return Err(CppFrontendError::CoveragePolicy(
            "invalid synchronized upstream revision".to_string(),
        ));
    }
    require_git_commit(source_root, upstream)?;
    require_git_commit(source_root, revision)?;
    require_git_ancestor(
        source_root,
        upstream,
        revision,
        "fork baseline does not descend from synchronized upstream",
    )?;
    require_git_ancestor(
        source_root,
        revision,
        "HEAD",
        "source checkout does not descend from the recorded fork synchronization",
    )?;
    Ok(SynchronizationProvenance {
        repository: repository.to_string(),
        revision: revision.to_string(),
        record_fingerprint: canonical_json_sha256(record)?,
    })
}

/// Load and cryptographically verify an immutable `AnnotationBaseline` directly from
/// a caller-selected Git base commit via `git cat-file blob <revision>:<path>`.
///
/// Never reads PR-head working-tree bytes. Verifies:
/// 1. `revision` is a full 40-char lowercase Git commit SHA.
/// 2. `rel_path` is a normalized repository-relative POSIX path without `..`.
/// 3. `revision` is an available commit object and an ancestor of `HEAD`.
/// 4. The Git blob deserializes to a schema-1 `AnnotationBaseline` with an intact `baseline_fingerprint`.
/// 5. Both `baseline.source_revision` and `baseline.synchronization.revision` are valid 40-char
///    commits that are ancestors of `revision`.
pub fn load_trusted_baseline(
    source_root: &Path,
    revision: &str,
    rel_path: &str,
) -> Result<(AnnotationBaseline, CiBaselineEvidence), CppFrontendError> {
    reject_symlink_ancestors(source_root, None)?;
    if !is_valid_git_sha(revision) {
        return Err(CppFrontendError::CoveragePolicy(
            "base revision must be a full 40-character Git commit SHA".to_string(),
        ));
    }
    if rel_path.is_empty() || !is_normalized_relpath(rel_path) {
        return Err(CppFrontendError::CoveragePolicy(
            "baseline path must be a normalized repository-relative path".to_string(),
        ));
    }
    require_git_commit(source_root, revision)?;
    require_git_ancestor(
        source_root,
        revision,
        "HEAD",
        "base commit must be an available ancestor of the source checkout",
    )?;

    let spec = format!("{revision}:{rel_path}");
    let out = run_git(source_root, &["cat-file", "blob", &spec])?;
    if !out.status.success() {
        return Err(CppFrontendError::CoveragePolicy(format!(
            "failed to read immutable baseline blob `{spec}`: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }
    let raw_bytes = out.stdout;
    let blob_sha256 = sha256_bytes(&raw_bytes);

    let baseline: AnnotationBaseline = serde_json::from_slice(&raw_bytes).map_err(|e| {
        CppFrontendError::CoveragePolicy(format!("base annotation policy JSON invalid: {e}"))
    })?;
    validate_annotation_baseline(&baseline)?;

    for origin in [
        baseline.source_revision.as_str(),
        baseline.synchronization.revision.as_str(),
    ] {
        if !is_valid_git_sha(origin) {
            return Err(CppFrontendError::CoveragePolicy(
                "base policy requires immutable 40-char source and synchronization revisions"
                    .to_string(),
            ));
        }
        require_git_commit(source_root, origin)?;
        require_git_ancestor(
            source_root,
            origin,
            revision,
            "baseline provenance does not belong to the selected source history",
        )?;
    }

    let evidence = CiBaselineEvidence {
        schema_version: BASELINE_SCHEMA_VERSION,
        kind: CI_BASELINE_KIND.to_string(),
        revision: revision.to_string(),
        path: rel_path.to_string(),
        sha256: blob_sha256,
        trust: "caller must select the trusted PR base commit; PR-head policy bytes are ignored"
            .to_string(),
    };
    Ok((baseline, evidence))
}

/// Linted contract status for one canonical `(profile_id, target_id)` binding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LintedContractEntry {
    pub profile_id: String,
    pub target_id: String,
    pub status: AnnotationStatus,
    pub proof_status: ProofStatus,
    pub source_fingerprint: String,
    pub dependency_fingerprint: String,
    pub contract_fingerprint: String,
}

/// Linted type contract entry (always `proof_status == Unproved`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LintedTypeEntry {
    pub profile_id: String,
    pub type_id: String,
    pub proof_status: ProofStatus,
    pub fingerprint: String,
}

/// Snapshot of current coverage state prior to baseline comparison.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageSnapshot {
    pub source_revision: Option<String>,
    pub source_dirty: bool,
    pub scope: CoverageScope,
    pub declared_profiles: Vec<String>,
    pub examined_profiles: Vec<String>,
    pub unexamined_profiles: Vec<String>,
    pub profiles: Vec<CoverageProfileSummary>,
    pub source_files: Vec<String>,
    pub functions: Vec<BaselineFunctionEntry>,
    pub toolchain_fingerprint: String,
}

/// Build a deterministic `CoverageSnapshot` from profile inventories and linted contracts.
///
/// Fails closed if:
/// - Duplicate profiles, no inventoried profiles, or failed/unsupported profiles exist.
/// - Any linted contract or type asserts `proof_status != Unproved`.
/// - Any inventoried function lacks a matching linted contract, or extra contracts exist.
/// - Source or dependency fingerprints diverge between inventory and lint.
#[allow(clippy::too_many_arguments)]
pub fn build_coverage_snapshot(
    profiles: &[ProfileInventory],
    linted_contracts: &[LintedContractEntry],
    linted_types: &[LintedTypeEntry],
    scope: &CoverageScope,
    all_source_files: &[String],
    toolchain_fingerprint: &str,
    source_revision: Option<String>,
    source_dirty: bool,
) -> Result<CoverageSnapshot, CppFrontendError> {
    if profiles.is_empty() {
        return Err(CppFrontendError::CoveragePolicy(
            "requires at least one declared profile".to_string(),
        ));
    }
    let mut seen_profiles = BTreeSet::new();
    for p in profiles {
        if !seen_profiles.insert(p.id.as_str()) {
            return Err(CppFrontendError::CoveragePolicy(format!(
                "duplicate declared profile `{}`",
                p.id
            )));
        }
        if p.status != "inventoried" && p.status != "unexamined" {
            return Err(CppFrontendError::CoveragePolicy(format!(
                "failed inventory profile `{}` (status `{}`) cannot establish coverage",
                p.id, p.status
            )));
        }
    }
    if !profiles.iter().any(|p| p.status == "inventoried") {
        return Err(CppFrontendError::CoveragePolicy(
            "no inventoried profiles".to_string(),
        ));
    }

    let mut contracts_map: BTreeMap<(&str, &str), &LintedContractEntry> = BTreeMap::new();
    for c in linted_contracts {
        if c.proof_status != ProofStatus::Unproved {
            return Err(CppFrontendError::CoveragePolicy(format!(
                "contract lint for `{}` cannot assert proof_status={}",
                c.target_id, c.proof_status
            )));
        }
        if contracts_map
            .insert((c.profile_id.as_str(), c.target_id.as_str()), c)
            .is_some()
        {
            return Err(CppFrontendError::CoveragePolicy(format!(
                "duplicate lint binding for ({}, {})",
                c.profile_id, c.target_id
            )));
        }
    }

    let mut types_by_profile: BTreeMap<&str, Vec<&LintedTypeEntry>> = BTreeMap::new();
    for t in linted_types {
        if t.proof_status != ProofStatus::Unproved {
            return Err(CppFrontendError::CoveragePolicy(format!(
                "type contract lint for `{}` cannot assert proof_status={}",
                t.type_id, t.proof_status
            )));
        }
        types_by_profile
            .entry(t.profile_id.as_str())
            .or_default()
            .push(t);
    }

    let mut type_fingerprints: BTreeMap<&str, String> = BTreeMap::new();
    for p in profiles {
        let items = types_by_profile
            .get(p.id.as_str())
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        type_fingerprints.insert(p.id.as_str(), canonical_json_sha256(&items)?);
    }

    let mut functions = Vec::new();
    for p in profiles {
        let mut ids = BTreeSet::new();
        for f in &p.functions {
            if !ids.insert(f.id.as_str()) {
                return Err(CppFrontendError::CoveragePolicy(format!(
                    "duplicate inventory identity `{}` in profile `{}`",
                    f.id, p.id
                )));
            }
            if !matches!(
                f.classification.as_str(),
                "definition" | "declaration-only" | "defaulted" | "deleted"
            ) {
                return Err(CppFrontendError::CoveragePolicy(format!(
                    "function `{}` requires explicit inventory classification",
                    f.id
                )));
            }
            let Some(item) = contracts_map.remove(&(p.id.as_str(), f.id.as_str())) else {
                return Err(CppFrontendError::CoveragePolicy(format!(
                    "missing canonical function/profile contract for ({}, {})",
                    p.id, f.id
                )));
            };
            if item.source_fingerprint != f.source_fingerprint
                || item.dependency_fingerprint != f.dependency_fingerprint
            {
                return Err(CppFrontendError::CoveragePolicy(format!(
                    "lint and source fingerprints differ for `{}`",
                    f.id
                )));
            }
            let input_fp = canonical_json_sha256(&(
                &f.source_fingerprint,
                &f.dependency_fingerprint,
                &f.classification,
                item,
                &type_fingerprints[p.id.as_str()],
                &p.input_fingerprint,
                toolchain_fingerprint,
            ))?;
            functions.push(BaselineFunctionEntry {
                target_id: f.id.clone(),
                profile_id: p.id.clone(),
                name: f.qualified_name.clone(),
                source: f.owner.clone(),
                classification: f.classification.clone(),
                annotation_status: item.status,
                input_fingerprint: input_fp,
                source_fingerprint: f.source_fingerprint.clone(),
                dependency_fingerprint: f.dependency_fingerprint.clone(),
            });
        }
    }

    if !contracts_map.is_empty() {
        return Err(CppFrontendError::CoveragePolicy(
            "lint contains contracts outside the inventory".to_string(),
        ));
    }

    let mut sorted_files: Vec<String> = all_source_files.to_vec();
    sorted_files.sort();
    sorted_files.dedup();

    let mut declared_profiles = Vec::new();
    let mut examined_profiles = Vec::new();
    let mut unexamined_profiles = Vec::new();
    let mut profile_summaries = Vec::new();

    for p in profiles {
        declared_profiles.push(p.id.clone());
        if p.status == "inventoried" {
            examined_profiles.push(p.id.clone());
        } else {
            unexamined_profiles.push(p.id.clone());
        }
        let mut observed: BTreeSet<&str> = p.functions.iter().map(|f| f.owner.file.as_str()).collect();
        for tu in &p.translation_units {
            if tu.status == "parsed" {
                observed.insert(tu.file.as_str());
            }
            for dep in &tu.dependencies {
                observed.insert(dep.path.as_str());
            }
        }
        let unobserved_source_files: Vec<String> = sorted_files
            .iter()
            .filter(|f| !observed.contains(f.as_str()))
            .cloned()
            .collect();
        profile_summaries.push(CoverageProfileSummary {
            id: p.id.clone(),
            status: p.status.clone(),
            reason: p.reason.clone(),
            input_fingerprint: Some(p.input_fingerprint.clone()),
            function_count: p.functions.len(),
            unobserved_source_files,
        });
    }

    Ok(CoverageSnapshot {
        source_revision,
        source_dirty,
        scope: scope.clone(),
        declared_profiles,
        examined_profiles,
        unexamined_profiles,
        profiles: profile_summaries,
        source_files: sorted_files,
        functions,
        toolchain_fingerprint: toolchain_fingerprint.to_string(),
    })
}

/// Diagnostic emitted by zero-regression coverage comparison.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageDiagnostic {
    pub code: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub profile_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    pub message: String,
}

/// Per-function completion classification against the immutable baseline.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FunctionCompletion {
    Backlog,
    Complete,
    Required,
}

/// Evaluated coverage entry for one function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageFunctionResult {
    pub target_id: String,
    pub profile_id: String,
    pub name: String,
    pub source: SourceLoc,
    pub annotation_status: AnnotationStatus,
    pub completion: FunctionCompletion,
    pub review_status: String,
    pub input_fingerprint: String,
    pub proof_status: ProofStatus,
}

/// Summary counts of backlog, complete, and required functions.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageCounts {
    pub backlog: usize,
    pub complete: usize,
    pub required: usize,
}

/// Complete zero-regression coverage comparison report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageCheckReport {
    pub schema_version: u32,
    pub kind: String,
    pub passed: bool,
    pub diagnostics: Vec<CoverageDiagnostic>,
    pub annotation_completeness: String,
    pub counts: CoverageCounts,
    pub proof_status: ProofStatus,
    pub functions: Vec<CoverageFunctionResult>,
    pub limits: Vec<String>,
}

/// Fail-closed zero-regression comparison of a current `CoverageSnapshot` against
/// an immutable `AnnotationBaseline`.
pub fn check_coverage_against_baseline(
    current: &CoverageSnapshot,
    baseline: &AnnotationBaseline,
) -> Result<CoverageCheckReport, CppFrontendError> {
    validate_annotation_baseline(baseline)?;

    let previous: BTreeMap<(&str, &str), &BaselineFunctionEntry> = baseline
        .functions
        .iter()
        .map(|f| ((f.profile_id.as_str(), f.target_id.as_str()), f))
        .collect();

    let mut diagnostics = Vec::new();
    let mut functions = Vec::new();
    let mut counts = CoverageCounts::default();

    if current.scope != baseline.scope {
        diagnostics.push(CoverageDiagnostic {
            code: "scope-changed".to_string(),
            target_id: None,
            profile_id: None,
            file: None,
            message: "inventory scope changed; review the coverage boundary explicitly".to_string(),
        });
    }

    let mut present = BTreeSet::new();
    for f in &current.functions {
        present.insert((f.profile_id.as_str(), f.target_id.as_str()));
        let prior = previous.get(&(f.profile_id.as_str(), f.target_id.as_str()));
        let unchanged = prior
            .is_some_and(|p| p.input_fingerprint == f.input_fingerprint);
        let is_backlog = f.annotation_status == AnnotationStatus::Pending
            && unchanged
            && prior.is_some_and(|p| p.annotation_status == AnnotationStatus::Pending);

        let completion = if is_backlog {
            counts.backlog += 1;
            FunctionCompletion::Backlog
        } else if f.annotation_status == AnnotationStatus::Ready {
            counts.complete += 1;
            FunctionCompletion::Complete
        } else {
            counts.required += 1;
            diagnostics.push(CoverageDiagnostic {
                code: "completion-required".to_string(),
                target_id: Some(f.target_id.clone()),
                profile_id: Some(f.profile_id.clone()),
                file: Some(f.source.file.clone()),
                message: "new or changed function requires a ready annotation".to_string(),
            });
            FunctionCompletion::Required
        };

        functions.push(CoverageFunctionResult {
            target_id: f.target_id.clone(),
            profile_id: f.profile_id.clone(),
            name: f.name.clone(),
            source: f.source.clone(),
            annotation_status: f.annotation_status,
            completion,
            review_status: if unchanged { "unchanged" } else { "invalidated" }.to_string(),
            input_fingerprint: f.input_fingerprint.clone(),
            proof_status: ProofStatus::Unproved,
        });
    }

    for prior in &baseline.functions {
        if !present.contains(&(prior.profile_id.as_str(), prior.target_id.as_str())) {
            diagnostics.push(CoverageDiagnostic {
                code: "function-unexamined".to_string(),
                target_id: Some(prior.target_id.clone()),
                profile_id: Some(prior.profile_id.clone()),
                file: Some(prior.source.file.clone()),
                message: "baseline function disappeared; review deletion or inventory visibility explicitly".to_string(),
            });
        }
    }

    let baseline_files: BTreeSet<&str> = baseline.source_files.iter().map(String::as_str).collect();
    let new_files: BTreeSet<&str> = current
        .source_files
        .iter()
        .map(String::as_str)
        .filter(|f| !baseline_files.contains(*f))
        .collect();

    for prof in &current.profiles {
        if prof.status == "inventoried" {
            for filename in &prof.unobserved_source_files {
                if new_files.contains(filename.as_str()) {
                    diagnostics.push(CoverageDiagnostic {
                        code: "new-unobserved-source".to_string(),
                        target_id: None,
                        profile_id: Some(prof.id.clone()),
                        file: Some(filename.clone()),
                        message: "new in-scope source has not been inventoried".to_string(),
                    });
                }
            }
        }
    }

    let current_profiles: BTreeMap<&str, &CoverageProfileSummary> = current
        .profiles
        .iter()
        .map(|p| (p.id.as_str(), p))
        .collect();
    for old in &baseline.profiles {
        if old.status == "inventoried" {
            let still_inventoried = current_profiles
                .get(old.id.as_str())
                .is_some_and(|p| p.status == "inventoried");
            if !still_inventoried {
                diagnostics.push(CoverageDiagnostic {
                    code: "profile-unexamined".to_string(),
                    target_id: None,
                    profile_id: Some(old.id.clone()),
                    file: None,
                    message: "a previously inventoried profile is now unexamined".to_string(),
                });
            }
        }
    }

    let annotation_completeness = if counts.required > 0 {
        "incomplete"
    } else if counts.backlog > 0 {
        "backlog"
    } else {
        "complete-in-inventoried-inputs"
    }
    .to_string();

    Ok(CoverageCheckReport {
        schema_version: BASELINE_SCHEMA_VERSION,
        kind: COVERAGE_REPORT_KIND.to_string(),
        passed: diagnostics.is_empty(),
        diagnostics,
        annotation_completeness,
        counts,
        proof_status: ProofStatus::Unproved,
        functions,
        limits: COVERAGE_LIMITS.iter().map(|s| (*s).to_string()).collect(),
    })
}

// ============================================================================
// Configuration Matrix Tracking (configurations.py)
// ============================================================================

/// Provenance entry for one per-profile configuration report joined into a matrix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConfigurationReportRef {
    pub profile_id: String,
    pub report_fingerprint: String,
}

/// Joined multi-configuration matrix preserving disjoint profile visibility
/// without collapsing canonical identities.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConfigurationMatrixReport {
    pub declared_profiles: Vec<String>,
    pub profiles: Vec<ProfileInventory>,
    pub configuration_reports: Vec<ConfigurationReportRef>,
    /// Map from `function_id` -> (`profile_id` -> `"visible"` | `"absent"` | profile status).
    pub profile_visibility: BTreeMap<String, BTreeMap<String, String>>,
    pub matrix_fingerprint: String,
}

/// Join distinct per-profile configuration reports `{selected_profile_id: [ProfileInventory]}`.
///
/// Enforces:
/// - Non-empty report map and distinct declared profile order across every input.
/// - Each input report may only have examined its selected `profile_id` (every other
///   declared profile inside that input must have status `"unexamined"`).
/// - Computes explicit `profile_visibility` for every observed canonical function ID.
pub fn combine_configuration_matrix(
    declared_profiles: &[String],
    reports: &BTreeMap<String, Vec<ProfileInventory>>,
) -> Result<ConfigurationMatrixReport, CppFrontendError> {
    if reports.is_empty() || declared_profiles.is_empty() {
        return Err(CppFrontendError::CoveragePolicy(
            "no configuration reports or declared profiles".to_string(),
        ));
    }
    let declared_set: BTreeSet<&str> = declared_profiles.iter().map(String::as_str).collect();
    if declared_set.len() != declared_profiles.len() {
        return Err(CppFrontendError::CoveragePolicy(
            "duplicate declared profile".to_string(),
        ));
    }

    let mut selected: BTreeMap<String, ProfileInventory> = BTreeMap::new();
    let mut config_refs = Vec::new();

    for (selected_id, report_profiles) in reports {
        if !declared_set.contains(selected_id.as_str()) {
            return Err(CppFrontendError::CoveragePolicy(format!(
                "configuration report `{selected_id}` is not in declared profiles"
            )));
        }
        let ids: Vec<&str> = report_profiles.iter().map(|p| p.id.as_str()).collect();
        let expected_ids: Vec<&str> = declared_profiles.iter().map(String::as_str).collect();
        if ids != expected_ids {
            return Err(CppFrontendError::CoveragePolicy(format!(
                "configuration report `{selected_id}` declares different profiles"
            )));
        }
        for p in report_profiles {
            if &p.id != selected_id && p.status != "unexamined" {
                return Err(CppFrontendError::CoveragePolicy(format!(
                    "configuration input `{selected_id}` examined foreign profile `{}`",
                    p.id
                )));
            }
            if &p.id == selected_id {
                selected.insert(selected_id.clone(), p.clone());
            }
        }
        config_refs.push(ConfigurationReportRef {
            profile_id: selected_id.clone(),
            report_fingerprint: canonical_json_sha256(report_profiles)?,
        });
    }

    let mut combined_profiles = Vec::with_capacity(declared_profiles.len());
    for pid in declared_profiles {
        if let Some(p) = selected.remove(pid) {
            combined_profiles.push(p);
        } else {
            let mut parts = pid.rsplitn(2, '-');
            let mode = parts.next().unwrap_or("unknown").to_string();
            let dialect = parts.next().unwrap_or(pid.as_str()).to_string();
            combined_profiles.push(ProfileInventory {
                id: pid.clone(),
                dialect,
                mode,
                status: "unexamined".to_string(),
                reason: Some("configuration not selected".to_string()),
                translation_units: Vec::new(),
                functions: Vec::new(),
                records: Vec::new(),
                unobserved_source_files: Vec::new(),
                error_diagnostic_count: 0,
                input_fingerprint: canonical_json_sha256(&(pid, "unexamined"))?,
            });
        }
    }

    let mut visible_by_profile: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut all_fn_ids: BTreeSet<String> = BTreeSet::new();
    for p in &combined_profiles {
        let ids: BTreeSet<&str> = p.functions.iter().map(|f| f.id.as_str()).collect();
        for id in &ids {
            all_fn_ids.insert((*id).to_string());
        }
        visible_by_profile.insert(p.id.as_str(), ids);
    }

    let mut profile_visibility: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    for fn_id in &all_fn_ids {
        let mut vis = BTreeMap::new();
        for p in &combined_profiles {
            let state = if p.status == "inventoried" {
                if visible_by_profile[p.id.as_str()].contains(fn_id.as_str()) {
                    "visible"
                } else {
                    "absent"
                }
            } else {
                p.status.as_str()
            };
            vis.insert(p.id.clone(), state.to_string());
        }
        profile_visibility.insert(fn_id.clone(), vis);
    }

    let matrix_fingerprint =
        canonical_json_sha256(&(declared_profiles, &config_refs, &profile_visibility))?;

    Ok(ConfigurationMatrixReport {
        declared_profiles: declared_profiles.to_vec(),
        profiles: combined_profiles,
        configuration_reports: config_refs,
        profile_visibility,
        matrix_fingerprint,
    })
}

// ============================================================================
// Declarative Unlisted-Header Check (replaces Seastar's header-checks.cmake)
// ============================================================================

/// Result of verifying all in-scope headers against a declarative header manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnlistedHeaderReport {
    pub passed: bool,
    pub discovered_headers: Vec<String>,
    pub unlisted_headers: Vec<String>,
    pub missing_listed_headers: Vec<String>,
    pub report_fingerprint: String,
}

fn walk_headers_safe(
    root: &Path,
    dir: &Path,
    scope: &ScopeFilter,
    out: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    let entries = fs::read_dir(dir).map_err(|source| CppFrontendError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    for entry in entries {
        let entry = entry.map_err(|source| CppFrontendError::Io {
            path: dir.to_path_buf(),
            source,
        })?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|source| CppFrontendError::Io {
            path: path.clone(),
            source,
        })?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name == ".git" || scope.excluded_components.contains(&name) {
            continue;
        }
        if meta.file_type().is_symlink() {
            // Symlinks under in-scope prefixes fail closed!
            if let Ok(rel) = path.strip_prefix(root) {
                let rel_posix = rel.to_string_lossy().replace('\\', "/");
                if scope.is_rel_in_scope(&rel_posix) {
                    return Err(CppFrontendError::CoveragePolicy(format!(
                        "symlinked in-scope header path forbidden: `{rel_posix}`"
                    )));
                }
            }
            continue;
        }
        if meta.is_dir() {
            walk_headers_safe(root, &path, scope, out)?;
        } else if meta.is_file() {
            let is_header = path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|ext| CPP_HEADER_EXTENSIONS.contains(&ext));
            if !is_header {
                continue;
            }
            if let Ok(rel) = path.strip_prefix(root) {
                let rel_posix = rel.to_string_lossy().replace('\\', "/");
                if scope.is_rel_in_scope(&rel_posix) {
                    out.insert(rel_posix);
                }
            }
        }
    }
    Ok(())
}

/// Declarative unlisted-header check replacing Seastar's `header-checks.cmake`.
///
/// Walks `scope.source_root` safely (rejecting symlinks under in-scope prefixes),
/// discovers every in-scope C++ header (`.h`, `.hh`, `.hpp`, `.hxx`), and compares
/// against `declared_headers` (which must all be normalized repo-relative paths).
/// Reports any header present on disk but missing from `declared_headers` as
/// `unlisted_headers`, and any declared header missing on disk as
/// `missing_listed_headers`.
pub fn check_unlisted_headers(
    scope: &ScopeFilter,
    declared_headers: &BTreeSet<String>,
) -> Result<UnlistedHeaderReport, CppFrontendError> {
    reject_symlink_ancestors(&scope.source_root, None)?;
    for h in declared_headers {
        if !is_normalized_relpath(h) {
            return Err(CppFrontendError::CoveragePolicy(format!(
                "declared header path `{h}` must be a normalized repository-relative POSIX path"
            )));
        }
    }

    let mut discovered = BTreeSet::new();
    walk_headers_safe(&scope.source_root, &scope.source_root, scope, &mut discovered)?;

    let unlisted_headers: Vec<String> = discovered
        .difference(declared_headers)
        .cloned()
        .collect();
    let missing_listed_headers: Vec<String> = declared_headers
        .difference(&discovered)
        .cloned()
        .collect();
    let discovered_headers: Vec<String> = discovered.into_iter().collect();
    let passed = unlisted_headers.is_empty() && missing_listed_headers.is_empty();
    let report_fingerprint = canonical_json_sha256(&(
        passed,
        &discovered_headers,
        &unlisted_headers,
        &missing_listed_headers,
    ))?;

    Ok(UnlistedHeaderReport {
        passed,
        discovered_headers,
        unlisted_headers,
        missing_listed_headers,
        report_fingerprint,
    })
}
