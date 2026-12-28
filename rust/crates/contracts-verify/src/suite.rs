//! Declarative verification suites, 7-area Seastar core suite validation,
//! Cargo Rust suite runner, and 6-axis provenance invalidation (`source`,
//! `contracts`, `dependencies`, `model`, `profile`, `toolchain`).

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::classify::build_progress_record;
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::model::{SchedulingPremise, TargetVerdict, VerificationTarget};

/// The 7 core Seastar semantic areas required by the core suite.
pub const CORE_SEASTAR_AREAS: &[&str] = &[
    "gate-closure-accounting",
    "semaphore-accounting",
    "cancellation",
    "future-completion",
    "cleanup",
    "coroutine-lifetimes",
    "shard-ownership",
];

/// The 6 provenance invalidation axes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum InvalidationAxis {
    Source,
    Contracts,
    Dependencies,
    Model,
    Profile,
    Toolchain,
}

impl InvalidationAxis {
    pub const ALL: &'static [InvalidationAxis] = &[
        Self::Source,
        Self::Contracts,
        Self::Dependencies,
        Self::Model,
        Self::Profile,
        Self::Toolchain,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Contracts => "contracts",
            Self::Dependencies => "dependencies",
            Self::Model => "model",
            Self::Profile => "profile",
            Self::Toolchain => "toolchain",
        }
    }
}

/// Target language of a declarative suite.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SuiteLanguage {
    Cpp,
    Rust,
}

/// Expected outcome of a declarative suite case.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CaseExpectedOutcome {
    Proved,
    Conditional,
    Violated,
}

impl CaseExpectedOutcome {
    pub const fn to_proof_status(self) -> ProofStatus {
        match self {
            Self::Proved => ProofStatus::Proved,
            Self::Conditional => ProofStatus::Conditional,
            Self::Violated => ProofStatus::Violated,
        }
    }
}

/// Declarative verification suite case.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Case {
    pub name: String,
    pub target_id: String,
    pub profile_id: String,
    pub areas: Vec<String>,
    pub expected_outcome: CaseExpectedOutcome,
    #[serde(default)]
    pub external_assumptions: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_failed_obligation: Option<String>,
}

/// Declarative verification suite specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Suite {
    pub name: String,
    pub language: SuiteLanguage,
    pub required_areas: Vec<String>,
    pub cases: Vec<Case>,
    #[serde(default)]
    pub progress_premises: Vec<String>,
    #[serde(default)]
    pub scheduling_premises: Vec<SchedulingPremise>,
    #[serde(default)]
    pub require_negative_per_area: bool,
}

fn is_canonical_target_id(lang: SuiteLanguage, id: &str) -> bool {
    let prefix = match lang {
        SuiteLanguage::Cpp => "clang:",
        SuiteLanguage::Rust => "rustc:",
    };
    id.strip_prefix(prefix).is_some_and(is_valid_sha256_hex)
}

impl Suite {
    /// Validate suite structure, canonical target IDs, positive/negative area
    /// coverage, and zero progress-premise leakage into safety assumptions.
    pub fn validate(&self) -> Result<(), VerifyError> {
        if self.name.trim().is_empty() || self.required_areas.is_empty() || self.cases.is_empty() {
            return Err(VerifyError::Suite(
                "suite requires non-empty name, required_areas, and cases".to_string(),
            ));
        }
        let mut req_set = BTreeSet::new();
        for area in &self.required_areas {
            if area.trim().is_empty() || !req_set.insert(area.as_str()) {
                return Err(VerifyError::Suite(format!(
                    "empty or duplicate required area `{area}`"
                )));
            }
        }

        let mut progress_statements = BTreeSet::new();
        for p in &self.progress_premises {
            let trimmed = p.trim();
            if trimmed.is_empty() || !progress_statements.insert(trimmed.to_string()) {
                return Err(VerifyError::Suite(format!(
                    "empty or duplicate progress premise `{p}`"
                )));
            }
        }
        for sp in &self.scheduling_premises {
            let trimmed = sp.statement.trim();
            if trimmed.is_empty() || sp.scope.trim().is_empty() {
                return Err(VerifyError::Suite(
                    "scheduling premise requires non-empty statement and scope".to_string(),
                ));
            }
            progress_statements.insert(trimmed.to_string());
        }

        let mut seen_names = BTreeSet::new();
        let mut seen_keys = BTreeSet::new();
        let mut positive_areas = BTreeSet::new();
        let mut negative_areas = BTreeSet::new();

        for case in &self.cases {
            if case.name.trim().is_empty()
                || case.profile_id.trim().is_empty()
                || case.areas.is_empty()
            {
                return Err(VerifyError::Suite(format!(
                    "case `{}` requires non-empty name, profile_id, and areas",
                    case.name
                )));
            }
            if !is_canonical_target_id(self.language, &case.target_id) {
                return Err(VerifyError::Suite(format!(
                    "case `{}` target_id `{}` is not a canonical {:?} ID",
                    case.name, case.target_id, self.language
                )));
            }
            if !seen_names.insert(case.name.as_str()) {
                return Err(VerifyError::Suite(format!(
                    "duplicate case name `{}`",
                    case.name
                )));
            }
            if !seen_keys.insert((case.profile_id.as_str(), case.target_id.as_str())) {
                return Err(VerifyError::Suite(format!(
                    "duplicate (profile_id, target_id) for case `{}`",
                    case.name
                )));
            }
            let mut case_areas = BTreeSet::new();
            for a in &case.areas {
                if !req_set.contains(a.as_str()) || !case_areas.insert(a.as_str()) {
                    return Err(VerifyError::Suite(format!(
                        "case `{}` has undeclared or duplicate area `{a}`",
                        case.name
                    )));
                }
            }
            if case.expected_outcome == CaseExpectedOutcome::Conditional
                && case.external_assumptions.is_empty()
            {
                return Err(VerifyError::Suite(format!(
                    "conditional case `{}` must declare external_assumptions",
                    case.name
                )));
            }
            if case.expected_outcome == CaseExpectedOutcome::Proved
                && !case.external_assumptions.is_empty()
            {
                return Err(VerifyError::Suite(format!(
                    "proved case `{}` cannot declare external_assumptions",
                    case.name
                )));
            }
            if case.expected_failed_obligation.is_some()
                && case.expected_outcome != CaseExpectedOutcome::Violated
            {
                return Err(VerifyError::Suite(format!(
                    "only violated cases may set expected_failed_obligation (`{}`)",
                    case.name
                )));
            }
            let mut seen_assump = BTreeSet::new();
            for a in &case.external_assumptions {
                let t = a.trim();
                if t.is_empty() || !seen_assump.insert(t) {
                    return Err(VerifyError::Suite(format!(
                        "case `{}` has empty or duplicate external assumption",
                        case.name
                    )));
                }
                if progress_statements.contains(t) {
                    return Err(VerifyError::Suite(format!(
                        "progress premise `{t}` leaked into safety external_assumptions of `{}`",
                        case.name
                    )));
                }
            }
            if case.expected_outcome == CaseExpectedOutcome::Violated {
                for a in &case.areas {
                    negative_areas.insert(a.as_str());
                }
            } else {
                for a in &case.areas {
                    positive_areas.insert(a.as_str());
                }
            }
        }

        if positive_areas != req_set {
            return Err(VerifyError::Suite(
                "every required area needs at least one positive case".to_string(),
            ));
        }
        if negative_areas.is_empty() {
            return Err(VerifyError::Suite(
                "suite requires at least one negative (violated) regression fixture".to_string(),
            ));
        }
        if self.require_negative_per_area && negative_areas != req_set {
            let missing: Vec<&str> = req_set.difference(&negative_areas).copied().collect();
            return Err(VerifyError::Suite(format!(
                "missing negative fixtures for required areas: {}",
                missing.join(", ")
            )));
        }
        Ok(())
    }

    pub fn fingerprint(&self) -> Result<String, VerifyError> {
        Ok(canonical_json_sha256(self)?)
    }
}

/// Validate that `suite` covers ALL 7 `CORE_SEASTAR_AREAS` with both positive
/// and negative fixtures.
pub fn validate_core_seastar_suite(suite: &Suite) -> Result<(), VerifyError> {
    suite.validate()?;
    let declared: BTreeSet<&str> = suite.required_areas.iter().map(String::as_str).collect();
    let missing_areas: Vec<&str> = CORE_SEASTAR_AREAS
        .iter()
        .copied()
        .filter(|a| !declared.contains(a))
        .collect();
    if !missing_areas.is_empty() {
        return Err(VerifyError::Suite(format!(
            "core Seastar suite missing required areas: {}",
            missing_areas.join(", ")
        )));
    }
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
    for area in CORE_SEASTAR_AREAS {
        if !pos.contains(area) {
            return Err(VerifyError::Suite(format!(
                "core Seastar suite missing positive case for `{area}`"
            )));
        }
        if !neg.contains(area) {
            return Err(VerifyError::Suite(format!(
                "core Seastar suite missing negative fixture for `{area}`"
            )));
        }
    }
    Ok(())
}

/// Complete 6-axis provenance binding for a single suite case.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseProvenance {
    pub target_id: String,
    pub profile_id: String,
    pub source_revision: String,
    pub source_dirty: bool,
    /// Axis 1: `source`
    pub source_sha256: String,
    /// Axis 2: `contracts`
    pub contracts_sha256: String,
    /// Axis 3: `dependencies`
    pub dependencies_sha256: String,
    /// Axis 4: `model`
    pub model_sha256: String,
    /// Axis 5: `profile`
    pub profile_sha256: String,
    /// Axis 6: `toolchain`
    pub toolchain_sha256: String,
    #[serde(default)]
    pub external_assumptions: Vec<String>,
    pub case_provenance_sha256: String,
}

impl CaseProvenance {
    #[allow(clippy::too_many_arguments)]
    pub fn seal(
        target_id: impl Into<String>,
        profile_id: impl Into<String>,
        source_revision: impl Into<String>,
        source_dirty: bool,
        source_sha256: impl Into<String>,
        contracts_sha256: impl Into<String>,
        dependencies_sha256: impl Into<String>,
        model_sha256: impl Into<String>,
        profile_sha256: impl Into<String>,
        toolchain_sha256: impl Into<String>,
        mut external_assumptions: Vec<String>,
    ) -> Result<Self, VerifyError> {
        external_assumptions.sort();
        let mut p = Self {
            target_id: target_id.into(),
            profile_id: profile_id.into(),
            source_revision: source_revision.into(),
            source_dirty,
            source_sha256: source_sha256.into(),
            contracts_sha256: contracts_sha256.into(),
            dependencies_sha256: dependencies_sha256.into(),
            model_sha256: model_sha256.into(),
            profile_sha256: profile_sha256.into(),
            toolchain_sha256: toolchain_sha256.into(),
            external_assumptions,
            case_provenance_sha256: String::new(),
        };
        p.case_provenance_sha256 = p.compute_sha256()?;
        p.verify_integrity()?;
        Ok(p)
    }

    pub fn compute_sha256(&self) -> Result<String, VerifyError> {
        let mut copy = self.clone();
        copy.case_provenance_sha256.clear();
        Ok(canonical_json_sha256(&copy)?)
    }

    pub fn verify_integrity(&self) -> Result<(), VerifyError> {
        if self.source_revision.trim().is_empty() {
            return Err(VerifyError::Suite(
                "CaseProvenance missing source_revision".to_string(),
            ));
        }
        for (label, digest) in [
            ("source_sha256", &self.source_sha256),
            ("contracts_sha256", &self.contracts_sha256),
            ("dependencies_sha256", &self.dependencies_sha256),
            ("model_sha256", &self.model_sha256),
            ("profile_sha256", &self.profile_sha256),
            ("toolchain_sha256", &self.toolchain_sha256),
        ] {
            if !is_valid_sha256_hex(digest) {
                return Err(VerifyError::Suite(format!(
                    "CaseProvenance {label} `{digest}` is not a valid 64-hex SHA-256"
                )));
            }
        }
        let expected = self.compute_sha256()?;
        if self.case_provenance_sha256 != expected {
            return Err(VerifyError::Suite(
                "CaseProvenance sha256 mismatch".to_string(),
            ));
        }
        Ok(())
    }
}

/// Execution outcome for one case inside a `SuiteRunReport`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuiteCaseResult {
    pub case: Case,
    pub passed: bool,
    pub observed_status: ProofStatus,
    pub reason: String,
    pub provenance: Option<CaseProvenance>,
    pub verdict: Option<TargetVerdict>,
}

/// Per-area coverage accounting inside a `SuiteRunReport`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AreaCoverage {
    pub positive_passed: usize,
    pub positive_total: usize,
    pub negative_passed: usize,
    pub negative_total: usize,
    pub passed: bool,
}

/// Sealed report produced by executing a `Suite`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuiteRunReport {
    pub schema_version: u32,
    pub kind: String,
    pub suite: Suite,
    pub suite_fingerprint: String,
    pub passed: bool,
    pub progress: ProgressRecord,
    pub area_coverage: BTreeMap<String, AreaCoverage>,
    pub cases: Vec<SuiteCaseResult>,
    pub report_sha256: String,
}

impl SuiteRunReport {
    pub fn compute_sha256(&self) -> Result<String, VerifyError> {
        let mut copy = self.clone();
        copy.report_sha256.clear();
        Ok(canonical_json_sha256(&copy)?)
    }

    pub fn verify_integrity(&self) -> Result<(), VerifyError> {
        if self.schema_version != 1 || self.kind != "source-proof-suite" {
            return Err(VerifyError::Suite(
                "invalid SuiteRunReport schema_version or kind".to_string(),
            ));
        }
        if self.progress.discharged_by_safety || self.progress.outcome != ProofStatus::Unproved {
            return Err(VerifyError::SafetyCannotDischargeProgress);
        }
        if self.suite.fingerprint()? != self.suite_fingerprint {
            return Err(VerifyError::Suite(
                "SuiteRunReport suite_fingerprint mismatch".to_string(),
            ));
        }
        for c in &self.cases {
            if c.passed {
                let prov = c.provenance.as_ref().ok_or_else(|| {
                    VerifyError::Suite(format!("passed case `{}` missing provenance", c.case.name))
                })?;
                prov.verify_integrity()?;
                if prov.source_dirty {
                    return Err(VerifyError::Suite(format!(
                        "passed case `{}` cannot bind a dirty working tree",
                        c.case.name
                    )));
                }
            }
        }
        let expected = self.compute_sha256()?;
        if self.report_sha256 != expected {
            return Err(VerifyError::Suite(
                "SuiteRunReport report_sha256 mismatch".to_string(),
            ));
        }
        Ok(())
    }
}

/// Declarative suite runner executing fresh verification through `VerificationEngine`.
pub struct SuiteRunner;

impl SuiteRunner {
    /// Execute every case in `suite` freshly through `engine`, checking provenance
    /// integrity, expected positive/negative outcomes, and per-area coverage.
    pub fn run<E: AnTTExecutor>(
        suite: &Suite,
        engine: &VerificationEngine<E>,
        targets: &BTreeMap<(String, String), VerificationTarget>,
        provenances: &BTreeMap<(String, String), CaseProvenance>,
    ) -> Result<SuiteRunReport, VerifyError> {
        suite.validate()?;
        let mut results = Vec::with_capacity(suite.cases.len());

        for case in &suite.cases {
            let key = (case.profile_id.clone(), case.target_id.clone());
            let Some(target) = targets.get(&key) else {
                results.push(SuiteCaseResult {
                    case: case.clone(),
                    passed: false,
                    observed_status: ProofStatus::Unproved,
                    reason: "target was not freshly supplied for suite case".to_string(),
                    provenance: None,
                    verdict: None,
                });
                continue;
            };
            let Some(prov) = provenances.get(&key) else {
                results.push(SuiteCaseResult {
                    case: case.clone(),
                    passed: false,
                    observed_status: ProofStatus::Unproved,
                    reason: "missing 6-axis provenance binding for suite case".to_string(),
                    provenance: None,
                    verdict: None,
                });
                continue;
            };

            if let Err(err) = prov.verify_integrity() {
                results.push(SuiteCaseResult {
                    case: case.clone(),
                    passed: false,
                    observed_status: ProofStatus::ToolError,
                    reason: format!("invalid provenance: {err}"),
                    provenance: Some(prov.clone()),
                    verdict: None,
                });
                continue;
            }
            if prov.source_dirty {
                results.push(SuiteCaseResult {
                    case: case.clone(),
                    passed: false,
                    observed_status: ProofStatus::Unproved,
                    reason: "dirty working tree cannot satisfy a source-linked suite".to_string(),
                    provenance: Some(prov.clone()),
                    verdict: None,
                });
                continue;
            }

            let mut expected_assump = case.external_assumptions.clone();
            expected_assump.sort();
            let mut actual_assump = prov.external_assumptions.clone();
            actual_assump.sort();
            if actual_assump != expected_assump {
                results.push(SuiteCaseResult {
                    case: case.clone(),
                    passed: false,
                    observed_status: ProofStatus::Unproved,
                    reason: "actual external assumptions differ from declared case boundary"
                        .to_string(),
                    provenance: Some(prov.clone()),
                    verdict: None,
                });
                continue;
            }

            let verdict = engine.verify_target(target)?;
            let expected_status = case.expected_outcome.to_proof_status();
            let matched = verdict.proof_status == expected_status;
            let reason = if matched {
                format!(
                    "fresh verified outcome `{}` matched declared case",
                    verdict.proof_status
                )
            } else {
                format!(
                    "observed outcome `{}` disagrees with expected `{expected_status}`",
                    verdict.proof_status
                )
            };

            results.push(SuiteCaseResult {
                case: case.clone(),
                passed: matched,
                observed_status: verdict.proof_status,
                reason,
                provenance: Some(prov.clone()),
                verdict: Some(verdict),
            });
        }

        let mut area_coverage = BTreeMap::new();
        for area in &suite.required_areas {
            let pos: Vec<&SuiteCaseResult> = results
                .iter()
                .filter(|r| {
                    r.case.areas.contains(area)
                        && r.case.expected_outcome != CaseExpectedOutcome::Violated
                })
                .collect();
            let neg: Vec<&SuiteCaseResult> = results
                .iter()
                .filter(|r| {
                    r.case.areas.contains(area)
                        && r.case.expected_outcome == CaseExpectedOutcome::Violated
                })
                .collect();
            let pos_passed = pos.iter().filter(|r| r.passed).count();
            let neg_passed = neg.iter().filter(|r| r.passed).count();
            let area_ok = !pos.is_empty()
                && pos_passed == pos.len()
                && neg_passed == neg.len()
                && (!suite.require_negative_per_area || !neg.is_empty());
            area_coverage.insert(
                area.clone(),
                AreaCoverage {
                    positive_passed: pos_passed,
                    positive_total: pos.len(),
                    negative_passed: neg_passed,
                    negative_total: neg.len(),
                    passed: area_ok,
                },
            );
        }

        let passed = results.iter().all(|r| r.passed) && area_coverage.values().all(|a| a.passed);
        let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;

        let mut report = SuiteRunReport {
            schema_version: 1,
            kind: "source-proof-suite".to_string(),
            suite: suite.clone(),
            suite_fingerprint: suite.fingerprint()?,
            passed,
            progress,
            area_coverage,
            cases: results,
            report_sha256: String::new(),
        };
        report.report_sha256 = report.compute_sha256()?;
        report.verify_integrity()?;
        Ok(report)
    }
}

/// Cargo Rust workspace suite metadata & runner (`suites/rust.py`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RustWorkspaceSuitePlan {
    pub manifest_path: PathBuf,
    pub workspace_members: Vec<String>,
    pub suite: Suite,
}

impl RustWorkspaceSuitePlan {
    /// Discover workspace members from a real `Cargo.toml` manifest and bind a Rust `Suite`.
    pub fn from_manifest(manifest_path: &Path, suite: Suite) -> Result<Self, VerifyError> {
        if suite.language != SuiteLanguage::Rust {
            return Err(VerifyError::Suite(
                "RustWorkspaceSuitePlan requires SuiteLanguage::Rust".to_string(),
            ));
        }
        suite.validate()?;
        let content = std::fs::read_to_string(manifest_path)?;
        let mut members = Vec::new();
        let mut in_members = false;
        for line in content.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("members") && trimmed.contains('[') {
                in_members = true;
            }
            if in_members {
                for segment in trimmed.split('"').skip(1).step_by(2) {
                    if !segment.trim().is_empty() {
                        members.push(segment.to_string());
                    }
                }
                if trimmed.contains(']') {
                    in_members = false;
                }
            }
        }
        if members.is_empty() {
            // Single-crate Cargo.toml fallback: extract `[package] name`.
            for line in content.lines() {
                let trimmed = line.trim();
                if let Some(rest) = trimmed.strip_prefix("name") {
                    if let Some((_, rhs)) = rest.split_once('=') {
                        let pkg = rhs.trim().trim_matches('"');
                        if !pkg.is_empty() {
                            members.push(pkg.to_string());
                            break;
                        }
                    }
                }
            }
        }
        Ok(Self {
            manifest_path: manifest_path.to_path_buf(),
            workspace_members: members,
            suite,
        })
    }

    pub fn run<E: AnTTExecutor>(
        &self,
        engine: &VerificationEngine<E>,
        targets: &BTreeMap<(String, String), VerificationTarget>,
        provenances: &BTreeMap<(String, String), CaseProvenance>,
    ) -> Result<SuiteRunReport, VerifyError> {
        SuiteRunner::run(&self.suite, engine, targets, provenances)
    }
}

/// 6-axis provenance invalidation diff between two `SuiteRunReport`s.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InvalidationDiff {
    pub suite_invalidations: Vec<String>,
    pub reusable_cases: Vec<String>,
    pub invalidated_cases: BTreeMap<String, Vec<String>>,
    pub invalidated_axes: Vec<InvalidationAxis>,
    pub case_invalidated_axes: BTreeMap<String, Vec<InvalidationAxis>>,
    pub stale_reuse_refused: bool,
    pub all_valid: bool,
}

/// Compare two `SuiteRunReport`s across all 6 provenance axes (`source`, `contracts`,
/// `dependencies`, `model`, `profile`, `toolchain`) and refuse stale reuse.
pub fn compute_invalidated_cases(
    previous: &SuiteRunReport,
    current: &SuiteRunReport,
) -> Result<InvalidationDiff, VerifyError> {
    previous.verify_integrity()?;
    current.verify_integrity()?;

    let mut suite_invalidations = Vec::new();
    if previous.suite_fingerprint != current.suite_fingerprint {
        suite_invalidations.push("suite_plan_changed".to_string());
    }

    let prev_map: BTreeMap<&str, &SuiteCaseResult> = previous
        .cases
        .iter()
        .map(|c| (c.case.name.as_str(), c))
        .collect();
    let curr_map: BTreeMap<&str, &SuiteCaseResult> = current
        .cases
        .iter()
        .map(|c| (c.case.name.as_str(), c))
        .collect();

    let all_names: BTreeSet<&str> = prev_map.keys().chain(curr_map.keys()).copied().collect();
    let mut reusable_cases = Vec::new();
    let mut invalidated_cases = BTreeMap::new();
    let mut case_invalidated_axes = BTreeMap::new();
    let mut agg_axes: BTreeSet<InvalidationAxis> = BTreeSet::new();

    for name in all_names {
        let mut reasons = Vec::new();
        let mut axes = BTreeSet::new();
        match (prev_map.get(name), curr_map.get(name)) {
            (None, Some(_)) => reasons.push("case_added".to_string()),
            (Some(_), None) => reasons.push("case_removed".to_string()),
            (Some(p), Some(c)) => {
                if p.case != c.case {
                    reasons.push("case_definition_changed".to_string());
                }
                if !p.passed || !c.passed {
                    reasons.push("case_not_passed".to_string());
                }
                match (&p.provenance, &c.provenance) {
                    (Some(pp), Some(cp)) => {
                        if pp.source_revision != cp.source_revision {
                            reasons.push("source_revision_changed".to_string());
                            axes.insert(InvalidationAxis::Source);
                        }
                        if pp.source_dirty != cp.source_dirty {
                            reasons.push("source_dirty_changed".to_string());
                            axes.insert(InvalidationAxis::Source);
                        }
                        if pp.source_sha256 != cp.source_sha256 {
                            reasons.push("source_changed".to_string());
                            axes.insert(InvalidationAxis::Source);
                        }
                        if pp.contracts_sha256 != cp.contracts_sha256 {
                            reasons.push("contracts_changed".to_string());
                            axes.insert(InvalidationAxis::Contracts);
                        }
                        if pp.external_assumptions != cp.external_assumptions {
                            reasons.push("external_assumptions_changed".to_string());
                            axes.insert(InvalidationAxis::Contracts);
                        }
                        if pp.dependencies_sha256 != cp.dependencies_sha256 {
                            reasons.push("dependencies_changed".to_string());
                            axes.insert(InvalidationAxis::Dependencies);
                        }
                        if pp.model_sha256 != cp.model_sha256 {
                            reasons.push("model_changed".to_string());
                            axes.insert(InvalidationAxis::Model);
                        }
                        if pp.profile_sha256 != cp.profile_sha256 {
                            reasons.push("profile_changed".to_string());
                            axes.insert(InvalidationAxis::Profile);
                        }
                        if pp.toolchain_sha256 != cp.toolchain_sha256 {
                            reasons.push("toolchain_changed".to_string());
                            axes.insert(InvalidationAxis::Toolchain);
                        }
                    }
                    _ => reasons.push("missing_provenance".to_string()),
                }
            }
            (None, None) => unreachable!(),
        }

        if reasons.is_empty() {
            reusable_cases.push(name.to_string());
        } else {
            reasons.sort();
            reasons.dedup();
            let ordered_axes: Vec<InvalidationAxis> = InvalidationAxis::ALL
                .iter()
                .copied()
                .filter(|a| axes.contains(a))
                .collect();
            agg_axes.extend(&ordered_axes);
            invalidated_cases.insert(name.to_string(), reasons);
            case_invalidated_axes.insert(name.to_string(), ordered_axes);
        }
    }

    let invalidated_axes: Vec<InvalidationAxis> = InvalidationAxis::ALL
        .iter()
        .copied()
        .filter(|a| agg_axes.contains(a))
        .collect();
    let stale_reuse_refused = !invalidated_cases.is_empty() || !suite_invalidations.is_empty();

    Ok(InvalidationDiff {
        suite_invalidations,
        reusable_cases,
        invalidated_cases,
        invalidated_axes,
        case_invalidated_axes,
        stale_reuse_refused,
        all_valid: !stale_reuse_refused,
    })
}

/// Fail closed when attempting to reuse stale proof evidence across any changed axis.
pub fn assert_no_stale_reuse(
    previous: &SuiteRunReport,
    current: &SuiteRunReport,
    case_name: Option<&str>,
) -> Result<InvalidationDiff, VerifyError> {
    let diff = compute_invalidated_cases(previous, current)?;
    match case_name {
        None => {
            if !diff.all_valid {
                let axes: Vec<&str> = diff.invalidated_axes.iter().map(|a| a.as_str()).collect();
                return Err(VerifyError::Suite(format!(
                    "refused stale evidence reuse: invalidated axes=[{}]",
                    axes.join(", ")
                )));
            }
            Ok(diff)
        }
        Some(name) => {
            if !diff.reusable_cases.iter().any(|c| c == name) {
                let axes = diff
                    .case_invalidated_axes
                    .get(name)
                    .map(|v| {
                        v.iter()
                            .map(|a| a.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    })
                    .unwrap_or_default();
                return Err(VerifyError::Suite(format!(
                    "refused stale evidence reuse for case `{name}`: axes=[{axes}]"
                )));
            }
            Ok(diff)
        }
    }
}
