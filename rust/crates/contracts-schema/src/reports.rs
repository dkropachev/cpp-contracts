//! Unified native Rust `schema_version = 1` report envelope, fail-closed
//! validator, and conservative cross-stage report combiner (`combine_reports`).
//!
//! Enforces strict epistemic invariants across all 28 active report & assessment
//! kinds without legacy multi-version schema sprawl:
//! - Single `schema_version = 1` native Rust envelope (`#[serde(deny_unknown_fields)]`).
//! - Strict stage separation: annotation readiness, inventories, scaffolds, lint,
//!   and differential/runtime traces can NEVER promote `overall_outcome` to `Proved`.
//! - Strict safety/progress separation: `progress.discharged_by_safety` is ALWAYS
//!   `false` at both envelope and payload level.
//! - Cross-stage `source_revision` consistency enforced fail-closed.
//! - Worst-case lattice outcome downgrading (`ToolError < Violated < Unsupported
//!   < Unproved < Unexamined < Conditional < Proved`).

use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::fmt;

use crate::canonical::{canonical_json_sha256, is_valid_sha256_hex};
use crate::error::SchemaError;
use crate::status::{BoundaryVerdict, ProgressRecord, ProofStatus};

/// Single native Rust report schema version (zero legacy multi-version sprawl).
pub const REPORT_SCHEMA_VERSION: u32 = 1;

/// Kind identifier for combined cross-stage reports.
pub const COMBINED_REPORT_KIND: &str = "combined-contract-report";

/// Epistemic limits always attached to combined reports.
pub const REPORT_LIMITS: &[&str] = &[
    "annotation readiness and coverage are strictly separate from proof outcomes",
    "safety verification does not discharge progress or termination",
    "differential and runtime traces do not certify correspondence or proof status",
    "unexamined profiles have no completeness or proof claim",
    "combining historical reports does not revalidate current source",
];

/// Closed vocabulary of all 28 active native report & assessment kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ReportKind {
    SourceInventory,
    ContractScaffold,
    ContractLint,
    AnnotationCoverage,
    CheckedVerification,
    SourceContractAssessment,
    VerificationIr,
    CiBaseline,
    CiTestExecution,
    SourceSuitePlan,
    SourceProofSuite,
    ProofResourcePreflight,
    DurableInventoryReference,
    SharedVerificationInput,
    SharedVerificationReport,
    IncrementalVerificationIndex,
    VerificationReplayBundle,
    ReplayVerificationReport,
    IncrementalEquivalenceReport,
    CompleteCoverageGateReport,
    RustFunctionInventory,
    RustProofSuite,
    RustWorkspaceCoverage,
    AsyncEntryAssessment,
    AsyncSuiteAssessment,
    PreservationEvidenceSummary,
    PreservationToCodegenBridge,
    AbiLinkingBoundaryAssessment,
}

impl ReportKind {
    /// All 28 active report kinds in canonical order.
    pub const ALL: &'static [ReportKind] = &[
        Self::SourceInventory,
        Self::ContractScaffold,
        Self::ContractLint,
        Self::AnnotationCoverage,
        Self::CheckedVerification,
        Self::SourceContractAssessment,
        Self::VerificationIr,
        Self::CiBaseline,
        Self::CiTestExecution,
        Self::SourceSuitePlan,
        Self::SourceProofSuite,
        Self::ProofResourcePreflight,
        Self::DurableInventoryReference,
        Self::SharedVerificationInput,
        Self::SharedVerificationReport,
        Self::IncrementalVerificationIndex,
        Self::VerificationReplayBundle,
        Self::ReplayVerificationReport,
        Self::IncrementalEquivalenceReport,
        Self::CompleteCoverageGateReport,
        Self::RustFunctionInventory,
        Self::RustProofSuite,
        Self::RustWorkspaceCoverage,
        Self::AsyncEntryAssessment,
        Self::AsyncSuiteAssessment,
        Self::PreservationEvidenceSummary,
        Self::PreservationToCodegenBridge,
        Self::AbiLinkingBoundaryAssessment,
    ];

    /// Canonical kebab-case string representation.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SourceInventory => "source-inventory",
            Self::ContractScaffold => "contract-scaffold",
            Self::ContractLint => "contract-lint",
            Self::AnnotationCoverage => "annotation-coverage",
            Self::CheckedVerification => "checked-verification",
            Self::SourceContractAssessment => "source-contract-assessment",
            Self::VerificationIr => "verification-ir",
            Self::CiBaseline => "ci-baseline",
            Self::CiTestExecution => "ci-test-execution",
            Self::SourceSuitePlan => "source-suite-plan",
            Self::SourceProofSuite => "source-proof-suite",
            Self::ProofResourcePreflight => "proof-resource-preflight",
            Self::DurableInventoryReference => "durable-inventory-reference",
            Self::SharedVerificationInput => "shared-verification-input",
            Self::SharedVerificationReport => "shared-verification-report",
            Self::IncrementalVerificationIndex => "incremental-verification-index",
            Self::VerificationReplayBundle => "verification-replay-bundle",
            Self::ReplayVerificationReport => "replay-verification-report",
            Self::IncrementalEquivalenceReport => "incremental-equivalence-report",
            Self::CompleteCoverageGateReport => "complete-coverage-gate-report",
            Self::RustFunctionInventory => "rust-function-inventory",
            Self::RustProofSuite => "rust-proof-suite",
            Self::RustWorkspaceCoverage => "rust-workspace-coverage",
            Self::AsyncEntryAssessment => "async-entry-assessment",
            Self::AsyncSuiteAssessment => "async-suite-assessment",
            Self::PreservationEvidenceSummary => "preservation-evidence-summary",
            Self::PreservationToCodegenBridge => "preservation-to-codegen-bridge",
            Self::AbiLinkingBoundaryAssessment => "abi-linking-boundary-assessment",
        }
    }

    /// Parse a canonical kebab-case report kind string.
    pub fn parse(s: &str) -> Option<Self> {
        Self::ALL.iter().copied().find(|k| k.as_str() == s)
    }

    /// True if this kind carries genuine checked proof verdicts that may
    /// establish `Conditional` or `Proved` outcomes.
    pub const fn is_proof_kind(self) -> bool {
        matches!(
            self,
            Self::CheckedVerification
                | Self::SourceContractAssessment
                | Self::SourceProofSuite
                | Self::SharedVerificationReport
                | Self::RustProofSuite
                | Self::CompleteCoverageGateReport
        )
    }

    /// True if this kind is a supplementary assessment that can downgrade
    /// `overall_outcome` during combination but can NEVER promote to `Proved`.
    pub const fn is_assessment_kind(self) -> bool {
        matches!(
            self,
            Self::AsyncEntryAssessment
                | Self::AsyncSuiteAssessment
                | Self::PreservationEvidenceSummary
                | Self::PreservationToCodegenBridge
                | Self::AbiLinkingBoundaryAssessment
        )
    }

    /// True if this kind is a non-proof metadata, inventory, coverage, scaffold,
    /// lint, or replay-packaging report that can NEVER establish `Proved` or `Conditional`.
    pub const fn is_non_proof_stage(self) -> bool {
        !self.is_proof_kind() && !self.is_assessment_kind()
    }
}

impl fmt::Display for ReportKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Deterministic provenance record attached to every `ReportEnvelope` and `CombinedReport`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReportProvenance {
    /// Non-empty producer/component identity (e.g. `"contracts-verify"`, `"contracts-gate"`).
    pub generator: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_revision: Option<String>,
    #[serde(default)]
    pub source_dirty: bool,
    #[serde(default)]
    pub declared_profiles: Vec<String>,
    #[serde(default)]
    pub examined_profiles: Vec<String>,
    #[serde(default)]
    pub unexamined_profiles: Vec<String>,
    #[serde(default)]
    pub trusted_components: Vec<String>,
    #[serde(default)]
    pub external_assumptions: Vec<String>,
    #[serde(default)]
    pub obligation_locations: Vec<String>,
}

impl ReportProvenance {
    /// Construct minimal valid provenance with the given non-empty generator identity.
    pub fn new(generator: impl Into<String>) -> Self {
        Self {
            generator: generator.into(),
            source_revision: None,
            source_dirty: false,
            declared_profiles: Vec::new(),
            examined_profiles: Vec::new(),
            unexamined_profiles: Vec::new(),
            trusted_components: Vec::new(),
            external_assumptions: Vec::new(),
            obligation_locations: Vec::new(),
        }
    }

    /// Fail-closed provenance validation.
    pub fn validate(&self) -> Result<(), SchemaError> {
        if self.generator.trim().is_empty() {
            return Err(SchemaError::Validation(
                "provenance.generator must be a non-empty string".to_string(),
            ));
        }
        if let Some(ref rev) = self.source_revision {
            if rev.trim().is_empty() {
                return Err(SchemaError::Validation(
                    "provenance.source_revision must not be empty when present".to_string(),
                ));
            }
        }
        for (field, items) in [
            ("provenance.declared_profiles", &self.declared_profiles),
            ("provenance.examined_profiles", &self.examined_profiles),
            ("provenance.unexamined_profiles", &self.unexamined_profiles),
            ("provenance.trusted_components", &self.trusted_components),
            ("provenance.external_assumptions", &self.external_assumptions),
            ("provenance.obligation_locations", &self.obligation_locations),
        ] {
            if items.iter().any(|s| s.trim().is_empty()) {
                return Err(SchemaError::Validation(format!(
                    "{field} must not contain empty or whitespace-only entries"
                )));
            }
        }
        let examined_set: BTreeSet<&str> =
            self.examined_profiles.iter().map(String::as_str).collect();
        for u in &self.unexamined_profiles {
            if examined_set.contains(u.as_str()) {
                return Err(SchemaError::Validation(format!(
                    "profile `{u}` cannot appear in both examined_profiles and unexamined_profiles"
                )));
            }
        }
        Ok(())
    }
}

/// Unified native Rust `schema_version = 1` report envelope.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReportEnvelope {
    pub schema_version: u32,
    pub kind: ReportKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_revision: Option<String>,
    pub provenance: ReportProvenance,
    pub outcome: BoundaryVerdict,
    pub progress: ProgressRecord,
    pub completed: bool,
    pub succeeded: bool,
    pub payload: Value,
}

impl ReportEnvelope {
    /// Construct and validate a new `schema_version = 1` report envelope fail-closed.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        kind: ReportKind,
        source_revision: Option<String>,
        provenance: ReportProvenance,
        outcome: BoundaryVerdict,
        progress: ProgressRecord,
        completed: bool,
        succeeded: bool,
        payload: Value,
    ) -> Result<Self, SchemaError> {
        let env = Self {
            schema_version: REPORT_SCHEMA_VERSION,
            kind,
            source_revision,
            provenance,
            outcome,
            progress,
            completed,
            succeeded,
            payload,
        };
        env.validate()?;
        Ok(env)
    }

    /// Return the effective non-empty `source_revision` (from envelope or provenance).
    pub fn effective_source_revision(&self) -> Option<&str> {
        self.source_revision
            .as_deref()
            .or(self.provenance.source_revision.as_deref())
    }

    /// Validate all structural, epistemic, stage-separation, progress-separation,
    /// and kind-specific invariants fail-closed.
    pub fn validate(&self) -> Result<(), SchemaError> {
        if self.schema_version != REPORT_SCHEMA_VERSION {
            return Err(SchemaError::Validation(format!(
                "unsupported report schema_version {} (only native schema_version={} is supported)",
                self.schema_version, REPORT_SCHEMA_VERSION
            )));
        }

        if let Some(ref rev) = self.source_revision {
            if rev.trim().is_empty() {
                return Err(SchemaError::Validation(
                    "source_revision must not be empty when present".to_string(),
                ));
            }
        }
        self.provenance.validate()?;

        if let (Some(env_rev), Some(prov_rev)) = (
            self.source_revision.as_deref(),
            self.provenance.source_revision.as_deref(),
        ) {
            if env_rev != prov_rev {
                return Err(SchemaError::Validation(format!(
                    "envelope source_revision `{env_rev}` disagrees with provenance.source_revision `{prov_rev}`"
                )));
            }
        }

        // Strict safety/progress separation on envelope progress record.
        self.progress.validate()?;
        if self.progress.outcome == ProofStatus::Proved {
            return Err(SchemaError::Validation(
                "progress.outcome cannot claim unconditional `proved`".to_string(),
            ));
        }

        // Completion / success / outcome consistency.
        if !self.completed && self.succeeded {
            return Err(SchemaError::Validation(
                "incomplete report (`completed=false`) cannot claim `succeeded=true`".to_string(),
            ));
        }
        if !self.completed
            && matches!(
                self.outcome,
                BoundaryVerdict::Proved
                    | BoundaryVerdict::Conditional
                    | BoundaryVerdict::NonCallable
                    | BoundaryVerdict::InterfaceContract
                    | BoundaryVerdict::AssumedBoundary
            )
        {
            return Err(SchemaError::Validation(format!(
                "incomplete report (`completed=false`) cannot claim `{}` outcome",
                self.outcome
            )));
        }
        if self.succeeded
            && matches!(
                self.outcome,
                BoundaryVerdict::Violated | BoundaryVerdict::ToolError
            )
        {
            return Err(SchemaError::Validation(format!(
                "report with outcome `{}` cannot claim `succeeded=true`",
                self.outcome
            )));
        }

        let payload_obj = self.payload.as_object().ok_or_else(|| {
            SchemaError::Validation("report payload must be a JSON object".to_string())
        })?;

        // Deep scan payload for illegal safety->progress promotion or trace promotion.
        reject_illegal_progress_promotion(&self.payload)?;
        reject_illegal_trace_promotion(&self.payload)?;

        // Kind-specific invariants across all 28 active kinds.
        self.validate_kind_invariants(payload_obj)?;

        Ok(())
    }

    fn validate_kind_invariants(
        &self,
        payload: &serde_json::Map<String, Value>,
    ) -> Result<(), SchemaError> {
        // 1. Non-proof stages can NEVER claim discharged verdicts!
        if self.kind.is_non_proof_stage() {
            if matches!(
                self.outcome,
                BoundaryVerdict::Proved
                    | BoundaryVerdict::Conditional
                    | BoundaryVerdict::NonCallable
                    | BoundaryVerdict::InterfaceContract
                    | BoundaryVerdict::AssumedBoundary
            ) {
                return Err(SchemaError::Validation(format!(
                    "non-proof report kind `{}` cannot claim `{}` outcome (annotation/metadata readiness is never a proof)",
                    self.kind, self.outcome
                )));
            }
            if let Some(ps) = payload.get("proof_status").and_then(Value::as_str) {
                if ps != "unproved" {
                    return Err(SchemaError::Validation(format!(
                        "non-proof report kind `{}` cannot set payload.proof_status={ps:?} (must be \"unproved\")",
                        self.kind
                    )));
                }
            }
        }

        match self.kind {
            ReportKind::AnnotationCoverage
            | ReportKind::ContractScaffold
            | ReportKind::ContractLint
            | ReportKind::SourceInventory
            | ReportKind::DurableInventoryReference
            | ReportKind::RustFunctionInventory
            | ReportKind::RustWorkspaceCoverage => {
                // Reject any function/contract entry inside payload trying to smuggle proof_status != unproved
                // or conflating `ready` with `proved`.
                for list_key in ["contracts", "functions", "profiles"] {
                    if let Some(items) = payload.get(list_key).and_then(Value::as_array) {
                        for item in items {
                            if let Some(ps) = item.get("proof_status").and_then(Value::as_str) {
                                if ps != "unproved" {
                                    return Err(SchemaError::Validation(format!(
                                        "{} entry in `{list_key}` cannot claim proof_status={ps:?}",
                                        self.kind
                                    )));
                                }
                            }
                            if let Some(st) = item.get("status").and_then(Value::as_str) {
                                if st == "proved" {
                                    return Err(SchemaError::Validation(format!(
                                        "{} entry in `{list_key}` cannot claim status=\"proved\"",
                                        self.kind
                                    )));
                                }
                            }
                        }
                    }
                }
            }

            ReportKind::VerificationIr => {
                // Reject legacy multi-version IR payloads (v2/v4/v5/v6).
                if let Some(ver) = payload.get("schema_version") {
                    if ver.as_u64() != Some(REPORT_SCHEMA_VERSION as u64) {
                        return Err(SchemaError::Validation(format!(
                            "verification-ir payload must use native schema_version={} (legacy IR versions are rejected)",
                            REPORT_SCHEMA_VERSION
                        )));
                    }
                }
                if let Some(sem) = payload.get("semantics") {
                    if sem.as_str().map(str::trim).unwrap_or("").is_empty() {
                        return Err(SchemaError::Validation(
                            "verification-ir payload.semantics must be a non-empty string"
                                .to_string(),
                        ));
                    }
                }
            }

            ReportKind::VerificationReplayBundle => {
                if let Some(sha) = payload.get("bundle_sha256") {
                    let s = sha.as_str().ok_or_else(|| {
                        SchemaError::Validation(
                            "verification-replay-bundle payload.bundle_sha256 must be a string"
                                .to_string(),
                        )
                    })?;
                    if !is_valid_sha256_hex(s) {
                        return Err(SchemaError::Validation(format!(
                            "verification-replay-bundle payload.bundle_sha256 `{s}` is not a valid 64-hex SHA-256"
                        )));
                    }
                }
            }

            ReportKind::PreservationToCodegenBridge => {
                if !matches!(
                    self.outcome,
                    BoundaryVerdict::Unproved
                        | BoundaryVerdict::Unsupported
                        | BoundaryVerdict::ToolError
                ) {
                    return Err(SchemaError::Validation(format!(
                        "preservation-to-codegen-bridge cannot claim `{}` outcome (only unproved/unsupported/tool-error allowed)",
                        self.outcome
                    )));
                }
            }

            ReportKind::AbiLinkingBoundaryAssessment => {
                if !matches!(
                    self.outcome,
                    BoundaryVerdict::Conditional
                        | BoundaryVerdict::Unproved
                        | BoundaryVerdict::Unsupported
                        | BoundaryVerdict::ToolError
                ) {
                    return Err(SchemaError::Validation(format!(
                        "abi-linking-boundary-assessment cannot claim `{}` outcome",
                        self.outcome
                    )));
                }
                if let Some(up) = payload.get("unconditional_proved") {
                    if up.as_bool() != Some(false) {
                        return Err(SchemaError::Validation(
                            "abi-linking-boundary-assessment cannot claim unconditional_proved=true"
                                .to_string(),
                        ));
                    }
                }
            }

            ReportKind::PreservationEvidenceSummary => {
                if self.outcome == BoundaryVerdict::Proved {
                    return Err(SchemaError::Validation(
                        "preservation-evidence-summary cannot claim unconditional `proved`"
                            .to_string(),
                    ));
                }
                if payload.get("propagates_unsupported").and_then(Value::as_bool) == Some(true)
                    && self.outcome == BoundaryVerdict::Conditional
                {
                    return Err(SchemaError::Validation(
                        "preservation-evidence-summary with propagates_unsupported=true cannot claim `conditional`"
                            .to_string(),
                    ));
                }
            }

            ReportKind::AsyncEntryAssessment | ReportKind::AsyncSuiteAssessment => {
                if self.outcome == BoundaryVerdict::Proved {
                    return Err(SchemaError::Validation(format!(
                        "{} cannot promote to unconditional `proved`",
                        self.kind
                    )));
                }
            }

            ReportKind::CheckedVerification
            | ReportKind::SourceContractAssessment
            | ReportKind::SourceProofSuite
            | ReportKind::SharedVerificationReport
            | ReportKind::RustProofSuite
            | ReportKind::CompleteCoverageGateReport => {
                if self.outcome == BoundaryVerdict::Proved {
                    if !self.provenance.external_assumptions.is_empty() {
                        return Err(SchemaError::Validation(format!(
                            "{} cannot claim unconditional `proved` while provenance.external_assumptions is non-empty",
                            self.kind
                        )));
                    }
                    if !self.provenance.unexamined_profiles.is_empty() {
                        return Err(SchemaError::Validation(format!(
                            "{} cannot claim unconditional `proved` while provenance.unexamined_profiles is non-empty",
                            self.kind
                        )));
                    }
                }
                if self.kind == ReportKind::CompleteCoverageGateReport
                    && payload
                        .get("unconditional_proved")
                        .and_then(Value::as_bool)
                        == Some(true)
                    && (self.outcome != BoundaryVerdict::Proved
                        || !self.completed
                        || !self.succeeded
                        || !self.provenance.external_assumptions.is_empty()
                        || !self.provenance.unexamined_profiles.is_empty())
                {
                    return Err(SchemaError::Validation(
                        "complete-coverage-gate-report claiming unconditional_proved=true requires outcome=proved, completed=true, succeeded=true, zero assumptions, and zero unexamined profiles"
                            .to_string(),
                    ));
                }
                // Reject pending annotations promoted to proved/conditional inside payload targets/functions/cases.
                reject_pending_promoted_in_payload(&self.payload)?;
            }

            ReportKind::CiBaseline
            | ReportKind::CiTestExecution
            | ReportKind::SourceSuitePlan
            | ReportKind::ProofResourcePreflight
            | ReportKind::SharedVerificationInput
            | ReportKind::IncrementalVerificationIndex
            | ReportKind::ReplayVerificationReport
            | ReportKind::IncrementalEquivalenceReport => {}
        }

        Ok(())
    }
}

fn reject_illegal_progress_promotion(value: &Value) -> Result<(), SchemaError> {
    match value {
        Value::Object(map) => {
            for key in ["discharged_by_safety", "discharged_by_safety_suite"] {
                if map.get(key).and_then(Value::as_bool) == Some(true) {
                    return Err(SchemaError::Validation(format!(
                        "safety verification cannot discharge progress (`{key}` must be false)"
                    )));
                }
            }
            for child in map.values() {
                reject_illegal_progress_promotion(child)?;
            }
        }
        Value::Array(items) => {
            for item in items {
                reject_illegal_progress_promotion(item)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn reject_illegal_trace_promotion(value: &Value) -> Result<(), SchemaError> {
    match value {
        Value::Object(map) => {
            for trace_key in ["differential_traces", "trace_supplement", "trace_audit"] {
                if let Some(Value::Object(trace_obj)) = map.get(trace_key) {
                    if trace_obj
                        .get("certifies_correspondence")
                        .and_then(Value::as_bool)
                        == Some(true)
                    {
                        return Err(SchemaError::Validation(format!(
                            "`{trace_key}` cannot set certifies_correspondence=true"
                        )));
                    }
                    if let Some(ps) = trace_obj.get("proof_status").and_then(Value::as_str) {
                        if ps != "unproved" {
                            return Err(SchemaError::Validation(format!(
                                "`{trace_key}` cannot claim proof_status={ps:?} (differential/runtime traces never promote proof status)"
                            )));
                        }
                    }
                }
            }
            for child in map.values() {
                reject_illegal_trace_promotion(child)?;
            }
        }
        Value::Array(items) => {
            for item in items {
                reject_illegal_trace_promotion(item)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn reject_pending_promoted_in_payload(value: &Value) -> Result<(), SchemaError> {
    match value {
        Value::Object(map) => {
            let ann = map.get("annotation_status").and_then(Value::as_str);
            let out = map
                .get("outcome")
                .or_else(|| map.get("proof_status"))
                .and_then(Value::as_str);
            if ann == Some("pending")
                && matches!(
                    out,
                    Some(
                        "proved"
                            | "conditional"
                            | "non-callable"
                            | "interface-contract"
                            | "assumed-boundary"
                    )
                )
            {
                return Err(SchemaError::Validation(format!(
                    "pending annotation cannot be promoted to `{}`",
                    out.unwrap_or("")
                )));
            }
            for child in map.values() {
                reject_pending_promoted_in_payload(child)?;
            }
        }
        Value::Array(items) => {
            for item in items {
                reject_pending_promoted_in_payload(item)?;
            }
        }
        _ => {}
    }
    Ok(())
}

/// Validate a raw JSON value as a strict native Rust `schema_version = 1` `ReportEnvelope`.
pub fn validate_report_value(value: &Value) -> Result<ReportEnvelope, SchemaError> {
    validate_report(Cow::Borrowed(value))
}

fn validate_report(value: Cow<'_, Value>) -> Result<ReportEnvelope, SchemaError> {
    let obj = value
        .as_object()
        .ok_or_else(|| SchemaError::Validation("report must be a JSON object".to_string()))?;

    // Explicitly check schema_version as an exact integer before serde to produce
    // crisp fail-closed diagnostics for legacy v2/v4/v5/v6 or boolean values.
    match obj.get("schema_version") {
        Some(Value::Number(n)) if n.as_u64() == Some(REPORT_SCHEMA_VERSION as u64) => {}
        Some(other) => {
            return Err(SchemaError::Validation(format!(
                "unsupported report schema_version {other} (only native schema_version={REPORT_SCHEMA_VERSION} is supported)"
            )));
        }
        None => {
            return Err(SchemaError::Validation(
                "report is missing required `schema_version` field".to_string(),
            ));
        }
    }

    let envelope: ReportEnvelope = serde_json::from_value(value.into_owned()).map_err(|e| {
        SchemaError::Validation(format!("invalid native report envelope schema: {e}"))
    })?;
    envelope.validate()?;
    Ok(envelope)
}

/// Conservative worst-case outcome lattice rank (lower rank = worse outcome).
///
/// Order: `ToolError < Violated < Unsupported < Unproved < Unexamined < AssumedBoundary < Conditional < Proved < NonCallable/InterfaceContract`.
pub const fn outcome_rank(v: BoundaryVerdict) -> u8 {
    match v {
        BoundaryVerdict::ToolError => 0,
        BoundaryVerdict::Violated => 1,
        BoundaryVerdict::Unsupported => 2,
        BoundaryVerdict::Unproved => 3,
        BoundaryVerdict::Unexamined => 4,
        BoundaryVerdict::AssumedBoundary => 5,
        BoundaryVerdict::Conditional => 6,
        BoundaryVerdict::Proved => 7,
        BoundaryVerdict::NonCallable | BoundaryVerdict::InterfaceContract => 8,
    }
}

/// Conservatively downgrade two outcomes using the worst-case lattice.
pub const fn downgrade_outcome(a: BoundaryVerdict, b: BoundaryVerdict) -> BoundaryVerdict {
    if outcome_rank(a) <= outcome_rank(b) {
        a
    } else {
        b
    }
}

/// Consolidated cross-stage report produced by `combine_reports`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CombinedReport {
    pub schema_version: u32,
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_revision: Option<String>,
    pub provenance: ReportProvenance,
    pub overall_outcome: BoundaryVerdict,
    pub progress: ProgressRecord,
    pub completed: bool,
    pub succeeded: bool,
    pub report_count: usize,
    pub report_kinds: Vec<ReportKind>,
    pub reports: Vec<ReportEnvelope>,
    pub limits: Vec<String>,
    pub report_sha256: String,
}

#[derive(Serialize)]
struct CombinedReportHashBody<'a> {
    completed: bool,
    kind: &'a str,
    limits: &'a [String],
    overall_outcome: BoundaryVerdict,
    progress: &'a ProgressRecord,
    provenance: &'a ReportProvenance,
    report_count: usize,
    report_kinds: &'a [ReportKind],
    reports: &'a [ReportEnvelope],
    schema_version: u32,
    source_revision: Option<&'a str>,
    succeeded: bool,
}

/// Accumulate reports in input order without exposing mutable validated envelopes.
pub struct ReportBatch {
    envelopes: Vec<ReportEnvelope>,
}

impl ReportBatch {
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            envelopes: Vec::with_capacity(capacity),
        }
    }

    /// Validate immediately so callers can attach the failing input's path.
    pub fn push(&mut self, raw: Cow<'_, Value>) -> Result<(), SchemaError> {
        self.envelopes.push(validate_report(raw)?);
        Ok(())
    }

    /// Validate and push an already-constructed `ReportEnvelope` without
    /// round-tripping through `serde_json::Value`.
    pub fn push_envelope(&mut self, envelope: ReportEnvelope) -> Result<(), SchemaError> {
        envelope.validate()?;
        self.envelopes.push(envelope);
        Ok(())
    }

    /// Apply cross-stage checks and aggregate all successfully added reports.
    pub fn finish(self) -> Result<CombinedReport, SchemaError> {
        combine_validated(self.envelopes)
    }
}

/// Validate and combine multiple native `schema_version = 1` reports fail-closed.
///
/// Guarantees:
/// 1. Requires at least one valid `ReportEnvelope`.
/// 2. Enforces strict cross-stage `source_revision` consistency (rejects mismatched revisions).
/// 3. Aggregates provenance deterministically (sorted, deduplicated sets).
/// 4. Applies conservative worst-case outcome downgrading across stages.
/// 5. Enforces strict non-promotion: annotation coverage, non-proof stages,
///    safety proofs, and differential/runtime traces can NEVER promote
///    `overall_outcome` to `Proved` or discharge progress!
pub fn combine_reports(reports: &[Value]) -> Result<CombinedReport, SchemaError> {
    let mut batch = ReportBatch::with_capacity(reports.len());
    for raw in reports {
        batch.push(Cow::Borrowed(raw))?;
    }
    batch.finish()
}

fn combine_validated(envelopes: Vec<ReportEnvelope>) -> Result<CombinedReport, SchemaError> {
    if envelopes.is_empty() {
        return Err(SchemaError::Validation(
            "combine_reports requires at least one report".to_string(),
        ));
    }

    // 1. Cross-stage `source_revision` consistency check (ignore None; reject >1 distinct values).
    let mut revisions: BTreeSet<String> = BTreeSet::new();
    for env in &envelopes {
        if let Some(rev) = env.effective_source_revision() {
            revisions.insert(rev.to_string());
        }
    }
    if revisions.len() > 1 {
        let joined = revisions.into_iter().collect::<Vec<_>>().join(", ");
        return Err(SchemaError::Validation(format!(
            "combined reports disagree on source_revision: {joined}"
        )));
    }
    let source_revision = revisions.into_iter().next();

    // 2. Deterministic provenance aggregation.
    let mut generators: BTreeSet<String> = BTreeSet::new();
    let mut declared_profiles: BTreeSet<String> = BTreeSet::new();
    let mut examined_profiles: BTreeSet<String> = BTreeSet::new();
    let mut unexamined_profiles: BTreeSet<String> = BTreeSet::new();
    let mut trusted_components: BTreeSet<String> = BTreeSet::new();
    let mut external_assumptions: BTreeSet<String> = BTreeSet::new();
    let mut obligation_locations: BTreeSet<String> = BTreeSet::new();
    let mut progress_premises: BTreeSet<String> = BTreeSet::new();
    let mut source_dirty = false;

    for env in &envelopes {
        generators.insert(env.provenance.generator.clone());
        if env.provenance.source_dirty {
            source_dirty = true;
        }
        declared_profiles.extend(env.provenance.declared_profiles.iter().cloned());
        examined_profiles.extend(env.provenance.examined_profiles.iter().cloned());
        unexamined_profiles.extend(env.provenance.unexamined_profiles.iter().cloned());
        trusted_components.extend(env.provenance.trusted_components.iter().cloned());
        external_assumptions.extend(env.provenance.external_assumptions.iter().cloned());
        obligation_locations.extend(env.provenance.obligation_locations.iter().cloned());
        progress_premises.extend(env.progress.premises.iter().cloned());
    }
    // Any profile examined by at least one stage is removed from unexamined.
    for ex in &examined_profiles {
        unexamined_profiles.remove(ex);
    }
    // Any declared profile not examined is explicitly unexamined.
    for dec in &declared_profiles {
        if !examined_profiles.contains(dec) {
            unexamined_profiles.insert(dec.clone());
        }
    }

    let provenance = ReportProvenance {
        generator: generators.into_iter().collect::<Vec<_>>().join("+"),
        source_revision: source_revision.clone(),
        source_dirty,
        declared_profiles: declared_profiles.into_iter().collect(),
        examined_profiles: examined_profiles.into_iter().collect(),
        unexamined_profiles: unexamined_profiles.into_iter().collect(),
        trusted_components: trusted_components.into_iter().collect(),
        external_assumptions: external_assumptions.into_iter().collect(),
        obligation_locations: obligation_locations.into_iter().collect(),
    };

    // 3. Conservative outcome aggregation with strict non-promotion:
    //    - Only genuine proof-bearing reports can establish an outcome above `Unproved`.
    //    - If multiple proof reports exist, take the worst-case lattice minimum.
    //    - Assessment reports always downgrade (never promote).
    //    - Non-proof reports (e.g. annotation-coverage) NEVER promote, and if they failed
    //      (`!succeeded`, `!completed`, or `ToolError`/`Violated`/`Unsupported`/`Unexamined`),
    //      they conservatively downgrade `overall_outcome`.
    let proof_reports: Vec<&ReportEnvelope> =
        envelopes.iter().filter(|e| e.kind.is_proof_kind()).collect();

    let mut overall_outcome = if proof_reports.is_empty() {
        BoundaryVerdict::Unproved
    } else {
        proof_reports
            .iter()
            .fold(BoundaryVerdict::Proved, |acc, r| {
                downgrade_outcome(acc, r.outcome)
            })
    };

    for env in &envelopes {
        if env.kind.is_assessment_kind() {
            let candidate = if env.kind == ReportKind::PreservationEvidenceSummary {
                if env.outcome == BoundaryVerdict::ToolError {
                    BoundaryVerdict::ToolError
                } else if env
                    .payload
                    .get("propagates_unsupported")
                    .and_then(Value::as_bool)
                    == Some(true)
                    || env
                        .payload
                        .get("unsupported_constructs")
                        .and_then(Value::as_array)
                        .is_some_and(|a| !a.is_empty())
                {
                    BoundaryVerdict::Unsupported
                } else {
                    downgrade_outcome(env.outcome, BoundaryVerdict::Unproved)
                }
            } else {
                env.outcome
            };
            overall_outcome = downgrade_outcome(overall_outcome, candidate);
        } else if env.kind.is_non_proof_stage() {
            if !env.completed || !env.succeeded {
                overall_outcome = downgrade_outcome(overall_outcome, env.outcome);
                overall_outcome = downgrade_outcome(overall_outcome, BoundaryVerdict::Unproved);
            } else if matches!(
                env.outcome,
                BoundaryVerdict::ToolError
                    | BoundaryVerdict::Violated
                    | BoundaryVerdict::Unsupported
                    | BoundaryVerdict::Unexamined
            ) {
                overall_outcome = downgrade_outcome(overall_outcome, env.outcome);
            }
        }
    }

    // Active external assumptions cap `Proved` -> `Conditional`.
    if !provenance.external_assumptions.is_empty() && overall_outcome == BoundaryVerdict::Proved {
        overall_outcome = BoundaryVerdict::Conditional;
    }

    // Unexamined profiles block both `Proved` and `Conditional`.
    if !provenance.unexamined_profiles.is_empty() {
        overall_outcome = downgrade_outcome(overall_outcome, BoundaryVerdict::Unexamined);
    }

    // Safety proofs and traces NEVER discharge progress!
    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: progress_premises.into_iter().collect(),
    };

    let completed = envelopes.iter().all(|e| e.completed);
    let succeeded = completed
        && envelopes.iter().all(|e| e.succeeded)
        && !matches!(
            overall_outcome,
            BoundaryVerdict::ToolError | BoundaryVerdict::Violated
        );

    let report_kinds: Vec<ReportKind> = envelopes.iter().map(|e| e.kind).collect();
    let limits: Vec<String> = REPORT_LIMITS.iter().map(|s| (*s).to_string()).collect();

    let report_sha256 = canonical_json_sha256(&CombinedReportHashBody {
        completed,
        kind: COMBINED_REPORT_KIND,
        limits: &limits,
        overall_outcome,
        progress: &progress,
        provenance: &provenance,
        report_count: envelopes.len(),
        report_kinds: &report_kinds,
        reports: &envelopes,
        schema_version: REPORT_SCHEMA_VERSION,
        source_revision: source_revision.as_deref(),
        succeeded,
    })?;

    Ok(CombinedReport {
        schema_version: REPORT_SCHEMA_VERSION,
        kind: COMBINED_REPORT_KIND.to_string(),
        source_revision,
        provenance,
        overall_outcome,
        progress,
        completed,
        succeeded,
        report_count: envelopes.len(),
        report_kinds,
        reports: envelopes,
        limits,
        report_sha256,
    })
}
