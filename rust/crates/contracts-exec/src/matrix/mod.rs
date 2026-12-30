//! Complete 5-stage executable coverage matrix evaluator and dual-kernel AnTT
//! replay targeting `ExecutableMatrix.antt` (#210).
//!
//! Evaluates declared C++ (Seastar 6 profiles) and Rust (`dev`/`release` + stable
//! feature sets) matrices across all 5 ordered stages:
//!   1. `source_sidecar`       (Stage 1: Source/Sidecar)
//!   2. `source_verification`  (Stage 2: Source Verification)
//!   3. `llvm_ir`              (Stage 3: LLVM IR)
//!   4. `target_x86_64`        (Stage 4: x86-64)
//!   5. `concurrency_lowering` (Stage 5: Concurrency/Lowering)
//!
//! Enforces fail-closed:
//!   - Strict separation of `AnnotationStatus` (`ready`/`pending`) from `ProofStatus`
//!   - Continuous 5-stage cryptographic handoff chain & per-stage profile/feature binding
//!   - Clean vs incremental replay semantic equivalence
//!   - `#219` boundary non-promotion (`conditional` max; never `complete-proved` with boundaries)
//!   - `progress.discharged_by_safety == false` everywhere (including custom `Deserialize`)
//!   - Explicit `unobserved` / `unexamined` profile & excluded-extension accounting
//!   - Dual-kernel AnTT replay (`antt check` + `antt-core --kernel both`, zero axioms, zero holes).

use contracts_antt::{AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, sha256_bytes, AnnotationStatus, BoundaryVerdict,
    ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::ExecError;
use crate::library::find_exec_library;

/// Matrix schema version.
pub const MATRIX_SCHEMA_VERSION: u32 = 2;

/// Matrix receipt kind identifier.
pub const MATRIX_RECEIPT_KIND: &str = "checked-executable-matrix-evidence";

/// Declared Linux x86-64 Seastar build profiles.
pub const SEASTAR_DECLARED_PROFILES: [&str; 6] = [
    "c++23-dev",
    "c++23-debug",
    "c++23-release",
    "c++26-dev",
    "c++26-debug",
    "c++26-release",
];

/// Declared Linux x86-64 Rust build profiles.
pub const RUST_DECLARED_PROFILES: [&str; 2] = ["dev", "release"];

/// The 5 ordered executable assurance stages per matrix cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MatrixStageKind {
    SourceSidecar,
    SourceVerification,
    LlvmIr,
    TargetX86_64,
    ConcurrencyLowering,
    SourceAnchor,
    PilotSource,
    ExportedIr,
    DecodedObject,
    LinkedSelfCheck,
}

impl MatrixStageKind {
    pub fn evidence_kind(self) -> &'static str {
        match self {
            Self::SourceSidecar => "checked-source-sidecar",
            Self::SourceVerification => "checked-source-verification",
            Self::LlvmIr => "checked-llvm-ir-correspondence",
            Self::TargetX86_64 => "checked-x86-64-preservation",
            Self::ConcurrencyLowering => "checked-concurrency-lowering",
            Self::SourceAnchor => "pilot-source-anchor",
            Self::PilotSource => "pilot-source-binding",
            Self::ExportedIr => "pilot-llvm-export",
            Self::DecodedObject => "pilot-object-decoding",
            Self::LinkedSelfCheck => "pilot-linked-self-check",
        }
    }
}

/// Pilot checks describe the compiled sample only. They cannot satisfy the
/// stage requirements of a preservation matrix or yield CompleteProved.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MatrixScope {
    Preservation,
    CompiledPilot,
}

impl MatrixScope {
    pub fn stages(self) -> [MatrixStageKind; 5] {
        use MatrixStageKind::*;
        match self {
            Self::Preservation => [
                SourceSidecar,
                SourceVerification,
                LlvmIr,
                TargetX86_64,
                ConcurrencyLowering,
            ],
            Self::CompiledPilot => [
                SourceAnchor,
                PilotSource,
                ExportedIr,
                DecodedObject,
                LinkedSelfCheck,
            ],
        }
    }
}

/// Matrix-level verdict (matches `MatrixVerdict` in `ExecutableMatrix.antt`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MatrixVerdict {
    CompleteProved,
    CompleteConditional,
    Incomplete,
    Violated,
    Unsupported,
    ToolError,
}

impl MatrixVerdict {
    pub const fn to_antt_ctor(self) -> &'static str {
        match self {
            Self::CompleteProved => "v_complete_proved",
            Self::CompleteConditional => "v_complete_conditional",
            Self::Incomplete => "v_incomplete",
            Self::Violated => "v_violated",
            Self::Unsupported => "v_unsupported",
            Self::ToolError => "v_tool_error",
        }
    }
}

/// Repository flavor for declared profile matrix completeness checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MatrixRepoKind {
    Generic,
    Seastar,
    Rust,
}

impl MatrixRepoKind {
    pub fn default_declared_profiles(self) -> Vec<String> {
        match self {
            Self::Generic => vec!["default".into()],
            Self::Seastar => SEASTAR_DECLARED_PROFILES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            Self::Rust => RUST_DECLARED_PROFILES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
        }
    }
}

/// Per-stage evidence record bound to exact root/config/profile/feature and artifact digests.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MatrixStageEvidence {
    pub stage: MatrixStageKind,
    pub evidence_kind: String,
    pub outcome: ProofStatus,
    pub root_id: String,
    pub config_id: String,
    pub profile_id: String,
    pub feature_set: Vec<String>,
    pub in_digest: String,
    pub out_digest: String,
    pub receipt_valid: bool,
    pub axioms_none: bool,
    pub holes_zero: bool,
    pub progress: ProgressRecord,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MatrixStageEvidenceWire {
    stage: MatrixStageKind,
    evidence_kind: String,
    outcome: ProofStatus,
    root_id: String,
    config_id: String,
    profile_id: String,
    #[serde(default)]
    feature_set: Vec<String>,
    in_digest: String,
    out_digest: String,
    receipt_valid: bool,
    axioms_none: bool,
    holes_zero: bool,
    progress: ProgressRecord,
}

impl<'de> Deserialize<'de> for MatrixStageEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = MatrixStageEvidenceWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        Ok(Self {
            stage: raw.stage,
            evidence_kind: raw.evidence_kind,
            outcome: raw.outcome,
            root_id: raw.root_id,
            config_id: raw.config_id,
            profile_id: raw.profile_id,
            feature_set: raw.feature_set,
            in_digest: raw.in_digest,
            out_digest: raw.out_digest,
            receipt_valid: raw.receipt_valid,
            axioms_none: raw.axioms_none,
            holes_zero: raw.holes_zero,
            progress: raw.progress,
        })
    }
}

/// One cell `(root_id, config_id, profile_id)` in the 5-stage executable coverage matrix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MatrixCellSpec {
    pub cell_id: String,
    pub root_id: String,
    pub config_id: String,
    pub profile_id: String,
    #[serde(default)]
    pub feature_set: Vec<String>,
    pub annotation_status: AnnotationStatus,
    pub artifact_digest: String,
    pub declared_deps_digest: String,
    pub linked_deps_digest: String,
    pub required_symbols_count: u64,
    pub present_symbols_count: u64,
    pub unresolved_reloc_count: u64,
    pub resolved_reloc_count: u64,
    #[serde(default)]
    pub active_boundary_ids: Vec<String>,
    #[serde(default)]
    pub assumptions: Vec<String>,
    pub claimed_outcome: ProofStatus,
    pub stages: [MatrixStageEvidence; 5],
}

/// Explicit excluded-extension ledger entry (e.g. aarch64, unstable features).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExcludedExtensionEntry {
    pub id: String,
    pub category: String, // "architecture-extension" | "unstable-feature-extension"
    pub status: BoundaryVerdict,
    pub rationale: String,
}

/// Explicit `#219` boundary declaration attached to the matrix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MatrixBoundarySpec {
    pub boundary_id: String,
    pub verdict: BoundaryVerdict,
    pub enforced: bool,
    pub assumptions: Vec<String>,
}

/// Input specification for evaluating a complete 5-stage executable coverage matrix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecutableMatrixSpec {
    pub schema_version: u32,
    pub matrix_id: String,
    pub repo_kind: MatrixRepoKind,
    pub scope: MatrixScope,
    pub declared_profiles: Vec<String>,
    pub required_roots: Vec<String>,
    pub cells: Vec<MatrixCellSpec>,
    #[serde(default)]
    pub boundaries: Vec<MatrixBoundarySpec>,
    #[serde(default)]
    pub excluded_extensions: Vec<ExcludedExtensionEntry>,
}

/// Evaluated result for a single matrix cell.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EvaluatedMatrixCell {
    pub cell_id: String,
    pub root_id: String,
    pub config_id: String,
    pub profile_id: String,
    pub annotation_status: AnnotationStatus,
    pub claimed_outcome: ProofStatus,
    pub computed_outcome: ProofStatus,
    pub handoff_chain_ok: bool,
    pub config_binding_ok: bool,
    pub deps_ok: bool,
    pub symbols_relocs_ok: bool,
    pub stages_sound: bool,
    pub boundary_honest: bool,
    pub progress_separated: bool,
    pub violations: Vec<String>,
}

/// Complete evaluated 5-stage executable coverage matrix report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MatrixEvaluationReport {
    pub schema_version: u32,
    pub matrix_id: String,
    pub repo_kind: MatrixRepoKind,
    pub scope: MatrixScope,
    pub overall_verdict: MatrixVerdict,
    pub declared_profiles: Vec<String>,
    pub observed_profiles: Vec<String>,
    pub unobserved_profiles: Vec<String>,
    pub missing_root_profile_pairs: Vec<String>,
    pub evaluated_cells: Vec<EvaluatedMatrixCell>,
    pub active_boundary_ids: Vec<String>,
    pub weakened_boundary_count: usize,
    pub promoted_excluded_count: usize,
    pub clean_semantic_digest: String,
    pub incremental_semantic_digest: String,
    pub clean_equals_incremental: bool,
    pub progress: ProgressRecord,
    pub violations: Vec<String>,
    pub report_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MatrixEvaluationReportWire {
    schema_version: u32,
    matrix_id: String,
    repo_kind: MatrixRepoKind,
    scope: MatrixScope,
    overall_verdict: MatrixVerdict,
    declared_profiles: Vec<String>,
    observed_profiles: Vec<String>,
    unobserved_profiles: Vec<String>,
    missing_root_profile_pairs: Vec<String>,
    evaluated_cells: Vec<EvaluatedMatrixCell>,
    active_boundary_ids: Vec<String>,
    weakened_boundary_count: usize,
    promoted_excluded_count: usize,
    clean_semantic_digest: String,
    incremental_semantic_digest: String,
    clean_equals_incremental: bool,
    progress: ProgressRecord,
    violations: Vec<String>,
    report_sha256: String,
}

impl<'de> Deserialize<'de> for MatrixEvaluationReport {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = MatrixEvaluationReportWire::deserialize(deserializer)?;
        if raw.schema_version != MATRIX_SCHEMA_VERSION {
            return Err(serde::de::Error::custom("unsupported matrix report version"));
        }
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        let is_complete = matches!(
            raw.overall_verdict,
            MatrixVerdict::CompleteProved | MatrixVerdict::CompleteConditional
        );
        if is_complete
            && (!raw.unobserved_profiles.is_empty()
                || !raw.missing_root_profile_pairs.is_empty()
                || !raw.clean_equals_incremental
                || raw.weakened_boundary_count > 0
                || raw.promoted_excluded_count > 0
                || !raw.violations.is_empty())
        {
            return Err(serde::de::Error::custom(
                "MatrixEvaluationReport cannot claim complete-proved or complete-conditional with unobserved profiles, missing pairs, weakened boundaries, promoted excluded extensions, violations, or clean/incremental divergence",
            ));
        }
        if raw.overall_verdict == MatrixVerdict::CompleteProved
            && (!raw.active_boundary_ids.is_empty() || raw.scope == MatrixScope::CompiledPilot)
        {
            return Err(serde::de::Error::custom(
                "MatrixEvaluationReport cannot claim complete-proved with active #219 boundaries or pilot scope",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            matrix_id: raw.matrix_id,
            repo_kind: raw.repo_kind,
            scope: raw.scope,
            overall_verdict: raw.overall_verdict,
            declared_profiles: raw.declared_profiles,
            observed_profiles: raw.observed_profiles,
            unobserved_profiles: raw.unobserved_profiles,
            missing_root_profile_pairs: raw.missing_root_profile_pairs,
            evaluated_cells: raw.evaluated_cells,
            active_boundary_ids: raw.active_boundary_ids,
            weakened_boundary_count: raw.weakened_boundary_count,
            promoted_excluded_count: raw.promoted_excluded_count,
            clean_semantic_digest: raw.clean_semantic_digest,
            incremental_semantic_digest: raw.incremental_semantic_digest,
            clean_equals_incremental: raw.clean_equals_incremental,
            progress: raw.progress,
            violations: raw.violations,
            report_sha256: raw.report_sha256,
        })
    }
}

fn outcome_rank(o: ProofStatus) -> u8 {
    match o {
        ProofStatus::Proved | ProofStatus::NonCallable | ProofStatus::InterfaceContract => 0,
        ProofStatus::Conditional | ProofStatus::AssumedBoundary => 1,
        ProofStatus::Unproved => 2,
        ProofStatus::Unsupported => 3,
        ProofStatus::Violated => 4,
        ProofStatus::ToolError => 5,
    }
}

fn combine_outcome(a: ProofStatus, b: ProofStatus) -> ProofStatus {
    if outcome_rank(b) > outcome_rank(a) {
        b
    } else {
        a
    }
}

fn outcome_to_antt(o: ProofStatus) -> &'static str {
    match o {
        ProofStatus::Proved | ProofStatus::NonCallable | ProofStatus::InterfaceContract => {
            "o_proved"
        }
        ProofStatus::Conditional | ProofStatus::AssumedBoundary => "o_conditional",
        ProofStatus::Violated => "o_violated",
        ProofStatus::Unproved => "o_unproved",
        ProofStatus::Unsupported => "o_unsupported",
        ProofStatus::ToolError => "o_tool_error",
    }
}

fn feature_set_digest(features: &[String]) -> String {
    let mut sorted = features.to_vec();
    sorted.sort();
    sorted.dedup();
    // Length prefixes keep {"a,b"} distinct from {"a","b"}.
    let mut encoded = Vec::new();
    for name in sorted {
        encoded.extend_from_slice(&(name.len() as u64).to_le_bytes());
        encoded.extend_from_slice(name.as_bytes());
    }
    sha256_bytes(&encoded)
}

/// Compute a deterministic semantic digest of the matrix spec + evaluated cells
/// so clean vs incremental replay equivalence can be verified cryptographically.
/// Rejects duplicate `(root_id, config_id, profile_id)` cell keys and binds
/// artifact/dependency/stage digests, boundaries, assumptions, and excluded extensions.
pub fn compute_matrix_semantic_digest(
    spec: &ExecutableMatrixSpec,
    cells: &[EvaluatedMatrixCell],
) -> Result<String, ExecError> {
    if spec.cells.len() != cells.len() {
        return Err(ExecError::Matrix(format!(
            "semantic digest cell count mismatch: spec has {}, evaluated has {}",
            spec.cells.len(),
            cells.len()
        )));
    }

    // Bind the full inputs, including observation counts, progress premises,
    // and every stage binding. Keep memory bounded to one cloned cell.
    let mut ordered = BTreeMap::new();
    for (cell, evaluated) in spec.cells.iter().zip(cells) {
        let key = (&cell.root_id, &cell.config_id, &cell.profile_id);
        if key
            != (
                &evaluated.root_id,
                &evaluated.config_id,
                &evaluated.profile_id,
            )
            || cell.cell_id != evaluated.cell_id
        {
            return Err(ExecError::Matrix("evaluated cell identity mismatch".into()));
        }
        let mut normalized = cell.clone();
        normalized.feature_set.sort();
        for stage in &mut normalized.stages {
            stage.feature_set.sort();
        }
        let digest = canonical_json_sha256(&(normalized, evaluated))?;
        if ordered.insert(key, digest).is_some() {
            return Err(ExecError::Matrix(format!(
                "duplicate matrix cell key {key:?}"
            )));
        }
    }
    let mut boundaries = BTreeMap::new();
    for entry in &spec.boundaries {
        if boundaries.insert(&entry.boundary_id, entry).is_some() {
            return Err(ExecError::Matrix("duplicate boundary".into()));
        }
    }
    let mut excluded = BTreeMap::new();
    for entry in &spec.excluded_extensions {
        if excluded.insert(&entry.id, entry).is_some() {
            return Err(ExecError::Matrix("duplicate excluded extension".into()));
        }
    }
    canonical_json_sha256(&(
        spec.schema_version,
        &spec.matrix_id,
        spec.repo_kind,
        spec.scope,
        &spec.declared_profiles,
        &spec.required_roots,
        ordered.into_values().collect::<Vec<_>>(),
        boundaries,
        excluded,
    ))
    .map_err(Into::into)
}

/// Evaluate a 5-stage executable coverage matrix fail-closed, optionally comparing
/// against an incremental replay matrix spec for clean-vs-incremental equivalence.
pub fn evaluate_executable_matrix(
    clean_spec: &ExecutableMatrixSpec,
    incremental_spec: Option<&ExecutableMatrixSpec>,
) -> Result<MatrixEvaluationReport, ExecError> {
    if clean_spec.schema_version != MATRIX_SCHEMA_VERSION {
        return Err(ExecError::Matrix(format!(
            "unsupported matrix schema_version {} (expected {MATRIX_SCHEMA_VERSION})",
            clean_spec.schema_version
        )));
    }
    if clean_spec.declared_profiles.is_empty() {
        return Err(ExecError::Matrix(
            "declared_profiles must be non-empty".to_string(),
        ));
    }
    if clean_spec.required_roots.is_empty() {
        return Err(ExecError::Matrix(
            "required_roots must be non-empty".to_string(),
        ));
    }

    let profiles: BTreeSet<_> = clean_spec.declared_profiles.iter().collect();
    let roots: BTreeSet<_> = clean_spec.required_roots.iter().collect();
    if clean_spec.matrix_id.trim().is_empty()
        || profiles.len() != clean_spec.declared_profiles.len()
        || roots.len() != clean_spec.required_roots.len()
        || profiles.iter().chain(&roots).any(|s| s.trim().is_empty())
    {
        return Err(ExecError::Matrix(
            "empty identity or duplicate profile or root".into(),
        ));
    }
    let mut cell_ids = BTreeSet::new();
    let mut matrix_violations = Vec::new();
    let mut evaluated_cells = Vec::with_capacity(clean_spec.cells.len());
    let mut observed_profile_set = BTreeSet::new();
    let mut covered_pairs = BTreeSet::new();
    let mut all_active_boundaries: BTreeSet<String> = BTreeSet::new();

    // Validate matrix-level #219 boundaries
    let mut weakened_boundary_count = 0usize;
    for b in &clean_spec.boundaries {
        all_active_boundaries.insert(b.boundary_id.clone());
        if !b.enforced
            || b.verdict == BoundaryVerdict::Proved
            || b.boundary_id.trim().is_empty()
            || (b.verdict == BoundaryVerdict::Conditional && b.assumptions.is_empty())
            || b.assumptions.iter().any(|a| a.trim().is_empty())
        {
            weakened_boundary_count += 1;
            matrix_violations.push(format!(
                "#219 boundary `{}` weakened or promoted to proved (enforced={}, verdict={})",
                b.boundary_id, b.enforced, b.verdict
            ));
        }
    }

    // Validate excluded extensions (aarch64, unstable features must remain unexamined/unsupported)
    let mut promoted_excluded_count = 0usize;
    for ext in &clean_spec.excluded_extensions {
        if !matches!(
            ext.status,
            BoundaryVerdict::Unexamined | BoundaryVerdict::Unsupported
        ) {
            promoted_excluded_count += 1;
            matrix_violations.push(format!(
                "excluded extension `{}` ({}) promoted to invalid status `{}`",
                ext.id, ext.category, ext.status
            ));
        }
    }

    let boundaries: BTreeMap<_, _> = clean_spec
        .boundaries
        .iter()
        .map(|b| (&b.boundary_id, b))
        .collect();
    for cell in &clean_spec.cells {
        if cell.cell_id.trim().is_empty()
            || cell.config_id.trim().is_empty()
            || !cell_ids.insert(&cell.cell_id)
            || !roots.contains(&cell.root_id)
            || !profiles.contains(&cell.profile_id)
        {
            return Err(ExecError::Matrix(format!(
                "duplicate or undeclared matrix identity for {}",
                cell.cell_id
            )));
        }
        let mut cell_viols = Vec::new();
        observed_profile_set.insert(cell.profile_id.clone());
        covered_pairs.insert((cell.root_id.clone(), cell.profile_id.clone()));
        if cell.assumptions.iter().any(|s| s.trim().is_empty()) {
            cell_viols.push(format!("cell {} has an empty assumption", cell.cell_id));
        }
        for b in &cell.active_boundary_ids {
            if !boundaries.contains_key(b)
                || (matches!(
                    cell.claimed_outcome,
                    ProofStatus::Proved | ProofStatus::Conditional
                ) && boundaries[b].verdict != BoundaryVerdict::Conditional)
            {
                cell_viols.push(format!("cell {} has unresolved boundary {b}", cell.cell_id));
            }
            all_active_boundaries.insert(b.clone());
        }

        let mut boundary_honest = cell_viols.is_empty();
        // 1. Verify exact 5-stage ordering
        let mut stages_ordered = true;
        for (i, expected_kind) in clean_spec.scope.stages().iter().enumerate() {
            if cell.stages[i].stage != *expected_kind {
                stages_ordered = false;
                cell_viols.push(format!(
                    "cell `{}` stage[{i}] is `{:?}`, expected `{expected_kind:?}`",
                    cell.cell_id, cell.stages[i].stage
                ));
            }
        }

        // 2. Verify continuous cryptographic handoff chain (including stage[0].in_digest!)
        let mut handoff_ok = stages_ordered && is_valid_sha256_hex(&cell.artifact_digest);
        if !is_valid_sha256_hex(&cell.stages[0].in_digest) {
            handoff_ok = false;
            cell_viols.push(format!(
                "cell `{}` stage[0].in_digest `{}` is not a valid SHA-256 hex digest",
                cell.cell_id, cell.stages[0].in_digest
            ));
        }
        for i in 0..4 {
            if !is_valid_sha256_hex(&cell.stages[i].out_digest)
                || !is_valid_sha256_hex(&cell.stages[i + 1].in_digest)
                || cell.stages[i].out_digest != cell.stages[i + 1].in_digest
            {
                handoff_ok = false;
                cell_viols.push(format!(
                    "cell `{}` broken handoff between stage[{i}] ({}) and stage[{}] ({})",
                    cell.cell_id,
                    cell.stages[i].out_digest,
                    i + 1,
                    cell.stages[i + 1].in_digest
                ));
            }
        }
        if cell.stages[4].out_digest != cell.artifact_digest {
            handoff_ok = false;
            cell_viols.push(format!(
                "cell `{}` final stage out_digest `{}` != artifact_digest `{}`",
                cell.cell_id, cell.stages[4].out_digest, cell.artifact_digest
            ));
        }

        // 3. Verify per-stage root/config/profile/feature binding
        let cell_feat_hash = feature_set_digest(&cell.feature_set);
        let mut config_binding_ok = true;
        for st in &cell.stages {
            if st.root_id != cell.root_id
                || st.config_id != cell.config_id
                || st.profile_id != cell.profile_id
                || feature_set_digest(&st.feature_set) != cell_feat_hash
            {
                config_binding_ok = false;
                cell_viols.push(format!(
                    "cell `{}` stage `{:?}` binding mismatch (root/config/profile/features)",
                    cell.cell_id, st.stage
                ));
            }
        }

        // 4. Verify dependency digest pinning
        let deps_ok = is_valid_sha256_hex(&cell.declared_deps_digest)
            && is_valid_sha256_hex(&cell.linked_deps_digest)
            && cell.declared_deps_digest == cell.linked_deps_digest;
        if !deps_ok {
            cell_viols.push(format!(
                "cell `{}` declared_deps_digest != linked_deps_digest",
                cell.cell_id
            ));
        }

        // 5. Verify symbols, relocations, and annotation readiness separation
        let annotation_ready = cell.annotation_status == AnnotationStatus::Ready;
        let symbols_relocs_ok = cell.present_symbols_count >= cell.required_symbols_count
            && cell.resolved_reloc_count >= cell.unresolved_reloc_count
            && annotation_ready;
        if !annotation_ready {
            cell_viols.push(format!(
                "cell `{}` annotation_status is `pending`; cannot claim proved/conditional",
                cell.cell_id
            ));
        }
        if cell.present_symbols_count < cell.required_symbols_count {
            cell_viols.push(format!(
                "cell `{}` missing required symbols ({} < {})",
                cell.cell_id, cell.present_symbols_count, cell.required_symbols_count
            ));
        }
        if cell.resolved_reloc_count < cell.unresolved_reloc_count {
            cell_viols.push(format!(
                "cell `{}` has unresolved relocations ({} < {})",
                cell.cell_id, cell.resolved_reloc_count, cell.unresolved_reloc_count
            ));
        }

        // 6. Check evidence kinds within the declared scope and separate progress.
        let mut stages_sound = true;
        let mut progress_separated = true;
        let mut combined_stage = ProofStatus::Proved;
        for st in &cell.stages {
            combined_stage = combine_outcome(combined_stage, st.outcome);
            if clean_spec.scope == MatrixScope::CompiledPilot && st.outcome == ProofStatus::Proved {
                stages_sound = false;
                cell_viols.push(format!("cell `{}` promotes a compiled pilot to proved", cell.cell_id));
            }
            if matches!(st.outcome, ProofStatus::Proved | ProofStatus::Conditional)
                && st.evidence_kind != st.stage.evidence_kind()
            {
                stages_sound = false;
                cell_viols.push(format!(
                    "cell `{}` stage `{:?}` uses forbidden non-proof evidence_kind `{}`",
                    cell.cell_id, st.stage, st.evidence_kind
                ));
            }
            if !st.receipt_valid || !st.axioms_none || !st.holes_zero {
                stages_sound = false;
                cell_viols.push(format!(
                    "cell `{}` stage `{:?}` failed receipt/axiom/hole integrity (valid={}, axioms_none={}, holes_zero={})",
                    cell.cell_id, st.stage, st.receipt_valid, st.axioms_none, st.holes_zero
                ));
            }
            if st.progress.discharged_by_safety || st.progress.validate().is_err() {
                progress_separated = false;
                stages_sound = false;
                cell_viols.push(format!(
                    "cell `{}` stage `{:?}` violated progress.discharged_by_safety == false",
                    cell.cell_id, st.stage
                ));
            }
            if !matches!(st.outcome, ProofStatus::Proved | ProofStatus::Conditional) {
                stages_sound = false;
            }
        }

        // 7. Derive mathematically honest outcome & verify #219 boundary honesty
        let has_boundary_or_assump =
            !cell.active_boundary_ids.is_empty() || !cell.assumptions.is_empty();
        let mut computed_outcome = if !handoff_ok
            || !config_binding_ok
            || !deps_ok
            || !progress_separated
            || !stages_sound
        {
            if matches!(combined_stage, ProofStatus::ToolError) {
                ProofStatus::ToolError
            } else if matches!(combined_stage, ProofStatus::Unsupported) {
                ProofStatus::Unsupported
            } else if combined_stage == ProofStatus::Unproved && cell_viols.is_empty() {
                // Missing proof is distinct from a failed integrity check.
                ProofStatus::Unproved
            } else {
                ProofStatus::Violated
            }
        } else if !symbols_relocs_ok {
            ProofStatus::Unproved
        } else if has_boundary_or_assump {
            combine_outcome(ProofStatus::Conditional, combined_stage)
        } else {
            combined_stage
        };

        if combined_stage == ProofStatus::Conditional && !has_boundary_or_assump {
            boundary_honest = false;
            computed_outcome = ProofStatus::Violated;
            cell_viols.push(format!(
                "cell {} has conditional evidence without premises",
                cell.cell_id
            ));
        }
        if !boundary_honest {
            computed_outcome = ProofStatus::Violated;
        }
        if has_boundary_or_assump && cell.claimed_outcome == ProofStatus::Proved {
            boundary_honest = false;
            computed_outcome = ProofStatus::Violated;
            cell_viols.push(format!(
                "cell `{}` promoted #219 boundary/assumption to unconditional `proved`",
                cell.cell_id
            ));
        }
        if cell.claimed_outcome != computed_outcome {
            boundary_honest = false;
            cell_viols.push(format!(
                "cell `{}` claimed_outcome `{}` disagrees with computed `{}`",
                cell.cell_id, cell.claimed_outcome, computed_outcome
            ));
        }

        matrix_violations.extend(cell_viols.iter().cloned());
        evaluated_cells.push(EvaluatedMatrixCell {
            cell_id: cell.cell_id.clone(),
            root_id: cell.root_id.clone(),
            config_id: cell.config_id.clone(),
            profile_id: cell.profile_id.clone(),
            annotation_status: cell.annotation_status,
            claimed_outcome: cell.claimed_outcome,
            computed_outcome,
            handoff_chain_ok: handoff_ok,
            config_binding_ok,
            deps_ok,
            symbols_relocs_ok,
            stages_sound,
            boundary_honest,
            progress_separated,
            violations: cell_viols,
        });
    }

    // 8. Check declared profile completeness (unobserved/unexamined accounting)
    let unobserved_profiles: Vec<String> = clean_spec
        .declared_profiles
        .iter()
        .filter(|p| !observed_profile_set.contains(p.as_str()))
        .cloned()
        .collect();
    let observed_profiles: Vec<String> = observed_profile_set.into_iter().collect();

    let mut missing_pairs = Vec::new();
    for root in &clean_spec.required_roots {
        for prof in &clean_spec.declared_profiles {
            if !covered_pairs.contains(&(root.clone(), prof.clone())) {
                missing_pairs.push(format!("{root}@{prof}"));
            }
        }
    }

    // 9. Clean vs incremental semantic equivalence
    let clean_semantic_digest = compute_matrix_semantic_digest(clean_spec, &evaluated_cells)?;
    let (incremental_semantic_digest, clean_equals_incremental) =
        if let Some(inc_spec) = incremental_spec {
            let inc_report = evaluate_executable_matrix(inc_spec, None)?;
            let eq = inc_report.clean_semantic_digest == clean_semantic_digest;
            if !eq {
                matrix_violations.push(format!(
                    "clean vs incremental replay semantic divergence: clean={}, incremental={}",
                    clean_semantic_digest, inc_report.clean_semantic_digest
                ));
            }
            (inc_report.clean_semantic_digest, eq)
        } else {
            (String::new(), false)
        };

    // 10. Determine honest overall matrix verdict
    let any_tool_error = evaluated_cells
        .iter()
        .any(|c| c.computed_outcome == ProofStatus::ToolError);
    let any_violated = evaluated_cells
        .iter()
        .any(|c| c.computed_outcome == ProofStatus::Violated)
        || weakened_boundary_count > 0
        || promoted_excluded_count > 0
        || (incremental_spec.is_some() && !clean_equals_incremental)
        || !matrix_violations.is_empty();
    let any_unsupported = evaluated_cells
        .iter()
        .any(|c| c.computed_outcome == ProofStatus::Unsupported);
    let any_unproved = evaluated_cells
        .iter()
        .any(|c| c.computed_outcome == ProofStatus::Unproved);
    let any_conditional = evaluated_cells
        .iter()
        .any(|c| c.computed_outcome == ProofStatus::Conditional)
        || !all_active_boundaries.is_empty();

    let overall_verdict = if any_tool_error {
        MatrixVerdict::ToolError
    } else if any_violated {
        MatrixVerdict::Violated
    } else if any_unsupported {
        MatrixVerdict::Unsupported
    } else if incremental_spec.is_none() || !unobserved_profiles.is_empty() || !missing_pairs.is_empty() || any_unproved {
        MatrixVerdict::Incomplete
    } else if any_conditional {
        MatrixVerdict::CompleteConditional
    } else {
        MatrixVerdict::CompleteProved
    };

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "Matrix safety & lowering coverage never discharges progress/liveness (#218)"
                .to_string(),
        ],
    };
    progress.validate()?;

    let active_boundary_ids: Vec<String> = all_active_boundaries.into_iter().collect();

    let mut report = MatrixEvaluationReport {
        schema_version: MATRIX_SCHEMA_VERSION,
        matrix_id: clean_spec.matrix_id.clone(),
        repo_kind: clean_spec.repo_kind,
        scope: clean_spec.scope,
        overall_verdict,
        declared_profiles: clean_spec.declared_profiles.clone(),
        observed_profiles,
        unobserved_profiles,
        missing_root_profile_pairs: missing_pairs,
        evaluated_cells,
        active_boundary_ids,
        weakened_boundary_count,
        promoted_excluded_count,
        clean_semantic_digest,
        incremental_semantic_digest,
        clean_equals_incremental,
        progress,
        violations: matrix_violations,
        report_sha256: String::new(),
    };
    report.report_sha256 = compute_matrix_report_sha256(&report)?;
    Ok(report)
}

fn compute_matrix_report_sha256(r: &MatrixEvaluationReport) -> Result<String, ExecError> {
    #[derive(Serialize)]
    struct Seal<'a> {
        active_boundary_ids: &'a [String],
        clean_equals_incremental: bool,
        clean_semantic_digest: &'a str,
        declared_profiles: &'a [String],
        evaluated_cells: &'a [EvaluatedMatrixCell],
        incremental_semantic_digest: &'a str,
        matrix_id: &'a str,
        missing_root_profile_pairs: &'a [String],
        observed_profiles: &'a [String],
        overall_verdict: MatrixVerdict,
        progress: &'a ProgressRecord,
        promoted_excluded_count: usize,
        repo_kind: MatrixRepoKind,
        scope: MatrixScope,
        schema_version: u32,
        unobserved_profiles: &'a [String],
        violations: &'a [String],
        weakened_boundary_count: usize,
    }
    Ok(canonical_json_sha256(&Seal {
        active_boundary_ids: &r.active_boundary_ids,
        clean_equals_incremental: r.clean_equals_incremental,
        clean_semantic_digest: &r.clean_semantic_digest,
        declared_profiles: &r.declared_profiles,
        evaluated_cells: &r.evaluated_cells,
        incremental_semantic_digest: &r.incremental_semantic_digest,
        matrix_id: &r.matrix_id,
        missing_root_profile_pairs: &r.missing_root_profile_pairs,
        observed_profiles: &r.observed_profiles,
        overall_verdict: r.overall_verdict,
        progress: &r.progress,
        promoted_excluded_count: r.promoted_excluded_count,
        repo_kind: r.repo_kind,
        scope: r.scope,
        schema_version: r.schema_version,
        unobserved_profiles: &r.unobserved_profiles,
        violations: &r.violations,
        weakened_boundary_count: r.weakened_boundary_count,
    })?)
}

/// Sealed matrix evaluation + dual-kernel `ExecutableMatrix.antt` replay evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MatrixVerificationEvidence {
    pub schema_version: u32,
    pub evidence_kind: String,
    pub report: MatrixEvaluationReport,
    pub antt_receipt: AnTTReceipt,
    pub evidence_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MatrixVerificationEvidenceWire {
    schema_version: u32,
    evidence_kind: String,
    report: MatrixEvaluationReport,
    antt_receipt: AnTTReceipt,
    evidence_sha256: String,
}

impl<'de> Deserialize<'de> for MatrixVerificationEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = MatrixVerificationEvidenceWire::deserialize(deserializer)?;
        raw.report
            .progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if raw.evidence_kind != MATRIX_RECEIPT_KIND {
            return Err(serde::de::Error::custom(format!(
                "MatrixVerificationEvidence.evidence_kind must be `{MATRIX_RECEIPT_KIND}`"
            )));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            evidence_kind: raw.evidence_kind,
            report: raw.report,
            antt_receipt: raw.antt_receipt,
            evidence_sha256: raw.evidence_sha256,
        })
    }
}

impl MatrixVerificationEvidence {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            antt_receipt: &'a AnTTReceipt,
            evidence_kind: &'a str,
            report: &'a MatrixEvaluationReport,
            schema_version: u32,
        }
        Ok(canonical_json_sha256(&Seal {
            antt_receipt: &self.antt_receipt,
            evidence_kind: &self.evidence_kind,
            report: &self.report,
            schema_version: self.schema_version,
        })?)
    }

    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        self.report.progress.validate()?;
        self.antt_receipt.verify_integrity()?;
        if self.schema_version != MATRIX_SCHEMA_VERSION {
            return Err(ExecError::ReceiptIntegrity(format!(
                "MatrixVerificationEvidence.schema_version must be {MATRIX_SCHEMA_VERSION}, got {}",
                self.schema_version
            )));
        }
        if self.evidence_kind != MATRIX_RECEIPT_KIND {
            return Err(ExecError::ReceiptIntegrity(format!(
                "MatrixVerificationEvidence.evidence_kind mismatch: `{}`",
                self.evidence_kind
            )));
        }
        let expected_report_sha = compute_matrix_report_sha256(&self.report)?;
        if self.report.report_sha256 != expected_report_sha {
            return Err(ExecError::ReceiptIntegrity(
                "MatrixEvaluationReport.report_sha256 mismatch".to_string(),
            ));
        }
        let expected = self.compute_sha256()?;
        if self.evidence_sha256 != expected {
            return Err(ExecError::ReceiptIntegrity(format!(
                "MatrixVerificationEvidence SHA-256 mismatch: expected `{expected}`, got `{}`",
                self.evidence_sha256
            )));
        }
        if matches!(
            self.report.overall_verdict,
            MatrixVerdict::CompleteProved | MatrixVerdict::CompleteConditional
        ) {
            if self.antt_receipt.verdict != DualKernelVerdict::Passed {
                return Err(ExecError::ReceiptIntegrity(
                    "matrix claims complete verdict without passing dual-kernel AnTT receipt"
                        .to_string(),
                ));
            }
            if !self.report.unobserved_profiles.is_empty()
                || !self.report.missing_root_profile_pairs.is_empty()
                || !self.report.clean_equals_incremental
                || self.report.weakened_boundary_count > 0
                || self.report.promoted_excluded_count > 0
                || !self.report.violations.is_empty()
            {
                return Err(ExecError::ReceiptIntegrity(
                    "matrix claims complete verdict despite unobserved profiles, missing pairs, weakened/promoted entries, violations, or clean/incremental divergence"
                        .to_string(),
                ));
            }
            if self.report.overall_verdict == MatrixVerdict::CompleteProved
                && !self.report.active_boundary_ids.is_empty()
            {
                return Err(ExecError::ReceiptIntegrity(
                    "matrix claims complete-proved with active #219 boundaries or pilot scope".to_string(),
                ));
            }
            for req in [
                "matrix_obligations.handoff_chain_ok",
                "matrix_obligations.config_binding_ok",
                "matrix_obligations.dep_digests_ok",
                "matrix_obligations.all_roots_covered",
                "matrix_obligations.stages_sound_ok",
                "matrix_obligations.equiv_classes_justified",
                "matrix_obligations.incremental_equiv_clean",
                "matrix_obligations.no_boundary_promoted_to_unconditional_proved",
                "matrix_obligations.progress_not_discharged_by_safety",
            ] {
                if !self
                    .antt_receipt
                    .dual_kernel
                    .shown_theorems
                    .iter()
                    .any(|t| t == req)
                {
                    return Err(ExecError::ReceiptIntegrity(format!(
                        "MatrixVerificationEvidence missing required shown theorem `{req}`"
                    )));
                }
            }
        }
        Ok(())
    }
}

pub fn hex64_to_nat(hex: &str) -> u64 {
    if hex.is_empty() || hex.bytes().all(|b| b == b'0') {
        return 0;
    }
    if !hex.is_ascii() {
        return 1;
    }
    let v = u64::from_str_radix(&hex[..hex.len().min(16)], 16).unwrap_or(1);
    if v == 0 { 1 } else { v }
}

fn label_to_nat(s: &str) -> u64 {
    if s.is_empty() {
        return 0;
    }
    hex64_to_nat(&sha256_bytes(s.as_bytes()))
}

fn b_antt(v: bool) -> &'static str {
    if v { "true" } else { "false" }
}

/// Replay a passing 5-stage executable coverage matrix through BOTH AnTT kernels
/// targeting `ExecutableMatrix.antt` (ZERO axioms, ZERO holes).
pub fn verify_matrix_dual_kernel(
    runner: &AnTTRunner,
    clean_spec: &ExecutableMatrixSpec,
    incremental_spec: Option<&ExecutableMatrixSpec>,
) -> Result<MatrixVerificationEvidence, ExecError> {
    let report = evaluate_executable_matrix(clean_spec, incremental_spec)?;
    if !matches!(
        report.overall_verdict,
        MatrixVerdict::CompleteProved | MatrixVerdict::CompleteConditional
    ) {
        return Err(ExecError::Matrix(format!(
            "refusing positive ExecutableMatrix.antt replay for verdict {:?}: unobserved={:?}, missing_pairs={:?}, violations={:?}",
            report.overall_verdict,
            report.unobserved_profiles,
            report.missing_root_profile_pairs,
            report.violations
        )));
    }

    let lib = find_exec_library("matrix/ExecutableMatrix").ok_or_else(|| {
        ExecError::Library("missing packaged matrix/ExecutableMatrix".to_string())
    })?;

    // Encode concrete CellFact list directly from evaluated cells
    let mut cell_expr = "c_nil".to_string();
    for (spec_cell, eval_cell) in clean_spec
        .cells
        .iter()
        .zip(report.evaluated_cells.iter())
        .rev()
    {
        let stage_record = |st: &MatrixStageEvidence| {
            format!(
                "record {{ outcome = {}; root_id = {}; config_id = {}; profile_id = {}; feature_hash = {}; in_digest = {}; out_digest = {}; receipt_valid = {}; axioms_none = {}; holes_zero = {}; progress_discharged_by_safety = {} }}",
                outcome_to_antt(st.outcome),
                label_to_nat(&st.root_id),
                label_to_nat(&st.config_id),
                label_to_nat(&st.profile_id),
                hex64_to_nat(&feature_set_digest(&st.feature_set)),
                hex64_to_nat(&st.in_digest),
                hex64_to_nat(&st.out_digest),
                b_antt(st.receipt_valid),
                b_antt(st.axioms_none),
                b_antt(st.holes_zero),
                b_antt(st.progress.discharged_by_safety),
            )
        };
        let cell_rec = format!(
            "record {{ cell_key = {}; root_id = {}; config_id = {}; profile_id = {}; feature_hash = {}; artifact_digest = {}; declared_deps_digest = {}; linked_deps_digest = {}; required_symbols_count = {}; present_symbols_count = {}; unresolved_reloc_count = {}; resolved_reloc_count = {}; has_boundary = {}; has_assumptions = {}; annotation_ready = {}; claimed_outcome = {}; computed_outcome = {}; s_source = {}; s_llvm = {}; s_x86 = {}; s_conc = {}; s_link = {} }}",
            label_to_nat(&spec_cell.cell_id),
            label_to_nat(&spec_cell.root_id),
            label_to_nat(&spec_cell.config_id),
            label_to_nat(&spec_cell.profile_id),
            hex64_to_nat(&feature_set_digest(&spec_cell.feature_set)),
            hex64_to_nat(&spec_cell.artifact_digest),
            hex64_to_nat(&spec_cell.declared_deps_digest),
            hex64_to_nat(&spec_cell.linked_deps_digest),
            spec_cell.required_symbols_count,
            spec_cell.present_symbols_count,
            spec_cell.unresolved_reloc_count,
            spec_cell.resolved_reloc_count,
            b_antt(!spec_cell.active_boundary_ids.is_empty()),
            b_antt(!spec_cell.assumptions.is_empty()),
            b_antt(spec_cell.annotation_status == AnnotationStatus::Ready),
            outcome_to_antt(spec_cell.claimed_outcome),
            outcome_to_antt(eval_cell.computed_outcome),
            stage_record(&spec_cell.stages[0]),
            stage_record(&spec_cell.stages[1]),
            stage_record(&spec_cell.stages[2]),
            stage_record(&spec_cell.stages[3]),
            stage_record(&spec_cell.stages[4]),
        );
        cell_expr = format!("(c_cons ({cell_rec}) {cell_expr})");
    }

    let required_pairs = clean_spec.required_roots.len() * clean_spec.declared_profiles.len();
    let covered_cells = clean_spec.cells.len();
    let missing_pairs = report.missing_root_profile_pairs.len();
    let clean_nat = hex64_to_nat(&report.clean_semantic_digest);
    let incr_nat = hex64_to_nat(&report.incremental_semantic_digest);
    let verdict_ctor = report.overall_verdict.to_antt_ctor();
    let bcount = report.active_boundary_ids.len();
    let wcount = report.weakened_boundary_count;
    let pcount = report.promoted_excluded_count;

    let package = "matrix_obligations";
    let lib_src = format!(
        r#"-- Matrix-bound 5-stage executable coverage obligations ({matrix_id})
pub mod ExecutableMatrix
from std.Bool use true, false, ◌&&◌
from std.Path use ◌≡◌, refl
from {package}.ExecutableMatrix use Outcome, o_proved, o_conditional, o_violated, o_unproved, o_unsupported, o_tool_error, MatrixVerdict, v_complete_proved, v_complete_conditional, v_incomplete, v_violated, v_unsupported, v_tool_error, StageFact, CellFact, CellList, c_nil, c_cons, EquivList, e_nil, all_cells_handoff_ok, all_cells_config_bound_ok, all_cells_deps_ok, all_cells_symbols_relocs_ok, all_cells_stages_sound, all_cells_boundary_honest, all_cells_progress_separated, all_equivs_justified, all_roots_covered_ok, incremental_equiv_clean_ok, verdict_honest_ok, excluded_extensions_honest

abbrev pub matrix_cells : CellList
matrix_cells = {cell_expr}

pub handoff_chain_ok : all_cells_handoff_ok matrix_cells ≡ true
handoff_chain_ok = refl

pub config_binding_ok : all_cells_config_bound_ok matrix_cells ≡ true
config_binding_ok = refl

pub dep_digests_ok : all_cells_deps_ok matrix_cells ≡ true
dep_digests_ok = refl

pub all_roots_covered :
  all_roots_covered_ok {required_pairs} {covered_cells} 0 {missing_pairs}
  && all_cells_symbols_relocs_ok matrix_cells ≡ true
all_roots_covered = refl

pub stages_sound_ok : all_cells_stages_sound matrix_cells ≡ true
stages_sound_ok = refl

pub equiv_classes_justified : all_equivs_justified e_nil ≡ true
equiv_classes_justified = refl

pub incremental_equiv_clean : incremental_equiv_clean_ok {clean_nat} {incr_nat} ≡ true
incremental_equiv_clean = refl

pub no_boundary_promoted_to_unconditional_proved :
  all_cells_boundary_honest matrix_cells
  && verdict_honest_ok {verdict_ctor} matrix_cells {bcount} {wcount}
  && excluded_extensions_honest {pcount} ≡ true
no_boundary_promoted_to_unconditional_proved = refl

pub progress_not_discharged_by_safety : all_cells_progress_separated matrix_cells ≡ true
progress_not_discharged_by_safety = refl
"#,
        matrix_id = clean_spec.matrix_id,
    );

    let mut proj = AnTTProjectInput::new(package);
    proj.add_file("src/ExecutableMatrix.antt", lib.content);
    proj.add_file("src/Lib.antt", lib_src);
    for thm in [
        "handoff_chain_ok",
        "config_binding_ok",
        "dep_digests_ok",
        "all_roots_covered",
        "stages_sound_ok",
        "equiv_classes_justified",
        "incremental_equiv_clean",
        "no_boundary_promoted_to_unconditional_proved",
        "progress_not_discharged_by_safety",
    ] {
        proj.show_theorem(format!("{package}.{thm}"));
    }

    let antt_receipt = runner.verify_project(&proj)?;
    antt_receipt.verify_integrity()?;

    let mut ev = MatrixVerificationEvidence {
        schema_version: MATRIX_SCHEMA_VERSION,
        evidence_kind: MATRIX_RECEIPT_KIND.to_string(),
        report,
        antt_receipt,
        evidence_sha256: String::new(),
    };
    ev.evidence_sha256 = ev.compute_sha256()?;
    ev.verify_integrity()?;
    Ok(ev)
}

/// Build a canonical passing 5-stage `ExecutableMatrixSpec` fixture for a given repo kind,
/// useful for self-tests, CLI `contracts exec matrix` defaults, and negative-control mutation tests.
pub fn build_canonical_matrix_fixture(
    repo_kind: MatrixRepoKind,
    include_boundary: bool,
) -> ExecutableMatrixSpec {
    let declared_profiles = repo_kind.default_declared_profiles();
    let root_id = match repo_kind {
        MatrixRepoKind::Generic => "example::entry".to_string(),
        MatrixRepoKind::Seastar => "seastar::gate::try_enter".to_string(),
        MatrixRepoKind::Rust => "example_crate::entry".to_string(),
    };
    let boundary_id = match repo_kind {
        MatrixRepoKind::Seastar => "compiler/ordinary-clang-seastar-executable",
        _ => "compiler/unchecked-codegen",
    };
    let active_boundary_ids = if include_boundary {
        vec![boundary_id.to_string()]
    } else {
        Vec::new()
    };
    let boundaries = if include_boundary {
        vec![MatrixBoundarySpec {
            boundary_id: boundary_id.to_string(),
            verdict: BoundaryVerdict::Conditional,
            enforced: true,
            assumptions: vec![
                "LLVM/Clang backend codegen beyond checked IR/x86 edges remains an explicit #219 boundary"
                    .to_string(),
            ],
        }]
    } else {
        Vec::new()
    };
    let cell_outcome = if include_boundary {
        ProofStatus::Conditional
    } else {
        ProofStatus::Proved
    };

    let mut cells = Vec::new();
    for prof in &declared_profiles {
        let d0 = sha256_bytes(format!("{root_id}:{prof}:s0").as_bytes());
        let d1 = sha256_bytes(format!("{root_id}:{prof}:s1").as_bytes());
        let d2 = sha256_bytes(format!("{root_id}:{prof}:s2").as_bytes());
        let d3 = sha256_bytes(format!("{root_id}:{prof}:s3").as_bytes());
        let d4 = sha256_bytes(format!("{root_id}:{prof}:s4").as_bytes());
        let d5 = sha256_bytes(format!("{root_id}:{prof}:s5").as_bytes());
        let deps = sha256_bytes(format!("deps:{prof}").as_bytes());
        let config_id = format!("linux-x86_64-{prof}");
        let feats = match repo_kind {
            MatrixRepoKind::Generic => Vec::new(),
            MatrixRepoKind::Seastar => vec!["openssl".to_string()],
            MatrixRepoKind::Rust => vec!["feature_a".to_string(), "feature_b".to_string()],
        };
        let mk_stage = |stage: MatrixStageKind, ev_kind: &str, in_d: &str, out_d: &str| {
            MatrixStageEvidence {
                stage,
                evidence_kind: ev_kind.to_string(),
                outcome: ProofStatus::Proved,
                root_id: root_id.clone(),
                config_id: config_id.clone(),
                profile_id: prof.clone(),
                feature_set: feats.clone(),
                in_digest: in_d.to_string(),
                out_digest: out_d.to_string(),
                receipt_valid: true,
                axioms_none: true,
                holes_zero: true,
                progress: ProgressRecord {
                    outcome: ProofStatus::Unproved,
                    discharged_by_safety: false,
                    premises: vec!["scheduler/reactor fairness premise".to_string()],
                },
            }
        };
        cells.push(MatrixCellSpec {
            cell_id: format!("cell::{root_id}::{prof}"),
            root_id: root_id.clone(),
            config_id: config_id.clone(),
            profile_id: prof.clone(),
            feature_set: feats.clone(),
            annotation_status: AnnotationStatus::Ready,
            artifact_digest: d5.clone(),
            declared_deps_digest: deps.clone(),
            linked_deps_digest: deps,
            required_symbols_count: 4,
            present_symbols_count: 4,
            unresolved_reloc_count: 2,
            resolved_reloc_count: 2,
            active_boundary_ids: active_boundary_ids.clone(),
            assumptions: Vec::new(),
            claimed_outcome: cell_outcome,
            stages: [
                mk_stage(MatrixStageKind::SourceSidecar, "checked-source-sidecar", &d0, &d1),
                mk_stage(
                    MatrixStageKind::SourceVerification,
                    "checked-source-verification",
                    &d1,
                    &d2,
                ),
                mk_stage(MatrixStageKind::LlvmIr, "checked-llvm-ir-correspondence", &d2, &d3),
                mk_stage(
                    MatrixStageKind::TargetX86_64,
                    "checked-x86-64-preservation",
                    &d3,
                    &d4,
                ),
                mk_stage(
                    MatrixStageKind::ConcurrencyLowering,
                    "checked-concurrency-lowering",
                    &d4,
                    &d5,
                ),
            ],
        });
    }

    ExecutableMatrixSpec {
        schema_version: MATRIX_SCHEMA_VERSION,
        matrix_id: format!("{repo_kind:?}-m2-matrix").to_lowercase(),
        repo_kind,
        scope: MatrixScope::Preservation,
        declared_profiles,
        required_roots: vec![root_id],
        cells,
        boundaries,
        excluded_extensions: vec![ExcludedExtensionEntry {
            id: "arch/aarch64-linux-gnu".to_string(),
            category: "architecture-extension".to_string(),
            status: BoundaryVerdict::Unexamined,
            rationale: "M2 baseline covers x86_64-unknown-linux-gnu only".to_string(),
        }],
    }
}
