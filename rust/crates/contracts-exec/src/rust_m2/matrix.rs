//! Rust M2 multi-profile/multi-request executable matrix orchestrator.
//!
//! Re-architects `cpp_contracts/verification/executable_matrix.py` cleanly in Rust.
//! Enforces fail-closed:
//!   - Every feature request in the declared stable request space is paired across BOTH
//!     `dev` and `release` profiles (`2 * requests.len()` cells, zero duplicates, zero reuse)
//!   - Cold vs primed (clean vs incremental) build semantic equivalence
//!   - Live cryptographic binding of every cell's `LoadedTagReceipt` + `RuntimeLinkInventoryReceipt`
//!   - Exact single conditional root per cell (`outcomes.conditional == 1`), keeping all
//!     other roots `unproved` or `unsupported` and zero proof transfer (`transferred == 0`)
//!   - Fail-closed non-promotion: selected loaded entries NEVER promote `whole_crate_outcome`
//!     or `whole_executable_outcome` beyond `ProofStatus::Unproved`!

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::ExecError;
use crate::rust_m2::linkage::{
    LoadedTagProfile, LoadedTagReceipt, RuntimeLinkInventoryReceipt, RUNTIME_OPEN_OBLIGATIONS,
};

/// Schema version for `RustExecutableMatrixReceipt`.
pub const RUST_EXEC_MATRIX_SCHEMA_VERSION: u32 = 1;

/// Receipt kind for `RustExecutableMatrixReceipt`.
pub const RUST_EXEC_MATRIX_KIND: &str = "rust-m2-executable-matrix-receipt";

/// One stable Cargo feature-flag request (`{ features, defaults }`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustFeatureRequest {
    pub features: Vec<String>,
    pub defaults: bool,
}

impl RustFeatureRequest {
    pub fn canonical_digest(&self) -> Result<String, ExecError> {
        Ok(canonical_json_sha256(self)?)
    }

    /// Validate that `features` is strictly sorted, deduplicated, and a subset of `allowed_axes`.
    pub fn validate_against(&self, allowed_axes: &[String]) -> Result<(), ExecError> {
        let mut sorted = self.features.clone();
        sorted.sort();
        sorted.dedup();
        if sorted != self.features {
            return Err(ExecError::Matrix(format!(
                "feature request {:?} must be strictly sorted and deduplicated",
                self.features
            )));
        }
        let axis_set: BTreeSet<&str> = allowed_axes.iter().map(|s| s.as_str()).collect();
        for f in &self.features {
            if !axis_set.contains(f.as_str()) {
                return Err(ExecError::Matrix(format!(
                    "feature `{f}` is outside declared stable request space"
                )));
            }
        }
        Ok(())
    }
}

/// Declared stable feature space + explicitly excluded targets/unstable features.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustRequestSpace {
    pub axes: Vec<String>,
    pub excluded_targets: Vec<String>,
    pub unstable_features: Vec<String>,
    pub cargo_inputs_sha256: String,
}

impl RustRequestSpace {
    /// Total number of distinct stable `(defaults, feature subset)` requests: `2^(1 + axes.len())`.
    pub fn total_stable_requests(&self) -> Result<u64, ExecError> {
        let exp = self
            .axes
            .len()
            .checked_add(1)
            .ok_or_else(|| ExecError::Matrix("stable feature axes overflow".to_string()))?;
        if exp >= 63 {
            return Err(ExecError::Matrix(
                "stable feature axes exceed u64 request space bound".to_string(),
            ));
        }
        Ok(1u64 << exp)
    }

    /// Total stable matrix cells across both `dev` and `release` profiles.
    pub fn total_stable_cells(&self) -> Result<u64, ExecError> {
        self.total_stable_requests()?
            .checked_mul(2)
            .ok_or_else(|| ExecError::Matrix("stable cell count overflow".to_string()))
    }
}

/// Per-root outcome recorded inside one Rust executable matrix cell.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustRootCellEntry {
    pub definition_id: String,
    pub name: Option<String>,
    pub emitted_instances: Vec<String>,
    pub linked_instances: Vec<String>,
    pub outcome: ProofStatus,
    pub certificate_sha256: Option<String>,
}

/// Single `(request, profile)` cell in the Rust executable matrix (`executable_matrix.py`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustExecutableCellInput {
    pub request: RustFeatureRequest,
    pub profile: LoadedTagProfile,
    pub source_revision: String,
    pub source_dirty: bool,
    pub cargo_inputs_sha256: String,
    pub cold_semantic_digest: String,
    pub primed_semantic_digest: String,
    pub required_operations: Vec<String>,
    pub roots: BTreeMap<String, RustRootCellEntry>,
    pub runtime_inventory: RuntimeLinkInventoryReceipt,
    pub loaded_tag_receipt: LoadedTagReceipt,
}

/// Evaluated summary of a single `(request, profile)` cell.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EvaluatedRustExecutableCell {
    pub request_digest: String,
    pub request: RustFeatureRequest,
    pub profile: LoadedTagProfile,
    pub executable_sha256: String,
    pub checked_definition_id: String,
    pub checked_instance_id: String,
    pub checked_symbol: String,
    pub total_roots: usize,
    pub conditional_roots: usize,
    pub unproved_roots: usize,
    pub unsupported_roots: usize,
    pub cold_equals_primed: bool,
    pub executable_outcome: ProofStatus,
}

/// Input specification for the Rust multi-profile/multi-request executable matrix orchestrator.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustExecutableMatrixInput {
    pub matrix_id: String,
    pub space: RustRequestSpace,
    pub requests: Vec<RustFeatureRequest>,
    pub cells: Vec<RustExecutableCellInput>,
}

/// Sealed Rust M2 executable matrix receipt (`executable_matrix.py::totals`).
///
/// Strictly enforces fail-closed non-promotion:
///   - `whole_crate_outcome == ProofStatus::Unproved`
///   - `whole_executable_outcome == ProofStatus::Unproved`
///   - `transferred == 0`
///   - `progress.discharged_by_safety == false`
///   - `complete == false` while open dynamic obligations or unselected stable cells remain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RustExecutableMatrixReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub matrix_id: String,
    pub stable_cells: u64,
    pub selected_cells: u64,
    pub missing_cells: u64,
    pub total_roots: usize,
    pub conditional_roots: usize,
    pub unproved_roots: usize,
    pub unsupported_roots: usize,
    pub transferred: usize,
    pub all_cold_equals_primed: bool,
    pub excluded_targets: Vec<String>,
    pub unstable_features: Vec<String>,
    pub whole_crate_outcome: ProofStatus,
    pub whole_executable_outcome: ProofStatus,
    pub complete: bool,
    pub progress: ProgressRecord,
    pub cells: Vec<EvaluatedRustExecutableCell>,
    pub receipt_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RustExecutableMatrixReceiptWire {
    schema_version: u32,
    kind: String,
    matrix_id: String,
    stable_cells: u64,
    selected_cells: u64,
    missing_cells: u64,
    total_roots: usize,
    conditional_roots: usize,
    unproved_roots: usize,
    unsupported_roots: usize,
    transferred: usize,
    all_cold_equals_primed: bool,
    excluded_targets: Vec<String>,
    unstable_features: Vec<String>,
    whole_crate_outcome: ProofStatus,
    whole_executable_outcome: ProofStatus,
    complete: bool,
    progress: ProgressRecord,
    cells: Vec<EvaluatedRustExecutableCell>,
    receipt_sha256: String,
}

impl<'de> Deserialize<'de> for RustExecutableMatrixReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = RustExecutableMatrixReceiptWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if raw.whole_crate_outcome != ProofStatus::Unproved
            || raw.whole_executable_outcome != ProofStatus::Unproved
        {
            return Err(serde::de::Error::custom(
                "RustExecutableMatrixReceipt cannot promote selected loaded entries to whole-crate or whole-driver proof",
            ));
        }
        if raw.transferred != 0 {
            return Err(serde::de::Error::custom(
                "RustExecutableMatrixReceipt forbids proof transfer between requests or profiles (transferred must be 0)",
            ));
        }
        if raw.complete {
            return Err(serde::de::Error::custom(
                "RustExecutableMatrixReceipt cannot claim complete=true while dynamic runtime obligations remain open",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            kind: raw.kind,
            matrix_id: raw.matrix_id,
            stable_cells: raw.stable_cells,
            selected_cells: raw.selected_cells,
            missing_cells: raw.missing_cells,
            total_roots: raw.total_roots,
            conditional_roots: raw.conditional_roots,
            unproved_roots: raw.unproved_roots,
            unsupported_roots: raw.unsupported_roots,
            transferred: raw.transferred,
            all_cold_equals_primed: raw.all_cold_equals_primed,
            excluded_targets: raw.excluded_targets,
            unstable_features: raw.unstable_features,
            whole_crate_outcome: raw.whole_crate_outcome,
            whole_executable_outcome: raw.whole_executable_outcome,
            complete: raw.complete,
            progress: raw.progress,
            cells: raw.cells,
            receipt_sha256: raw.receipt_sha256,
        })
    }
}

impl RustExecutableMatrixReceipt {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            all_cold_equals_primed: bool,
            cells: &'a [EvaluatedRustExecutableCell],
            complete: bool,
            conditional_roots: usize,
            excluded_targets: &'a [String],
            kind: &'a str,
            matrix_id: &'a str,
            missing_cells: u64,
            progress: &'a ProgressRecord,
            schema_version: u32,
            selected_cells: u64,
            stable_cells: u64,
            total_roots: usize,
            transferred: usize,
            unproved_roots: usize,
            unstable_features: &'a [String],
            unsupported_roots: usize,
            whole_crate_outcome: ProofStatus,
            whole_executable_outcome: ProofStatus,
        }
        Ok(canonical_json_sha256(&Seal {
            all_cold_equals_primed: self.all_cold_equals_primed,
            cells: &self.cells,
            complete: self.complete,
            conditional_roots: self.conditional_roots,
            excluded_targets: &self.excluded_targets,
            kind: &self.kind,
            matrix_id: &self.matrix_id,
            missing_cells: self.missing_cells,
            progress: &self.progress,
            schema_version: self.schema_version,
            selected_cells: self.selected_cells,
            stable_cells: self.stable_cells,
            total_roots: self.total_roots,
            transferred: self.transferred,
            unproved_roots: self.unproved_roots,
            unstable_features: &self.unstable_features,
            unsupported_roots: self.unsupported_roots,
            whole_crate_outcome: self.whole_crate_outcome,
            whole_executable_outcome: self.whole_executable_outcome,
        })?)
    }

    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        if self.schema_version != RUST_EXEC_MATRIX_SCHEMA_VERSION
            || self.kind != RUST_EXEC_MATRIX_KIND
        {
            return Err(ExecError::ReceiptIntegrity(
                "unexpected RustExecutableMatrixReceipt schema_version or kind".to_string(),
            ));
        }
        self.progress.validate()?;
        if self.whole_crate_outcome != ProofStatus::Unproved
            || self.whole_executable_outcome != ProofStatus::Unproved
            || self.transferred != 0
            || self.complete
        {
            return Err(ExecError::ReceiptIntegrity(
                "RustExecutableMatrixReceipt violated non-promotion or zero-transfer invariant"
                    .to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.receipt_sha256)
            || self.compute_sha256()? != self.receipt_sha256
        {
            return Err(ExecError::ReceiptIntegrity(
                "RustExecutableMatrixReceipt SHA-256 mismatch".to_string(),
            ));
        }
        Ok(())
    }
}

/// Evaluate the Rust multi-profile/multi-request executable matrix fail-closed
/// (`verification/executable_matrix.py`).
pub fn evaluate_rust_executable_matrix(
    input: &RustExecutableMatrixInput,
) -> Result<RustExecutableMatrixReceipt, ExecError> {
    if input.matrix_id.trim().is_empty() {
        return Err(ExecError::Matrix("matrix_id must be non-empty".to_string()));
    }
    if input.requests.is_empty() {
        return Err(ExecError::Matrix(
            "at least one feature request is required".to_string(),
        ));
    }
    if !is_valid_sha256_hex(&input.space.cargo_inputs_sha256) {
        return Err(ExecError::Matrix(
            "space.cargo_inputs_sha256 must be a valid 64-hex SHA-256".to_string(),
        ));
    }

    // 1. Validate planned `(request_digest, profile)` cells across BOTH dev and release
    let mut planned: BTreeSet<(String, LoadedTagProfile)> = BTreeSet::new();
    for req in &input.requests {
        req.validate_against(&input.space.axes)?;
        let digest = req.canonical_digest()?;
        for prof in [LoadedTagProfile::Dev, LoadedTagProfile::Release] {
            if !planned.insert((digest.clone(), prof)) {
                return Err(ExecError::Matrix(format!(
                    "duplicate feature request in matrix input: {req:?}"
                )));
            }
        }
    }
    let expected_cell_count = 2 * input.requests.len();
    if input.cells.len() != expected_cell_count {
        return Err(ExecError::Matrix(format!(
            "missing or extra executable matrix cells: got {}, expected {expected_cell_count} (dev + release per request)",
            input.cells.len()
        )));
    }

    let expected_open: BTreeMap<String, String> = RUNTIME_OPEN_OBLIGATIONS
        .iter()
        .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
        .collect();

    let mut actual: BTreeSet<(String, LoadedTagProfile)> = BTreeSet::new();
    let mut evaluated_cells = Vec::with_capacity(input.cells.len());
    let mut total_roots = 0usize;
    let mut total_cond = 0usize;
    let mut total_unproved = 0usize;
    let mut total_unsupported = 0usize;

    for cell in &input.cells {
        cell.request.validate_against(&input.space.axes)?;
        let req_digest = cell.request.canonical_digest()?;
        let key = (req_digest.clone(), cell.profile);
        if !planned.contains(&key) || !actual.insert(key) {
            return Err(ExecError::Matrix(format!(
                "unexpected or duplicate executable cell for request `{req_digest}` profile `{:?}`",
                cell.profile
            )));
        }
        if cell.source_revision.trim().is_empty() || cell.source_dirty {
            return Err(ExecError::Matrix(
                "dirty or unrevisioned source tree rejected in Rust executable matrix".to_string(),
            ));
        }
        if cell.cargo_inputs_sha256 != input.space.cargo_inputs_sha256 {
            return Err(ExecError::Matrix(
                "cell Cargo inputs SHA-256 differs from declared request space".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&cell.cold_semantic_digest)
            || !is_valid_sha256_hex(&cell.primed_semantic_digest)
        {
            return Err(ExecError::Matrix(
                "cold/primed semantic digests must be valid 64-hex SHA-256".to_string(),
            ));
        }
        let cold_eq_primed = cell.cold_semantic_digest == cell.primed_semantic_digest;
        if !cold_eq_primed {
            return Err(ExecError::Matrix(format!(
                "cold vs primed (clean vs incremental) divergence in profile `{:?}`: cold={} != primed={}",
                cell.profile, cell.cold_semantic_digest, cell.primed_semantic_digest
            )));
        }

        // Verify runtime inventory & loaded-tag receipt binding
        if cell.runtime_inventory.executable_outcome != ProofStatus::Unproved
            || cell.runtime_inventory.open_obligations != expected_open
            || cell.runtime_inventory.compute_sha256()? != cell.runtime_inventory.receipt_sha256
        {
            return Err(ExecError::Matrix(
                "invalid or tampered RuntimeLinkInventoryReceipt in matrix cell".to_string(),
            ));
        }
        cell.loaded_tag_receipt.verify_integrity()?;
        if cell.loaded_tag_receipt.profile != cell.profile {
            return Err(ExecError::Matrix(
                "loaded-tag receipt profile disagrees with matrix cell profile".to_string(),
            ));
        }
        if cell.loaded_tag_receipt.executable_sha256 != cell.runtime_inventory.executable_sha256 {
            return Err(ExecError::Matrix(
                "loaded-tag receipt executable SHA-256 disagrees with runtime link inventory"
                    .to_string(),
            ));
        }

        // Check roots accounting & strict non-promotion
        let mut cond_count = 0usize;
        let mut unproved_count = 0usize;
        let mut unsupported_count = 0usize;
        let mut required_seen: BTreeMap<String, usize> = BTreeMap::new();

        for (def_id, root) in &cell.roots {
            if def_id != &root.definition_id {
                return Err(ExecError::Matrix(format!(
                    "root key `{def_id}` != definition_id `{}`",
                    root.definition_id
                )));
            }
            if let Some(ref name) = root.name {
                if cell.required_operations.contains(name) {
                    *required_seen.entry(name.clone()).or_insert(0) += 1;
                    if root.linked_instances.is_empty() {
                        return Err(ExecError::Matrix(format!(
                            "missing required linked symbol for `{name}`"
                        )));
                    }
                }
            }
            let is_checked = def_id == &cell.loaded_tag_receipt.definition_id;
            if is_checked {
                if root.outcome != ProofStatus::Conditional
                    || root.emitted_instances != vec![cell.loaded_tag_receipt.instance_id.clone()]
                    || root.linked_instances != vec![cell.loaded_tag_receipt.instance_id.clone()]
                    || root.certificate_sha256.as_deref()
                        != Some(cell.loaded_tag_receipt.receipt_sha256.as_str())
                {
                    return Err(ExecError::Matrix(
                        "checked predicate root has unverified copy, missing certificate, or invalid outcome"
                            .to_string(),
                    ));
                }
            } else if root.outcome == ProofStatus::Proved || root.outcome == ProofStatus::Conditional
            {
                return Err(ExecError::Matrix(format!(
                    "unchecked root `{def_id}` cannot be promoted to `{}`",
                    root.outcome
                )));
            }

            match root.outcome {
                ProofStatus::Conditional => cond_count += 1,
                ProofStatus::Unproved => unproved_count += 1,
                ProofStatus::Unsupported => unsupported_count += 1,
                other => {
                    return Err(ExecError::Matrix(format!(
                        "forbidden root outcome `{other}` in Rust executable matrix cell"
                    )));
                }
            }
        }

        if cond_count != 1 || !cell.roots.contains_key(&cell.loaded_tag_receipt.definition_id) {
            return Err(ExecError::Matrix(format!(
                "each executable matrix cell must have exactly 1 checked conditional loaded entry (got {cond_count})"
            )));
        }
        for req_op in &cell.required_operations {
            if required_seen.get(req_op).copied().unwrap_or(0) != 1 {
                return Err(ExecError::Matrix(format!(
                    "missing or duplicated required public operation `{req_op}`"
                )));
            }
        }

        total_roots += cell.roots.len();
        total_cond += cond_count;
        total_unproved += unproved_count;
        total_unsupported += unsupported_count;

        evaluated_cells.push(EvaluatedRustExecutableCell {
            request_digest: req_digest,
            request: cell.request.clone(),
            profile: cell.profile,
            executable_sha256: cell.loaded_tag_receipt.executable_sha256.clone(),
            checked_definition_id: cell.loaded_tag_receipt.definition_id.clone(),
            checked_instance_id: cell.loaded_tag_receipt.instance_id.clone(),
            checked_symbol: cell.loaded_tag_receipt.symbol.clone(),
            total_roots: cell.roots.len(),
            conditional_roots: cond_count,
            unproved_roots: unproved_count,
            unsupported_roots: unsupported_count,
            cold_equals_primed: cold_eq_primed,
            executable_outcome: ProofStatus::Unproved,
        });
    }

    if actual != planned {
        return Err(ExecError::Matrix(
            "actual executable matrix cells do not match planned (request, profile) grid"
                .to_string(),
        ));
    }

    let stable_cells = input.space.total_stable_cells()?;
    let selected_cells = actual.len() as u64;
    if selected_cells > stable_cells {
        return Err(ExecError::Matrix(
            "selected_cells exceeds declared stable request space".to_string(),
        ));
    }

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "Loaded entry safety certificates across Rust profiles never discharge runtime/driver progress"
                .to_string(),
        ],
    };
    progress.validate()?;

    let mut receipt = RustExecutableMatrixReceipt {
        schema_version: RUST_EXEC_MATRIX_SCHEMA_VERSION,
        kind: RUST_EXEC_MATRIX_KIND.to_string(),
        matrix_id: input.matrix_id.clone(),
        stable_cells,
        selected_cells,
        missing_cells: stable_cells - selected_cells,
        total_roots,
        conditional_roots: total_cond,
        unproved_roots: total_unproved,
        unsupported_roots: total_unsupported,
        transferred: 0,
        all_cold_equals_primed: true,
        excluded_targets: input.space.excluded_targets.clone(),
        unstable_features: input.space.unstable_features.clone(),
        whole_crate_outcome: ProofStatus::Unproved,
        whole_executable_outcome: ProofStatus::Unproved,
        complete: false,
        progress,
        cells: evaluated_cells,
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = receipt.compute_sha256()?;
    Ok(receipt)
}
