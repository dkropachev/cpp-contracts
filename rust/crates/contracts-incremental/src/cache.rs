//! Content-addressed incremental proof evidence store (`CacheStore`).
//!
//! Enforces fail-closed verification integrity:
//! - Rejects symlinks and path traversal at root, version directory, and entries.
//! - Keys entries by `(profile_id, profile_configuration_fingerprint, target_id,
//!   strategy, proof_scope, source_sha256, sidecar_sha256,
//!   transitive_headers_sha256, dependency_fingerprint,
//!   boundary_registry_sha256, toolchain_digest, theorem_digest, assumptions,
//!   progress_premises)`.
//! - Recomputes `record_sha256` on every lookup and fails closed on tampered
//!   entries, cross-profile swaps, stale digests, or weakened receipts.
//! - Restores `generated_inputs` identically on warm cache hits so cold and
//!   warm replay bundles match bit-for-bit.

use contracts_schema::{
    atomic_write_json, canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string,
    reject_symlink_ancestors, strict_contained_path, AnnotationStatus, ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::IncrementalError;

/// Version 1 could contain backend checks inferred from a source verdict.
/// Never reuse those entries for proof coverage.
pub const CACHE_SCHEMA_VERSION: u32 = 2;

/// Prefix for versioned proof input keys.
pub const PROOF_INPUT_KEY_PREFIX: &str = "pik:v1:";

/// Supported incremental verification strategies.
pub const VALID_STRATEGIES: &[&str] = &["shared", "async", "modular", "bounded", "concurrency"];

/// Proof scope stored in the evidence cache (strictly separated so
/// `source-contracts` evidence can NEVER satisfy `full` scope or claim `proved`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProofScope {
    Full,
    SourceProofs,
    SourceContracts,
}

impl std::fmt::Display for ProofScope {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Full => f.write_str("full"),
            Self::SourceProofs => f.write_str("source-proofs"),
            Self::SourceContracts => f.write_str("source-contracts"),
        }
    }
}

/// Validate strategy string against the closed vocabulary.
pub fn validate_strategy(strategy: &str) -> Result<(), IncrementalError> {
    if !VALID_STRATEGIES.contains(&strategy) {
        return Err(IncrementalError::Validation(format!(
            "unknown verification strategy {strategy:?} (expected one of {VALID_STRATEGIES:?})"
        )));
    }
    Ok(())
}

/// Validate a versioned proof input key (`pik:v1:<64 lowercase hex>`).
pub fn parse_proof_input_key_hex(key: &str) -> Result<&str, IncrementalError> {
    let hex_part = key.strip_prefix(PROOF_INPUT_KEY_PREFIX).ok_or_else(|| {
        IncrementalError::Integrity(format!(
            "invalid proof_input_key {key:?}: missing `{PROOF_INPUT_KEY_PREFIX}` prefix"
        ))
    })?;
    if !is_valid_sha256_hex(hex_part) {
        return Err(IncrementalError::Integrity(format!(
            "invalid proof_input_key {key:?}: digest must be 64 lowercase hex chars"
        )));
    }
    Ok(hex_part)
}

fn require_hex64(field: &str, value: &str) -> Result<(), IncrementalError> {
    if !is_valid_sha256_hex(value) {
        return Err(IncrementalError::Validation(format!(
            "field `{field}` must be a valid 64-char lowercase SHA-256 hex digest (got {value:?})"
        )));
    }
    Ok(())
}

fn canonical_sorted_dedup(values: &[String]) -> Vec<String> {
    let set: BTreeSet<String> = values.iter().cloned().collect();
    set.into_iter().collect()
}

/// All cryptographic inputs that uniquely determine a reusable proof cache entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CacheKeyInputs {
    pub profile_id: String,
    pub profile_configuration_fingerprint: String,
    pub target_id: String,
    pub qualified_name: String,
    pub strategy: String,
    pub proof_scope: ProofScope,
    pub source_sha256: String,
    pub sidecar_sha256: String,
    pub transitive_headers_sha256: String,
    pub dependency_fingerprint: String,
    pub boundary_registry_sha256: String,
    pub toolchain_digest: String,
    pub theorem_digest: String,
    #[serde(default)]
    pub assumptions: Vec<String>,
    #[serde(default)]
    pub progress_premises: Vec<String>,
    /// Optional SHA-256 of the generator input (e.g. `.rl` / `.proto`) for build-generated C++ targets.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generator_input_sha256: Option<String>,
    /// Optional SHA-256 of the resolved build-generated C++ file (e.g. `.hh` / `.cc`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generated_output_sha256: Option<String>,
}

#[derive(Serialize)]
struct CanonicalKeyPayload<'a> {
    assumptions: Vec<String>,
    boundary_registry_sha256: &'a str,
    dependency_fingerprint: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    generated_output_sha256: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    generator_input_sha256: Option<&'a str>,
    profile_configuration_fingerprint: &'a str,
    profile_id: &'a str,
    progress_premises: Vec<String>,
    proof_scope: ProofScope,
    qualified_name: &'a str,
    schema_version: u32,
    sidecar_sha256: &'a str,
    source_sha256: &'a str,
    strategy: &'a str,
    target_id: &'a str,
    theorem_digest: &'a str,
    toolchain_digest: &'a str,
    transitive_headers_sha256: &'a str,
}

/// Immutable inputs paired with the key derived from them. Only
/// `CacheKeyInputs::prepare` constructs this pair, never the cache file.
#[derive(Debug)]
pub struct PreparedCacheKey {
    inputs: CacheKeyInputs,
    key: String,
}

impl PreparedCacheKey {
    pub fn inputs(&self) -> &CacheKeyInputs {
        &self.inputs
    }

    pub fn key(&self) -> &str {
        &self.key
    }

    pub fn into_key(self) -> String {
        self.key
    }
}

impl CacheKeyInputs {
    /// Validate and derive the key once for lookup, entry construction and storage.
    pub fn prepare(self) -> Result<PreparedCacheKey, IncrementalError> {
        let key = self.compute_key()?;
        Ok(PreparedCacheKey { inputs: self, key })
    }

    /// Validate every field fail-closed and return canonical `pik:v1:<hex64>`.
    pub fn compute_key(&self) -> Result<String, IncrementalError> {
        self.validate()?;
        let payload = CanonicalKeyPayload {
            assumptions: canonical_sorted_dedup(&self.assumptions),
            boundary_registry_sha256: &self.boundary_registry_sha256,
            dependency_fingerprint: &self.dependency_fingerprint,
            generated_output_sha256: self.generated_output_sha256.as_deref(),
            generator_input_sha256: self.generator_input_sha256.as_deref(),
            profile_configuration_fingerprint: &self.profile_configuration_fingerprint,
            profile_id: &self.profile_id,
            progress_premises: canonical_sorted_dedup(&self.progress_premises),
            proof_scope: self.proof_scope,
            qualified_name: &self.qualified_name,
            schema_version: CACHE_SCHEMA_VERSION,
            sidecar_sha256: &self.sidecar_sha256,
            source_sha256: &self.source_sha256,
            strategy: &self.strategy,
            target_id: &self.target_id,
            theorem_digest: &self.theorem_digest,
            toolchain_digest: &self.toolchain_digest,
            transitive_headers_sha256: &self.transitive_headers_sha256,
        };
        let digest = canonical_json_sha256(&payload)?;
        Ok(format!("{PROOF_INPUT_KEY_PREFIX}{digest}"))
    }

    /// Validate non-empty identifiers, strategy, and 64-hex digests.
    pub fn validate(&self) -> Result<(), IncrementalError> {
        if self.profile_id.trim().is_empty() {
            return Err(IncrementalError::Validation(
                "profile_id must be non-empty".to_string(),
            ));
        }
        if self.target_id.trim().is_empty() {
            return Err(IncrementalError::Validation(
                "target_id must be non-empty".to_string(),
            ));
        }
        if self.qualified_name.trim().is_empty() {
            return Err(IncrementalError::Validation(
                "qualified_name must be non-empty".to_string(),
            ));
        }
        validate_strategy(&self.strategy)?;
        require_hex64(
            "profile_configuration_fingerprint",
            &self.profile_configuration_fingerprint,
        )?;
        require_hex64("source_sha256", &self.source_sha256)?;
        require_hex64("sidecar_sha256", &self.sidecar_sha256)?;
        require_hex64("transitive_headers_sha256", &self.transitive_headers_sha256)?;
        require_hex64("dependency_fingerprint", &self.dependency_fingerprint)?;
        require_hex64("boundary_registry_sha256", &self.boundary_registry_sha256)?;
        require_hex64("toolchain_digest", &self.toolchain_digest)?;
        require_hex64("theorem_digest", &self.theorem_digest)?;
        if self.generator_input_sha256.is_some() != self.generated_output_sha256.is_some() {
            return Err(IncrementalError::Validation(
                "generator_input_sha256 and generated_output_sha256 must either both be set or both be absent"
                    .to_string(),
            ));
        }
        if let Some(ref s) = self.generator_input_sha256 {
            require_hex64("generator_input_sha256", s)?;
        }
        if let Some(ref s) = self.generated_output_sha256 {
            require_hex64("generated_output_sha256", s)?;
        }
        Ok(())
    }
}

/// Cryptographic receipt for an individual verification stage check.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckReceipt {
    pub status: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub log_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub selected_verdict: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub retained_artifacts: Option<BTreeMap<String, String>>,
}

/// Validate that a checks map carries required checked receipts for `proof_scope`
/// and `outcome`.
pub fn validate_required_check_receipts(
    checks: &BTreeMap<String, CheckReceipt>,
    proof_scope: ProofScope,
    outcome: ProofStatus,
) -> Result<(), IncrementalError> {
    // Source binding and source contract kernel receipts are always required
    // for storable or passing evidence.
    let require_checked = |name: &str, require_log_sha: bool| -> Result<&CheckReceipt, IncrementalError> {
        let receipt = checks.get(name).ok_or_else(|| {
            IncrementalError::Validation(format!(
                "missing required check receipt `{name}`"
            ))
        })?;
        if receipt.status != "checked" {
            return Err(IncrementalError::Validation(format!(
                "check receipt `{name}` must have status `checked` (got {:?})",
                receipt.status
            )));
        }
        if require_log_sha {
            let log_sha = receipt.log_sha256.as_deref().ok_or_else(|| {
                IncrementalError::Validation(format!(
                    "check receipt `{name}` is missing required `log_sha256`"
                ))
            })?;
            require_hex64(&format!("checks.{name}.log_sha256"), log_sha)?;
        }
        Ok(receipt)
    };

    require_checked("source_to_model", false)?;
    require_checked("source_contract", false)?;
    require_checked("source_contract_kernel", true)?;

    // Every check present in `checks` MUST have status == "checked" (fail closed on
    // any failed, skipped, unproved, or unknown extra check!).
    for (name, receipt) in checks {
        if receipt.status != "checked" {
            return Err(IncrementalError::Validation(format!(
                "check receipt `{name}` must have status `checked` (got {:?})",
                receipt.status
            )));
        }
        if name.starts_with("kernel:") {
            let log_sha = receipt.log_sha256.as_deref().ok_or_else(|| {
                IncrementalError::Validation(format!(
                    "obligation kernel receipt `{name}` is missing `log_sha256`"
                ))
            })?;
            require_hex64(&format!("checks.{name}.log_sha256"), log_sha)?;
        }
    }

    if proof_scope == ProofScope::Full && matches!(outcome, ProofStatus::Proved | ProofStatus::Conditional) {
        if checks.contains_key("declaration_hygiene") {
            return Err(IncrementalError::Validation(
                "executable verdict cannot carry declaration_hygiene receipt".to_string(),
            ));
        }
        let mir = require_checked("ir_to_rattle_mir", false)?;
        let bag = require_checked("backend_action_graph", false)?;
        let mir_verdict = mir.selected_verdict.as_deref().filter(|s| !s.is_empty()).ok_or_else(|| {
            IncrementalError::Validation(
                "ir_to_rattle_mir receipt missing `selected_verdict`".to_string(),
            )
        })?;
        let bag_verdict = bag.selected_verdict.as_deref().filter(|s| !s.is_empty()).ok_or_else(|| {
            IncrementalError::Validation(
                "backend_action_graph receipt missing `selected_verdict`".to_string(),
            )
        })?;
        if mir_verdict != bag_verdict {
            return Err(IncrementalError::Validation(format!(
                "ir_to_rattle_mir selected_verdict ({mir_verdict:?}) disagrees with backend_action_graph ({bag_verdict:?})"
            )));
        }
        let verdict_consistent = match outcome {
            ProofStatus::Proved => mir_verdict == "proved",
            ProofStatus::Conditional => matches!(mir_verdict, "conditional" | "proved"),
            _ => false,
        };
        if !verdict_consistent {
            return Err(IncrementalError::Validation(format!(
                "ir_to_rattle_mir selected_verdict ({mir_verdict:?}) is incompatible with target outcome `{outcome}`"
            )));
        }
        let retained = mir.retained_artifacts.as_ref().ok_or_else(|| {
            IncrementalError::Validation(
                "ir_to_rattle_mir receipt missing `retained_artifacts`".to_string(),
            )
        })?;
        for req_key in [
            "checked-artifacts/checked",
            "checked-artifacts/checked.verdict",
            "checked-artifacts/checked.theorem",
        ] {
            let digest = retained.get(req_key).ok_or_else(|| {
                IncrementalError::Validation(format!(
                    "ir_to_rattle_mir retained_artifacts missing `{req_key}`"
                ))
            })?;
            require_hex64(req_key, digest)?;
        }
        if retained.get("checked-artifacts/checked") != retained.get("checked-artifacts/checked.verdict")
        {
            return Err(IncrementalError::Validation(
                "retained_artifacts `checked-artifacts/checked` must match `checked-artifacts/checked.verdict`"
                    .to_string(),
            ));
        }
    } else if outcome.is_declaration_discharged() {
        if proof_scope == ProofScope::SourceContracts {
            return Err(IncrementalError::Validation(format!(
                "source-contracts scope cannot carry declaration verdict `{outcome}`"
            )));
        }
        if checks.contains_key("ir_to_rattle_mir") || checks.contains_key("backend_action_graph") {
            return Err(IncrementalError::Validation(format!(
                "non-body declaration outcome `{outcome}` cannot carry executable backend checks"
            )));
        }
        let decl = require_checked("declaration_hygiene", true)?;
        let decl_verdict = decl
            .selected_verdict
            .as_deref()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                IncrementalError::Validation(
                    "declaration_hygiene receipt missing `selected_verdict`".to_string(),
                )
            })?;
        let expected_verdict = outcome.to_string();
        if decl_verdict != expected_verdict {
            return Err(IncrementalError::Validation(format!(
                "declaration_hygiene selected_verdict ({decl_verdict:?}) disagrees with target outcome `{outcome}`"
            )));
        }
        let retained = decl.retained_artifacts.as_ref().ok_or_else(|| {
            IncrementalError::Validation(
                "declaration_hygiene receipt missing `retained_artifacts`".to_string(),
            )
        })?;
        for req_key in [
            "checked-artifacts/declaration",
            "checked-artifacts/declaration.verdict",
            "checked-artifacts/ast_body",
            "checked-artifacts/antt_lib",
        ] {
            let digest = retained.get(req_key).ok_or_else(|| {
                IncrementalError::Validation(format!(
                    "declaration_hygiene retained_artifacts missing `{req_key}`"
                ))
            })?;
            require_hex64(req_key, digest)?;
        }
        if retained.get("checked-artifacts/declaration")
            != retained.get("checked-artifacts/declaration.verdict")
        {
            return Err(IncrementalError::Validation(
                "declaration_hygiene retained_artifacts `checked-artifacts/declaration` must match `checked-artifacts/declaration.verdict`"
                    .to_string(),
            ));
        }
    }

    Ok(())
}

/// Immutable on-disk incremental proof cache entry (`#[serde(deny_unknown_fields)]`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CacheEntry {
    pub schema_version: u32,
    pub proof_input_key: String,
    pub profile_id: String,
    pub profile_configuration_fingerprint: String,
    pub target_id: String,
    pub qualified_name: String,
    pub strategy: String,
    pub proof_scope: ProofScope,
    pub source_sha256: String,
    pub sidecar_sha256: String,
    pub transitive_headers_sha256: String,
    pub dependency_fingerprint: String,
    pub boundary_registry_sha256: String,
    pub toolchain_digest: String,
    pub theorem_digest: String,
    pub annotation_status: AnnotationStatus,
    pub outcome: ProofStatus,
    pub assumptions: Vec<String>,
    pub progress: ProgressRecord,
    pub checks: BTreeMap<String, CheckReceipt>,
    pub obligations: BTreeMap<String, String>,
    /// Deterministic generated verification inputs restored identically on warm hits.
    pub generated_inputs: BTreeMap<String, Value>,
    pub record_sha256: String,
}

#[derive(Serialize)]
struct CacheEntryBodyForHash<'a> {
    annotation_status: AnnotationStatus,
    assumptions: &'a [String],
    boundary_registry_sha256: &'a str,
    checks: &'a BTreeMap<String, CheckReceipt>,
    dependency_fingerprint: &'a str,
    generated_inputs: &'a BTreeMap<String, Value>,
    obligations: &'a BTreeMap<String, String>,
    outcome: ProofStatus,
    profile_configuration_fingerprint: &'a str,
    profile_id: &'a str,
    progress: &'a ProgressRecord,
    proof_input_key: &'a str,
    proof_scope: ProofScope,
    qualified_name: &'a str,
    schema_version: u32,
    sidecar_sha256: &'a str,
    source_sha256: &'a str,
    strategy: &'a str,
    target_id: &'a str,
    theorem_digest: &'a str,
    toolchain_digest: &'a str,
    transitive_headers_sha256: &'a str,
}

impl CacheEntry {
    /// Compute canonical SHA-256 over all entry fields excluding `record_sha256`.
    pub fn compute_record_sha256(&self) -> Result<String, IncrementalError> {
        let body = CacheEntryBodyForHash {
            annotation_status: self.annotation_status,
            assumptions: &self.assumptions,
            boundary_registry_sha256: &self.boundary_registry_sha256,
            checks: &self.checks,
            dependency_fingerprint: &self.dependency_fingerprint,
            generated_inputs: &self.generated_inputs,
            obligations: &self.obligations,
            outcome: self.outcome,
            profile_configuration_fingerprint: &self.profile_configuration_fingerprint,
            profile_id: &self.profile_id,
            progress: &self.progress,
            proof_input_key: &self.proof_input_key,
            proof_scope: self.proof_scope,
            qualified_name: &self.qualified_name,
            schema_version: self.schema_version,
            sidecar_sha256: &self.sidecar_sha256,
            source_sha256: &self.source_sha256,
            strategy: &self.strategy,
            target_id: &self.target_id,
            theorem_digest: &self.theorem_digest,
            toolchain_digest: &self.toolchain_digest,
            transitive_headers_sha256: &self.transitive_headers_sha256,
        };
        Ok(canonical_json_sha256(&body)?)
    }

    /// Construct a sealed `CacheEntry` from validated key inputs and proof results.
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        prepared: &PreparedCacheKey,
        annotation_status: AnnotationStatus,
        outcome: ProofStatus,
        progress: ProgressRecord,
        checks: BTreeMap<String, CheckReceipt>,
        obligations: BTreeMap<String, String>,
        generated_inputs: BTreeMap<String, Value>,
    ) -> Result<Self, IncrementalError> {
        let key_inputs = prepared.inputs();
        let sorted_assumptions = canonical_sorted_dedup(&key_inputs.assumptions);
        let mut normalized_progress = progress;
        normalized_progress.premises = canonical_sorted_dedup(&key_inputs.progress_premises);

        let mut entry = Self {
            schema_version: CACHE_SCHEMA_VERSION,
            proof_input_key: prepared.key.clone(),
            profile_id: key_inputs.profile_id.clone(),
            profile_configuration_fingerprint: key_inputs.profile_configuration_fingerprint.clone(),
            target_id: key_inputs.target_id.clone(),
            qualified_name: key_inputs.qualified_name.clone(),
            strategy: key_inputs.strategy.clone(),
            proof_scope: key_inputs.proof_scope,
            source_sha256: key_inputs.source_sha256.clone(),
            sidecar_sha256: key_inputs.sidecar_sha256.clone(),
            transitive_headers_sha256: key_inputs.transitive_headers_sha256.clone(),
            dependency_fingerprint: key_inputs.dependency_fingerprint.clone(),
            boundary_registry_sha256: key_inputs.boundary_registry_sha256.clone(),
            toolchain_digest: key_inputs.toolchain_digest.clone(),
            theorem_digest: key_inputs.theorem_digest.clone(),
            annotation_status,
            outcome,
            assumptions: sorted_assumptions,
            progress: normalized_progress,
            checks,
            obligations,
            generated_inputs,
            record_sha256: String::new(),
        };
        entry.validate_semantics()?;
        entry.record_sha256 = entry.compute_record_sha256()?;
        Ok(entry)
    }

    /// Validate stage separation, progress separation, boundary non-promotion,
    /// and checked receipts fail-closed.
    pub fn validate_semantics(&self) -> Result<(), IncrementalError> {
        if self.schema_version != CACHE_SCHEMA_VERSION {
            return Err(IncrementalError::Integrity(format!(
                "unsupported cache entry schema_version {} (expected {CACHE_SCHEMA_VERSION})",
                self.schema_version
            )));
        }
        validate_strategy(&self.strategy)?;
        self.progress.validate()?;
        if self.progress.outcome == ProofStatus::Proved {
            return Err(IncrementalError::Validation(
                "progress.outcome cannot claim unconditional `proved`".to_string(),
            ));
        }

        if self.annotation_status != AnnotationStatus::Ready {
            return Err(IncrementalError::Validation(format!(
                "cannot store/reuse non-ready annotation_status `{}` as checked evidence",
                self.annotation_status
            )));
        }

        match self.proof_scope {
            ProofScope::Full | ProofScope::SourceProofs => {
                if !self.outcome.is_discharged() {
                    return Err(IncrementalError::Validation(format!(
                        "cannot store non-discharged outcome `{}` in `{}` evidence cache",
                        self.outcome, self.proof_scope
                    )));
                }
                if self.outcome == ProofStatus::Proved && !self.assumptions.is_empty() {
                    return Err(IncrementalError::Validation(
                        "cannot claim unconditional `proved` when external assumptions are non-empty"
                            .to_string(),
                    ));
                }
                if self.outcome == ProofStatus::AssumedBoundary && self.assumptions.is_empty() {
                    return Err(IncrementalError::Validation(
                        "cannot store `assumed-boundary` without explicit #219 boundary assumptions"
                            .to_string(),
                    ));
                }
            }
            ProofScope::SourceContracts => {
                if self.outcome != ProofStatus::Unproved {
                    return Err(IncrementalError::Validation(format!(
                        "source-contracts evidence must retain outcome `unproved` (got `{}`)",
                        self.outcome
                    )));
                }
            }
        }

        if self.obligations.is_empty() {
            return Err(IncrementalError::Validation(
                "storable cache entry must record at least one verified obligation".to_string(),
            ));
        }
        for (k, v) in &self.obligations {
            if k.trim().is_empty() || v.trim().is_empty() {
                return Err(IncrementalError::Validation(
                    "storable cache entry obligations must have non-empty keys and values"
                        .to_string(),
                ));
            }
        }

        validate_required_check_receipts(&self.checks, self.proof_scope, self.outcome)?;
        Ok(())
    }
}

/// Content-addressed incremental cache store backed by atomic JSON files under `<root>/v2/`.
#[derive(Debug, Clone)]
pub struct CacheStore {
    root: PathBuf,
    version_dir: PathBuf,
}

impl CacheStore {
    /// Open or create a fail-closed cache store at `root`, rejecting symlinked
    /// roots, ancestors, or version directories.
    pub fn open(root: &Path) -> Result<Self, IncrementalError> {
        reject_symlink_ancestors(root, None)?;
        if let Ok(meta) = fs::symlink_metadata(root) {
            if meta.file_type().is_symlink() {
                return Err(IncrementalError::Integrity(format!(
                    "refusing symlinked cache store root `{}`",
                    root.display()
                )));
            }
            if !meta.file_type().is_dir() {
                return Err(IncrementalError::Integrity(format!(
                    "cache store root `{}` is not a directory",
                    root.display()
                )));
            }
        } else {
            fs::create_dir_all(root).map_err(|source| IncrementalError::Io {
                path: root.to_path_buf(),
                source,
            })?;
            reject_symlink_ancestors(root, None)?;
        }

        let version_rel = format!("v{CACHE_SCHEMA_VERSION}");
        let version_dir = strict_contained_path(root, &version_rel)?;
        if let Ok(meta) = fs::symlink_metadata(&version_dir) {
            if meta.file_type().is_symlink() {
                return Err(IncrementalError::Integrity(format!(
                    "refusing symlinked cache version directory `{}`",
                    version_dir.display()
                )));
            }
            if !meta.file_type().is_dir() {
                return Err(IncrementalError::Integrity(format!(
                    "cache version path `{}` is not a directory",
                    version_dir.display()
                )));
            }
        } else {
            fs::create_dir(&version_dir).map_err(|source| IncrementalError::Io {
                path: version_dir.clone(),
                source,
            })?;
        }

        Ok(Self {
            root: root.to_path_buf(),
            version_dir,
        })
    }

    /// Return the cache store root directory.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Resolve the on-disk path for a validated `proof_input_key`.
    pub fn entry_path(&self, proof_input_key: &str) -> Result<PathBuf, IncrementalError> {
        let hex_part = parse_proof_input_key_hex(proof_input_key)?;
        let rel = format!("v{CACHE_SCHEMA_VERSION}/{hex_part}.json");
        Ok(strict_contained_path(&self.root, &rel)?)
    }

    /// Persist a validated `CacheEntry` atomically, refusing symlinks.
    pub fn store(
        &self,
        prepared: &PreparedCacheKey,
        entry: &CacheEntry,
    ) -> Result<PathBuf, IncrementalError> {
        let expected_key = prepared.key();
        if entry.proof_input_key != expected_key {
            return Err(IncrementalError::Integrity(format!(
                "cache entry proof_input_key `{}` does not match computed key `{expected_key}`",
                entry.proof_input_key
            )));
        }
        self.verify_entry_matches_inputs(entry, prepared.inputs(), expected_key)?;
        entry.validate_semantics()?;

        let expected_sha = entry.compute_record_sha256()?;
        if entry.record_sha256 != expected_sha {
            return Err(IncrementalError::Integrity(format!(
                "cache entry record_sha256 `{}` does not match computed digest `{expected_sha}`",
                entry.record_sha256
            )));
        }

        reject_symlink_ancestors(&self.version_dir, Some(&self.root))?;
        let path = self.entry_path(expected_key)?;
        atomic_write_json(&path, entry)?;
        Ok(path)
    }

    /// Look up a cached entry by its prepared key and verify it against the inputs.
    ///
    /// - Returns `Ok(None)` ONLY when no entry file exists for this key.
    /// - Returns `Err(IncrementalError::Integrity(_))` fail-closed if the file
    ///   is a symlink, corrupt JSON, has unknown fields, fails `record_sha256`
    ///   recomputation (tampered!), fails any key-dimension check (cross-profile
    ///   swap, stale digest, altered assumptions/premises), or fails soundness/receipt checks!
    pub fn lookup(
        &self,
        prepared: &PreparedCacheKey,
    ) -> Result<Option<CacheEntry>, IncrementalError> {
        let expected_key = prepared.key();
        let path = self.entry_path(expected_key)?;

        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(IncrementalError::Integrity(format!(
                        "refusing symlinked cache entry `{}`",
                        path.display()
                    )));
                }
                if !meta.file_type().is_file() {
                    return Err(IncrementalError::Integrity(format!(
                        "cache entry `{}` is not a regular file",
                        path.display()
                    )));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(source) => return Err(IncrementalError::Io { path, source }),
        }

        let raw = read_regular_to_string(&path)?;
        let entry: CacheEntry = serde_json::from_str(&raw).map_err(|e| {
            IncrementalError::Integrity(format!(
                "corrupt or invalid schema in cache entry `{}`: {e}",
                path.display()
            ))
        })?;

        // Recompute cryptographic record digest BEFORE trusting any field.
        let recomputed_sha = entry.compute_record_sha256()?;
        if !is_valid_sha256_hex(&entry.record_sha256) || entry.record_sha256 != recomputed_sha {
            return Err(IncrementalError::Integrity(format!(
                "tampered cache entry `{}`: record_sha256 `{}` != recomputed `{recomputed_sha}`",
                path.display(),
                entry.record_sha256
            )));
        }

        self.verify_entry_matches_inputs(&entry, prepared.inputs(), expected_key)?;
        entry.validate_semantics()?;

        Ok(Some(entry))
    }

    fn verify_entry_matches_inputs(
        &self,
        entry: &CacheEntry,
        inputs: &CacheKeyInputs,
        expected_key: &str,
    ) -> Result<(), IncrementalError> {
        if entry.proof_input_key != expected_key {
            return Err(IncrementalError::Integrity(format!(
                "cache entry key mismatch: stored `{}` != expected `{expected_key}`",
                entry.proof_input_key
            )));
        }
        if entry.profile_id != inputs.profile_id {
            return Err(IncrementalError::Integrity(format!(
                "cross-profile cache swap rejected: stored `{}` != expected `{}`",
                entry.profile_id, inputs.profile_id
            )));
        }
        if entry.profile_configuration_fingerprint != inputs.profile_configuration_fingerprint {
            return Err(IncrementalError::Integrity(format!(
                "cross-configuration cache swap rejected for profile `{}`",
                inputs.profile_id
            )));
        }
        if entry.target_id != inputs.target_id || entry.qualified_name != inputs.qualified_name {
            return Err(IncrementalError::Integrity(format!(
                "cross-target cache swap rejected: stored `{} / {}` != expected `{} / {}`",
                entry.target_id, entry.qualified_name, inputs.target_id, inputs.qualified_name
            )));
        }
        if entry.strategy != inputs.strategy {
            return Err(IncrementalError::Integrity(format!(
                "cross-strategy cache swap rejected: stored `{}` != expected `{}`",
                entry.strategy, inputs.strategy
            )));
        }
        if entry.proof_scope != inputs.proof_scope {
            return Err(IncrementalError::Integrity(format!(
                "proof_scope mismatch rejected: stored `{}` != expected `{}`",
                entry.proof_scope, inputs.proof_scope
            )));
        }
        for (name, stored, expected) in [
            ("source_sha256", &entry.source_sha256, &inputs.source_sha256),
            ("sidecar_sha256", &entry.sidecar_sha256, &inputs.sidecar_sha256),
            (
                "transitive_headers_sha256",
                &entry.transitive_headers_sha256,
                &inputs.transitive_headers_sha256,
            ),
            (
                "dependency_fingerprint",
                &entry.dependency_fingerprint,
                &inputs.dependency_fingerprint,
            ),
            (
                "boundary_registry_sha256",
                &entry.boundary_registry_sha256,
                &inputs.boundary_registry_sha256,
            ),
            ("toolchain_digest", &entry.toolchain_digest, &inputs.toolchain_digest),
            ("theorem_digest", &entry.theorem_digest, &inputs.theorem_digest),
        ] {
            if stored != expected {
                return Err(IncrementalError::Integrity(format!(
                    "stale cache digest `{name}`: stored `{stored}` != expected `{expected}`"
                )));
            }
        }
        let expected_assumptions = canonical_sorted_dedup(&inputs.assumptions);
        if canonical_sorted_dedup(&entry.assumptions) != expected_assumptions {
            return Err(IncrementalError::Integrity(
                "stored cache assumptions differ from required target assumptions".to_string(),
            ));
        }
        let expected_premises = canonical_sorted_dedup(&inputs.progress_premises);
        if canonical_sorted_dedup(&entry.progress.premises) != expected_premises {
            return Err(IncrementalError::Integrity(
                "stored cache progress premises differ from required target premises".to_string(),
            ));
        }
        Ok(())
    }
}
