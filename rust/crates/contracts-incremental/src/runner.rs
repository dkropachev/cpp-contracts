//! End-to-end incremental verification pass orchestrating widening, content-addressed
//! caching (`CacheStore`), freshness re-validation, two-phase replay bundle export,
//! and measured telemetry.

use chrono::Utc;
use contracts_boundaries::{load_registry, BoundaryMatcher};
use contracts_schema::{
    canonical_json_sha256, is_normalized_relpath, read_regular_bytes, sha256_bytes,
    strict_contained_path, AnnotationStatus, ProgressRecord, ProofStatus,
};
use contracts_verify::{
    canonical_domain_target, emit_antt_project, validate_target_preflight, validate_target_verdict,
    ActiveBoundary, AnTTExecutor, InternalDependency, TargetVerdict, VerificationDomain,
    VerificationEngine, VerificationTarget,
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use crate::budgets::{peak_rss_kib, PhaseTelemetry};
use crate::bundle::{
    export_replay_bundle, verify_incremental_equivalence, BundleManifest, BundledFileRecord,
    BundledFileRole, BundledProfileConfig, BundledTargetVerdict, IncrementalEquivalenceReport,
    ToolchainIdentity, REPLAY_BUNDLE_KIND, REPLAY_BUNDLE_SCHEMA_VERSION,
};
use crate::cache::{
    validate_strategy, CacheEntry, CacheKeyInputs, CacheStore, CheckReceipt, PreparedCacheKey,
    ProofScope,
};
use crate::error::IncrementalError;
use crate::widening::{
    parse_and_pin_selected_sources_with_overlay, ProfileDependencyBuilder, TargetDependencyClosure,
};

/// Default explicit `#216` progress premises (safety NEVER discharges progress).
pub const DEFAULT_PROGRESS_PREMISES: &[&str] = &[
    "scheduler:entry:cooperative-reactor-poll-fairness",
    "wakeup:entry:ready-continuation-dispatch-bounded",
    "timer:entry:monotonic-clock-advancement",
    "memory:entry:bounded-allocation-without-oom-abort",
    "io:entry:kernel-completion-queue-liveness",
];

/// Output produced by a target verifier callback on a cache miss.
#[derive(Debug, Clone)]
pub struct TargetCheckOutput {
    pub outcome: ProofStatus,
    pub checks: BTreeMap<String, CheckReceipt>,
    pub obligations: BTreeMap<String, String>,
    pub generated_inputs: BTreeMap<String, Value>,
}

struct PendingStore {
    prepared: PreparedCacheKey,
    entry: CacheEntry,
    row: usize,
}

// For deferred writes the bundle gets the prepared key after publication.
// This keeps just the two independent copies needed for store validation.
fn stage_cache_entry(
    prepared: PreparedCacheKey,
    out: &TargetCheckOutput,
    progress: &ProgressRecord,
    pending: &mut Vec<PendingStore>,
    row: usize,
) -> Result<String, IncrementalError> {
    let storable = match prepared.inputs().proof_scope {
        ProofScope::Full | ProofScope::SourceProofs => out.outcome.is_discharged(),
        ProofScope::SourceContracts => out.outcome == ProofStatus::Unproved,
    };
    if !storable {
        return Ok(prepared.into_key());
    }
    let entry = CacheEntry::build(
        &prepared,
        AnnotationStatus::Ready,
        out.outcome,
        progress.clone(),
        out.checks.clone(),
        out.obligations.clone(),
        out.generated_inputs.clone(),
    )?;
    pending.push(PendingStore {
        prepared,
        entry,
        row,
    });
    Ok(String::new())
}

// Call after freshness checks and before sorting the rows.
fn publish_cache_entries(
    store: &CacheStore,
    pending: Vec<PendingStore>,
    targets: &mut [BundledTargetVerdict],
) -> Result<u64, IncrementalError> {
    let count = pending.len() as u64;
    for PendingStore {
        prepared,
        entry,
        row,
    } in pending
    {
        let target = &mut targets[row];
        if target.profile_id != entry.profile_id || target.target_id != entry.target_id {
            return Err(IncrementalError::Integrity(
                "cache publication target differs from the pending bundle row".to_string(),
            ));
        }
        store.store(&prepared, &entry)?;
        target.proof_input_key = prepared.into_key();
    }
    Ok(count)
}

/// Configuration for `run_incremental_pass`.
#[derive(Debug, Clone)]
pub struct IncrementalPassConfig {
    pub repo_root: PathBuf,
    /// Optional external `--contracts-dir` overlay holding `contracts.toml`,
    /// `boundaries.toml`, and `*.contracts.hpp` sidecars while `repo_root` stays read-only.
    pub contracts_dir: Option<PathBuf>,
    pub cache_dir: PathBuf,
    pub bundle_out_dir: PathBuf,
    pub selected_sources: Vec<String>,
    pub include_dirs: Vec<String>,
    pub profiles: BTreeMap<String, Value>,
    pub boundary_registry_relpath: String,
    pub validate_boundary_paths: bool,
    pub strategy: String,
    pub proof_scope: ProofScope,
    pub toolchain: ToolchainIdentity,
    pub source_revision: Option<String>,
    pub source_dirty: bool,
    pub progress_premises: Vec<String>,
    pub incomplete_closure_targets: BTreeSet<String>,
}

/// Result of a completed incremental pass.
#[derive(Debug, Clone)]
pub struct IncrementalPassResult {
    pub manifest: BundleManifest,
    pub telemetry: PhaseTelemetry,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub stored_entries: u64,
}

/// Target source language inferred for incremental verification dispatch.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum TargetLanguage {
    Cpp,
    Rust,
}

impl TargetLanguage {
    pub fn from_source_path(relpath: &str) -> Self {
        if relpath.ends_with(".rs") {
            Self::Rust
        } else {
            Self::Cpp
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cpp => "cpp",
            Self::Rust => "rust",
        }
    }
}

/// Build a real `contracts_verify::VerificationTarget` from a pinned
/// `TargetDependencyClosure` and `CacheKeyInputs` for either C++ or Rust targets.
pub fn build_verification_target_from_closure(
    closure: &TargetDependencyClosure,
    key_inputs: &CacheKeyInputs,
    matched_boundaries: &[String],
) -> VerificationTarget {
    let lang = TargetLanguage::from_source_path(&closure.source_relpath);
    let domain = match (key_inputs.strategy.as_str(), lang) {
        ("async", _) => VerificationDomain::AsyncFrameLifetime,
        ("concurrency", _) => VerificationDomain::Interference,
        ("bounded", _) => VerificationDomain::Loops,
        ("modular", TargetLanguage::Rust) => VerificationDomain::Loans,
        ("modular", TargetLanguage::Cpp) => VerificationDomain::Lifetime,
        _ => VerificationDomain::Scalar,
    };

    let template = canonical_domain_target(domain);

    let mut active_boundaries = Vec::new();
    for bid in matched_boundaries {
        active_boundaries.push(ActiveBoundary {
            boundary_id: bid.clone(),
            category: "registry-boundary".to_string(),
            reason: format!("matched #219 boundary `{bid}`"),
            assumption_text: if key_inputs.assumptions.is_empty() {
                format!("explicit boundary contract for `{bid}`")
            } else {
                key_inputs.assumptions.join("; ")
            },
        });
    }
    if active_boundaries.is_empty() && !key_inputs.assumptions.is_empty() {
        active_boundaries.push(ActiveBoundary {
            boundary_id: "explicit-external-assumptions".to_string(),
            category: "external-assumption".to_string(),
            reason: "target carries explicit external assumptions".to_string(),
            assumption_text: key_inputs.assumptions.join("; "),
        });
    }

    let internal_dependencies: Vec<InternalDependency> = closure
        .dependencies
        .iter()
        .filter(|d| !d.target_id.is_empty())
        .map(|d| InternalDependency {
            target_id: d.target_id.clone(),
            verified: d.status == "extracted" && closure.closure_complete,
            used_as_axiom: false,
        })
        .collect();

    VerificationTarget {
        id: closure.target_id.clone(),
        qualified_name: closure.qualified_name.clone(),
        source_file: closure.source_relpath.clone(),
        domain,
        annotation_status: AnnotationStatus::Ready,
        obligation: template.obligation,
        active_boundaries,
        internal_dependencies,
        async_progress: None,
    }
}

/// Convert a validated `contracts_verify::TargetVerdict` into a cacheable
/// `TargetCheckOutput` with cryptographic receipts and deterministic `generated_inputs`.
pub fn target_check_output_from_verdict(
    closure: &TargetDependencyClosure,
    key_inputs: &CacheKeyInputs,
    verdict: &TargetVerdict,
) -> Result<TargetCheckOutput, IncrementalError> {
    validate_target_verdict(verdict)?;
    if verdict.target_id != closure.target_id
        || verdict.qualified_name != closure.qualified_name
        || verdict.source_file != closure.source_relpath
        || key_inputs.qualified_name != closure.qualified_name
        || key_inputs.target_id != closure.target_id
        || key_inputs.profile_id != closure.profile_id
    {
        return Err(IncrementalError::Integrity(format!(
            "verification target differs from the selected closure for {} in {}",
            closure.target_id, closure.profile_id
        )));
    }

    let lang = TargetLanguage::from_source_path(&closure.source_relpath);
    let receipt_sha = match &verdict.antt_receipt {
        Some(r) => Some(canonical_json_sha256(r)?),
        None => None,
    };

    let kernel_log_sha = canonical_json_sha256(&json!({
        "target_id": closure.target_id,
        "profile_id": closure.profile_id,
        "domain": verdict.domain.as_str(),
        "family": verdict.family.to_string(),
        "theorem_names": verdict.theorem_names,
        "antt_receipt_sha256": receipt_sha,
        "sidecar_sha256": closure.sidecar_sha256,
        "dependency_fingerprint": closure.dependency_fingerprint,
        "theorem_digest": key_inputs.theorem_digest,
    }))?;

    // TargetVerdict covers a source model. It carries neither a checked
    // IR-to-MIR translation nor a backend action graph. Full verification
    // requires a checker that supplies those independent receipts.
    let effective_outcome = match verdict.proof_status {
        ProofStatus::Proved | ProofStatus::Conditional => ProofStatus::Unproved,
        other => other,
    };

    let mut checks = BTreeMap::new();
    let check_status = if matches!(
        effective_outcome,
        ProofStatus::Proved | ProofStatus::Conditional | ProofStatus::Unproved
    ) {
        "checked"
    } else {
        "refused"
    };
    checks.insert(
        "source_to_model".to_string(),
        CheckReceipt {
            status: check_status.to_string(),
            log_sha256: None,
            selected_verdict: None,
            retained_artifacts: None,
        },
    );
    checks.insert(
        "source_contract".to_string(),
        CheckReceipt {
            status: check_status.to_string(),
            log_sha256: None,
            selected_verdict: None,
            retained_artifacts: None,
        },
    );
    checks.insert(
        "source_contract_kernel".to_string(),
        CheckReceipt {
            status: check_status.to_string(),
            log_sha256: Some(kernel_log_sha.clone()),
            selected_verdict: None,
            retained_artifacts: None,
        },
    );

    let mut obligations = BTreeMap::new();
    obligations.insert(
        "source_contract".to_string(),
        closure.sidecar_relpath.clone(),
    );
    for (idx, thm) in verdict.theorem_names.iter().enumerate() {
        obligations.insert(format!("theorem:{idx}"), thm.clone());
    }

    let mut generated_inputs = BTreeMap::new();
    generated_inputs.insert(
        "model_digest".to_string(),
        json!(canonical_json_sha256(&json!({
            "profile_id": closure.profile_id,
            "target_id": closure.target_id,
            "source_sha256": closure.source_sha256,
            "sidecar_sha256": closure.sidecar_sha256,
            "dependency_fingerprint": closure.dependency_fingerprint,
            "verification_domain": verdict.domain.as_str(),
        }))?),
    );
    generated_inputs.insert("profile_id".to_string(), json!(closure.profile_id));
    generated_inputs.insert("source_file".to_string(), json!(closure.source_relpath));
    generated_inputs.insert("language".to_string(), json!(lang.as_str()));
    generated_inputs.insert(
        "verification_domain".to_string(),
        json!(verdict.domain.as_str()),
    );
    generated_inputs.insert(
        "verification_family".to_string(),
        json!(verdict.family.to_string()),
    );
    generated_inputs.insert("theorem_names".to_string(), json!(verdict.theorem_names));
    generated_inputs.insert(
        "source_model_outcome".to_string(),
        json!(verdict.proof_status),
    );
    if let Some(ref rsha) = receipt_sha {
        generated_inputs.insert("antt_receipt_sha256".to_string(), json!(rsha));
    }
    // Retain the actual theorem input identity separately from the hash of
    // the surrounding target metadata. Relabeling a fixture changes only the latter.
    if let Some(digest) = verdict
        .antt_receipt
        .as_ref()
        .and_then(|receipt| receipt.input_digests.get("src/Lib.antt"))
    {
        generated_inputs.insert("antt_lib_sha256".to_string(), json!(digest));
    }

    Ok(TargetCheckOutput {
        outcome: effective_outcome,
        checks,
        obligations,
        generated_inputs,
    })
}

/// Real in-process `contracts-verify` source-contract check (preflight validation,
/// real AnTT obligation project emission via `contracts_verify::emit_antt_project`,
/// and verdict validation) for `ProofScope::SourceContracts`.
///
/// Replaces hash-only placeholder checks while remaining deterministic on hosts
/// without container AnTT binaries (always retaining honest `ProofStatus::Unproved`
/// under `ProofScope::SourceContracts`).
pub fn contracts_verify_source_check(
    closure: &TargetDependencyClosure,
    prepared: &PreparedCacheKey,
) -> Result<TargetCheckOutput, IncrementalError> {
    let key_inputs = prepared.inputs();
    let target = build_verification_target_from_closure(closure, key_inputs, &[]);
    validate_target_preflight(&target)?;
    let emitted = emit_antt_project(&target)?;

    let mut emitted_file_digests = BTreeMap::new();
    for (rel, content) in &emitted.files {
        emitted_file_digests.insert(rel.clone(), sha256_bytes(content.as_bytes()));
    }

    let verdict = TargetVerdict {
        unwind_path: None,
        target_id: target.id.clone(),
        qualified_name: target.qualified_name.clone(),
        source_file: target.source_file.clone(),
        domain: target.domain,
        family: target.domain.family(),
        annotation_status: AnnotationStatus::Ready,
        proof_status: ProofStatus::Unproved,
        theorem_names: emitted.shown_theorems.clone(),
        active_boundaries: target.active_boundaries.clone(),
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: key_inputs.progress_premises.clone(),
        },
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: None,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic: None,
    };

    let mut out = target_check_output_from_verdict(closure, key_inputs, &verdict)?;
    out.generated_inputs.insert(
        "emitted_antt_files".to_string(),
        json!(emitted_file_digests),
    );
    Ok(out)
}

/// Build default deterministic `CheckReceipt`s for a source-contract-level check
/// (strictly `ProofStatus::Unproved` under `ProofScope::SourceContracts`).
pub fn default_source_contract_check(
    closure: &TargetDependencyClosure,
    key_inputs: &PreparedCacheKey,
) -> Result<TargetCheckOutput, IncrementalError> {
    contracts_verify_source_check(closure, key_inputs)
}

/// Run an incremental pass:
/// 1. Parse & pin selected sources, sidecars, transitive `#include` headers, and
///    `#219` boundary registry.
/// 2. Compute per-profile conservative widening graphs.
/// 3. Look up each ready target in `CacheStore` (restoring `generated_inputs`
///    identically on warm hits; failing closed on tampered or swapped entries!).
/// 4. Invoke `checker` on misses and enforce stage/boundary/progress invariants.
/// 5. Re-pin sources BEFORE persisting new cache entries (fail-closed TOCTOU guard).
/// 6. Export a sealed two-phase replay bundle into `cfg.bundle_out_dir`.
pub fn run_incremental_pass<F>(
    cfg: &IncrementalPassConfig,
    mut checker: F,
) -> Result<IncrementalPassResult, IncrementalError>
where
    F: FnMut(
        &TargetDependencyClosure,
        &PreparedCacheKey,
    ) -> Result<TargetCheckOutput, IncrementalError>,
{
    let t0 = Instant::now();
    validate_strategy(&cfg.strategy)?;
    cfg.toolchain.validate()?;

    if cfg.profiles.is_empty() {
        return Err(IncrementalError::Validation(
            "at least one profile is required".to_string(),
        ));
    }

    if cfg.bundle_out_dir.as_os_str().is_empty() {
        return Err(IncrementalError::Validation(
            "bundle_out_dir must be non-empty when exporting a replay bundle".to_string(),
        ));
    }

    let store = CacheStore::open(&cfg.cache_dir)?;

    // Ensure cache_dir and bundle_out_dir are strictly disjoint (resolving relative paths,
    // `..` segments, and nearest existing canonical ancestors).
    let norm_cache = fs_norm_prefix(&cfg.cache_dir)?;
    let norm_bundle = fs_norm_prefix(&cfg.bundle_out_dir)?;
    if norm_cache == norm_bundle
        || norm_cache.starts_with(&norm_bundle)
        || norm_bundle.starts_with(&norm_cache)
    {
        return Err(IncrementalError::Integrity(
            "cache_dir and bundle_out_dir must be strictly disjoint".to_string(),
        ));
    }

    // Load & validate #219 boundary registry fail-closed.
    let contracts_root = cfg.contracts_dir.as_deref().unwrap_or(&cfg.repo_root);
    let reg_path = strict_contained_path(contracts_root, &cfg.boundary_registry_relpath)?;
    let reg_bytes = read_regular_bytes(&reg_path)?;
    let (registry, reg_summary) =
        load_registry(&reg_path, &cfg.repo_root, cfg.validate_boundary_paths)?;
    let boundary_registry_sha256 = reg_summary.registry_sha256;
    let matcher = BoundaryMatcher::new(&registry);

    // Parse & pin selected sources + transitive includes + cross-file disjointness.
    let pinned_sources = parse_and_pin_selected_sources_with_overlay(
        &cfg.repo_root,
        cfg.contracts_dir.as_deref(),
        &cfg.selected_sources,
        &cfg.include_dirs,
    )?;

    let profile_ids: Vec<String> = cfg.profiles.keys().cloned().collect();

    // Validate distinct per-profile configuration fingerprints.
    let mut profile_cfg_fps: BTreeMap<String, String> = BTreeMap::new();
    let mut seen_fps: BTreeMap<String, String> = BTreeMap::new();
    for (pid, pcfg) in &cfg.profiles {
        let fp = canonical_json_sha256(pcfg)?;
        if let Some(prev) = seen_fps.insert(fp.clone(), pid.clone()) {
            return Err(IncrementalError::Integrity(format!(
                "cross-profile configuration collision: `{prev}` and `{pid}` share fingerprint `{fp}`"
            )));
        }
        profile_cfg_fps.insert(pid.clone(), fp);
    }

    let premises = if cfg.progress_premises.is_empty() {
        DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect()
    } else {
        let mut p = cfg.progress_premises.clone();
        p.sort();
        p.dedup();
        p
    };

    // Snapshot input digest for TOCTOU freshness verification before storing.
    let initial_input_digest = canonical_json_sha256(&json!({
        "boundary_registry_sha256": boundary_registry_sha256,
        "sources": pinned_sources.iter().map(|(k, u)| (k, (&u.source_sha256, &u.sidecar_sha256, &u.transitive_headers_sha256))).collect::<BTreeMap<_, _>>(),
    }))?;

    let mut cache_hits = 0u64;
    let mut cache_misses = 0u64;
    let mut pending_stores = Vec::new();
    let mut bundled_targets: Vec<BundledTargetVerdict> = Vec::new();
    let mut bundled_profiles: BTreeMap<String, BundledProfileConfig> = BTreeMap::new();

    let mut dep_builder = ProfileDependencyBuilder::new(&pinned_sources)?;

    for pid in &profile_ids {
        let targets = dep_builder.build_profile_targets(pid, &cfg.incomplete_closure_targets)?;
        let pcfg_val = &cfg.profiles[pid];
        let pcfg_fp = &profile_cfg_fps[pid];
        let mut profile_checked_count = 0usize;

        for (tid, closure) in &targets {
            let unit = &pinned_sources[&closure.source_relpath];
            let tgt_block = unit
                .sidecar
                .target_blocks
                .iter()
                .find(|t| {
                    t.bind.id == *tid
                        && (t.effective_profiles.is_empty()
                            || t.effective_profiles.iter().any(|p| p == pid))
                })
                .ok_or_else(|| {
                    IncrementalError::Integrity(format!(
                        "missing parsed target block `{tid}` for profile `{pid}`"
                    ))
                })?;

            // Match target against #219 boundary registry.
            let matched = matcher.match_target(
                std::slice::from_ref(&closure.qualified_name),
                std::slice::from_ref(&closure.source_relpath),
                None,
                &cfg.repo_root,
            );
            let mut matched_boundaries: Vec<String> =
                matched.iter().map(|e| e.id.clone()).collect();
            matched_boundaries.sort();
            matched_boundaries.dedup();

            let mut assumptions: Vec<String> = matched
                .iter()
                .flat_map(|e| e.required_assumptions.iter().map(|a| a.id.clone()))
                .collect();
            assumptions.sort();
            assumptions.dedup();

            let theorem_digest = canonical_json_sha256(&json!({
                "profile_id": pid,
                "target_id": tid,
                "qualified_name": closure.qualified_name,
                "block_sha256": closure.block_sha256,
                "preamble_sha256": closure.preamble_sha256,
                "assumptions": assumptions,
                "progress_premises": premises,
            }))?;

            let prepared = CacheKeyInputs {
                profile_id: pid.clone(),
                profile_configuration_fingerprint: pcfg_fp.clone(),
                target_id: tid.clone(),
                qualified_name: closure.qualified_name.clone(),
                strategy: cfg.strategy.clone(),
                proof_scope: cfg.proof_scope,
                source_sha256: closure.source_sha256.clone(),
                sidecar_sha256: closure.sidecar_sha256.clone(),
                transitive_headers_sha256: closure.transitive_headers_sha256.clone(),
                dependency_fingerprint: closure.dependency_fingerprint.clone(),
                boundary_registry_sha256: boundary_registry_sha256.clone(),
                toolchain_digest: cfg.toolchain.toolkit_digest.clone(),
                theorem_digest: theorem_digest.clone(),
                assumptions: assumptions.clone(),
                progress_premises: premises.clone(),
                generator_input_sha256: None,
                generated_output_sha256: None,
            }
            .prepare()?;

            // Pending targets or incomplete closures are NEVER cached or proved!
            if tgt_block.status != AnnotationStatus::Ready {
                bundled_targets.push(BundledTargetVerdict {
                    profile_id: pid.clone(),
                    target_id: tid.clone(),
                    qualified_name: closure.qualified_name.clone(),
                    source_file: closure.source_relpath.clone(),
                    sidecar_file: closure.sidecar_relpath.clone(),
                    annotation_status: AnnotationStatus::Pending,
                    outcome: ProofStatus::Unproved,
                    proof_input_key: prepared.into_key(),
                    theorem_digest,
                    source_sha256: closure.source_sha256.clone(),
                    sidecar_sha256: closure.sidecar_sha256.clone(),
                    transitive_headers_sha256: closure.transitive_headers_sha256.clone(),
                    dependency_fingerprint: closure.dependency_fingerprint.clone(),
                    assumptions,
                    matched_boundaries,
                    progress: ProgressRecord {
                        outcome: ProofStatus::Unproved,
                        discharged_by_safety: false,
                        premises: premises.clone(),
                    },
                    checks: BTreeMap::new(),
                    generated_inputs: BTreeMap::new(),
                    cache_hit: false,
                    target_sha256: String::new(),
                });
                continue;
            }
            if !closure.closure_complete {
                bundled_targets.push(BundledTargetVerdict {
                    profile_id: pid.clone(),
                    target_id: tid.clone(),
                    qualified_name: closure.qualified_name.clone(),
                    source_file: closure.source_relpath.clone(),
                    sidecar_file: closure.sidecar_relpath.clone(),
                    annotation_status: AnnotationStatus::Ready,
                    outcome: ProofStatus::Unsupported,
                    proof_input_key: prepared.into_key(),
                    theorem_digest,
                    source_sha256: closure.source_sha256.clone(),
                    sidecar_sha256: closure.sidecar_sha256.clone(),
                    transitive_headers_sha256: closure.transitive_headers_sha256.clone(),
                    dependency_fingerprint: closure.dependency_fingerprint.clone(),
                    assumptions,
                    matched_boundaries,
                    progress: ProgressRecord {
                        outcome: ProofStatus::Unproved,
                        discharged_by_safety: false,
                        premises: premises.clone(),
                    },
                    checks: BTreeMap::new(),
                    generated_inputs: BTreeMap::new(),
                    cache_hit: false,
                    target_sha256: String::new(),
                });
                continue;
            }

            // Look up in CacheStore (tampered/swapped entries fail closed immediately!).
            if let Some(hit) = store.lookup(&prepared)? {
                cache_hits += 1;
                if hit.outcome.is_discharged() {
                    profile_checked_count += 1;
                }
                bundled_targets.push(BundledTargetVerdict {
                    profile_id: pid.clone(),
                    target_id: tid.clone(),
                    qualified_name: closure.qualified_name.clone(),
                    source_file: closure.source_relpath.clone(),
                    sidecar_file: closure.sidecar_relpath.clone(),
                    annotation_status: AnnotationStatus::Ready,
                    outcome: hit.outcome,
                    proof_input_key: prepared.into_key(),
                    theorem_digest,
                    source_sha256: closure.source_sha256.clone(),
                    sidecar_sha256: closure.sidecar_sha256.clone(),
                    transitive_headers_sha256: closure.transitive_headers_sha256.clone(),
                    dependency_fingerprint: closure.dependency_fingerprint.clone(),
                    assumptions: hit.assumptions,
                    matched_boundaries,
                    progress: hit.progress,
                    checks: hit.checks,
                    generated_inputs: hit.generated_inputs,
                    cache_hit: true,
                    target_sha256: String::new(),
                });
                continue;
            }

            // Cache miss -> invoke target checker.
            cache_misses += 1;
            let mut out = checker(closure, &prepared)?;
            // Enforce #219 boundary non-promotion automatically if checker returned Proved with assumptions/boundaries.
            if out.outcome == ProofStatus::Proved
                && (!assumptions.is_empty() || !matched_boundaries.is_empty())
            {
                out.outcome = ProofStatus::Conditional;
            }
            if cfg.proof_scope == ProofScope::Full
                && out.outcome == ProofStatus::Unproved
                && !matched_boundaries.is_empty()
            {
                out.outcome = ProofStatus::Unsupported;
            }
            if out.outcome == ProofStatus::AssumedBoundary
                && (assumptions.is_empty() || matched_boundaries.is_empty())
            {
                return Err(IncrementalError::Validation(format!(
                    "refusing unregistered `assumed-boundary` without #219 boundary match and assumptions for `{tid}`"
                )));
            }
            if cfg.proof_scope == ProofScope::SourceContracts && out.outcome.is_discharged() {
                return Err(IncrementalError::Validation(format!(
                    "refusing stage conflation: source-contracts checker returned `{}` for `{tid}`",
                    out.outcome
                )));
            }

            let progress = ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: premises.clone(),
            };

            let proof_input_key = stage_cache_entry(
                prepared,
                &out,
                &progress,
                &mut pending_stores,
                bundled_targets.len(),
            )?;

            if out.outcome.is_discharged() {
                profile_checked_count += 1;
            }

            bundled_targets.push(BundledTargetVerdict {
                profile_id: pid.clone(),
                target_id: tid.clone(),
                qualified_name: closure.qualified_name.clone(),
                source_file: closure.source_relpath.clone(),
                sidecar_file: closure.sidecar_relpath.clone(),
                annotation_status: AnnotationStatus::Ready,
                outcome: out.outcome,
                proof_input_key,
                theorem_digest,
                source_sha256: closure.source_sha256.clone(),
                sidecar_sha256: closure.sidecar_sha256.clone(),
                transitive_headers_sha256: closure.transitive_headers_sha256.clone(),
                dependency_fingerprint: closure.dependency_fingerprint.clone(),
                assumptions,
                matched_boundaries,
                progress,
                checks: out.checks,
                generated_inputs: out.generated_inputs,
                cache_hit: false,
                target_sha256: String::new(),
            });
        }

        let std_val = pcfg_val
            .get("std")
            .and_then(Value::as_str)
            .map(ToString::to_string);
        let mode_val = pcfg_val
            .get("mode")
            .and_then(Value::as_str)
            .map(ToString::to_string);

        bundled_profiles.insert(
            pid.clone(),
            BundledProfileConfig {
                profile_id: pid.clone(),
                std: std_val,
                mode: mode_val,
                configuration: pcfg_val.clone(),
                configuration_fingerprint: pcfg_fp.clone(),
                status: "checked".to_string(),
                checked_targets: profile_checked_count,
            },
        );
    }

    drop(dep_builder);

    // Freshness re-check BEFORE storing any cache entry (TOCTOU guard).
    let fresh_sources = parse_and_pin_selected_sources_with_overlay(
        &cfg.repo_root,
        cfg.contracts_dir.as_deref(),
        &cfg.selected_sources,
        &cfg.include_dirs,
    )?;
    let (_, fresh_reg_summary) =
        load_registry(&reg_path, &cfg.repo_root, cfg.validate_boundary_paths)?;
    let fresh_reg_sha = fresh_reg_summary.registry_sha256;
    let fresh_input_digest = canonical_json_sha256(&json!({
        "boundary_registry_sha256": fresh_reg_sha,
        "sources": fresh_sources.iter().map(|(k, u)| (k, (&u.source_sha256, &u.sidecar_sha256, &u.transitive_headers_sha256))).collect::<BTreeMap<_, _>>(),
    }))?;
    if fresh_input_digest != initial_input_digest {
        return Err(IncrementalError::Integrity(
            "source, sidecar, transitive header, or boundary registry mutated during verification"
                .to_string(),
        ));
    }

    drop(fresh_sources);

    let stored_entries = publish_cache_entries(&store, pending_stores, &mut bundled_targets)?;

    // Collect all pinned files (sources, sidecars, ALL transitive headers, boundary registry, optional contracts.toml).
    let mut files = BTreeMap::new();
    let mut file_contents = BTreeMap::new();

    // Boundary registry
    files.insert(
        cfg.boundary_registry_relpath.clone(),
        BundledFileRecord {
            relpath: cfg.boundary_registry_relpath.clone(),
            bundle_relpath: format!("files/{}", cfg.boundary_registry_relpath),
            role: BundledFileRole::BoundaryRegistry,
            sha256: String::new(), // Filled from the exported bytes.
            size_bytes: reg_bytes.len() as u64,
        },
    );
    file_contents.insert(cfg.boundary_registry_relpath.clone(), reg_bytes);

    // Optional contracts.toml — only ignore genuine NotFound; propagate symlink/IO/traversal errors fail-closed!
    let mut project_manifest_path = None;
    let mut project_manifest_sha256 = None;
    let cfg_candidate = contracts_root.join("contracts.toml");
    match fs::symlink_metadata(&cfg_candidate) {
        Ok(_) => {
            let cfg_path = strict_contained_path(contracts_root, "contracts.toml")?;
            let bytes = read_regular_bytes(&cfg_path)?;
            let sha = sha256_bytes(&bytes);
            project_manifest_path = Some("contracts.toml".to_string());
            project_manifest_sha256 = Some(sha.clone());
            files.insert(
                "contracts.toml".to_string(),
                BundledFileRecord {
                    relpath: "contracts.toml".to_string(),
                    bundle_relpath: "files/contracts.toml".to_string(),
                    role: BundledFileRole::ProjectManifest,
                    sha256: sha,
                    size_bytes: bytes.len() as u64,
                },
            );
            file_contents.insert("contracts.toml".to_string(), bytes);
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(source) => {
            return Err(IncrementalError::Io {
                path: cfg_candidate,
                source,
            });
        }
    }

    for unit in pinned_sources.values() {
        let src_path = strict_contained_path(&cfg.repo_root, &unit.source_relpath)?;
        let src_bytes = read_regular_bytes(&src_path)?;
        files.insert(
            unit.source_relpath.clone(),
            BundledFileRecord {
                relpath: unit.source_relpath.clone(),
                bundle_relpath: format!("files/{}", unit.source_relpath),
                role: BundledFileRole::Source,
                sha256: unit.source_sha256.clone(),
                size_bytes: src_bytes.len() as u64,
            },
        );
        file_contents.insert(unit.source_relpath.clone(), src_bytes);

        let sc_path = strict_contained_path(contracts_root, &unit.sidecar_relpath)?;
        let sc_bytes = read_regular_bytes(&sc_path)?;
        files.insert(
            unit.sidecar_relpath.clone(),
            BundledFileRecord {
                relpath: unit.sidecar_relpath.clone(),
                bundle_relpath: format!("files/{}", unit.sidecar_relpath),
                role: BundledFileRole::Sidecar,
                sha256: unit.sidecar_sha256.clone(),
                size_bytes: sc_bytes.len() as u64,
            },
        );
        file_contents.insert(unit.sidecar_relpath.clone(), sc_bytes);

        for hdr in &unit.transitive_all_headers {
            if !files.contains_key(&hdr.relpath) {
                let h_path = strict_contained_path(&cfg.repo_root, &hdr.relpath)?;
                let h_bytes = read_regular_bytes(&h_path)?;
                files.insert(
                    hdr.relpath.clone(),
                    BundledFileRecord {
                        relpath: hdr.relpath.clone(),
                        bundle_relpath: format!("files/{}", hdr.relpath),
                        role: BundledFileRole::TransitiveHeader,
                        sha256: hdr.sha256.clone(),
                        size_bytes: h_bytes.len() as u64,
                    },
                );
                file_contents.insert(hdr.relpath.clone(), h_bytes);
            }
        }
    }

    let overall_verdict =
        compute_overall_verdict(cfg.proof_scope, &bundled_targets, registry.entries.len());

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let telemetry =
        PhaseTelemetry::from_measured(elapsed_ms, peak_rss_kib(), cache_hits, cache_misses, false)?;

    crate::bundle::pin_expectations(&cfg.repo_root, &mut files, &mut file_contents)?;
    let manifest = BundleManifest {
        schema_version: REPLAY_BUNDLE_SCHEMA_VERSION,
        kind: REPLAY_BUNDLE_KIND.to_string(),
        created_at: Utc::now().to_rfc3339(),
        source_revision: cfg.source_revision.clone(),
        source_dirty: cfg.source_dirty,
        project_manifest_path,
        project_manifest_sha256,
        proof_scope: cfg.proof_scope,
        strategy: cfg.strategy.clone(),
        toolchain: cfg.toolchain.clone(),
        boundary_registry_path: cfg.boundary_registry_relpath.clone(),
        boundary_registry_sha256,
        boundary_entry_count: registry.entries.len(),
        profiles: bundled_profiles,
        files,
        targets: bundled_targets,
        overall_verdict,
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises,
        },
        telemetry: Some(telemetry.clone()),
        abi_exports: Vec::new(),
        library_artifacts: Vec::new(),
        bundle_sha256: String::new(),
    };

    let sealed_manifest = export_replay_bundle(manifest, &file_contents, &cfg.bundle_out_dir)?;

    Ok(IncrementalPassResult {
        manifest: sealed_manifest,
        telemetry,
        cache_hits,
        cache_misses,
        stored_entries,
    })
}

fn compute_overall_verdict(
    proof_scope: ProofScope,
    targets: &[BundledTargetVerdict],
    boundary_entry_count: usize,
) -> ProofStatus {
    if proof_scope != ProofScope::Full || targets.is_empty() {
        return ProofStatus::Unproved;
    }
    if targets.iter().any(|t| t.outcome == ProofStatus::ToolError) {
        return ProofStatus::ToolError;
    }
    if targets.iter().any(|t| t.outcome == ProofStatus::Violated) {
        return ProofStatus::Violated;
    }
    if targets
        .iter()
        .any(|t| t.outcome == ProofStatus::Unsupported)
    {
        return ProofStatus::Unsupported;
    }
    if targets
        .iter()
        .all(|t| t.annotation_status == AnnotationStatus::Ready && t.outcome.is_discharged())
    {
        if boundary_entry_count > 0
            || targets.iter().any(|t| {
                matches!(
                    t.outcome,
                    ProofStatus::Conditional | ProofStatus::AssumedBoundary
                ) || !t.assumptions.is_empty()
                    || !t.matched_boundaries.is_empty()
            })
        {
            return ProofStatus::Conditional;
        }
        return ProofStatus::Proved;
    }
    ProofStatus::Unproved
}

/// Normalize `p` into an absolute path by lexically resolving `.` / `..`,
/// canonicalizing the nearest existing ancestor, and re-joining remaining components.
fn fs_norm_prefix(p: &Path) -> Result<PathBuf, IncrementalError> {
    let abs = if p.is_absolute() {
        p.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|source| IncrementalError::Io {
                path: p.to_path_buf(),
                source,
            })?
            .join(p)
    };

    let mut normalized = PathBuf::new();
    for comp in abs.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                normalized.pop();
            }
            other => normalized.push(other.as_os_str()),
        }
    }

    let mut existing = normalized.as_path();
    let mut tail: Vec<&std::ffi::OsStr> = Vec::new();
    loop {
        if existing.exists() {
            let mut canon = fs::canonicalize(existing).map_err(|source| IncrementalError::Io {
                path: existing.to_path_buf(),
                source,
            })?;
            for seg in tail.into_iter().rev() {
                canon.push(seg);
            }
            return Ok(canon);
        }
        match (existing.parent(), existing.file_name()) {
            (Some(parent), Some(name)) => {
                tail.push(name);
                existing = parent;
            }
            _ => return Ok(normalized),
        }
    }
}

/// Run an incremental pass with bounded parallel worker execution (`max_workers`
/// via `rayon::ThreadPoolBuilder`), deterministically preserving sorted
/// `(profile_id, target_id)` output order and reusing verified `CacheStore`
/// receipts on cache hits.
pub fn run_incremental_pass_parallel<F>(
    cfg: &IncrementalPassConfig,
    max_workers: usize,
    checker: F,
) -> Result<IncrementalPassResult, IncrementalError>
where
    F: Fn(
            &TargetDependencyClosure,
            &PreparedCacheKey,
        ) -> Result<TargetCheckOutput, IncrementalError>
        + Sync,
{
    run_incremental_pass_parallel_with_preflight(cfg, max_workers, || Ok(()), checker)
}

/// Recheck adapter-specific dependencies before any cache access. Include
/// this work in the measured pass even if every target is a cache hit.
pub fn run_incremental_pass_parallel_with_preflight<F>(
    cfg: &IncrementalPassConfig,
    max_workers: usize,
    preflight: impl FnOnce() -> Result<(), IncrementalError>,
    checker: F,
) -> Result<IncrementalPassResult, IncrementalError>
where
    F: Fn(
            &TargetDependencyClosure,
            &PreparedCacheKey,
        ) -> Result<TargetCheckOutput, IncrementalError>
        + Sync,
{
    let pass = prepare_parallel_pass(cfg, max_workers, true, preflight, checker)?;
    let bundle = pass.bundle.ok_or_else(|| {
        IncrementalError::Integrity("missing prepared replay bundle payload".to_string())
    })?;
    let manifest = export_replay_bundle(bundle.manifest, &bundle.file_contents, &cfg.bundle_out_dir)?;
    Ok(IncrementalPassResult {
        manifest,
        cache_hits: pass.telemetry.cache_hits,
        cache_misses: pass.telemetry.cache_misses,
        telemetry: pass.telemetry,
        stored_entries: pass.stored_entries,
    })
}

/// Run source-contract checks for PR CI without assembling or publishing a replay
/// bundle. Skips bundle-only file re-reads and manifest assembly while preserving
/// input validation, cache publication, and telemetry semantics. If a non-empty
/// `bundle_out_dir` is configured, cache overlap is still rejected fail-closed and
/// no output is created there.
pub fn run_source_contracts_ci(
    cfg: &IncrementalPassConfig,
    max_workers: usize,
) -> Result<PhaseTelemetry, IncrementalError> {
    if cfg.proof_scope != ProofScope::SourceContracts {
        return Err(IncrementalError::Validation(
            "PR CI requires source-contracts scope".to_string(),
        ));
    }
    let pass = prepare_parallel_pass(
        cfg,
        max_workers,
        false,
        || Ok(()),
        contracts_verify_source_check,
    )?;
    Ok(pass.telemetry)
}

struct PreparedBundlePayload {
    manifest: BundleManifest,
    file_contents: BTreeMap<String, Vec<u8>>,
}

// Keep the unsealed manifest private until the caller selects an export.
struct PreparedParallelPass {
    bundle: Option<PreparedBundlePayload>,
    telemetry: PhaseTelemetry,
    stored_entries: u64,
}

fn prepare_parallel_pass<F>(
    cfg: &IncrementalPassConfig,
    max_workers: usize,
    export_bundle: bool,
    preflight: impl FnOnce() -> Result<(), IncrementalError>,
    checker: F,
) -> Result<PreparedParallelPass, IncrementalError>
where
    F: Fn(
            &TargetDependencyClosure,
            &PreparedCacheKey,
        ) -> Result<TargetCheckOutput, IncrementalError>
        + Sync,
{
    if max_workers == 0 {
        return Err(IncrementalError::Validation(
            "max_workers must be >= 1".to_string(),
        ));
    }

    let t0 = Instant::now();
    preflight()?;
    validate_strategy(&cfg.strategy)?;
    cfg.toolchain.validate()?;

    if cfg.profiles.is_empty() {
        return Err(IncrementalError::Validation(
            "at least one profile is required".to_string(),
        ));
    }

    if export_bundle && cfg.bundle_out_dir.as_os_str().is_empty() {
        return Err(IncrementalError::Validation(
            "bundle_out_dir must be non-empty when exporting a replay bundle".to_string(),
        ));
    }

    let store = CacheStore::open(&cfg.cache_dir)?;

    if export_bundle || !cfg.bundle_out_dir.as_os_str().is_empty() {
        let norm_cache = fs_norm_prefix(&cfg.cache_dir)?;
        let norm_bundle = fs_norm_prefix(&cfg.bundle_out_dir)?;
        if norm_cache == norm_bundle
            || norm_cache.starts_with(&norm_bundle)
            || norm_bundle.starts_with(&norm_cache)
        {
            return Err(IncrementalError::Integrity(
                "cache_dir and bundle_out_dir must be strictly disjoint".to_string(),
            ));
        }
    }

    // Load & validate #219 boundary registry fail-closed.
    let contracts_root = cfg.contracts_dir.as_deref().unwrap_or(&cfg.repo_root);
    let reg_path = strict_contained_path(contracts_root, &cfg.boundary_registry_relpath)?;
    let reg_bytes = read_regular_bytes(&reg_path)?;
    let (registry, reg_summary) =
        load_registry(&reg_path, &cfg.repo_root, cfg.validate_boundary_paths)?;
    let boundary_registry_sha256 = reg_summary.registry_sha256;
    let matcher = BoundaryMatcher::new(&registry);

    // Parse & pin selected sources + transitive includes + cross-file disjointness.
    let pinned_sources = parse_and_pin_selected_sources_with_overlay(
        &cfg.repo_root,
        cfg.contracts_dir.as_deref(),
        &cfg.selected_sources,
        &cfg.include_dirs,
    )?;

    let profile_ids: Vec<String> = cfg.profiles.keys().cloned().collect();

    // Validate distinct per-profile configuration fingerprints.
    let mut profile_cfg_fps: BTreeMap<String, String> = BTreeMap::new();
    let mut seen_fps: BTreeMap<String, String> = BTreeMap::new();
    for (pid, pcfg) in &cfg.profiles {
        let fp = canonical_json_sha256(pcfg)?;
        if let Some(prev) = seen_fps.insert(fp.clone(), pid.clone()) {
            return Err(IncrementalError::Integrity(format!(
                "cross-profile configuration collision: `{prev}` and `{pid}` share fingerprint `{fp}`"
            )));
        }
        profile_cfg_fps.insert(pid.clone(), fp);
    }

    let premises = if cfg.progress_premises.is_empty() {
        DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect()
    } else {
        let mut p = cfg.progress_premises.clone();
        p.sort();
        p.dedup();
        p
    };

    let initial_input_digest = canonical_json_sha256(&json!({
        "boundary_registry_sha256": boundary_registry_sha256,
        "sources": pinned_sources.iter().map(|(k, u)| (k, (&u.source_sha256, &u.sidecar_sha256, &u.transitive_headers_sha256))).collect::<BTreeMap<_, _>>(),
    }))?;

    struct MissWorkItem {
        profile_id: String,
        target_id: String,
        closure: TargetDependencyClosure,
        prepared: PreparedCacheKey,
        theorem_digest: String,
        assumptions: Vec<String>,
        matched_boundaries: Vec<String>,
    }

    let mut cache_hits = 0u64;
    let mut cache_misses = 0u64;
    let mut bundled_targets: Vec<BundledTargetVerdict> = Vec::new();
    let mut checked_by_profile: BTreeMap<String, usize> = BTreeMap::new();
    let mut pending_stores = Vec::new();

    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(max_workers)
        .build()
        .map_err(|e| {
            IncrementalError::Validation(format!(
                "failed to build rayon thread pool with max_workers={max_workers}: {e}"
            ))
        })?;

    let mut dep_builder = ProfileDependencyBuilder::new(&pinned_sources)?;

    for pid in &profile_ids {
        checked_by_profile.insert(pid.clone(), 0);
        let targets = dep_builder.build_profile_targets(pid, &cfg.incomplete_closure_targets)?;
        let pcfg_fp = &profile_cfg_fps[pid];
        let mut miss_items: Vec<MissWorkItem> = Vec::new();

        for (tid, closure) in targets {
            let unit = &pinned_sources[&closure.source_relpath];
            let tgt_block = unit
                .sidecar
                .target_blocks
                .iter()
                .find(|t| {
                    t.bind.id == tid
                        && (t.effective_profiles.is_empty()
                            || t.effective_profiles.iter().any(|p| p == pid))
                })
                .ok_or_else(|| {
                    IncrementalError::Integrity(format!(
                        "missing parsed target block `{tid}` for profile `{pid}`"
                    ))
                })?;

            let matched = matcher.match_target(
                std::slice::from_ref(&closure.qualified_name),
                std::slice::from_ref(&closure.source_relpath),
                None,
                &cfg.repo_root,
            );
            let mut matched_boundaries: Vec<String> =
                matched.iter().map(|e| e.id.clone()).collect();
            matched_boundaries.sort();
            matched_boundaries.dedup();

            let mut assumptions: Vec<String> = matched
                .iter()
                .flat_map(|e| e.required_assumptions.iter().map(|a| a.id.clone()))
                .collect();
            assumptions.sort();
            assumptions.dedup();

            let theorem_digest = canonical_json_sha256(&json!({
                "profile_id": pid,
                "target_id": tid,
                "qualified_name": closure.qualified_name,
                "block_sha256": closure.block_sha256,
                "preamble_sha256": closure.preamble_sha256,
                "assumptions": assumptions,
                "progress_premises": premises,
            }))?;

            let prepared = CacheKeyInputs {
                profile_id: pid.clone(),
                profile_configuration_fingerprint: pcfg_fp.clone(),
                target_id: tid.clone(),
                qualified_name: closure.qualified_name.clone(),
                strategy: cfg.strategy.clone(),
                proof_scope: cfg.proof_scope,
                source_sha256: closure.source_sha256.clone(),
                sidecar_sha256: closure.sidecar_sha256.clone(),
                transitive_headers_sha256: closure.transitive_headers_sha256.clone(),
                dependency_fingerprint: closure.dependency_fingerprint.clone(),
                boundary_registry_sha256: boundary_registry_sha256.clone(),
                toolchain_digest: cfg.toolchain.toolkit_digest.clone(),
                theorem_digest: theorem_digest.clone(),
                assumptions: assumptions.clone(),
                progress_premises: premises.clone(),
                generator_input_sha256: None,
                generated_output_sha256: None,
            }
            .prepare()?;

            if tgt_block.status != AnnotationStatus::Ready {
                bundled_targets.push(BundledTargetVerdict {
                    profile_id: pid.clone(),
                    target_id: tid,
                    qualified_name: closure.qualified_name,
                    source_file: closure.source_relpath,
                    sidecar_file: closure.sidecar_relpath,
                    annotation_status: AnnotationStatus::Pending,
                    outcome: ProofStatus::Unproved,
                    proof_input_key: prepared.into_key(),
                    theorem_digest,
                    source_sha256: closure.source_sha256,
                    sidecar_sha256: closure.sidecar_sha256,
                    transitive_headers_sha256: closure.transitive_headers_sha256,
                    dependency_fingerprint: closure.dependency_fingerprint,
                    assumptions,
                    matched_boundaries,
                    progress: ProgressRecord {
                        outcome: ProofStatus::Unproved,
                        discharged_by_safety: false,
                        premises: premises.clone(),
                    },
                    checks: BTreeMap::new(),
                    generated_inputs: BTreeMap::new(),
                    cache_hit: false,
                    target_sha256: String::new(),
                });
                continue;
            }
            if !closure.closure_complete {
                bundled_targets.push(BundledTargetVerdict {
                    profile_id: pid.clone(),
                    target_id: tid,
                    qualified_name: closure.qualified_name,
                    source_file: closure.source_relpath,
                    sidecar_file: closure.sidecar_relpath,
                    annotation_status: AnnotationStatus::Ready,
                    outcome: ProofStatus::Unsupported,
                    proof_input_key: prepared.into_key(),
                    theorem_digest,
                    source_sha256: closure.source_sha256,
                    sidecar_sha256: closure.sidecar_sha256,
                    transitive_headers_sha256: closure.transitive_headers_sha256,
                    dependency_fingerprint: closure.dependency_fingerprint,
                    assumptions,
                    matched_boundaries,
                    progress: ProgressRecord {
                        outcome: ProofStatus::Unproved,
                        discharged_by_safety: false,
                        premises: premises.clone(),
                    },
                    checks: BTreeMap::new(),
                    generated_inputs: BTreeMap::new(),
                    cache_hit: false,
                    target_sha256: String::new(),
                });
                continue;
            }

            if let Some(hit) = store.lookup(&prepared)? {
                cache_hits += 1;
                if hit.outcome.is_discharged() {
                    *checked_by_profile.entry(pid.clone()).or_insert(0) += 1;
                }
                bundled_targets.push(BundledTargetVerdict {
                    profile_id: pid.clone(),
                    target_id: tid,
                    qualified_name: closure.qualified_name,
                    source_file: closure.source_relpath,
                    sidecar_file: closure.sidecar_relpath,
                    annotation_status: AnnotationStatus::Ready,
                    outcome: hit.outcome,
                    proof_input_key: prepared.into_key(),
                    theorem_digest,
                    source_sha256: closure.source_sha256,
                    sidecar_sha256: closure.sidecar_sha256,
                    transitive_headers_sha256: closure.transitive_headers_sha256,
                    dependency_fingerprint: closure.dependency_fingerprint,
                    assumptions: hit.assumptions,
                    matched_boundaries,
                    progress: hit.progress,
                    checks: hit.checks,
                    generated_inputs: hit.generated_inputs,
                    cache_hit: true,
                    target_sha256: String::new(),
                });
                continue;
            }

            miss_items.push(MissWorkItem {
                profile_id: pid.clone(),
                target_id: tid,
                closure,
                prepared,
                theorem_digest,
                assumptions,
                matched_boundaries,
            });
        }

        // Bounded parallel execution over this profile's cache misses so only one profile's
        // dependency closures remain resident in memory at a time.
        cache_misses += miss_items.len() as u64;
        let miss_outputs: Vec<Result<TargetCheckOutput, IncrementalError>> =
            if miss_items.is_empty() {
                Vec::new()
            } else {
                pool.install(|| {
                    miss_items
                        .par_iter()
                        .map(|item| checker(&item.closure, &item.prepared))
                        .collect()
                })
            };

        for (item, out_res) in miss_items.into_iter().zip(miss_outputs) {
            let mut out = out_res?;
            if out.outcome == ProofStatus::Proved
                && (!item.assumptions.is_empty() || !item.matched_boundaries.is_empty())
            {
                out.outcome = ProofStatus::Conditional;
            }
            if cfg.proof_scope == ProofScope::Full
                && out.outcome == ProofStatus::Unproved
                && !item.matched_boundaries.is_empty()
            {
                out.outcome = ProofStatus::Unsupported;
            }
            if out.outcome == ProofStatus::AssumedBoundary
                && (item.assumptions.is_empty() || item.matched_boundaries.is_empty())
            {
                return Err(IncrementalError::Validation(format!(
                    "refusing unregistered `assumed-boundary` without #219 boundary match and assumptions for `{}`",
                    item.target_id
                )));
            }
            if cfg.proof_scope == ProofScope::SourceContracts && out.outcome.is_discharged() {
                return Err(IncrementalError::Validation(format!(
                    "refusing stage conflation: source-contracts checker returned `{}` for `{}`",
                    out.outcome, item.target_id
                )));
            }

            let progress = ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: premises.clone(),
            };

            let proof_input_key = stage_cache_entry(
                item.prepared,
                &out,
                &progress,
                &mut pending_stores,
                bundled_targets.len(),
            )?;

            if out.outcome.is_discharged() {
                *checked_by_profile
                    .entry(item.profile_id.clone())
                    .or_insert(0) += 1;
            }

            bundled_targets.push(BundledTargetVerdict {
                profile_id: item.profile_id,
                target_id: item.target_id,
                qualified_name: item.closure.qualified_name,
                source_file: item.closure.source_relpath,
                sidecar_file: item.closure.sidecar_relpath,
                annotation_status: AnnotationStatus::Ready,
                outcome: out.outcome,
                proof_input_key,
                theorem_digest: item.theorem_digest,
                source_sha256: item.closure.source_sha256,
                sidecar_sha256: item.closure.sidecar_sha256,
                transitive_headers_sha256: item.closure.transitive_headers_sha256,
                dependency_fingerprint: item.closure.dependency_fingerprint,
                assumptions: item.assumptions,
                matched_boundaries: item.matched_boundaries,
                progress,
                checks: out.checks,
                generated_inputs: out.generated_inputs,
                cache_hit: false,
                target_sha256: String::new(),
            });
        }
    }

    drop(dep_builder);

    // Freshness re-check BEFORE storing any cache entry (TOCTOU guard).
    let fresh_sources = parse_and_pin_selected_sources_with_overlay(
        &cfg.repo_root,
        cfg.contracts_dir.as_deref(),
        &cfg.selected_sources,
        &cfg.include_dirs,
    )?;
    let (_, fresh_reg_summary) =
        load_registry(&reg_path, &cfg.repo_root, cfg.validate_boundary_paths)?;
    let fresh_input_digest = canonical_json_sha256(&json!({
        "boundary_registry_sha256": fresh_reg_summary.registry_sha256,
        "sources": fresh_sources.iter().map(|(k, u)| (k, (&u.source_sha256, &u.sidecar_sha256, &u.transitive_headers_sha256))).collect::<BTreeMap<_, _>>(),
    }))?;
    if fresh_input_digest != initial_input_digest {
        return Err(IncrementalError::Integrity(
            "source, sidecar, transitive header, or boundary registry mutated during verification"
                .to_string(),
        ));
    }

    drop(fresh_sources);

    let stored_entries = publish_cache_entries(&store, pending_stores, &mut bundled_targets)?;

    // Validate optional `contracts.toml` fail-closed even on summary-only CI passes
    // (rejecting symlinks, directories, or unreadable manifests).
    let mut project_manifest_path = None;
    let mut project_manifest_sha256 = None;
    let mut project_manifest_bytes = None;
    let cfg_candidate = contracts_root.join("contracts.toml");
    match fs::symlink_metadata(&cfg_candidate) {
        Ok(_) => {
            let cfg_path = strict_contained_path(contracts_root, "contracts.toml")?;
            let bytes = read_regular_bytes(&cfg_path)?;
            if export_bundle {
                let sha = sha256_bytes(&bytes);
                project_manifest_path = Some("contracts.toml".to_string());
                project_manifest_sha256 = Some(sha);
                project_manifest_bytes = Some(bytes);
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(source) => {
            return Err(IncrementalError::Io {
                path: cfg_candidate,
                source,
            });
        }
    }

    if !export_bundle {
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let telemetry = PhaseTelemetry::from_measured(
            elapsed_ms,
            peak_rss_kib(),
            cache_hits,
            cache_misses,
            false,
        )?;
        return Ok(PreparedParallelPass {
            bundle: None,
            telemetry,
            stored_entries,
        });
    }

    let mut bundled_profiles: BTreeMap<String, BundledProfileConfig> = BTreeMap::new();
    for pid in &profile_ids {
        let pcfg_val = &cfg.profiles[pid];
        let pcfg_fp = &profile_cfg_fps[pid];
        bundled_profiles.insert(
            pid.clone(),
            BundledProfileConfig {
                profile_id: pid.clone(),
                std: pcfg_val
                    .get("std")
                    .and_then(Value::as_str)
                    .map(ToString::to_string),
                mode: pcfg_val
                    .get("mode")
                    .and_then(Value::as_str)
                    .map(ToString::to_string),
                configuration: pcfg_val.clone(),
                configuration_fingerprint: pcfg_fp.clone(),
                status: "checked".to_string(),
                checked_targets: checked_by_profile.get(pid).copied().unwrap_or(0),
            },
        );
    }

    bundled_targets.sort_by(|a, b| {
        a.profile_id
            .cmp(&b.profile_id)
            .then_with(|| a.target_id.cmp(&b.target_id))
    });

    // Collect all pinned files.
    let mut files = BTreeMap::new();
    let mut file_contents = BTreeMap::new();

    files.insert(
        cfg.boundary_registry_relpath.clone(),
        BundledFileRecord {
            relpath: cfg.boundary_registry_relpath.clone(),
            bundle_relpath: format!("files/{}", cfg.boundary_registry_relpath),
            role: BundledFileRole::BoundaryRegistry,
            sha256: String::new(), // Filled from the exported bytes.
            size_bytes: reg_bytes.len() as u64,
        },
    );
    file_contents.insert(cfg.boundary_registry_relpath.clone(), reg_bytes);

    if let (Some(sha), Some(bytes)) = (project_manifest_sha256.as_ref(), project_manifest_bytes) {
        files.insert(
            "contracts.toml".to_string(),
            BundledFileRecord {
                relpath: "contracts.toml".to_string(),
                bundle_relpath: "files/contracts.toml".to_string(),
                role: BundledFileRole::ProjectManifest,
                sha256: sha.clone(),
                size_bytes: bytes.len() as u64,
            },
        );
        file_contents.insert("contracts.toml".to_string(), bytes);
    }

    for unit in pinned_sources.values() {
        let src_path = strict_contained_path(&cfg.repo_root, &unit.source_relpath)?;
        let src_bytes = read_regular_bytes(&src_path)?;
        files.insert(
            unit.source_relpath.clone(),
            BundledFileRecord {
                relpath: unit.source_relpath.clone(),
                bundle_relpath: format!("files/{}", unit.source_relpath),
                role: BundledFileRole::Source,
                sha256: unit.source_sha256.clone(),
                size_bytes: src_bytes.len() as u64,
            },
        );
        file_contents.insert(unit.source_relpath.clone(), src_bytes);

        let sc_path = strict_contained_path(contracts_root, &unit.sidecar_relpath)?;
        let sc_bytes = read_regular_bytes(&sc_path)?;
        files.insert(
            unit.sidecar_relpath.clone(),
            BundledFileRecord {
                relpath: unit.sidecar_relpath.clone(),
                bundle_relpath: format!("files/{}", unit.sidecar_relpath),
                role: BundledFileRole::Sidecar,
                sha256: unit.sidecar_sha256.clone(),
                size_bytes: sc_bytes.len() as u64,
            },
        );
        file_contents.insert(unit.sidecar_relpath.clone(), sc_bytes);

        for hdr in &unit.transitive_all_headers {
            if !files.contains_key(&hdr.relpath) {
                let h_path = strict_contained_path(&cfg.repo_root, &hdr.relpath)?;
                let h_bytes = read_regular_bytes(&h_path)?;
                files.insert(
                    hdr.relpath.clone(),
                    BundledFileRecord {
                        relpath: hdr.relpath.clone(),
                        bundle_relpath: format!("files/{}", hdr.relpath),
                        role: BundledFileRole::TransitiveHeader,
                        sha256: hdr.sha256.clone(),
                        size_bytes: h_bytes.len() as u64,
                    },
                );
                file_contents.insert(hdr.relpath.clone(), h_bytes);
            }
        }
    }

    let overall_verdict =
        compute_overall_verdict(cfg.proof_scope, &bundled_targets, registry.entries.len());

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let telemetry =
        PhaseTelemetry::from_measured(elapsed_ms, peak_rss_kib(), cache_hits, cache_misses, false)?;

    crate::bundle::pin_expectations(&cfg.repo_root, &mut files, &mut file_contents)?;
    let manifest = BundleManifest {
        schema_version: REPLAY_BUNDLE_SCHEMA_VERSION,
        kind: REPLAY_BUNDLE_KIND.to_string(),
        created_at: Utc::now().to_rfc3339(),
        source_revision: cfg.source_revision.clone(),
        source_dirty: cfg.source_dirty,
        project_manifest_path,
        project_manifest_sha256,
        proof_scope: cfg.proof_scope,
        strategy: cfg.strategy.clone(),
        toolchain: cfg.toolchain.clone(),
        boundary_registry_path: cfg.boundary_registry_relpath.clone(),
        boundary_registry_sha256,
        boundary_entry_count: registry.entries.len(),
        profiles: bundled_profiles,
        files,
        targets: bundled_targets,
        overall_verdict,
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises,
        },
        telemetry: Some(telemetry.clone()),
        abi_exports: Vec::new(),
        library_artifacts: Vec::new(),
        bundle_sha256: String::new(),
    };

    Ok(PreparedParallelPass {
        bundle: Some(PreparedBundlePayload {
            manifest,
            file_contents,
        }),
        telemetry,
        stored_entries,
    })
}

/// Dispatch real `contracts_verify::VerificationEngine` proofs on cache misses
/// and reuse verified receipts from `CacheStore` on cache hits, with bounded
/// `max_workers` rayon parallelism and deterministic sorted output order.
pub fn verify_with_contracts_verify<E>(
    cfg: &IncrementalPassConfig,
    engine: &VerificationEngine<E>,
    max_workers: usize,
) -> Result<IncrementalPassResult, IncrementalError>
where
    E: AnTTExecutor + Sync,
{
    verify_with_contracts_verify_custom(cfg, engine, max_workers, |closure, key_inputs| {
        Ok(build_verification_target_from_closure(
            closure,
            key_inputs,
            &[],
        ))
    })
}

/// Dispatch real `contracts_verify::VerificationEngine` proofs on cache misses
/// using a custom `build_target` mapper, with bounded `max_workers` rayon
/// parallelism and verified cache receipt reuse on cache hits.
pub fn verify_with_contracts_verify_custom<E, B>(
    cfg: &IncrementalPassConfig,
    engine: &VerificationEngine<E>,
    max_workers: usize,
    build_target: B,
) -> Result<IncrementalPassResult, IncrementalError>
where
    E: AnTTExecutor + Sync,
    B: Fn(
            &TargetDependencyClosure,
            &CacheKeyInputs,
        ) -> Result<VerificationTarget, IncrementalError>
        + Sync,
{
    run_incremental_pass_parallel(cfg, max_workers, |closure, prepared| {
        let key_inputs = prepared.inputs();
        let target = build_target(closure, key_inputs)?;
        let verdict = engine.verify_target(&target)?;
        target_check_output_from_verdict(closure, key_inputs, &verdict)
    })
}

/// Configuration for direct multi-profile incremental verification of C++ or
/// Rust `VerificationTarget` lists (supports both `.cc`/`.hh` and `.rs` targets
/// without requiring `.contracts.hpp` sidecars).
#[derive(Debug, Clone)]
pub struct DirectTargetPassConfig {
    pub repo_root: PathBuf,
    pub cache_dir: PathBuf,
    pub bundle_out_dir: PathBuf,
    pub profiles: BTreeMap<String, Value>,
    pub boundary_registry_relpath: String,
    pub validate_boundary_paths: bool,
    pub strategy: String,
    pub proof_scope: ProofScope,
    pub toolchain: ToolchainIdentity,
    pub source_revision: Option<String>,
    pub source_dirty: bool,
    pub progress_premises: Vec<String>,
}

/// Run bounded-parallel incremental verification over direct C++ or Rust
/// `VerificationTarget`s using a `contracts_verify::VerificationEngine` on cache
/// misses and reusing verified `CacheStore` receipts on cache hits.
pub fn verify_targets_with_contracts_verify<E>(
    cfg: &DirectTargetPassConfig,
    engine: &VerificationEngine<E>,
    targets: &[VerificationTarget],
    max_workers: usize,
) -> Result<IncrementalPassResult, IncrementalError>
where
    E: AnTTExecutor + Sync,
{
    run_targets_incremental_parallel(cfg, targets, max_workers, |target, closure, prepared| {
        let verdict = engine.verify_target(target)?;
        target_check_output_from_verdict(closure, prepared.inputs(), &verdict)
    })
}

/// Run bounded-parallel incremental verification over direct C++ or Rust
/// `VerificationTarget`s with a custom `Sync` target checker callback.
pub fn run_targets_incremental_parallel<F>(
    cfg: &DirectTargetPassConfig,
    targets: &[VerificationTarget],
    max_workers: usize,
    checker: F,
) -> Result<IncrementalPassResult, IncrementalError>
where
    F: Fn(
            &VerificationTarget,
            &TargetDependencyClosure,
            &PreparedCacheKey,
        ) -> Result<TargetCheckOutput, IncrementalError>
        + Sync,
{
    if max_workers == 0 {
        return Err(IncrementalError::Validation(
            "max_workers must be >= 1".to_string(),
        ));
    }
    if targets.is_empty() {
        return Err(IncrementalError::Validation(
            "targets must contain at least one VerificationTarget".to_string(),
        ));
    }
    if cfg.profiles.is_empty() {
        return Err(IncrementalError::Validation(
            "at least one profile is required".to_string(),
        ));
    }

    let t0 = Instant::now();
    validate_strategy(&cfg.strategy)?;
    cfg.toolchain.validate()?;

    let store = CacheStore::open(&cfg.cache_dir)?;
    let norm_cache = fs_norm_prefix(&cfg.cache_dir)?;
    let norm_bundle = fs_norm_prefix(&cfg.bundle_out_dir)?;
    if norm_cache == norm_bundle
        || norm_cache.starts_with(&norm_bundle)
        || norm_bundle.starts_with(&norm_cache)
    {
        return Err(IncrementalError::Integrity(
            "cache_dir and bundle_out_dir must be strictly disjoint".to_string(),
        ));
    }

    let reg_path = strict_contained_path(&cfg.repo_root, &cfg.boundary_registry_relpath)?;
    let reg_bytes = read_regular_bytes(&reg_path)?;
    let (registry, reg_summary) =
        load_registry(&reg_path, &cfg.repo_root, cfg.validate_boundary_paths)?;
    let boundary_registry_sha256 = reg_summary.registry_sha256;
    let matcher = BoundaryMatcher::new(&registry);

    // Validate unique target IDs and pin every target's source file fail-closed.
    let mut seen_tids = BTreeSet::new();
    let mut source_bytes_map: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut source_sha_map: BTreeMap<String, String> = BTreeMap::new();
    struct PinnedSpec {
        role: BundledFileRole,
        bytes: Vec<u8>,
        sha256: String,
        shared: bool,
    }
    let mut specs: BTreeMap<String, PinnedSpec> = BTreeMap::new();
    let mut spec_rel_by_tid = BTreeMap::new();

    for t in targets {
        if !seen_tids.insert(t.id.clone()) {
            return Err(IncrementalError::Integrity(format!(
                "duplicate VerificationTarget id `{}`",
                t.id
            )));
        }
        if !is_normalized_relpath(&t.source_file) {
            return Err(IncrementalError::Integrity(format!(
                "target `{}` source_file `{}` must be a normalized repository-relative path",
                t.id, t.source_file
            )));
        }
        if !source_bytes_map.contains_key(&t.source_file) {
            let full = strict_contained_path(&cfg.repo_root, &t.source_file)?;
            let bytes = read_regular_bytes(&full)?;
            source_sha_map.insert(t.source_file.clone(), sha256_bytes(&bytes));
            source_bytes_map.insert(t.source_file.clone(), bytes);
        }
        // Pin either an adjacent `.contracts.hpp` sidecar if present on disk, or a deterministic
        // canonical JSON contract specification artifact for Rust / inline-contract targets.
        let sidecar_cand_rel = format!("{}.contracts.hpp", t.source_file);
        // Only successful adjacent sidecar pins are reusable. Inline
        // specifications use a distinct .json path for each target.
        if let Some(pin) = specs.get_mut(&sidecar_cand_rel) {
            pin.shared = true;
            spec_rel_by_tid.insert(t.id.as_str(), sidecar_cand_rel);
            continue;
        }
        let sidecar_cand_path = cfg.repo_root.join(&sidecar_cand_rel);
        let (spec_rel, spec_role, spec_bytes) = if fs::symlink_metadata(&sidecar_cand_path).is_ok()
        {
            let safe_sc = strict_contained_path(&cfg.repo_root, &sidecar_cand_rel)?;
            (
                sidecar_cand_rel,
                BundledFileRole::Sidecar,
                read_regular_bytes(&safe_sc)?,
            )
        } else {
            let tid_hash = &sha256_bytes(t.id.as_bytes())[..16];
            let rel = format!("contracts/specs/{tid_hash}.json");
            let spec_json = contracts_schema::to_canonical_json_string(t)?;
            (rel, BundledFileRole::InlineSpec, spec_json.into_bytes())
        };
        let pin = PinnedSpec {
            role: spec_role,
            sha256: sha256_bytes(&spec_bytes),
            bytes: spec_bytes,
            shared: false,
        };
        if specs.insert(spec_rel.clone(), pin).is_some() {
            return Err(IncrementalError::Integrity(format!(
                "duplicate inline specification path `{spec_rel}`"
            )));
        }
        spec_rel_by_tid.insert(t.id.as_str(), spec_rel);
    }

    let profile_ids: Vec<String> = cfg.profiles.keys().cloned().collect();
    let mut profile_cfg_fps: BTreeMap<String, String> = BTreeMap::new();
    let mut seen_fps: BTreeMap<String, String> = BTreeMap::new();
    for (pid, pcfg) in &cfg.profiles {
        let fp = canonical_json_sha256(pcfg)?;
        if let Some(prev) = seen_fps.insert(fp.clone(), pid.clone()) {
            return Err(IncrementalError::Integrity(format!(
                "cross-profile configuration collision: `{prev}` and `{pid}` share fingerprint `{fp}`"
            )));
        }
        profile_cfg_fps.insert(pid.clone(), fp);
    }

    let premises = if cfg.progress_premises.is_empty() {
        DEFAULT_PROGRESS_PREMISES
            .iter()
            .map(|s| (*s).to_string())
            .collect()
    } else {
        let mut p = cfg.progress_premises.clone();
        p.sort();
        p.dedup();
        p
    };

    // Sort targets canonically so work order and output order are 100% deterministic.
    let mut sorted_targets: Vec<&VerificationTarget> = targets.iter().collect();
    sorted_targets.sort_by(|a, b| a.id.cmp(&b.id));

    struct DirectMissItem<'a> {
        target: &'a VerificationTarget,
        closure: TargetDependencyClosure,
        prepared: PreparedCacheKey,
        theorem_digest: String,
        assumptions: Vec<String>,
        matched_boundaries: Vec<String>,
    }

    let mut cache_hits = 0u64;
    let empty_selected = Arc::default();
    let empty_headers = Arc::default();
    let mut miss_items: Vec<DirectMissItem<'_>> = Vec::new();
    let mut bundled_targets: Vec<BundledTargetVerdict> = Vec::new();
    let mut checked_by_profile: BTreeMap<String, usize> = BTreeMap::new();

    for pid in &profile_ids {
        checked_by_profile.insert(pid.clone(), 0);
        let pcfg_fp = &profile_cfg_fps[pid];

        for target in &sorted_targets {
            let src_sha = source_sha_map[&target.source_file].clone();
            let spec_rel = spec_rel_by_tid[target.id.as_str()].clone();
            let spec_sha = specs[&spec_rel].sha256.clone();

            let matched = matcher.match_target(
                &[target.qualified_name.clone(), target.id.clone()],
                std::slice::from_ref(&target.source_file),
                None,
                &cfg.repo_root,
            );
            let mut matched_boundaries: Vec<String> =
                matched.iter().map(|e| e.id.clone()).collect();
            for ab in &target.active_boundaries {
                matched_boundaries.push(ab.boundary_id.clone());
            }
            matched_boundaries.sort();
            matched_boundaries.dedup();

            let mut assumptions: Vec<String> = matched
                .iter()
                .flat_map(|e| e.required_assumptions.iter().map(|a| a.id.clone()))
                .collect();
            for ab in &target.active_boundaries {
                assumptions.push(ab.boundary_id.clone());
            }
            assumptions.sort();
            assumptions.dedup();

            let dep_fp = canonical_json_sha256(&json!({
                "profile_id": pid,
                "source_file": target.source_file,
                "domain": target.domain.as_str(),
                "internal_dependencies": target.internal_dependencies,
            }))?;
            let transitive_headers_sha256 = canonical_json_sha256(&json!({
                "source_file": target.source_file,
                "source_sha256": src_sha,
            }))?;
            let theorem_digest = canonical_json_sha256(&json!({
                "profile_id": pid,
                "target_id": target.id,
                "qualified_name": target.qualified_name,
                "domain": target.domain.as_str(),
                "obligation": target.obligation,
                "assumptions": assumptions,
                "progress_premises": premises,
            }))?;

            let closure = TargetDependencyClosure {
                profile_id: pid.clone(),
                target_id: target.id.clone(),
                qualified_name: target.qualified_name.clone(),
                source_relpath: target.source_file.clone(),
                sidecar_relpath: spec_rel.clone(),
                source_sha256: src_sha.clone(),
                sidecar_sha256: spec_sha.clone(),
                preamble_sha256: spec_sha.clone(),
                block_sha256: spec_sha.clone(),
                transitive_headers_sha256: transitive_headers_sha256.clone(),
                dependency_fingerprint: dep_fp.clone(),
                transitive_selected_includes: Arc::clone(&empty_selected),
                transitive_all_headers: Arc::clone(&empty_headers),
                dependencies: Vec::new(),
                closure_complete: true,
            };

            let prepared = CacheKeyInputs {
                profile_id: pid.clone(),
                profile_configuration_fingerprint: pcfg_fp.clone(),
                target_id: target.id.clone(),
                qualified_name: target.qualified_name.clone(),
                strategy: cfg.strategy.clone(),
                proof_scope: cfg.proof_scope,
                source_sha256: src_sha.clone(),
                sidecar_sha256: spec_sha.clone(),
                transitive_headers_sha256: transitive_headers_sha256.clone(),
                dependency_fingerprint: dep_fp.clone(),
                boundary_registry_sha256: boundary_registry_sha256.clone(),
                toolchain_digest: cfg.toolchain.toolkit_digest.clone(),
                theorem_digest: theorem_digest.clone(),
                assumptions: assumptions.clone(),
                progress_premises: premises.clone(),
                generator_input_sha256: None,
                generated_output_sha256: None,
            }
            .prepare()?;

            if target.annotation_status != AnnotationStatus::Ready {
                bundled_targets.push(BundledTargetVerdict {
                    profile_id: pid.clone(),
                    target_id: target.id.clone(),
                    qualified_name: target.qualified_name.clone(),
                    source_file: target.source_file.clone(),
                    sidecar_file: spec_rel,
                    annotation_status: AnnotationStatus::Pending,
                    outcome: ProofStatus::Unproved,
                    proof_input_key: prepared.into_key(),
                    theorem_digest,
                    source_sha256: src_sha,
                    sidecar_sha256: spec_sha,
                    transitive_headers_sha256,
                    dependency_fingerprint: dep_fp,
                    assumptions,
                    matched_boundaries,
                    progress: ProgressRecord {
                        outcome: ProofStatus::Unproved,
                        discharged_by_safety: false,
                        premises: premises.clone(),
                    },
                    checks: BTreeMap::new(),
                    generated_inputs: BTreeMap::new(),
                    cache_hit: false,
                    target_sha256: String::new(),
                });
                continue;
            }

            if let Some(hit) = store.lookup(&prepared)? {
                cache_hits += 1;
                if hit.outcome.is_discharged() {
                    *checked_by_profile.entry(pid.clone()).or_insert(0) += 1;
                }
                bundled_targets.push(BundledTargetVerdict {
                    profile_id: pid.clone(),
                    target_id: target.id.clone(),
                    qualified_name: target.qualified_name.clone(),
                    source_file: target.source_file.clone(),
                    sidecar_file: spec_rel,
                    annotation_status: AnnotationStatus::Ready,
                    outcome: hit.outcome,
                    proof_input_key: prepared.into_key(),
                    theorem_digest,
                    source_sha256: src_sha,
                    sidecar_sha256: spec_sha,
                    transitive_headers_sha256,
                    dependency_fingerprint: dep_fp,
                    assumptions: hit.assumptions,
                    matched_boundaries,
                    progress: hit.progress,
                    checks: hit.checks,
                    generated_inputs: hit.generated_inputs,
                    cache_hit: true,
                    target_sha256: String::new(),
                });
                continue;
            }

            miss_items.push(DirectMissItem {
                target,
                closure,
                prepared,
                theorem_digest,
                assumptions,
                matched_boundaries,
            });
        }
    }

    let cache_misses = miss_items.len() as u64;
    let miss_outputs: Vec<Result<TargetCheckOutput, IncrementalError>> = if miss_items.is_empty() {
        Vec::new()
    } else {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(max_workers)
            .build()
            .map_err(|e| {
                IncrementalError::Validation(format!(
                    "failed to build rayon thread pool with max_workers={max_workers}: {e}"
                ))
            })?;
        pool.install(|| {
            miss_items
                .par_iter()
                .map(|item| checker(item.target, &item.closure, &item.prepared))
                .collect()
        })
    };

    let mut pending_stores = Vec::new();
    for (item, out_res) in miss_items.into_iter().zip(miss_outputs) {
        let mut out = out_res?;
        if out.outcome == ProofStatus::Proved
            && (!item.assumptions.is_empty() || !item.matched_boundaries.is_empty())
        {
            out.outcome = ProofStatus::Conditional;
        }
        if cfg.proof_scope == ProofScope::Full
            && out.outcome == ProofStatus::Unproved
            && !item.matched_boundaries.is_empty()
        {
            out.outcome = ProofStatus::Unsupported;
        }
        if out.outcome == ProofStatus::AssumedBoundary
            && (item.assumptions.is_empty() || item.matched_boundaries.is_empty())
        {
            return Err(IncrementalError::Validation(format!(
                "refusing unregistered `assumed-boundary` without #219 boundary match and assumptions for `{}`",
                item.target.id
            )));
        }
        if cfg.proof_scope == ProofScope::SourceContracts && out.outcome.is_discharged() {
            return Err(IncrementalError::Validation(format!(
                "refusing stage conflation: source-contracts checker returned `{}` for `{}`",
                out.outcome, item.target.id
            )));
        }
        let progress = ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: premises.clone(),
        };
        let proof_input_key = stage_cache_entry(
            item.prepared,
            &out,
            &progress,
            &mut pending_stores,
            bundled_targets.len(),
        )?;
        if out.outcome.is_discharged() {
            *checked_by_profile
                .entry(item.closure.profile_id.clone())
                .or_insert(0) += 1;
        }
        bundled_targets.push(BundledTargetVerdict {
            profile_id: item.closure.profile_id,
            target_id: item.closure.target_id,
            qualified_name: item.closure.qualified_name,
            source_file: item.closure.source_relpath,
            sidecar_file: item.closure.sidecar_relpath,
            annotation_status: AnnotationStatus::Ready,
            outcome: out.outcome,
            proof_input_key,
            theorem_digest: item.theorem_digest,
            source_sha256: item.closure.source_sha256,
            sidecar_sha256: item.closure.sidecar_sha256,
            transitive_headers_sha256: item.closure.transitive_headers_sha256,
            dependency_fingerprint: item.closure.dependency_fingerprint,
            assumptions: item.assumptions,
            matched_boundaries: item.matched_boundaries,
            progress,
            checks: out.checks,
            generated_inputs: out.generated_inputs,
            cache_hit: false,
            target_sha256: String::new(),
        });
    }

    // TOCTOU freshness re-check on all source files before persisting cache entries.
    for (src_rel, expected_sha) in &source_sha_map {
        let full = strict_contained_path(&cfg.repo_root, src_rel)?;
        let fresh_sha = sha256_bytes(&read_regular_bytes(&full)?);
        if &fresh_sha != expected_sha {
            return Err(IncrementalError::Integrity(format!(
                "source file `{src_rel}` mutated during direct target verification"
            )));
        }
    }

    // Revalidate shared sidecars even on all-hit passes, before any writes.
    for (rel, pin) in &specs {
        if pin.shared {
            let full = strict_contained_path(&cfg.repo_root, rel)?;
            if read_regular_bytes(&full)? != pin.bytes {
                return Err(IncrementalError::Integrity(format!(
                    "sidecar `{rel}` mutated during direct target verification"
                )));
            }
        }
    }

    let stored_entries = publish_cache_entries(&store, pending_stores, &mut bundled_targets)?;
    bundled_targets.sort_by(|a, b| {
        a.profile_id
            .cmp(&b.profile_id)
            .then_with(|| a.target_id.cmp(&b.target_id))
    });

    let mut bundled_profiles = BTreeMap::new();
    for pid in &profile_ids {
        let pcfg_val = &cfg.profiles[pid];
        bundled_profiles.insert(
            pid.clone(),
            BundledProfileConfig {
                profile_id: pid.clone(),
                std: pcfg_val
                    .get("std")
                    .and_then(Value::as_str)
                    .map(ToString::to_string),
                mode: pcfg_val
                    .get("mode")
                    .and_then(Value::as_str)
                    .map(ToString::to_string),
                configuration: pcfg_val.clone(),
                configuration_fingerprint: profile_cfg_fps[pid].clone(),
                status: "checked".to_string(),
                checked_targets: checked_by_profile.get(pid).copied().unwrap_or(0),
            },
        );
    }

    let mut files = BTreeMap::new();
    let mut file_contents = BTreeMap::new();
    files.insert(
        cfg.boundary_registry_relpath.clone(),
        BundledFileRecord {
            relpath: cfg.boundary_registry_relpath.clone(),
            bundle_relpath: format!("files/{}", cfg.boundary_registry_relpath),
            role: BundledFileRole::BoundaryRegistry,
            sha256: String::new(), // Filled from the exported bytes.
            size_bytes: reg_bytes.len() as u64,
        },
    );
    file_contents.insert(cfg.boundary_registry_relpath.clone(), reg_bytes);

    for (rel, bytes) in source_bytes_map {
        files.insert(
            rel.clone(),
            BundledFileRecord {
                relpath: rel.clone(),
                bundle_relpath: format!("files/{rel}"),
                role: BundledFileRole::Source,
                sha256: String::new(),
                size_bytes: bytes.len() as u64,
            },
        );
        file_contents.insert(rel, bytes);
    }
    for (rel, PinnedSpec { role, bytes, .. }) in specs {
        files.insert(
            rel.clone(),
            BundledFileRecord {
                relpath: rel.clone(),
                bundle_relpath: format!("files/{rel}"),
                role,
                sha256: String::new(),
                size_bytes: bytes.len() as u64,
            },
        );
        file_contents.insert(rel, bytes);
    }

    let overall_verdict =
        compute_overall_verdict(cfg.proof_scope, &bundled_targets, registry.entries.len());
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let telemetry =
        PhaseTelemetry::from_measured(elapsed_ms, peak_rss_kib(), cache_hits, cache_misses, false)?;

    crate::bundle::pin_expectations(&cfg.repo_root, &mut files, &mut file_contents)?;
    let manifest = BundleManifest {
        schema_version: REPLAY_BUNDLE_SCHEMA_VERSION,
        kind: REPLAY_BUNDLE_KIND.to_string(),
        created_at: Utc::now().to_rfc3339(),
        source_revision: cfg.source_revision.clone(),
        source_dirty: cfg.source_dirty,
        project_manifest_path: None,
        project_manifest_sha256: None,
        proof_scope: cfg.proof_scope,
        strategy: cfg.strategy.clone(),
        toolchain: cfg.toolchain.clone(),
        boundary_registry_path: cfg.boundary_registry_relpath.clone(),
        boundary_registry_sha256,
        boundary_entry_count: registry.entries.len(),
        profiles: bundled_profiles,
        files,
        targets: bundled_targets,
        overall_verdict,
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises,
        },
        telemetry: Some(telemetry.clone()),
        abi_exports: Vec::new(),
        library_artifacts: Vec::new(),
        bundle_sha256: String::new(),
    };

    let sealed_manifest = export_replay_bundle(manifest, &file_contents, &cfg.bundle_out_dir)?;
    Ok(IncrementalPassResult {
        manifest: sealed_manifest,
        telemetry,
        cache_hits,
        cache_misses,
        stored_entries,
    })
}

/// Run a clean cold pass and a warm incremental pass back-to-back and verify
/// exact clean-vs-incremental equivalence (`IncrementalEquivalenceReport`).
pub fn run_and_verify_incremental_equivalence<F>(
    clean_cfg: &IncrementalPassConfig,
    incremental_bundle_out_dir: &Path,
    max_workers: usize,
    checker: F,
) -> Result<
    (
        IncrementalPassResult,
        IncrementalPassResult,
        IncrementalEquivalenceReport,
    ),
    IncrementalError,
>
where
    F: Fn(
            &TargetDependencyClosure,
            &PreparedCacheKey,
        ) -> Result<TargetCheckOutput, IncrementalError>
        + Sync,
{
    let clean_res = run_incremental_pass_parallel(clean_cfg, max_workers, &checker)?;
    let mut warm_cfg = clean_cfg.clone();
    warm_cfg.bundle_out_dir = incremental_bundle_out_dir.to_path_buf();
    let inc_res = run_incremental_pass_parallel(&warm_cfg, max_workers, &checker)?;
    let eq = verify_incremental_equivalence(&clean_res.manifest, &inc_res.manifest)?;
    Ok((clean_res, inc_res, eq))
}

/// Run clean cold + warm incremental passes using `contracts_verify::VerificationEngine`
/// and return the sealed `IncrementalEquivalenceReport`.
pub fn verify_equivalence_with_contracts_verify<E>(
    clean_cfg: &IncrementalPassConfig,
    incremental_bundle_out_dir: &Path,
    engine: &VerificationEngine<E>,
    max_workers: usize,
) -> Result<
    (
        IncrementalPassResult,
        IncrementalPassResult,
        IncrementalEquivalenceReport,
    ),
    IncrementalError,
>
where
    E: AnTTExecutor + Sync,
{
    run_and_verify_incremental_equivalence(
        clean_cfg,
        incremental_bundle_out_dir,
        max_workers,
        |closure, prepared| {
            let key_inputs = prepared.inputs();
            let target = build_verification_target_from_closure(closure, key_inputs, &[]);
            let verdict = engine.verify_target(&target)?;
            target_check_output_from_verdict(closure, key_inputs, &verdict)
        },
    )
}
