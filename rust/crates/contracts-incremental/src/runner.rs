//! End-to-end incremental verification pass orchestrating widening, content-addressed
//! caching (`CacheStore`), freshness re-validation, two-phase replay bundle export,
//! and measured telemetry.

use chrono::Utc;
use contracts_boundaries::{load_registry, match_target_boundaries};
use contracts_schema::{
    canonical_json_sha256, read_regular_bytes, sha256_bytes, strict_contained_path,
    AnnotationStatus, ProgressRecord, ProofStatus,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::time::Instant;

use crate::budgets::{peak_rss_kib, PhaseTelemetry};
use crate::bundle::{
    export_replay_bundle, BundleManifest, BundledFileRecord, BundledFileRole,
    BundledProfileConfig, BundledTargetVerdict, ToolchainIdentity, REPLAY_BUNDLE_KIND,
    REPLAY_BUNDLE_SCHEMA_VERSION,
};
use crate::cache::{
    validate_strategy, CacheEntry, CacheKeyInputs, CacheStore, CheckReceipt, ProofScope,
};
use crate::error::IncrementalError;
use crate::widening::{
    compute_profile_dependencies_from_pinned, parse_and_pin_selected_sources,
    TargetDependencyClosure,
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

/// Configuration for `run_incremental_pass`.
#[derive(Debug, Clone)]
pub struct IncrementalPassConfig {
    pub repo_root: PathBuf,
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

/// Build default deterministic `CheckReceipt`s for a source-contract-level check
/// (strictly `ProofStatus::Unproved` under `ProofScope::SourceContracts`).
pub fn default_source_contract_check(
    closure: &TargetDependencyClosure,
    key_inputs: &CacheKeyInputs,
) -> Result<TargetCheckOutput, IncrementalError> {
    let log_digest = canonical_json_sha256(&json!({
        "target_id": closure.target_id,
        "profile_id": closure.profile_id,
        "sidecar_sha256": closure.sidecar_sha256,
        "dependency_fingerprint": closure.dependency_fingerprint,
        "theorem_digest": key_inputs.theorem_digest,
    }))?;
    let mut checks = BTreeMap::new();
    checks.insert(
        "source_to_model".to_string(),
        CheckReceipt {
            status: "checked".to_string(),
            log_sha256: None,
            selected_verdict: None,
            retained_artifacts: None,
        },
    );
    checks.insert(
        "source_contract".to_string(),
        CheckReceipt {
            status: "checked".to_string(),
            log_sha256: None,
            selected_verdict: None,
            retained_artifacts: None,
        },
    );
    checks.insert(
        "source_contract_kernel".to_string(),
        CheckReceipt {
            status: "checked".to_string(),
            log_sha256: Some(log_digest),
            selected_verdict: None,
            retained_artifacts: None,
        },
    );

    let mut obligations = BTreeMap::new();
    obligations.insert(
        "source_contract".to_string(),
        closure.sidecar_relpath.clone(),
    );

    let mut generated_inputs = BTreeMap::new();
    generated_inputs.insert(
        "model_digest".to_string(),
        json!(canonical_json_sha256(&json!({
            "profile_id": closure.profile_id,
            "target_id": closure.target_id,
            "source_sha256": closure.source_sha256,
            "sidecar_sha256": closure.sidecar_sha256,
            "dependency_fingerprint": closure.dependency_fingerprint,
        }))?),
    );
    generated_inputs.insert("profile_id".to_string(), json!(closure.profile_id));
    generated_inputs.insert("source_file".to_string(), json!(closure.source_relpath));

    Ok(TargetCheckOutput {
        outcome: ProofStatus::Unproved,
        checks,
        obligations,
        generated_inputs,
    })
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
    F: FnMut(&TargetDependencyClosure, &CacheKeyInputs) -> Result<TargetCheckOutput, IncrementalError>,
{
    let t0 = Instant::now();
    validate_strategy(&cfg.strategy)?;
    cfg.toolchain.validate()?;

    if cfg.profiles.is_empty() {
        return Err(IncrementalError::Validation(
            "at least one profile is required".to_string(),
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
    let reg_path = strict_contained_path(&cfg.repo_root, &cfg.boundary_registry_relpath)?;
    let reg_bytes = read_regular_bytes(&reg_path)?;
    let (registry, reg_summary) =
        load_registry(&reg_path, &cfg.repo_root, cfg.validate_boundary_paths)?;
    let boundary_registry_sha256 = reg_summary.registry_sha256;

    // Parse & pin selected sources + transitive includes + cross-file disjointness.
    let pinned_sources = parse_and_pin_selected_sources(
        &cfg.repo_root,
        &cfg.selected_sources,
        &cfg.include_dirs,
    )?;

    let profile_ids: Vec<String> = cfg.profiles.keys().cloned().collect();
    let graphs = compute_profile_dependencies_from_pinned(
        &pinned_sources,
        &profile_ids,
        &cfg.incomplete_closure_targets,
    )?;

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
    let mut pending_stores: Vec<(CacheKeyInputs, CacheEntry)> = Vec::new();
    let mut bundled_targets: Vec<BundledTargetVerdict> = Vec::new();
    let mut bundled_profiles: BTreeMap<String, BundledProfileConfig> = BTreeMap::new();

    for pid in &profile_ids {
        let graph = &graphs[pid];
        let pcfg_val = &cfg.profiles[pid];
        let pcfg_fp = &profile_cfg_fps[pid];
        let mut profile_checked_count = 0usize;

        for (tid, closure) in &graph.targets {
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
            let matched = match_target_boundaries(
                &registry,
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

            let key_inputs = CacheKeyInputs {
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
            };
            let pik = key_inputs.compute_key()?;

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
                    proof_input_key: pik,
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
                    proof_input_key: pik,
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
            if let Some(hit) = store.lookup(&key_inputs)? {
                cache_hits += 1;
                if matches!(hit.outcome, ProofStatus::Proved | ProofStatus::Conditional) {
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
                    proof_input_key: pik,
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
            let mut out = checker(closure, &key_inputs)?;
            // Enforce #219 boundary non-promotion automatically if checker returned Proved with assumptions/boundaries.
            if out.outcome == ProofStatus::Proved
                && (!assumptions.is_empty() || !matched_boundaries.is_empty())
            {
                out.outcome = ProofStatus::Conditional;
            }
            if cfg.proof_scope == ProofScope::SourceContracts
                && matches!(out.outcome, ProofStatus::Proved | ProofStatus::Conditional)
            {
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

            let storable = match cfg.proof_scope {
                ProofScope::Full => {
                    matches!(out.outcome, ProofStatus::Proved | ProofStatus::Conditional)
                }
                ProofScope::SourceContracts => out.outcome == ProofStatus::Unproved,
            };

            if storable {
                let entry = CacheEntry::build(
                    &key_inputs,
                    AnnotationStatus::Ready,
                    out.outcome,
                    progress.clone(),
                    out.checks.clone(),
                    out.obligations.clone(),
                    out.generated_inputs.clone(),
                )?;
                pending_stores.push((key_inputs, entry));
            }

            if matches!(out.outcome, ProofStatus::Proved | ProofStatus::Conditional) {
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
                proof_input_key: pik,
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

    // Freshness re-check BEFORE storing any cache entry (TOCTOU guard).
    let fresh_sources = parse_and_pin_selected_sources(
        &cfg.repo_root,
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

    let mut stored_entries = 0u64;
    for (k_in, entry) in &pending_stores {
        store.store(k_in, entry)?;
        stored_entries += 1;
    }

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
            sha256: sha256_bytes(&reg_bytes),
            size_bytes: reg_bytes.len() as u64,
        },
    );
    file_contents.insert(cfg.boundary_registry_relpath.clone(), reg_bytes);

    // Optional contracts.toml — only ignore genuine NotFound; propagate symlink/IO/traversal errors fail-closed!
    let mut project_manifest_path = None;
    let mut project_manifest_sha256 = None;
    let cfg_candidate = cfg.repo_root.join("contracts.toml");
    match fs::symlink_metadata(&cfg_candidate) {
        Ok(_) => {
            let cfg_path = strict_contained_path(&cfg.repo_root, "contracts.toml")?;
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

        let sc_path = strict_contained_path(&cfg.repo_root, &unit.sidecar_relpath)?;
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

    let overall_verdict = compute_overall_verdict(
        cfg.proof_scope,
        &bundled_targets,
        registry.entries.len(),
    );

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let telemetry = PhaseTelemetry::from_measured(
        elapsed_ms,
        peak_rss_kib(),
        cache_hits,
        cache_misses,
        false,
    )?;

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
    if targets.iter().any(|t| t.outcome == ProofStatus::Unsupported) {
        return ProofStatus::Unsupported;
    }
    if targets
        .iter()
        .all(|t| t.annotation_status == AnnotationStatus::Ready && matches!(t.outcome, ProofStatus::Proved | ProofStatus::Conditional))
    {
        if boundary_entry_count > 0
            || targets
                .iter()
                .any(|t| t.outcome == ProofStatus::Conditional || !t.assumptions.is_empty() || !t.matched_boundaries.is_empty())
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
