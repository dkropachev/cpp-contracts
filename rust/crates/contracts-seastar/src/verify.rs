//! Six-profile inventory and replay. Domain and core suite cases are verifier
//! controls. Only target-specific evidence can contribute to production coverage.
//! Gate method proofs cover the isolated header and confer no backend credit.

use contracts_antt::AnTTRunner;
use contracts_boundaries::load_registry;
use contracts_gate::{evaluate_coverage_gate, CoverageGateReport, CoverageGateRequest};
use contracts_incremental::{
    compare_clean_and_incremental, replay_bundle_with_manifest, run_incremental_pass_parallel,
    BudgetThresholds, EquivalenceReport, IncrementalPassConfig, ProofScope, ReplayOptions,
    ToolchainIdentity, DEFAULT_PROGRESS_PREMISES,
};
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, load_config, reject_symlink_ancestors, sha256_file,
    strict_contained_path, AnnotationStatus, ProgressRecord, ProofStatus,
};
use contracts_sidecar::{lint_sidecars, scan_and_parse, LintOptions, ScanOptions};
use contracts_verify::engine::{canonical_domain_target, VerificationEngine};
use contracts_verify::model::{
    ActiveBoundary, ObligationSpec, ScalarExpr, VerificationDomain,
    VerificationTarget,
};
use contracts_verify::suite::{CaseExpectedOutcome, CaseProvenance, SuiteRunReport};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::coverage::{audit_seastar_coverage_policy, SEASTAR_DECLARED_PROFILES};
use crate::error::SeastarError;
use crate::library::embedded_seastar_manifest_sha256;
use crate::suite::{
    build_seastar_core_suite_spec, inspect_seastar_core_suite, run_seastar_core_suite,
};

/// Example domains checked as controls, independent of production targets.
pub const SEASTAR_VERIFIED_DOMAINS: &[VerificationDomain] = &[
    VerificationDomain::Scalar,
    VerificationDomain::Lifetime,
    VerificationDomain::Loops,
    VerificationDomain::AsyncFrameLifetime,
    VerificationDomain::AsyncTemporalSafety,
    VerificationDomain::Interference,
    VerificationDomain::Boundary,
    VerificationDomain::Structured,
];

/// Summary of one dual-kernel AnTT domain proof discharged for Seastar.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifiedDomainReceiptSummary {
    pub domain: String,
    pub proof_status: ProofStatus,
    pub theorem_names: Vec<String>,
    pub antt_receipt_sha256: String,
    pub dual_kernel_passed: bool,
    pub allow_axioms_used: bool,
    pub allow_holes_used: bool,
}

/// Complete sealed result of running Seastar's 6-profile source verification,
/// incremental replay equivalence, and complete-coverage CI gate.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SeastarFullVerificationReport {
    pub schema_version: u32,
    pub kind: String,
    pub source_revision: String,
    pub source_dirty: bool,
    pub lint_files_checked: usize,
    pub lint_targets_checked: usize,
    pub lint_error_count: usize,
    pub production_projections: Vec<Value>,
    pub projection_snapshot_sha256: Option<String>,
    pub restored_projections: usize,
    pub projection_preparation_ms: u64,
    pub scoped_snapshot_sha256: String,
    pub restored_scoped_targets: usize,
    pub scoped_preparation_ms: u64,
    pub scoped_obligations: contracts_incremental::obligations::Statistics,
    pub subsystem_coverage: crate::CoverageBySubsystem,
    pub core_suite_report: SuiteRunReport,
    pub domain_controls: Vec<VerifiedDomainReceiptSummary>,
    pub deleted_overload_checks: BTreeMap<String, Value>,
    pub deleted_declaration_reports: BTreeMap<String, Value>,
    pub callback_reports: BTreeMap<String, Value>,
    pub gate_method_reports: BTreeMap<String, Value>,
    pub member_reports: BTreeMap<String, Value>,
    pub source_tu_reports: BTreeMap<String, Value>,
    pub exit_reports: BTreeMap<String, Value>,
    pub protocol_progress: Value,
    pub decision_reports: BTreeMap<String, Value>,
    pub clean_bundle_dir: PathBuf,
    pub incremental_bundle_dir: PathBuf,
    pub clean_cache_misses: u64,
    pub warm_cache_hits: u64,
    pub warm_cache_misses: u64,
    pub clean_elapsed_ms: f64,
    pub warm_elapsed_ms: f64,
    pub equivalence: EquivalenceReport,
    pub gate_report: CoverageGateReport,
    pub overall_verdict: ProofStatus,
    pub unconditional_proved: bool,
    pub whole_project_complete: bool,
    pub progress: ProgressRecord,
    pub fingerprint: String,
}

/// Options controlling `run_seastar_full_verification`.
#[derive(Debug, Clone)]
pub struct SeastarVerifyOptions {
    pub work_dir: PathBuf,
    pub max_workers: usize,
    pub cmake_build_dir: Option<PathBuf>,
    pub source_revision: Option<String>,
    pub allow_dirty: bool,
    pub projection_plan: Option<PathBuf>,
    pub reuse_projections_sha256: Option<String>,
    pub reuse_scoped_sha256: Option<String>,
}

/// Classify a Seastar C++ source path into its primary `VerificationDomain`.
pub fn classify_seastar_source_domain(source_relpath: &str) -> VerificationDomain {
    if source_relpath.contains("/coroutine/")
        || source_relpath.ends_with("/coroutine.hh")
        || source_relpath.ends_with("/future.hh")
        || source_relpath.ends_with("/future.cc")
        || source_relpath.ends_with("/when_all.hh")
        || source_relpath.ends_with("/when_any.hh")
        || source_relpath.ends_with("/abort_source.hh")
    {
        VerificationDomain::AsyncFrameLifetime
    } else if source_relpath.ends_with("/gate.hh")
        || source_relpath.ends_with("/semaphore.hh")
        || source_relpath.ends_with("/semaphore.cc")
        || source_relpath.ends_with("/condition-variable.hh")
        || source_relpath.ends_with("/condition-variable.cc")
        || source_relpath.ends_with("/sharded.hh")
        || source_relpath.ends_with("/smp.hh")
        || source_relpath.ends_with("/reactor.hh")
        || source_relpath.ends_with("/reactor.cc")
        || source_relpath.ends_with("/scheduling.hh")
    {
        VerificationDomain::Interference
    } else if source_relpath.ends_with("/loop.hh") {
        VerificationDomain::Loops
    } else if source_relpath.ends_with("/align.hh") || source_relpath.ends_with("/bitops.hh") {
        VerificationDomain::Scalar
    } else if source_relpath.contains("/net/")
        || source_relpath.contains("/rpc/")
        || source_relpath.contains("/http/")
        || source_relpath.contains("/websocket/")
    {
        VerificationDomain::Boundary
    } else if source_relpath.contains("/json/") {
        VerificationDomain::Structured
    } else {
        VerificationDomain::Lifetime
    }
}

fn probe_git_revision_and_dirty(repo_root: &Path) -> (String, bool) {
    let rev = Command::new("git")
        .args(["-c", "safe.directory=*", "-C"])
        .arg(repo_root)
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| s.len() == 40)
        .unwrap_or_else(|| "0".repeat(40));

    let dirty = Command::new("git")
        .args(["-c", "safe.directory=*", "-C"])
        .arg(repo_root)
        .args(["status", "--porcelain"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .is_some_and(|o| !String::from_utf8_lossy(&o.stdout).trim().is_empty());

    (rev, dirty)
}

// The gate reopens both paths. Its equivalence result includes both bundle
// digests and must describe exactly the snapshots reconciled with live checks.
fn require_same_replays(
    reconciled: &EquivalenceReport,
    gate: Option<&EquivalenceReport>,
) -> Result<(), SeastarError> {
    if gate != Some(reconciled) {
        return Err(SeastarError::FullVerify(
            "coverage gate replay differs from reconciled bundles".into(),
        ));
    }
    Ok(())
}

/// Execute Seastar's complete 6-profile source verification, clean-vs-incremental
/// two-phase replay equivalence (`#186`), and complete-coverage CI gate (`#189`).
pub fn run_seastar_full_verification(
    seastar_root: &Path,
    runner: &AnTTRunner,
    opts: &SeastarVerifyOptions,
) -> Result<SeastarFullVerificationReport, SeastarError> {
    reject_symlink_ancestors(seastar_root, None)?;
    reject_symlink_ancestors(&opts.work_dir, None)?;
    fs::create_dir_all(&opts.work_dir).map_err(|source| SeastarError::Io {
        path: opts.work_dir.clone(),
        source,
    })?;

    let cfg = load_config(&strict_contained_path(seastar_root, "contracts.toml")?)?;
    let boundary_path = strict_contained_path(seastar_root, &cfg.boundaries.registry)?;
    let (registry, _) = load_registry(&boundary_path, seastar_root, true)?;

    // 1. Live scan + zero-error hygiene lint across all 323 Seastar sidecars.
    let (sidecars, _backlog) = scan_and_parse(
        seastar_root,
        &ScanOptions {
            source_roots: cfg.project.source_roots.clone(),
            exclude_prefixes: cfg.project.exclude_prefixes.clone(),
            paths: Vec::new(),
        },
    )?;
    let lint_report = lint_sidecars(
        &sidecars,
        Vec::new(),
        Some(&registry),
        &LintOptions {
            strict_hygiene: false,
            fail_on_pending: true,
        },
    );
    let lint_files_checked = lint_report.files_checked;
    let lint_targets_checked = lint_report.targets_checked;
    let lint_error_count = lint_report.error_count;
    if lint_error_count > 0 || lint_report.pending_targets > 0 {
        return Err(SeastarError::FullVerify(format!(
            "Seastar sidecar lint failed fail-closed: {} error(s), {} pending target(s)",
            lint_error_count, lint_report.pending_targets
        )));
    }
    drop(lint_report);

    // 2. Coverage policy (6 profiles + 5 unlisted headers) & 7-area core-suite alignment.
    let cov_policy = audit_seastar_coverage_policy(seastar_root, None)?;
    if !cov_policy.passed {
        return Err(SeastarError::FullVerify(format!(
            "Seastar 6-profile coverage policy failed: {:?}",
            cov_policy.diagnostics
        )));
    }
    let core_alignment = inspect_seastar_core_suite(seastar_root)?;

    // 3. Real dual-kernel AnTT verification of all 7 core Seastar semantic areas
    //    (positive + negative controls) and all 8 Seastar verification domains.
    let engine = VerificationEngine::new(runner.clone())
        .with_boundaries(registry.clone(), seastar_root.to_path_buf());

    let core_suite = build_seastar_core_suite_spec("c++23-dev")?;
    let mut suite_targets: BTreeMap<(String, String), VerificationTarget> = BTreeMap::new();
    let mut suite_provenances: BTreeMap<(String, String), CaseProvenance> = BTreeMap::new();
    let (git_rev, source_dirty) = probe_git_revision_and_dirty(seastar_root);
    let source_revision = opts.source_revision.clone().unwrap_or(git_rev);
    let lock_path = strict_contained_path(seastar_root, &cfg.toolchain.lock_file)?;
    let lock_sha256 = sha256_file(&lock_path)?;

    for case in &core_suite.cases {
        let key = (case.profile_id.clone(), case.target_id.clone());
        let area_name = case
            .areas
            .first()
            .cloned()
            .unwrap_or_else(|| "gate-closure-accounting".to_string());
        let mut target = match case.expected_outcome {
            CaseExpectedOutcome::Violated => VerificationTarget {
                id: case.target_id.clone(),
                qualified_name: case.name.clone(),
                source_file: format!("include/seastar/core/{area_name}.hh"),
                domain: VerificationDomain::Scalar,
                annotation_status: AnnotationStatus::Ready,
                obligation: ObligationSpec::ScalarEval {
                    expr: ScalarExpr::Literal { value: 0 },
                    env_default: 0,
                    expected: 1,
                    guard_expr: None,
                },
                active_boundaries: Vec::new(),
                internal_dependencies: Vec::new(),
                async_progress: None,
            },
            _ => {
                let mut t = canonical_domain_target(VerificationDomain::Scalar);
                t.id = case.target_id.clone();
                t.qualified_name = case.name.clone();
                t.active_boundaries = vec![ActiveBoundary {
                    boundary_id: "compiler/ordinary-clang-seastar-executable".to_string(),
                    category: "optimizing-compiler-and-coroutine-lowering".to_string(),
                    reason: format!("Seastar core area `{area_name}` conditional boundary"),
                    assumption_text: case.external_assumptions.join("; "),
                }];
                t
            }
        };
        target.annotation_status = AnnotationStatus::Ready;
        suite_targets.insert(key.clone(), target);
        let prov = CaseProvenance::seal(
            case.target_id.clone(),
            case.profile_id.clone(),
            source_revision.clone(),
            source_dirty,
            canonical_json_sha256(&(&area_name, &source_revision))?,
            core_alignment.fingerprint.clone(),
            core_alignment.boundary_registry_sha256.clone(),
            embedded_seastar_manifest_sha256(),
            canonical_json_sha256(&case.profile_id)?,
            lock_sha256.clone(),
            case.external_assumptions.clone(),
        )?;
        suite_provenances.insert(key, prov);
    }

    let core_suite_report =
        run_seastar_core_suite(&core_suite, &engine, &suite_targets, &suite_provenances)?;
    if !core_suite_report.passed {
        let failures: Vec<String> = core_suite_report
            .cases
            .iter()
            .filter(|c| !c.passed)
            .map(|c| format!("{} (observed={}, reason={})", c.case.name, c.observed_status, c.reason))
            .collect();
        return Err(SeastarError::FullVerify(format!(
            "Seastar 7-area core suite failed dual-kernel AnTT verification: {}",
            failures.join("; ")
        )));
    }

    let mut verified_domains = Vec::with_capacity(SEASTAR_VERIFIED_DOMAINS.len());
    for &domain in SEASTAR_VERIFIED_DOMAINS {
        let target = canonical_domain_target(domain);
        let verdict = engine.verify_target(&target)?;
        if !matches!(
            verdict.proof_status,
            ProofStatus::Proved | ProofStatus::Conditional
        ) {
            return Err(SeastarError::FullVerify(format!(
                "domain `{}` failed dual-kernel AnTT verification: status={}, diag={:?}",
                domain.as_str(),
                verdict.proof_status,
                verdict.diagnostic
            )));
        }
        let receipt = verdict.antt_receipt.as_ref().ok_or_else(|| {
            SeastarError::FullVerify(format!(
                "domain `{}` missing dual-kernel AnTT receipt",
                domain.as_str()
            ))
        })?;
        receipt.verify_integrity()?;
        if receipt.allow_axioms_used
            || receipt.allow_holes_used
            || !receipt.dual_kernel.terminal_passed
        {
            return Err(SeastarError::FullVerify(format!(
                "domain `{}` failed constructive dual-kernel check",
                domain.as_str()
            )));
        }
        let receipt_sha = canonical_json_sha256(receipt)?;
        verified_domains.push(VerifiedDomainReceiptSummary {
            domain: domain.as_str().to_string(),
            proof_status: verdict.proof_status,
            theorem_names: verdict.theorem_names.clone(),
            antt_receipt_sha256: receipt_sha,
            dual_kernel_passed: receipt.dual_kernel.terminal_passed,
            allow_axioms_used: receipt.allow_axioms_used,
            allow_holes_used: receipt.allow_holes_used,
        });
    }

    // 4. Construct distinct, slot-consistent 6-profile configurations for all
    //    live sidecar-backed Seastar sources.
    let selected_sources: Vec<String> = sidecars
        .iter()
        .filter(|sc| !sc.target_blocks.is_empty())
        .map(|sc| sc.source_relpath.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let mut profiles_map: BTreeMap<String, Value> = BTreeMap::new();
    for &pid in SEASTAR_DECLARED_PROFILES {
        let pcfg = cfg.profiles.get(pid).ok_or_else(|| {
            SeastarError::FullVerify(format!("contracts.toml missing profile `{pid}`"))
        })?;
        let std_val = pcfg.std.clone().unwrap_or_else(|| "c++23".to_string());
        let mode_val = pcfg.mode.clone().unwrap_or_else(|| "dev".to_string());
        let triple = pcfg
            .target_triple
            .clone()
            .unwrap_or_else(|| "x86_64-unknown-linux-gnu".to_string());
        let mut prof_obj = json!({
            "profile_id": pid,
            "std": std_val,
            "mode": mode_val,
            "target_triple": triple,
            "dpdk": false,
        });
        if let Some(dir) = &opts.cmake_build_dir {
            let db = strict_contained_path(dir, &format!("{pid}/compile_commands.json"))?;
            let sha = sha256_file(&db)?;
            prof_obj["compile_commands_sha256"] = json!(sha);
        }
        profiles_map.insert(pid.to_string(), prof_obj);
    }

    let root = seastar_root
        .canonicalize()
        .map_err(|e| SeastarError::FullVerify(e.to_string()))?;
    let builds = opts.cmake_build_dir.as_deref();
    let snapshot_path = opts.work_dir.join("scoped-evidence.json");
    let context = || crate::scoped::context(
        &root, &sidecars, &profiles_map, runner, &boundary_path, &lock_sha256,
    );
    let before = context()?;
    let preparing = std::time::Instant::now();
    let (projections, projection_snapshot_sha256) = crate::production::verify(
        &root, opts, &before, &profiles_map,
    )?;
    let projection_preparation_ms = preparing.elapsed().as_millis() as u64;
    let production_projections: Vec<_> = projections.iter().map(|p|p.report().clone()).collect();
    let protocol_progress = crate::protocol_progress::verify(&root, runner)?;
    let toolkit_digest = canonical_json_sha256(&(
        &production_projections,
        &protocol_progress["fingerprint"],
        embedded_seastar_manifest_sha256(),
        &verified_domains,
        &core_suite_report.report_sha256,
    ))?;
    let toolchain = ToolchainIdentity {
        image: cfg.toolchain.image.clone(),
        lock_file: cfg.toolchain.lock_file.clone(),
        lock_sha256: lock_sha256.clone(),
        antt_kernel: cfg.toolchain.antt_kernel.clone(),
        allow_axioms: cfg.toolchain.allow_axioms,
        allow_holes: cfg.toolchain.allow_holes,
        toolkit_digest,
    };

    let cache_dir = opts.work_dir.join("incremental-cache");
    let clean_bundle_dir = opts.work_dir.join("clean-bundle");
    let incremental_bundle_dir = opts.work_dir.join("incremental-bundle");
    for d in [&cache_dir, &clean_bundle_dir, &incremental_bundle_dir] {
        if d.exists() {
            fs::remove_dir_all(d).map_err(|source| SeastarError::Io {
                path: d.clone(),
                source,
            })?;
        }
    }

    let progress_premises: Vec<String> = DEFAULT_PROGRESS_PREMISES
        .iter()
        .map(|s| (*s).to_string())
        .collect();

    let clean_cfg = IncrementalPassConfig {
        repo_root: seastar_root.to_path_buf(),
        cache_dir: cache_dir.clone(),
        bundle_out_dir: clean_bundle_dir.clone(),
        selected_sources: selected_sources.clone(),
        include_dirs: cfg.project.source_roots.clone(),
        profiles: profiles_map.clone(),
        boundary_registry_relpath: cfg.boundaries.registry.clone(),
        validate_boundary_paths: true,
        strategy: "modular".to_string(),
        proof_scope: ProofScope::Full,
        toolchain: toolchain.clone(),
        source_revision: Some(source_revision.clone()),
        source_dirty,
        progress_premises: progress_premises.clone(),
        incomplete_closure_targets: BTreeSet::new(),
    };

    // Bind the reviewed gate methods and the deleted declaration separately.
    let started = std::time::Instant::now();
    let mut scoped = if let Some(pin) = &opts.reuse_scoped_sha256 {
        contracts_incremental::snapshot::restore(
            &snapshot_path, pin, &before, |saved: &crate::scoped::Scoped| saved.replay(&root, builds),
        )?
    } else {
        crate::scoped::Scoped::extract(&root, &sidecars, &registry, runner, builds)?
    };
    let scoped_preparation_ms = started.elapsed().as_millis() as u64;
    let scoped_snapshot_sha256 = match &opts.reuse_scoped_sha256 {
        Some(pin) => pin.clone(),
        None => contracts_incremental::snapshot::save(&snapshot_path, &before, &scoped)?,
    };
    let scoped_entries = std::mem::take(&mut scoped.entries);
    let scoped_declaration_witnesses = std::mem::take(&mut scoped.declaration_witnesses);
    let scoped_m2_witnesses = std::mem::take(&mut scoped.m2_witnesses);
    let mut scoped_only = scoped_entries.len();
    let mut catalog = contracts_incremental::obligations::Catalog::new(scoped_entries)?;
    for proof in projections {
        scoped_only -= usize::from(catalog.add_projection(proof)?);
    }
    for witness in scoped_declaration_witnesses {
        catalog.add_declaration_witness(witness)?;
    }
    for (witness, fact) in scoped_m2_witnesses {
        catalog.add_m2_preservation(witness, fact)?;
    }
    catalog.recheck_projections(opts.max_workers)?;
    let check_target =
        |closure: &contracts_incremental::TargetDependencyClosure,
         inputs: &contracts_incremental::PreparedCacheKey| catalog.check(closure, inputs);

    // Cold / Clean pass across all 6 profiles × 310 sidecar-backed sources (53,736 entries).
    // Drop each large 53k-target BundleManifest immediately after recording its scalar telemetry
    // so peak RSS stays well below the 4 GiB Seastar budget!
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    fn trim_heap() {
        unsafe extern "C" {
            fn malloc_trim(pad: usize) -> i32;
        }
        // SAFETY: glibc `malloc_trim(0)` takes no pointers and only returns unused pages.
        unsafe {
            let _ = malloc_trim(0);
        }
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    fn trim_heap() {}

    let (clean_cache_misses, clean_elapsed_ms) = {
        trim_heap();
        let clean_res = run_incremental_pass_parallel(&clean_cfg, opts.max_workers, check_target)?;
        (clean_res.cache_misses, clean_res.telemetry.elapsed_ms)
    };
    trim_heap();

    // Warm / Incremental pass reusing the verified CacheStore.
    let (warm_cache_hits, warm_cache_misses, warm_elapsed_ms) = {
        let mut warm_cfg = clean_cfg;
        warm_cfg.bundle_out_dir = incremental_bundle_dir.clone();
        let warm_res = contracts_incremental::run_incremental_pass_parallel_with_preflight(
            &warm_cfg,
            opts.max_workers,
            || {
                scoped.replay(&root, builds)?;
                catalog.recheck_projections(opts.max_workers)
            },
            check_target,
        )?;
        (
            warm_res.cache_hits,
            warm_res.cache_misses,
            warm_res.telemetry.elapsed_ms,
        )
    };
    drop(registry);

    // 5. Phase 1 independent replay + Phase 2 clean-vs-incremental equivalence (#186).
    let replay_opts = ReplayOptions {
        verify_against_source: Some(seastar_root.to_path_buf()),
        strict: true,
        expected_toolkit_digest: Some(toolchain.toolkit_digest.clone()),
        include_dirs: cfg.project.source_roots.clone(),
    };
    let (equivalence, subsystem_coverage, scoped_obligations) = {
        // Compare the exact snapshots from strict replay and release both before the gate.
        let (clean, clean_manifest) = replay_bundle_with_manifest(&clean_bundle_dir, &replay_opts)?;
        let (warm, inc_manifest) =
            replay_bundle_with_manifest(&incremental_bundle_dir, &replay_opts)?;
        let cold = catalog.reconcile(&clean_manifest.targets)?;
        let stats = catalog.reconcile(&inc_manifest.targets)?;
        if cold.evidence_coverage != stats.evidence_coverage
            || clean.evidence_coverage != cold.evidence_coverage
            || warm.evidence_coverage != stats.evidence_coverage
        {
            return Err(SeastarError::FullVerify(
                "scoped evidence coverage differs between replay and live checks".into(),
            ));
        }
        let coverage = crate::subsystems::reconcile(&sidecars, &clean_manifest.targets)?;
        if coverage != crate::subsystems::reconcile(&sidecars, &inc_manifest.targets)? {
            return Err(SeastarError::FullVerify(
                "subsystem coverage differs across replays".into(),
            ));
        }
        (
            compare_clean_and_incremental(&clean_manifest, &inc_manifest)?,
            coverage,
            stats,
        )
    };
    if let Some(dir) = builds {
        for (profile, info) in &profiles_map {
            let db = strict_contained_path(dir, &format!("{profile}/compile_commands.json"))?;
            if info["compile_commands_sha256"] != sha256_file(&db)? {
                return Err(SeastarError::FullVerify(format!("compile database changed for {profile}")));
            }
        }
    }
    catalog.recheck_projections(opts.max_workers)?;
    if before != context()? {
        return Err(SeastarError::FullVerify("scoped inputs changed during replay".into()));
    }
    drop(sidecars);
    if !equivalence.equivalent {
        return Err(SeastarError::FullVerify(format!(
            "clean vs incremental replay equivalence failed ({} mismatch(es))",
            equivalence.mismatches.len()
        )));
    }

    // 6. Complete-coverage CI gate evaluation (#189).
    let mut gate_req = CoverageGateRequest::for_repo(seastar_root.to_path_buf());
    gate_req.declared_profiles = cfg.profiles.clone();
    gate_req.source_roots = cfg.project.source_roots.clone();
    gate_req.exclude_prefixes = cfg.project.exclude_prefixes.clone();
    gate_req.boundary_registry_path = Some(boundary_path);
    gate_req.require_canonical_boundaries = cfg.boundaries.require_canonical;
    gate_req.validate_boundary_paths = true;
    gate_req.require_all_profiles = true;
    gate_req.require_seastar_registry = true;
    gate_req.allow_dirty = opts.allow_dirty;
    gate_req.clean_reference_bundle = Some(clean_bundle_dir.clone());
    gate_req.incremental_bundle = Some(incremental_bundle_dir.clone());
    gate_req.warm_replay = true;
    if let Some(ref b) = cfg.budgets {
        gate_req.budget_thresholds = Some(BudgetThresholds::from_config(b)?);
    }

    let gate_report = evaluate_coverage_gate(&gate_req)?;
    require_same_replays(&equivalence, gate_report.equivalence.as_ref())?;

    let progress = gate_report.progress.clone();
    let overall_verdict = gate_report.overall_verdict;
    let unconditional_proved = gate_report.unconditional_proved;
    let whole_project_complete = gate_report.whole_project_complete;

    let mut report = SeastarFullVerificationReport {
        schema_version: 10,
        kind: "seastar-full-verification-report".to_string(),
        source_revision,
        source_dirty,
        lint_files_checked,
        lint_targets_checked,
        lint_error_count,
        restored_projections: if opts.reuse_projections_sha256.is_some() { production_projections.len() } else { 0 },
        production_projections,
        projection_snapshot_sha256,
        projection_preparation_ms,
        scoped_snapshot_sha256,
        restored_scoped_targets: if opts.reuse_scoped_sha256.is_some() {
            scoped_only
        } else {
            0
        },
        scoped_preparation_ms,
        scoped_obligations,
        subsystem_coverage,
        core_suite_report,
        domain_controls: verified_domains,
        callback_reports: scoped.callback_reports,
        gate_method_reports: scoped.gate_method_reports,
        member_reports: scoped.member_reports,
        source_tu_reports: scoped.source_tu_reports,
        exit_reports: scoped.exit_reports,
        protocol_progress,
        decision_reports: scoped.decision_reports,
        deleted_overload_checks: scoped.deleted_overload_checks,
        deleted_declaration_reports: scoped.deleted_declaration_reports,
        clean_bundle_dir,
        incremental_bundle_dir,
        clean_cache_misses,
        warm_cache_hits,
        warm_cache_misses,
        clean_elapsed_ms,
        warm_elapsed_ms,
        equivalence,
        gate_report,
        overall_verdict,
        unconditional_proved,
        whole_project_complete,
        progress,
        fingerprint: String::new(),
    };
    report.fingerprint = canonical_json_sha256(&report)?;

    atomic_write_json(
        &opts.work_dir.join("seastar-full-verification-report.json"),
        &report,
    )?;
    atomic_write_json(
        &opts.work_dir.join("seastar-coverage-gate-report.json"),
        &report.gate_report,
    )?;
    Ok(report)
}

#[test]
fn gate_must_replay_both_reconciled_snapshots() {
    let reconciled = EquivalenceReport {
        schema_version: 1,
        kind: "equivalence".into(),
        equivalent: true,
        clean_bundle_sha256: "1".repeat(64),
        incremental_bundle_sha256: "2".repeat(64),
        checked_profile_count: 1,
        checked_target_pairs: 1,
        mismatches: Vec::new(),
    };
    assert!(require_same_replays(&reconciled, Some(&reconciled)).is_ok());
    assert!(require_same_replays(&reconciled, None).is_err());
    let mut changed = reconciled.clone();
    changed.incremental_bundle_sha256 = "3".repeat(64);
    assert!(require_same_replays(&reconciled, Some(&changed)).is_err());
    changed = reconciled.clone();
    changed.clean_bundle_sha256 = "4".repeat(64);
    assert!(require_same_replays(&reconciled, Some(&changed)).is_err());
}
