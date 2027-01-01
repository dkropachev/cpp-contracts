//! Generic multi-profile C++ inventory, source verification, incremental replay
//! equivalence (#186), and complete-coverage CI gate (#189).
//!
//! Domain and core-suite cases are verifier controls. Only target-specific
//! evidence can contribute to production coverage.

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
    ActiveBoundary, ObligationSpec, ScalarExpr, VerificationDomain, VerificationTarget,
};
use contracts_verify::suite::{CaseExpectedOutcome, CaseProvenance, SuiteRunReport};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::coverage::audit_cpp_coverage_policy_with_overlay;
use crate::error::CppError;
use crate::library::project_manifest_sha256;
use crate::project::CppProjectConfig;
use crate::suite::{
    build_cpp_core_suite_spec, inspect_cpp_core_suite, run_cpp_core_suite,
};

/// Example domains checked as controls, independent of production targets.
pub const CPP_VERIFIED_DOMAINS: &[VerificationDomain] = &[
    VerificationDomain::Scalar,
    VerificationDomain::Lifetime,
    VerificationDomain::Loops,
    VerificationDomain::AsyncFrameLifetime,
    VerificationDomain::AsyncTemporalSafety,
    VerificationDomain::Interference,
    VerificationDomain::Boundary,
    VerificationDomain::Structured,
];

/// Summary of one dual-kernel AnTT domain proof discharged as a verifier control.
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

/// Complete sealed result of running multi-profile C++ source verification,
/// incremental replay equivalence, and complete-coverage CI gate.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CppFullVerificationReport {
    pub schema_version: u32,
    pub kind: String,
    pub project_name: String,
    pub source_revision: String,
    pub source_dirty: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contracts_dir_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compile_commands_sha256: Option<String>,
    #[serde(default)]
    pub source_file_sha256s: BTreeMap<String, String>,
    #[serde(default)]
    pub sidecar_sha256s: BTreeMap<String, String>,
    #[serde(default)]
    pub residual_tcb_boundary_ids: Vec<String>,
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
    pub core_suite_report: Option<SuiteRunReport>,
    pub domain_controls: Vec<VerifiedDomainReceiptSummary>,
    pub deleted_overload_checks: BTreeMap<String, Value>,
    pub deleted_declaration_reports: BTreeMap<String, Value>,
    pub callback_reports: BTreeMap<String, Value>,
    pub gate_method_reports: BTreeMap<String, Value>,
    pub member_reports: BTreeMap<String, Value>,
    pub source_tu_reports: BTreeMap<String, Value>,
    pub exit_reports: BTreeMap<String, Value>,
    pub generated_reports: BTreeMap<String, Value>,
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
    pub proved_pure_targets: usize,
    pub conditional_tcb_targets: usize,
    pub unverified_tcb_boundaries: usize,
    pub specification_premises: usize,
    #[serde(default)]
    pub unlowered_clause_count: usize,
    #[serde(default)]
    pub structural_ast_audit_count: usize,
    #[serde(default)]
    pub semantic_vc_proved_count: usize,
    pub progress: ProgressRecord,
    pub fingerprint: String,
}

/// Options controlling `run_cpp_full_verification`.
#[derive(Debug, Clone)]
pub struct CppVerifyOptions {
    pub work_dir: PathBuf,
    pub max_workers: usize,
    pub contracts_dir: Option<PathBuf>,
    pub cmake_build_dir: Option<PathBuf>,
    pub compile_commands: Option<PathBuf>,
    pub source_revision: Option<String>,
    pub allow_dirty: bool,
    pub projection_plan: Option<PathBuf>,
    pub reuse_projections_sha256: Option<String>,
    pub reuse_scoped_sha256: Option<String>,
}

/// Classify a generic C++ source path into its primary `VerificationDomain`.
pub fn classify_cpp_source_domain(source_relpath: &str) -> VerificationDomain {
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

fn require_same_replays(
    reconciled: &EquivalenceReport,
    gate: Option<&EquivalenceReport>,
) -> Result<(), CppError> {
    if gate != Some(reconciled) {
        return Err(CppError::FullVerify(
            "coverage gate replay differs from reconciled bundles".into(),
        ));
    }
    Ok(())
}

/// Each preparation produces only a snapshot, never a coverage verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, clap::ValueEnum)]
#[serde(rename_all = "kebab-case")]
pub enum PreparationStage {
    Projections,
    Scoped,
}

#[derive(Debug, Serialize)]
pub(crate) struct Preparation {
    pub kind: &'static str,
    pub stage: PreparationStage,
    pub source_revision: String,
    pub snapshot_sha256: String,
    pub elapsed_ms: u64,
    pub peak_memory_kib: u64,
}

pub(crate) enum Outcome {
    Prepared(Preparation),
    Verified(Box<CppFullVerificationReport>),
}

/// Execute complete multi-profile C++ source verification, clean-vs-incremental
/// two-phase replay equivalence (`#186`), and complete-coverage CI gate (`#189`).
pub fn run_cpp_full_verification(
    repo_root: &Path,
    runner: &AnTTRunner,
    opts: &CppVerifyOptions,
) -> Result<CppFullVerificationReport, CppError> {
    match run(repo_root, runner, opts, None)? {
        Outcome::Verified(report) => Ok(*report),
        Outcome::Prepared(_) => Err(CppError::FullVerify("missing verification report".into())),
    }
}

pub(crate) fn run(
    repo_root: &Path,
    runner: &AnTTRunner,
    opts: &CppVerifyOptions,
    preparation: Option<PreparationStage>,
) -> Result<Outcome, CppError> {
    let start = std::time::Instant::now();
    if let Some(stage) = preparation {
        if opts.reuse_projections_sha256.is_some() || opts.reuse_scoped_sha256.is_some() {
            return Err(CppError::FullVerify(
                "preparation requires fresh inputs".into(),
            ));
        }
        if (stage == PreparationStage::Projections) != opts.projection_plan.is_some() {
            return Err(CppError::FullVerify(
                "only projections preparation requires --projection-plan".into(),
            ));
        }
    }
    reject_symlink_ancestors(repo_root, None)?;
    reject_symlink_ancestors(&opts.work_dir, None)?;
    if opts.cmake_build_dir.is_some() && opts.compile_commands.is_some() {
        return Err(CppError::FullVerify(
            "cannot combine --cmake-build-dir and --compile-commands".into(),
        ));
    }
    let contracts_root_buf = match &opts.contracts_dir {
        Some(dir) => {
            reject_symlink_ancestors(dir, None)?;
            dir.canonicalize()
                .map_err(|e| CppError::FullVerify(format!("invalid --contracts-dir `{}`: {e}", dir.display())))?
        }
        None => repo_root
            .canonicalize()
            .map_err(|e| CppError::FullVerify(e.to_string()))?,
    };
    let contracts_root = contracts_root_buf.as_path();
    let compile_commands_sha256 = match &opts.compile_commands {
        Some(db) => {
            reject_symlink_ancestors(db, None)?;
            Some(sha256_file(db)?)
        }
        None => None,
    };
    fs::create_dir_all(&opts.work_dir).map_err(|source| CppError::Io {
        path: opts.work_dir.clone(),
        source,
    })?;

    let (git_rev, source_dirty) = probe_git_revision_and_dirty(repo_root);
    if opts.contracts_dir.is_some() && source_dirty && !opts.allow_dirty {
        return Err(CppError::FullVerify(
            "upstream repository has unexpected modifications (dirty git working tree) while verifying with --contracts-dir; pass --allow-dirty only for local development".into(),
        ));
    }

    let cfg_path = strict_contained_path(contracts_root, "contracts.toml")?;
    let cfg_sha = sha256_file(&cfg_path)?;
    let cfg = load_config(&cfg_path)?;
    let project = CppProjectConfig::load(contracts_root)?;
    let declared_profiles = project.declared_profiles(&cfg);
    if declared_profiles.is_empty() {
        return Err(CppError::FullVerify(
            "contracts.toml declares no verification profiles".into(),
        ));
    }
    let boundary_path = strict_contained_path(contracts_root, &cfg.boundaries.registry)?;
    let (registry, reg_summary) = load_registry(&boundary_path, repo_root, true)?;
    let residual_tcb_boundary_ids: Vec<String> = registry
        .entries
        .iter()
        .filter(|e| e.is_unverified_tcb())
        .map(|e| e.id.clone())
        .collect();

    // 1. Live scan + zero-error hygiene lint across all project sidecars.
    let (sidecars, _backlog) = scan_and_parse(
        repo_root,
        &ScanOptions {
            source_roots: cfg.project.source_roots.clone(),
            exclude_prefixes: cfg.project.exclude_prefixes.clone(),
            paths: Vec::new(),
            sidecar_root: opts.contracts_dir.clone(),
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
        return Err(CppError::FullVerify(format!(
            "C++ sidecar lint failed fail-closed: {} error(s), {} pending target(s)",
            lint_error_count, lint_report.pending_targets
        )));
    }
    drop(lint_report);

    let mut source_file_sha256s = BTreeMap::new();
    let mut sidecar_sha256s = BTreeMap::new();
    for sc in &sidecars {
        sidecar_sha256s.insert(sc.relpath.clone(), sc.sha256.clone());
        let src_sha = sha256_file(&strict_contained_path(repo_root, &sc.source_relpath)?)?;
        source_file_sha256s.insert(sc.source_relpath.clone(), src_sha);
    }
    let contracts_dir_sha256 = if opts.contracts_dir.is_some() {
        Some(canonical_json_sha256(&(
            &cfg_sha,
            &reg_summary.registry_sha256,
            &sidecar_sha256s,
        ))?)
    } else {
        None
    };

    // 2. Coverage policy & optional core-suite alignment.
    let cov_policy =
        audit_cpp_coverage_policy_with_overlay(repo_root, opts.contracts_dir.as_deref(), None)?;
    if !cov_policy.passed {
        return Err(CppError::FullVerify(format!(
            "C++ multi-profile coverage policy failed: {:?}",
            cov_policy.diagnostics
        )));
    }

    // 3. Real dual-kernel AnTT verification of declared core semantic areas
    //    (positive + negative controls) and all 8 generic verification domains.
    let engine = VerificationEngine::new(runner.clone())
        .with_boundaries(registry.clone(), repo_root.to_path_buf());

    let source_revision = opts.source_revision.clone().unwrap_or(git_rev);
    let lock_path = strict_contained_path(contracts_root, &cfg.toolchain.lock_file)?;
    let lock_sha256 = sha256_file(&lock_path)?;
    let antt_manifest_sha = project_manifest_sha256(contracts_root)?;

    let core_suite_report = if !project.core_areas.is_empty() {
        let core_alignment = inspect_cpp_core_suite(repo_root)?;
        let primary_profile = &declared_profiles[0];
        let core_suite = build_cpp_core_suite_spec(repo_root, primary_profile)?;
        let mut suite_targets: BTreeMap<(String, String), VerificationTarget> = BTreeMap::new();
        let mut suite_provenances: BTreeMap<(String, String), CaseProvenance> = BTreeMap::new();

        for case in &core_suite.cases {
            let key = (case.profile_id.clone(), case.target_id.clone());
            let area_name = case
                .areas
                .first()
                .cloned()
                .unwrap_or_else(|| "core-area".to_string());
            let mut target = match case.expected_outcome {
                CaseExpectedOutcome::Violated => VerificationTarget {
                    id: case.target_id.clone(),
                    qualified_name: case.name.clone(),
                    source_file: format!("include/{area_name}.hh"),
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
                        boundary_id: project.boundaries.compiler_boundary_id.clone(),
                        category: "optimizing-compiler-and-coroutine-lowering".to_string(),
                        reason: format!("core area `{area_name}` conditional boundary"),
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
                antt_manifest_sha.clone(),
                canonical_json_sha256(&case.profile_id)?,
                lock_sha256.clone(),
                case.external_assumptions.clone(),
            )?;
            suite_provenances.insert(key, prov);
        }

        let report =
            run_cpp_core_suite(&core_suite, &engine, &suite_targets, &suite_provenances)?;
        if !report.passed {
            let failures: Vec<String> = report
                .cases
                .iter()
                .filter(|c| !c.passed)
                .map(|c| {
                    format!(
                        "{} (observed={}, reason={})",
                        c.case.name, c.observed_status, c.reason
                    )
                })
                .collect();
            return Err(CppError::FullVerify(format!(
                "core suite failed dual-kernel AnTT verification: {}",
                failures.join("; ")
            )));
        }
        Some(report)
    } else {
        None
    };

    let mut verified_domains = Vec::with_capacity(CPP_VERIFIED_DOMAINS.len());
    for &domain in CPP_VERIFIED_DOMAINS {
        let target = canonical_domain_target(domain);
        let verdict = engine.verify_target(&target)?;
        if !matches!(
            verdict.proof_status,
            ProofStatus::Proved | ProofStatus::Conditional
        ) {
            return Err(CppError::FullVerify(format!(
                "domain `{}` failed dual-kernel AnTT verification: status={}, diag={:?}",
                domain.as_str(),
                verdict.proof_status,
                verdict.diagnostic
            )));
        }
        let receipt = verdict.antt_receipt.as_ref().ok_or_else(|| {
            CppError::FullVerify(format!(
                "domain `{}` missing dual-kernel AnTT receipt",
                domain.as_str()
            ))
        })?;
        receipt.verify_integrity()?;
        if receipt.allow_axioms_used
            || receipt.allow_holes_used
            || !receipt.dual_kernel.terminal_passed
        {
            return Err(CppError::FullVerify(format!(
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

    // 4. Construct distinct, slot-consistent multi-profile configurations.
    let selected_sources: Vec<String> = sidecars
        .iter()
        .filter(|sc| !sc.target_blocks.is_empty())
        .map(|sc| sc.source_relpath.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let builds = opts.cmake_build_dir.as_deref();
    let compile_db = opts.compile_commands.as_deref();
    let mut expectation_databases = BTreeMap::new();
    let mut profiles_map: BTreeMap<String, Value> = BTreeMap::new();
    for pid in &declared_profiles {
        let pcfg = cfg.profiles.get(pid).ok_or_else(|| {
            CppError::FullVerify(format!("contracts.toml missing profile `{pid}`"))
        })?;
        let spec = crate::project::profile_spec(contracts_root, pid)?;
        let triple = pcfg
            .target_triple
            .clone()
            .unwrap_or_else(|| "x86_64-unknown-linux-gnu".to_string());
        let mut prof_obj = json!({
            "profile_id": pid,
            "std": spec.dialect,
            "mode": spec.mode,
            "target_triple": triple,
        });
        if let Some(db) = crate::project::profile_database(
            repo_root, contracts_root, pid, builds, compile_db,
        )? {
            let absolute = db.canonicalize().map_err(|e| CppError::FullVerify(e.to_string()))?;
            let sha = match &compile_commands_sha256 {
                Some(sha) => sha.clone(),
                None => sha256_file(&absolute)?,
            };
            prof_obj["compile_commands_sha256"] = json!(sha);
            expectation_databases.insert(pid.clone(), absolute);
        }
        if let Some(dir) = builds {
            if !project.generated_sources.is_empty() {
                let resolved_gen =
                    crate::generated::resolve_generated_sources(repo_root, &project, pid, dir)?;
                prof_obj["generated_sources"] = json!(resolved_gen
                    .iter()
                    .map(crate::generated::ResolvedGeneratedSource::digest_record)
                    .collect::<Vec<_>>());
            }
        }
        profiles_map.insert(pid.clone(), prof_obj);
    }

    let root = repo_root
        .canonicalize()
        .map_err(|e| CppError::FullVerify(e.to_string()))?;
    let snapshot_path = opts.work_dir.join("scoped-evidence.json");
    let context = || {
        crate::scoped::context(
            &root,
            contracts_root,
            &project,
            &declared_profiles,
            &sidecars,
            &profiles_map,
            runner,
            &boundary_path,
            &lock_sha256,
            compile_db,
        )
    };
    let before = context()?;
    let recheck_inputs = || -> Result<(), CppError> {
        for (profile, db) in &expectation_databases {
            if profiles_map[profile]["compile_commands_sha256"] != sha256_file(db)? {
                return Err(CppError::FullVerify(format!(
                    "compile database changed for {profile}"
                )));
            }
        }
        if let Some(dir) = builds {
            for (profile, info) in &profiles_map {
                if !project.generated_sources.is_empty() {
                    let live_gen =
                        crate::generated::resolve_generated_sources(&root, &project, profile, dir)?;
                    let live_val = json!(live_gen
                        .iter()
                        .map(crate::generated::ResolvedGeneratedSource::digest_record)
                        .collect::<Vec<_>>());
                    if info["generated_sources"] != live_val {
                        return Err(CppError::FullVerify(format!(
                            "generated source inputs or outputs changed during replay for {profile}"
                        )));
                    }
                }
            }
        }
        if before != context()? {
            return Err(CppError::FullVerify(
                "scoped inputs changed during replay".into(),
            ));
        }
        Ok(())
    };
    let extract_scoped = || {
        crate::scoped::Scoped::extract(
            &root,
            contracts_root,
            &project,
            &declared_profiles,
            &sidecars,
            &registry,
            runner,
            builds,
            compile_db,
            &cfg.project.source_roots,
            &cfg.project.exclude_prefixes,
        )
    };
    if let Some(stage) = preparation {
        let snapshot_sha256 = match stage {
            PreparationStage::Scoped => {
                let scoped = extract_scoped()?;
                contracts_incremental::snapshot::save(&snapshot_path, &before, &scoped)?
            }
            PreparationStage::Projections => {
                let (_, pin) = crate::production::verify(&root, opts, &before, &profiles_map)?;
                pin.ok_or_else(|| CppError::FullVerify("missing production snapshot".into()))?
            }
        };
        recheck_inputs()?;
        let peak_memory_kib = contracts_incremental::peak_rss_kib();
        if let Some(budgets) = &cfg.budgets {
            let limit = BudgetThresholds::from_config(budgets)?.max_peak_memory_kib;
            if peak_memory_kib == 0 || peak_memory_kib > limit {
                return Err(CppError::FullVerify(format!(
                    "preparation peak memory {peak_memory_kib} KiB outside 1..={limit}"
                )));
            }
        }
        return Ok(Outcome::Prepared(Preparation {
            kind: "cpp-preparation",
            stage,
            source_revision,
            snapshot_sha256,
            elapsed_ms: start.elapsed().as_millis() as u64,
            peak_memory_kib,
        }));
    }
    let preparing = std::time::Instant::now();
    let (projections, projection_snapshot_sha256) =
        crate::production::verify(&root, opts, &before, &profiles_map)?;
    let projection_preparation_ms = preparing.elapsed().as_millis() as u64;
    let production_projections: Vec<_> = projections.iter().map(|p| p.report().clone()).collect();
    let protocol_progress = crate::protocol_progress::verify(contracts_root, runner)?;
    let core_suite_sha = core_suite_report
        .as_ref()
        .map(|r| r.report_sha256.as_str())
        .unwrap_or("");
    let toolkit_digest = canonical_json_sha256(&(
        &production_projections,
        &protocol_progress["fingerprint"],
        &antt_manifest_sha,
        &verified_domains,
        core_suite_sha,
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
            fs::remove_dir_all(d).map_err(|source| CppError::Io {
                path: d.clone(),
                source,
            })?;
        }
    }

    let progress_premises: Vec<String> = DEFAULT_PROGRESS_PREMISES
        .iter()
        .map(|s| (*s).to_string())
        .collect();

    let mut clean_cfg = IncrementalPassConfig {
        repo_root: repo_root.to_path_buf(),
        contracts_dir: opts.contracts_dir.clone(),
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

    let started = std::time::Instant::now();
    let mut scoped = if let Some(pin) = &opts.reuse_scoped_sha256 {
        contracts_incremental::snapshot::restore(
            &snapshot_path,
            pin,
            &before,
            |saved: &crate::scoped::Scoped| {
                saved.replay(
                    &root,
                    contracts_root,
                    &project,
                    &declared_profiles,
                    builds,
                    compile_db,
                )
            },
        )?
    } else {
        extract_scoped()?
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
    // Generated sidecars have no regular source rows. Carry their failures
    // in both fingerprinted profile configurations so standalone re-gating
    // cannot lose checked counterexamples.
    for (profile, report) in &scoped.generated_reports {
        let failures = &report["evidence"]["counterexamples"];
        if failures.as_object().is_some_and(|cases| !cases.is_empty()) {
            let config = clean_cfg.profiles.get_mut(profile).ok_or_else(|| {
                CppError::FullVerify(format!("unknown generated profile {profile}"))
            })?;
            config["generated_functional_refutations"] = failures.clone();
        }
    }
    let check_target = |closure: &contracts_incremental::TargetDependencyClosure,
                        inputs: &contracts_incremental::PreparedCacheKey| {
        let mut result = catalog.check(closure, inputs)?;
        let refutations = &scoped.exit_reports[&closure.profile_id]["evidence"]
            ["functional_summary"]["counterexamples"];
        if let Some(model) = refutations.get(&closure.target_id) {
            result.outcome = ProofStatus::Violated;
            result
                .generated_inputs
                .insert("functional_counterexample".into(), model.clone());
        }
        Ok(result)
    };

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

    let (warm_cache_hits, warm_cache_misses, warm_elapsed_ms) = {
        let mut warm_cfg = clean_cfg;
        warm_cfg.bundle_out_dir = incremental_bundle_dir.clone();
        let warm_res = contracts_incremental::run_incremental_pass_parallel_with_preflight(
            &warm_cfg,
            opts.max_workers,
            || {
                scoped.replay(
                    &root,
                    contracts_root,
                    &project,
                    &declared_profiles,
                    builds,
                    compile_db,
                )?;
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
        verify_against_source: Some(repo_root.to_path_buf()),
        contracts_dir: opts.contracts_dir.clone(),
        strict: true,
        expected_toolkit_digest: Some(toolchain.toolkit_digest.clone()),
        include_dirs: cfg.project.source_roots.clone(),
    };
    let (equivalence, subsystem_coverage, scoped_obligations) = {
        let (clean, clean_manifest) = replay_bundle_with_manifest(&clean_bundle_dir, &replay_opts)?;
        let (warm, inc_manifest) =
            replay_bundle_with_manifest(&incremental_bundle_dir, &replay_opts)?;
        let cold = catalog.reconcile(&clean_manifest.targets)?;
        let stats = catalog.reconcile(&inc_manifest.targets)?;
        if cold.evidence_coverage != stats.evidence_coverage
            || clean.evidence_coverage != cold.evidence_coverage
            || warm.evidence_coverage != stats.evidence_coverage
        {
            return Err(CppError::FullVerify(
                "scoped evidence coverage differs between replay and live checks".into(),
            ));
        }
        let coverage = crate::subsystems::reconcile(
            &project,
            &declared_profiles,
            &sidecars,
            &clean_manifest.targets,
        )?;
        if coverage
            != crate::subsystems::reconcile(
                &project,
                &declared_profiles,
                &sidecars,
                &inc_manifest.targets,
            )?
        {
            return Err(CppError::FullVerify(
                "subsystem coverage differs across replays".into(),
            ));
        }
        (
            compare_clean_and_incremental(&clean_manifest, &inc_manifest)?,
            coverage,
            stats,
        )
    };
    catalog.recheck_projections(opts.max_workers)?;
    recheck_inputs()?;
    drop(sidecars);
    if !equivalence.equivalent {
        return Err(CppError::FullVerify(format!(
            "clean vs incremental replay equivalence failed ({} mismatch(es))",
            equivalence.mismatches.len()
        )));
    }

    // 6. Complete-coverage CI gate evaluation (#189).
    let mut gate_req = CoverageGateRequest::for_repo(repo_root.to_path_buf());
    gate_req.expectation_databases = expectation_databases;
    gate_req.expectation_flags = project.expectation_flags(&root, contracts_root, &cfg)?;
    gate_req.expectation_baseline = contracts_gate::expectations::baseline_path();
    gate_req.contracts_dir = opts.contracts_dir.clone();
    gate_req.declared_profiles = cfg.profiles.clone();
    gate_req.source_roots = cfg.project.source_roots.clone();
    gate_req.exclude_prefixes = cfg.project.exclude_prefixes.clone();
    gate_req.boundary_registry_path = Some(boundary_path);
    gate_req.require_canonical_boundaries = cfg.boundaries.require_canonical;
    gate_req.validate_boundary_paths = true;
    gate_req.require_all_profiles = true;
    gate_req.require_seastar_registry =
        project.boundaries.require_canonical_registry && cfg.project.name == "seastar";
    gate_req.allow_dirty = opts.allow_dirty;
    gate_req.clean_reference_bundle = Some(clean_bundle_dir.clone());
    gate_req.incremental_bundle = Some(incremental_bundle_dir.clone());
    gate_req.warm_replay = true;
    gate_req.verified_dependencies = project.verified_dependencies.clone();
    if let Some(ref b) = cfg.budgets {
        gate_req.budget_thresholds = Some(BudgetThresholds::from_config(b)?);
    }

    let gate_report = evaluate_coverage_gate(&gate_req)?;
    for (profile, db) in &gate_req.expectation_databases {
        if profiles_map[profile]["compile_commands_sha256"] != sha256_file(db)? {
            return Err(CppError::FullVerify(format!(
                "compile database changed during expectation checks for {profile}"
            )));
        }
    }
    require_same_replays(&equivalence, gate_report.equivalence.as_ref())?;

    let progress = gate_report.progress.clone();
    let overall_verdict = gate_report.overall_verdict;
    let unconditional_proved = gate_report.unconditional_proved;
    let whole_project_complete = gate_report.whole_project_complete;
    let proved_pure_targets = gate_report.proved_pure_targets;
    let conditional_tcb_targets = gate_report.conditional_tcb_targets;
    let unverified_tcb_boundaries = gate_report.boundary_audit.unverified_tcb_boundaries;
    let specification_premises = gate_report.boundary_audit.specification_premises;

    let mut unlowered_clause_count = 0usize;
    let mut structural_ast_audit_count = 0usize;
    let mut semantic_vc_proved_count = 0usize;
    for r in scoped.exit_reports.values() {
        let fs = &r["evidence"]["functional_summary"];
        unlowered_clause_count += fs["unlowered_clause_count"].as_u64().unwrap_or(0) as usize;
        structural_ast_audit_count +=
            fs["structural_ast_audit_count"].as_u64().unwrap_or(0) as usize;
        semantic_vc_proved_count += fs["semantic_vc_proved_count"].as_u64().unwrap_or(0) as usize;
    }
    for r in scoped.generated_reports.values() {
        let ev = &r["evidence"];
        unlowered_clause_count += ev["unlowered_clause_count"].as_u64().unwrap_or(0) as usize;
        structural_ast_audit_count +=
            ev["functional_structural_ast_audit_count"].as_u64().unwrap_or(0) as usize;
        semantic_vc_proved_count +=
            ev["functional_semantic_vc_proved_count"].as_u64().unwrap_or(0) as usize;
    }

    let mut report = CppFullVerificationReport {
        schema_version: 10,
        kind: "cpp-full-verification-report".to_string(),
        project_name: cfg.project.name,
        source_revision,
        source_dirty,
        contracts_dir_sha256,
        compile_commands_sha256,
        source_file_sha256s,
        sidecar_sha256s,
        residual_tcb_boundary_ids,
        lint_files_checked,
        lint_targets_checked,
        lint_error_count,
        restored_projections: if opts.reuse_projections_sha256.is_some() {
            production_projections.len()
        } else {
            0
        },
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
        generated_reports: scoped.generated_reports,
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
        proved_pure_targets,
        conditional_tcb_targets,
        unverified_tcb_boundaries,
        specification_premises,
        unlowered_clause_count,
        structural_ast_audit_count,
        semantic_vc_proved_count,
        progress,
        fingerprint: String::new(),
    };
    report.fingerprint = canonical_json_sha256(&report)?;

    atomic_write_json(&opts.work_dir.join("cpp-full-verification-report.json"), &report)?;
    atomic_write_json(
        &opts.work_dir.join("cpp-coverage-gate-report.json"),
        &report.gate_report,
    )?;
    Ok(Outcome::Verified(Box::new(report)))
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
