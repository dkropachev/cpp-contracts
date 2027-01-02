//! Generic Paired `(buggy, fixed)` VC Refutation Benchmark Suite & Runner
//! (Issue #635 / VC-6).
//!
//! Strictly generic and repository-agnostic: compiles real C++20 source fixtures
//! via `clang++` -> VC-3 `CfgFunction` -> VC-4/VC-5/VC-7/VC-8 symbolic VC engines
//! -> real dual-kernel `antt` + `antt-core --kernel both` (`0/0` axioms/holes,
//! `progress.discharged_by_safety == false` for liveness).
//!
//! Every `buggy` fixture MUST fail regular VC verification with a concretely
//! verified counterexample (`eval_vc_under_model == ModelEvalOutcome::ViolatesGoal`,
//! exact input/field values and failing CFG path), and every `fixed` fixture MUST
//! verify green with `0/0` dual-kernel AnTT receipts (zero false positives).

pub mod mutations;

use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_frontend_cpp::{
    lower_cpp_file_to_cfg, CalleeContractSpec, CfgLowerOptions, CfgLoweredFunction,
};
use contracts_ir::{CfgContract, CfgFunction, ExecutionDomain, ModifiesTarget, SharedType, TaintPolicy};
use contracts_schema::{canonical_json_sha256, sha256_bytes, ProofStatus, TheoremStrength};
use contracts_sidecar::{parse_contract_expr, ClausePhase, ContractEnv};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use tempfile::TempDir;

use crate::error::VerifyError;
use crate::vc::{
    build_contract_env_from_cfg, classify_safety_vc, eval_vc_under_model, verify_cfg_function,
    verify_cfg_function_with_antt, verify_concurrency_liveness,
    verify_concurrency_liveness_with_antt, verify_concurrency_safety,
    verify_concurrency_safety_with_antt, verify_taint_vcs, verify_taint_vcs_with_antt,
    ConcurrencyLivenessKind, ConcurrencyVcKind, ConcurrencyVcOptions, ConcreteCounterexample,
    ConcreteModel, ImplicitSafetyCategory, ModelEvalOutcome, TaintVcKind, TaintVcOptions,
    VcOutcome, VcResult, VcVerifyOptions, VerificationCondition,
};

pub const VC_BENCHMARK_SCHEMA_VERSION: u32 = 1;
pub const VC_BENCHMARK_KIND: &str = "vc-refutation-benchmark-report";

/// Which symbolic VC engine runs a paired `(buggy, fixed)` benchmark case.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum VcBenchmarkEngine {
    /// VC-4 explicit contract / independent specification verification.
    Vc4ExplicitContract,
    /// VC-5 automatic implicit C++ language-safety & async-lifecycle verification.
    Vc5ImplicitSafety,
    /// VC-7 untrusted-input taint & resource-bound verification.
    Vc7TaintResource,
    /// VC-8 execution-domain concurrency safety verification.
    Vc8ConcurrencySafety,
    /// VC-8 cancellation / throttle / close-queue fair liveness verification.
    Vc8ConcurrencyLiveness,
}

impl VcBenchmarkEngine {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Vc4ExplicitContract => "vc4-explicit-contract",
            Self::Vc5ImplicitSafety => "vc5-implicit-safety",
            Self::Vc7TaintResource => "vc7-taint-resource",
            Self::Vc8ConcurrencySafety => "vc8-concurrency-safety",
            Self::Vc8ConcurrencyLiveness => "vc8-concurrency-liveness",
        }
    }
}

/// Optional explicit contract clauses attached to a benchmark pair's `CfgFunction`s.
#[derive(Debug, Clone, Default)]
pub struct VcBenchmarkContractClauses {
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub ensures_on_throw: Vec<String>,
    pub invariants: Vec<String>,
    /// Extra record fields registered in the contract environment when a struct
    /// field is referenced only by the contract (not loaded in the buggy body).
    pub extra_self_fields: Vec<(String, SharedType)>,
    /// Apply `ensures` only to the fixed function (when the buggy function is
    /// expected to be refuted solely by implicit VC-5 safety with zero manual spec).
    pub ensures_fixed_only: bool,
}

/// One paired `(buggy, fixed)` systems-C++ benchmark fixture.
#[derive(Debug, Clone)]
pub struct VcBenchmarkCase {
    pub id: String,
    pub family: String,
    pub engine: VcBenchmarkEngine,
    /// Provenance classification (`implicit-vc5`, `implicit-vc7`, `implicit-vc8`,
    /// `independent`, `rfc`, or `bug-regression`).
    pub spec_provenance: String,
    pub buggy_symbol: String,
    pub fixed_symbol: String,
    pub cpp_source: String,
    pub contracts: VcBenchmarkContractClauses,
    pub callee_contracts: Vec<(String, CalleeContractSpec)>,
    pub taint_policy: Option<TaintPolicy>,
    pub execution_domains: Vec<ExecutionDomain>,
    pub object_domains: BTreeMap<String, ExecutionDomain>,
    pub liveness_kind: Option<ConcurrencyLivenessKind>,
    pub expected_safety_category: Option<ImplicitSafetyCategory>,
    pub expected_taint_kind: Option<TaintVcKind>,
    pub expected_concurrency_kind: Option<ConcurrencyVcKind>,
}

/// Sealed per-case result from running a paired `(buggy, fixed)` VC benchmark fixture.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VcBenchmarkCaseOutcome {
    pub id: String,
    pub family: String,
    pub engine: VcBenchmarkEngine,
    pub spec_provenance: String,
    pub buggy_symbol: String,
    pub fixed_symbol: String,
    pub buggy_status: ProofStatus,
    pub buggy_refuted: bool,
    pub buggy_model_verified: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub buggy_counterexamples: Vec<ConcreteCounterexample>,
    #[serde(default)]
    pub buggy_lasso_present: bool,
    pub fixed_status: ProofStatus,
    pub fixed_verified: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fixed_theorem_strength: Option<TheoremStrength>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fixed_progress_discharged_by_safety: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fixed_antt_receipt_sha256: Option<String>,
    pub fixed_antt_axioms_none_count: usize,
    pub fixed_antt_theorem_count: usize,
    pub fixed_antt_dual_kernel_passed: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
}

/// Cryptographically sealed report for a paired `(buggy, fixed)` VC refutation benchmark run.
///
/// Consumable directly by `contracts scorecard --vc-benchmark <path>` to populate
/// Axis 5 `integrity.vc_bug_refutation_rate`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VcBenchmarkReport {
    pub schema_version: u32,
    pub kind: String,
    pub suite_name: String,
    pub total: usize,
    pub buggy_refuted: usize,
    pub fixed_verified: usize,
    pub vc_bug_refutation_rate: f64,
    pub fixed_pass_rate: f64,
    pub dual_kernel_verified_cases: usize,
    pub allow_axioms_used: bool,
    pub allow_holes_used: bool,
    pub progress_discharged_by_safety: bool,
    pub cases: Vec<VcBenchmarkCaseOutcome>,
    pub fingerprint: String,
}

/// Reusable paired `(buggy, fixed)` VC refutation benchmark suite.
#[derive(Debug, Clone)]
pub struct VcBenchmarkSuite {
    pub name: String,
    pub cases: Vec<VcBenchmarkCase>,
}

/// Discover a usable `clang++` binary on the host/container.
pub fn discover_clang_driver() -> Result<PathBuf, VerifyError> {
    for cand in ["/usr/local/bin/clang++", "/usr/bin/clang++", "clang++"] {
        if Path::new(cand).exists() || cand == "clang++" {
            if let Ok(out) = Command::new(cand).arg("--version").output() {
                if out.status.success() {
                    return Ok(PathBuf::from(cand));
                }
            }
        }
    }
    Err(VerifyError::IntegrityViolation(
        "clang++ driver not found on PATH or /usr/local/bin/clang++".to_string(),
    ))
}

fn well_typed_input(ty: &crate::vc::VcType, value: &crate::vc::ConcreteValue) -> bool {
    use crate::vc::{ConcreteValue as V, VcType as T};
    match (ty, value) {
        (T::Bool, V::Bool { .. }) | (T::Pointer, V::Null | V::Ptr { .. }) => true,
        (T::Int { .. } | T::Opaque { .. }, V::Int { value }) => {
            value.parse::<i128>().is_ok_and(|v| v.to_string() == *value)
        }
        (T::Array { elem }, V::Array { entries, default }) => {
            well_typed_input(elem, default)
                && entries.iter().all(|(index, entry)| {
                    index.parse::<i128>().is_ok_and(|i| i.to_string() == *index)
                        && well_typed_input(elem, entry)
                })
        }
        _ => false,
    }
}

/// Independently verify that a concrete counterexample literally satisfies all VC
/// premises and falsifies the unsimplified VC goal (`ModelEvalOutcome::ViolatesGoal`)
/// and reconstruct the entire witness from those exact bindings. The trace,
/// clause, location and post-state are outputs of the VC, never trusted inputs.
pub fn verify_counterexample_against_vc(
    vc: &VerificationCondition,
    cex: &ConcreteCounterexample,
) -> bool {
    if cex.cfg_path.is_empty() {
        return false;
    }
    let mut model = ConcreteModel::new();
    for (name, ty) in &vc.free_vars {
        let value = if let Some(field) = name.strip_prefix("field::") {
            cex.field_inputs.get(&field.replace("::", "."))
        } else {
            cex.inputs.get(name).or_else(|| cex.intermediate_bindings.get(name))
        };
        let Some(value) = value else {
            return false;
        };
        if !well_typed_input(ty, value) {
            return false;
        }
        model.values.insert(name.clone(), value.clone());
    }
    if eval_vc_under_model(&vc.premises, &vc.goal, &vc.free_vars, &model)
        != ModelEvalOutcome::ViolatesGoal
    {
        return false;
    }
    let mut expected = crate::vc::solver::build_counterexample(vc, &model);
    // Domain checkers add context to the human explanation. It has no
    // evidentiary value. Compare every structured field, including outputs.
    expected.explanation.clone_from(&cex.explanation);
    expected == *cex
}

fn verify_any_refuted_vc_model(results: &[VcResult]) -> bool {
    let mut saw_refuted = false;
    for res in results {
        if let VcOutcome::Refuted(cex) = &res.outcome {
            saw_refuted = true;
            if !verify_counterexample_against_vc(&res.vc, cex) {
                return false;
            }
        }
    }
    saw_refuted
}

fn lower_case_cpp(
    clang_bin: &Path,
    case: &VcBenchmarkCase,
) -> Result<Vec<CfgLoweredFunction>, VerifyError> {
    let tmp = TempDir::new().map_err(|e| {
        VerifyError::IntegrityViolation(format!("failed to create benchmark tempdir: {e}"))
    })?;
    let safe_file = case
        .id
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect::<String>();
    let src_path = tmp.path().join(format!("src/{safe_file}.cpp"));
    fs::create_dir_all(src_path.parent().unwrap()).map_err(|e| {
        VerifyError::IntegrityViolation(format!("failed to create benchmark src dir: {e}"))
    })?;
    fs::write(&src_path, &case.cpp_source).map_err(|e| {
        VerifyError::IntegrityViolation(format!("failed to write benchmark C++ source: {e}"))
    })?;

    let sha = sha256_bytes(case.cpp_source.as_bytes());
    let mut opts = CfgLowerOptions::new()
        .with_repo_root(tmp.path())
        .with_source_sha256(sha)
        .with_profile("vc6-benchmark-cpp20");
    if matches!(
        case.engine,
        VcBenchmarkEngine::Vc8ConcurrencySafety | VcBenchmarkEngine::Vc8ConcurrencyLiveness
    ) {
        opts = opts.with_emit_overflow_checks(false);
    }
    for (callee, spec) in &case.callee_contracts {
        opts = opts.with_callee_contract(callee.clone(), spec.clone());
    }

    lower_cpp_file_to_cfg(
        clang_bin,
        tmp.path(),
        &src_path,
        &["-std=c++20".to_string()],
        None,
        &opts,
        Duration::from_secs(30),
    )
    .map_err(|e| {
        VerifyError::IntegrityViolation(format!(
            "Clang CFG lowering failed for benchmark case `{}`: {e}",
            case.id
        ))
    })
}

fn find_cfg(lowered: &[CfgLoweredFunction], symbol: &str) -> Result<CfgFunction, VerifyError> {
    lowered
        .iter()
        .find(|f| f.cfg.symbol == symbol)
        .map(|f| f.cfg.clone())
        .ok_or_else(|| {
            let avail: Vec<&str> = lowered.iter().map(|f| f.cfg.symbol.as_str()).collect();
            VerifyError::IntegrityViolation(format!(
                "benchmark symbol `{symbol}` not found in lowered C++ TU; available: {avail:?}"
            ))
        })
}

fn attach_clauses(
    cfg: &mut CfgFunction,
    clauses: &VcBenchmarkContractClauses,
    is_fixed: bool,
) -> Result<(), VerifyError> {
    let mut env = build_contract_env_from_cfg(cfg);
    if !clauses.extra_self_fields.is_empty() {
        for rec in env.records.values_mut() {
            for (fname, fty) in &clauses.extra_self_fields {
                rec.fields
                    .entry(fname.clone())
                    .or_insert_with(|| fty.clone());
            }
        }
    }
    for r in &clauses.requires {
        cfg.contract.requires.push(
            parse_contract_expr(r, ClausePhase::Requires, &env).map_err(|e| {
                VerifyError::IntegrityViolation(format!("failed to parse requires `{r}`: {e}"))
            })?,
        );
    }
    if is_fixed || !clauses.ensures_fixed_only {
        for e in &clauses.ensures {
            cfg.contract.ensures.push(
                parse_contract_expr(e, ClausePhase::Ensures, &env).map_err(|err| {
                    VerifyError::IntegrityViolation(format!("failed to parse ensures `{e}`: {err}"))
                })?,
            );
        }
    }
    for eot in &clauses.ensures_on_throw {
        cfg.contract.ensures_on_throw.push(
            parse_contract_expr(eot, ClausePhase::EnsuresOnThrow, &env).map_err(|err| {
                VerifyError::IntegrityViolation(format!(
                    "failed to parse ensures_on_throw `{eot}`: {err}"
                ))
            })?,
        );
    }
    for inv in &clauses.invariants {
        cfg.contract.invariants.push(
            parse_contract_expr(inv, ClausePhase::Invariant, &env).map_err(|err| {
                VerifyError::IntegrityViolation(format!(
                    "failed to parse invariant `{inv}`: {err}"
                ))
            })?,
        );
    }
    *cfg = cfg.clone().seal()?;
    Ok(())
}

fn sanitize_project_name(case_id: &str) -> String {
    let mut s = String::from("vc6_");
    for ch in case_id.chars() {
        if ch.is_ascii_alphanumeric() {
            s.push(ch.to_ascii_lowercase());
        } else {
            s.push('_');
        }
    }
    s
}

fn run_single_case(
    case: &VcBenchmarkCase,
    clang_bin: &Path,
    antt_runner: Option<&AnTTRunner>,
) -> Result<VcBenchmarkCaseOutcome, VerifyError> {
    let lowered = lower_case_cpp(clang_bin, case)?;
    let mut buggy_cfg = find_cfg(&lowered, &case.buggy_symbol)?;
    let mut fixed_cfg = find_cfg(&lowered, &case.fixed_symbol)?;

    // Attach explicit contract clauses, taint policies, and execution domains.
    if !case.contracts.requires.is_empty()
        || !case.contracts.ensures.is_empty()
        || !case.contracts.ensures_on_throw.is_empty()
        || !case.contracts.invariants.is_empty()
    {
        attach_clauses(&mut buggy_cfg, &case.contracts, false)?;
        attach_clauses(&mut fixed_cfg, &case.contracts, true)?;
    }

    if let Some(ref policy) = case.taint_policy {
        buggy_cfg = buggy_cfg.with_taint_policy(policy)?;
        fixed_cfg = fixed_cfg.with_taint_policy(policy)?;
    }

    if !case.execution_domains.is_empty() || !case.object_domains.is_empty() {
        for &d in &case.execution_domains {
            buggy_cfg.add_execution_domain(d);
            fixed_cfg.add_execution_domain(d);
        }
        for (obj, &d) in &case.object_domains {
            buggy_cfg.add_object_domain(obj.clone(), d);
            fixed_cfg.add_object_domain(obj.clone(), d);
        }
        buggy_cfg = buggy_cfg.seal()?;
        fixed_cfg = fixed_cfg.seal()?;
    }

    let proj_name = sanitize_project_name(&case.id);

    match case.engine {
        VcBenchmarkEngine::Vc4ExplicitContract | VcBenchmarkEngine::Vc5ImplicitSafety => {
            let opts = VcVerifyOptions {
                antt_project_name: proj_name,
                ..Default::default()
            };
            let bug_rep = verify_cfg_function(&buggy_cfg, &opts)?;
            let model_ok = verify_any_refuted_vc_model(&bug_rep.vc_results);
            let cat_ok = match case.expected_safety_category {
                Some(expected) => bug_rep.vc_results.iter().any(|r| {
                    matches!(r.outcome, VcOutcome::Refuted(_))
                        && classify_safety_vc(&r.vc) == Some(expected)
                }),
                None => true,
            };
            let buggy_refuted = bug_rep.overall_status == ProofStatus::Violated
                && !bug_rep.counterexamples.is_empty()
                && model_ok
                && cat_ok;

            let fix_rep = match antt_runner {
                Some(runner) => verify_cfg_function_with_antt(&fixed_cfg, &opts, runner)?,
                None => verify_cfg_function(&fixed_cfg, &opts)?,
            };

            let (receipt_sha, axioms_none, thm_count, dual_passed) =
                extract_antt_summary(fix_rep.antt_receipt.as_ref(), fix_rep.antt_project.as_ref())?;
            let fixed_verified = fix_rep.overall_status == ProofStatus::Proved
                && fix_rep.theorem_strength == Some(TheoremStrength::SemanticVcProved)
                && fix_rep.counterexamples.is_empty()
                && fix_rep.unsupported_constructs.is_empty()
                && dual_passed;

            let diag = if !buggy_refuted {
                Some(format!(
                    "buggy `{}` not refuted as expected (status={:?}, model_ok={model_ok}, cat_ok={cat_ok}, diag={:?})",
                    case.buggy_symbol, bug_rep.overall_status, bug_rep.diagnostic
                ))
            } else if !fixed_verified {
                Some(format!(
                    "fixed `{}` did not verify green (status={:?}, strength={:?}, dual_passed={dual_passed}, diag={:?})",
                    case.fixed_symbol, fix_rep.overall_status, fix_rep.theorem_strength, fix_rep.diagnostic
                ))
            } else {
                None
            };

            Ok(VcBenchmarkCaseOutcome {
                id: case.id.clone(),
                family: case.family.clone(),
                engine: case.engine,
                spec_provenance: case.spec_provenance.clone(),
                buggy_symbol: case.buggy_symbol.clone(),
                fixed_symbol: case.fixed_symbol.clone(),
                buggy_status: bug_rep.overall_status,
                buggy_refuted,
                buggy_model_verified: model_ok,
                buggy_counterexamples: bug_rep.counterexamples,
                buggy_lasso_present: false,
                fixed_status: fix_rep.overall_status,
                fixed_verified,
                fixed_theorem_strength: fix_rep.theorem_strength,
                fixed_progress_discharged_by_safety: None,
                fixed_antt_receipt_sha256: receipt_sha,
                fixed_antt_axioms_none_count: axioms_none,
                fixed_antt_theorem_count: thm_count,
                fixed_antt_dual_kernel_passed: dual_passed,
                diagnostic: diag,
            })
        }
        VcBenchmarkEngine::Vc7TaintResource => {
            let opts = TaintVcOptions {
                antt_project_name: proj_name,
                ..Default::default()
            };
            let bug_rep = verify_taint_vcs(&buggy_cfg, &opts)?;
            let bug_vc_results = bug_rep.to_vc_results();
            let model_ok = verify_any_refuted_vc_model(&bug_vc_results);
            let kind_ok = match case.expected_taint_kind {
                Some(expected) => bug_rep.refuted_kinds().contains(&expected),
                None => true,
            };
            let buggy_refuted = bug_rep.overall_status == ProofStatus::Violated
                && !bug_rep.counterexamples.is_empty()
                && model_ok
                && kind_ok;

            let fix_rep = match antt_runner {
                Some(runner) => verify_taint_vcs_with_antt(&fixed_cfg, &opts, runner)?,
                None => verify_taint_vcs(&fixed_cfg, &opts)?,
            };

            let (receipt_sha, axioms_none, thm_count, dual_passed) =
                extract_antt_summary(fix_rep.antt_receipt.as_ref(), fix_rep.antt_project.as_ref())?;
            let fixed_verified = fix_rep.overall_status == ProofStatus::Proved
                && fix_rep.theorem_strength == Some(TheoremStrength::SemanticVcProved)
                && fix_rep.counterexamples.is_empty()
                && fix_rep.unsupported_constructs.is_empty()
                && dual_passed;

            let diag = if !buggy_refuted {
                Some(format!(
                    "buggy `{}` not refuted by VC-7 (status={:?}, model_ok={model_ok}, kind_ok={kind_ok}, diag={:?})",
                    case.buggy_symbol, bug_rep.overall_status, bug_rep.diagnostic
                ))
            } else if !fixed_verified {
                Some(format!(
                    "fixed `{}` did not verify green under VC-7 (status={:?}, dual_passed={dual_passed}, diag={:?})",
                    case.fixed_symbol, fix_rep.overall_status, fix_rep.diagnostic
                ))
            } else {
                None
            };

            Ok(VcBenchmarkCaseOutcome {
                id: case.id.clone(),
                family: case.family.clone(),
                engine: case.engine,
                spec_provenance: case.spec_provenance.clone(),
                buggy_symbol: case.buggy_symbol.clone(),
                fixed_symbol: case.fixed_symbol.clone(),
                buggy_status: bug_rep.overall_status,
                buggy_refuted,
                buggy_model_verified: model_ok,
                buggy_counterexamples: bug_rep.counterexamples,
                buggy_lasso_present: false,
                fixed_status: fix_rep.overall_status,
                fixed_verified,
                fixed_theorem_strength: fix_rep.theorem_strength,
                fixed_progress_discharged_by_safety: None,
                fixed_antt_receipt_sha256: receipt_sha,
                fixed_antt_axioms_none_count: axioms_none,
                fixed_antt_theorem_count: thm_count,
                fixed_antt_dual_kernel_passed: dual_passed,
                diagnostic: diag,
            })
        }
        VcBenchmarkEngine::Vc8ConcurrencySafety => {
            let opts = ConcurrencyVcOptions {
                antt_project_name: proj_name,
                ..Default::default()
            };
            let bug_rep = verify_concurrency_safety(&buggy_cfg, &opts)?;
            let bug_vc_results: Vec<VcResult> =
                bug_rep.entries.iter().map(|e| e.result.clone()).collect();
            let model_ok = verify_any_refuted_vc_model(&bug_vc_results);
            let kind_ok = match case.expected_concurrency_kind {
                Some(expected) => bug_rep
                    .entries
                    .iter()
                    .any(|e| e.concurrency_kind == expected && e.result.outcome.is_refuted()),
                None => true,
            };
            let buggy_refuted = bug_rep.overall_status == ProofStatus::Violated
                && !bug_rep.counterexamples.is_empty()
                && model_ok
                && kind_ok;

            let fix_rep = match antt_runner {
                Some(runner) => verify_concurrency_safety_with_antt(&fixed_cfg, &opts, runner)?,
                None => verify_concurrency_safety(&fixed_cfg, &opts)?,
            };

            let (receipt_sha, axioms_none, thm_count, dual_passed) =
                extract_antt_summary(fix_rep.antt_receipt.as_ref(), fix_rep.antt_project.as_ref())?;
            let fixed_verified = fix_rep.overall_status == ProofStatus::Proved
                && fix_rep.theorem_strength == Some(TheoremStrength::SemanticVcProved)
                && fix_rep.counterexamples.is_empty()
                && fix_rep.unsupported_constructs.is_empty()
                && dual_passed;

            let diag = if !buggy_refuted {
                Some(format!(
                    "buggy `{}` not refuted by VC-8 safety (status={:?}, model_ok={model_ok}, kind_ok={kind_ok}, diag={:?})",
                    case.buggy_symbol, bug_rep.overall_status, bug_rep.diagnostic
                ))
            } else if !fixed_verified {
                Some(format!(
                    "fixed `{}` did not verify green under VC-8 safety (status={:?}, dual_passed={dual_passed}, diag={:?})",
                    case.fixed_symbol, fix_rep.overall_status, fix_rep.diagnostic
                ))
            } else {
                None
            };

            Ok(VcBenchmarkCaseOutcome {
                id: case.id.clone(),
                family: case.family.clone(),
                engine: case.engine,
                spec_provenance: case.spec_provenance.clone(),
                buggy_symbol: case.buggy_symbol.clone(),
                fixed_symbol: case.fixed_symbol.clone(),
                buggy_status: bug_rep.overall_status,
                buggy_refuted,
                buggy_model_verified: model_ok,
                buggy_counterexamples: bug_rep.counterexamples,
                buggy_lasso_present: false,
                fixed_status: fix_rep.overall_status,
                fixed_verified,
                fixed_theorem_strength: fix_rep.theorem_strength,
                fixed_progress_discharged_by_safety: None,
                fixed_antt_receipt_sha256: receipt_sha,
                fixed_antt_axioms_none_count: axioms_none,
                fixed_antt_theorem_count: thm_count,
                fixed_antt_dual_kernel_passed: dual_passed,
                diagnostic: diag,
            })
        }
        VcBenchmarkEngine::Vc8ConcurrencyLiveness => {
            let liveness_kind = case.liveness_kind.ok_or_else(|| {
                VerifyError::IntegrityViolation(format!(
                    "liveness benchmark case `{}` missing liveness_kind",
                    case.id
                ))
            })?;
            let opts = ConcurrencyVcOptions {
                antt_project_name: proj_name,
                ..Default::default()
            };
            let bug_rep = verify_concurrency_liveness(&buggy_cfg, liveness_kind, &opts)?;
            let model_ok = verify_any_refuted_vc_model(&bug_rep.transition_vc_results);
            let lasso_present = bug_rep
                .lasso_witness
                .as_ref()
                .is_some_and(|l| !l.cycle.is_empty());
            let buggy_refuted = bug_rep.status == ProofStatus::Violated
                && !bug_rep.progress.discharged_by_safety
                && !bug_rep.counterexamples.is_empty()
                && model_ok
                && lasso_present;

            let fix_rep = match antt_runner {
                Some(runner) => {
                    verify_concurrency_liveness_with_antt(&fixed_cfg, liveness_kind, &opts, runner)?
                }
                None => verify_concurrency_liveness(&fixed_cfg, liveness_kind, &opts)?,
            };

            let (receipt_sha, axioms_none, thm_count, dual_passed) =
                extract_antt_summary(fix_rep.antt_receipt.as_ref(), fix_rep.antt_project.as_ref())?;
            let omission_present = fix_rep
                .protocol_verification
                .as_ref()
                .is_some_and(|pv| !pv.omission_counterexamples.is_empty());
            let fixed_verified = fix_rep.status == ProofStatus::Conditional
                && !fix_rep.progress.discharged_by_safety
                && fix_rep.lasso_witness.is_none()
                && fix_rep.counterexamples.is_empty()
                && omission_present
                && dual_passed;

            let fixed_theorem_strength = fixed_verified.then_some(TheoremStrength::SemanticVcProved);

            let diag = if !buggy_refuted {
                Some(format!(
                    "buggy `{}` not refuted by VC-8 liveness (status={:?}, model_ok={model_ok}, lasso={lasso_present}, diag={:?})",
                    case.buggy_symbol, bug_rep.status, bug_rep.diagnostic
                ))
            } else if !fixed_verified {
                Some(format!(
                    "fixed `{}` did not verify fair liveness (status={:?}, discharged_by_safety={}, omission={omission_present}, dual_passed={dual_passed}, diag={:?})",
                    case.fixed_symbol,
                    fix_rep.status,
                    fix_rep.progress.discharged_by_safety,
                    fix_rep.diagnostic
                ))
            } else {
                None
            };

            Ok(VcBenchmarkCaseOutcome {
                id: case.id.clone(),
                family: case.family.clone(),
                engine: case.engine,
                spec_provenance: case.spec_provenance.clone(),
                buggy_symbol: case.buggy_symbol.clone(),
                fixed_symbol: case.fixed_symbol.clone(),
                buggy_status: bug_rep.status,
                buggy_refuted,
                buggy_model_verified: model_ok,
                buggy_counterexamples: bug_rep.counterexamples,
                buggy_lasso_present: lasso_present,
                fixed_status: fix_rep.status,
                fixed_verified,
                fixed_theorem_strength,
                fixed_progress_discharged_by_safety: Some(fix_rep.progress.discharged_by_safety),
                fixed_antt_receipt_sha256: receipt_sha,
                fixed_antt_axioms_none_count: axioms_none,
                fixed_antt_theorem_count: thm_count,
                fixed_antt_dual_kernel_passed: dual_passed,
                diagnostic: diag,
            })
        }
    }
}

fn extract_antt_summary(
    receipt: Option<&contracts_antt::AnTTReceipt>,
    project: Option<&contracts_antt::AnTTProjectInput>,
) -> Result<(Option<String>, usize, usize, bool), VerifyError> {
    let thm_count = project.map(|p| p.shown_theorems.len()).unwrap_or(0);
    let Some(r) = receipt else {
        return Ok((None, 0, thm_count, false));
    };
    r.verify_integrity()?;
    let dual_ok = r.verdict == DualKernelVerdict::Passed
        && !r.allow_axioms_used
        && !r.allow_holes_used
        && project.is_some_and(|p| {
            p.shown_theorems == r.dual_kernel.shown_theorems
                && p.files.iter().all(|(file, src)| {
                    r.input_digests.get(file)
                        == Some(&contracts_schema::sha256_bytes(src.as_bytes()))
                })
        })
        && thm_count > 0
        && r.dual_kernel.axioms_none_count == thm_count;
    Ok((
        Some(r.receipt_sha256.clone()),
        r.dual_kernel.axioms_none_count,
        thm_count,
        dual_ok,
    ))
}

impl VcBenchmarkSuite {
    /// Execute every paired `(buggy, fixed)` benchmark case from real C++20 source
    /// through `clang++`, the VC-4/VC-5/VC-7/VC-8 symbolic engines, and (when
    /// `antt_runner` is supplied) dual-kernel `antt` + `antt-core --kernel both`.
    pub fn run(
        &self,
        clang_bin: &Path,
        antt_runner: Option<&AnTTRunner>,
    ) -> Result<VcBenchmarkReport, VerifyError> {
        let mut outcomes = Vec::with_capacity(self.cases.len());
        for case in &self.cases {
            outcomes.push(run_single_case(case, clang_bin, antt_runner)?);
        }

        let total = outcomes.len();
        let buggy_refuted = outcomes.iter().filter(|o| o.buggy_refuted).count();
        let fixed_verified = outcomes.iter().filter(|o| o.fixed_verified).count();
        let dual_kernel_verified_cases = outcomes
            .iter()
            .filter(|o| o.fixed_antt_dual_kernel_passed)
            .count();
        let vc_bug_refutation_rate = if total == 0 {
            0.0
        } else {
            buggy_refuted as f64 / total as f64
        };
        let fixed_pass_rate = if total == 0 {
            0.0
        } else {
            fixed_verified as f64 / total as f64
        };
        let progress_discharged_by_safety = outcomes
            .iter()
            .any(|o| o.fixed_progress_discharged_by_safety == Some(true));

        let mut report = VcBenchmarkReport {
            schema_version: VC_BENCHMARK_SCHEMA_VERSION,
            kind: VC_BENCHMARK_KIND.to_string(),
            suite_name: self.name.clone(),
            total,
            buggy_refuted,
            fixed_verified,
            vc_bug_refutation_rate,
            fixed_pass_rate,
            dual_kernel_verified_cases,
            allow_axioms_used: false,
            allow_holes_used: false,
            progress_discharged_by_safety,
            cases: outcomes,
            fingerprint: String::new(),
        };
        report.fingerprint = canonical_json_sha256(&report)?;
        Ok(report)
    }

    /// Standard strictly generic systems-C++ paired `(buggy, fixed)` VC refutation
    /// benchmark suite covering all 11 systems-C++ bug families from Issue #635
    /// plus representative VC-7 taint/resource-bound and VC-8 concurrency safety
    /// & fair liveness cases (16 paired fixtures total).
    pub fn standard_systems_cpp_suite() -> Self {
        let i32_ty = SharedType::integer(32, true, Some("int32_t".into()));
        let u32_ty = SharedType::integer(32, false, Some("uint32_t".into()));

        // Helper for throwing allocator callees (`ensures result > 0`, `modifies nothing`, `is_noexcept: false`).
        let mk_throwing_alloc_callee = |sym: &str, param_name: &str| -> (String, CalleeContractSpec) {
            let env = ContractEnv::new()
                .with_var(param_name, i32_ty.clone())
                .with_return_type(i32_ty.clone());
            let mut contract = CfgContract::default();
            contract
                .ensures
                .push(parse_contract_expr("result > 0", ClausePhase::Ensures, &env).unwrap());
            contract.modifies.push(ModifiesTarget::Nothing);
            (
                sym.to_string(),
                CalleeContractSpec {
                    callee_id: Some(format!("clang:{sym}")),
                    contract,
                    is_noexcept: Some(false),
                },
            )
        };

        let cases = vec![
            // 1. Header `data_offset` unsigned underflow (VC-5 automatic)
            VcBenchmarkCase {
                id: "01-header-data-offset-underflow".into(),
                family: "header-data-offset-unsigned-underflow".into(),
                engine: VcBenchmarkEngine::Vc5ImplicitSafety,
                spec_provenance: "implicit-vc5".into(),
                buggy_symbol: "packet_header_payload_len_buggy".into(),
                fixed_symbol: "packet_header_payload_len_fixed".into(),
                cpp_source: r#"
#include <cstdint>

uint32_t packet_header_payload_len_buggy(uint32_t pkt_len, uint32_t data_offset) {
    return pkt_len - data_offset;
}

uint32_t packet_header_payload_len_fixed(uint32_t pkt_len, uint32_t data_offset) {
    if (data_offset > pkt_len) {
        return 0;
    }
    return pkt_len - data_offset;
}
"#
                .into(),
                contracts: VcBenchmarkContractClauses {
                    ensures: vec!["result <= pkt_len".into()],
                    ensures_fixed_only: true,
                    ..Default::default()
                },
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: Some(ImplicitSafetyCategory::UnsignedUnderflow),
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 2. Refcount `deleter::append` throw-corruption (VC-4 + VC-5 class invariant on throw)
            VcBenchmarkCase {
                id: "02-refcount-deleter-append-throw".into(),
                family: "refcount-deleter-throw-corruption".into(),
                engine: VcBenchmarkEngine::Vc5ImplicitSafety,
                spec_provenance: "bug-regression".into(),
                buggy_symbol: "RefcountedDeleter::append_buggy".into(),
                fixed_symbol: "RefcountedDeleter::append_fixed".into(),
                cpp_source: r#"
#include <cstdint>

int32_t alloc_chain_node(int32_t tag);

struct RefcountedDeleter {
    int32_t tail_id;
    int32_t ref_count;

    void append_buggy(int32_t tag) {
        this->tail_id = 0;
        this->ref_count = this->ref_count + 1;
        int32_t next = alloc_chain_node(tag);
        this->tail_id = next;
    }

    void append_fixed(int32_t tag) {
        int32_t next = alloc_chain_node(tag);
        this->tail_id = next;
        this->ref_count = this->ref_count + 1;
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses {
                    requires: vec!["self.ref_count >= 0 && self.ref_count < 1000000".into()],
                    ensures: vec!["self.ref_count == old(self.ref_count) + 1 && self.tail_id > 0".into()],
                    ensures_on_throw: vec![
                        "self.tail_id == old(self.tail_id) && self.ref_count == old(self.ref_count)"
                            .into(),
                    ],
                    invariants: vec!["self.tail_id != 0 || self.ref_count == 0".into()],
                    ..Default::default()
                },
                callee_contracts: vec![mk_throwing_alloc_callee("alloc_chain_node", "tag")],
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: Some(ImplicitSafetyCategory::ClassInvariantOnThrow),
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 3. Slab partial-registration throw (VC-4 + VC-5 class invariant on throw)
            VcBenchmarkCase {
                id: "03-slab-partial-registration-throw".into(),
                family: "slab-partial-registration-throw".into(),
                engine: VcBenchmarkEngine::Vc5ImplicitSafety,
                spec_provenance: "bug-regression".into(),
                buggy_symbol: "SlabAllocator::register_slab_buggy".into(),
                fixed_symbol: "SlabAllocator::register_slab_fixed".into(),
                cpp_source: r#"
#include <cstdint>

int32_t map_slab_page(int32_t order);

struct SlabAllocator {
    int32_t registered_slabs;
    int32_t active_pages;

    void register_slab_buggy(int32_t order) {
        this->registered_slabs = this->registered_slabs + 1;
        int32_t page_id = map_slab_page(order);
        if (page_id > 0) {
            this->active_pages = this->active_pages + 1;
        }
    }

    void register_slab_fixed(int32_t order) {
        int32_t page_id = map_slab_page(order);
        if (page_id > 0) {
            this->registered_slabs = this->registered_slabs + 1;
            this->active_pages = this->active_pages + 1;
        }
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses {
                    requires: vec![
                        "self.registered_slabs >= 0 && self.registered_slabs < 100000".into(),
                    ],
                    ensures: vec!["self.registered_slabs == self.active_pages".into()],
                    ensures_on_throw: vec![
                        "self.registered_slabs == old(self.registered_slabs) && self.active_pages == old(self.active_pages)"
                            .into(),
                    ],
                    invariants: vec!["self.registered_slabs == self.active_pages".into()],
                    ..Default::default()
                },
                callee_contracts: vec![mk_throwing_alloc_callee("map_slab_page", "order")],
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: Some(ImplicitSafetyCategory::ClassInvariantOnThrow),
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 4. `memcpy` stack/buffer overflow (VC-5 automatic)
            VcBenchmarkCase {
                id: "04-memcpy-stack-buffer-overflow".into(),
                family: "memcpy-stack-buffer-overflow".into(),
                engine: VcBenchmarkEngine::Vc5ImplicitSafety,
                spec_provenance: "implicit-vc5".into(),
                buggy_symbol: "stack_buffer_copy_buggy".into(),
                fixed_symbol: "stack_buffer_copy_fixed".into(),
                cpp_source: r#"
#include <cstddef>
#include <cstdint>
#include <cstring>

void stack_buffer_copy_buggy(const uint8_t* src, size_t len) {
    uint8_t dst[32];
    std::memcpy(dst, src, len);
}

void stack_buffer_copy_fixed(const uint8_t* src, size_t len) {
    uint8_t dst[32];
    if (len <= 32) {
        std::memcpy(dst, src, len);
    }
}
"#
                .into(),
                contracts: VcBenchmarkContractClauses::default(),
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: Some(ImplicitSafetyCategory::BufferBounds),
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 5. Short-string prefix/trim loss (VC-4 independent functional contract)
            VcBenchmarkCase {
                id: "05-short-string-prefix-trim-loss".into(),
                family: "short-string-prefix-trim-loss".into(),
                engine: VcBenchmarkEngine::Vc4ExplicitContract,
                spec_provenance: "bug-regression".into(),
                buggy_symbol: "ShortString::trim_prefix_buggy".into(),
                fixed_symbol: "ShortString::trim_prefix_fixed".into(),
                cpp_source: r#"
#include <cstdint>

struct ShortString {
    uint32_t len;
    uint32_t prefix_len;

    void trim_prefix_buggy(uint32_t drop) {
        if (drop > this->len) {
            this->len = 0;
            this->prefix_len = 0;
            return;
        }
        // BUG: drops `len` without adjusting `prefix_len`, violating `prefix_len <= len`!
        this->len = this->len - drop;
    }

    void trim_prefix_fixed(uint32_t drop) {
        if (drop > this->len) {
            this->len = 0;
            this->prefix_len = 0;
            return;
        }
        this->len = this->len - drop;
        if (drop >= this->prefix_len) {
            this->prefix_len = 0;
        } else {
            this->prefix_len = this->prefix_len - drop;
        }
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses {
                    requires: vec!["self.prefix_len <= self.len".into()],
                    ensures: vec![
                        "self.prefix_len <= self.len && (drop <= old(self.len) ==> self.len == old(self.len) - drop)"
                            .into(),
                    ],
                    extra_self_fields: vec![("prefix_len".into(), u32_ty.clone())],
                    ..Default::default()
                },
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: None,
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 6. Allocator multiply overflow & `align_up` wrap-around (VC-5 automatic)
            VcBenchmarkCase {
                id: "06-allocator-mul-and-align-up-overflow".into(),
                family: "allocator-multiply-and-align-up-overflow".into(),
                engine: VcBenchmarkEngine::Vc5ImplicitSafety,
                spec_provenance: "implicit-vc5".into(),
                buggy_symbol: "aligned_alloc_size_buggy".into(),
                fixed_symbol: "aligned_alloc_size_fixed".into(),
                cpp_source: r#"
#include <cstdint>

uint64_t aligned_alloc_size_buggy(uint64_t count, uint64_t elem_size, uint64_t align) {
    uint64_t total = count * elem_size;
    return (total + (align - 1)) & ~(align - 1);
}

uint64_t aligned_alloc_size_fixed(uint64_t count, uint64_t elem_size, uint64_t align) {
    if (align == 0 || align > 4096) {
        return 0;
    }
    if (elem_size != 0 && count > UINT64_MAX / elem_size) {
        return 0;
    }
    uint64_t total = count * elem_size;
    uint64_t mask = align - 1;
    if (total > UINT64_MAX - mask) {
        return 0;
    }
    return (total + mask) & ~mask;
}
"#
                .into(),
                contracts: VcBenchmarkContractClauses::default(),
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: Some(ImplicitSafetyCategory::AllocMulOverflow),
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 7. Preemption / `try_future` state contract (VC-4 independent spec)
            VcBenchmarkCase {
                id: "07-preemption-try-future-state-contract".into(),
                family: "preemption-try-future-state-contract".into(),
                engine: VcBenchmarkEngine::Vc4ExplicitContract,
                spec_provenance: "bug-regression".into(),
                buggy_symbol: "AsyncPreemptState::try_poll_buggy".into(),
                fixed_symbol: "AsyncPreemptState::try_poll_fixed".into(),
                cpp_source: r#"
#include <cstdint>

struct AsyncPreemptState {
    bool need_preempt;
    bool ready;

    // BUG: eagerly completes ready future even when reactor requested preemption!
    int32_t try_poll_buggy() const {
        if (this->ready) {
            return 1;
        }
        return 0;
    }

    // FIXED: honors preemption guard before eager completion.
    int32_t try_poll_fixed() const {
        if (this->need_preempt) {
            return 0;
        }
        if (this->ready) {
            return 1;
        }
        return 0;
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses {
                    ensures: vec![
                        "(self.need_preempt ==> result == 0) && (!self.need_preempt && self.ready ==> result == 1)"
                            .into(),
                    ],
                    extra_self_fields: vec![
                        ("need_preempt".into(), SharedType::bool_type()),
                        ("ready".into(), SharedType::bool_type()),
                    ],
                    ..Default::default()
                },
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: None,
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 8. Cancellable FIFO cancellation storage growth (VC-4 independent invariant)
            VcBenchmarkCase {
                id: "08-cancellable-fifo-storage-growth".into(),
                family: "cancellable-fifo-storage-growth".into(),
                engine: VcBenchmarkEngine::Vc4ExplicitContract,
                spec_provenance: "bug-regression".into(),
                buggy_symbol: "CancellableFifo::cancel_and_push_buggy".into(),
                fixed_symbol: "CancellableFifo::cancel_and_push_fixed".into(),
                cpp_source: r#"
#include <cstdint>

struct CancellableFifo {
    uint32_t live_count;
    uint32_t dead_slots;
    uint32_t storage_len;
    uint32_t max_storage;

    // BUG: leaves cancelled tombstones unreclaimed and grows storage_len past max_storage!
    int32_t cancel_and_push_buggy() {
        if (this->live_count >= this->max_storage) {
            return -1;
        }
        this->live_count = this->live_count + 1;
        this->storage_len = this->storage_len + 1;
        return 0;
    }

    // FIXED: reclaims cancelled tombstone slot before growing storage, respecting max_storage.
    int32_t cancel_and_push_fixed() {
        if (this->dead_slots > 0) {
            this->dead_slots = this->dead_slots - 1;
            this->live_count = this->live_count + 1;
            return 0;
        }
        if (this->storage_len >= this->max_storage) {
            return -1;
        }
        this->live_count = this->live_count + 1;
        this->storage_len = this->storage_len + 1;
        return 0;
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses {
                    requires: vec![
                        "self.max_storage <= 65536 && self.live_count + self.dead_slots == self.storage_len && self.storage_len <= self.max_storage"
                            .into(),
                    ],
                    ensures: vec![
                        "self.live_count + self.dead_slots == self.storage_len && self.storage_len <= self.max_storage"
                            .into(),
                    ],
                    extra_self_fields: vec![("dead_slots".into(), u32_ty)],
                    ..Default::default()
                },
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: None,
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 9. Async `[&]` / movable-`this` continuation UAF (VC-5 automatic)
            VcBenchmarkCase {
                id: "09-async-continuation-capture-uaf".into(),
                family: "async-continuation-capture-uaf".into(),
                engine: VcBenchmarkEngine::Vc5ImplicitSafety,
                spec_provenance: "implicit-vc5".into(),
                buggy_symbol: "AsyncContinuation::schedule_buggy".into(),
                fixed_symbol: "AsyncContinuation::schedule_fixed".into(),
                cpp_source: r#"
#include <cstdint>

template <typename F>
void schedule_async(F fn) noexcept;

struct KeepAliveGuard {
    int32_t token;
};

struct AsyncContinuation {
    int32_t state;

    void schedule_buggy() noexcept {
        schedule_async([this]() { return this->state; });
    }

    void schedule_fixed(KeepAliveGuard keep_alive) noexcept {
        schedule_async([this, keep_alive]() { return this->state + keep_alive.token; });
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses::default(),
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: Some(ImplicitSafetyCategory::AsyncCaptureEscape),
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 10. Control-frame (`PONG`) protocol response contract (VC-4 independent RFC spec)
            VcBenchmarkCase {
                id: "10-control-frame-pong-rfc-contract".into(),
                family: "control-frame-pong-protocol-contract".into(),
                engine: VcBenchmarkEngine::Vc4ExplicitContract,
                spec_provenance: "rfc".into(),
                buggy_symbol: "FrameControlReply::handle_control_buggy".into(),
                fixed_symbol: "FrameControlReply::handle_control_fixed".into(),
                cpp_source: r#"
#include <cstdint>

// RFC 6455 control frame opcodes: CLOSE = 8, PING = 9, PONG = 10.
struct FrameControlReply {
    int32_t reply_opcode;
    uint32_t reply_len;

    // BUG: echoes PING opcode (9) back instead of PONG (10)!
    // Completely memory-safe and arithmetic-safe; ONLY an independent RFC spec catches it.
    void handle_control_buggy(int32_t opcode, uint32_t req_len) {
        if (opcode == 9) {
            this->reply_opcode = opcode;
            this->reply_len = req_len;
        } else {
            this->reply_opcode = 8;
            this->reply_len = 0;
        }
    }

    // FIXED: replies with PONG (10) preserving exact payload length.
    void handle_control_fixed(int32_t opcode, uint32_t req_len) {
        if (opcode == 9) {
            this->reply_opcode = 10;
            this->reply_len = req_len;
        } else {
            this->reply_opcode = 8;
            this->reply_len = 0;
        }
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses {
                    requires: vec!["req_len <= 125".into()],
                    ensures: vec![
                        "(opcode == 9 ==> self.reply_opcode == 10 && self.reply_len == req_len) && (opcode != 9 ==> self.reply_opcode == 8 && self.reply_len == 0)"
                            .into(),
                    ],
                    ..Default::default()
                },
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: None,
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 11. SFINAE / overloaded `stop` / fail-closed enum dispatch (VC-5 automatic)
            VcBenchmarkCase {
                id: "11-overloaded-stop-fail-closed-dispatch".into(),
                family: "overloaded-stop-fail-closed-enum-dispatch".into(),
                engine: VcBenchmarkEngine::Vc5ImplicitSafety,
                spec_provenance: "implicit-vc5".into(),
                buggy_symbol: "overloaded_stop_dispatch_buggy".into(),
                fixed_symbol: "overloaded_stop_dispatch_fixed".into(),
                cpp_source: r#"
#include <cstdint>

enum class StopMode : int32_t {
    Graceful = 0,
    Immediate = 1,
    DrainAndAbort = 2,
};

// BUG: omits DrainAndAbort branch and has no default -> silently falls through!
int32_t overloaded_stop_dispatch_buggy(StopMode mode) {
    switch (mode) {
        case StopMode::Graceful:
            return 1;
        case StopMode::Immediate:
            return 2;
    }
    return 0;
}

// FIXED: handles every mode and fails closed in default.
int32_t overloaded_stop_dispatch_fixed(StopMode mode) {
    switch (mode) {
        case StopMode::Graceful:
            return 1;
        case StopMode::Immediate:
            return 2;
        case StopMode::DrainAndAbort:
            return 3;
        default:
            return -1;
    }
}
"#
                .into(),
                contracts: VcBenchmarkContractClauses {
                    ensures: vec!["result >= -1 && result <= 3".into()],
                    ensures_fixed_only: true,
                    ..Default::default()
                },
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: Some(ImplicitSafetyCategory::EnumExhaustive),
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
            // 12. Tainted gigabyte allocation (VC-7 `//@ untrusted`)
            VcBenchmarkCase {
                id: "12-tainted-gigabyte-allocation".into(),
                family: "tainted-unbounded-allocation".into(),
                engine: VcBenchmarkEngine::Vc7TaintResource,
                spec_provenance: "implicit-vc7".into(),
                buggy_symbol: "alloc_untrusted_frame_buggy".into(),
                fixed_symbol: "alloc_untrusted_frame_fixed".into(),
                cpp_source: r#"
#include <cstddef>
#include <cstdint>

extern "C" void* malloc(size_t size);

void* alloc_untrusted_frame_buggy(uint32_t wire_len) {
    uint32_t total = wire_len + 16u;
    return malloc(total);
}

void* alloc_untrusted_frame_fixed(uint32_t wire_len) {
    if (wire_len > 65520u) {
        return nullptr;
    }
    uint32_t total = wire_len + 16u;
    return malloc(total);
}
"#
                .into(),
                contracts: VcBenchmarkContractClauses::default(),
                callee_contracts: Vec::new(),
                taint_policy: Some(
                    TaintPolicy::new()
                        .with_untrusted(["wire_len"])
                        .with_max_alloc(65_536),
                ),
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: None,
                expected_taint_kind: Some(TaintVcKind::BoundedAllocation),
                expected_concurrency_kind: None,
            },
            // 13. Tainted OOB shard/table index (VC-7 `//@ untrusted`)
            VcBenchmarkCase {
                id: "13-tainted-oob-index".into(),
                family: "tainted-oob-table-index".into(),
                engine: VcBenchmarkEngine::Vc7TaintResource,
                spec_provenance: "implicit-vc7".into(),
                buggy_symbol: "read_untrusted_slot_buggy".into(),
                fixed_symbol: "read_untrusted_slot_fixed".into(),
                cpp_source: r#"
#include <cstdint>

int32_t read_untrusted_slot_buggy(const int32_t* slots, uint32_t num_slots, uint32_t wire_idx) {
    if (wire_idx > num_slots) {
        return -1;
    }
    return slots[wire_idx];
}

int32_t read_untrusted_slot_fixed(const int32_t* slots, uint32_t num_slots, uint32_t wire_idx) {
    if (wire_idx >= num_slots) {
        return -1;
    }
    return slots[wire_idx];
}
"#
                .into(),
                contracts: VcBenchmarkContractClauses::default(),
                callee_contracts: Vec::new(),
                taint_policy: Some(TaintPolicy::new().with_untrusted(["wire_idx"])),
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: None,
                expected_taint_kind: Some(TaintVcKind::BoundedTaintedIndex),
                expected_concurrency_kind: None,
            },
            // 14. Cross-shard non-atomic mutation (VC-8 `//@ domain self: cross_shard_atomic`)
            VcBenchmarkCase {
                id: "14-cross-shard-non-atomic-mutation".into(),
                family: "cross-shard-non-atomic-mutation".into(),
                engine: VcBenchmarkEngine::Vc8ConcurrencySafety,
                spec_provenance: "implicit-vc8".into(),
                buggy_symbol: "SharedCounter::mutate_buggy".into(),
                fixed_symbol: "SharedCounter::mutate_fixed".into(),
                cpp_source: r#"
#include <atomic>
#include <cstdint>

struct SharedCounter {
    int64_t plain_total;
    std::atomic<int64_t> atomic_total;

    void mutate_buggy(int64_t val) {
        this->plain_total = val;
    }

    void mutate_fixed(int64_t val) {
        this->atomic_total.store(val, std::memory_order_release);
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses::default(),
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::from([(
                    "self".to_string(),
                    ExecutionDomain::CrossShardAtomic,
                )]),
                liveness_kind: None,
                expected_safety_category: None,
                expected_taint_kind: None,
                expected_concurrency_kind: Some(ConcurrencyVcKind::CrossShardDataRace),
            },
            // 15. Premature teardown shared-ID reuse (VC-8 teardown barrier)
            VcBenchmarkCase {
                id: "15-premature-teardown-id-reuse".into(),
                family: "premature-teardown-id-reuse".into(),
                engine: VcBenchmarkEngine::Vc8ConcurrencySafety,
                spec_provenance: "implicit-vc8".into(),
                buggy_symbol: "SharedSlotPool::destroy_slot_buggy".into(),
                fixed_symbol: "SharedSlotPool::destroy_slot_fixed".into(),
                cpp_source: r#"
#include <cstdint>

void invoke_on_all_destroy(uint32_t id);

struct SharedSlotPool {
    void mark_destroying(uint32_t id);
    void release_id(uint32_t id);

    void destroy_slot_buggy(uint32_t id) {
        mark_destroying(id);
        release_id(id);
        invoke_on_all_destroy(id);
    }

    void destroy_slot_fixed(uint32_t id) {
        mark_destroying(id);
        invoke_on_all_destroy(id);
        release_id(id);
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses::default(),
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: None,
                expected_safety_category: None,
                expected_taint_kind: None,
                expected_concurrency_kind: Some(ConcurrencyVcKind::TeardownBarrier),
            },
            // 16. Cancellation liveness: abort-while-backpressured wakes waiters
            //     (VC-8 liveness, `progress.discharged_by_safety == false`, `Temporal.antt`)
            VcBenchmarkCase {
                id: "16-abort-backpressured-waiter-liveness".into(),
                family: "abort-backpressured-waiter-liveness".into(),
                engine: VcBenchmarkEngine::Vc8ConcurrencyLiveness,
                spec_provenance: "implicit-vc8".into(),
                buggy_symbol: "BackpressuredChannel::abort_buggy".into(),
                fixed_symbol: "BackpressuredChannel::abort_fixed".into(),
                cpp_source: r#"
#include <cstdint>

void wake_all_waiters();

struct BackpressuredChannel {
    bool aborted;
    bool has_blocked_waiter;
    bool waiter_woken;
    int32_t pending_items;
    int32_t capacity;

    void abort_buggy() {
        this->aborted = true;
        if (this->pending_items < this->capacity) {
            this->waiter_woken = true;
            this->has_blocked_waiter = false;
            wake_all_waiters();
        }
    }

    void abort_fixed() {
        this->aborted = true;
        if (this->has_blocked_waiter) {
            this->waiter_woken = true;
            this->has_blocked_waiter = false;
            wake_all_waiters();
        }
    }
};
"#
                .into(),
                contracts: VcBenchmarkContractClauses::default(),
                callee_contracts: Vec::new(),
                taint_policy: None,
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                liveness_kind: Some(ConcurrencyLivenessKind::AbortWakesWaiters),
                expected_safety_category: None,
                expected_taint_kind: None,
                expected_concurrency_kind: None,
            },
        ];

        Self {
            name: "systems-cpp-paired-vc-refutation".to_string(),
            cases,
        }
    }
}
