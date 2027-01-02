//! Weakest-precondition / path-sensitive symbolic Verification Condition (VC) engine,
//! pure-Rust decision procedure + verified concrete counterexample extractor, and
//! constructive dual-kernel AnTT discharge (Issue #633 / VC-4).

pub mod antt_discharge;
pub mod benchmark;
pub mod concurrency_vcs;
pub mod expr;
pub mod safety_vcs;
pub mod solver;
pub mod taint_vcs;
pub mod vcgen;

use contracts_antt::{AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_ir::CfgFunction;
use contracts_schema::{AnnotationStatus, ProgressRecord, ProofStatus, TheoremStrength};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

use crate::error::VerifyError;
use crate::model::{DomainFamily, TargetVerdict, VerificationDomain};

pub use antt_discharge::{
    build_batched_vc_antt_project, build_vc_antt_project, AnTTDischargeTier, VcAnTTProject,
};
pub use benchmark::{
    discover_clang_driver, verify_counterexample_against_vc, VcBenchmarkCase,
    VcBenchmarkCaseOutcome, VcBenchmarkContractClauses, VcBenchmarkEngine, VcBenchmarkReport,
    VcBenchmarkSuite, VC_BENCHMARK_KIND, VC_BENCHMARK_SCHEMA_VERSION,
};
pub use concurrency_vcs::{
    attach_sidecar_domains_to_cfg, classify_blocking_reactor_callee, concurrency_liveness_digest,
    generate_concurrency_safety_vcs, verify_concurrency_liveness,
    verify_concurrency_liveness_with_antt, verify_concurrency_safety,
    verify_concurrency_safety_with_antt, ConcurrencyLivenessKind, ConcurrencyLivenessReport,
    ConcurrencySafetyReport, ConcurrencyVcEntry, ConcurrencyVcGeneration, ConcurrencyVcKind,
    ConcurrencyVcOptions, POSIX_F_OFD_SETLKW, POSIX_F_SETFL, POSIX_F_SETLKW, POSIX_O_NONBLOCK,
};
pub use expr::{
    eval_binary_fits, eval_expr, eval_vc_under_model, expr_to_smt2, in_int_bounds, int_bounds,
    vc_to_smt2, wrap_bits, ArithOp, CmpOp, ConcreteModel, ConcreteValue, ModelEvalOutcome, VcExpr,
    VcType,
};
pub use safety_vcs::{classify_safety_vc, ImplicitSafetyCategory, ImplicitSafetyOptions};
pub use solver::{
    solve_vc, ConcreteCounterexample, ProofCertificate, ProofStrategy, SolverOptions, VcOutcome,
};
pub use taint_vcs::{
    attach_sidecar_taint_policy, generate_taint_vcs, verify_taint_vcs, verify_taint_vcs_with_antt,
    FdFlagBits, TaintFlowEdge, TaintVcGenerationResult, TaintVcKind, TaintVcObligation,
    TaintVcOptions, TaintVcReport, TaintVcResult,
};
pub use vcgen::{
    build_contract_env_from_cfg, generate_vcs, parse_sidecar_contract_for_cfg,
    UnsupportedVcDiagnostic, VcGenOptions, VcGenerationResult, VcKind, VerificationCondition,
};

/// Paired verification condition and decision-procedure outcome.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VcResult {
    pub vc: VerificationCondition,
    pub outcome: VcOutcome,
}

/// Combined options for end-to-end CFG verification (`VCGen` + `Solver` + `AnTT`).
#[derive(Debug, Clone)]
pub struct VcVerifyOptions {
    pub vcgen: VcGenOptions,
    pub solver: SolverOptions,
    /// Project name used when generating the constructive AnTT discharge module.
    pub antt_project_name: String,
}

impl Default for VcVerifyOptions {
    fn default() -> Self {
        Self {
            vcgen: VcGenOptions::default(),
            solver: SolverOptions::default(),
            antt_project_name: "vc_proof".to_string(),
        }
    }
}

/// Complete verification report for one [`CfgFunction`].
#[derive(Debug, Clone)]
pub struct FunctionVcReport {
    pub function_id: String,
    pub symbol: String,
    pub source_file: String,
    pub cfg_fingerprint: String,
    pub overall_status: ProofStatus,
    pub vc_results: Vec<VcResult>,
    pub counterexamples: Vec<ConcreteCounterexample>,
    pub unsupported_constructs: Vec<UnsupportedVcDiagnostic>,
    pub unknown_reasons: Vec<String>,
    pub theorem_strength: Option<TheoremStrength>,
    pub antt_project: Option<AnTTProjectInput>,
    pub antt_theorem_tiers: BTreeMap<String, AnTTDischargeTier>,
    pub antt_receipt: Option<AnTTReceipt>,
    pub diagnostic: Option<String>,
}

pub(crate) fn receipt_matches_vcs(
    project: Option<&AnTTProjectInput>,
    fingerprint: &str,
    results: &[VcResult],
    receipt: &AnTTReceipt,
) -> bool {
    let Some(project) = project else { return false };
    let Ok(expected) = antt_discharge::emit_project(
        &project.project_name,
        None,
        &[(fingerprint.to_owned(), results)],
    ) else {
        return false;
    };
    !results.is_empty()
        && results.iter().all(|result| result.outcome.is_proved())
        && project == &expected.project
        && receipt.verify_integrity().is_ok()
        && receipt.verdict == DualKernelVerdict::Passed
        && !receipt.allow_axioms_used
        && !receipt.allow_holes_used
        && receipt.project_name == project.project_name
        && receipt.dual_kernel.shown_theorems == project.shown_theorems
        && receipt.dual_kernel.axioms_none_count == results.len()
        && receipt.input_digests.len() == project.files.len() + 1
        && receipt.input_digests.contains_key("antt-project.json")
        && project.files.iter().all(|(file, src)| {
            receipt.input_digests.get(file) == Some(&contracts_schema::sha256_bytes(src.as_bytes()))
        })
}

impl FunctionVcReport {
    /// Returns `true` iff every generated VC was soundly proved with zero unsupported
    /// constructs, zero counterexamples, and zero unknown outcomes.
    pub fn all_vcs_proved(&self) -> bool {
        !self.vc_results.is_empty()
            && self.unsupported_constructs.is_empty()
            && self.counterexamples.is_empty()
            && self.unknown_reasons.is_empty()
            && self.vc_results.iter().all(|r| r.outcome.is_proved())
    }

    /// Convert this verification report into a validated [`TargetVerdict`] suitable
    /// for inclusion in a cryptographically sealed [`crate::VerificationReceipt`].
    pub fn to_target_verdict(&self) -> TargetVerdict {
        let theorem_names = self
            .antt_project
            .as_ref()
            .map(|p| p.shown_theorems.clone())
            .unwrap_or_default();

        // Fail-closed: `ProofStatus::Proved` requires a verified dual-kernel AnTT receipt!
        let (proof_status, theorem_strength) = match (self.overall_status, &self.antt_receipt) {
            (ProofStatus::Proved, Some(r))
                if self.all_vcs_proved()
                    && receipt_matches_vcs(
                        self.antt_project.as_ref(),
                        &self.cfg_fingerprint,
                        &self.vc_results,
                        r,
                    ) =>
            {
                (ProofStatus::Proved, Some(TheoremStrength::SemanticVcProved))
            }
            (ProofStatus::Proved, _) => (ProofStatus::Unproved, None),
            (other, _) => (other, None),
        };

        TargetVerdict {
            unwind_path: None,
            target_id: self.function_id.clone(),
            qualified_name: self.symbol.clone(),
            source_file: self.source_file.clone(),
            domain: VerificationDomain::Structured,
            family: DomainFamily::Verification,
            annotation_status: AnnotationStatus::Ready,
            proof_status,
            theorem_names,
            active_boundaries: Vec::new(),
            progress: ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: Vec::new(),
            },
            async_progress: None,
            conjunct_receipts: Vec::new(),
            antt_receipt: self
                .antt_receipt
                .clone()
                .filter(|_| proof_status == ProofStatus::Proved),
            theorem_strength,
            unlowered_clause_count: 0,
            counterexamples: self.counterexamples.clone(),
            diagnostic: self.diagnostic.clone(),
        }
    }
}

/// Generate and solve all verification conditions for `cfg` using the pure-Rust
/// decision procedure and concrete counterexample verifier (without invoking AnTT).
///
/// Builds the constructive `AnTTProjectInput` when all VCs are proved, ready for
/// dual-kernel verification via [`verify_cfg_function_with_antt`].
pub fn verify_cfg_function(
    cfg: &CfgFunction,
    options: &VcVerifyOptions,
) -> Result<FunctionVcReport, VerifyError> {
    let gen = generate_vcs(cfg, &options.vcgen)?;
    let source_file = cfg.source.begin.file.clone();

    if gen.has_unsupported() {
        let diag = gen
            .unsupported
            .iter()
            .map(|u| format!("{} in {}: {}", u.construct, u.block, u.reason))
            .collect::<Vec<_>>()
            .join("; ");
        let vc_results = gen
            .unsupported
            .iter()
            .enumerate()
            .map(|(i, u)| VcResult {
                vc: VerificationCondition {
                    id: format!("vc_unsupported_{i}"),
                    kind: VcKind::Assertion,
                    description: format!("unsupported construct `{}` in {}", u.construct, u.block),
                    clause_text: u.reason.clone(),
                    source_span: u.span.clone(),
                    cfg_path: vec![u.block],
                    free_vars: BTreeMap::new(),
                    premises: Vec::new(),
                    goal: VcExpr::BoolLit(false),
                    observed_exprs: BTreeMap::new(),
                },
                outcome: VcOutcome::Unsupported {
                    construct: u.construct.clone(),
                    reason: u.reason.clone(),
                    block: u.block,
                    span: u.span.clone(),
                },
            })
            .collect();
        return Ok(FunctionVcReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            overall_status: ProofStatus::Unsupported,
            vc_results,
            counterexamples: Vec::new(),
            unsupported_constructs: gen.unsupported,
            unknown_reasons: Vec::new(),
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(format!("fail-closed unsupported IR construct(s): {diag}")),
        });
    }

    if gen.vcs.is_empty() {
        return Ok(FunctionVcReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            overall_status: ProofStatus::Unproved,
            vc_results: Vec::new(),
            counterexamples: Vec::new(),
            unsupported_constructs: Vec::new(),
            unknown_reasons: vec![
                "function produced zero verification conditions (empty contract)".to_string(),
            ],
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(
                "function produced zero verification conditions (add ensures/assert/requires)"
                    .to_string(),
            ),
        });
    }

    let mut vc_results = Vec::with_capacity(gen.vcs.len());
    let mut counterexamples = Vec::new();
    let mut unknown_reasons = Vec::new();

    for vc in gen.vcs {
        let outcome = solve_vc(&vc, &options.solver);
        match &outcome {
            VcOutcome::Refuted(cex) => counterexamples.push(cex.clone()),
            VcOutcome::Unknown { reason } => {
                unknown_reasons.push(format!("{}: {reason}", vc.id));
            }
            VcOutcome::Unsupported { reason, .. } => unknown_reasons.push(reason.clone()),
            VcOutcome::Proved(_) => {}
        }
        vc_results.push(VcResult { vc, outcome });
    }

    if !counterexamples.is_empty() {
        let diag = counterexamples
            .iter()
            .map(|c| c.explanation.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        return Ok(FunctionVcReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            overall_status: ProofStatus::Violated,
            vc_results,
            counterexamples,
            unsupported_constructs: Vec::new(),
            unknown_reasons,
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(diag),
        });
    }

    let antt = build_vc_antt_project(&options.antt_project_name, cfg, &vc_results);
    if let Err(VerifyError::Unsupported { reason, .. }) = &antt {
        unknown_reasons.push(reason.clone());
    }
    if !unknown_reasons.is_empty() {
        let diag = unknown_reasons.join("; ");
        return Ok(FunctionVcReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            overall_status: ProofStatus::Unproved,
            vc_results,
            counterexamples: Vec::new(),
            unsupported_constructs: Vec::new(),
            unknown_reasons,
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(format!("fail-closed unproved VC(s): {diag}")),
        });
    }

    // All VCs soundly proved! Construct genuine AnTT proof project.
    let antt = antt?;
    Ok(FunctionVcReport {
        function_id: gen.function_id,
        symbol: gen.symbol,
        source_file,
        cfg_fingerprint: gen.cfg_fingerprint,
        overall_status: ProofStatus::Proved,
        vc_results,
        counterexamples: Vec::new(),
        unsupported_constructs: Vec::new(),
        unknown_reasons: Vec::new(),
        theorem_strength: None,
        antt_project: Some(antt.project),
        antt_theorem_tiers: antt.theorem_tiers,
        antt_receipt: None,
        diagnostic: None,
    })
}

/// End-to-end semantic VC verification WITH real dual-kernel AnTT discharge (`0/0` axioms/holes).
///
/// Only sets `overall_status = ProofStatus::Proved` and
/// `theorem_strength = Some(TheoremStrength::SemanticVcProved)` when:
/// 1. Every generated VC is soundly proved with zero unsupported constructs and zero counterexamples,
/// 2. Dual-kernel `antt` + `antt-core --kernel both` checks EVERY emitted VC theorem with
///    `verdict == Passed`, `!allow_axioms_used`, `!allow_holes_used`, and
///    `axioms_none_count == shown_theorems.len()`.
pub fn verify_cfg_function_with_antt(
    cfg: &CfgFunction,
    options: &VcVerifyOptions,
    runner: &AnTTRunner,
) -> Result<FunctionVcReport, VerifyError> {
    let mut report = verify_cfg_function(cfg, options)?;
    if report.overall_status != ProofStatus::Proved {
        return Ok(report);
    }

    let Some(ref project) = report.antt_project else {
        report.overall_status = ProofStatus::ToolError;
        report.theorem_strength = None;
        report.diagnostic = Some("missing constructive AnTT project for proved VCs".to_string());
        return Ok(report);
    };

    let receipt = runner.verify_project(project)?;
    receipt.verify_integrity()?;

    if !report.all_vcs_proved()
        || !receipt_matches_vcs(
            Some(project),
            &report.cfg_fingerprint,
            &report.vc_results,
            &receipt,
        )
    {
        report.overall_status = ProofStatus::ToolError;
        report.theorem_strength = None;
        report.diagnostic = Some(format!(
            "dual-kernel AnTT discharge failed fail-closed check (verdict={:?}, axioms_none={}/{}, allow_axioms={}, allow_holes={})",
            receipt.verdict,
            receipt.dual_kernel.axioms_none_count,
            project.shown_theorems.len(),
            receipt.allow_axioms_used,
            receipt.allow_holes_used
        ));
        report.antt_receipt = Some(receipt);
        return Ok(report);
    }

    report.antt_receipt = Some(receipt);
    report.theorem_strength = Some(TheoremStrength::SemanticVcProved);
    Ok(report)
}
