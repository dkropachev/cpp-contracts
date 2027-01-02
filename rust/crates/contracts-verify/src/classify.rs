//! Fail-closed boundary-aware `ProofStatus` classifier, `#219` boundary cap,
//! annotation/proof separation, and safety/progress separation validator.

use contracts_antt::DualKernelVerdict;
use contracts_boundaries::{BoundaryMatcher, BoundaryRegistry};
use contracts_schema::{AnnotationStatus, ProgressRecord, ProofStatus};
use std::collections::BTreeSet;
use std::path::Path;

use crate::error::VerifyError;
use crate::model::{
    ActiveBoundary, AsyncProgressReport, AsyncProgressSpec, DomainFamily, PremiseCategory,
    TargetVerdict, VerificationTarget,
};

/// Classify raw proof outcome under active `#219` external/opaque boundaries.
///
/// Invariant: ANY active `#219` boundary caps `ProofStatus::Proved` to
/// `ProofStatus::Conditional`. Failures (`Violated`, `Unproved`, `Unsupported`,
/// `ToolError`) are NEVER upgraded.
pub fn classify_with_boundaries(
    raw_outcome: ProofStatus,
    active_boundaries: &[ActiveBoundary],
) -> ProofStatus {
    match raw_outcome {
        ProofStatus::Proved if !active_boundaries.is_empty() => ProofStatus::Conditional,
        other => other,
    }
}

/// Merge any matching entries from a `#219` `BoundaryRegistry` into a target's
/// active boundary list without duplicates.
pub fn attach_registry_boundaries(
    target: &VerificationTarget,
    registry: &BoundaryRegistry,
    repo_root: &Path,
) -> Vec<ActiveBoundary> {
    attach_target_boundaries(target, &BoundaryMatcher::new(registry), repo_root)
}

pub(crate) fn attach_target_boundaries(
    target: &VerificationTarget,
    matcher: &BoundaryMatcher<'_>,
    repo_root: &Path,
) -> Vec<ActiveBoundary> {
    match_active_boundaries(
        matcher,
        repo_root,
        &[target.qualified_name.clone(), target.id.clone()],
        std::slice::from_ref(&target.source_file),
        &target.active_boundaries,
    )
}

pub(crate) fn match_active_boundaries(
    matcher: &BoundaryMatcher<'_>,
    repo_root: &Path,
    names: &[String],
    sources: &[String],
    existing: &[ActiveBoundary],
) -> Vec<ActiveBoundary> {
    let mut active = existing.to_vec();
    let mut seen: BTreeSet<&str> = existing.iter().map(|b| b.boundary_id.as_str()).collect();
    for entry in matcher.match_target(names, sources, None, repo_root) {
        if seen.insert(entry.id.as_str()) {
            let assumption_text = entry
                .required_assumptions
                .iter()
                .map(|a| a.description.as_str())
                .collect::<Vec<_>>()
                .join("; ");
            active.push(ActiveBoundary {
                boundary_id: entry.id.clone(),
                category: entry.category.clone(),
                reason: entry.rationale.clone(),
                assumption_text: if assumption_text.is_empty() {
                    entry.strongest_achievable_guarantee.clone()
                } else {
                    assumption_text
                },
            });
        }
    }
    active
}

/// Build a validated `ProgressRecord` for a non-async or async target.
///
/// Statically and dynamically enforces `discharged_by_safety == false`.
pub fn build_progress_record(
    outcome: ProofStatus,
    premises: Vec<String>,
) -> Result<ProgressRecord, VerifyError> {
    let record = ProgressRecord {
        outcome,
        discharged_by_safety: false,
        premises,
    };
    record.validate()?;
    Ok(record)
}

/// Build an explicit `AsyncProgressReport` strictly separated from safety.
///
/// - Safety NEVER discharges progress (`discharged_by_safety = false`,
///   `inferred_from_safety = false`, `safety_upgraded_by_progress_assumptions = false`).
/// - Even when safety is `Proved` or `Conditional`, progress remains `Unproved`
///   unless `checked_progress_proof` is `true` AND all 4 scheduling premise
///   categories are covered.
pub fn build_async_progress_report(
    safety_status: ProofStatus,
    spec: &AsyncProgressSpec,
    checked_progress_proof: bool,
) -> Result<AsyncProgressReport, VerifyError> {
    let mut covered_set = BTreeSet::new();
    let mut seen_statements = BTreeSet::new();
    for premise in &spec.premises {
        let trimmed = premise.statement.trim();
        if trimmed.is_empty() {
            return Err(VerifyError::ProgressSeparation(
                "scheduling premise statement must be non-empty".to_string(),
            ));
        }
        if premise.scope.trim().is_empty() {
            return Err(VerifyError::ProgressSeparation(
                "scheduling premise scope must be non-empty".to_string(),
            ));
        }
        let key = (premise.category, trimmed.to_string(), premise.scope.trim().to_string());
        if !seen_statements.insert(key) {
            return Err(VerifyError::ProgressSeparation(format!(
                "duplicate scheduling premise `{trimmed}`"
            )));
        }
        covered_set.insert(premise.category);
    }

    let covered_categories: Vec<PremiseCategory> = covered_set.iter().copied().collect();
    let missing_categories: Vec<PremiseCategory> = PremiseCategory::ALL
        .iter()
        .copied()
        .filter(|cat| !covered_set.contains(cat))
        .collect();

    let status = if checked_progress_proof {
        if !matches!(safety_status, ProofStatus::Proved | ProofStatus::Conditional) {
            return Err(VerifyError::ProgressSeparation(format!(
                "cannot check progress when safety status is `{safety_status}`"
            )));
        }
        if !missing_categories.is_empty() {
            return Err(VerifyError::ProgressSeparation(format!(
                "checked conditional progress requires all 4 scheduling premise categories; missing: {:?}",
                missing_categories
            )));
        }
        // Conditional progress ALWAYS carries explicit scheduling premises -> max `Conditional`.
        ProofStatus::Conditional
    } else {
        match safety_status {
            ProofStatus::Unsupported => ProofStatus::Unsupported,
            ProofStatus::ToolError => ProofStatus::ToolError,
            ProofStatus::Violated => ProofStatus::Violated,
            _ => ProofStatus::Unproved,
        }
    };

    Ok(AsyncProgressReport {
        status,
        obligation: spec.obligation,
        premises: spec.premises.clone(),
        covered_categories,
        missing_categories,
        checked: checked_progress_proof,
        discharged_by_safety: false,
        inferred_from_safety: false,
        safety_upgraded_by_progress_assumptions: false,
    })
}

/// Validate a `VerificationTarget` pre-flight before running any prover.
pub fn validate_target_preflight(target: &VerificationTarget) -> Result<(), VerifyError> {
    if target.id.trim().is_empty() {
        return Err(VerifyError::IntegrityViolation(
            "target id must not be empty".to_string(),
        ));
    }
    for dep in &target.internal_dependencies {
        if dep.used_as_axiom {
            return Err(VerifyError::InternalAxiomForbidden {
                dependency: dep.target_id.clone(),
            });
        }
    }
    Ok(())
}

/// Fail-closed validation of an `AsyncProgressReport` (invoked both during wire
/// deserialization and `validate_target_verdict`).
pub fn validate_async_progress_report(ap: &AsyncProgressReport) -> Result<(), VerifyError> {
    if ap.discharged_by_safety || ap.inferred_from_safety {
        return Err(VerifyError::SafetyCannotDischargeProgress);
    }
    if ap.safety_upgraded_by_progress_assumptions {
        return Err(VerifyError::ProgressSeparation(
            "progress assumptions cannot upgrade safety status".to_string(),
        ));
    }
    if ap.status == ProofStatus::Proved {
        return Err(VerifyError::ProgressSeparation(
            "async progress cannot be unconditionally `proved` (max `conditional` with explicit scheduling premises)"
                .to_string(),
        ));
    }

    let mut covered_set = BTreeSet::new();
    let mut seen_premises = BTreeSet::new();
    for p in &ap.premises {
        let stmt = p.statement.trim();
        let scope = p.scope.trim();
        if stmt.is_empty() {
            return Err(VerifyError::ProgressSeparation(
                "async progress premise statement must not be empty".to_string(),
            ));
        }
        if scope.is_empty() {
            return Err(VerifyError::ProgressSeparation(
                "async progress premise scope must not be empty".to_string(),
            ));
        }
        if !seen_premises.insert((p.category, stmt.to_string(), scope.to_string())) {
            return Err(VerifyError::ProgressSeparation(format!(
                "duplicate async progress premise `{stmt}`"
            )));
        }
        covered_set.insert(p.category);
    }

    let expected_covered: Vec<PremiseCategory> = covered_set.iter().copied().collect();
    let expected_missing: Vec<PremiseCategory> = PremiseCategory::ALL
        .iter()
        .copied()
        .filter(|cat| !covered_set.contains(cat))
        .collect();
    if ap.covered_categories != expected_covered {
        return Err(VerifyError::ProgressSeparation(format!(
            "async progress covered_categories {:?} does not match premises {:?}",
            ap.covered_categories, expected_covered
        )));
    }
    if ap.missing_categories != expected_missing {
        return Err(VerifyError::ProgressSeparation(format!(
            "async progress missing_categories {:?} does not match premises {:?}",
            ap.missing_categories, expected_missing
        )));
    }
    if ap.status == ProofStatus::Conditional && !ap.checked {
        return Err(VerifyError::ProgressSeparation(
            "progress cannot be conditional without dedicated checked progress proof".to_string(),
        ));
    }
    if ap.checked && !expected_missing.is_empty() {
        return Err(VerifyError::ProgressSeparation(
            "checked progress cannot have missing scheduling premise categories".to_string(),
        ));
    }
    Ok(())
}

/// Fail-closed post-validation of a `TargetVerdict` enforcing EVERY non-negotiable
/// verification integrity rule:
/// 1. `progress.discharged_by_safety == false`; async/asynchronous targets NEVER have
///    unconditional `progress.outcome == ProofStatus::Proved` (max `conditional` with explicit
///    premises), and Tier 0 synchronous `proved` termination requires zero premises and a
///    passing dual-kernel receipt
/// 2. `annotation_status == Pending` NEVER yields `Proved` or `Conditional`
/// 3. Active `#219` boundaries NEVER yield unconditional `Proved`
/// 4. If `async_progress` is present: full `validate_async_progress_report`,
///    `verdict.progress.outcome == ap.status`, and zero premise leakage into safety boundaries
/// 5. Whenever `proof_status` is `Proved` or `Conditional`, `antt_receipt` MUST be `Some(r)`
///    with `r.verdict == DualKernelVerdict::Passed` and valid cryptographic integrity
pub fn validate_target_verdict(verdict: &TargetVerdict) -> Result<(), VerifyError> {
    validate_verdict_structure(verdict)?;
    for receipt in verdict
        .antt_receipt
        .iter()
        .chain(&verdict.conjunct_receipts)
    {
        receipt.verify_integrity()?;
    }
    Ok(())
}

/// The engine may call this directly only when moving a checked receipt unchanged
/// into a new verdict. Use `validate_target_verdict` for all incoming verdicts.
pub(crate) fn validate_verdict_structure(verdict: &TargetVerdict) -> Result<(), VerifyError> {
    if let Some(trace) = &verdict.unwind_path {
        let mut seen = std::collections::BTreeSet::new();
        if verdict.proof_status != ProofStatus::Violated
            || trace.path.len() < 2
            || trace.path[0].target_id != verdict.target_id
            || trace.path[0].name != verdict.qualified_name
            || trace.path[0].source_file != verdict.source_file
            || trace.path.iter().any(|hop| {
                let Some((krate, _)) = hop.name.split_once("::") else {
                    return true;
                };
                let expected =
                    contracts_frontend_rust::rust_definition_id(krate, &hop.definition, &hop.name);
                expected.as_ref().ok() != Some(&hop.target_id)
                    || hop.provider.is_empty()
                    || hop.source_file.is_empty()
                    || hop.line == 0
                    || !seen.insert((&hop.provider, &hop.definition))
            })
        {
            return Err(VerifyError::IntegrityViolation(format!(
                "invalid unwind path for target `{}`",
                verdict.target_id
            )));
        }
    }

    // 1. Safety NEVER discharges progress; async progress is NEVER unconditionally `proved`,
    //    and Tier 0 synchronous `proved` termination must carry zero premises.
    if verdict.progress.discharged_by_safety {
        return Err(VerifyError::SafetyCannotDischargeProgress);
    }
    if verdict.progress.outcome == ProofStatus::Proved {
        if verdict.family == DomainFamily::Asynchronous || verdict.async_progress.is_some() {
            return Err(VerifyError::ProgressSeparation(
                "async progress.outcome cannot be unconditionally `proved` (max `conditional` with explicit premises)"
                    .to_string(),
            ));
        }
        if !verdict.progress.premises.is_empty() {
            return Err(VerifyError::ProgressSeparation(
                "unconditional `proved` progress cannot carry premises (must be `conditional`)"
                    .to_string(),
            ));
        }
    }
    verdict.progress.validate()?;

    // 2. Annotation readiness NEVER conflates with proof outcomes.
    if verdict.annotation_status == AnnotationStatus::Pending && verdict.proof_status.is_discharged()
    {
        return Err(VerifyError::PendingAnnotationPromotion {
            target: verdict.target_id.clone(),
            status: verdict.proof_status.to_string(),
        });
    }

    // 2b. Fail-closed clause lowering: a target with ANY unlowered contract clause
    //     MUST NOT claim a discharged verdict (`proved` / `conditional`).
    if verdict.unlowered_clause_count > 0 && verdict.proof_status.is_discharged() {
        return Err(VerifyError::IntegrityViolation(format!(
            "target `{}` has {} unlowered contract clause(s) and cannot claim `{}` verdict",
            verdict.target_id, verdict.unlowered_clause_count, verdict.proof_status
        )));
    }

    // 3. #219 boundary promotion forbidden; assumed-boundary requires active #219 boundary.
    if verdict.proof_status == ProofStatus::Proved && !verdict.active_boundaries.is_empty() {
        return Err(VerifyError::BoundaryPromotionForbidden {
            target: verdict.target_id.clone(),
            count: verdict.active_boundaries.len(),
        });
    }
    if verdict.proof_status == ProofStatus::AssumedBoundary && verdict.active_boundaries.is_empty()
    {
        return Err(VerifyError::IntegrityViolation(format!(
            "target `{}` cannot claim `assumed-boundary` without an active #219 boundary",
            verdict.target_id
        )));
    }

    // 4. Async progress separation & cross-field consistency.
    if let Some(ref ap) = verdict.async_progress {
        validate_async_progress_report(ap)?;
        if verdict.progress.outcome != ap.status {
            return Err(VerifyError::ProgressSeparation(format!(
                "progress.outcome `{}` disagrees with async_progress.status `{}`",
                verdict.progress.outcome, ap.status
            )));
        }
        // Reject premise leakage into safety boundary assumptions.
        let boundary_texts: BTreeSet<&str> = verdict
            .active_boundaries
            .iter()
            .map(|b| b.assumption_text.trim())
            .collect();
        for p in &ap.premises {
            if boundary_texts.contains(p.statement.trim()) {
                return Err(VerifyError::ProgressSeparation(format!(
                    "progress premise `{}` leaked into safety boundary assumptions",
                    p.statement
                )));
            }
        }
    }

    // 5. A failed conjunction retains no positive evidence. Its successful
    // counterpart requires passing receipts for every additional check.
    for check in &verdict.conjunct_receipts {
        if !matches!(
            verdict.proof_status,
            ProofStatus::Proved | ProofStatus::Conditional
        ) || check.verdict != DualKernelVerdict::Passed
            || !check.dual_kernel.terminal_passed
            || check.allow_holes_used
            || check.allow_axioms_used
        {
            return Err(VerifyError::IntegrityViolation(format!(
                "invalid conjunct receipt for {}",
                verdict.target_id
            )));
        }
    }
    if verdict.proof_status.is_discharged() {
        let receipt = verdict.antt_receipt.as_ref().ok_or_else(|| {
            VerifyError::IntegrityViolation(format!(
                "target `{}` with proof_status `{}` requires a verified AnTTReceipt",
                verdict.target_id, verdict.proof_status
            ))
        })?;
        if receipt.verdict != DualKernelVerdict::Passed {
            return Err(VerifyError::IntegrityViolation(format!(
                "target `{}` with proof_status `{}` cannot carry non-passing AnTTReceipt verdict `{:?}`",
                verdict.target_id, verdict.proof_status, receipt.verdict
            )));
        }
    }

    Ok(())
}

/// Aggregate an overall `ProofStatus` across a set of target verdicts (fail-closed precedence).
pub fn aggregate_proof_status(verdicts: &[TargetVerdict]) -> ProofStatus {
    if verdicts.is_empty() {
        return ProofStatus::Unproved;
    }
    for worst in [
        ProofStatus::ToolError,
        ProofStatus::Violated,
        ProofStatus::Unsupported,
        ProofStatus::Unproved,
    ] {
        if verdicts.iter().any(|v| v.proof_status == worst) {
            return worst;
        }
    }
    if verdicts.iter().any(|v| {
        matches!(
            v.proof_status,
            ProofStatus::Conditional | ProofStatus::AssumedBoundary
        )
    }) {
        return ProofStatus::Conditional;
    }
    ProofStatus::Proved
}
