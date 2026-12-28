//! Fail-closed boundary-aware `ProofStatus` classifier, `#219` boundary cap,
//! annotation/proof separation, and safety/progress separation validator.

use contracts_boundaries::{match_target_boundaries, BoundaryRegistry};
use contracts_schema::{AnnotationStatus, ProgressRecord, ProofStatus};
use std::collections::BTreeSet;
use std::path::Path;

use crate::error::VerifyError;
use crate::model::{
    ActiveBoundary, AsyncProgressReport, AsyncProgressSpec, PremiseCategory, TargetVerdict,
    VerificationTarget,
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
    let mut active = target.active_boundaries.clone();
    let mut seen: BTreeSet<String> = active.iter().map(|b| b.boundary_id.clone()).collect();
    let names = vec![target.qualified_name.clone(), target.id.clone()];
    let sources = vec![target.source_file.clone()];
    for entry in match_target_boundaries(registry, &names, &sources, None, repo_root) {
        if seen.insert(entry.id.clone()) {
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

/// Fail-closed post-validation of a `TargetVerdict` enforcing EVERY non-negotiable
/// verification integrity rule:
/// 1. `progress.discharged_by_safety == false`
/// 2. `annotation_status == Pending` NEVER yields `Proved` or `Conditional`
/// 3. Active `#219` boundaries NEVER yield unconditional `Proved`
/// 4. If `async_progress` is present, `discharged_by_safety == false`,
///    `inferred_from_safety == false`, `safety_upgraded_by_progress_assumptions == false`,
///    no premise leaks into safety boundaries, and checked progress requires all 4 categories
/// 5. If `antt_receipt` is present, its SHA-256 integrity seal and dual-kernel tokens validate
pub fn validate_target_verdict(verdict: &TargetVerdict) -> Result<(), VerifyError> {
    // 1. Safety NEVER discharges progress.
    if verdict.progress.discharged_by_safety {
        return Err(VerifyError::SafetyCannotDischargeProgress);
    }
    verdict.progress.validate()?;

    // 2. Annotation readiness NEVER conflates with proof outcomes.
    if verdict.annotation_status == AnnotationStatus::Pending
        && matches!(
            verdict.proof_status,
            ProofStatus::Proved | ProofStatus::Conditional
        )
    {
        return Err(VerifyError::PendingAnnotationPromotion {
            target: verdict.target_id.clone(),
            status: verdict.proof_status.to_string(),
        });
    }

    // 3. #219 boundary promotion forbidden.
    if verdict.proof_status == ProofStatus::Proved && !verdict.active_boundaries.is_empty() {
        return Err(VerifyError::BoundaryPromotionForbidden {
            target: verdict.target_id.clone(),
            count: verdict.active_boundaries.len(),
        });
    }

    // 4. Async progress separation.
    if let Some(ref ap) = verdict.async_progress {
        if ap.discharged_by_safety || ap.inferred_from_safety {
            return Err(VerifyError::SafetyCannotDischargeProgress);
        }
        if ap.safety_upgraded_by_progress_assumptions {
            return Err(VerifyError::ProgressSeparation(
                "progress assumptions cannot upgrade safety status".to_string(),
            ));
        }
        if matches!(ap.status, ProofStatus::Proved | ProofStatus::Conditional) && !ap.checked {
            return Err(VerifyError::ProgressSeparation(
                "progress cannot be proved/conditional without dedicated checked progress proof"
                    .to_string(),
            ));
        }
        if ap.checked && !ap.missing_categories.is_empty() {
            return Err(VerifyError::ProgressSeparation(
                "checked progress cannot have missing scheduling premise categories".to_string(),
            ));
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

    // 5. Verify attached AnTT receipt integrity if present.
    if let Some(ref receipt) = verdict.antt_receipt {
        receipt.verify_integrity()?;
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
        ProofStatus::Conditional,
    ] {
        if verdicts.iter().any(|v| v.proof_status == worst) {
            return worst;
        }
    }
    ProofStatus::Proved
}
