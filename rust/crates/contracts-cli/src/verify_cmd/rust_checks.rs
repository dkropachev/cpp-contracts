//! Policy for fresh Cargo receipts. A proof of cleanup on unwind does not
//! establish that the call cannot unwind. A progress claim is not a proof.
use super::*;
use contracts_schema::config::RustChecks;

pub(crate) fn proof_failures(receipt: &VerificationReceipt, policy: &RustChecks) -> Vec<String> {
    let mut failures = Vec::new();
    if receipt.verdicts.is_empty() {
        failures.push(format!("{} has no compiler targets", receipt.profile));
    }
    if policy.deny_unwind {
        for build in &receipt.rust_builds {
            for (id, annotation) in build.target_ids.iter().zip(&build.annotations) {
                if annotation.as_ref().and_then(|a| a.exits.as_deref()) == Some("unwind") {
                    failures.push(format!(
                        "{} {id} exits(unwind) is forbidden",
                        receipt.profile
                    ));
                }
            }
        }
    }
    let imports: BTreeSet<_> = receipt
        .rust_builds
        .iter()
        .flat_map(|b| &b.dependencies)
        .flat_map(|d| &d.target_ids)
        .collect();
    for row in &receipt.verdicts {
        let failed = |reason| format!("{} {} {reason}", receipt.profile, row.target_id);
        if !matches!(
            row.proof_status,
            ProofStatus::Proved | ProofStatus::Conditional
        ) {
            failures.push(failed(format!("source proof is {}", row.proof_status)));
            continue;
        }
        if matches!(
            row.progress.outcome,
            ProofStatus::Violated | ProofStatus::ToolError
        ) || row.progress.discharged_by_safety
        {
            failures.push(failed(format!(
                "invalid progress evidence ({})",
                row.progress.outcome
            )));
        }
        if policy.deny_cleanup_only
            && !imports.contains(&row.target_id)
            && row.active_boundaries.iter().any(|b| {
                matches!(
                    b.boundary_id.as_str(),
                    "mir-exits-unwind-cleanup-only" | "public-api-unwind-cleanup-only"
                )
            })
        {
            failures.push(failed("cleanup-only unwind boundary is forbidden".into()));
        }
        let checks = row.antt_receipt.iter().chain(&row.conjunct_receipts);
        if row.antt_receipt.is_none()
            || row.theorem_names.is_empty()
            || checks.clone().any(|r| {
                r.verdict != contracts_antt::DualKernelVerdict::Passed
                    || !r.dual_kernel.terminal_passed
                    || r.allow_axioms_used
                    || r.allow_holes_used
                    || r.dual_kernel.shown_theorems.is_empty()
            })
            || row.theorem_names.iter().any(|name| {
                !checks
                    .clone()
                    .any(|r| r.dual_kernel.shown_theorems.contains(name))
            })
        {
            failures.push(failed(
                "missing a passing dual-kernel receipt for every theorem".into(),
            ));
        }
    }
    failures
}

pub(crate) fn workspace_failures(
    receipt: &VerificationReceipt,
    policy: &RustChecks,
) -> Vec<String> {
    let mut failures = proof_failures(receipt, policy);
    let mut annotations = std::collections::HashSet::new();
    for build in &receipt.rust_builds {
        for (id, annotation) in build.target_ids.iter().zip(&build.annotations) {
            if let (Some(a), Some(site)) = (annotation, build.direct_contracts.get(id)) {
                if a.requires
                    .iter()
                    .chain(&a.ensures)
                    .any(|c| !contracts_sidecar::parser::is_trivial_tautology(c))
                    || !a.modifies.is_empty()
                    || a.progress.is_some()
                    || a.decreases.is_some()
                    || a.ordering.is_some()
                {
                    annotations.insert(site);
                }
            }
        }
    }
    let postconditions = receipt
        .rust_builds
        .iter()
        .flat_map(|build| build.annotations.iter().flatten())
        .filter(|a| {
            a.ensures
                .iter()
                .any(|c| !contracts_sidecar::parser::is_trivial_tautology(c))
        })
        .count();
    let claims = receipt.verdicts.iter().filter(|row| {
        row.progress
            .premises
            .iter()
            .any(|p| !contracts_schema::TIER1_ASYNC_DEFAULT_PREMISES.contains(&p.as_str()))
    });
    let conditional = claims
        .clone()
        .filter(|row| row.progress.outcome == ProofStatus::Conditional)
        .count();
    let proved = receipt
        .verdicts
        .iter()
        .filter(|row| row.progress.outcome == ProofStatus::Proved)
        .count();
    for (metric, actual, min) in [
        (
            "distinct annotations",
            annotations.len(),
            policy.min_annotations,
        ),
        ("postconditions", postconditions, policy.min_postconditions),
        (
            "protocol claims",
            claims.count(),
            policy.min_protocol_claims,
        ),
        (
            "conditional protocol proofs",
            conditional,
            policy.min_proved_protocols,
        ),
        ("proved progress", proved, policy.min_proved_progress),
    ] {
        if actual < min {
            failures.push(format!(
                "{} has {actual} {metric}, requires {min}",
                receipt.profile
            ));
        }
    }
    failures
}
