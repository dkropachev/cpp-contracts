//! Run with a fresh complete Cargo report. These controls deliberately use
//! real dual-kernel checks, including when substituting the wrong proof.
use contracts_gate::{
    build_scorecard_from_reports, compare_scorecards, render_scorecard_markdown,
    render_scorecard_table,
    scorecard::rust::{compact_baseline, validate_baseline},
    GateError, VerificationScorecard,
};
use contracts_schema::{canonical_json_sha256, ProofStatus};
use contracts_verify::VerificationReceipt;

fn score(report: &VerificationReceipt) -> Result<VerificationScorecard, GateError> {
    build_scorecard_from_reports(&serde_json::to_value(report)?, None, None, None, None, None)
}

fn rejected(report: &mut VerificationReceipt, id: &str, dimension: &str) {
    // Recomputing the seal ensures we test the evidence join itself.
    report.receipt_sha256 = report.compute_sha256().unwrap();
    let error = score(report).unwrap_err().to_string();
    eprintln!("{error}");
    assert!(error.contains(id) && error.contains(dimension), "{error}");
}

fn changed(
    card: &VerificationScorecard,
    field: &str,
    mutate: impl FnOnce(&mut VerificationScorecard),
) {
    let mut bad = card.clone();
    mutate(&mut bad);
    bad.fingerprint.clear();
    bad.fingerprint = canonical_json_sha256(&bad).unwrap();
    let reason = validate_baseline(&mut bad).unwrap_err().to_string();
    assert!(reason.contains(field), "{reason}");
}

pub fn check(mut report: VerificationReceipt) {
    let card = score(&report).unwrap();
    let name = report.rust_builds[0].profile.clone();
    let profile = &card.rust_profiles[&name];
    assert_eq!(profile.target_count, report.target_count);
    assert_eq!(profile.targets.len(), report.target_count);
    assert!(!card.trust.whole_project_complete);
    assert!(!card.trust.unconditional_proved);
    eprintln!(
        "{} targets under {} builds, {}\n{:#?}",
        profile.target_count,
        profile.builds.len(),
        profile.targets_sha256,
        profile.counts
    );

    assert_eq!(
        card.depth.l3_source_contracts,
        profile.counts.functional.proved + profile.counts.functional.conditional
    );
    for v in &report.verdicts {
        let Some(proof) = &v.antt_receipt else {
            continue;
        };
        if matches!(proof.dual_kernel.shown_theorems.as_slice(), [name] if matches!(
            name.as_str(),
            "obligations.stateful_delta_err_rollback_ok"
                | "obligations.stateful_delta_ok_exhausted_ok"
                | "obligations.stateful_delta_err_preserves_field_ok"
                | "obligations.stateful_delta_backoff_growth_ok"
                | "obligations.specialization_ok"
        )) {
            let d = &profile.targets[&v.target_id].dimensions;
            assert_eq!(d.functional.status, ProofStatus::Unproved);
            assert!(d.functional.proofs.is_empty());
            if v.theorem_names
                .iter()
                .any(|n| n == "obligations.exits_panic_free_ok")
            {
                assert_eq!(d.safety.status, v.proof_status);
                assert!(!d.safety.proofs.contains_key(&proof.receipt_sha256));
                assert!(!d.safety.proofs.is_empty());
            }
        }
    }

    let (poll_id, polled) = profile
        .targets
        .iter()
        .find(|(_, t)| {
            let d = &t.dimensions;
            d.safety.status.is_discharged()
                && d.progress.status == ProofStatus::Conditional
                && d.functional.status == ProofStatus::Unproved
                && d.safety
                    .proofs
                    .values()
                    .flatten()
                    .any(|n| n == "obligations.exits_panic_free_ok")
        })
        .expect("missing conditional poll with independent exit safety");
    let d = &polled.dimensions;
    assert_eq!(d.specification_adequacy.status, ProofStatus::Unproved);
    assert_eq!(d.executable_preservation.status, ProofStatus::Unproved);
    assert!(d.functional.proofs.is_empty() && d.executable_preservation.proofs.is_empty());
    assert_ne!(d.progress.assumptions, d.safety.assumptions);
    assert!(!d.progress.assumptions.is_empty());
    assert!(d.safety.reason.is_none() && d.progress.reason.is_none());
    assert!(d.functional.reason.is_some());
    assert_eq!(
        d.specification_adequacy.reason.as_deref(),
        Some("No independently approved requirement evidence")
    );
    assert_eq!(
        d.executable_preservation.reason.as_deref(),
        Some("No checked source-to-executable proof")
    );
    let poll_digest = d.progress.proofs.keys().next().unwrap();
    assert!(!d.safety.proofs.contains_key(poll_digest));
    eprintln!("{poll_id} {}", serde_json::to_string(polled).unwrap());
    for human in [
        render_scorecard_markdown(&card, None),
        render_scorecard_table(&card, None),
    ] {
        assert!(human.contains(poll_id));
        assert!(human.contains(poll_digest));
        assert!(human.contains("Progress | true | conditional"));
        assert!(human.contains("Executable preservation | true | unproved"));
        assert!(human.contains("runnable_eventually_polled"));
        assert!(human.contains("No checked source-to-executable proof"));
        assert!(human.contains("No independently approved requirement evidence"));
    }

    let mut baseline = compact_baseline(card.clone()).unwrap();
    validate_baseline(&mut baseline).unwrap();
    assert!(compare_scorecards(&card, &baseline).passed);
    for original in [&card, &baseline] {
        changed(original, "breadth", |c| c.breadth.total_targets += 1);
        changed(original, "functional", |c| c.depth.l3_source_contracts += 1);
        changed(original, "progress", |c| {
            c.progress.tier0_and_tier1_progress_facts += 1
        });
        changed(original, "progress", |c| {
            c.progress.tier2_protocols = usize::MAX
        });
        changed(original, "specification", |c| {
            c.depth.l2_spec_richness.as_mut().unwrap().total_targets += 1
        });
        changed(original, "trust", |c| c.trust.whole_project_complete = true);
        changed(original, "trust", |c| c.trust.proved_pure_targets += 1);
        changed(original, "progress", |c| {
            c.progress.tier2_omission_lassos += 1
        });
        changed(original, "progress", |c| {
            c.progress.tier2_antt_theorems += 1
        });
        changed(original, "preservation", |c| {
            c.depth.l4_source_and_preservation += 1
        });
        changed(original, "depth", |c| {
            if c.depth.l1_ownership > 0 {
                c.depth.l1_ownership -= 1;
                c.depth.l1_exits += 1;
            } else {
                c.depth.l1_exits -= 1;
                c.depth.l1_ownership += 1;
            }
        });
    }
    for spec in [false, true] {
        changed(&baseline, "preservation", |c| {
            let p = c.rust_profiles.get_mut(&name).unwrap();
            let build = p.builds.values_mut().next().unwrap();
            for counts in [&mut p.counts, &mut build.counts] {
                let row = if spec {
                    &mut counts.specification_adequacy
                } else {
                    &mut counts.executable_preservation
                };
                row.outstanding -= 1;
                row.proved += 1;
            }
        });
    }
    changed(&card, "progress", |c| {
        let p = c.rust_profiles.get_mut(&name).unwrap();
        let d = &mut p.targets.get_mut(poll_id).unwrap().dimensions;
        std::mem::swap(&mut d.safety.proofs, &mut d.progress.proofs);
        p.targets_sha256 = canonical_json_sha256(&p.targets).unwrap();
    });
    changed(&card, "reason", |c| {
        let profile = c.rust_profiles.get_mut(&name).unwrap();
        let row = profile.targets.get_mut(poll_id).unwrap();
        row.dimensions.executable_preservation.reason = None;
        profile.targets_sha256 = canonical_json_sha256(&profile.targets).unwrap();
    });
    baseline
        .rust_profiles
        .get_mut(&name)
        .unwrap()
        .counts
        .safety
        .proved += 1;
    baseline.fingerprint.clear();
    baseline.fingerprint = canonical_json_sha256(&baseline).unwrap();
    assert!(validate_baseline(&mut baseline).is_err());

    let poll_index = report
        .verdicts
        .iter()
        .position(|v| &v.target_id == poll_id)
        .unwrap();
    let conjuncts = &mut report.verdicts[poll_index].conjunct_receipts;
    let index = conjuncts
        .iter()
        .position(|r| &r.receipt_sha256 == poll_digest)
        .unwrap();
    let saved = conjuncts.remove(index);
    rejected(&mut report, poll_id, "progress");
    report.verdicts[poll_index]
        .conjunct_receipts
        .insert(index, saved);

    let removed = report.verdicts.remove(poll_index);
    rejected(&mut report, poll_id, "missing verdict");
    report.verdicts.insert(poll_index, removed);

    // For async functions the primary proof may describe the frame,
    // with exit safety checked as a separate conjunct.
    let polled = &report.verdicts[poll_index];
    let exit = polled
        .antt_receipt
        .iter()
        .chain(&polled.conjunct_receipts)
        .find(|r| r.dual_kernel.shown_theorems == ["obligations.exits_panic_free_ok"])
        .expect("missing independent exit proof")
        .clone();
    assert!(d.safety.proofs.contains_key(&exit.receipt_sha256));
    let functional = report
        .verdicts
        .iter_mut()
        .find(|v| {
            profile.targets[&v.target_id]
                .dimensions
                .functional
                .status
                .is_discharged()
        })
        .expect("missing functional proof");
    let id = functional.target_id.clone();
    eprintln!(
        "{id} {}",
        serde_json::to_string(&profile.targets[&id]).unwrap()
    );
    functional.antt_receipt = Some(exit);
    rejected(&mut report, &id, "functional");
}
