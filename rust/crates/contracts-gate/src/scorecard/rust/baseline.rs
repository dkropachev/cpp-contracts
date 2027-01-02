//! Comparison inputs retain the full denominators and the digest of the
//! original target records. They cannot be used as verification evidence.
use super::*;
use contracts_verify::rust_mir::progress::response;

pub fn compact_baseline(
    mut card: VerificationScorecard,
) -> Result<VerificationScorecard, GateError> {
    validate_baseline(&mut card)?;
    for profile in card.rust_profiles.values_mut() {
        if profile.targets.is_empty() {
            return Err(invalid("cannot compact a baseline twice"));
        }
        profile.targets.clear();
    }
    card.fingerprint.clear();
    card.fingerprint = canonical_json_sha256(&card)?;
    Ok(card)
}

fn metrics(counts: &Counts) -> [u128; 5] {
    [
        counts.proved,
        counts.conditional,
        counts.outstanding,
        counts.assumptions,
        counts.errors,
    ]
    .map(|n| n as u128)
}

// Baselines are comparisons, never proof inputs. Full rows still retain
// enough information to reject cross-dimension swaps and missing premises.
fn references(id: &str, d: &Dimensions<Obligation>) -> Result<(), GateError> {
    let response = response::theorems(id);
    let poll = |names: &[String]| names == POLL || names == [CFG_RETURNS] || names == response;
    let p = &d.progress;
    for source in [&d.safety, &d.functional] {
        if source
            .assumptions
            .iter()
            .any(|a| !matches!(a, Assumption::Boundary(_)))
            || source
                .proofs
                .iter()
                .any(|(hash, names)| p.proofs.contains_key(hash) || poll(names))
        {
            return Err(invalid(format!(
                "misplaced progress or source evidence for {id}"
            )));
        }
    }
    if d.functional.proofs.values().any(|names| {
        source_domain(names).is_some_and(|domain| !functional_domain(domain))
            || names == &[PRECONDITIONS]
            || names.iter().any(|n| supporting_lemma(n).is_some())
    }) || (d.safety.status.is_discharged()
        && d.functional.status.is_discharged()
        && (d.safety.status != d.functional.status
            || d.safety.assumptions != d.functional.assumptions))
    {
        return Err(invalid(format!(
            "inconsistent functional evidence for {id}"
        )));
    }
    if p.status.is_discharged() {
        let invalid_progress = || invalid(format!("wrong progress proof or premises for {id}"));
        let mut proofs = p.proofs.values();
        let names = proofs.next().ok_or_else(invalid_progress)?;
        let premises: &[&str] = match p.status {
            ProofStatus::Proved if names == &[CFG_RETURNS] => &[],
            ProofStatus::Conditional if names == &POLL => TIER1_ASYNC_DEFAULT_PREMISES,
            ProofStatus::Conditional if names == &response => &response::PREMISES,
            _ => return Err(invalid_progress()),
        };
        if proofs.next().is_some()
            || p.assumptions.len() != premises.len()
            || p.assumptions
                .iter()
                .zip(premises)
                .any(|(a, s)| !matches!(a,Assumption::Scheduling(v) if v == *s))
        {
            return Err(invalid_progress());
        }
    }
    Ok(())
}

pub fn validate_baseline(card: &mut VerificationScorecard) -> Result<(), GateError> {
    if card.rust_profiles.is_empty() || card.rust_profiles.len() != card.breadth.examined_profiles {
        return Err(invalid("missing Rust baseline profiles"));
    }
    let seal = std::mem::take(&mut card.fingerprint);
    let digest = canonical_json_sha256(&*card);
    card.fingerprint = seal;
    if digest? != card.fingerprint {
        return Err(invalid("wrong baseline fingerprint"));
    }
    for (name, profile) in &card.rust_profiles {
        let fail = || invalid(format!("invalid baseline totals for {name}"));
        let n = profile.target_count;
        let s = &profile.specifications;
        if n == 0
            || s.total_targets != n
            || s.deleted_compile_time != 0
            || s.concrete_functional
                .checked_add(s.opaque_placeholder)
                .and_then(|v| v.checked_add(s.throws_or_decl_only))
                .and_then(|v| v.checked_add(s.pending))
                != Some(n)
            || !is_valid_sha256_hex(&profile.targets_sha256)
            || !is_valid_sha256_hex(&profile.receipt_sha256)
            || profile
                .builds
                .values()
                .try_fold(0usize, |v, b| v.checked_add(b.target_count))
                != Some(n)
        {
            return Err(fail());
        }
        let mut sums = [[0u128; 5]; 5];
        for (digest, build) in &profile.builds {
            if !is_valid_sha256_hex(digest)
                || build.target_count == 0
                || build.instance_count.is_some() != build.instances_sha256.is_some()
                || build.memory.as_ref().is_some_and(|s| {
                    build.instance_count.is_none()
                        || build.target_count > s.obligations
                        || s.unresolved > s.obligations
                        || !is_valid_sha256_hex(&s.sha256)
                })
                || build.specializations.as_ref().is_some_and(|s| {
                    build.instance_count.is_none_or(|n| n > s.obligations)
                        || s.unresolved > s.obligations
                        || !is_valid_sha256_hex(&s.sha256)
                })
                || build
                    .instances_sha256
                    .as_ref()
                    .is_some_and(|v| !is_valid_sha256_hex(v))
            {
                return Err(fail());
            }
            for (total, (_, c)) in sums.iter_mut().zip(build.counts.entries()) {
                if c.discharged(build.target_count).is_none() {
                    return Err(fail());
                }
                for (sum, value) in total.iter_mut().zip(metrics(c)) {
                    *sum += value;
                }
            }
        }
        for (sum, (_, c)) in sums.into_iter().zip(profile.counts.entries()) {
            if sum != metrics(c) {
                return Err(fail());
            }
        }
        if !profile.targets.is_empty() {
            if profile.targets.len() != n
                || canonical_json_sha256(&profile.targets)? != profile.targets_sha256
            {
                return Err(fail());
            }
            let mut counts = BTreeMap::<_, Dimensions<Counts>>::new();
            let mut coverage = BTreeMap::<_, SourceSummary>::new();
            let mut specs = SpecRichnessSummary::default();
            for (id, target) in &profile.targets {
                for (dimension, entry) in target.dimensions.entries() {
                    if entry.status.is_discharged() != entry.reason.is_none()
                        || entry.reason.as_ref().is_some_and(|s| s.trim().is_empty())
                    {
                        return Err(invalid(format!("invalid {dimension} reason for {id}")));
                    }
                }
                references(id, &target.dimensions)?;
                coverage
                    .entry(&target.compiler_sha256)
                    .or_default()
                    .record(target);
                if target.dimensions.entries().iter().any(|(_, entry)| {
                    !entry.applicable
                        || entry
                            .proofs
                            .iter()
                            .any(|(hash, names)| !is_valid_sha256_hex(hash) || names.is_empty())
                        || entry.status.is_declaration_discharged()
                        || entry.status.is_discharged() == entry.proofs.is_empty()
                        || (entry.status == ProofStatus::Conditional
                            && entry.assumptions.is_empty())
                        || (entry.status == ProofStatus::Proved && !entry.assumptions.is_empty())
                }) {
                    return Err(fail());
                }
                counts
                    .entry(&target.compiler_sha256)
                    .or_default()
                    .record(&target.dimensions);
                target.specification.record(&mut specs);
            }
            if dependencies(&profile.targets)? != profile.dependencies
                || specs != *s
                || profile.builds.iter().any(|(k, b)| {
                    counts.get(k) != Some(&b.counts) || coverage.get(k) != Some(&b.source)
                })
            {
                return Err(fail());
            }
        }
    }
    reconcile(card)
}

// Aggregation reads the report independently from the compiler inventory.
// Check their agreement both when creating the card and when loading it.
// Compact cards retain build and profile counts but no individual rows.
pub(in crate::scorecard) fn reconcile(card: &VerificationScorecard) -> Result<(), GateError> {
    let profiles = &card.rust_profiles;
    let total = |metric: fn(&RustProfile) -> usize| {
        profiles
            .values()
            .try_fold(0usize, |a, p| a.checked_add(metric(p)))
            .ok_or_else(|| invalid("Rust project count overflow"))
    };
    let n = total(|p| p.target_count)?;
    let mut totals = SourceSummary::default();
    let mut min_scheduled = None::<usize>;
    for p in profiles.values() {
        let mut scheduled = p.counts.progress.conditional;
        for b in p.builds.values() {
            totals.add(b)?;
            scheduled = scheduled
                .checked_sub(b.source.tier2_protocols)
                .ok_or_else(|| invalid("inconsistent scheduled progress"))?;
        }
        min_scheduled = Some(min_scheduled.map_or(scheduled, |v| v.min(scheduled)));
    }
    let explicit = totals.tier2_protocols;
    let checked = totals
        .proved_pure_targets
        .checked_add(totals.conditional_tcb_targets)
        .ok_or_else(|| invalid("project breadth overflow"))?;
    let b = &card.breadth;
    if n == 0
        || b.total_targets != n
        || b.implemented_definitions != n
        || b.checked_targets != checked
        || n.checked_sub(checked) != Some(b.missing_targets)
        || b.examined_profiles != profiles.len()
        || b.declared_profiles != profiles.len()
        || b.unexamined_profiles != 0
        || b.definition_coverage_pct != pct(checked, n)
        || b.inventory_coverage_pct != pct(checked, n)
    {
        return Err(invalid("project breadth disagrees with compiler targets"));
    }
    let d = &card.depth;
    let functional = total(|p| p.counts.functional.proved)?
        .checked_add(total(|p| p.counts.functional.conditional)?);
    if functional != Some(d.l3_source_contracts) {
        return Err(invalid(
            "project functional count disagrees with target proofs",
        ));
    }
    if d.l1_exits != totals.l1_exits
        || d.l1_source_safety != totals.l1_source_safety
        || d.l1_ownership != totals.l1_ownership
    {
        return Err(invalid(
            "project source depth disagrees with checked targets",
        ));
    }
    if d.l4_source_and_preservation != 0
        || d.l4_preservation_only != 0
        || d.l4_production_projections != 0
        || d.l4_matrix_pilots != 0
    {
        return Err(invalid("unsupported Rust executable preservation credit"));
    }
    let specs = SpecRichnessSummary {
        total_targets: n,
        concrete_functional: total(|p| p.specifications.concrete_functional)?,
        opaque_placeholder: total(|p| p.specifications.opaque_placeholder)?,
        throws_or_decl_only: total(|p| p.specifications.throws_or_decl_only)?,
        pending: total(|p| p.specifications.pending)?,
        provenance: SpecProvenanceSummary {
            unspecified: n,
            ..Default::default()
        },
        ..Default::default()
    };
    if d.l2_spec_richness.as_ref() != Some(&specs)
        || d.l2_provenance.as_ref() != Some(&specs.provenance)
        || d.l2_concrete_implementable_pct != Some(specs.concrete_implementable_pct())
        || d.independent_spec_ratio != Some(specs.independent_spec_ratio())
        || profiles.values().any(|p| {
            p.specifications.provenance
                != (SpecProvenanceSummary {
                    unspecified: p.target_count,
                    ..Default::default()
                })
        })
    {
        return Err(invalid(
            "project specification totals disagree with profile inventory",
        ));
    }
    let p = &card.progress;
    let progress =
        total(|p| p.counts.progress.proved)?.checked_add(total(|p| p.counts.progress.conditional)?);
    if p.discharged_by_safety
        || p.tier2_protocols != explicit
        || explicit.checked_mul(response::PREMISES.len()) != Some(p.tier2_omission_lassos)
        || explicit.checked_mul(response::THEOREM_COUNT) != Some(p.tier2_antt_theorems)
        || progress.and_then(|n| n.checked_sub(explicit)) != Some(p.tier0_and_tier1_progress_facts)
        || p.tier0_per_profile_min != profiles.values().map(|p| p.counts.progress.proved).min()
        || p.tier1_per_profile_min != min_scheduled
    {
        return Err(invalid("project progress disagrees with profile proofs"));
    }
    let t = &card.trust;
    if t.proved_pure_targets != totals.proved_pure_targets
        || t.conditional_tcb_targets != totals.conditional_tcb_targets
        || t.whole_project_complete
        || t.unconditional_proved
        || t.allow_axioms_used
        || t.allow_holes_used
    {
        return Err(invalid("unsupported Rust source trust claim"));
    }
    Ok(())
}

impl SourceSummary {
    fn add(&mut self, build: &Build) -> Result<(), GateError> {
        let fail = || invalid("inconsistent Rust build coverage");
        let counts = &build.counts;
        let b = &build.source;
        // Overlapping source claims share a single verdict, so their
        // union lies between the larger count and the sum for each status.
        let union = |n: usize, s: usize, f: usize| n >= s.max(f) && n <= s.saturating_add(f);
        let checked = b
            .proved_pure_targets
            .checked_add(b.conditional_tcb_targets)
            .ok_or_else(fail)?;
        if checked > build.target_count
            || !union(
                b.proved_pure_targets,
                counts.safety.proved,
                counts.functional.proved,
            )
            || !union(
                b.conditional_tcb_targets,
                counts.safety.conditional,
                counts.functional.conditional,
            )
            || b.tier2_protocols > counts.progress.conditional
            || [
                b.l1_exits,
                b.l1_ownership,
                b.l1_source_safety,
                counts.functional.proved,
                counts.functional.conditional,
            ]
            .into_iter()
            .try_fold(0usize, usize::checked_add)
                != Some(checked)
        {
            return Err(fail());
        }
        for c in [
            &counts.specification_adequacy,
            &counts.executable_preservation,
        ] {
            if metrics(c) != [0, 0, build.target_count as u128, 0, 0] {
                return Err(invalid(
                    "source report claims specification adequacy or executable preservation",
                ));
            }
        }
        for (total, count) in [
            (&mut self.proved_pure_targets, b.proved_pure_targets),
            (&mut self.conditional_tcb_targets, b.conditional_tcb_targets),
            (&mut self.l1_exits, b.l1_exits),
            (&mut self.l1_ownership, b.l1_ownership),
            (&mut self.l1_source_safety, b.l1_source_safety),
            (&mut self.tier2_protocols, b.tier2_protocols),
        ] {
            *total = total.checked_add(count).ok_or_else(fail)?;
        }
        Ok(())
    }
}
