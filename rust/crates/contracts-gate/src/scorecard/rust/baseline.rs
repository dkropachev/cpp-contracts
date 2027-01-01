//! Comparison inputs retain the full denominators and the digest of the
//! original target records. They cannot be used as verification evidence.
use super::*;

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
        let mut sums = [(0u128, 0u128, 0u128); 5];
        for (digest, build) in &profile.builds {
            if !is_valid_sha256_hex(digest)
                || build.target_count == 0
                || build.instance_count.is_some() != build.instances_sha256.is_some()
                || build
                    .instances_sha256
                    .as_ref()
                    .is_some_and(|v| !is_valid_sha256_hex(v))
            {
                return Err(fail());
            }
            for (total, (_, c)) in sums.iter_mut().zip(build.counts.entries()) {
                if c.proved
                    .checked_add(c.conditional)
                    .and_then(|v| v.checked_add(c.outstanding))
                    != Some(build.target_count)
                {
                    return Err(fail());
                }
                total.0 += c.proved as u128;
                total.1 += c.conditional as u128;
                total.2 += c.outstanding as u128;
            }
        }
        for (sum, (_, c)) in sums.into_iter().zip(profile.counts.entries()) {
            if sum
                != (
                    c.proved as u128,
                    c.conditional as u128,
                    c.outstanding as u128,
                )
            {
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
            let mut specs = SpecRichnessSummary::default();
            for target in profile.targets.values() {
                if target.dimensions.entries().iter().any(|(_, entry)| {
                    !entry.applicable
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
                || profile
                    .builds
                    .iter()
                    .any(|(k, b)| counts.get(k) != Some(&b.counts))
            {
                return Err(fail());
            }
        }
    }
    Ok(())
}
