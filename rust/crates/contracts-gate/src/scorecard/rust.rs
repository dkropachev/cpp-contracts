//! Native Rust verification reports describe source obligations. They carry
//! neither independent requirement approvals nor linked executable proofs.
use super::*;
use contracts_schema::ProofStatus;
use contracts_verify::rust_mir::delegations::Delegations;
use contracts_verify::rust_mir::progress::CFG_RETURNS;
use contracts_verify::{TargetVerdict, VerificationDomain, VerificationReceipt};
use std::fmt::Write;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustProfile {
    pub receipt_sha256: String,
    pub target_count: usize,
    pub targets_sha256: String,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub targets: BTreeMap<String, RustTarget>,
    pub counts: Dimensions<Counts>,
    pub specifications: SpecRichnessSummary,
    pub dependencies: DependencyCounts,
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DependencyCounts {
    pub workspace_proved: usize,
    pub workspace_outstanding: usize,
    pub provider_mismatch: usize,
    pub unclassified: usize,
    pub open_dispatch_targets: usize,
    pub unresolved_drop_targets: usize,
}

fn dependencies(targets: &BTreeMap<String, RustTarget>) -> Result<DependencyCounts, GateError> {
    let mut definitions = BTreeMap::new();
    for target in targets.values() {
        let d = &target.delegations;
        if d.provider.is_empty()
            || d.definition.is_empty()
            || definitions.insert(&d.definition, target).is_some()
        {
            return Err(invalid(format!(
                "missing or ambiguous definition {}",
                d.definition
            )));
        }
    }
    let mut counts = DependencyCounts::default();
    for target in targets.values() {
        let d = &target.delegations;
        counts.open_dispatch_targets += usize::from(d.open_dispatch);
        counts.unresolved_drop_targets += usize::from(d.unresolved_drop);
        for (id, provider) in d.edges() {
            if id.is_empty() || provider.is_empty() {
                return Err(invalid("missing dependency identity"));
            }
            match definitions.get(id) {
                None => counts.unclassified += 1,
                Some(dep)
                    if dep.delegations.provider != *provider
                        || (provider.starts_with("local:")
                            && target.compiler_sha256 != dep.compiler_sha256) =>
                {
                    counts.provider_mismatch += 1
                }
                Some(dep) if dep.dimensions.safety == ProofStatus::Proved => {
                    counts.workspace_proved += 1
                }
                Some(_) => counts.workspace_outstanding += 1,
            }
        }
    }
    Ok(counts)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustTarget {
    pub compiler_sha256: String,
    pub delegations: Delegations,
    pub qualified_name: String,
    pub source_file: String,
    pub specification: Specification,
    pub dimensions: Dimensions<ProofStatus>,
    pub source_boundaries: Vec<String>,
    pub progress_premises: Vec<String>,
    pub proofs: BTreeMap<String, Vec<String>>,
    pub structural_termination: bool,
}

/// A nontrivial postcondition is a declaration. Its proof and independent
/// adequacy are separate dimensions, even when the contract comes from a derive.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Specification {
    Pending,
    Unwind,
    Placeholder,
    Postcondition,
}

impl Specification {
    fn read(annotation: Option<&contracts_frontend_rust::ContractMetadata>) -> Self {
        match annotation {
            None => Self::Pending,
            Some(a)
                if a.ensures
                    .iter()
                    .any(|e| !contracts_sidecar::parser::is_trivial_tautology(e)) =>
            {
                Self::Postcondition
            }
            Some(a) if a.exits.is_some() => Self::Unwind,
            Some(_) => Self::Placeholder,
        }
    }

    fn record(self, counts: &mut SpecRichnessSummary) {
        counts.total_targets += 1;
        // The inline annotation does not establish independent provenance.
        counts.provenance.unspecified += 1;
        match self {
            Self::Pending => counts.pending += 1,
            Self::Unwind => counts.throws_or_decl_only += 1,
            Self::Placeholder => counts.opaque_placeholder += 1,
            Self::Postcondition => counts.concrete_functional += 1,
        }
    }
}

pub(super) fn specifications(profiles: &BTreeMap<String, RustProfile>) -> SpecRichnessSummary {
    let mut counts = SpecRichnessSummary::default();
    for target in profiles.values().flat_map(|p| p.targets.values()) {
        target.specification.record(&mut counts);
    }
    counts
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Dimensions<T> {
    pub safety: T,
    pub functional: T,
    pub progress: T,
    pub specification_adequacy: T,
    pub executable_preservation: T,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Counts {
    pub proved: usize,
    pub conditional: usize,
    pub outstanding: usize,
}

impl Counts {
    fn record(&mut self, status: ProofStatus) {
        match status {
            ProofStatus::Proved => self.proved += 1,
            ProofStatus::Conditional => self.conditional += 1,
            _ => self.outstanding += 1,
        }
    }
}

impl Dimensions<Counts> {
    fn entries(&self) -> [(&'static str, &Counts); 5] {
        [
            ("Safety", &self.safety),
            ("Functional", &self.functional),
            ("Progress", &self.progress),
            ("Specification adequacy", &self.specification_adequacy),
            ("Executable preservation", &self.executable_preservation),
        ]
    }

    fn record(&mut self, row: &Dimensions<ProofStatus>) {
        self.safety.record(row.safety);
        self.functional.record(row.functional);
        self.progress.record(row.progress);
        self.specification_adequacy
            .record(row.specification_adequacy);
        self.executable_preservation
            .record(row.executable_preservation);
    }
}

fn invalid(reason: impl Into<String>) -> GateError {
    GateError::Integrity(format!(
        "invalid Rust scorecard evidence: {}",
        reason.into()
    ))
}

fn temporal(name: &str) -> bool {
    matches!(
        name,
        CFG_RETURNS
            | "obligations.decreases_terminates"
            | "obligations.progress_leads_ok"
            | "obligations.omission_refutes_progress"
            | "obligations.missing_poll_refutes_progress"
            | "obligations.async_protocol_refinement_ok"
    )
}

fn exit(name: &str) -> bool {
    matches!(
        name,
        "obligations.exits_panic_free_ok" | "obligations.exits_unwind_safe_ok"
    )
}

impl RustTarget {
    fn read(
        v: &TargetVerdict,
        compiler_sha256: String,
        delegations: Delegations,
        annotation: Option<&contracts_frontend_rust::ContractMetadata>,
    ) -> Result<Self, GateError> {
        use ProofStatus::{Conditional, Proved, Unproved};
        let checked = matches!(v.proof_status, Proved | Conditional);
        let mut proofs = BTreeMap::new();
        let mut shown = BTreeSet::new();
        for check in v.antt_receipt.iter().chain(&v.conjunct_receipts) {
            let names = &check.dual_kernel.shown_theorems;
            if checked
                && (!check.dual_kernel.terminal_passed
                    || check.allow_axioms_used
                    || check.allow_holes_used
                    || names.is_empty())
            {
                return Err(invalid(format!(
                    "failed kernel evidence for {}",
                    v.target_id
                )));
            }
            shown.extend(names.iter().map(String::as_str));
            proofs.insert(check.receipt_sha256.clone(), names.clone());
        }
        let names = v
            .theorem_names
            .iter()
            .map(String::as_str)
            .collect::<BTreeSet<_>>();
        if checked
            && (names.is_empty() || !names.is_subset(&shown) || !names.iter().any(|n| !temporal(n)))
        {
            return Err(invalid(format!(
                "missing source theorem for {}",
                v.target_id
            )));
        }
        let functional = matches!(
            v.domain,
            VerificationDomain::Scalar
                | VerificationDomain::Structured
                | VerificationDomain::Collections
        );
        if checked && functional && !names.iter().any(|n| !temporal(n) && !exit(n)) {
            return Err(invalid(format!(
                "missing functional theorem for {}",
                v.target_id
            )));
        }
        let progress = v.progress.outcome;
        let leads = names.contains("obligations.progress_leads_ok");
        let omission = names.contains("obligations.omission_refutes_progress");
        let structural_termination = names.contains(CFG_RETURNS);
        if (matches!(progress, Proved | Conditional) && !checked)
            || (progress == Conditional) != (leads && omission)
            || leads != omission
            || leads != names.contains("obligations.missing_poll_refutes_progress")
            || (leads
                && !v.progress.premises.iter().map(String::as_str).eq(
                    contracts_schema::TIER1_ASYNC_DEFAULT_PREMISES
                        .iter()
                        .copied(),
                ))
            || (progress == Proved) != structural_termination
            || names.contains("obligations.decreases_terminates")
        {
            return Err(invalid(format!(
                "inconsistent progress evidence for {}",
                v.target_id
            )));
        }
        // Audited unsafe code has a conditional exit theorem only. Require
        // the same explicit premise in the compiler metadata and the checked
        // verdict. A boundary declaration by itself provides no proof.
        let audited = names.contains("obligations.u3_unsafe_boundary_ok");
        if audited {
            let linked = annotation
                .and_then(|a| a.unsafe_boundary.as_ref())
                .is_some_and(|ub| {
                    !ub.id.trim().is_empty()
                        && !ub.safety.trim().is_empty()
                        && v.active_boundaries.iter().any(|b| {
                            b.boundary_id == ub.id
                                && b.category == "ffi"
                                && b.reason == "audited-unsafe-boundary"
                                && b.assumption_text
                                    .strip_prefix(&format!(
                                        "U3 audited unsafe boundary `{}` (mir_sha256=",
                                        ub.id
                                    ))
                                    .and_then(|s| s.strip_suffix(&format!("): {}", ub.safety)))
                                    .is_some_and(contracts_schema::is_valid_sha256_hex)
                        })
                });
            if !linked || v.proof_status != Conditional || v.domain != VerificationDomain::Exits {
                return Err(invalid(format!(
                    "missing or promoted unsafe premise for {}",
                    v.target_id
                )));
            }
        }
        // The scalar theorem proves succeeds together with its postcondition.
        // A standalone field or collection equation has no such implication.
        let safety = if !checked
            || audited
            || names.iter().any(|n| exit(n))
            || names.iter().any(|n| {
                matches!(
                    *n,
                    "obligations.source_contract"
                        | "obligations.u2_covariant_erasure_ok"
                        | "obligations.u2_hrtb_mut_reborrow_ok"
                )
            }) {
            v.proof_status
        } else {
            Unproved
        };
        Ok(Self {
            compiler_sha256,
            delegations,
            specification: Specification::read(annotation),
            qualified_name: v.qualified_name.clone(),
            source_file: v.source_file.clone(),
            dimensions: Dimensions {
                safety,
                functional: if functional { v.proof_status } else { Unproved },
                progress,
                specification_adequacy: Unproved,
                executable_preservation: Unproved,
            },
            source_boundaries: v
                .active_boundaries
                .iter()
                .map(|b| b.boundary_id.clone())
                .collect(),
            progress_premises: v.progress.premises.clone(),
            proofs,
            structural_termination,
        })
    }
}

/// Coverage for one retained feature request. The same definition may occur
/// again under a different request. Only definitions built together in this
/// cell may discharge each other's dependencies.
#[derive(Debug, Serialize)]
pub struct FeatureCoverage {
    pub request: usize,
    pub target_count: usize,
    pub unsafe_assumptions: BTreeMap<String, String>,
    pub targets_sha256: String,
    pub counts: Dimensions<Counts>,
    pub specifications: SpecRichnessSummary,
    pub dependencies: DependencyCounts,
}

/// Check a feature receipt independently of the plan. The CLI also checks
/// exactly which builds the live plan assigned to this shard.
pub fn feature_coverage(receipt: &VerificationReceipt) -> Result<Vec<FeatureCoverage>, GateError> {
    receipt
        .verify_integrity()
        .map_err(|e| invalid(e.to_string()))?;
    let mut verdicts = receipt.verdicts.iter();
    let mut result = Vec::new();
    let mut seen = BTreeSet::new();
    for cell in receipt
        .rust_builds
        .chunk_by(|a, b| a.feature_selection == b.feature_selection)
    {
        let request = cell[0]
            .feature_selection
            .as_ref()
            .ok_or_else(|| invalid("missing feature selection"))?
            .request;
        if !seen.insert(request) {
            return Err(invalid("repeated feature request"));
        }
        let mut targets = BTreeMap::new();
        let mut counts = Dimensions::default();
        let mut specifications = SpecRichnessSummary::default();
        let mut unsafe_assumptions = BTreeMap::new();
        for build in cell {
            let n = build.target_ids.len();
            if !build.dependencies.is_empty()
                || n == 0
                || build.delegations.len() != n
                || build.annotations.len() != n
            {
                return Err(invalid("incomplete feature build"));
            }
            for (i, id) in build.target_ids.iter().enumerate() {
                let v = verdicts
                    .next()
                    .ok_or_else(|| invalid("missing feature verdict"))?;
                if id.trim().is_empty() || *id != v.target_id || targets.contains_key(id) {
                    return Err(invalid(format!(
                        "unmatched or duplicate feature target {id}"
                    )));
                }
                let annotation = build.annotations[i].as_ref();
                let row = RustTarget::read(
                    v,
                    build.compiler_sha256.clone(),
                    build.delegations[i].clone(),
                    annotation,
                )?;
                if let Some(ub) = annotation.and_then(|a| a.unsafe_boundary.as_ref()) {
                    unsafe_assumptions.insert(id.clone(), ub.id.clone());
                }
                counts.record(&row.dimensions);
                row.specification.record(&mut specifications);
                targets.insert(id.clone(), row);
            }
        }
        result.push(FeatureCoverage {
            request,
            unsafe_assumptions,
            target_count: targets.len(),
            targets_sha256: canonical_json_sha256(&targets)?,
            counts,
            specifications,
            dependencies: dependencies(&targets)?,
        });
    }
    if result.is_empty() || verdicts.next().is_some() {
        return Err(invalid("empty or unmatched feature inventory"));
    }
    Ok(result)
}

/// A package may contain library, binary, and benchmark builds. Only rustc
/// invocations explicitly requested as dependencies contribute imports.
pub(super) fn imported_dependencies(reports: &[Value]) -> Result<(usize, Vec<String>), GateError> {
    let mut crates = BTreeMap::<String, usize>::new();
    let mut receipts = BTreeSet::new();
    for value in reports {
        let report = VerificationReceipt::deserialize(value)?;
        report
            .verify_integrity()
            .map_err(|e| invalid(e.to_string()))?;
        if !receipts.insert(report.receipt_sha256)
            || report.violated_count + report.unproved_count + report.tool_error_count != 0
            || report.unlowered_clause_count != 0
        {
            return Err(invalid("duplicate or failed Rust dependency report"));
        }
        let mut names = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut verdicts = report.verdicts.iter();
        let mut consume = |ids: &[String]| -> Result<usize, GateError> {
            let mut outstanding = 0;
            for id in ids {
                let v = verdicts
                    .next()
                    .ok_or_else(|| invalid("missing Cargo verdict"))?;
                if id.trim().is_empty() || *id != v.target_id || !seen.insert(id.clone()) {
                    return Err(invalid("mismatched or repeated Cargo target"));
                }
                outstanding += usize::from(!v.proof_status.is_discharged());
            }
            Ok(outstanding)
        };
        for build in report.rust_builds {
            if build.feature_selection.is_some()
                || !contracts_schema::is_valid_sha256_hex(&build.compiler_sha256)
                || build.target_ids.len() != build.annotations.len()
                || build.target_ids.len() != build.delegations.len()
                || consume(&build.target_ids)? != 0
            {
                return Err(invalid("incomplete dependency parent build"));
            }
            for dep in build.dependencies {
                if dep.crate_name.is_empty()
                    || dep.package.replace('-', "_") != dep.crate_name
                    || !names.insert(dep.crate_name.clone())
                    || dep.provider.trim().is_empty()
                    || dep.target_ids.is_empty()
                    || !contracts_schema::is_valid_sha256_hex(&dep.compiler_sha256)
                {
                    return Err(invalid("missing or duplicate dependency compiler evidence"));
                }
                *crates.entry(dep.crate_name).or_default() += consume(&dep.target_ids)?;
            }
        }
        if names.is_empty() || verdicts.next().is_some() {
            return Err(invalid("missing or unmatched dependency inventory"));
        }
    }
    let verified = crates.values().filter(|n| **n == 0).count();
    let residual = crates
        .into_iter()
        .filter(|(_, count)| *count > 0)
        .map(|(name, count)| format!("{name} ({count} unsupported)"))
        .collect();
    Ok((verified, residual))
}

pub(super) fn collect(reports: &[&Value]) -> Result<BTreeMap<String, RustProfile>, GateError> {
    let mut result = BTreeMap::new();
    for report in reports {
        let receipt = VerificationReceipt::deserialize(*report)?;
        receipt
            .verify_integrity()
            .map_err(|e| invalid(e.to_string()))?;
        let name = receipt.profile.split([':', '[']).next().unwrap_or_default();
        if name.trim().is_empty() || receipt.verdicts.is_empty() || result.contains_key(name) {
            return Err(invalid(format!("empty or duplicate profile {name}")));
        }
        let mut inventory = BTreeMap::new();
        let mut builds = BTreeSet::new();
        for build in &receipt.rust_builds {
            if build.feature_selection.is_some()
                || !build.dependencies.is_empty()
                || build.profile != name
                || build.package.trim().is_empty()
                || build.target.is_empty()
                || build.delegations.len() != build.target_ids.len()
                || build.annotations.len() != build.target_ids.len()
                || build.target_ids.is_empty()
                || !contracts_schema::is_valid_sha256_hex(&build.compiler_sha256)
                || !builds.insert((
                    &build.package,
                    &build.target,
                    &build.features,
                    build.no_default_features,
                ))
            {
                return Err(invalid(format!("invalid or duplicate build in {name}")));
            }
            for ((id, links), annotation) in build
                .target_ids
                .iter()
                .zip(&build.delegations)
                .zip(&build.annotations)
            {
                if inventory
                    .insert(id, (&build.compiler_sha256, links, annotation.as_ref()))
                    .is_some()
                {
                    return Err(invalid(format!(
                        "duplicate compiler identity {id} in {name}"
                    )));
                }
            }
        }
        let mut targets = BTreeMap::new();
        let mut counts = Dimensions::default();
        let mut specifications = SpecRichnessSummary::default();
        for verdict in &receipt.verdicts {
            let (digest, links, annotation) =
                inventory.remove(&verdict.target_id).ok_or_else(|| {
                    invalid(format!(
                        "unmatched or duplicate target {} in {name}",
                        verdict.target_id
                    ))
                })?;
            let target = RustTarget::read(verdict, digest.clone(), links.clone(), annotation)?;
            target.specification.record(&mut specifications);
            counts.record(&target.dimensions);
            if verdict.target_id.trim().is_empty()
                || targets.insert(verdict.target_id.clone(), target).is_some()
            {
                return Err(invalid(format!(
                    "empty or duplicate target {} in {name}",
                    verdict.target_id
                )));
            }
        }
        if let Some((id, _)) = inventory.first_key_value() {
            return Err(invalid(format!("missing verdict for {id} in {name}")));
        }
        result.insert(
            name.to_owned(),
            RustProfile {
                receipt_sha256: receipt.receipt_sha256,
                target_count: targets.len(),
                targets_sha256: canonical_json_sha256(&targets)?,
                dependencies: dependencies(&targets)?,
                targets,
                counts,
                specifications,
            },
        );
    }
    Ok(result)
}

/// Retain every comparison denominator and the digest of the omitted rows.
/// A compact baseline is never a verification report or a replay input.
pub fn compact_baseline(
    mut card: VerificationScorecard,
) -> Result<VerificationScorecard, GateError> {
    if card.rust_profiles.is_empty() {
        return Err(invalid("cannot compact a non-Rust scorecard"));
    }
    for profile in card.rust_profiles.values_mut() {
        if profile.targets.is_empty()
            || profile.targets.len() != profile.target_count
            || canonical_json_sha256(&profile.targets)? != profile.targets_sha256
        {
            return Err(invalid("incomplete Rust scorecard"));
        }
        profile.targets.clear();
    }
    card.fingerprint.clear();
    card.fingerprint = canonical_json_sha256(&card)?;
    Ok(card)
}

pub fn validate_baseline(card: &mut VerificationScorecard) -> Result<(), GateError> {
    if card.rust_profiles.is_empty() {
        return Err(invalid("Rust comparison requires per-profile baselines"));
    }
    let seal = std::mem::take(&mut card.fingerprint);
    let digest = canonical_json_sha256(&*card);
    card.fingerprint = seal;
    if digest? != card.fingerprint {
        return Err(invalid("wrong baseline fingerprint"));
    }
    for profile in card.rust_profiles.values() {
        let s = &profile.specifications;
        if s.total_targets != profile.target_count
            || s.deleted_compile_time != 0
            || s.concrete_functional
                .checked_add(s.opaque_placeholder)
                .and_then(|n| n.checked_add(s.throws_or_decl_only))
                .and_then(|n| n.checked_add(s.pending))
                != Some(profile.target_count)
            || profile.target_count == 0
            || !contracts_schema::is_valid_sha256_hex(&profile.targets_sha256)
            || !contracts_schema::is_valid_sha256_hex(&profile.receipt_sha256)
            || (!profile.targets.is_empty()
                && (profile.target_count != profile.targets.len()
                    || canonical_json_sha256(&profile.targets)? != profile.targets_sha256))
            || profile.counts.entries().iter().any(|(_, c)| {
                c.proved
                    .checked_add(c.conditional)
                    .and_then(|n| n.checked_add(c.outstanding))
                    != Some(profile.target_count)
            })
        {
            return Err(invalid("invalid baseline denominator or inventory"));
        }
    }
    Ok(())
}

pub(super) fn render(card: &VerificationScorecard) -> String {
    let mut out = String::new();
    for (name, profile) in &card.rust_profiles {
        let _ = writeln!(
            out,
            "\nRust profile {name} ({} targets)\n",
            profile.targets.len()
        );
        let _ = writeln!(
            out,
            "Dimension | Proved | Conditional | Outstanding\n--- | ---: | ---: | ---:"
        );
        let c = &profile.counts;
        for (label, count) in c.entries() {
            let _ = writeln!(
                out,
                "{label} | {} | {} | {}",
                count.proved, count.conditional, count.outstanding
            );
        }
        let s = &profile.specifications;
        let _ = writeln!(out, "\nCompiler declarations include {} postconditions, {} placeholders, {} unwind-only and {} pending targets.",
            s.concrete_functional, s.opaque_placeholder, s.throws_or_decl_only, s.pending);
        let deps = &profile.dependencies;
        let _ = writeln!(out,
            "\nWorkspace calls and drops have {} unconditional safety proofs, {} outstanding obligations and {} provider mismatches. {} edges have no matching workspace definition. {} targets have unresolved dispatch and {} have unresolved drop glue.",
            deps.workspace_proved, deps.workspace_outstanding, deps.provider_mismatch, deps.unclassified,
            deps.open_dispatch_targets, deps.unresolved_drop_targets);
        out.push_str("\nTarget | Safety | Functional | Progress | Adequacy | Preservation\n--- | --- | --- | --- | --- | ---\n");
        for (id, target) in &profile.targets {
            let d = &target.dimensions;
            let _ = writeln!(
                out,
                "`{}` (`{}`) | {} | {} | {}{} | {} | {}",
                target.qualified_name.replace('|', "\\|"),
                id,
                d.safety,
                d.functional,
                d.progress,
                if target.structural_termination {
                    " (CFG)"
                } else {
                    ""
                },
                d.specification_adequacy,
                d.executable_preservation
            );
        }
    }
    out
}

/// Per-profile regressions can be hidden by the minimum across profiles.
/// Check absolute counts and the exact coverage fraction independently.
pub(super) fn compare(
    current: &VerificationScorecard,
    baseline: &VerificationScorecard,
    regressions: &mut Vec<String>,
) {
    for (name, prior) in &baseline.rust_profiles {
        let Some(now) = current.rust_profiles.get(name) else {
            regressions.push(format!("missing Rust profile {name}"));
            continue;
        };
        // Removing a call also removes its proof obligation. Only an
        // increase in unresolved edges is a dependency regression.
        let a = &now.dependencies;
        let b = &prior.dependencies;
        for (label, after, before) in [
            (
                "workspace obligations",
                a.workspace_outstanding,
                b.workspace_outstanding,
            ),
            (
                "provider mismatches",
                a.provider_mismatch,
                b.provider_mismatch,
            ),
            ("unclassified dependencies", a.unclassified, b.unclassified),
            (
                "open dispatch targets",
                a.open_dispatch_targets,
                b.open_dispatch_targets,
            ),
            (
                "unresolved drop targets",
                a.unresolved_drop_targets,
                b.unresolved_drop_targets,
            ),
        ] {
            if after > before {
                regressions.push(format!("{name} {label} increased from {before} to {after}"));
            }
        }
        let before = prior.specifications.concrete_functional as u128;
        let after = now.specifications.concrete_functional as u128;
        if now.target_count < prior.target_count
            || after < before
            || after * (prior.target_count as u128) < before * (now.target_count as u128)
        {
            regressions.push(format!(
                "{name} specification coverage regressed from {before}/{} to {after}/{}",
                prior.target_count, now.target_count
            ));
        }
        for ((label, a), (_, b)) in now.counts.entries().into_iter().zip(prior.counts.entries()) {
            let before = (b.proved + b.conditional) as u128;
            let after = (a.proved + a.conditional) as u128;
            if a.proved < b.proved
                || after < before
                || after * (prior.target_count as u128) < before * (now.target_count as u128)
            {
                regressions.push(format!(
                    "{name} {label} regressed from {before}/{} ({} unconditional) to {after}/{} ({} unconditional)",
                    prior.target_count, b.proved, now.target_count, a.proved
                ));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires CONTRACTS_RUST_DEP_REPORT from a package with a benchmark and dependencies"]
    fn only_extracted_imports_count_as_dependencies() {
        let path = std::env::var_os("CONTRACTS_RUST_DEP_REPORT").unwrap();
        let mut report: VerificationReceipt =
            serde_json::from_reader(std::fs::File::open(path).unwrap()).unwrap();
        report.verify_integrity().unwrap();
        assert!(report
            .rust_builds
            .iter()
            .any(|b| { b.target.iter().any(|arg| arg == "--bench") && !b.target_ids.is_empty() }));
        let expected = report
            .rust_builds
            .iter()
            .map(|b| b.dependencies.len())
            .sum::<usize>();
        let original = serde_json::to_value(&report).unwrap();
        assert_eq!(
            imported_dependencies(std::slice::from_ref(&original)).unwrap(),
            (expected, vec![])
        );
        assert!(imported_dependencies(&[original.clone(), original]).is_err());

        let reject = |r: &mut VerificationReceipt| {
            r.receipt_sha256 = r.compute_sha256().unwrap();
            r.verify_integrity().unwrap();
            assert!(imported_dependencies(&[serde_json::to_value(r).unwrap()]).is_err());
        };
        let i = report
            .rust_builds
            .iter()
            .position(|b| !b.dependencies.is_empty())
            .unwrap();
        let dep = &mut report.rust_builds[i].dependencies[0];
        dep.target_ids.swap(0, 1);
        reject(&mut report);
        let dep = &mut report.rust_builds[i].dependencies[0];
        dep.target_ids.swap(0, 1);
        let provider = std::mem::take(&mut dep.provider);
        reject(&mut report);
        report.rust_builds[i].dependencies[0].provider = provider;
        report.rust_builds[i].dependencies.remove(0);
        reject(&mut report);
    }
}
