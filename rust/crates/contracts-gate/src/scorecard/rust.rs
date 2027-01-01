//! A Rust verification report covers source obligations only. In particular,
//! its inline contracts cannot certify their own adequacy and artifact counts
//! cannot attest to preservation of a target in the executable.
mod baseline;
pub use baseline::{compact_baseline, validate_baseline};

use super::*;
use contracts_frontend_rust::ContractMetadata;
use contracts_schema::{is_valid_sha256_hex, ProofStatus, TIER1_ASYNC_DEFAULT_PREMISES};
use contracts_verify::rust_mir::progress::CFG_RETURNS;
use contracts_verify::{ActiveBoundary, TargetVerdict, VerificationDomain, VerificationReceipt};
use std::fmt::Write;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustProfile {
    pub receipt_sha256: String,
    pub target_count: usize,
    pub targets_sha256: String,
    /// Per-compiler-invocation totals indexed by the compiler evidence digest.
    pub builds: BTreeMap<String, Build>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub targets: BTreeMap<String, RustTarget>,
    pub counts: Dimensions<Counts>,
    pub specifications: SpecRichnessSummary,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Build {
    pub package: String,
    pub crate_name: String,
    pub target: Vec<String>,
    pub cargo_profile: String,
    pub features: Vec<String>,
    pub no_default_features: bool,
    pub target_count: usize,
    pub counts: Dimensions<Counts>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustTarget {
    pub compiler_sha256: String,
    pub qualified_name: String,
    pub source_file: String,
    pub specification: Specification,
    pub dimensions: Dimensions<Obligation>,
}

/// Every live definition is in scope for each dimension. Source reports
/// currently carry no checked exemption, including for unannotated bodies.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Obligation {
    pub applicable: bool,
    pub status: ProofStatus,
    pub assumptions: Vec<Assumption>,
    /// Only the kernel receipts and theorems used by this obligation.
    pub proofs: BTreeMap<String, Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Assumption {
    Boundary(ActiveBoundary),
    Scheduling(String),
}

impl Default for Obligation {
    fn default() -> Self {
        Self {
            applicable: true,
            status: ProofStatus::Unproved,
            assumptions: Vec::new(),
            proofs: BTreeMap::new(),
        }
    }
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

impl<T> Dimensions<T> {
    fn entries(&self) -> [(&'static str, &T); 5] {
        [
            ("Safety", &self.safety),
            ("Functional", &self.functional),
            ("Progress", &self.progress),
            ("Specification adequacy", &self.specification_adequacy),
            ("Executable preservation", &self.executable_preservation),
        ]
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Counts {
    pub proved: usize,
    pub conditional: usize,
    pub outstanding: usize,
}

impl Counts {
    fn record(&mut self, entry: &Obligation) {
        match entry.status {
            ProofStatus::Proved => self.proved += 1,
            ProofStatus::Conditional => self.conditional += 1,
            _ => self.outstanding += 1,
        }
    }
}

impl Dimensions<Counts> {
    fn record(&mut self, row: &Dimensions<Obligation>) {
        self.safety.record(&row.safety);
        self.functional.record(&row.functional);
        self.progress.record(&row.progress);
        self.specification_adequacy
            .record(&row.specification_adequacy);
        self.executable_preservation
            .record(&row.executable_preservation);
    }
}

/// The declaration, its verification, and its adequacy are separate facts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Specification {
    Pending,
    Unwind,
    Placeholder,
    Postcondition,
}

impl Specification {
    fn read(annotation: Option<&ContractMetadata>) -> Self {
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

fn invalid(reason: impl Into<String>) -> GateError {
    GateError::Integrity(format!(
        "invalid Rust scorecard evidence: {}",
        reason.into()
    ))
}

const POLL: [&str; 3] = [
    "obligations.progress_leads_ok",
    "obligations.omission_refutes_progress",
    "obligations.missing_poll_refutes_progress",
];

/// These lowerings only establish a library property, or assume the
/// generic law to specialize. They do not relate the extracted body's
/// result or state change to its declared postcondition.
pub(super) fn supporting_lemma(name: &str) -> Option<VerificationDomain> {
    use VerificationDomain::*;
    Some(match name {
        "obligations.stateful_delta_err_rollback_ok"
        | "obligations.stateful_delta_ok_exhausted_ok"
        | "obligations.stateful_delta_err_preserves_field_ok"
        | "obligations.stateful_delta_backoff_growth_ok" => Structured,
        "obligations.specialization_ok" => Specialization,
        "obligations.codec_roundtrip_ok" | "obligations.codec_tagged_roundtrip_ok" => Scalar,
        "obligations.collection_buffer_window_ok"
        | "obligations.map_merge_ok"
        | "obligations.map_put_frame_ok"
        | "obligations.set_union_ok"
        | "obligations.set_insert_frame_ok" => Collections,
        _ => return None,
    })
}

pub(super) fn proves_exits(name: &str) -> bool {
    matches!(
        name,
        "obligations.source_contract"
            | "obligations.exits_panic_free_ok"
            | "obligations.exits_unwind_safe_ok"
            | "obligations.mem_forget_replacement_cleanup_ok"
            | "obligations.u3_unsafe_boundary_ok"
            | "obligations.u2_covariant_erasure_ok"
            | "obligations.u2_hrtb_mut_reborrow_ok"
    )
}

/// Match a complete kernel check to the domain of the corresponding MIR
/// lowering. A field transfer batch proves each indexed projection in order.
fn source_domain(theorems: &[String]) -> Option<VerificationDomain> {
    use VerificationDomain::*;
    if theorems
        == [
            "obligations.source_contract",
            "obligations.precondition_witness",
        ]
    {
        return Some(Scalar);
    }
    if !theorems.is_empty()
        && theorems
            .iter()
            .enumerate()
            .all(|(index, name)| *name == format!("obligations.mir_field_transfer_{index}"))
    {
        return Some(Structured);
    }
    let [name] = theorems else { return None };
    Some(match name.as_str() {
        "obligations.source_contract" | "obligations.guarded_spec_ok" => Scalar,
        "obligations.tagged_ctor_ok" | "obligations.guarded_tag" => Structured,
        "obligations.exits_panic_free_ok"
        | "obligations.exits_unwind_safe_ok"
        | "obligations.mem_forget_replacement_cleanup_ok"
        | "obligations.u3_unsafe_boundary_ok" => Exits,
        "obligations.u2_covariant_erasure_ok"
        | "obligations.u2_hrtb_mut_reborrow_ok"
        | "obligations.reader_paths_safety_ok" => Memory,
        "obligations.coroutine_frame_safety_ok" => AsyncFrameLifetime,
        "obligations.sync_cfg_safety_ok" | "obligations.guarded_take_safety_ok" => Interference,
        _ => return None,
    })
}

fn functional_domain(domain: VerificationDomain) -> bool {
    use VerificationDomain::*;
    matches!(domain, Scalar | Structured | Collections | Specialization)
}

impl RustTarget {
    fn read(
        v: &TargetVerdict,
        compiler_sha256: String,
        annotation: Option<&ContractMetadata>,
    ) -> Result<Self, GateError> {
        use ProofStatus::{Conditional, Proved};
        let error = |msg: &str| invalid(format!("{}: {msg}", v.target_id));
        let specification = Specification::read(annotation);
        let mut dimensions = Dimensions::<Obligation>::default();
        let checked = matches!(v.proof_status, Proved | Conditional);
        let functional = specification == Specification::Postcondition;
        if v.domain.family() != v.family
            || v.proof_status.is_declaration_discharged()
            || v.progress.outcome.is_declaration_discharged()
            || (checked && annotation.is_none())
        {
            return Err(error("invalid source classification or missing annotation"));
        }
        if checked && functional_domain(v.domain) != functional {
            return Err(error(
                "functional domain disagrees with the compiler postcondition",
            ));
        }
        if checked
            && ((v.proof_status == Conditional) == v.active_boundaries.is_empty()
                || v.active_boundaries.iter().any(|b| {
                    b.boundary_id.trim().is_empty() || b.assumption_text.trim().is_empty()
                }))
        {
            return Err(error("missing or promoted source assumption"));
        }
        let mut shown = BTreeSet::new();
        let mut checked_exits = false;
        let mut auxiliary = false;
        for (index, check) in v
            .antt_receipt
            .iter()
            .chain(&v.conjunct_receipts)
            .enumerate()
            .filter(|_| checked)
        {
            // VerificationReceipt::verify_integrity checks both kernels and all
            // .oantt counts, the receipt seals and the absence of holes/axioms.
            let names = &check.dual_kernel.shown_theorems;
            if !check.input_digests.contains_key("src/Lib.antt")
                || names.is_empty()
                || names.iter().any(|name| !shown.insert(name))
            {
                return Err(error("missing input or repeated kernel theorem"));
            }
            if names == &[CFG_RETURNS] || names == &POLL {
                let expected = if names == &[CFG_RETURNS] {
                    Proved
                } else {
                    Conditional
                };
                if index == 0
                    || v.progress.outcome != expected
                    || !dimensions.progress.proofs.is_empty()
                {
                    return Err(error("wrong progress receipt"));
                }
                dimensions
                    .progress
                    .proofs
                    .insert(check.receipt_sha256.clone(), names.clone());
                continue;
            }
            if let [name] = names.as_slice() {
                if let Some(domain) = supporting_lemma(name) {
                    if index != 0 || domain != v.domain {
                        return Err(error("mismatched supporting lemma"));
                    }
                    auxiliary = true;
                    continue;
                }
            }
            let domain = source_domain(names).ok_or_else(|| error("unknown source theorem"))?;
            // The verifier classifies a scalar succeeds proof with a trivial
            // postcondition as exit safety after fresh annotation extraction.
            let domain = if names[0] == "obligations.source_contract"
                && specification == Specification::Placeholder
            {
                VerificationDomain::Exits
            } else {
                domain
            };
            if (index == 0 && domain != v.domain) || (index > 0 && functional_domain(domain)) {
                return Err(error(if functional_domain(v.domain) {
                    "functional claim lacks its matching source receipt"
                } else {
                    "safety claim lacks its matching source receipt"
                }));
            }
            if names == &["obligations.u3_unsafe_boundary_ok"] {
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
                                        .is_some_and(is_valid_sha256_hex)
                            })
                    });
                if !linked || v.proof_status != Conditional {
                    return Err(error("missing or promoted unsafe premise"));
                }
            }
            // A scalar source contract proves succeeds and its postcondition.
            // An isolated field or collection equation cannot discharge exits.
            checked_exits |= proves_exits(&names[0]);
            if !functional_domain(domain) || names[0] == "obligations.source_contract" {
                dimensions
                    .safety
                    .proofs
                    .insert(check.receipt_sha256.clone(), names.clone());
            }
            if functional && functional_domain(domain) {
                dimensions
                    .functional
                    .proofs
                    .insert(check.receipt_sha256.clone(), names.clone());
            }
        }
        let progress = &v.progress;
        if progress.outcome.is_discharged() == dimensions.progress.proofs.is_empty()
            || (progress.outcome == Conditional
                && !progress
                    .premises
                    .iter()
                    .map(String::as_str)
                    .eq(TIER1_ASYNC_DEFAULT_PREMISES.iter().copied()))
        {
            return Err(error("missing progress receipt or scheduling premise"));
        }
        if progress.outcome.is_discharged()
            && annotation
                .and_then(|a| a.progress.as_ref())
                .is_some_and(|claim| {
                    progress.outcome != Conditional
                        || claim.eventually != "Polled"
                        || claim.assumes != progress.premises
                })
        {
            return Err(error("progress proof does not match the declared goal"));
        }
        if !checked_exits && !dimensions.safety.proofs.is_empty() {
            return Err(error("safety claim lacks its exit proof"));
        }
        if checked && functional && !auxiliary && dimensions.functional.proofs.is_empty() {
            return Err(error("functional claim lacks a postcondition proof"));
        }
        // Shared scalar lowering exports the precondition witness as
        // auxiliary evidence, outside the source theorem list.
        shown.retain(|name| name.as_str() != "obligations.precondition_witness");
        if checked
            && (v.theorem_names.len() != shown.len()
                || v.theorem_names.iter().collect::<BTreeSet<_>>() != shown)
        {
            return Err(error("declared obligations disagree with kernel theorems"));
        }
        let source = |entry: &mut Obligation| {
            entry.status = v.proof_status;
            entry.assumptions = v
                .active_boundaries
                .iter()
                .cloned()
                .map(Assumption::Boundary)
                .collect();
        };
        if !dimensions.safety.proofs.is_empty()
            || (!checked && (!functional || !functional_domain(v.domain)))
        {
            source(&mut dimensions.safety);
        }
        if functional && functional_domain(v.domain) && !auxiliary {
            source(&mut dimensions.functional);
        }
        dimensions.progress.status = progress.outcome;
        dimensions.progress.assumptions = progress
            .premises
            .iter()
            .cloned()
            .map(Assumption::Scheduling)
            .collect();
        Ok(Self {
            compiler_sha256,
            qualified_name: v.qualified_name.clone(),
            source_file: v.source_file.clone(),
            specification,
            dimensions,
        })
    }
}

/// Join by the compiler identity. Neither the diagnostic display name nor the
/// order of the verdicts establishes membership in the build.
pub(super) fn collect(reports: &[&Value]) -> Result<BTreeMap<String, RustProfile>, GateError> {
    let mut result = BTreeMap::new();
    for report in reports {
        let receipt = VerificationReceipt::deserialize(*report)?;
        let name = &receipt
            .rust_builds
            .first()
            .ok_or_else(|| invalid("missing Cargo inventory"))?
            .profile;
        if receipt.library_manifest_sha256 != contracts_antt::embedded_manifest_sha256()
            || name.trim().is_empty()
            || receipt.verdicts.is_empty()
            || result.contains_key(name)
        {
            return Err(invalid(format!("stale, empty or repeated profile {name}")));
        }
        let mut inventory = BTreeMap::new();
        let mut seen = BTreeSet::new();
        let mut builds = BTreeMap::new();
        for build in &receipt.rust_builds {
            if build.profile != *name
                || build.cargo_profile.trim().is_empty()
                || build.package.trim().is_empty()
                || build.crate_name.trim().is_empty()
                || build.target.is_empty()
                || build.annotations.len() != build.target_ids.len()
                || build.target_ids.is_empty()
                || !is_valid_sha256_hex(&build.compiler_sha256)
                || !seen.insert((
                    &build.package,
                    &build.target,
                    &build.features,
                    build.no_default_features,
                ))
            {
                return Err(invalid(format!("invalid or duplicate build in {name}")));
            }
            let summary = Build {
                package: build.package.clone(),
                crate_name: build.crate_name.clone(),
                target: build.target.clone(),
                cargo_profile: build.cargo_profile.clone(),
                features: build.features.clone(),
                no_default_features: build.no_default_features,
                target_count: build.target_ids.len(),
                counts: Dimensions::default(),
            };
            if builds
                .insert(build.compiler_sha256.clone(), summary)
                .is_some()
            {
                return Err(invalid(format!("duplicate compiler digest in {name}")));
            }
            for (id, annotation) in build.target_ids.iter().zip(&build.annotations) {
                if id.trim().is_empty()
                    || inventory
                        .insert(id, (&build.compiler_sha256, annotation.as_ref()))
                        .is_some()
                {
                    return Err(invalid(format!(
                        "empty or duplicate compiler identity {id} in {name}"
                    )));
                }
            }
        }
        let mut targets = BTreeMap::new();
        let mut counts = Dimensions::default();
        let mut specifications = SpecRichnessSummary::default();
        for verdict in &receipt.verdicts {
            let (digest, annotation) = inventory.remove(&verdict.target_id).ok_or_else(|| {
                invalid(format!(
                    "unmatched or duplicate target {} in {name}",
                    verdict.target_id
                ))
            })?;
            let target = RustTarget::read(verdict, digest.clone(), annotation)?;
            target.specification.record(&mut specifications);
            counts.record(&target.dimensions);
            builds
                .get_mut(digest)
                .unwrap()
                .counts
                .record(&target.dimensions);
            targets.insert(verdict.target_id.clone(), target);
        }
        if let Some((id, _)) = inventory.first_key_value() {
            return Err(invalid(format!("missing verdict for {id} in {name}")));
        }
        // The verdict deserializer already checked the individual receipts.
        // Diagnose a missing obligation by target before reporting any
        // resulting mismatch in the outer counters or seal.
        receipt
            .verify_integrity()
            .map_err(|e| invalid(e.to_string()))?;
        result.insert(
            name.clone(),
            RustProfile {
                receipt_sha256: receipt.receipt_sha256,
                target_count: targets.len(),
                targets_sha256: canonical_json_sha256(&targets)?,
                builds,
                targets,
                counts,
                specifications,
            },
        );
    }
    Ok(result)
}

fn render_counts(out: &mut String, counts: &Dimensions<Counts>) {
    out.push_str("Dimension | Proved | Conditional | Outstanding\n--- | ---: | ---: | ---:\n");
    for (label, count) in counts.entries() {
        let _ = writeln!(
            out,
            "{label} | {} | {} | {}",
            count.proved, count.conditional, count.outstanding
        );
    }
}

pub(super) fn render(card: &VerificationScorecard) -> String {
    let mut out = String::new();
    for (name, profile) in &card.rust_profiles {
        let _ = writeln!(
            out,
            "\nRust profile {name} ({} targets)\n\nReceipt `{}`\n",
            profile.target_count, profile.receipt_sha256
        );
        render_counts(&mut out, &profile.counts);
        for (digest, build) in &profile.builds {
            let _ = writeln!(out,
                "\nBuild `{digest}` ({} targets)\n\n`{} {} {}` for crate `{}`, features `{}`, default features {}\n",
                build.target_count, build.package, build.target.join(" "), build.cargo_profile, build.crate_name,
                build.features.join(","), !build.no_default_features);
            render_counts(&mut out, &build.counts);
        }
        for (id, target) in &profile.targets {
            let _ = writeln!(
                out,
                "\n`{}` (`{}`, {})\n\nCompiler digest `{}`\n",
                target.qualified_name, id, target.source_file, target.compiler_sha256
            );
            out.push_str("Dimension | Applicable | Status | Assumptions | Proofs\n--- | --- | --- | --- | ---\n");
            for (label, entry) in target.dimensions.entries() {
                let assumptions = entry
                    .assumptions
                    .iter()
                    .map(|a| match a {
                        Assumption::Scheduling(s) => s.clone(),
                        Assumption::Boundary(b) => format!(
                            "{} ({}, {}) {}",
                            b.boundary_id, b.category, b.reason, b.assumption_text
                        ),
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
                    .replace('|', "\\|")
                    .replace(['\r', '\n'], " ");
                let proofs = entry
                    .proofs
                    .iter()
                    .map(|(digest, names)| format!("`{}` ({})", digest, names.join(", ")))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(
                    out,
                    "{label} | {} | {} | {assumptions} | {proofs}",
                    entry.applicable, entry.status
                );
            }
        }
    }
    out
}

/// A minimum across profiles can hide a regression confined to one build.
/// Compare both the number and fraction checked, keeping a separate floor
/// for unconditional proofs.
pub(super) fn compare(
    current: &VerificationScorecard,
    baseline: &VerificationScorecard,
    regressions: &mut Vec<String>,
) {
    if !current.rust_profiles.is_empty() && baseline.rust_profiles.is_empty() {
        regressions.push("missing Rust baseline inventory".into());
    }
    for (name, prior) in &baseline.rust_profiles {
        let Some(now) = current.rust_profiles.get(name) else {
            regressions.push(format!("missing Rust profile {name}"));
            continue;
        };
        if now.target_count < prior.target_count {
            regressions.push(format!(
                "{name} inventory decreased from {} to {}",
                prior.target_count, now.target_count
            ));
        }
        for ((label, a), (_, b)) in now.counts.entries().into_iter().zip(prior.counts.entries()) {
            let before = b.proved as u128 + b.conditional as u128;
            let after = a.proved as u128 + a.conditional as u128;
            if a.proved < b.proved
                || after < before
                || after * (prior.target_count as u128) < before * (now.target_count as u128)
            {
                regressions.push(format!(
                    "{name} {label} regressed from {before}/{} ({} unconditional) to {after}/{} ({} unconditional)",
                    prior.target_count, b.proved, now.target_count, a.proved,
                ));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn library_lemmas_cannot_discharge_method_postconditions_or_exits() {
        for name in [
            "obligations.stateful_delta_err_rollback_ok",
            "obligations.stateful_delta_ok_exhausted_ok",
            "obligations.stateful_delta_err_preserves_field_ok",
            "obligations.stateful_delta_backoff_growth_ok",
            "obligations.specialization_ok",
            "obligations.collection_buffer_window_ok",
            "obligations.map_merge_ok",
            "obligations.set_insert_frame_ok",
            "obligations.codec_roundtrip_ok",
        ] {
            assert!(supporting_lemma(name).is_some());
            assert_eq!(source_domain(&[name.into()]), None);
            assert!(!proves_exits(name));
        }
    }

    #[test]
    fn only_complete_theorem_groups_match_lowerings() {
        let domain = |names: &[&str]| {
            source_domain(&names.iter().map(|s| s.to_string()).collect::<Vec<_>>())
        };
        assert_eq!(domain(&[]), None);
        assert_eq!(domain(&POLL), None);
        assert_eq!(domain(&[CFG_RETURNS]), None);
        assert_eq!(
            domain(&["obligations.exits_panic_free_ok"]),
            Some(VerificationDomain::Exits)
        );
        assert_eq!(
            domain(&[
                "obligations.exits_panic_free_ok",
                "obligations.source_contract"
            ]),
            None
        );
        assert_eq!(
            domain(&[
                "obligations.mir_field_transfer_0",
                "obligations.mir_field_transfer_1"
            ]),
            Some(VerificationDomain::Structured)
        );
        assert_eq!(domain(&["obligations.mir_field_transfer_1"]), None);
        assert_eq!(domain(&["obligations.mir_field_transfer_0_extra"]), None);
    }
}
