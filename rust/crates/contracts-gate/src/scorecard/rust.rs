//! A Rust verification report covers source obligations only. In particular,
//! its inline contracts cannot certify their own adequacy and artifact counts
//! cannot attest to preservation of a target in the executable.
pub(super) mod baseline;
pub use baseline::{compact_baseline, validate_baseline};

use super::*;
use contracts_frontend_rust::ContractMetadata;
use contracts_schema::{is_valid_sha256_hex, ProofStatus, TIER1_ASYNC_DEFAULT_PREMISES};
pub(super) use contracts_verify::rust_mir::closure::{proves_exits, supporting_lemma};
use contracts_verify::rust_mir::closure::{is_caller_premise, PRECONDITIONS};
use contracts_verify::rust_mir::delegations::{Delegations, Kind};
use contracts_verify::rust_mir::functional::StructuredObligation;
use contracts_verify::rust_mir::progress::{
    registration::{resolution::Resolution, Registration},
    CFG_RETURNS,
};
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
    pub dependencies: DependencyCounts,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Build {
    pub package: String,
    pub crate_name: String,
    pub target: Vec<String>,
    pub cargo_profile: String,
    pub target_triple: String,
    /// None for a metadata-only cargo check. Counts never grant proof credit.
    pub instance_count: Option<usize>,
    pub instances_sha256: Option<String>,
    /// Includes private pre-inline call targets and external boundaries.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub specializations: Option<InventorySummary>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub memory: Option<InventorySummary>,
    pub features: Vec<String>,
    pub no_default_features: bool,
    pub target_count: usize,
    pub source: SourceSummary,
    pub counts: Dimensions<Counts>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InventorySummary {
    pub obligations: usize,
    pub unresolved: usize,
    pub sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustTarget {
    pub compiler_sha256: String,
    pub delegations: Delegations,
    pub qualified_name: String,
    pub source_file: String,
    /// The verifier can describe several checks in one message. Keep that
    /// context separate from the reasons and assumptions of each obligation.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
    /// The primary verification domain determines the depth category.
    /// Conjuncts may additionally prove exits or frame safety.
    pub domain: VerificationDomain,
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
    /// Why this particular dimension remains outstanding.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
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

impl Obligation {
    pub fn is_error(&self) -> bool {
        matches!(
            self.status,
            ProofStatus::Violated | ProofStatus::Unsupported | ProofStatus::ToolError
        )
    }

    fn explain(&mut self, dimension: &str, missing: &str) {
        self.reason = match self.status {
            ProofStatus::Unproved => Some(missing.to_owned()),
            ProofStatus::Violated => Some(format!("{dimension} check failed")),
            ProofStatus::Unsupported => Some(format!(
                "Unsupported {} obligation",
                dimension.to_ascii_lowercase()
            )),
            ProofStatus::ToolError => Some(format!("{dimension} checker error")),
            _ => None,
        };
    }
}

impl Default for Obligation {
    fn default() -> Self {
        Self {
            applicable: true,
            status: ProofStatus::Unproved,
            reason: None,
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
    /// Premise occurrences, including scheduling requirements. One
    /// conditional obligation may depend on several independent premises.
    pub assumptions: usize,
    /// Violated, unsupported and tool-error results among outstanding rows.
    pub errors: usize,
}

impl Counts {
    /// Return the discharged numerator only for a complete, consistent
    /// accounting of a nonempty compiler inventory.
    pub fn discharged(&self, total: usize) -> Option<usize> {
        let checked = self.proved.checked_add(self.conditional)?;
        (total != 0
            && checked.checked_add(self.outstanding)? == total
            && self.errors <= self.outstanding
            && self.assumptions >= self.conditional)
            .then_some(checked)
    }

    fn record(&mut self, entry: &Obligation) {
        self.assumptions += entry.assumptions.len();
        self.errors += usize::from(entry.is_error());
        match entry.status {
            ProofStatus::Proved => self.proved += 1,
            ProofStatus::Conditional => self.conditional += 1,
            _ => self.outstanding += 1,
        }
    }
}

/// A combined source verdict can supply two dimensions, but contributes
/// only once to breadth, trust and the L1/L3 breakdown.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceSummary {
    pub proved_pure_targets: usize,
    pub conditional_tcb_targets: usize,
    pub l1_exits: usize,
    pub l1_ownership: usize,
    pub l1_source_safety: usize,
    pub tier2_protocols: usize,
}

impl SourceSummary {
    fn record(&mut self, target: &RustTarget) {
        let d = &target.dimensions;
        if d.progress.status == ProofStatus::Conditional
            && d.progress.assumptions.iter().any(|a| {
                matches!(a, Assumption::Scheduling(p) if !is_default_async_progress_premise(p))
            })
        {
            self.tier2_protocols += 1;
        }
        let status = if d.functional.status.is_discharged() {
            d.functional.status
        } else if d.safety.status.is_discharged() {
            // Conjuncts are stored by receipt hash. Their order does not
            // determine the primary proof. A supporting lemma without
            // functional credit can still have an independent exit check.
            match target.domain {
                VerificationDomain::AsyncFrameLifetime | VerificationDomain::Lifetime => {
                    self.l1_ownership += 1;
                }
                VerificationDomain::Memory | VerificationDomain::Interference => {
                    self.l1_source_safety += 1;
                }
                _ => self.l1_exits += 1,
            }
            d.safety.status
        } else {
            return;
        };
        self.proved_pure_targets += usize::from(status == ProofStatus::Proved);
        self.conditional_tcb_targets += usize::from(status == ProofStatus::Conditional);
    }
}

impl Dimensions<Counts> {
    /// Combine disjoint compiler target sets belonging to one projected
    /// feature request. Dependency proofs stay scoped to their original cell.
    pub fn include(&mut self, build: &Self) {
        for ((_, source), total) in build.entries().into_iter().zip([
            &mut self.safety, &mut self.functional, &mut self.progress,
            &mut self.specification_adequacy, &mut self.executable_preservation,
        ]) {
            total.proved += source.proved;
            total.conditional += source.conditional;
            total.outstanding += source.outstanding;
            total.assumptions += source.assumptions;
            total.errors += source.errors;
        }
    }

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
        delegations: Delegations,
        annotation: Option<&ContractMetadata>,
        structured: Option<&StructuredObligation>,
        mut registration: Option<&Registration>,
        mut resolution: Option<&Resolution>,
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
        use contracts_verify::rust_mir::progress::response;
        let response_names = response::theorems(&v.target_id);
        let mut response_proof = false;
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
            // Rebuild the exact auxiliary project from the compiler trace.
            // Neither a primary proof nor any coverage credit can come from it.
            if index > 0 && registration.is_some_and(|r| r.matches(&v.target_id, check)) {
                registration = None;
                continue;
            }
            if index > 0 && resolution.is_some_and(|r| r.matches(&v.target_id, check)) {
                resolution = None;
                continue;
            }
            if names == &[CFG_RETURNS] || names == &POLL || names == &response_names {
                response_proof = names == &response_names;
                let expected = if names == &[CFG_RETURNS] {
                    Proved
                } else {
                    Conditional
                };
                if index == 0
                    || v.progress.outcome != expected
                    || structured.is_some_and(|proof| !proof.accepts_progress(check))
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
                    if index != 0 || structured.is_some() || domain != v.domain {
                        return Err(error("mismatched supporting lemma"));
                    }
                    auxiliary = true;
                    continue;
                }
            }
            if names == &[PRECONDITIONS] {
                if index == 0 {
                    return Err(error("a call precondition cannot prove the body"));
                }
                if checked_exits {
                    dimensions
                        .safety
                        .proofs
                        .insert(check.receipt_sha256.clone(), names.clone());
                }
                continue;
            }
            // Freshly reconstructed structured obligations include the exact
            // AnTT input digest. Never identify them from a theorem prefix.
            let primary = structured.filter(|_| index == 0);
            let domain = match primary {
                Some(expected) => annotation
                    .and_then(|meta| {
                        expected.checked_domain(&v.target_id, meta, &v.active_boundaries, check)
                    })
                    .ok_or_else(|| error("mismatched structured functional evidence"))?,
                None => source_domain(names).ok_or_else(|| error("unknown source theorem"))?,
            };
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
            // Whole-trace sequence and transaction proofs check every bounds
            // failure. Other structured transfers need an independent exit proof.
            let whole_trace = primary.is_some_and(StructuredObligation::checks_exits);
            checked_exits |= whole_trace || proves_exits(&names[0]);
            if !functional_domain(domain)
                || names[0] == "obligations.source_contract"
                || whole_trace
            {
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
        if checked && resolution.is_some() {
            return Err(error("missing waker resolution proof"));
        }
        if checked && registration.is_some() {
            return Err(error("missing pending registration proof"));
        }
        if checked
            && structured.is_some_and(|s| !s.checks_exits())
            && !shown
                .iter()
                .any(|name| name.as_str() == "obligations.exits_panic_free_ok")
        {
            return Err(error("missing independent structured exit proof"));
        }
        let progress = &v.progress;
        if progress.outcome.is_discharged() == dimensions.progress.proofs.is_empty()
            || (progress.outcome == Conditional
                && if response_proof {
                    progress.premises != response::PREMISES
                } else {
                    progress.premises != TIER1_ASYNC_DEFAULT_PREMISES
                })
        {
            return Err(error("missing progress receipt or scheduling premise"));
        }
        if progress.outcome.is_discharged() {
            let applicable = annotation.and_then(|a| a.progress.as_ref());
            let expected = if response_proof {
                response::GOAL
            } else {
                "Polled"
            };
            if applicable.map_or(response_proof, |claim| {
                progress.outcome != Conditional
                    || claim.eventually != expected
                    || claim.assumes != progress.premises
            }) {
                return Err(error("progress proof does not match the declared goal"));
            }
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
        // Derive reasons only after checking and assigning the receipts.
        // A failed postcondition alone leaves exit safety open.
        dimensions.safety.explain(
            "Safety",
            if annotation.is_none() {
                "No contract annotation"
            } else {
                "No checked exit proof"
            },
        );
        dimensions.functional.explain(
            "Functional",
            match specification {
                Specification::Pending => "No contract annotation",
                Specification::Placeholder | Specification::Unwind => "No nontrivial postcondition",
                Specification::Postcondition if auxiliary => {
                    "The supporting lemma does not prove the postcondition"
                }
                Specification::Postcondition => "No checked postcondition proof",
            },
        );
        dimensions
            .progress
            .explain("Progress", "No independent progress proof");
        dimensions.specification_adequacy.explain(
            "Specification adequacy",
            "No independently approved requirement evidence",
        );
        dimensions.executable_preservation.explain(
            "Executable preservation",
            "No checked source-to-executable proof",
        );
        Ok(Self {
            compiler_sha256,
            delegations,
            qualified_name: v.qualified_name.clone(),
            source_file: v.source_file.clone(),
            domain: v.domain,
            diagnostic: v
                .diagnostic
                .as_ref()
                .filter(|s| !s.trim().is_empty())
                .cloned(),
            specification,
            dimensions,
        })
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DependencyCounts {
    pub sites: usize,
    pub cleanup_sites: usize,
    pub closure_sites: usize,
    pub shim_sites: usize,
    pub workspace_proved: usize,
    pub workspace_outstanding: usize,
    pub provider_mismatch: usize,
    pub unclassified: usize,
    pub open_dispatch_targets: usize,
    pub unresolved_drop_targets: usize,
}

// Public API callers outside this build are a separate obligation. Count
// this particular invocation only if its caller proved the actual arguments.
fn proved_call(caller: &Obligation, callee: &Obligation, arguments: bool) -> bool {
    caller.status == ProofStatus::Proved
        && (callee.status == ProofStatus::Proved
            || (callee.status == ProofStatus::Conditional
                && matches!(callee.assumptions.as_slice(), [Assumption::Boundary(b)] if is_caller_premise(b))
                && arguments
                && caller.proofs.values().any(|names| names == &[PRECONDITIONS])))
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
        for site in &d.sites {
            counts.sites += 1;
            counts.cleanup_sites += usize::from(site.cleanup);
            counts.closure_sites += usize::from(site.kind == Kind::Closure);
            counts.shim_sites += usize::from(matches!(site.kind, Kind::Glue | Kind::Once));
            if !matches!(site.kind, Kind::Call | Kind::Destructor) {
                continue;
            }
            let (Some(id), Some(provider)) = (&site.callee, &site.provider) else {
                return Err(invalid("missing dependency identity"));
            };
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
                Some(dep) if proved_call(
                    &target.dimensions.safety,
                    &dep.dimensions.safety,
                    site.arguments_sha256.as_deref().is_some_and(is_valid_sha256_hex),
                ) => {
                    counts.workspace_proved += 1
                }
                Some(_) => counts.workspace_outstanding += 1,
            }
        }
    }
    Ok(counts)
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
    /// Physical invocation totals in the matching compiler inventory order.
    pub build_counts: Vec<Dimensions<Counts>>,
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
        let mut build_counts = Vec::new();
        for build in cell {
            let mut build_totals = Dimensions::default();
            let n = build.target_ids.len();
            if !build.dependencies.is_empty()
                || n == 0
                || build.delegations.len() != n
                || build.annotations.len() != n
                || build.structured.len() != n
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
                    build.structured[i].as_ref(),
                    build.registrations.get(id),
                    build.resolutions.get(id),
                )?;
                if let Some(ub) = annotation.and_then(|a| a.unsafe_boundary.as_ref()) {
                    unsafe_assumptions.insert(id.clone(), ub.id.clone());
                }
                counts.record(&row.dimensions);
                build_totals.record(&row.dimensions);
                row.specification.record(&mut specifications);
                targets.insert(id.clone(), row);
            }
            build_counts.push(build_totals);
        }
        result.push(FeatureCoverage {
            request,
            build_counts,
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
    let mut crates = BTreeMap::<String, (usize, usize)>::new();
    let mut imports = BTreeSet::new();
    let mut separate = BTreeSet::new();
    let mut receipts = BTreeSet::new();
    let mut failed = Vec::new();
    for value in reports {
        let report = VerificationReceipt::deserialize(value)?;
        report
            .verify_integrity()
            .map_err(|e| invalid(e.to_string()))?;
        if !receipts.insert(report.receipt_sha256.clone()) {
            return Err(invalid(format!(
                "duplicate Rust dependency report {}",
                report.receipt_sha256
            )));
        }
        if report.tool_error_count != 0
            || report.verdicts.iter().any(|v| {
                v.proof_status.is_declaration_discharged()
                    || v.progress.outcome == ProofStatus::ToolError
            })
        {
            return Err(invalid(format!(
                "invalid Rust dependency verdict in {}",
                report.receipt_sha256
            )));
        }
        // A failed proof is meaningful only once every report has passed the
        // inventory checks. A later integrity error takes precedence.
        if report.violated_count != 0
            || report.unproved_count != 0
            || report.unsupported_count != 0
            || report.unlowered_clause_count != 0
        {
            failed.push(report.receipt_sha256);
        }
        let mut names = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let loaded: BTreeSet<_> = report.rust_builds.iter()
            .flat_map(|build| build.resolved_providers.iter().map(|(name, _)| name.clone()))
            .collect();
        let mut verdicts = report.verdicts.iter();
        let mut consume = |ids: &[String]| -> Result<(usize, usize), GateError> {
            let mut conditional = 0;
            let mut outstanding = 0;
            for id in ids {
                let v = verdicts
                    .next()
                    .ok_or_else(|| invalid("missing Cargo verdict"))?;
                if id.trim().is_empty() || *id != v.target_id || !seen.insert(id.clone()) {
                    return Err(invalid("mismatched or repeated Cargo target"));
                }
                match v.proof_status {
                    ProofStatus::Proved => {}
                    ProofStatus::Conditional => conditional += 1,
                    _ => outstanding += 1,
                }
            }
            Ok((conditional, outstanding))
        };
        for build in report.rust_builds {
            if build.feature_selection.is_some()
                || !contracts_schema::is_valid_sha256_hex(&build.compiler_sha256)
                || build.target_ids.len() != build.annotations.len()
                || build.target_ids.len() != build.delegations.len()
                || build.target_ids.len() != build.structured.len()
            {
                return Err(invalid("incomplete dependency parent build"));
            }
            consume(&build.target_ids)?;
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
                if dep.compiled_only {
                    if build.cargo_check || dep.instance_ids.is_none()
                        || loaded.contains(&dep.crate_name)
                    {
                        return Err(invalid(format!(
                            "invalid compiled-only provider {} for {}", dep.provider, dep.crate_name
                        )));
                    }
                    let (conditional, _) = consume(&dep.target_ids)?;
                    if conditional != 0 {
                        separate.insert(format!(
                            "{} (compiled only, {conditional} conditional, provider {})",
                            dep.crate_name, dep.provider
                        ));
                    }
                    continue;
                }
                if !build
                    .resolved_providers
                    .contains(&(dep.crate_name.clone(), dep.provider.clone()))
                    || !imports.insert((
                        build.profile.clone(),
                        build.compiler_sha256.clone(),
                        dep.crate_name.clone(),
                        dep.provider.clone(),
                    ))
                {
                    return Err(invalid(format!(
                        "unresolved or repeated provider {} for dependency {} in {} {:?}",
                        dep.provider, dep.crate_name, build.package, build.target
                    )));
                }
                // A crate contributes once and only when every imported
                // provider in every requested build is unconditional.
                let (conditional, outstanding) = consume(&dep.target_ids)?;
                let totals = crates.entry(dep.crate_name).or_default();
                totals.0 += conditional;
                totals.1 += outstanding;
            }
        }
        if names.is_empty() || verdicts.next().is_some() {
            return Err(invalid("missing or unmatched dependency inventory"));
        }
    }
    if !failed.is_empty() {
        return Err(GateError::FailedRustDependencyProofs(failed));
    }
    let verified = crates.values().filter(|n| **n == (0, 0)).count();
    let residual = crates
        .into_iter()
        .filter(|(_, counts)| *counts != (0, 0))
        .map(|(name, (conditional, outstanding))| {
            format!("{name} ({conditional} conditional, {outstanding} outstanding)")
        })
        .chain(separate)
        .collect();
    Ok((verified, residual))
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
            if build.feature_selection.is_some()
                || !build.dependencies.is_empty()
                || build.delegations.len() != build.target_ids.len()
                || build.target_triple.trim().is_empty()
                || build.cargo_check != build.instance_ids.is_none()
                || (build.cargo_check && (build.specializations.is_some() || build.memory.is_some()))
                || build.profile != *name
                || build.cargo_profile.trim().is_empty()
                || build.package.trim().is_empty()
                || build.crate_name.trim().is_empty()
                || build.target.is_empty()
                || build.annotations.len() != build.target_ids.len()
                || build.structured.len() != build.target_ids.len()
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
                target_triple: build.target_triple.clone(),
                instance_count: build.instance_ids.as_ref().map(Vec::len),
                memory: match &build.memory {
                    Some(report) => Some(InventorySummary {
                        obligations: report.obligations.len() + report.unbound_instances.len() + report.external_definitions.len(),
                        unresolved: report.unresolved(),
                        sha256: canonical_json_sha256(report)?,
                    }),
                    None => None,
                },
                specializations: match &build.specializations {
                    Some(report) => Some(InventorySummary {
                        obligations: report.obligations.len() + report.compiler.external.len(),
                        unresolved: report.unresolved(),
                        sha256: canonical_json_sha256(report)?,
                    }),
                    None => None,
                },
                instances_sha256: build
                    .instance_ids
                    .as_ref()
                    .map(canonical_json_sha256)
                    .transpose()?,
                features: build.features.clone(),
                no_default_features: build.no_default_features,
                target_count: build.target_ids.len(),
                source: SourceSummary::default(),
                counts: Dimensions::default(),
            };
            if builds
                .insert(build.compiler_sha256.clone(), summary)
                .is_some()
            {
                return Err(invalid(format!("duplicate compiler digest in {name}")));
            }
            for (i, id) in build.target_ids.iter().enumerate() {
                if id.trim().is_empty()
                    || inventory
                        .insert(
                            id,
                            (
                                &build.compiler_sha256,
                                &build.delegations[i],
                                build.annotations[i].as_ref(),
                                build.structured[i].as_ref(),
                                build.registrations.get(id),
                                build.resolutions.get(id),
                            ),
                        )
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
            let (digest, links, annotation, structured, registration, resolution) =
                inventory.remove(&verdict.target_id).ok_or_else(|| {
                    invalid(format!(
                        "unmatched or duplicate target {} in {name}",
                        verdict.target_id
                    ))
                })?;
            let target = RustTarget::read(
                verdict,
                digest.clone(),
                links.clone(),
                annotation,
                structured,
                registration,
                resolution,
            )?;
            target.specification.record(&mut specifications);
            counts.record(&target.dimensions);
            let build = builds.get_mut(digest).unwrap();
            build.counts.record(&target.dimensions);
            build.source.record(&target);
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
                dependencies: dependencies(&targets)?,
                builds,
                targets,
                counts,
                specifications,
            },
        );
    }
    Ok(result)
}

// Both text formats use Markdown tables. Keep verifier text on one line,
// including when a diagnostic contains a source excerpt or a rustc message.
fn cell(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    for ch in value.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '\\' | '|' | '`' | '*' | '[' | ']' | '~' => {
                out.push('\\');
                out.push(ch);
            }
            ch if ch.is_control() => out.push(' '),
            ch => out.push(ch),
        }
    }
    out
}

fn inline(value: &str) -> String {
    if value.contains('`') || value.chars().any(char::is_control) {
        cell(value)
    } else {
        format!("`{value}`")
    }
}

fn render_counts(out: &mut String, counts: &Dimensions<Counts>) {
    out.push_str("Dimension | Proved | Conditional | Outstanding | Assumptions | Errors\n--- | ---: | ---: | ---: | ---: | ---:\n");
    for (label, count) in counts.entries() {
        let _ = writeln!(
            out,
            "{label} | {} | {} | {} | {} | {}",
            count.proved, count.conditional, count.outstanding, count.assumptions, count.errors
        );
    }
}

pub(super) fn render(card: &VerificationScorecard) -> String {
    let mut out = String::new();
    for (name, profile) in &card.rust_profiles {
        let _ = writeln!(
            out,
            "\nRust profile {} ({} targets)\n\nReceipt `{}`\n",
            cell(name),
            profile.target_count,
            profile.receipt_sha256
        );
        render_counts(&mut out, &profile.counts);
        let deps = &profile.dependencies;
        let _ = writeln!(out,
            "\nThe compiler recorded {} call and drop sites, including {} cleanup sites, {} closure invocations and {} shim invocations.",
            deps.sites, deps.cleanup_sites, deps.closure_sites, deps.shim_sites);
        let _ = writeln!(out,
            "\nWorkspace calls and drops have {} unconditional safety proofs, {} outstanding obligations and {} provider mismatches. {} edges have no matching workspace definition. {} targets have unresolved dispatch and {} have unresolved drop glue.",
            deps.workspace_proved, deps.workspace_outstanding, deps.provider_mismatch, deps.unclassified,
            deps.open_dispatch_targets, deps.unresolved_drop_targets);

        for (digest, build) in &profile.builds {
            let invocation = format!(
                "{} {} {}",
                build.package,
                build.target.join(" "),
                build.cargo_profile
            );
            let _ = writeln!(
                out,
                "\nBuild `{digest}` ({} targets)\n\n{} for crate {}, features {}, default features {}\n",
                build.target_count,
                inline(&invocation),
                inline(&build.crate_name),
                inline(&build.features.join(",")),
                !build.no_default_features
            );
            render_counts(&mut out, &build.counts);
        }
        for (id, target) in &profile.targets {
            let _ = writeln!(
                out,
                "\n{} ({}, {})\n\nCompiler digest `{}`\n",
                inline(&target.qualified_name),
                inline(id),
                cell(&target.source_file),
                target.compiler_sha256
            );
            if let Some(message) = &target.diagnostic {
                let _ = writeln!(out, "**Target diagnostic** {}\n", cell(message));
            }
            out.push_str("Dimension | Applicable | Status | Assumptions | Proofs | Reason\n--- | --- | --- | --- | --- | ---\n");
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
                    .join(", ");
                let proofs = entry
                    .proofs
                    .iter()
                    .map(|(digest, names)| format!("`{digest}` ({})", cell(&names.join(", "))))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(
                    out,
                    "{label} | {} | {} | {} | {proofs} | {}",
                    entry.applicable,
                    entry.status,
                    cell(&assumptions),
                    cell(entry.reason.as_deref().unwrap_or_default())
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
        // The compiler digest itself changes between build and check. Match
        // Cargo targets by package and selector before comparing availability.
        let compiled = now
            .builds
            .values()
            .filter(|b| b.instance_count.is_some())
            .map(|b| (&b.package, &b.target))
            .collect::<BTreeSet<_>>();
        for build in prior.builds.values() {
            if let Some(before) = &build.memory {
                let after = now.builds.values()
                    .find(|b| b.package == build.package && b.target == build.target)
                    .and_then(|b| b.memory.as_ref());
                if after.is_none_or(|current| current.unresolved > before.unresolved) {
                    regressions.push(format!(
                        "{name} {} {} lost memory coverage", build.package, build.target.join(" ")
                    ));
                }
            }
            if let Some(before) = &build.specializations {
                let after = now
                    .builds
                    .values()
                    .find(|b| b.package == build.package && b.target == build.target)
                    .and_then(|b| b.specializations.as_ref());
                if after.is_none_or(|current| {
                    current.unresolved > before.unresolved
                        || (before.obligations > 0 && current.obligations == 0)
                }) {
                    regressions.push(format!(
                        "{name} {} {} lost specialization coverage",
                        build.package,
                        build.target.join(" ")
                    ));
                }
            }
            if build.instance_count.is_some()
                && !compiled.contains(&(&build.package, &build.target))
            {
                regressions.push(format!(
                    "{name} {} {} lost its codegen instance inventory",
                    build.package,
                    build.target.join(" ")
                ));
            }
        }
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
    fn verifier_text_stays_inside_one_table_cell() {
        assert_eq!(
            cell("a|b\r\n[peek](file) <T> & `q`\\|\t*"),
            r#"a\|b  \[peek\](file) &lt;T&gt; &amp; \`q\`\\\| \*"#
        );
    }

    #[test]
    fn an_error_reports_the_affected_check_instead_of_a_missing_proof() {
        for (status, reason) in [
            (ProofStatus::Violated, "Progress check failed"),
            (ProofStatus::Unsupported, "Unsupported progress obligation"),
            (ProofStatus::ToolError, "Progress checker error"),
        ] {
            let mut entry = Obligation {
                status,
                ..Obligation::default()
            };
            entry.explain("Progress", "No independent progress proof");
            assert_eq!(entry.reason.as_deref(), Some(reason));
        }
    }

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
        assert_eq!(domain(&["obligations.collection_buffer_window_ok"]), None);
        assert_eq!(domain(&["obligations.map_put_frame_ok"]), None);
        assert_eq!(domain(&["obligations.sequence_forged"]), None);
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
