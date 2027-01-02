//! Keep the live verifier result separate from user-supplied JSON reports.
use super::*;
use contracts_verify::rust_mir::source::LibraryReplay;
use contracts_verify::TargetVerdict;
use std::collections::BTreeSet;

#[derive(Debug, Clone)]
pub(super) struct LiveProofs {
    pub(super) scalars: crate::expectations::rust_boolean::Units,
    inventory: String,
    registry: String,
    profiles: String,
    termination: BTreeMap<String, BTreeSet<String>>,
    pub(super) observations: RustObservations,
    pub(super) interfaces: BTreeMap<String, ProfileInterfaces>,
    pub(super) nested: BTreeMap<String, BTreeMap<String, NestedBody>>,
}

// The theorem name is shared by every synchronous function. Check its
// generated graph against this exact definition before admitting a response.
fn scalar_termination(
    unit: &contracts_frontend_rust::SharedVerificationUnit,
    verdict: &TargetVerdict,
) -> Option<String> {
    let input = unit
        .lifetime_extensions
        .get("rustc_returns_sha256")?
        .as_str()?;
    let receipt = verdict.conjunct_receipts.iter().find(|r| {
        r.dual_kernel.terminal_passed
            && r.dual_kernel.shown_theorems == ["obligations.mir_cfg_returns"]
            && r.input_digests
                .get("src/Lib.antt")
                .is_some_and(|digest| digest == input)
    })?;
    Some(receipt.receipt_sha256.clone())
}

impl CoverageGateRequest {
    pub fn assess_rust_expectations(
        &self,
        stage: crate::expectations::Stage,
    ) -> Result<crate::expectations::Assessment, String> {
        let live = self
            .live_rust
            .as_ref()
            .ok_or("requires fresh Rust library replay")?;
        let path =
            resolve_boundary_registry_path(&self.repo_root, self.boundary_registry_path.as_deref())
                .map_err(|e| e.to_string())?;
        let (registry, _) = load_registry(&path, &self.repo_root, self.validate_boundary_paths)
            .map_err(|e| e.to_string())?;
        live.check(self, &registry, self.rust_coverage_report.as_ref())
            .map_err(|e| e.to_string())?;
        crate::expectations::assess_inputs(
            &self.repo_root,
            &self.declared_profiles,
            self.expectation_baseline.as_deref(),
            stage,
            &self.expectation_databases,
            &self.expectation_flags,
            Some(&live.scalars),
        )
    }

    /// Install the result of a fresh in-process verification. No deserialized
    /// gate input or receipt can construct a LibraryReplay.
    pub fn install_rust_replays(
        &mut self,
        inventory: WorkspaceCoverageReport,
        proofs: Vec<LibraryReplay>,
    ) -> Result<(), GateError> {
        if self.profile_reports.is_some()
            || self.boundary_report.is_some()
            || self.incremental_bundle.is_some()
            || self.clean_reference_bundle.is_some()
        {
            return Err(GateError::InvalidInput(
                "cannot combine live Rust proofs with other reports".into(),
            ));
        }
        let path = resolve_boundary_registry_path(
            &self.repo_root,
            self.boundary_registry_path.as_deref(),
        )?;
        let (registry, _) = load_registry(&path, &self.repo_root, self.validate_boundary_paths)?;
        let registry_digest = canonical_json_sha256(&registry)?;
        let mut profiles = Vec::new();
        let mut scalars = BTreeMap::new();
        let mut termination = BTreeMap::new();
        let mut observations = BTreeMap::new();
        let mut interfaces = BTreeMap::new();
        let mut nested = BTreeMap::new();
        for proof in proofs {
            let receipt = proof.receipt();
            receipt
                .verify_integrity()
                .map_err(|e| GateError::Integrity(e.to_string()))?;
            let pid = &receipt.profile;
            let config = self
                .declared_profiles
                .get(pid)
                .ok_or_else(|| GateError::Integrity(format!("unrequested replay profile {pid}")))?;
            if termination.contains_key(pid)
                || receipt.verdicts.is_empty()
                || proof.registry_sha256() != registry_digest
            {
                return Err(GateError::Integrity(format!(
                    "invalid Rust replay for {pid}"
                )));
            }
            let mut definitions = crate::expectations::rust_boolean::LiveDefinitions {
                inventory: inventory.fingerprint.clone(),
                ..Default::default()
            };
            let mut functions = Vec::new();
            let mut terminating = BTreeSet::new();
            for verdict in &receipt.verdicts {
                let observed = (
                    verdict.qualified_name.clone(),
                    verdict.source_file.clone(),
                    verdict.proof_status,
                );
                if definitions
                    .targets
                    .insert(verdict.target_id.clone(), observed)
                    .is_some()
                {
                    return Err(GateError::Integrity(format!(
                        "duplicate Rust target {}",
                        verdict.target_id
                    )));
                }
                if verdict.proof_status.is_discharged()
                    && !verdict.antt_receipt.as_ref().is_some_and(|r| {
                        r.dual_kernel.terminal_passed && !r.allow_axioms_used && !r.allow_holes_used
                    })
                {
                    return Err(GateError::Integrity(format!(
                        "missing dual-kernel evidence for {}",
                        verdict.target_id
                    )));
                }
                if verdict.progress.outcome == ProofStatus::Proved
                    && verdict.progress.premises.is_empty()
                    && !verdict.progress.discharged_by_safety
                    && matches!(
                        verdict.proof_status,
                        ProofStatus::Proved | ProofStatus::Conditional
                    )
                {
                    terminating.insert(verdict.target_id.clone());
                }
                if verdict.annotation_status == AnnotationStatus::Ready
                    && matches!(
                        verdict.proof_status,
                        ProofStatus::Proved | ProofStatus::Conditional
                    )
                    && verdict.unlowered_clause_count == 0
                {
                    if let Some(unit) = proof.scalar_units().get(&verdict.target_id) {
                        if unit.qualified_name != verdict.qualified_name
                            || unit.source.begin.file != verdict.source_file
                        {
                            return Err(GateError::Integrity(
                                "Rust scalar identity mismatch".into(),
                            ));
                        }
                        definitions.scalars.insert(
                            verdict.target_id.clone(),
                            crate::expectations::rust_boolean::LiveScalar {
                                unit: unit.clone(),
                                status: verdict.proof_status,
                                termination: if terminating.contains(&verdict.target_id) {
                                    scalar_termination(unit, verdict)
                                } else {
                                    None
                                },
                            },
                        );
                    } else if let Some(tx) = proof
                        .transaction(&verdict.target_id)
                        .filter(|tx| tx.checked(verdict))
                    {
                        definitions
                            .transactions
                            .insert(verdict.target_id.clone(), tx.clone());
                    }
                }
                functions.push(project(verdict, &registry));
            }
            let owners: BTreeSet<_> = functions
                .iter()
                .filter(|t| {
                    t.annotation_status == AnnotationStatus::Ready
                        && matches!(
                            t.proof_status,
                            ProofStatus::Proved | ProofStatus::Conditional
                        )
                })
                .map(|t| t.target_id.as_str())
                .collect();
            // A later call-graph failure invalidates even a successful
            // local exit check. Such a child stays an outstanding target.
            let mut children = BTreeMap::new();
            for (id, child) in proof.nested_bodies() {
                if !owners.contains(child.owner.as_str()) {
                    continue;
                }
                if !proof
                    .nested_certificates()
                    .get(&child.owner)
                    .is_some_and(|cert| cert.receipt_sha256 == child.exit_receipt_sha256)
                {
                    return Err(GateError::Integrity(format!(
                        "missing exit certificate for {id}"
                    )));
                }
                children.insert(id.clone(), child.clone());
            }
            let coverage = match_rust_coverage_profile(&inventory, pid, Some(config))
                .ok_or_else(|| GateError::Integrity(format!("missing Rust profile {pid}")))?;
            let (items, slots) = declarations(coverage, &registry, &owners, &proof)?;
            observations.insert(pid.clone(), items);
            interfaces.insert(pid.clone(), slots);
            scalars.insert(pid.clone(), definitions);
            nested.insert(pid.clone(), children);
            termination.insert(pid.clone(), terminating);
            profiles.push(ProfileReportInput {
                id: pid.clone(),
                status: "checked".into(),
                std: None,
                mode: None,
                configuration: Some(serde_json::to_value(config)?),
                configuration_fingerprint: None,
                source_revision: inventory.source_revision.clone(),
                source_dirty: inventory.source_dirty.unwrap_or(true),
                unobserved_source_files: Vec::new(),
                functions,
            });
        }
        if !termination.keys().eq(self.declared_profiles.keys()) {
            return Err(GateError::Integrity("incomplete Rust replay".into()));
        }
        self.live_rust = Some(LiveProofs {
            scalars,
            inventory: inventory.fingerprint.clone(),
            registry: registry_digest,
            profiles: canonical_json_sha256(&profiles)?,
            termination,
            observations,
            interfaces,
            nested,
        });
        self.rust_coverage_report = Some(inventory);
        self.rust_coverage_path = None;
        self.profile_reports = Some(profiles);
        Ok(())
    }
}

// The compiler checks a required trait signature but supplies no body.
// Check every available implementation independently. Public slots also
// need an explicit assumption for implementations outside this workspace.
fn declarations(
    profile: &contracts_frontend_rust::ProfileCoverage,
    registry: &BoundaryRegistry,
    owners: &BTreeSet<&str>,
    proof: &LibraryReplay,
) -> Result<(ProfileItems, ProfileInterfaces), GateError> {
    let mut items = ProfileItems::new();
    let mut interfaces = ProfileInterfaces::new();
    let mut implementations: BTreeMap<_, Vec<_>> = BTreeMap::new();
    for (hash, def) in &profile.definitions {
        if let Some(slot) = &def.implements {
            implementations.entry(slot).or_default().push((hash, def));
        }
    }
    for (id, item) in proof.observations() {
        let method = item.observation == "trait-method";
        if method || item.observation == "trait-constant" {
            let visible = !item.details["visibility"].is_null();
            let mut evidence = RustInterface::default();
            if visible {
                for entry in &registry.entries {
                    if entry.category == "callback_and_policy"
                        && entry.target_patterns.contains(&item.qualified_name)
                        && entry.allowed_verdicts.iter().any(|s| s == "conditional")
                        && entry.forbidden_verdicts.iter().any(|s| s == "proved")
                        && entry
                            .required_assumptions
                            .iter()
                            .any(|a| a.category == "caller_callback_contract")
                    {
                        evidence.boundaries.insert(
                            entry.id.clone(),
                            entry
                                .required_assumptions
                                .iter()
                                .map(|a| a.id.clone())
                                .collect(),
                        );
                    }
                }
                if evidence.boundaries.is_empty() {
                    continue;
                }
            }
            let mut missing = false;
            for &(hash, def) in implementations.get(&item.def_hash).into_iter().flatten() {
                let unit = profile
                    .invocations
                    .get(&def.unit)
                    .ok_or_else(|| GateError::Integrity(format!("missing unit for {hash}")))?;
                let implementation =
                    contracts_frontend_rust::rust_definition_id(&unit.crate_name, hash, &def.name)
                        .map_err(|e| GateError::Integrity(e.to_string()))?;
                if method {
                    missing |= def.kind != "AssocFn" || !owners.contains(implementation.as_str());
                } else {
                    missing |= !proof
                        .observations()
                        .get(&implementation)
                        .is_some_and(|i| matches!(i.observation.as_str(), "constant" | "literal"));
                }
                evidence.implementations.push(implementation);
            }
            if missing || (!visible && evidence.implementations.is_empty()) {
                continue;
            }
            interfaces.insert(id.clone(), evidence);
        }
        items.insert(id.clone(), item.clone());
    }
    Ok((items, interfaces))
}

impl LiveProofs {
    pub(super) fn proved_termination(&self, profile: &str, id: &str) -> bool {
        self.termination
            .get(profile)
            .is_some_and(|ids| ids.contains(id))
    }

    pub(super) fn check(
        &self,
        req: &CoverageGateRequest,
        registry: &BoundaryRegistry,
        inventory: Option<&WorkspaceCoverageReport>,
    ) -> Result<(), GateError> {
        if inventory.map(|c| &c.fingerprint) != Some(&self.inventory)
            || self.registry != canonical_json_sha256(registry)?
            || self.profiles != canonical_json_sha256(&req.profile_reports)?
            || req.clean_reference_bundle.is_some()
            || req.incremental_bundle.is_some()
            || req.boundary_report.is_some()
        {
            return Err(GateError::Integrity("Rust replay inputs changed".into()));
        }
        Ok(())
    }
}

fn project(verdict: &TargetVerdict, registry: &BoundaryRegistry) -> ProfileReportTarget {
    let mut assumptions = BTreeSet::new();
    let mut premises = BTreeSet::new();
    for active in &verdict.active_boundaries {
        assumptions.insert(active.boundary_id.clone());
        let Some(entry) = registry.entries.iter().find(|e| e.id == active.boundary_id) else {
            continue;
        };
        // A call-site obligation can carry the same ID but different text.
        let text = entry
            .required_assumptions
            .iter()
            .map(|r| r.description.as_str())
            .collect::<Vec<_>>()
            .join("; ");
        if active.category == entry.category
            && active.reason == entry.rationale
            && active.assumption_text == text
        {
            for required in &entry.required_assumptions {
                assumptions.insert(required.id.clone());
                premises.insert(required.description.clone());
            }
        }
    }
    let mut progress = verdict.progress.clone();
    // The raw local termination proof remains in the receipt. At an open
    // boundary the guarantee extends only to the stated environment.
    if progress.outcome == ProofStatus::Proved && !premises.is_empty() {
        progress.outcome = ProofStatus::Conditional;
        progress.premises.extend(premises);
    }
    ProfileReportTarget {
        target_id: verdict.target_id.clone(),
        qualified_name: verdict.qualified_name.clone(),
        source_file: verdict.source_file.clone(),
        annotation_status: verdict.annotation_status,
        proof_status: verdict.proof_status,
        assumptions: assumptions.into_iter().collect(),
        progress: Some(progress),
    }
}
