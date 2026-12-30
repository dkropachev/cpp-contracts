//! Target-specific results from trusted adapters. A partial result can be
//! reused inside a verification run, but never enters the full proof store.
use crate::{
    validate_required_check_receipts, BundledTargetVerdict, CheckReceipt, IncrementalError,
    PreparedCacheKey, ProofScope, TargetCheckOutput, TargetDependencyClosure,
};
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex, AnnotationStatus, ProofStatus};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Mutex,
};

type Result<T> = std::result::Result<T, IncrementalError>;
fn invalid(reason: &str) -> IncrementalError {
    IncrementalError::Integrity(reason.into())
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    Declaration,
    SourceSafety,
    MemberEquation,
    FiniteDecision,
    Ownership,
    Exit,
    Progress,
    ReturnBits,
    SourceContract,
    Preservation,
}

/// A claim identifies the actual theorem or compiler observation. The receipt
/// digest refers to the adapter's complete report, including its inputs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fact {
    pub receipt_sha256: String,
    pub claims: BTreeSet<String>,
    pub premises: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Evidence {
    pub profile_id: String,
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub source_sha256: String,
    pub sidecar_sha256: String,
    pub block_sha256: String,
    pub facts: BTreeMap<Kind, Fact>,
}

const KEY: &str = "target_obligations";

fn covers_source(old: &BTreeMap<Kind, Fact>, new: &BTreeMap<Kind, Fact>) -> bool {
    if let Some(full) = new.get(&Kind::FiniteDecision) {
        let Some(source) = old.get(&Kind::FiniteDecision) else {
            return false;
        };
        return old.len() == 2
            && old.get(&Kind::SourceContract) == Some(source)
            && new.get(&Kind::SourceContract) == Some(full)
            && source.claims == full.claims
            && source.premises.is_subset(&full.premises);
    }
    new.contains_key(&Kind::MemberEquation)
        && old.contains_key(&Kind::MemberEquation)
        && old
            .keys()
            .all(|k| matches!(k, Kind::MemberEquation | Kind::SourceContract))
}

impl Evidence {
    fn validate(&self) -> Result<()> {
        if self.facts.is_empty()
            || (self.facts.contains_key(&Kind::Declaration) && self.facts.len() != 1)
            || [
                &self.profile_id,
                &self.target_id,
                &self.qualified_name,
                &self.source_file,
            ]
            .iter()
            .any(|s| s.trim().is_empty())
            || [
                &self.source_sha256,
                &self.sidecar_sha256,
                &self.block_sha256,
            ]
            .iter()
            .any(|s| !is_valid_sha256_hex(s))
        {
            return Err(invalid(
                "invalid or mixed declaration and implementation evidence",
            ));
        }
        for (kind, fact) in &self.facts {
            if !is_valid_sha256_hex(&fact.receipt_sha256)
                || fact.claims.is_empty()
                || fact
                    .claims
                    .iter()
                    .chain(&fact.premises)
                    .any(|s| s.trim().is_empty())
                || (*kind == Kind::Progress && fact.premises.is_empty())
            {
                return Err(invalid(
                    "missing scoped claim, receipt or progress premises",
                ));
            }
        }
        Ok(())
    }

    fn receipt(&self, pik: &str) -> Result<CheckReceipt> {
        self.validate()?;
        Ok(CheckReceipt {
            status: "checked".into(),
            log_sha256: Some(canonical_json_sha256(&(KEY, pik, self))?),
            selected_verdict: None,
            retained_artifacts: None,
        })
    }

    fn matches(&self, closure: &TargetDependencyClosure) -> bool {
        self.profile_id == closure.profile_id
            && self.target_id == closure.target_id
            && self.qualified_name == closure.qualified_name
            && self.source_file == closure.source_relpath
            && self.source_sha256 == closure.source_sha256
            && self.sidecar_sha256 == closure.sidecar_sha256
            && self.block_sha256 == closure.block_sha256
            && closure.closure_complete
    }

    fn check_handoff(&self, checks: &BTreeMap<String, CheckReceipt>, pik: &str) -> Result<()> {
        let receipt = self.receipt(pik)?;
        let binding = checks
            .get("ir_to_rattle_mir")
            .and_then(|c| c.retained_artifacts.as_ref())
            .and_then(|a| a.get(KEY));
        if binding != receipt.log_sha256.as_ref()
            || [
                ("source_contract_kernel", Kind::SourceContract),
                ("backend_action_graph", Kind::Preservation),
            ]
            .iter()
            .any(|(name, kind)| {
                checks.get(*name).and_then(|c| c.log_sha256.as_ref())
                    != self.facts.get(kind).map(|f| &f.receipt_sha256)
            })
        {
            return Err(invalid("independent checks do not bind these obligations"));
        }
        Ok(())
    }

    pub fn binding_digest(&self, prepared: &PreparedCacheKey) -> Result<String> {
        Ok(self.receipt(prepared.key())?.log_sha256.unwrap())
    }

    /// Complete source and preservation facts are additional requirements.
    /// The adapter must still supply the independent backend checks.
    pub fn compose(
        &self,
        closure: &TargetDependencyClosure,
        prepared: &PreparedCacheKey,
        mut checks: BTreeMap<String, CheckReceipt>,
    ) -> Result<TargetCheckOutput> {
        let inputs = prepared.inputs();
        if !self.matches(closure)
            || inputs.dependency_fingerprint != closure.dependency_fingerprint
            || inputs.transitive_headers_sha256 != closure.transitive_headers_sha256
            || self.target_id != inputs.target_id
            || self.profile_id != inputs.profile_id
            || self.qualified_name != inputs.qualified_name
            || self.source_sha256 != inputs.source_sha256
            || self.sidecar_sha256 != inputs.sidecar_sha256
        {
            return Err(invalid("target obligation binding mismatch"));
        }
        let pik = prepared.key();
        let receipt = self.receipt(pik)?;
        let binding = receipt.log_sha256.clone().unwrap();
        if checks.insert(KEY.into(), receipt).is_some() {
            return Err(invalid("duplicate obligation receipt"));
        }
        let outcome = if inputs.proof_scope == ProofScope::Full
            && self.facts.contains_key(&Kind::SourceContract)
            && self.facts.contains_key(&Kind::Preservation)
        {
            let outcome = if self.facts.values().any(|f| !f.premises.is_empty())
                || !inputs.assumptions.is_empty()
            {
                ProofStatus::Conditional
            } else {
                ProofStatus::Proved
            };
            validate_required_check_receipts(&checks, inputs.proof_scope, outcome)?;
            self.check_handoff(&checks, pik)?;
            outcome
        } else {
            ProofStatus::Unproved
        };
        Ok(TargetCheckOutput {
            outcome,
            checks,
            obligations: BTreeMap::from([(KEY.into(), binding)]),
            generated_inputs: BTreeMap::from([(KEY.into(), serde_json::to_value(self)?)]),
        })
    }

    /// Check structural binding during ordinary replay. Reconciliation below
    /// additionally requires exact equality to the live adapter's evidence.
    pub fn from_row(row: &BundledTargetVerdict) -> Result<Option<Self>> {
        let projection = row.generated_inputs.get("production_projection");
        let bound = row.checks.values().any(|c| {
            c.retained_artifacts
                .as_ref()
                .is_some_and(|a| a.contains_key("production_projection"))
        });
        if bound != projection.is_some() {
            return Err(invalid("unbound production projection"));
        }
        let Some(value) = row.generated_inputs.get(KEY) else {
            if row.checks.contains_key(KEY) || bound {
                return Err(invalid("missing target obligations"));
            }
            return Ok(None);
        };
        let e: Self = serde_json::from_value(value.clone())?;
        if row.annotation_status != AnnotationStatus::Ready
            || e.profile_id != row.profile_id
            || e.target_id != row.target_id
            || e.qualified_name != row.qualified_name
            || e.source_file != row.source_file
            || e.source_sha256 != row.source_sha256
            || e.sidecar_sha256 != row.sidecar_sha256
            || row.checks.get(KEY) != Some(&e.receipt(&row.proof_input_key)?)
            || (matches!(row.outcome, ProofStatus::Proved | ProofStatus::Conditional)
                && !(e.facts.contains_key(&Kind::SourceContract)
                    && e.facts.contains_key(&Kind::Preservation)))
            || (row.outcome == ProofStatus::Proved
                && e.facts.values().any(|f| !f.premises.is_empty()))
        {
            return Err(invalid("invalid or promoted target obligation result"));
        }
        if matches!(row.outcome, ProofStatus::Conditional | ProofStatus::Proved) {
            e.check_handoff(&row.checks, &row.proof_input_key)?;
        }
        if let Some(p) = projection {
            let binding = e.receipt(&row.proof_input_key)?;
            let mut checks = crate::projection::checks(
                p,
                binding
                    .log_sha256
                    .clone()
                    .ok_or_else(|| invalid("missing projection receipt"))?,
            )?;
            checks.insert(KEY.into(), binding);
            let mut inputs = crate::projection::inputs(p)?;
            inputs.insert(KEY.into(), serde_json::to_value(&e)?);
            if crate::projection::evidence(p)? != e
                || row.outcome != ProofStatus::Conditional
                || row.checks != checks
                || row.generated_inputs != inputs
            {
                return Err(invalid("invalid projection binding"));
            }
        }
        Ok(Some(e))
    }
}

/// A disjoint breakdown of the scoped facts carried by replay rows. These
/// counts describe evidence only. Full verdicts also need independent checks.
#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EvidenceCoverage {
    pub no_scoped_evidence: usize,
    pub declaration_only: usize,
    pub partial: usize,
    pub source_only: usize,
    pub preservation_only: usize,
    pub source_and_preservation: usize,
}

impl EvidenceCoverage {
    /// Count a row once after validating its evidence with Evidence::from_row.
    pub fn record(&mut self, row: Option<&Evidence>) {
        let Some(e) = row else {
            self.no_scoped_evidence += 1;
            return;
        };
        let has = |k| e.facts.contains_key(&k);
        match (has(Kind::SourceContract), has(Kind::Preservation)) {
            (true, true) => self.source_and_preservation += 1,
            (true, false) => self.source_only += 1,
            (false, true) => self.preservation_only += 1,
            (false, false) if has(Kind::Declaration) => self.declaration_only += 1,
            (false, false) => self.partial += 1,
        }
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Statistics {
    pub evidence_coverage: EvidenceCoverage,
    pub by_kind: BTreeMap<Kind, usize>,
    pub checked_targets: usize,
    pub reused_targets: usize,
    pub missing_targets: usize,
}

#[derive(Default)]
struct Reuse {
    by_target: BTreeMap<(String, String), (String, TargetCheckOutput)>,
    hits: usize,
}

/// Construct once per live adapter run. Registry ownership prevents caller
/// mutation or reuse across different proof sets. No unchecked disk imports.
pub struct Catalog {
    profiles: BTreeMap<String, BTreeMap<String, Evidence>>,
    reuse: Mutex<Reuse>,
    projections: BTreeMap<(String, String), contracts_verify::projection::Checked>,
}

impl Catalog {
    pub fn new(entries: impl IntoIterator<Item = Evidence>) -> Result<Self> {
        let mut profiles = BTreeMap::<_, BTreeMap<_, _>>::new();
        for e in entries {
            e.validate()?;
            if e.facts.contains_key(&Kind::Preservation)
                && e.facts.contains_key(&Kind::SourceContract)
            {
                return Err(invalid(
                    "use compose with independent backend checks for full evidence",
                ));
            }
            if profiles
                .entry(e.profile_id.clone())
                .or_default()
                .insert(e.target_id.clone(), e)
                .is_some()
            {
                return Err(invalid("duplicate profile and target obligation set"));
            }
        }
        Ok(Self {
            profiles,
            reuse: Mutex::default(),
            projections: BTreeMap::new(),
        })
    }

    pub fn add_projection(&mut self, proof: contracts_verify::projection::Checked) -> Result<bool> {
        let e = crate::projection::evidence(proof.report())?;
        e.validate()?;
        let key = (e.profile_id.clone(), e.target_id.clone());
        // A scalar projection proves the equation and the entire contract.
        // The source adapter may have established just the equation.
        // Never discard a different obligation or admit duplicate preservation.
        let existing = self.get(&key.0, &key.1);
        if let Some(old) = existing {
            let mut same = e.clone();
            same.facts.clone_from(&old.facts);
            if *old != same || !covers_source(&old.facts, &e.facts) {
                return Err(invalid("ambiguous production projection"));
            }
        }
        let replaced = existing.is_some();
        self.profiles
            .entry(key.0.clone())
            .or_default()
            .insert(key.1.clone(), e);
        self.projections.insert(key, proof);
        Ok(replaced)
    }

    pub fn recheck_projections(&self, workers: usize) -> Result<()> {
        contracts_verify::projection::recheck_all(self.projections.values(), workers)
            .map_err(|error| IncrementalError::Integrity(error.to_string()))
    }

    fn get(&self, profile: &str, id: &str) -> Option<&Evidence> {
        self.profiles.get(profile)?.get(id)
    }
    pub fn check(
        &self,
        closure: &TargetDependencyClosure,
        prepared: &PreparedCacheKey,
    ) -> Result<TargetCheckOutput> {
        let Some(e) = self.get(&closure.profile_id, &closure.target_id) else {
            return Ok(TargetCheckOutput {
                outcome: ProofStatus::Unproved,
                checks: BTreeMap::new(),
                obligations: BTreeMap::new(),
                generated_inputs: BTreeMap::new(),
            });
        };
        let inputs = prepared.inputs();
        if !e.matches(closure)
            || inputs.target_id != closure.target_id
            || inputs.profile_id != closure.profile_id
            || inputs.dependency_fingerprint != closure.dependency_fingerprint
            || inputs.transitive_headers_sha256 != closure.transitive_headers_sha256
        {
            return Err(invalid(
                "source, contract or dependency mismatch for target obligations",
            ));
        }
        let pik = prepared.key();
        let mut cache = self
            .reuse
            .lock()
            .map_err(|_| invalid("obligation cache poisoned"))?;
        let target = (closure.profile_id.clone(), closure.target_id.clone());
        if let Some((key, out)) = cache.by_target.get(&target).cloned() {
            if key != pik {
                return Err(invalid("inputs changed since live checks; rebuild catalog"));
            }
            cache.hits += 1;
            return Ok(out);
        }
        if let Some(proof) = self.projections.get(&target) {
            // Only CacheStore can count full reuse. No in-memory shortcut.
            let checks = crate::projection::checks(proof.report(), e.binding_digest(prepared)?)?;
            let mut out = e.compose(closure, prepared, checks)?;
            out.generated_inputs
                .extend(crate::projection::inputs(proof.report())?);
            return Ok(out);
        }
        let out = e.compose(closure, prepared, BTreeMap::new())?;
        cache
            .by_target
            .insert(target, (pik.to_owned(), out.clone()));
        Ok(out)
    }

    pub fn reconcile(&self, rows: &[BundledTargetVerdict]) -> Result<Statistics> {
        let mut stats = Statistics::default();
        let mut seen = BTreeSet::new();
        for row in rows {
            let actual = Evidence::from_row(row)?;
            if actual.as_ref() != self.get(&row.profile_id, &row.target_id) {
                return Err(invalid("replayed obligations differ from live checks"));
            }
            if !seen.insert((&row.profile_id, &row.target_id)) {
                return Err(invalid("duplicate scoped result"));
            }
            stats.evidence_coverage.record(actual.as_ref());
            if let Some(e) = actual {
                if let Some(proof) = self
                    .projections
                    .get(&(row.profile_id.clone(), row.target_id.clone()))
                {
                    if row.generated_inputs.get("production_projection") != Some(proof.report()) {
                        return Err(invalid("projection differs from live proof"));
                    }
                    stats.reused_targets += usize::from(row.cache_hit);
                }
                for kind in e.facts.keys() {
                    *stats.by_kind.entry(*kind).or_default() += 1;
                }
                stats.checked_targets += 1;
            } else {
                stats.missing_targets += 1;
            }
        }
        if stats.checked_targets != self.profiles.values().map(BTreeMap::len).sum::<usize>() {
            return Err(invalid("missing scoped results"));
        }
        stats.reused_targets += self
            .reuse
            .lock()
            .map_err(|_| invalid("obligation cache poisoned"))?
            .hits;
        Ok(stats)
    }
}

#[test]
fn production_decision_must_cover_the_same_contract() {
    use Kind::{FiniteDecision, Preservation, SourceContract};
    let source = Fact {
        receipt_sha256: "a".repeat(64),
        claims: BTreeSet::from(["position_0".into()]),
        premises: BTreeSet::from(["positive".into()]),
    };
    let mut full = source.clone();
    full.receipt_sha256 = "b".repeat(64);
    full.premises.insert("instruction semantics".into());
    let pair = |fact: &Fact| {
        BTreeMap::from([
            (FiniteDecision, fact.clone()),
            (SourceContract, fact.clone()),
        ])
    };
    let old = pair(&source);
    let mut new = pair(&full);
    new.insert(Preservation, full.clone());
    assert!(covers_source(&old, &new));
    assert!(!covers_source(&new, &new));
    assert!(!covers_source(&pair(&full), &old));
    let mut split = old.clone();
    split.insert(SourceContract, full.clone());
    assert!(!covers_source(&split, &new));
    full.claims.insert("unrelated".into());
    assert!(!covers_source(&old, &pair(&full)));
}
