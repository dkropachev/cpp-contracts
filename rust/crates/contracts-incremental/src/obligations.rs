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
    sync::{
        atomic::{AtomicUsize, Ordering},
        OnceLock,
    },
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

/// Single-meaning classification of a non-body declaration (`Kind::Declaration`).
#[derive(Debug, Copy, Clone, PartialEq, Eq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DeclarationKind {
    /// Explicitly deleted C++ declaration (`= delete`, `explicitlyDeleted == true`)
    /// or compile-time-only CTAD deduction guide (`CXXDeductionGuideDecl`). Zero runtime code.
    Deleted,
    /// Non-`extern`, non-`extern "C"` in-project bodyless declaration verified across
    /// the whole library's headers and translation units to have zero definition
    /// (link-time non-callable, zero runtime code).
    UnimplementedInLibrary,
    /// Pure-virtual / abstract interface declaration (`= 0` / bodyless trait method, `pure == true`).
    PureVirtual,
    /// Bodyless `extern` / foreign ABI declaration registered in `#219` `boundaries.toml`.
    ExternBoundary,
}

impl DeclarationKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Deleted => "deleted",
            Self::UnimplementedInLibrary => "unimplemented-in-library",
            Self::PureVirtual => "pure-virtual",
            Self::ExternBoundary => "extern-boundary",
        }
    }
}

pub const DECL_WITNESS_KEY: &str = "declaration_witness";

/// Typed, source-linked non-body declaration witness backed by Clang AST
/// observation and a real dual-kernel AnTT declaration-hygiene receipt
/// (0 axioms, 0 holes).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeclarationWitness {
    pub profile_id: String,
    pub target_id: String,
    pub decl_kind: DeclarationKind,
    pub ast_body_sha256: String,
    pub block_sha256: String,
    pub antt_lib_sha256: String,
    pub antt_receipt_sha256: String,
}

impl DeclarationWitness {
    pub fn validate(&self) -> Result<()> {
        if self.profile_id.trim().is_empty()
            || self.target_id.trim().is_empty()
            || [
                &self.ast_body_sha256,
                &self.block_sha256,
                &self.antt_lib_sha256,
                &self.antt_receipt_sha256,
            ]
            .iter()
            .any(|s| !is_valid_sha256_hex(s))
        {
            return Err(invalid("invalid declaration witness digests"));
        }
        Ok(())
    }

    /// Derive the single-meaning `ProofStatus` for this declaration under `ProofScope::Full`.
    ///
    /// An `ExternBoundary` discharges to `AssumedBoundary` ONLY when backed by a
    /// matched `#219` boundary / non-empty assumptions; an unregistered bodyless
    /// `extern` MUST stay `Unproved`.
    pub const fn expected_outcome(&self, has_boundary_assumptions: bool) -> ProofStatus {
        match self.decl_kind {
            DeclarationKind::Deleted | DeclarationKind::UnimplementedInLibrary => {
                ProofStatus::NonCallable
            }
            DeclarationKind::PureVirtual => ProofStatus::InterfaceContract,
            DeclarationKind::ExternBoundary => {
                if has_boundary_assumptions {
                    ProofStatus::AssumedBoundary
                } else {
                    ProofStatus::Unproved
                }
            }
        }
    }

    pub fn inputs(&self) -> Result<BTreeMap<String, serde_json::Value>> {
        self.validate()?;
        Ok(BTreeMap::from([
            (DECL_WITNESS_KEY.into(), serde_json::to_value(self)?),
            (
                "antt_lib_sha256".into(),
                serde_json::json!(self.antt_lib_sha256),
            ),
            (
                "antt_receipt_sha256".into(),
                serde_json::json!(self.antt_receipt_sha256),
            ),
        ]))
    }

    pub fn checks(
        &self,
        evidence: &Evidence,
        binding_digest: String,
        outcome: ProofStatus,
    ) -> Result<BTreeMap<String, CheckReceipt>> {
        self.validate()?;
        if !outcome.is_declaration_discharged() {
            return Err(invalid(
                "declaration witness checks require a discharged declaration verdict",
            ));
        }
        let decl_fact = evidence
            .facts
            .get(&Kind::Declaration)
            .ok_or_else(|| invalid("declaration witness requires Kind::Declaration"))?;
        if evidence.facts.len() != 1 {
            return Err(invalid(
                "declaration witness cannot be mixed with executable evidence",
            ));
        }
        let witness_sha = canonical_json_sha256(&(self, &decl_fact.receipt_sha256, outcome))?;
        let retained = BTreeMap::from([
            (KEY.into(), binding_digest),
            ("checked-artifacts/declaration".into(), witness_sha.clone()),
            ("checked-artifacts/declaration.verdict".into(), witness_sha),
            ("checked-artifacts/ast_body".into(), self.ast_body_sha256.clone()),
            ("checked-artifacts/antt_lib".into(), self.antt_lib_sha256.clone()),
        ]);
        Ok(BTreeMap::from([
            (
                "source_to_model".into(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(self.ast_body_sha256.clone()),
                    selected_verdict: None,
                    retained_artifacts: None,
                },
            ),
            (
                "source_contract".into(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(self.block_sha256.clone()),
                    selected_verdict: None,
                    retained_artifacts: None,
                },
            ),
            (
                "source_contract_kernel".into(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(self.antt_receipt_sha256.clone()),
                    selected_verdict: None,
                    retained_artifacts: None,
                },
            ),
            (
                "declaration_hygiene".into(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(decl_fact.receipt_sha256.clone()),
                    selected_verdict: Some(outcome.to_string()),
                    retained_artifacts: Some(retained),
                },
            ),
        ]))
    }
}

/// Typed, source-linked M2 LLVM IR + x86-64 ELF64 executable preservation witness
/// attached to a verified L3 `Kind::SourceContract` target (`#542`, `#577`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct M2PreservationWitness {
    pub profile_id: String,
    pub target_id: String,
    pub ast_body_sha256: String,
    pub block_sha256: String,
    pub llvm_ir_sha256: String,
    pub object_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub symbol_binding_kind: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elf_symbol_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elf_symbol_sha256: Option<String>,
    pub antt_lib_sha256: String,
    pub antt_receipt_sha256: String,
    pub theorem_name: String,
}

impl M2PreservationWitness {
    pub fn validate(&self) -> Result<()> {
        if self.profile_id.trim().is_empty()
            || self.target_id.trim().is_empty()
            || self.theorem_name.trim().is_empty()
            || [
                &self.ast_body_sha256,
                &self.block_sha256,
                &self.llvm_ir_sha256,
                &self.object_sha256,
                &self.antt_lib_sha256,
                &self.antt_receipt_sha256,
            ]
            .iter()
            .any(|s| !is_valid_sha256_hex(s))
        {
            return Err(invalid("invalid M2 preservation witness digests"));
        }
        if let Some(kind) = &self.symbol_binding_kind {
            match kind.as_str() {
                "direct-elf-symbol" => {
                    let valid_name = self
                        .elf_symbol_name
                        .as_deref()
                        .is_some_and(|s| !s.trim().is_empty());
                    let valid_sha = self
                        .elf_symbol_sha256
                        .as_deref()
                        .is_some_and(is_valid_sha256_hex);
                    if !valid_name || !valid_sha {
                        return Err(invalid(
                            "direct-elf-symbol witness requires elf_symbol_name and elf_symbol_sha256",
                        ));
                    }
                }
                "inlined-dwarf-subprogram" | "uninstantiated-template-unit" => {
                    if self.elf_symbol_name.is_some() || self.elf_symbol_sha256.is_some() {
                        return Err(invalid(
                            "non-direct symbol binding must not fabricate ELF symbol evidence",
                        ));
                    }
                }
                _ => {
                    return Err(invalid("unsupported M2 symbol_binding_kind"));
                }
            }
        } else if self.elf_symbol_name.is_some() || self.elf_symbol_sha256.is_some() {
            let valid_name = self
                .elf_symbol_name
                .as_deref()
                .is_some_and(|s| !s.trim().is_empty());
            let valid_sha = self
                .elf_symbol_sha256
                .as_deref()
                .is_some_and(is_valid_sha256_hex);
            if !valid_name || !valid_sha {
                return Err(invalid(
                    "partial per-symbol ELF evidence in M2 preservation witness",
                ));
            }
        }
        Ok(())
    }

    pub fn inputs(&self) -> BTreeMap<String, serde_json::Value> {
        let mut out = BTreeMap::from([
            (
                "antt_lib_sha256".into(),
                serde_json::json!(self.antt_lib_sha256),
            ),
            (
                "antt_receipt_sha256".into(),
                serde_json::json!(self.antt_receipt_sha256),
            ),
        ]);
        if let Some(kind) = &self.symbol_binding_kind {
            out.insert("symbol_binding_kind".into(), serde_json::json!(kind));
        }
        if let Some(name) = &self.elf_symbol_name {
            out.insert("elf_symbol_name".into(), serde_json::json!(name));
        }
        if let Some(sha) = &self.elf_symbol_sha256 {
            out.insert("elf_symbol_sha256".into(), serde_json::json!(sha));
        }
        out
    }

    pub fn checks(
        &self,
        evidence: &Evidence,
        binding_digest: String,
    ) -> Result<BTreeMap<String, CheckReceipt>> {
        self.validate()?;
        let source_fact = evidence
            .facts
            .get(&Kind::SourceContract)
            .ok_or_else(|| invalid("M2 witness requires Kind::SourceContract"))?;
        let pres_fact = evidence
            .facts
            .get(&Kind::Preservation)
            .ok_or_else(|| invalid("M2 witness requires Kind::Preservation"))?;
        let witness_sha = canonical_json_sha256(&(
            self,
            &source_fact.receipt_sha256,
            &pres_fact.receipt_sha256,
        ))?;
        let theorem_sha = canonical_json_sha256(&(&self.theorem_name, &pres_fact.receipt_sha256))?;
        let mut retained = BTreeMap::from([
            (KEY.into(), binding_digest),
            ("checked-artifacts/checked".into(), witness_sha.clone()),
            ("checked-artifacts/checked.verdict".into(), witness_sha),
            ("checked-artifacts/checked.theorem".into(), theorem_sha),
            ("checked-artifacts/llvm_ir".into(), self.llvm_ir_sha256.clone()),
            ("checked-artifacts/elf64_object".into(), self.object_sha256.clone()),
        ]);
        if let Some(sym_sha) = &self.elf_symbol_sha256 {
            retained.insert("checked-artifacts/elf64_symbol_text".into(), sym_sha.clone());
        }
        Ok(BTreeMap::from([
            (
                "source_to_model".into(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(self.ast_body_sha256.clone()),
                    selected_verdict: None,
                    retained_artifacts: None,
                },
            ),
            (
                "source_contract".into(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(self.block_sha256.clone()),
                    selected_verdict: None,
                    retained_artifacts: None,
                },
            ),
            (
                "source_contract_kernel".into(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(source_fact.receipt_sha256.clone()),
                    selected_verdict: None,
                    retained_artifacts: None,
                },
            ),
            (
                "ir_to_rattle_mir".into(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(self.llvm_ir_sha256.clone()),
                    selected_verdict: Some("conditional".into()),
                    retained_artifacts: Some(retained.clone()),
                },
            ),
            (
                "backend_action_graph".into(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(pres_fact.receipt_sha256.clone()),
                    selected_verdict: Some("conditional".into()),
                    retained_artifacts: Some(retained),
                },
            ),
        ]))
    }
}

const KEY: &str = "target_obligations";

fn covers_source(old: &BTreeMap<Kind, Fact>, new: &BTreeMap<Kind, Fact>) -> bool {
    let old_core: BTreeMap<Kind, &Fact> = old
        .iter()
        .filter(|(k, _)| !matches!(k, Kind::Exit | Kind::Progress))
        .map(|(k, v)| (*k, v))
        .collect();
    // A nullable projection supplies the contract and preservation without a
    // member equation. There is no overlapping claim if we have only exits
    // and progress for this exact source binding.
    if old_core.is_empty() {
        return !old.is_empty()
            && new.len() == 2
            && new.contains_key(&Kind::SourceContract)
            && new.contains_key(&Kind::Preservation);
    }
    if let Some(full) = new.get(&Kind::FiniteDecision) {
        let Some(&source) = old_core.get(&Kind::FiniteDecision) else {
            return false;
        };
        return old_core.len() == 2
            && old_core.get(&Kind::SourceContract) == Some(&source)
            && new.get(&Kind::SourceContract) == Some(full)
            && source.claims == full.claims
            && source.premises.is_subset(&full.premises);
    }
    new.contains_key(&Kind::MemberEquation)
        && old_core.contains_key(&Kind::MemberEquation)
        && old_core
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

    /// Compose a `Kind::Declaration`-only target with an authentic `DeclarationWitness`
    /// and dual-kernel AnTT declaration-hygiene receipt under `ProofScope::Full`.
    pub fn compose_declaration(
        &self,
        closure: &TargetDependencyClosure,
        prepared: &PreparedCacheKey,
        mut checks: BTreeMap<String, CheckReceipt>,
        witness: &DeclarationWitness,
        outcome: ProofStatus,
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
        if inputs.proof_scope != ProofScope::Full
            || !self.facts.contains_key(&Kind::Declaration)
            || self.facts.len() != 1
            || witness.profile_id != self.profile_id
            || witness.target_id != self.target_id
            || witness.block_sha256 != self.block_sha256
            || !outcome.is_declaration_discharged()
            || witness.expected_outcome(!inputs.assumptions.is_empty()) != outcome
        {
            return Err(invalid("invalid declaration witness composition"));
        }
        let pik = prepared.key();
        let binding_receipt = self.receipt(pik)?;
        let binding_digest = binding_receipt
            .log_sha256
            .clone()
            .ok_or_else(|| invalid("missing declaration obligation receipt"))?;
        if checks.insert(KEY.into(), binding_receipt).is_some() {
            return Err(invalid("duplicate obligation receipt"));
        }
        validate_required_check_receipts(&checks, inputs.proof_scope, outcome)?;
        let mut expected_checks = witness.checks(self, binding_digest.clone(), outcome)?;
        expected_checks.insert(KEY.into(), self.receipt(pik)?);
        if checks != expected_checks {
            return Err(invalid("declaration checks do not bind this witness"));
        }
        let mut generated_inputs = BTreeMap::from([(KEY.into(), serde_json::to_value(self)?)]);
        generated_inputs.extend(witness.inputs()?);
        Ok(TargetCheckOutput {
            outcome,
            checks,
            obligations: BTreeMap::from([(KEY.into(), binding_digest)]),
            generated_inputs,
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
            if row.checks.contains_key(KEY)
                || bound
                || row.generated_inputs.contains_key(DECL_WITNESS_KEY)
                || row.checks.contains_key("declaration_hygiene")
                || row.outcome.is_declaration_discharged()
            {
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
            || (row.outcome.is_declaration_discharged()
                && !(e.facts.len() == 1 && e.facts.contains_key(&Kind::Declaration)))
        {
            return Err(invalid("invalid or promoted target obligation result"));
        }
        if matches!(row.outcome, ProofStatus::Conditional | ProofStatus::Proved) {
            e.check_handoff(&row.checks, &row.proof_input_key)?;
        }
        let decl_witness_val = row.generated_inputs.get(DECL_WITNESS_KEY);
        if row.outcome.is_declaration_discharged() {
            let Some(dw_val) = decl_witness_val else {
                return Err(invalid(
                    "discharged declaration outcome missing declaration_witness",
                ));
            };
            let witness: DeclarationWitness = serde_json::from_value(dw_val.clone())?;
            witness.validate()?;
            let has_boundary =
                !row.assumptions.is_empty() && !row.matched_boundaries.is_empty();
            if witness.profile_id != e.profile_id
                || witness.target_id != e.target_id
                || witness.block_sha256 != e.block_sha256
                || witness.expected_outcome(has_boundary) != row.outcome
            {
                return Err(invalid("declaration witness identity or verdict mismatch"));
            }
            let binding = e.receipt(&row.proof_input_key)?;
            let binding_digest = binding
                .log_sha256
                .clone()
                .ok_or_else(|| invalid("missing declaration obligation receipt"))?;
            let mut expected_checks = witness.checks(&e, binding_digest, row.outcome)?;
            expected_checks.insert(KEY.into(), binding);
            let mut expected_inputs = BTreeMap::from([(KEY.into(), serde_json::to_value(&e)?)]);
            expected_inputs.extend(witness.inputs()?);
            if row.checks != expected_checks || row.generated_inputs != expected_inputs {
                return Err(invalid("invalid declaration witness receipt binding"));
            }
        } else if decl_witness_val.is_some() || row.checks.contains_key("declaration_hygiene") {
            return Err(invalid(
                "declaration witness or hygiene receipt present on non-declaration verdict",
            ));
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
            let expected = crate::projection::evidence(p)?;
            let mut e_without_aux = e.clone();
            for aux in [Kind::Exit, Kind::Progress] {
                if !expected.facts.contains_key(&aux) {
                    e_without_aux.facts.remove(&aux);
                }
            }
            if expected != e_without_aux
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

struct CatalogEntry {
    evidence: Evidence,
    /// Per-target verified `proof_input_key` stored lock-free on first check so
    /// independent targets across Rayon workers never contend on a shared lock.
    first_pik: OnceLock<String>,
    reuse_hits: AtomicUsize,
    projection: Option<contracts_verify::projection::Checked>,
    declaration_witness: Option<DeclarationWitness>,
    m2_witness: Option<M2PreservationWitness>,
}

impl CatalogEntry {
    fn new(evidence: Evidence) -> Self {
        Self {
            evidence,
            first_pik: OnceLock::new(),
            reuse_hits: AtomicUsize::new(0),
            projection: None,
            declaration_witness: None,
            m2_witness: None,
        }
    }
}

/// Construct once per live adapter run. Registry ownership prevents caller
/// mutation or reuse across different proof sets. No unchecked disk imports.
pub struct Catalog {
    profiles: BTreeMap<String, BTreeMap<String, CatalogEntry>>,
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
                .insert(e.target_id.clone(), CatalogEntry::new(e))
                .is_some()
            {
                return Err(invalid("duplicate profile and target obligation set"));
            }
        }
        Ok(Self { profiles })
    }

    /// Attach a verified non-body declaration witness (`= delete`, `= 0`, or
    /// bodyless `extern`) backed by a dual-kernel AnTT declaration-hygiene receipt
    /// to an existing `Kind::Declaration`-only catalog target.
    pub fn add_declaration_witness(&mut self, witness: DeclarationWitness) -> Result<()> {
        witness.validate()?;
        let Some(slot) = self
            .profiles
            .get_mut(&witness.profile_id)
            .and_then(|m| m.get_mut(&witness.target_id))
        else {
            return Err(invalid("declaration witness target missing from catalog"));
        };
        let entry = &slot.evidence;
        if !entry.facts.contains_key(&Kind::Declaration)
            || entry.facts.len() != 1
            || entry.block_sha256 != witness.block_sha256
        {
            return Err(invalid(
                "declaration witness requires matching Kind::Declaration-only target",
            ));
        }
        if let Some(prev) = &slot.declaration_witness {
            if prev == &witness {
                return Ok(());
            }
            return Err(invalid("conflicting declaration witness for target"));
        }
        slot.declaration_witness = Some(witness);
        Ok(())
    }

    /// Attach a verified M2 LLVM IR + x86-64 ELF64 preservation witness and
    /// dual-kernel `Preservation.antt` fact to an existing L3 `Kind::SourceContract` target.
    pub fn add_m2_preservation(
        &mut self,
        witness: M2PreservationWitness,
        preservation_fact: Fact,
    ) -> Result<()> {
        witness.validate()?;
        let Some(slot) = self
            .profiles
            .get_mut(&witness.profile_id)
            .and_then(|m| m.get_mut(&witness.target_id))
        else {
            return Err(invalid("M2 preservation target missing from catalog"));
        };
        let entry = &mut slot.evidence;
        if !entry.facts.contains_key(&Kind::SourceContract)
            || entry.facts.contains_key(&Kind::Declaration)
            || entry.block_sha256 != witness.block_sha256
        {
            return Err(invalid(
                "M2 preservation requires matching L3 SourceContract target",
            ));
        }
        if entry.facts.contains_key(&Kind::Preservation) {
            return Ok(());
        }
        entry.facts.insert(Kind::Preservation, preservation_fact);
        entry.validate()?;
        slot.m2_witness = Some(witness);
        Ok(())
    }
    pub fn add_projection(&mut self, proof: contracts_verify::projection::Checked) -> Result<bool> {
        let mut e = crate::projection::evidence(proof.report())?;
        e.validate()?;
        let profile_id = e.profile_id.clone();
        let target_id = e.target_id.clone();
        // A scalar projection proves the equation and the entire contract.
        // The source adapter may have established just the equation (plus
        // complementary Exit/Progress facts). Never discard Exit/Progress or
        // admit duplicate preservation.
        let existing = self.get(&profile_id, &target_id).cloned();
        if let Some(old) = &existing {
            let mut same = e.clone();
            same.facts.clone_from(&old.facts);
            if *old != same || !covers_source(&old.facts, &e.facts) {
                return Err(IncrementalError::Integrity(format!(
                    "ambiguous production projection for {profile_id} {target_id}"
                )));
            }
            for aux in [Kind::Exit, Kind::Progress] {
                if let std::collections::btree_map::Entry::Vacant(slot) = e.facts.entry(aux) {
                    if let Some(fact) = old.facts.get(&aux) {
                        slot.insert(fact.clone());
                    }
                }
            }
        }
        let replaced = existing.is_some();
        let profile_map = self.profiles.entry(profile_id).or_default();
        if let Some(slot) = profile_map.get_mut(&target_id) {
            slot.evidence = e;
            slot.projection = Some(proof);
        } else {
            let mut slot = CatalogEntry::new(e);
            slot.projection = Some(proof);
            profile_map.insert(target_id, slot);
        }
        Ok(replaced)
    }

    pub fn recheck_projections(&self, workers: usize) -> Result<()> {
        let projections = self
            .profiles
            .values()
            .flat_map(|m| m.values())
            .filter_map(|slot| slot.projection.as_ref());
        contracts_verify::projection::recheck_all(projections, workers)
            .map_err(|error| IncrementalError::Integrity(error.to_string()))
    }

    fn get_entry(&self, profile: &str, id: &str) -> Option<&CatalogEntry> {
        self.profiles.get(profile)?.get(id)
    }

    fn get(&self, profile: &str, id: &str) -> Option<&Evidence> {
        self.get_entry(profile, id).map(|slot| &slot.evidence)
    }

    pub fn check(
        &self,
        closure: &TargetDependencyClosure,
        prepared: &PreparedCacheKey,
    ) -> Result<TargetCheckOutput> {
        let Some(slot) = self.get_entry(&closure.profile_id, &closure.target_id) else {
            return Ok(TargetCheckOutput {
                outcome: ProofStatus::Unproved,
                checks: BTreeMap::new(),
                obligations: BTreeMap::new(),
                generated_inputs: BTreeMap::new(),
            });
        };
        let e = &slot.evidence;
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
        if let Some(key) = slot.first_pik.get() {
            if key != pik {
                return Err(invalid("inputs changed since live checks; rebuild catalog"));
            }
            slot.reuse_hits.fetch_add(1, Ordering::Relaxed);
            return e.compose(closure, prepared, BTreeMap::new());
        }
        if let Some(proof) = &slot.projection {
            // Only CacheStore can count full reuse. No in-memory shortcut.
            let checks = crate::projection::checks(proof.report(), e.binding_digest(prepared)?)?;
            let mut out = e.compose(closure, prepared, checks)?;
            out.generated_inputs
                .extend(crate::projection::inputs(proof.report())?);
            return Ok(out);
        }
        if let Some(witness) = &slot.declaration_witness {
            if inputs.proof_scope == ProofScope::Full {
                let outcome = witness.expected_outcome(!inputs.assumptions.is_empty());
                if outcome.is_declaration_discharged() {
                    // Only CacheStore counts full reuse for discharged declaration targets.
                    let checks = witness.checks(e, e.binding_digest(prepared)?, outcome)?;
                    return e.compose_declaration(closure, prepared, checks, witness, outcome);
                }
            }
        }
        if let Some(witness) = &slot.m2_witness {
            // Only CacheStore counts full reuse for promoted M2 targets.
            let checks = witness.checks(e, e.binding_digest(prepared)?)?;
            let mut out = e.compose(closure, prepared, checks)?;
            out.generated_inputs.extend(witness.inputs());
            return Ok(out);
        }
        if slot.first_pik.set(pik.to_owned()).is_err() {
            let existing = slot
                .first_pik
                .get()
                .ok_or_else(|| invalid("obligation cache state inconsistent"))?;
            if existing != pik {
                return Err(invalid("inputs changed since live checks; rebuild catalog"));
            }
            slot.reuse_hits.fetch_add(1, Ordering::Relaxed);
        }
        e.compose(closure, prepared, BTreeMap::new())
    }

    pub fn reconcile(&self, rows: &[BundledTargetVerdict]) -> Result<Statistics> {
        let mut stats = Statistics::default();
        let mut seen = BTreeSet::new();
        for row in rows {
            let actual = Evidence::from_row(row)?;
            let slot = self.get_entry(&row.profile_id, &row.target_id);
            if actual.as_ref() != slot.map(|s| &s.evidence) {
                return Err(invalid("replayed obligations differ from live checks"));
            }
            if !seen.insert((&row.profile_id, &row.target_id)) {
                return Err(invalid("duplicate scoped result"));
            }
            stats.evidence_coverage.record(actual.as_ref());
            if let (Some(e), Some(slot)) = (actual, slot) {
                if let Some(proof) = &slot.projection {
                    if row.generated_inputs.get("production_projection") != Some(proof.report()) {
                        return Err(invalid("projection differs from live proof"));
                    }
                    stats.reused_targets += usize::from(row.cache_hit);
                } else if let Some(witness) = &slot.declaration_witness {
                    if row.outcome.is_declaration_discharged() {
                        if row.generated_inputs.get(DECL_WITNESS_KEY)
                            != Some(&serde_json::to_value(witness)?)
                        {
                            return Err(invalid("declaration witness differs from live check"));
                        }
                        stats.reused_targets += usize::from(row.cache_hit);
                    }
                } else if slot.m2_witness.is_some() {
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
        let in_memory_hits: usize = self
            .profiles
            .values()
            .flat_map(|m| m.values())
            .map(|slot| slot.reuse_hits.load(Ordering::Relaxed))
            .sum();
        stats.reused_targets += in_memory_hits;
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

#[test]
fn projection_can_complement_only_auxiliary_source_checks() {
    use Kind::{Declaration, Exit, MemberEquation, Preservation, Progress, SourceContract};
    let facts = |kinds: &[Kind]| {
        kinds
            .iter()
            .map(|&kind| {
                let fact = Fact {
                    receipt_sha256: "a".repeat(64),
                    claims: BTreeSet::from([format!("{kind:?}")]),
                    premises: BTreeSet::from(["precondition".into()]),
                };
                (kind, fact)
            })
            .collect()
    };
    let aux = facts(&[Exit, Progress]);
    let full = facts(&[SourceContract, Preservation]);
    assert!(covers_source(&aux, &full));
    assert!(!covers_source(&facts(&[]), &full));
    assert!(!covers_source(&facts(&[Declaration]), &full));
    assert!(!covers_source(&facts(&[Exit, SourceContract]), &full));
    assert!(!covers_source(&facts(&[Progress, Preservation]), &full));
    assert!(!covers_source(&full, &full));
    assert!(!covers_source(&aux, &facts(&[SourceContract])));
    assert!(!covers_source(&aux, &facts(&[Preservation])));
    assert!(!covers_source(
        &aux,
        &facts(&[MemberEquation, SourceContract, Preservation])
    ));
}

#[test]
fn m2_witness_enforces_per_symbol_honesty_invariants() {
    let base = M2PreservationWitness {
        profile_id: "c++23-dev".into(),
        target_id: "clang:fn".into(),
        ast_body_sha256: "a".repeat(64),
        block_sha256: "b".repeat(64),
        llvm_ir_sha256: "c".repeat(64),
        object_sha256: "d".repeat(64),
        symbol_binding_kind: Some("direct-elf-symbol".into()),
        elf_symbol_name: Some("_ZN2ns2fnEv".into()),
        elf_symbol_sha256: Some("e".repeat(64)),
        antt_lib_sha256: "f".repeat(64),
        antt_receipt_sha256: "1".repeat(64),
        theorem_name: "preservation.pres_0".into(),
    };
    base.validate().unwrap();
    assert_eq!(
        base.inputs().get("elf_symbol_sha256"),
        Some(&serde_json::json!("e".repeat(64)))
    );

    // Direct binding without elf_symbol_sha256 must fail closed.
    let mut missing_sha = base.clone();
    missing_sha.elf_symbol_sha256 = None;
    assert!(missing_sha.validate().is_err());

    // Uninstantiated template unit with fabricated ELF symbol must fail closed.
    let mut fabricated = base.clone();
    fabricated.symbol_binding_kind = Some("uninstantiated-template-unit".into());
    assert!(fabricated.validate().is_err());

    // Honest uninstantiated template unit without ELF symbol passes.
    fabricated.elf_symbol_name = None;
    fabricated.elf_symbol_sha256 = None;
    fabricated.validate().unwrap();
}

#[test]
fn catalog_check_is_lock_free_across_parallel_workers_and_reconciles_deterministically() {
    use crate::CacheKeyInputs;
    use rayon::prelude::*;
    use std::sync::Arc;

    let mut entries = Vec::new();
    let mut work = Vec::new();
    for p_idx in 0..2usize {
        let pid = format!("c++23-p{p_idx}");
        for t_idx in 0..16usize {
            let tid = format!("clang:{:064x}", p_idx * 100 + t_idx + 1);
            let qname = format!("demo::fn_{p_idx}_{t_idx}");
            let src_file = "include/demo/ops.hh".to_string();
            let src_sha = format!("{:064x}", 1000 + t_idx);
            let sc_sha = format!("{:064x}", 2000 + t_idx);
            let blk_sha = format!("{:064x}", 3000 + t_idx);
            let hdr_sha = format!("{:064x}", 4000 + t_idx);
            let dep_fp = format!("{:064x}", 5000 + t_idx);

            let evidence = Evidence {
                profile_id: pid.clone(),
                target_id: tid.clone(),
                qualified_name: qname.clone(),
                source_file: src_file.clone(),
                source_sha256: src_sha.clone(),
                sidecar_sha256: sc_sha.clone(),
                block_sha256: blk_sha.clone(),
                facts: BTreeMap::from([(
                    Kind::SourceContract,
                    Fact {
                        receipt_sha256: format!("{:064x}", 6000 + t_idx),
                        claims: BTreeSet::from(["clause_0".into()]),
                        premises: BTreeSet::new(),
                    },
                )]),
            };
            entries.push(evidence);

            let closure = TargetDependencyClosure {
                profile_id: pid.clone(),
                target_id: tid.clone(),
                qualified_name: qname.clone(),
                source_relpath: src_file.clone(),
                sidecar_relpath: format!("{src_file}.contracts.hpp"),
                source_sha256: src_sha.clone(),
                sidecar_sha256: sc_sha.clone(),
                preamble_sha256: blk_sha.clone(),
                block_sha256: blk_sha,
                transitive_headers_sha256: hdr_sha.clone(),
                dependency_fingerprint: dep_fp.clone(),
                transitive_selected_includes: Arc::default(),
                transitive_all_headers: Arc::default(),
                dependencies: Vec::new(),
                closure_complete: true,
            };
            let prepared = CacheKeyInputs {
                profile_id: pid.clone(),
                profile_configuration_fingerprint: format!("{:064x}", 7000 + p_idx),
                target_id: tid,
                qualified_name: qname,
                strategy: "modular".into(),
                proof_scope: ProofScope::Full,
                source_sha256: src_sha,
                sidecar_sha256: sc_sha,
                transitive_headers_sha256: hdr_sha,
                dependency_fingerprint: dep_fp,
                boundary_registry_sha256: "a".repeat(64),
                toolchain_digest: "b".repeat(64),
                theorem_digest: format!("{:064x}", 8000 + t_idx),
                assumptions: Vec::new(),
                progress_premises: Vec::new(),
                generator_input_sha256: None,
                generated_output_sha256: None,
            }
            .prepare()
            .unwrap();
            work.push((closure, prepared));
        }
    }

    let catalog = Catalog::new(entries).unwrap();
    // Pass 1: all 32 targets checked concurrently in parallel.
    let first_pass: Vec<TargetCheckOutput> = work
        .par_iter()
        .map(|(c, p)| catalog.check(c, p).unwrap())
        .collect();
    // Pass 2: all 32 targets re-checked concurrently -> every target records 1 reuse hit.
    let second_pass: Vec<TargetCheckOutput> = work
        .par_iter()
        .map(|(c, p)| catalog.check(c, p).unwrap())
        .collect();
    assert_eq!(first_pass.len(), 32);
    for (a, b) in first_pass.iter().zip(&second_pass) {
        assert_eq!(a.outcome, b.outcome);
        assert_eq!(a.checks, b.checks);
        assert_eq!(a.obligations, b.obligations);
        assert_eq!(a.generated_inputs, b.generated_inputs);
    }

    let rows: Vec<BundledTargetVerdict> = work
        .iter()
        .zip(first_pass)
        .map(|((c, p), out)| BundledTargetVerdict {
            profile_id: c.profile_id.clone(),
            target_id: c.target_id.clone(),
            qualified_name: c.qualified_name.clone(),
            source_file: c.source_relpath.clone(),
            sidecar_file: c.sidecar_relpath.clone(),
            annotation_status: AnnotationStatus::Ready,
            outcome: out.outcome,
            proof_input_key: p.key().to_string(),
            theorem_digest: p.inputs().theorem_digest.clone(),
            source_sha256: c.source_sha256.clone(),
            sidecar_sha256: c.sidecar_sha256.clone(),
            transitive_headers_sha256: c.transitive_headers_sha256.clone(),
            dependency_fingerprint: c.dependency_fingerprint.clone(),
            assumptions: Vec::new(),
            matched_boundaries: Vec::new(),
            progress: contracts_schema::ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: Vec::new(),
            },
            checks: out.checks,
            generated_inputs: out.generated_inputs,
            cache_hit: false,
            target_sha256: String::new(),
        })
        .collect();
    let stats = catalog.reconcile(&rows).unwrap();
    assert_eq!(stats.checked_targets, 32);
    assert_eq!(stats.reused_targets, 32);

    // Changing proof_input_key on an already-checked target must fail closed.
    let (ref c0, ref p0) = work[0];
    let mut mutated_inputs = p0.inputs().clone();
    mutated_inputs.theorem_digest = "f".repeat(64);
    let mutated_prepared = mutated_inputs.prepare().unwrap();
    assert!(catalog.check(c0, &mutated_prepared).is_err());
}
