//! Deterministic JSON/text/Markdown/SARIF verification evidence and
//! cryptographically sealed `VerificationReceipt`.

use contracts_antt::embedded_manifest_sha256;
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, to_pretty_canonical_json_string, ProofStatus,
    TheoremStrength,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::classify::{aggregate_proof_status, validate_target_verdict};
use crate::error::VerifyError;
use crate::model::TargetVerdict;

/// Schema version for `VerificationReceipt`.
pub const VERIFICATION_RECEIPT_SCHEMA_VERSION: u32 = 1;

/// Receipt kind identifier.
pub const VERIFICATION_RECEIPT_KIND: &str = "contracts-verification-report";

/// Position in the independently computed plan for this Cargo profile.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeatureSelection {
    pub plan_sha256: String,
    pub request: usize,
}

/// Separate rustc invocation emitted by a requested dependency during a
/// parent Cargo build. Never infer dependency membership from display paths.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustDependency {
    /// Explicitly checked during the Cargo build, with no import into the
    /// parent. These verdicts never discharge parent calls.
    pub compiled_only: bool,
    pub package: String,
    pub crate_name: String,
    pub provider: String,
    pub compiler_sha256: String,
    /// rustc symbol and DefPathHash for each monomorphized item, not a proof.
    /// Absent for metadata-only source checks.
    pub instance_ids: Option<Vec<(String, String)>>,
    pub target_ids: Vec<String>,
}

/// One Cargo invocation in a source verification run. The digest covers
/// compiler inputs and the extracted functions, independently of the verdicts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustBuild {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub feature_selection: Option<FeatureSelection>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dependencies: Vec<RustDependency>,
    /// Crates actually loaded by this parent rustc invocation.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub resolved_providers: Vec<(String, String)>,
    pub profile: String,
    pub cargo_profile: String,
    pub cargo_check: bool,
    pub target_triple: String,
    pub crate_name: String,
    pub package: String,
    pub target: Vec<String>,
    pub features: Vec<String>,
    pub no_default_features: bool,
    pub compiler_sha256: String,
    /// rustc symbol and DefPathHash for each monomorphized item, not a proof.
    /// Absent for metadata-only source checks.
    pub instance_ids: Option<Vec<(String, String)>>,
    pub target_ids: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub specializations: Option<crate::rust_mir::specialization::Report>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub memory: Option<crate::rust_mir::memory::Report>,
    /// Dispatch within a verified direct await, scoped to an emitted coroutine.
    /// A selected target still needs a separate callee and destructor proof.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub poll_dispatch: Vec<crate::rust_mir::poll_dispatch::Report>,
    /// Metadata from the same rustc definitions, in target_ids order.
    pub annotations: Vec<Option<contracts_frontend_rust::ContractMetadata>>,
    /// Invocation spans for direct contract attributes. Inherited contracts
    /// and derives do not introduce additional source declarations.
    pub direct_contracts: std::collections::BTreeMap<String, contracts_ir::shared_ir::SourceSpan>,
    pub delegations: Vec<crate::rust_mir::delegations::Delegations>,
    /// Local ordering proofs, separate from the progress inventory.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub registrations:
        std::collections::BTreeMap<String, crate::rust_mir::progress::registration::Registration>,
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub resolutions: std::collections::BTreeMap<
        String,
        crate::rust_mir::progress::registration::resolution::Resolution,
    >,
    /// Expected structured theorems reconstructed from the same compiler pass.
    pub structured: Vec<Option<crate::rust_mir::functional::StructuredObligation>>,
}

/// Deterministic, canonical JSON verification report with SHA-256 integrity seal.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub suite: String,
    pub profile: String,
    pub overall_status: ProofStatus,
    pub library_manifest_sha256: String,
    pub target_count: usize,
    pub proved_count: usize,
    pub conditional_count: usize,
    pub violated_count: usize,
    pub unproved_count: usize,
    pub unsupported_count: usize,
    pub tool_error_count: usize,
    #[serde(default)]
    pub unlowered_clause_count: usize,
    #[serde(default)]
    pub structural_ast_audit_count: usize,
    #[serde(default)]
    pub semantic_vc_proved_count: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rust_builds: Vec<RustBuild>,
    pub verdicts: Vec<TargetVerdict>,
    pub receipt_sha256: String,
}

#[derive(Serialize)]
struct ReceiptPayload<'a> {
    conditional_count: usize,
    kind: &'a str,
    library_manifest_sha256: &'a str,
    overall_status: ProofStatus,
    profile: &'a str,
    proved_count: usize,
    schema_version: u32,
    semantic_vc_proved_count: usize,
    structural_ast_audit_count: usize,
    suite: &'a str,
    target_count: usize,
    tool_error_count: usize,
    unlowered_clause_count: usize,
    unproved_count: usize,
    unsupported_count: usize,
    #[serde(skip_serializing_if = "<[RustBuild]>::is_empty")]
    rust_builds: &'a [RustBuild],
    verdicts: &'a [TargetVerdict],
    violated_count: usize,
}

impl VerificationReceipt {
    /// Build, validate, and seal a `VerificationReceipt` from target verdicts.
    pub fn build(
        suite: impl Into<String>,
        profile: impl Into<String>,
        verdicts: Vec<TargetVerdict>,
    ) -> Result<Self, VerifyError> {
        Self::build_with_inventory(suite, profile, verdicts, Vec::new())
    }

    pub fn build_with_inventory(
        suite: impl Into<String>,
        profile: impl Into<String>,
        verdicts: Vec<TargetVerdict>,
        rust_builds: Vec<RustBuild>,
    ) -> Result<Self, VerifyError> {
        for v in &verdicts {
            validate_target_verdict(v)?;
        }
        let overall_status = aggregate_proof_status(&verdicts);
        let proved_count = verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Proved)
            .count();
        let conditional_count = verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Conditional)
            .count();
        let violated_count = verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Violated)
            .count();
        let unproved_count = verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Unproved)
            .count();
        let unsupported_count = verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Unsupported)
            .count();
        let tool_error_count = verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::ToolError)
            .count();
        let unlowered_clause_count: usize = verdicts.iter().map(|v| v.unlowered_clause_count).sum();
        let structural_ast_audit_count = verdicts
            .iter()
            .filter(|v| {
                v.proof_status.is_discharged()
                    && v.theorem_strength == Some(TheoremStrength::StructuralAstAudit)
            })
            .count();
        let semantic_vc_proved_count = verdicts
            .iter()
            .filter(|v| {
                v.proof_status.is_discharged()
                    && v.theorem_strength == Some(TheoremStrength::SemanticVcProved)
            })
            .count();

        let mut receipt = Self {
            schema_version: VERIFICATION_RECEIPT_SCHEMA_VERSION,
            kind: VERIFICATION_RECEIPT_KIND.to_string(),
            suite: suite.into(),
            profile: profile.into(),
            overall_status,
            library_manifest_sha256: embedded_manifest_sha256(),
            target_count: verdicts.len(),
            proved_count,
            conditional_count,
            violated_count,
            unproved_count,
            unsupported_count,
            tool_error_count,
            unlowered_clause_count,
            structural_ast_audit_count,
            semantic_vc_proved_count,
            rust_builds,
            verdicts,
            receipt_sha256: String::new(),
        };
        receipt.receipt_sha256 = receipt.compute_sha256()?;
        // The owned verdicts were validated above. Only the seal has changed.
        receipt.validate_header()?;
        Ok(receipt)
    }

    /// Compute the deterministic SHA-256 over the canonical JSON payload.
    pub fn compute_sha256(&self) -> Result<String, VerifyError> {
        let payload = ReceiptPayload {
            conditional_count: self.conditional_count,
            kind: &self.kind,
            library_manifest_sha256: &self.library_manifest_sha256,
            overall_status: self.overall_status,
            profile: &self.profile,
            proved_count: self.proved_count,
            schema_version: self.schema_version,
            semantic_vc_proved_count: self.semantic_vc_proved_count,
            structural_ast_audit_count: self.structural_ast_audit_count,
            suite: &self.suite,
            target_count: self.target_count,
            tool_error_count: self.tool_error_count,
            unlowered_clause_count: self.unlowered_clause_count,
            unproved_count: self.unproved_count,
            unsupported_count: self.unsupported_count,
            rust_builds: &self.rust_builds,
            verdicts: &self.verdicts,
            violated_count: self.violated_count,
        };
        Ok(canonical_json_sha256(&payload)?)
    }

    fn validate_header(&self) -> Result<(), VerifyError> {
        if self.schema_version != VERIFICATION_RECEIPT_SCHEMA_VERSION
            || self.kind != VERIFICATION_RECEIPT_KIND
        {
            return Err(VerifyError::IntegrityViolation(
                "invalid VerificationReceipt schema_version or kind".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.library_manifest_sha256) {
            return Err(VerifyError::IntegrityViolation(
                "library_manifest_sha256 is not a valid lowercase 64-hex SHA-256".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.receipt_sha256) {
            return Err(VerifyError::IntegrityViolation(
                "receipt_sha256 is not a valid lowercase 64-hex SHA-256".to_string(),
            ));
        }
        Ok(())
    }

    /// Re-validate every verdict invariant and the canonical `receipt_sha256` seal.
    pub fn verify_integrity(&self) -> Result<(), VerifyError> {
        self.validate_header()?;
        for build in &self.rust_builds {
            if build
                .registrations
                .keys()
                .chain(build.resolutions.keys())
                .any(|id| !build.target_ids.contains(id))
            {
                return Err(VerifyError::IntegrityViolation(
                    "waker evidence outside the compiler inventory".into(),
                ));
            }
            if let Some(memory) = &build.memory {
                memory.verify_integrity(build)?;
            }
        }
        for v in &self.verdicts {
            validate_target_verdict(v)?;
        }
        let actual_proved = self
            .verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Proved)
            .count();
        let actual_conditional = self
            .verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Conditional)
            .count();
        let actual_violated = self
            .verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Violated)
            .count();
        let actual_unproved = self
            .verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Unproved)
            .count();
        let actual_unsupported = self
            .verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::Unsupported)
            .count();
        let actual_tool_error = self
            .verdicts
            .iter()
            .filter(|v| v.proof_status == ProofStatus::ToolError)
            .count();
        let actual_unlowered: usize = self
            .verdicts
            .iter()
            .map(|v| v.unlowered_clause_count)
            .sum();
        let actual_structural_ast_audit = self
            .verdicts
            .iter()
            .filter(|v| {
                v.proof_status.is_discharged()
                    && v.theorem_strength == Some(TheoremStrength::StructuralAstAudit)
            })
            .count();
        let actual_semantic_vc_proved = self
            .verdicts
            .iter()
            .filter(|v| {
                v.proof_status.is_discharged()
                    && v.theorem_strength == Some(TheoremStrength::SemanticVcProved)
            })
            .count();
        if self.target_count != self.verdicts.len()
            || self.proved_count != actual_proved
            || self.conditional_count != actual_conditional
            || self.violated_count != actual_violated
            || self.unproved_count != actual_unproved
            || self.unsupported_count != actual_unsupported
            || self.tool_error_count != actual_tool_error
            || self.unlowered_clause_count != actual_unlowered
            || self.structural_ast_audit_count != actual_structural_ast_audit
            || self.semantic_vc_proved_count != actual_semantic_vc_proved
        {
            return Err(VerifyError::IntegrityViolation(
                "VerificationReceipt status counters disagree with verdicts".to_string(),
            ));
        }
        let expected_overall = aggregate_proof_status(&self.verdicts);
        if self.overall_status != expected_overall {
            return Err(VerifyError::IntegrityViolation(format!(
                "overall_status `{}` disagrees with verdicts `{expected_overall}`",
                self.overall_status
            )));
        }
        let expected_sha = self.compute_sha256()?;
        if self.receipt_sha256 != expected_sha {
            return Err(VerifyError::IntegrityViolation(format!(
                "receipt_sha256 mismatch: expected `{expected_sha}`, got `{}`",
                self.receipt_sha256
            )));
        }
        Ok(())
    }

    /// Return `true` iff every target achieved `Proved` or `Conditional` (no violations/errors).
    pub fn passed(&self) -> bool {
        matches!(
            self.overall_status,
            ProofStatus::Proved | ProofStatus::Conditional
        ) && self.target_count > 0
    }

    /// Render pretty canonical JSON.
    pub fn to_canonical_json(&self) -> Result<String, VerifyError> {
        Ok(to_pretty_canonical_json_string(self)?)
    }

    /// Render concise human-readable text table.
    pub fn to_human_text(&self) -> String {
        let mut s = String::new();
        s.push_str(&format!(
            "contracts verify — suite: {} | profile: {} | status: {}\n",
            self.suite,
            self.profile,
            self.overall_status.to_string().to_uppercase()
        ));
        s.push_str(&format!(
            "  Targets: {} (proved={}, conditional={}, violated={}, unproved={}, unsupported={}, tool-error={}, unlowered-clauses={}, structural-ast-audit={}, semantic-vc-proved={})\n",
            self.target_count,
            self.proved_count,
            self.conditional_count,
            self.violated_count,
            self.unproved_count,
            self.unsupported_count,
            self.tool_error_count,
            self.unlowered_clause_count,
            self.structural_ast_audit_count,
            self.semantic_vc_proved_count
        ));
        s.push_str(&format!("  Receipt SHA-256: {}\n\n", self.receipt_sha256));
        s.push_str(&format!(
            "  {:<44} {:<14} {:<10} {:<12} {:<12}\n",
            "TARGET", "DOMAIN", "ANNOTATION", "PROOF", "PROGRESS"
        ));
        for v in &self.verdicts {
            s.push_str(&format!(
                "  {:<44} {:<14} {:<10} {:<12} {:<12}\n",
                v.target_id,
                v.domain.as_str(),
                v.annotation_status.to_string(),
                v.proof_status.to_string(),
                v.progress.outcome.to_string()
            ));
            if let Some(ref diag) = v.diagnostic {
                s.push_str(&format!("      diagnostic: {diag}\n"));
            }
            for cex in &v.counterexamples {
                s.push_str(&format!("      counterexample: {}\n", cex.explanation));
            }
        }
        s
    }

    /// Render Markdown summary table.
    pub fn to_markdown(&self) -> String {
        let mut s = String::new();
        s.push_str("# Contracts Verification Report\n\n");
        s.push_str(&format!(
            "- **Suite:** `{}`\n- **Profile:** `{}`\n- **Overall Proof Status:** `{}`\n- **Unlowered Clauses:** `{}`\n- **Theorem Strength:** `structural-ast-audit={}`, `semantic-vc-proved={}`\n- **Receipt SHA-256:** `{}`\n\n",
            self.suite,
            self.profile,
            self.overall_status,
            self.unlowered_clause_count,
            self.structural_ast_audit_count,
            self.semantic_vc_proved_count,
            self.receipt_sha256
        ));
        s.push_str("| Target | Domain | Annotation | Proof Status | Progress | Discharged by Safety |\n");
        s.push_str("| --- | --- | --- | --- | --- | --- |\n");
        for v in &self.verdicts {
            s.push_str(&format!(
                "| `{}` | `{}` | `{}` | `{}` | `{}` | `{}` |\n",
                v.target_id,
                v.domain.as_str(),
                v.annotation_status,
                v.proof_status,
                v.progress.outcome,
                v.progress.discharged_by_safety
            ));
        }
        s
    }

    /// Render SARIF v2.1.0 report.
    pub fn to_sarif(&self) -> Value {
        let results: Vec<Value> = self
            .verdicts
            .iter()
            .map(|v| {
                let level = match v.proof_status {
                    ProofStatus::Violated | ProofStatus::ToolError => "error",
                    ProofStatus::Unproved | ProofStatus::Unsupported => "warning",
                    ProofStatus::Conditional
                    | ProofStatus::Proved
                    | ProofStatus::NonCallable
                    | ProofStatus::InterfaceContract
                    | ProofStatus::AssumedBoundary => "note",
                };
                let rule_id = if v.unlowered_clause_count > 0 {
                    "contracts.verify.unlowered-clause".to_string()
                } else {
                    format!("contracts.verify.{}", v.domain.as_str())
                };
                json!({
                    "ruleId": rule_id,
                    "level": level,
                    "message": {
                        "text": format!(
                            "{}: proof_status={}, annotation_status={}, progress={} (discharged_by_safety={}){}{}{}",
                            v.target_id,
                            v.proof_status,
                            v.annotation_status,
                            v.progress.outcome,
                            v.progress.discharged_by_safety,
                            v.theorem_strength.map(|s| format!(", theorem_strength={}", s.as_str())).unwrap_or_default(),
                            if v.unlowered_clause_count > 0 {
                                format!(", unlowered_clause_count={}", v.unlowered_clause_count)
                            } else {
                                String::new()
                            },
                            v.diagnostic.as_deref().map(|d| format!(" — {d}")).unwrap_or_default()
                        )
                    },
                    "locations": [{
                        "physicalLocation": {
                            "artifactLocation": { "uri": v.source_file }
                        }
                    }],
                    "properties": {
                        "unlowered_clause_count": v.unlowered_clause_count,
                        "theorem_strength": v.theorem_strength.map(TheoremStrength::as_str),
                        "counterexamples": v.counterexamples,
                    }
                })
            })
            .collect();
        json!({
            "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
            "version": "2.1.0",
            "runs": [{
                "tool": {
                    "driver": {
                        "name": "contracts",
                        "informationUri": "https://github.com/dkropachev/cpp-contracts",
                        "version": env!("CARGO_PKG_VERSION")
                    }
                },
                "properties": {
                    "overall_status": self.overall_status.to_string(),
                    "unlowered_clause_count": self.unlowered_clause_count,
                    "structural_ast_audit_count": self.structural_ast_audit_count,
                    "semantic_vc_proved_count": self.semantic_vc_proved_count,
                },
                "results": results
            }]
        })
    }
}
