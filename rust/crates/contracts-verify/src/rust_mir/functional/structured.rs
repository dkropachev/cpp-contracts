//! One preparation path for execution and for reconstructing a build's exact
//! expected theorem, input digest, exit obligations and external premises.
use super::*;
use crate::vc::ConcreteCounterexample;
use contracts_frontend_rust::{RustDefinition, Translation};
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex, sha256_bytes};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(super) enum Kind {
    SharedCopy,
    Variant,
    BorrowedRecord,
    Projection,
    Slice,
    Vector,
    Iterator,
    Transaction {
        depth: usize,
        returns_sha256: Option<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StructuredObligation {
    kind: Kind,
    observation_sha256: String,
    input_sha256: String,
    premises: Vec<ActiveBoundary>,
}

impl StructuredObligation {
    fn name(&self, target: &str, meta: &ContractMetadata) -> Result<String, VerifyError> {
        let digest = canonical_json_sha256(&(
            target,
            meta,
            &self.kind,
            &self.observation_sha256,
            &self.premises,
        ))?;
        let prefix = match self.kind {
            Kind::Variant => "payload",
            Kind::Transaction { .. } => "transaction",
            Kind::SharedCopy => "shared_copy",
            Kind::BorrowedRecord => "borrowed_record",
            Kind::Projection | Kind::Slice | Kind::Vector | Kind::Iterator => "sequence",
        };
        Ok(format!("{prefix}_{digest}"))
    }

    fn domain(&self) -> VerificationDomain {
        match self.kind {
            Kind::Iterator | Kind::Vector | Kind::Slice => VerificationDomain::Collections,
            _ => VerificationDomain::Structured,
        }
    }

    pub(super) fn is_transaction(&self) -> bool {
        matches!(self.kind, Kind::Transaction { .. })
    }

    pub fn checks_exits(&self) -> bool {
        matches!(
            self.kind,
            Kind::Projection
                | Kind::Slice
                | Kind::Vector
                | Kind::Iterator
                | Kind::Transaction { .. }
        )
    }

    /// For a transaction the compiler tree also determines the exact
    /// independent return proof. Its theorem name is common to many targets.
    pub fn accepts_progress(&self, check: &AnTTReceipt) -> bool {
        match &self.kind {
            Kind::Transaction { returns_sha256, .. } => {
                check.dual_kernel.shown_theorems == [super::super::progress::CFG_RETURNS]
                    && returns_sha256.as_ref().is_some_and(|digest| {
                        check.input_digests.get("src/Lib.antt") == Some(digest)
                    })
            }
            _ => true,
        }
    }

    /// Called after integrity checking the receipt. Neither the domain nor
    /// the theorem stem alone can classify a compiler-linked obligation.
    pub fn checked_domain(
        &self,
        target: &str,
        meta: &ContractMetadata,
        boundaries: &[ActiveBoundary],
        receipt: &AnTTReceipt,
    ) -> Option<VerificationDomain> {
        if !is_valid_sha256_hex(&self.observation_sha256)
            || receipt.verdict != DualKernelVerdict::Passed
            || receipt.dual_kernel.shown_theorems
                != [format!("obligations.{}", self.name(target, meta).ok()?)]
            || receipt.input_digests.get("src/Lib.antt")? != &self.input_sha256
            || receipt.input_digests.get("src/Structured.antt")?
                != &sha256_bytes(
                    contracts_antt::find_library("verification/Structured")?
                        .content
                        .as_bytes(),
                )
            || self.premises.is_empty() == matches!(self.kind, Kind::Iterator | Kind::Vector)
            || self.premises.iter().any(|p| !boundaries.contains(p))
        {
            return None;
        }
        Some(self.domain())
    }
}

pub(super) struct Plan {
    pub kind: Kind,
    pub observation: Value,
    pub equation: String,
    pub witness: Option<ConcreteCounterexample>,
    pub premises: Vec<ActiveBoundary>,
}

struct Prepared {
    expected: StructuredObligation,
    name: String,
    source: String,
    diagnostic: String,
    witness: Option<ConcreteCounterexample>,
}

fn prepare(
    raw: &RawRustFunction,
    target: &str,
    meta: &ContractMetadata,
) -> Result<Option<Prepared>, VerifyError> {
    let [post] = meta.ensures.as_slice() else {
        return Ok(None);
    };
    if !raw.mir_safety["mir_sha256"]
        .as_str()
        .is_some_and(is_valid_sha256_hex)
    {
        return Ok(None);
    }
    let facts = &raw.mir_safety["functional_facts"];
    let clause: String = post.split_whitespace().collect();
    let plan = transaction::plan(raw, target, meta, &facts["transaction"], &clause)
        .or_else(|| sequence::plan(raw, target, meta, &facts["sequence"], &clause))
        .or_else(|| payload::plan(raw, target, meta, &clause));
    let Some(plan) = plan else { return Ok(None) };
    let mut expected = StructuredObligation {
        kind: plan.kind,
        observation_sha256: canonical_json_sha256(&(
            &raw.def_hash,
            &raw.mir_safety["mir_sha256"],
            &plan.observation,
        ))?,
        input_sha256: String::new(),
        premises: plan.premises,
    };
    let name = expected.name(target, meta)?;
    let equation = plan.equation;
    let source = if let Kind::Transaction { depth, .. } = expected.kind {
        transaction::source(&name, &equation, depth)
    } else if expected.checks_exits() {
        let theorem = if expected.kind == Kind::Iterator {
            format!("pub {name} : (initial : Cells) → {equation}\n{name} empty = refl\n{name} (push x xs) = refl\n")
        } else {
            format!("pub {name} : (env : ℕ → ℕ) → (incoming : ℕ) → (suffix : Cells) → {equation}\n{name} env incoming suffix = refl\n")
        };
        format!(
            "pub mod Structured\n\
             from Prim.Native.Nat use ℕ\n\
             from std.Bool use true, ◌&&◌\n\
             from std.Path use refl, ◌≡◌\n\
             from obligations.Structured use Cells, empty, push, within, read_cell, write_cell, remaining, first_cell, observed, packed, integer, next_spec\n\n{theorem}"
        )
    } else {
        let record = if expected.kind == Kind::BorrowedRecord {
            "from obligations.Structured use Value, borrowed, integer\n\npub data Pair : Type 0 where\n  pair : ℕ → Value → ℕ → Value → Pair\n\n"
        } else {
            ""
        };
        format!(
            "pub mod Structured\n\
             from Prim.Native.Nat use ℕ\n\
             from std.Path use refl, ◌≡◌\n\
             from obligations.Structured use build, packed, push, empty, gather\n\n\
             {record}pub {name} : (env : ℕ → ℕ) → {equation}\n\
             {name} env = refl\n"
        )
    };
    expected.input_sha256 = sha256_bytes(source.as_bytes());
    let diagnostic = format!(
        "{} {clause} MIR {} {} formula {equation}",
        raw.qualified_name, raw.mir_safety["mir_sha256"], plan.observation
    );
    Ok(Some(Prepared {
        expected,
        name,
        source,
        diagnostic,
        witness: plan.witness,
    }))
}

/// Rebuild from the compiler observations, independently of proof outcomes.
pub fn structured_obligation(
    raw: &RawRustFunction,
    def: &RustDefinition,
) -> Result<Option<StructuredObligation>, VerifyError> {
    let Some(meta) = &def.annotation else {
        return Ok(None);
    };
    if matches!(def.translation, Translation::Shared { .. }) {
        return Ok(None);
    }
    Ok(prepare(raw, &def.id, meta)?.map(|p| p.expected))
}

pub(super) fn prove<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target: &str,
    meta: &ContractMetadata,
    batch: &MirBatch<'_, E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    let Some(Prepared {
        expected,
        name,
        source,
        diagnostic,
        witness,
    }) = prepare(raw, target, meta)?
    else {
        return Ok(None);
    };
    let domain = expected.domain();
    let family = match domain {
        VerificationDomain::Structured => FunctionalFamily::StructsAndOpaqueBuilders,
        _ => FunctionalFamily::CollectionsAndBuffers,
    };
    if let Some(witness) = witness {
        let mut fv = violated_functional(
            family,
            target,
            format!("{} {diagnostic}", witness.explanation),
        )?;
        fv.active_boundaries = expected.premises;
        let mut verdict = functional_verdict_to_target(fv, raw, domain, batch);
        verdict.counterexamples.push(witness);
        return Ok(Some(verdict));
    }
    let mut project = AnTTProjectInput::new("obligations");
    project.add_packaged_library_as("verification/Structured", "src/Structured.antt")?;
    project.add_file("src/Lib.antt", source);
    let id = format!("obligations.{name}");
    project.show_theorem(id.clone());
    let mut proof = execute_functional_project(
        family,
        target,
        &project,
        id,
        expected.premises.clone(),
        build_progress_record(ProofStatus::Unproved, Vec::new())?,
        diagnostic.clone(),
        batch.engine,
    )?;
    if !proof.proof_status.is_discharged() {
        proof.diagnostic = format!("{diagnostic}\n{}", proof.diagnostic);
    }
    let verdict = functional_verdict_to_target(proof, raw, domain, batch);
    if verdict.proof_status.is_discharged()
        && verdict.antt_receipt.as_ref().and_then(|check| {
            expected.checked_domain(target, meta, &verdict.active_boundaries, check)
        }) != Some(domain)
    {
        return Err(VerifyError::IntegrityViolation(format!(
            "wrong structured proof for {target}"
        )));
    }
    if expected.checks_exits() {
        Ok(Some(verdict))
    } else {
        super::super::structural::check_return_exits(raw, meta, batch, verdict)
    }
}
