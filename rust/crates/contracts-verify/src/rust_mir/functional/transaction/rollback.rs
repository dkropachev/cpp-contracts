//! Error and frame requirements for one independently selected length.
//! Reuse the transaction extractor's ordered writes and inline contract cases.
use super::*;
use crate::expectations::ScalarCheck;
use contracts_antt::AnTTRunner;
use contracts_frontend_rust::RustDefinition;
use contracts_schema::{
    canonical_json_sha256,
    expectations::{Binding, Expectation},
    sha256_bytes,
};
use serde_json::json;
use std::path::Path;

#[derive(Clone, Debug)]
pub struct Rollback {
    raw: RawRustFunction,
    id: String,
    source_sha256: String,
    meta: ContractMetadata,
    expected: structured::StructuredObligation,
}

impl Rollback {
    pub(crate) fn capture(
        raw: &RawRustFunction,
        def: &RustDefinition,
    ) -> Result<Option<Self>, VerifyError> {
        if raw.mir_safety["functional_facts"]["transaction"].is_null() {
            return Ok(None);
        }
        let (Some(meta), Some(hash), Some(expected)) = (
            &def.annotation,
            &def.source_sha256,
            structured::structured_obligation(raw, def)?,
        ) else {
            return Ok(None);
        };
        if !expected.is_transaction() {
            return Ok(None);
        }
        Ok(Some(Self {
            raw: raw.clone(),
            id: def.id.clone(),
            source_sha256: hash.clone(),
            meta: meta.clone(),
            expected,
        }))
    }

    pub fn checked(&self, verdict: &TargetVerdict) -> bool {
        verdict.target_id == self.id
            && verdict.source_file == self.raw.source.begin.file
            && verdict.qualified_name == self.raw.qualified_name
            && verdict.proof_status == ProofStatus::Proved
            && verdict.active_boundaries.is_empty()
            && verdict.antt_receipt.as_ref().is_some_and(|receipt| {
                self.expected
                    .checked_domain(&self.id, &self.meta, &[], receipt)
                    == Some(VerificationDomain::Structured)
            })
            && verdict.progress.outcome == ProofStatus::Proved
            && verdict.progress.premises.is_empty()
            && !verdict.progress.discharged_by_safety
            && verdict.conjunct_receipts.iter().any(|c| {
                c.verdict == DualKernelVerdict::Passed && self.expected.accepts_progress(c)
            })
    }

    pub fn verify(
        &self,
        root: &Path,
        e: &Expectation,
        profile: &str,
        inventory: &str,
        prove: bool,
        mutate: bool,
    ) -> Result<ScalarCheck, String> {
        let Binding::RustRollback {
            source,
            qualified_name,
            parameters,
            targets,
        } = &e.binding
        else {
            return Err("expected a Rust rollback binding".into());
        };
        let [input, out] = parameters.as_slice() else {
            return Err("expected input slice and output buffer".into());
        };
        let raw = &self.raw;
        if targets.get(profile) != Some(&self.id)
            || raw.qualified_name != *qualified_name
            || raw.source.begin.file != *source
            || self.meta.modifies != *parameters
            || !e.assumptions.is_empty()
            || !e.exclusions.is_empty()
        {
            return Err(format!(
                "incomplete Rust transaction binding for {}",
                self.id
            ));
        }
        let path =
            contracts_schema::strict_contained_path(root, source).map_err(|err| err.to_string())?;
        let bytes = contracts_schema::read_regular_bytes(&path).map_err(|err| err.to_string())?;
        if !bytes
            .get(raw.source.begin.offset as usize..raw.source.end.offset as usize)
            .is_some_and(|b| sha256_bytes(b) == self.source_sha256)
        {
            return Err(format!("Rust transaction source changed for {}", self.id));
        }
        // The entire supported grammar has one length and one constant
        // payload. Reject omitted, extra or aliased state observations.
        let n = (0..=16usize)
            .find(|n| e.trigger == format!("{input}.len() == {n}"))
            .ok_or("expected a reachable exact input length in 0..=16")?;
        let code = (0..=u8::MAX)
            .find(|c| {
                e.property
                    == format!(
                        "result == err({c}) && {input} == old({input}) && {out} == old({out})"
                    )
            })
            .ok_or("expected a complete Rust error payload and unchanged input and output")?;
        let evidence = &raw.mir_safety["functional_facts"]["transaction"];
        let fact = Evidence::deserialize(evidence).map_err(|e| e.to_string())?;
        if !(1..=16).contains(&fact.width) {
            return Err("unsupported rollback output width".into());
        }
        let [clause] = self.meta.ensures.as_slice() else {
            return Err("missing Rust transaction postcondition".into());
        };
        let normalized: String = clause.split_whitespace().collect();
        let cases = cases(&normalized, input, Some(out), fact.width)
            .ok_or("unsupported Rust transaction")?;
        let case = cases
            .get(n)
            .or_else(|| cases.last())
            .ok_or("empty Rust transaction")?;
        let required = Exit {
            ok: false,
            payload: Byte::Constant(code),
            consumed: 0,
            output: (0..fact.width).map(Byte::Initial).collect(),
        };
        if case.expected != required {
            return Err(format!(
                "{} length {n}: contract permits {:?}, required {required:?}",
                self.id, case.expected
            ));
        }
        let mut leaves = Vec::new();
        let body = fact
            .tree
            .lower(fact.width, &mut vec![], &mut 0, &mut leaves)
            .ok_or("unsupported Rust transaction path")?;
        let leaf = leaves
            .get(fact.tree.leaf_index(n))
            .ok_or("missing transaction path")?;
        if leaf.required > n || leaf.actual != required {
            return Err(format!(
                "MIR contradicts rollback at length {n} in {}",
                self.id
            ));
        }
        let key = canonical_json_sha256(&(
            profile,
            inventory,
            &self.id,
            &self.source_sha256,
            &self.expected,
            e,
            n,
            code,
        ))
        .map_err(|e| e.to_string())?;
        let source = render(&key, n, code, &body, &case.expected, &required);
        let mut project = AnTTProjectInput::new("obligations");
        project
            .add_packaged_library_as("verification/Structured", "src/Structured.antt")
            .map_err(|err| err.to_string())?;
        project.add_file("src/Lib.antt", source);
        for role in [
            "activation",
            "nonvacuous",
            "implementation",
            "implication",
            "payload_change",
            "frame_change",
        ] {
            project.show_theorem(format!("obligations.{role}_{key}"));
        }
        let receipt = AnTTRunner::discover()
            .and_then(|r| r.verify_project(&project))
            .map_err(|err| format!("{} Rust rollback: {err}", self.id))?;
        crate::shared_scalar::check_scalar_receipt(&receipt, &project)
            .map_err(|err| err.to_string())?;
        if receipt.verdict != DualKernelVerdict::Passed {
            return Err(format!("unproved Rust rollback for {}", self.id));
        }
        Ok(ScalarCheck {
            satisfiable: true,
            non_vacuous: true,
            implication_proved: prove,
            source_proved: prove,
            evidence: json!({"target":self.id,"inventory_sha256":inventory,
                "source_sha256":self.source_sha256,"input_sha256":key,
                "contract":self.meta,"checked_obligation":self.expected,
                "activation":{"input":vec![0u8;n],"output":vec![0u8;fact.width],"path":leaf.path},
                "property":{"error":code,"consumed":0,"unchanged_output":true},
                "controls":{"payload_change":mutate,"frame_change":mutate},"receipt":receipt}),
            ..Default::default()
        })
    }
}

fn render(key: &str, n: usize, code: u8, body: &str, contract: &Exit, required: &Exit) -> String {
    let term = |e: &Exit| e.term(0, cells(e.output.iter().map(|b| b.term()), "empty"));
    let contract = term(contract);
    let expected = term(required);
    let shape = cells((0..n).map(|i| format!("x{i}")), "empty");
    let zero = cells((0..n).map(|_| "0".into()), "empty");
    let binders = (0..n).map(|i| format!("(x{i} : ℕ) ")).collect::<String>();
    let args = (0..n).map(|i| format!("x{i} ")).collect::<String>();
    let other = code ^ 1;
    let prelude = exit_prelude("from native.Bool use eqb\nfrom std.Path use ap\n");
    format!(
        "{prelude}

abbrev actual : Cells → (ℕ → ℕ) → Exit
actual input env = {body}

abbrev guarantee : Cells → (ℕ → ℕ) → Exit
guarantee input env = {contract}

abbrev required : Cells → (ℕ → ℕ) → Exit
required input env = {expected}

abbrev payload : Exit → ℕ
payload (ended safe ok code used input out) = code

abbrev output : Exit → Cells
output (ended safe ok code used input out) = out

pub activation_{key} : actual {zero} (λ i. 0) ≡ required {zero} (λ i. 0)
activation_{key} = refl

pub nonvacuous_{key} : (eqb (payload (required {zero} (λ i. 0))) {other} ≡ false) ×
    (eqb (read_cell (output (required {zero} (λ i. 0))) 0) 1 ≡ false)
nonvacuous_{key} = (refl, refl)

pub implementation_{key} : {binders}(env : ℕ → ℕ) →
    actual {shape} env ≡ guarantee {shape} env
implementation_{key} {args}env = refl

pub implication_{key} : {binders}(env : ℕ → ℕ) (observed : Exit) →
    observed ≡ guarantee {shape} env → observed ≡ required {shape} env
implication_{key} {args}env observed checked = checked

pub payload_change_{key} : {binders}(env : ℕ → ℕ) (changed : Exit) →
    ¬ (payload changed ≡ {code}) → ¬ (changed ≡ required {shape} env)
payload_change_{key} {args}env changed different same = different (ap payload same)

pub frame_change_{key} : {binders}(env : ℕ → ℕ) (changed : Exit) →
    ¬ (output changed ≡ output (required {shape} env)) → ¬ (changed ≡ required {shape} env)
frame_change_{key} {args}env changed different same = different (ap output same)
"
    )
}
