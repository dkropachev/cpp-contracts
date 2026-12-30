//! Accept only a live, typed result from the production projection verifier.
//! Never upgrade the status of a source-only result or an imported report.
use crate::{
    obligations::{Evidence, Fact, Kind},
    CheckReceipt, IncrementalError,
};
use contracts_schema::canonical_json_sha256;

use serde_json::Value;
use std::collections::BTreeMap;
type Result<T> = std::result::Result<T, IncrementalError>;
fn missing() -> IncrementalError {
    IncrementalError::Integrity("incomplete projection evidence".into())
}
fn string(v: &Value) -> Result<String> {
    v.as_str().map(String::from).ok_or_else(missing)
}

pub(crate) fn evidence(p: &Value) -> Result<Evidence> {
    contracts_verify::projection::check_record(p)
        .map_err(|error| IncrementalError::Integrity(error.to_string()))?;
    let b = &p["source"]["binding"];
    let source = &p["source"]["antt_receipt"];
    let mut evidence = Evidence {
        profile_id: string(&b["profile"])?,
        target_id: string(&b["specification"]["target_id"])?,
        qualified_name: string(&b["name"])?,
        source_file: string(&b["source"])?,
        source_sha256: string(&b["source_sha256"])?,
        sidecar_sha256: string(&b["sidecar_sha256"])?,
        block_sha256: string(&b["contract_sha256"])?,
        facts: BTreeMap::from([
            (
                Kind::SourceContract,
                Fact {
                    receipt_sha256: canonical_json_sha256(source)?,
                    claims: serde_json::from_value(
                        source["dual_kernel"]["shown_theorems"].clone(),
                    )?,
                    premises: serde_json::from_value(b["premises"].clone())?,
                },
            ),
            (
                Kind::Preservation,
                Fact {
                    receipt_sha256: canonical_json_sha256(p)?,
                    claims: serde_json::from_value(
                        p["bridge"]["dual_kernel"]["shown_theorems"].clone(),
                    )?,
                    premises: serde_json::from_value(p["assumptions"].clone())?,
                },
            ),
        ]),
    };
    if matches!(
        p["source"]["kind"].as_str(),
        Some(
            "scalar-field-projection"
                | "pointer-return-projection"
                | "constant-return-projection"
                | "unsigned-constant-projection"
                | "boolean-pair-projection"
                | "empty-method-projection"
                | "empty-function-projection"
                | "reference-projection"
        )
    ) {
        evidence.facts.insert(
            Kind::MemberEquation,
            evidence.facts[&Kind::SourceContract].clone(),
        );
    }
    if matches!(p["source"]["kind"].as_str(), Some("zero-count-projection" | "network-order-projection")) {
        evidence.facts.insert(
            Kind::FiniteDecision,
            evidence.facts[&Kind::SourceContract].clone(),
        );
    }
    Ok(evidence)
}

pub(crate) fn inputs(p: &Value) -> Result<BTreeMap<String, Value>> {
    let source = &p["source"]["antt_receipt"];
    Ok(BTreeMap::from([
        (
            "antt_lib_sha256".into(),
            Value::String(string(&source["input_digests"]["src/Lib.antt"])?),
        ),
        (
            "antt_receipt_sha256".into(),
            Value::String(canonical_json_sha256(source)?),
        ),
        ("production_projection".into(), p.clone()),
    ]))
}

pub(crate) fn checks(p: &Value, key: String) -> Result<BTreeMap<String, CheckReceipt>> {
    let mut retained = BTreeMap::from([("target_obligations".into(), key)]);
    retained.insert("production_projection".into(), canonical_json_sha256(p)?);
    for (k, v) in p["backend"]["evidence"]["artifacts"]
        .as_object()
        .ok_or_else(missing)?
    {
        retained.insert(format!("checked-artifacts/{k}"), string(v)?);
    }
    let check = |v: &Value, backend: bool| -> Result<_> {
        Ok(CheckReceipt {
            status: "checked".into(),
            log_sha256: Some(canonical_json_sha256(v)?),
            selected_verdict: backend.then(|| "conditional".into()),
            retained_artifacts: backend.then(|| retained.clone()),
        })
    };
    Ok(BTreeMap::from([
        (
            "source_to_model".into(),
            check(&p["source"]["binding"], false)?,
        ),
        ("source_contract".into(), check(&p["source"], false)?),
        (
            "source_contract_kernel".into(),
            check(&p["source"]["antt_receipt"], false)?,
        ),
        ("ir_to_rattle_mir".into(), check(&p["bridge"], true)?),
        ("backend_action_graph".into(), check(p, true)?),
    ]))
}
