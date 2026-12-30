//! Translate freshly checked reviewed reports into claims for their exact sidecar IDs.
use crate::CppError;
use contracts_incremental::obligations::{Evidence, Fact, Kind};
use contracts_schema::canonical_json_sha256;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, CppError>;
fn fail() -> CppError {
    CppError::FullVerify("missing or inconsistent target evidence".into())
}
fn text(v: &Value) -> Result<String> {
    v.as_str().map(String::from).ok_or_else(fail)
}

pub fn checked(
    profile: &str,
    gate: Option<&Value>,
    deleted: Option<&Value>,
) -> Result<Vec<Evidence>> {
    let mut rows = vec![];

    if let Some(deleted) = deleted {
        if deleted["profile"] != profile
            || deleted["positive_control"] != "accepted"
            || deleted["deleted_call"] != "rejected"
        {
            return Err(fail());
        }
        let ast_sha = canonical_json_sha256(deleted)?;
        rows.push(Evidence {
            profile_id: profile.into(),
            target_id: text(&deleted["target_id"])?,
            qualified_name: text(&deleted["name"])?,
            source_file: text(&deleted["owner"]["file"])?,
            source_sha256: text(&deleted["header_sha256"])?,
            sidecar_sha256: text(&deleted["sidecar_sha256"])?,
            block_sha256: text(&deleted["contract_sha256"])?,
            facts: BTreeMap::from([(
                Kind::Declaration,
                Fact {
                    receipt_sha256: canonical_json_sha256(deleted)?,
                    claims: BTreeSet::from([
                        "deleted overload rejected and replacement accepted".into(),
                        "decl-kind:deleted".into(),
                        format!("ast-sha256:{ast_sha}"),
                    ]),
                    premises: BTreeSet::new(),
                },
            )]),
        });
    }

    let Some(gate) = gate else {
        return Ok(rows);
    };
    let e = &gate["evidence"];
    if gate["status"] != "conditional"
        || e["profile"] != profile
        || e["conditional_drain"]["report"]["passed"] != true
        || e["deleted_copy"]["explicitly_deleted"] != true
        || e["deleted_copy"]["move_constructible"] != true
        || e["deleted_copy"]["copy_constructible"] != false
    {
        return Err(fail());
    }
    let gate_digest = canonical_json_sha256(gate)?;
    let a = &e["anchors"];
    {
        let target = &e["deleted_copy"];
        let ast_sha = canonical_json_sha256(target)?;
        rows.push(Evidence {
            profile_id: profile.into(),
            target_id: text(&target["target_id"])?,
            qualified_name: text(&target["name"])?,
            source_file: text(&a["header"])?,
            source_sha256: text(&a["header_sha256"])?,
            sidecar_sha256: text(&a["sidecar_sha256"])?,
            block_sha256: text(&target["contract_sha256"])?,
            facts: BTreeMap::from([(
                Kind::Declaration,
                Fact {
                    receipt_sha256: gate_digest.clone(),
                    claims: BTreeSet::from([
                        "deleted copy and constructible move".into(),
                        "decl-kind:deleted".into(),
                        format!("ast-sha256:{ast_sha}"),
                    ]),
                    premises: BTreeSet::new(),
                },
            )]),
        });
    }
    let shown: BTreeSet<String> =
        serde_json::from_value(gate["antt_receipt"]["dual_kernel"]["shown_theorems"].clone())?;
    let finalizer = &e["finalizer"];
    if finalizer["report"]["passed"] != true {
        return Err(fail());
    }
    for (targets, kind) in [
        (&e["targets"], Kind::SourceSafety),
        (&e["ownership"], Kind::Ownership),
        (&finalizer["targets"], Kind::Exit),
    ] {
        for target in targets.as_array().ok_or_else(fail)? {
            let binding = if target["owner"]["file"] == finalizer["header"] {
                finalizer
            } else {
                a
            };
            let claims: BTreeSet<String> = serde_json::from_value(target["theorems"].clone())?;
            if !claims
                .iter()
                .all(|name| shown.contains(&format!("gate_methods.{name}")))
            {
                return Err(fail());
            }
            let mut safety = Fact {
                receipt_sha256: gate_digest.clone(),
                claims,
                premises: serde_json::from_value(e["assumptions"].clone())?,
            };
            let mut facts = BTreeMap::new();
            if kind == Kind::Ownership || kind == Kind::Exit {
                safety
                    .premises
                    .extend(serde_json::from_value::<Vec<String>>(
                        e["ownership_premises"].clone(),
                    )?);
            }
            if kind == Kind::Exit {
                safety
                    .premises
                    .extend(serde_json::from_value::<Vec<String>>(
                        finalizer["premises"].clone(),
                    )?);
                if binding == a {
                    safety.claims.insert("lifetime".into());
                    let mut progress = safety.clone();
                    progress.claims = BTreeSet::from([
                        "completion".into(),
                        "cleanup".into(),
                        "cancellation".into(),
                    ]);
                    for statement in finalizer["report"]["environment"]
                        .as_object()
                        .ok_or_else(fail)?
                        .values()
                    {
                        progress.premises.insert(text(statement)?);
                    }
                    facts.insert(Kind::Progress, progress);
                }
            }
            if safety.claims.contains("drain_all") {
                let mut progress = safety.clone();
                progress.claims = BTreeSet::from(["drain_all".into(), "all-registrations".into()]);
                progress
                    .premises
                    .extend(serde_json::from_value::<Vec<String>>(
                        gate["progress"]["premises"].clone(),
                    )?);
                facts.insert(Kind::Progress, progress);
            }
            facts.insert(kind, safety);
            rows.push(Evidence {
                profile_id: profile.into(),
                target_id: text(&target["target_id"])?,
                qualified_name: text(&target["name"])?,
                source_file: text(&binding["header"])?,
                source_sha256: text(&binding["header_sha256"])?,
                sidecar_sha256: text(&binding["sidecar_sha256"])?,
                block_sha256: text(&target["contract_sha256"])?,
                facts,
            });
        }
    }
    Ok(rows)
}
