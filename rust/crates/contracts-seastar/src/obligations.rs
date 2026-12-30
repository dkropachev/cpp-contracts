//! Translate freshly checked reports into claims for their exact sidecar IDs.
use crate::SeastarError;
use contracts_incremental::obligations::{Evidence, Fact, Kind};
use contracts_schema::canonical_json_sha256;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, SeastarError>;
fn fail() -> SeastarError {
    SeastarError::FullVerify("missing or inconsistent target evidence".into())
}
fn text(v: &Value) -> Result<String> {
    v.as_str().map(String::from).ok_or_else(fail)
}

pub fn checked(profile: &str, gate: &Value, deleted: &Value) -> Result<Vec<Evidence>> {
    let e = &gate["evidence"];
    if gate["status"] != "conditional"
        || e["profile"] != profile
        || e["conditional_drain"]["report"]["passed"] != true
        || deleted["profile"] != profile
        || deleted["positive_control"] != "accepted"
        || deleted["deleted_call"] != "rejected"
        || e["deleted_copy"]["explicitly_deleted"] != true
        || e["deleted_copy"]["move_constructible"] != true
        || e["deleted_copy"]["copy_constructible"] != false
    {
        return Err(fail());
    }
    let mut rows = vec![];
    let gate_digest = canonical_json_sha256(gate)?;
    let a = &e["anchors"];
    for (target, binding, source, claim, receipt) in [
        (
            deleted,
            deleted,
            &deleted["owner"]["file"],
            "deleted overload rejected and replacement accepted",
            canonical_json_sha256(deleted)?,
        ),
        (
            &e["deleted_copy"],
            a,
            &a["header"],
            "deleted copy and constructible move",
            gate_digest.clone(),
        ),
    ] {
        let ast_sha = canonical_json_sha256(target)?;
        rows.push(Evidence {
            profile_id: profile.into(),
            target_id: text(&target["target_id"])?,
            qualified_name: text(&target["name"])?,
            source_file: text(source)?,
            source_sha256: text(&binding["header_sha256"])?,
            sidecar_sha256: text(&binding["sidecar_sha256"])?,
            block_sha256: text(&target["contract_sha256"])?,
            facts: BTreeMap::from([(
                Kind::Declaration,
                Fact {
                    receipt_sha256: receipt,
                    claims: BTreeSet::from([
                        claim.into(),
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
                // Callback lifetime is a property of the gate wrappers, not
                // arbitrary users of future::finally.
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
            if target["name"] == "seastar::gate::close" {
                if !safety.claims.contains("drain_all") {
                    return Err(fail());
                }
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
