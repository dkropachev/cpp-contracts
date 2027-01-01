//! Capture the specific exit check that visited each nested body. The
//! enclosing verdict can include several unrelated conjuncts.
use super::*;
use contracts_antt::AnTTReceipt;
use contracts_frontend_rust::rust_definition_id;
use contracts_schema::canonical_json_sha256;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NestedBody {
    pub owner: String,
    pub parent_hash: String,
    pub def_hash: String,
    pub qualified_name: String,
    pub source_file: String,
    pub stage: String,
    pub summary_sha256: String,
    pub exit_receipt_sha256: String,
}

#[derive(Clone, Debug, Default)]
pub(in crate::rust_mir) struct NestedProofs {
    pub(in crate::rust_mir) bodies: BTreeMap<String, NestedBody>,
    pub(in crate::rust_mir) certificates: BTreeMap<String, AnTTReceipt>,
}

pub(in crate::rust_mir) fn has_children(raw: &RawRustFunction) -> bool {
    ["closures", "coroutine_bodies"].iter().any(|key| {
        raw.mir_safety[key]
            .as_array()
            .is_some_and(|list| !list.is_empty())
    })
}

impl NestedProofs {
    pub(in crate::rust_mir) fn record(
        &mut self,
        raw: &RawRustFunction,
        check: &TargetVerdict,
    ) -> Result<(), VerifyError> {
        let bad =
            || VerifyError::RustMir(format!("invalid nested proof for {}", raw.qualified_name));
        if !matches!(
            check.proof_status,
            ProofStatus::Proved | ProofStatus::Conditional
        ) {
            return Ok(());
        }
        validate_target_verdict(check)?;
        let cert = check.antt_receipt.as_ref().ok_or_else(bad)?;
        if !cert.dual_kernel.terminal_passed || cert.allow_holes_used || cert.allow_axioms_used {
            return Err(bad());
        }
        let mut pending = vec![(&raw.mir_safety, raw.def_hash.as_str())];
        while let Some((summary, parent)) = pending.pop() {
            for key in ["closures", "coroutine_bodies"] {
                for child in summary[key].as_array().ok_or_else(bad)? {
                    let hash = child["def_hash"].as_str().ok_or_else(bad)?;
                    let path = child["def_path"].as_str().ok_or_else(bad)?;
                    let source = child["source"]["begin"]["file"].as_str().ok_or_else(bad)?;
                    let stage = child["stage"].as_str().ok_or_else(bad)?;
                    let mir = &child["mir_safety"];
                    if child["parent_hash"].as_str() != Some(parent)
                        || !mir.is_object()
                        || child.get("missing").is_some()
                        || source.is_empty()
                        || !matches!(
                            stage,
                            "mir_drops_elaborated_and_const_checked" | "optimized_mir"
                        )
                    {
                        return Err(bad());
                    }
                    let name = format!("{}::{path}", raw.crate_name);
                    let id = rust_definition_id(&raw.crate_name, hash, &name).map_err(|_| bad())?;
                    let body = NestedBody {
                        owner: check.target_id.clone(),
                        parent_hash: parent.into(),
                        def_hash: hash.into(),
                        qualified_name: name,
                        source_file: source.into(),
                        stage: stage.into(),
                        summary_sha256: canonical_json_sha256(mir)?,
                        exit_receipt_sha256: cert.receipt_sha256.clone(),
                    };
                    if self.bodies.insert(id, body).is_some() {
                        return Err(bad());
                    }
                    pending.push((mir, hash));
                }
            }
        }
        if self
            .certificates
            .insert(check.target_id.clone(), cert.clone())
            .is_some()
        {
            return Err(bad());
        }
        Ok(())
    }
}
