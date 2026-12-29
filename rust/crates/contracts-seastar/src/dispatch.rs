//! A compiler observation about an abstract interface never supplies
//! a source contract or a preservation fact for a concrete implementation.
use crate::SeastarError;
use contracts_frontend_cpp::members::PureVirtual;
use contracts_incremental::obligations::{Evidence, Fact, Kind};
use contracts_schema::{sha256_file, strict_contained_path};
use contracts_sidecar::{SidecarFile, TargetBlock};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

pub(crate) struct Binding<'a> {
    pub target: &'a TargetBlock,
    pub sidecar: &'a SidecarFile,
    pub source_sha: &'a str,
    pub declaration: &'a PureVirtual,
}

impl Binding<'_> {
    pub fn record(&self) -> Value {
        let t = self.target;
        json!({
            "target_id":t.bind.id,"name":t.qualified_name,"owner":t.bind.owner,
            "source_sha256":self.source_sha,"sidecar_sha256":self.sidecar.sha256,
            "contract_sha256":t.block_sha256,"declaration":self.declaration,
            "scope":"pure-virtual-declaration","requires_dispatch_proof":true,
            "executable_outcome":"unproved"
        })
    }

    pub fn evidence(
        &self,
        root: &Path,
        profile: &str,
        receipt: &str,
    ) -> Result<Evidence, SeastarError> {
        let t = self.target;
        let sc = self.sidecar;
        if sha256_file(&strict_contained_path(root, &sc.source_relpath)?)? != self.source_sha
            || sha256_file(&strict_contained_path(root, &sc.relpath)?)? != sc.sha256
        {
            return Err(SeastarError::FullVerify(
                "dispatch source or sidecar changed".into(),
            ));
        }
        let fact = Fact {
            receipt_sha256:receipt.into(),
            claims:BTreeSet::from([format!("clang.pure_virtual.{}",t.bind.id)]),
            premises:BTreeSet::from([
                "The pinned Clang probe represents this declaration in the selected profile.".into(),
                "Every dispatch target, override and separately defined body requires its own verification.".into()
            ]),
        };
        Ok(Evidence {
            profile_id: profile.into(),
            target_id: t.bind.id.clone(),
            qualified_name: t.qualified_name.clone(),
            source_file: sc.source_relpath.clone(),
            source_sha256: self.source_sha.into(),
            sidecar_sha256: sc.sha256.clone(),
            block_sha256: t.block_sha256.clone(),
            facts: BTreeMap::from([(Kind::Declaration, fact)]),
        })
    }
}

#[cfg(test)]
pub(crate) fn check_entries(entries: &[Evidence], evidence: &Value, others: usize) {
    let slots = evidence["pure_virtual_declarations"].as_array().unwrap();
    assert!(!slots.is_empty());
    assert_eq!(entries.len(), others + slots.len());
    let mut seen = BTreeSet::new();
    for slot in slots {
        let id = slot["target_id"].as_str().unwrap();
        assert!(seen.insert(id));
        assert_eq!(slot["requires_dispatch_proof"], true);
        assert_eq!(slot["executable_outcome"], "unproved");
        let mut matching = entries.iter().filter(|entry| entry.target_id == id);
        let entry = matching.next().unwrap();
        assert!(matching.next().is_none());
        assert_eq!(entry.facts.len(), 1);
        assert!(entry.facts[&Kind::Declaration]
            .claims
            .contains(&format!("clang.pure_virtual.{id}")));
    }
}
