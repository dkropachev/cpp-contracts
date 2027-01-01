//! Exact rustc definitions used for delegated MIR safety checks. Keep known
//! calls even if the same function also performs dynamic dispatch.
use contracts_frontend_rust::RawRustFunction;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Delegations {
    pub definition: String,
    pub provider: String,
    pub calls: BTreeMap<String, String>,
    pub destructors: BTreeMap<String, String>,
    pub open_dispatch: bool,
    pub unresolved_drop: bool,
    pub acyclic: bool,
}

fn add(
    dest: &mut BTreeMap<String, String>,
    providers: &Value,
    hashes: &Value,
    open: bool,
) -> Option<()> {
    let providers = providers.as_object()?;
    if !open {
        let ids = hashes.as_array()?;
        if ids.len() != providers.len()
            || !ids
                .iter()
                .all(|id| id.as_str().is_some_and(|s| providers.contains_key(s)))
        {
            return None;
        }
    }
    for (hash, value) in providers {
        let provider = value.as_str()?;
        if hash.is_empty()
            || provider.is_empty()
            || dest
                .insert(hash.to_owned(), provider.to_owned())
                .is_some_and(|p| p != provider)
        {
            return None;
        }
    }
    Some(())
}

impl Delegations {
    pub fn extract(raw: &RawRustFunction) -> Option<Self> {
        let mut result = Self {
            definition: raw.def_hash.clone(),
            provider: raw.mir_safety["provider_hash"].as_str()?.to_owned(),
            calls: BTreeMap::new(),
            destructors: BTreeMap::new(),
            open_dispatch: false,
            unresolved_drop: false,
            acyclic: true,
        };
        if result.provider.is_empty() || result.definition.is_empty() {
            return None;
        }
        result.collect(&raw.mir_safety)?;
        Some(result)
    }

    fn collect(&mut self, mir: &Value) -> Option<()> {
        if mir["provider_hash"].as_str()? != self.provider {
            return None;
        }
        self.acyclic &= mir["is_acyclic"].as_bool()?;
        let calls = mir.get("delegated_def_hashes")?;
        self.open_dispatch |= calls.is_null();
        add(
            &mut self.calls,
            &mir["call_providers"],
            calls,
            calls.is_null(),
        )?;
        let glue = &mir["drop_glue_info"];
        self.unresolved_drop |= glue["has_external_drop"].as_bool()?;
        let drops = &glue["local_drop_hashes"];
        if drops.as_array()?.len() != glue["local_drops"].as_array()?.len() {
            return None;
        }
        add(&mut self.destructors, &glue["drop_providers"], drops, false)?;
        for key in ["closures", "coroutine_bodies"] {
            for child in mir[key].as_array()? {
                self.collect(&child["mir_safety"])?;
            }
        }
        Some(())
    }

    pub fn edges(&self) -> impl Iterator<Item = (&String, &String)> {
        self.calls.iter().chain(&self.destructors)
    }
}
