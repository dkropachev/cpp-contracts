//! Exact rustc definitions used for delegated MIR safety checks. Keep known
//! calls even if the same function also performs dynamic dispatch.
use contracts_frontend_rust::RawRustFunction;
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

/// Root callers are rustc DefPathHashes. For an adapter or drop glue
/// `caller` is the instantiated shim MIR digest recorded by its incoming edge.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Site {
    pub caller: String,
    pub block: u32,
    pub cleanup: bool,
    pub normal: Option<u32>,
    pub unwind: Value,
    pub kind: Kind,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub callee: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub provider: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub shim: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub boundary: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub arguments_sha256: Option<String>,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    Call,
    Closure,
    Once,
    Glue,
    Destructor,
    Checked,
    Unwind,
    Open,
    UnknownDrop,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Delegations {
    pub definition: String,
    pub provider: String,
    pub sites: Vec<Site>,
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
            sites: Vec::new(),
            calls: BTreeMap::new(),
            destructors: BTreeMap::new(),
            open_dispatch: false,
            unresolved_drop: false,
            acyclic: true,
        };
        if result.provider.is_empty() || result.definition.is_empty() {
            return None;
        }
        let mut closures = BTreeSet::new();
        result.collect(&raw.def_hash, &raw.mir_safety, &mut closures)?;
        for site in &result.sites {
            if site.kind == Kind::Closure
                && (site.provider.as_ref() != Some(&result.provider)
                    || !closures.contains(site.callee.as_deref()?))
            {
                // A closure not nested in this owner needs its own proof.
                result.open_dispatch = true;
            }
        }
        // Closure bodies and shims are checked with the owner. Folding
        // them must not hide a recursive invocation inside the owner.
        let mut inner = BTreeMap::<&str, BTreeSet<&str>>::new();
        for site in &result.sites {
            let next = match site.kind {
                Kind::Closure => site.callee.as_deref()?,
                Kind::Once | Kind::Glue => site.shim.as_deref()?,
                _ => continue,
            };
            inner.entry(&site.caller).or_default().insert(next);
        }
        while !inner.is_empty() {
            let leaves = inner
                .iter()
                .filter_map(|(&id, deps)| {
                    deps.iter()
                        .all(|dep| !inner.contains_key(dep))
                        .then_some(id)
                })
                .collect::<Vec<_>>();
            if leaves.is_empty() {
                result.open_dispatch = true;
                break;
            }
            for leaf in leaves {
                inner.remove(leaf);
            }
        }
        Some(result)
    }

    fn collect<'a>(
        &mut self,
        body: &str,
        mir: &'a Value,
        closures: &mut BTreeSet<&'a str>,
    ) -> Option<()> {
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
        let mut sites = Vec::<Site>::deserialize(&mir["interaction_sites"]).ok()?;
        let mut facts = BTreeMap::new();
        for fact in mir["call_sites"].as_array()? {
            let block = u32::try_from(fact["block"].as_u64()?).ok()?;
            if facts.insert(block, fact).is_some() {
                return None;
            }
        }
        let mut seen = BTreeSet::new();
        let mut parents = BTreeSet::from([body.to_owned()]);
        let mut observed = BTreeMap::new();
        let mut destructors = BTreeMap::new();
        for site in &mut sites {
            if !parents.contains(&site.caller)
                || !seen.insert((site.caller.clone(), site.block))
                || site.arguments_sha256.is_some()
                || !(site.unwind.is_u64()
                    || (site.kind == Kind::Open
                        && site.normal.is_none()
                        && site.unwind == "caller")
                    || matches!(
                        site.unwind.as_str(),
                        Some("resume" | "abort" | "unreachable")
                    ))
            {
                return None;
            }
            if site.caller == body {
                if let Some(fact) = facts.remove(&site.block) {
                    if (matches!(site.kind, Kind::Call | Kind::Closure)
                        || fact["callee_def_hash"].as_str().is_some())
                        && (fact["callee_def_hash"].as_str() != site.callee.as_deref()
                            || fact["callee_provider"].as_str() != site.provider.as_deref())
                    {
                        return None;
                    }
                    site.arguments_sha256 = Some(canonical_json_sha256(fact).ok()?);
                }
            }
            if site.kind == Kind::Unwind {
                if !site.unwind.is_u64() || site.callee.is_some() || site.provider.is_some() {
                    return None;
                }
                continue;
            }
            if matches!(site.kind, Kind::Open | Kind::UnknownDrop) {
                self.open_dispatch |= site.kind == Kind::Open;
                self.unresolved_drop |= site.kind == Kind::UnknownDrop;
                continue;
            }
            let hash = site.callee.as_deref().filter(|s| !s.is_empty())?;
            let provider = site.provider.as_deref().filter(|s| !s.is_empty())?;
            match site.kind {
                Kind::Glue | Kind::Once => {
                    let shim = site.shim.as_ref().filter(|s| is_valid_sha256_hex(s))?;
                    parents.insert(shim.clone());
                }
                Kind::Call | Kind::Destructor => {
                    let found = if site.kind == Kind::Call {
                        &mut observed
                    } else {
                        &mut destructors
                    };
                    if found.insert(hash, provider).is_some_and(|p| p != provider) {
                        return None;
                    }
                }
                _ => {}
            }
        }
        if !facts.is_empty()
            || mir["call_providers"] != serde_json::to_value(observed).ok()?
            || glue["drop_providers"] != serde_json::to_value(destructors).ok()?
        {
            return None;
        }
        self.sites.extend(sites);
        for key in ["closures", "coroutine_bodies"] {
            for child in mir[key].as_array()? {
                let hash = child["def_hash"].as_str()?;
                if hash.is_empty()
                    || child["parent_hash"] != body
                    || (key == "closures" && !closures.insert(hash))
                {
                    return None;
                }
                self.collect(hash, &child["mir_safety"], closures)?;
            }
        }
        Some(())
    }

    pub fn edges(&self) -> impl Iterator<Item = (&String, &String)> {
        self.calls.iter().chain(&self.destructors)
    }
}
