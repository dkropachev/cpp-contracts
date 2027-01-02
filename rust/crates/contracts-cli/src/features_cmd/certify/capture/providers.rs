//! Preserve distinct external calls even when the diagnostic groups their
//! display names. The Cargo link is evidence of identity only.
use super::*;
use serde::Deserialize;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Identity<'a> {
    definition: &'a str,
    provider: &'a str,
    #[serde(rename = "crate")]
    crate_name: &'a str,
    files: Vec<&'a str>,
    #[serde(skip_deserializing)]
    artifact: Option<usize>,
}

impl Identity<'_> {
    fn bind(&mut self, artifacts: &[Value]) -> Result<(), String> {
        if self.definition.is_empty() || self.provider.is_empty() || self.crate_name.is_empty() {
            return Err("missing external provider identity".into());
        }
        for path in &self.files {
            if path.split('/').any(|part| matches!(part, "" | "." | "..")) {
                return Err("invalid external provider path".into());
            }
        }
        // rustc may load more files than Cargo advertises, such as an
        // additional metadata file. Require an exact, unique intersection.
        let mut matches = artifacts.iter().enumerate().filter(|(_, a)| {
            self.files
                .iter()
                .any(|file| a["files"].get(*file).is_some())
        });
        if let Some((index, artifact)) = matches.next() {
            if matches.next().is_none() && artifact["record"]["crate_name"] == self.crate_name {
                self.artifact = Some(index);
            }
        }
        Ok(())
    }
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Dispatch {
    Direct,
    Virtual,
    Shim,
    Open,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Call<'a> {
    caller: &'a str,
    block: u32,
    name: &'a str,
    dispatch: Dispatch,
    #[serde(borrow)]
    declared: Identity<'a>,
    #[serde(borrow)]
    resolved: Option<Identity<'a>>,
}

pub(super) fn calls(
    unit: &RustExtractionReport,
    artifacts: &[Value],
) -> Result<Vec<Value>, String> {
    let mut calls = Vec::new();
    for def in &unit.units {
        let raw = &unit.extraction.functions[def.function_index];
        let bad = || format!("invalid external call evidence for {}", raw.qualified_name);
        // parse_driver_output already checks the parent chain and the
        // uniqueness of rustc definition hashes for all nested bodies.
        let mut pending = vec![(raw.def_hash.as_str(), &raw.mir_safety)];
        while let Some((owner, body)) = pending.pop() {
            let boundaries = &body["extern_boundaries"];
            let names = &boundaries["undeclared"];
            let sites = boundaries["undeclared_sites"].as_array().ok_or_else(bad)?;
            let mut blocks = BTreeSet::new();
            let mut observed = BTreeSet::new();
            for site in sites {
                let mut call = Call::deserialize(site).map_err(|_| bad())?;
                if boundaries["enforced"] != true
                    || call.name.is_empty()
                    || call.caller != owner
                    || !blocks.insert(call.block)
                    || matches!(call.dispatch, Dispatch::Direct) != call.resolved.is_some()
                {
                    return Err(bad());
                }
                observed.insert(call.name);
                call.declared.bind(artifacts)?;
                if let Some(resolved) = &mut call.resolved {
                    resolved.bind(artifacts)?;
                }
                calls.push(json!({"target_id":def.id, "site":call}));
            }
            if names != &json!(observed) {
                return Err(bad());
            }
            for key in ["closures", "coroutine_bodies"] {
                for child in body[key].as_array().into_iter().flatten() {
                    if let Some(summary) = child.get("mir_safety") {
                        pending.push((child["def_hash"].as_str().ok_or_else(bad)?, summary));
                    }
                }
            }
        }
    }
    Ok(calls)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_and_ambiguous_paths_cannot_establish_a_provider() {
        let first = json!({"record":{"crate_name":"dep"},"files":{"a/libdep.rlib":"first"}});
        let other = json!({"record":{"crate_name":"dep"},"files":{"b/libdep.rlib":"other"}});
        let link = |files| {
            let mut identity = Identity {
                definition: "definition",
                provider: "provider",
                crate_name: "dep",
                files,
                artifact: None,
            };
            identity.bind(&[first.clone(), other.clone()])?;
            Ok::<_, String>(identity.artifact)
        };
        assert_eq!(link(vec![]).unwrap(), None);
        assert_eq!(link(vec!["libdep.rlib"]).unwrap(), None);
        assert_eq!(link(vec!["a/libdep.rlib", "b/libdep.rlib"]).unwrap(), None);
        assert_eq!(link(vec!["b/libdep.rlib"]).unwrap(), Some(1));
        assert!(link(vec!["/b/libdep.rlib"]).is_err());
        assert!(link(vec!["../b/libdep.rlib"]).is_err());
    }
}
