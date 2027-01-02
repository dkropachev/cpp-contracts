//! Dependencies of pre-closure proofs within a single compiler extraction.
use super::*;
use crate::rust_mir::delegations::Delegations;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

struct Node {
    local: Vec<usize>,
    provider: Option<String>,
    digest: OnceLock<Result<String, String>>,
}

pub(crate) struct CacheInputs<'a> {
    functions: &'a [RawRustFunction],
    nodes: Vec<Node>,
}

impl<'a> CacheInputs<'a> {
    pub(crate) fn new(report: &'a RustExtractionReport) -> Self {
        let functions = &report.extraction.functions;
        // Driver parsing enforces distinct rustc definition hashes.
        let ids: BTreeMap<_, _> = functions
            .iter()
            .enumerate()
            .map(|(index, f)| (f.def_hash.as_str(), index))
            .collect();
        let nodes = functions
            .iter()
            .map(|raw| {
                // Include inlined helpers even if their exit checks need no
                // delegation. Never resolve an edge by name.
                let mut local: Vec<_> = raw
                    .dependencies
                    .iter()
                    .filter_map(|d| ids.get(d.def_hash.as_str()).copied())
                    .collect();
                let provider = Delegations::extract(raw).and_then(|links| {
                    for (id, provider) in links.edges() {
                        if *provider == links.provider {
                            let index = *ids.get(id.as_str())?;
                            if functions[index].mir_safety["provider_hash"] != *provider {
                                return None;
                            }
                            local.push(index);
                        }
                    }
                    // A ranked derivation embeds the exact issuing provider.
                    // Keep its compiler identity even on a sibling-only edit.
                    raw.mir_safety["loop_progress"]["ranked"]
                        .is_null()
                        .then_some(links.provider)
                });
                Node {
                    local,
                    provider,
                    digest: OnceLock::new(),
                }
            })
            .collect();
        Self { functions, nodes }
    }

    pub(in crate::rust_mir) fn digest(&self, root: usize) -> Result<String, VerifyError> {
        // A set handles recursion without a depth limit. Each node's full
        // compiler record is hashed at most once across parallel requests.
        let mut seen = BTreeSet::new();
        let mut pending = vec![root];
        let mut inputs = BTreeMap::new();
        while let Some(index) = pending.pop() {
            if !seen.insert(index) {
                continue;
            }
            let raw = &self.functions[index];
            let node = &self.nodes[index];
            let digest = node.digest.get_or_init(|| {
                let result = if let Some(provider) = &node.provider {
                    let mut copy = raw.clone();
                    normalize_local_provider(&mut copy.mir_safety, provider);
                    canonical_json_sha256(&copy)
                } else {
                    canonical_json_sha256(raw)
                };
                result.map_err(|err| err.to_string())
            });
            inputs.insert(
                &raw.def_hash,
                digest
                    .as_ref()
                    .map_err(|e| VerifyError::RustMir(e.clone()))?,
            );
            pending.extend(&node.local);
        }
        Ok(canonical_json_sha256(&inputs)?)
    }
}

// rustc changes the crate-wide provider hash on an unrelated source edit.
// Replace only references to this extraction's provider in the key copy.
// The exact local definitions, call sites and transitive inputs remain bound.
// External providers are never normalized. Workspace closure and scorecards
// always receive the original compiler records.
fn normalize_local_provider(mir: &mut Value, provider: &str) {
    fn normalize(value: &mut Value, provider: &str) {
        if value.as_str() == Some(provider) {
            *value = Value::Null;
        }
    }
    normalize(&mut mir["provider_hash"], provider);
    for path in ["/call_providers", "/drop_glue_info/drop_providers"] {
        if let Some(Value::Object(providers)) = mir.pointer_mut(path) {
            for value in providers.values_mut() {
                normalize(value, provider);
            }
        }
    }
    for (key, field) in [
        ("call_sites", "callee_provider"),
        ("interaction_sites", "provider"),
    ] {
        if let Some(Value::Array(sites)) = mir.get_mut(key) {
            for site in sites {
                if let Some(value) = site.get_mut(field) {
                    normalize(value, provider);
                }
            }
        }
    }
    // With a complete CFG, calls() already keys any finite fallback by
    // its exact project. A local CFG proof does not use that fallback.
    // Without a CFG the finite proof is selected later, so keep its
    // provider identities intact here as well.
    if mir["termination_cfg"].is_object() {
        if let Some(Value::Array(bodies)) = mir.get_mut("finite_returns") {
            for body in bodies {
                if let Some(value) = body.get_mut("provider") {
                    normalize(value, provider);
                }
                if let Some(Value::Array(blocks)) = body.get_mut("blocks") {
                    for block in blocks {
                        if let Some(value) = block.pointer_mut("/1/Call/provider") {
                            normalize(value, provider);
                        }
                    }
                }
            }
        }
    }
    for kind in ["closures", "coroutine_bodies"] {
        if let Some(Value::Array(children)) = mir.get_mut(kind) {
            for child in children {
                normalize_local_provider(&mut child["mir_safety"], provider);
            }
        }
    }
}

#[test]
fn finite_key_preserves_external_providers_and_direct_proof_inputs() {
    use serde_json::json;
    let mut mir = json!({
        "provider_hash": "local",
        "finite_returns": [
            {"provider": "dependency", "blocks": []},
            {"provider": "local", "blocks": [
                [0, {"Call": {"provider": "local"}}],
                [1, {"Call": {"provider": "dependency"}}],
                [2, {"SaturatingSub": {"provider": "core"}}]
            ]}
        ]
    });
    let mut direct = mir.clone();
    normalize_local_provider(&mut direct, "local");
    assert_eq!(direct["finite_returns"], mir["finite_returns"]);

    mir["termination_cfg"] = json!({"calls": [0]});
    normalize_local_provider(&mut mir, "local");
    let bodies = &mir["finite_returns"];
    assert_eq!(bodies[0]["provider"], "dependency");
    assert_eq!(bodies[1]["provider"], Value::Null);
    let blocks = &bodies[1]["blocks"];
    assert_eq!(blocks[0][1]["Call"]["provider"], Value::Null);
    assert_eq!(blocks[1][1]["Call"]["provider"], "dependency");
    assert_eq!(blocks[2][1]["SaturatingSub"]["provider"], "core");
}
