//! Embedded Scylla `.antt` proof library, Rust harnesses, and specification tables.
//!
//! All 39 Scylla `.antt` models, 8 Rust test/benchmark/session harnesses, and 10
//! specification tables are embedded at compile time via `include_str!` so
//! `contracts-scylla` runs completely self-contained without requiring proof
//! models, specs, or harnesses inside the `scylla-rust-driver` checkout.

use crate::{canonical_digest, Result};
use contracts_antt::require_constructive_source;
use contracts_schema::sha256_bytes;
use serde_json::{json, Map, Value};
use std::{collections::BTreeMap, fs, path::Path};

/// Static descriptor for an embedded Scylla `.antt` model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScyllaAnttModel {
    pub name: &'static str,
    pub module_name: &'static str,
    pub relative_path: &'static str,
    pub content: &'static str,
}

/// Static descriptor for an embedded harness or specification file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EmbeddedAsset {
    pub relative_path: &'static str,
    pub content: &'static str,
}

macro_rules! antt_entry {
    ($mod_name:literal) => {
        ScyllaAnttModel {
            name: concat!($mod_name, ".antt"),
            module_name: $mod_name,
            relative_path: concat!("antt/", $mod_name, ".antt"),
            content: include_str!(concat!("../antt/", $mod_name, ".antt")),
        }
    };
}

/// All 39 Scylla `.antt` proof models embedded verbatim at compile time.
pub static ANTT_MODELS: &[ScyllaAnttModel] = &[
    antt_entry!("Allocation"),
    antt_entry!("Attempts"),
    antt_entry!("CallbackTargets"),
    antt_entry!("Codec"),
    antt_entry!("ExecutionLimits"),
    antt_entry!("ExitWake"),
    antt_entry!("Extensions"),
    antt_entry!("Frames"),
    antt_entry!("Handoff"),
    antt_entry!("HandoffProgress"),
    antt_entry!("Metadata"),
    antt_entry!("MetadataProgress"),
    antt_entry!("Observers"),
    antt_entry!("Orphan"),
    antt_entry!("PageProgress"),
    antt_entry!("Paging"),
    antt_entry!("Placement"),
    antt_entry!("PlanProgress"),
    antt_entry!("PollWork"),
    antt_entry!("Pool"),
    antt_entry!("Ports"),
    antt_entry!("Prepared"),
    antt_entry!("Progress"),
    antt_entry!("PublicApi"),
    antt_entry!("Query"),
    antt_entry!("ReadChunks"),
    antt_entry!("ReadDispatch"),
    antt_entry!("Readers"),
    antt_entry!("Recovery"),
    antt_entry!("Registration"),
    antt_entry!("Reprepare"),
    antt_entry!("Retry"),
    antt_entry!("Session"),
    antt_entry!("SessionProgress"),
    antt_entry!("Setup"),
    antt_entry!("SetupProgress"),
    antt_entry!("Speculation"),
    antt_entry!("Writer"),
    antt_entry!("WriterQueue"),
];

pub const REGISTRATION_ANTT: &str = include_str!("../antt/Registration.antt");

pub const MATRIX_FEATURES_RS: &str = include_str!("../harnesses/matrix_features.rs");
pub const MATRIX_PROBE_RS: &str = include_str!("../harnesses/matrix_probe.rs");
pub const REGISTRATION_TEST_RS: &str = include_str!("../harnesses/registration_test.rs");
pub const ROUTING_COST_RS: &str = include_str!("../harnesses/routing_cost.rs");
pub const SESSION_RS: &str = include_str!("../harnesses/session.rs");
pub const CONSUMER_CARGO_TOML: &str = include_str!("../harnesses/consumer/Cargo.toml");
pub const CONSUMER_LIB_RS: &str = include_str!("../harnesses/consumer/src/lib.rs");
pub const CONSUMER_MAPPINGS_RS: &str = include_str!("../harnesses/consumer/tests/mappings.rs");

/// All embedded Rust harnesses (benchmark, registration unwind, loaded session, consumer).
pub static HARNESSES: &[EmbeddedAsset] = &[
    EmbeddedAsset {
        relative_path: "harnesses/consumer/Cargo.toml",
        content: CONSUMER_CARGO_TOML,
    },
    EmbeddedAsset {
        relative_path: "harnesses/consumer/src/lib.rs",
        content: CONSUMER_LIB_RS,
    },
    EmbeddedAsset {
        relative_path: "harnesses/consumer/tests/mappings.rs",
        content: CONSUMER_MAPPINGS_RS,
    },
    EmbeddedAsset {
        relative_path: "harnesses/matrix_features.rs",
        content: MATRIX_FEATURES_RS,
    },
    EmbeddedAsset {
        relative_path: "harnesses/matrix_probe.rs",
        content: MATRIX_PROBE_RS,
    },
    EmbeddedAsset {
        relative_path: "harnesses/registration_test.rs",
        content: REGISTRATION_TEST_RS,
    },
    EmbeddedAsset {
        relative_path: "harnesses/routing_cost.rs",
        content: ROUTING_COST_RS,
    },
    EmbeddedAsset {
        relative_path: "harnesses/session.rs",
        content: SESSION_RS,
    },
];

pub const METADATA_SOURCES_TSV: &str = include_str!("../specs/metadata_sources.tsv");
pub const PAGING_SOURCES_TSV: &str = include_str!("../specs/paging_sources.tsv");
pub const PLACEMENT_SOURCES_TSV: &str = include_str!("../specs/placement_sources.tsv");
pub const POOL_SOURCES_TSV: &str = include_str!("../specs/pool_sources.tsv");
pub const PREPARED_SOURCES_TSV: &str = include_str!("../specs/prepared_sources.tsv");
pub const PUBLIC_ALIASES_TSV: &str = include_str!("../specs/public_aliases.tsv");
pub const PUBLIC_ERRORS_JSON: &str = include_str!("../specs/public_errors.json");
pub const PUBLIC_SELECTORS_TSV: &str = include_str!("../specs/public_selectors.tsv");
pub const QUERY_SOURCES_TSV: &str = include_str!("../specs/query_sources.tsv");
pub const SESSION_SOURCES_TSV: &str = include_str!("../specs/session_sources.tsv");

/// All 10 embedded Scylla source/public specification tables.
pub static SPECS: &[EmbeddedAsset] = &[
    EmbeddedAsset {
        relative_path: "specs/metadata_sources.tsv",
        content: METADATA_SOURCES_TSV,
    },
    EmbeddedAsset {
        relative_path: "specs/paging_sources.tsv",
        content: PAGING_SOURCES_TSV,
    },
    EmbeddedAsset {
        relative_path: "specs/placement_sources.tsv",
        content: PLACEMENT_SOURCES_TSV,
    },
    EmbeddedAsset {
        relative_path: "specs/pool_sources.tsv",
        content: POOL_SOURCES_TSV,
    },
    EmbeddedAsset {
        relative_path: "specs/prepared_sources.tsv",
        content: PREPARED_SOURCES_TSV,
    },
    EmbeddedAsset {
        relative_path: "specs/public_aliases.tsv",
        content: PUBLIC_ALIASES_TSV,
    },
    EmbeddedAsset {
        relative_path: "specs/public_errors.json",
        content: PUBLIC_ERRORS_JSON,
    },
    EmbeddedAsset {
        relative_path: "specs/public_selectors.tsv",
        content: PUBLIC_SELECTORS_TSV,
    },
    EmbeddedAsset {
        relative_path: "specs/query_sources.tsv",
        content: QUERY_SOURCES_TSV,
    },
    EmbeddedAsset {
        relative_path: "specs/session_sources.tsv",
        content: SESSION_SOURCES_TSV,
    },
];

/// Look up an embedded `.antt` model by module name (`"Registration"`),
/// file name (`"Registration.antt"`), or relative path (`"antt/Registration.antt"`).
pub fn antt_model(name: &str) -> Option<&'static ScyllaAnttModel> {
    ANTT_MODELS
        .iter()
        .find(|m| m.module_name == name || m.name == name || m.relative_path == name)
}

/// Look up an embedded Rust harness by filename or relative path.
pub fn harness(name: &str) -> Option<&'static str> {
    HARNESSES
        .iter()
        .find(|a| {
            a.relative_path == name
                || a.relative_path
                    .strip_prefix("harnesses/")
                    .is_some_and(|rest| rest == name)
        })
        .map(|a| a.content)
}

/// Look up an embedded specification table by filename or relative path.
pub fn spec(name: &str) -> Option<&'static str> {
    SPECS
        .iter()
        .find(|a| {
            a.relative_path == name
                || a.relative_path
                    .strip_prefix("specs/")
                    .is_some_and(|rest| rest == name)
        })
        .map(|a| a.content)
}

/// Parse the embedded `public_errors.json` catalog.
pub fn public_errors() -> Result<Value> {
    serde_json::from_str(PUBLIC_ERRORS_JSON).map_err(|e| format!("public_errors.json: {e}"))
}

/// Stage a constructively audited embedded `.antt` model to `dest`, returning its SHA-256.
pub fn stage_antt_model(name: &str, dest: &Path) -> Result<String> {
    let model = antt_model(name).ok_or_else(|| format!("unknown embedded Scylla model `{name}`"))?;
    require_constructive_source(model.relative_path, model.content)
        .map_err(|e| format!("constructive audit failed for {}: {e}", model.relative_path))?;
    if let Some(parent) = dest.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    contracts_schema::atomic_write_text(dest, model.content)
        .map_err(|e| format!("{}: {e}", dest.display()))?;
    Ok(sha256_bytes(model.content.as_bytes()))
}

/// Stage the embedded consumer crate harness into `dest`.
pub fn stage_consumer_harness(dest: &Path) -> Result<()> {
    for (rel, content) in [
        ("Cargo.toml", CONSUMER_CARGO_TOML),
        ("src/lib.rs", CONSUMER_LIB_RS),
        ("tests/mappings.rs", CONSUMER_MAPPINGS_RS),
    ] {
        let out = dest.join(rel);
        if let Some(parent) = out.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        contracts_schema::atomic_write_text(&out, content)
            .map_err(|e| format!("{}: {e}", out.display()))?;
    }
    Ok(())
}

/// Audit all 39 embedded Scylla `.antt` models with `contracts_antt::require_constructive_source`
/// and return their deterministic `relative_path -> sha256` manifest map.
pub fn verify_all_antt_constructive() -> Result<BTreeMap<String, String>> {
    let mut digests = BTreeMap::new();
    for model in ANTT_MODELS {
        require_constructive_source(model.relative_path, model.content)
            .map_err(|e| format!("constructive audit failed for {}: {e}", model.relative_path))?;
        let prev = digests.insert(
            model.relative_path.to_string(),
            sha256_bytes(model.content.as_bytes()),
        );
        if prev.is_some() {
            return Err(format!("duplicate embedded model {}", model.relative_path));
        }
    }
    if digests.len() != 39 {
        return Err(format!(
            "expected exactly 39 embedded Scylla .antt models, found {}",
            digests.len()
        ));
    }
    Ok(digests)
}

/// Build the deterministic SHA-256 manifest across all embedded Scylla assets.
pub fn assets_manifest() -> Result<Value> {
    let antt = verify_all_antt_constructive()?;
    let mut harnesses = Map::new();
    for asset in HARNESSES {
        harnesses.insert(
            asset.relative_path.to_string(),
            json!({
                "sha256": sha256_bytes(asset.content.as_bytes()),
                "bytes": asset.content.len(),
            }),
        );
    }
    let mut specs = Map::new();
    for asset in SPECS {
        specs.insert(
            asset.relative_path.to_string(),
            json!({
                "sha256": sha256_bytes(asset.content.as_bytes()),
                "bytes": asset.content.len(),
            }),
        );
    }
    let mut antt_map = Map::new();
    for model in ANTT_MODELS {
        antt_map.insert(
            model.relative_path.to_string(),
            json!({
                "module": model.module_name,
                "sha256": antt[model.relative_path],
                "bytes": model.content.len(),
                "constructive": true,
            }),
        );
    }
    let body = json!({
        "kind": "scylla-embedded-assets-manifest",
        "schema_version": 1,
        "counts": {
            "antt": ANTT_MODELS.len(),
            "harnesses": HARNESSES.len(),
            "specs": SPECS.len(),
        },
        "antt": antt_map,
        "harnesses": harnesses,
        "specs": specs,
    });
    let manifest_sha256 = canonical_digest(&body)?;
    Ok(json!({
        "kind": body["kind"],
        "schema_version": body["schema_version"],
        "counts": body["counts"],
        "antt": body["antt"],
        "harnesses": body["harnesses"],
        "specs": body["specs"],
        "manifest_sha256": manifest_sha256,
    }))
}

/// Canonical SHA-256 digest of the complete embedded Scylla assets manifest.
pub fn assets_manifest_digest() -> Result<String> {
    let manifest = assets_manifest()?;
    manifest["manifest_sha256"]
        .as_str()
        .map(ToOwned::to_owned)
        .ok_or_else(|| "missing embedded assets manifest digest".into())
}

/// Verify all embedded `.antt` models, harnesses, and specs fail-closed.
pub fn verify_embedded_assets() -> Result<Value> {
    let manifest = assets_manifest()?;
    let _ = public_errors()?;
    let decls = crate::public::embedded_declarations()?;
    if decls["selectors"]
        .as_object()
        .is_none_or(|m| m.is_empty())
    {
        return Err("embedded public_selectors.tsv produced empty selector set".into());
    }
    Ok(manifest)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_39_embedded_antt_models_pass_constructive_audit_and_manifest_is_deterministic() {
        assert_eq!(ANTT_MODELS.len(), 39);
        assert_eq!(HARNESSES.len(), 8);
        assert_eq!(SPECS.len(), 10);

        let first = verify_embedded_assets().unwrap();
        let second = verify_embedded_assets().unwrap();
        assert_eq!(first, second);
        assert_eq!(first["counts"]["antt"], 39);
        assert_eq!(first["counts"]["harnesses"], 8);
        assert_eq!(first["counts"]["specs"], 10);
        let digest = first["manifest_sha256"].as_str().unwrap();
        assert_eq!(digest.len(), 64);
        assert_eq!(digest, assets_manifest_digest().unwrap());

        assert!(antt_model("Registration").is_some());
        assert!(antt_model("Registration.antt").is_some());
        assert!(antt_model("antt/Registration.antt").is_some());
        assert!(harness("routing_cost.rs").is_some());
        assert!(harness("registration_test.rs").is_some());
        assert!(harness("session.rs").is_some());
        assert!(spec("public_selectors.tsv").is_some());
        assert!(spec("public_errors.json").is_some());
    }

    #[test]
    fn constructive_audit_rejects_axioms_and_holes() {
        for bad in [
            "axiom bad : ℕ",
            "postulate hole : ℕ",
            "f x = {! todo !}",
            "from Prim.Axiom use funext",
        ] {
            assert!(require_constructive_source("Bad.antt", bad).is_err());
        }
    }
}
