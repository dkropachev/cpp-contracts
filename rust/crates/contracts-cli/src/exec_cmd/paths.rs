//! Pair each requested MIR body with a fresh, compiler-attributed definition.
//! Keep a row for every function, including those with no emitted instance.
use super::RustM2ProfileEvidence;
use contracts_exec::rust_m2::{
    llvm::{observe_partitions, PartitionSelection},
    paths::{object::Extra, Input, Relation},
    RustLlvmPartitionFile,
};
use contracts_frontend_rust::RawRustFunction;
use contracts_schema::{canonical_json_sha256, sha256_bytes, ProofStatus};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub(super) enum Row {
    Unsupported {
        reason: String,
    },
    Pointwise,
    WordPaths {
        source_sha256: String,
        partition: PathBuf,
        partition_sha256: String,
        input: Box<Input>,
        relation: Relation,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(super) struct Instance {
    pub unit: String,
    pub definition: String,
    pub symbol: String,
    pub status: ProofStatus,
}

/// Account for every compiler item, including shims, statics and external
/// instantiations. Never transfer a result to a second symbol of the same
/// definition. A boundary is an explicit premise, even on an exceptional path.
pub(super) fn instances(
    ids: impl IntoIterator<Item = (String, String, String)>,
    rows: &BTreeMap<String, Row>,
    pointwise: &[super::lowering::Claim],
) -> Result<Vec<Instance>, String> {
    let mut pending = BTreeMap::new();
    for (id, row) in rows {
        let (identity, status) = match row {
            Row::Unsupported { .. } => continue,
            Row::Pointwise => (
                pointwise
                    .iter()
                    .find_map(|p| p.llvm_identity(id))
                    .ok_or("absent LLVM correspondence")?,
                ProofStatus::Proved,
            ),
            Row::WordPaths {
                input, relation, ..
            } => (
                (input.unit.as_str(), input.symbol.as_str()),
                if relation.boundaries.is_empty() {
                    ProofStatus::Proved
                } else {
                    ProofStatus::Conditional
                },
            ),
        };
        if pending
            .insert((identity.0.to_owned(), identity.1.to_owned()), (id, status))
            .is_some()
        {
            return Err(format!("ambiguous LLVM instance {identity:?}"));
        }
    }
    let mut out = Vec::new();
    for (unit, symbol, definition) in ids {
        let identity = (unit, symbol);
        let status = match pending.remove(&identity) {
            Some((id, _)) if *id != definition => {
                return Err(format!("wrong definition for {identity:?}"))
            }
            Some((_, outcome)) => outcome,
            None => ProofStatus::Unproved,
        };
        out.push(Instance {
            unit: identity.0,
            definition,
            symbol: identity.1,
            status,
        });
    }
    if let Some(((_, symbol), _)) = pending.first_key_value() {
        return Err(format!("missing compiler instance {symbol}"));
    }
    if !out
        .windows(2)
        .all(|w| (&w[0].unit, &w[0].symbol) < (&w[1].unit, &w[1].symbol))
    {
        return Err("duplicate or unordered LLVM instances".into());
    }
    Ok(out)
}

fn candidate(f: &RawRustFunction) -> Result<PartitionSelection<'_>, String> {
    let p = &f.preservation;
    if f.source_text.is_none()
        || f.is_async
        || f.is_generic
        || f.is_unsafe
        || f.mir_safety["has_unsafe_block"] != false
        || (!p["object_origin"].is_object()
            && (!p["interactions"].is_object() || !p["optimized"].is_object()))
        || p["abi"] != "Rust"
        || !matches!(p["lto"].as_str(), Some("off" | "thin-local"))
    {
        return Err("unsupported signature, MIR or code generation settings".into());
    }
    if !p["units"].as_array().is_some_and(|u| u.len() == 1) {
        return Err("missing or ambiguous standalone unit".into());
    }
    Ok(PartitionSelection {
        claim_name: &f.def_hash,
        symbol: p["symbol"].as_str().ok_or("missing symbol")?,
        abi: "Rust",
        standalone: true,
        inline_sites: &[],
    })
}

#[derive(Default)]
pub(super) struct Observed {
    pub rows: BTreeMap<String, Row>,
    pub extras: BTreeMap<String, Extra>,
}

pub(super) fn observe(
    functions: &[RawRustFunction],
    pointwise: &[super::lowering::Claim],
    target: &Path,
    files: &[PathBuf],
    started: u128,
) -> Result<Observed, String> {
    let mut extras = BTreeMap::new();
    let mut rows = BTreeMap::new();
    let mut candidates = Vec::new();
    for f in functions {
        let result = if pointwise
            .iter()
            .any(|claim| claim.llvm_identity(&f.def_hash).is_some())
        {
            Row::Pointwise
        } else {
            match candidate(f) {
                Err(reason) => Row::Unsupported { reason },
                Ok(selection) => {
                    candidates.push((f, selection));
                    continue;
                }
            }
        };
        if rows.insert(f.def_hash.clone(), result).is_some() {
            return Err("duplicate MIR definition".into());
        }
    }
    let Some((first, _)) = candidates.first() else {
        return Ok(Observed { rows, extras });
    };
    let p = &first.preservation;
    let paths: Vec<PathBuf> =
        serde_json::from_value(p["llvm_paths"].clone()).map_err(|e| e.to_string())?;
    let units: Vec<String> =
        serde_json::from_value(p["partitions"].clone()).map_err(|e| e.to_string())?;
    let mut actual: Vec<_> = paths.iter().map(|path| target.join(path)).collect();
    actual.sort();
    if actual != files
        || units.len() != paths.len()
        || candidates.iter().any(|(f, _)| {
            f.preservation["llvm_paths"] != p["llvm_paths"]
                || f.preservation["partitions"] != p["partitions"]
        })
    {
        return Err("inconsistent Rust LLVM partition inventory".into());
    }
    let parts: Vec<_> = units
        .iter()
        .zip(&paths)
        .map(|(unit, path)| RustLlvmPartitionFile {
            unit: unit.clone(),
            path: target.join(path),
        })
        .collect();
    let selections = candidates.into_iter().map(|(_, s)| s).collect::<Vec<_>>();
    let observed =
        observe_partitions(&selections, &parts, target, started).map_err(|e| e.to_string())?;
    for f in functions {
        let Some(defs) = observed.claim_definitions.get(&f.def_hash) else {
            continue;
        };
        let mut lower = || -> Result<Row, String> {
            let [emitted] = defs.as_slice() else {
                return Err("missing or ambiguous emitted instance".into());
            };
            let p = &f.preservation;
            if p["units"][0] != emitted.unit {
                return Err("wrong LLVM codegen unit".into());
            }
            let pos = units
                .iter()
                .position(|unit| unit == &emitted.unit)
                .ok_or("unknown codegen unit")?;
            if p["object_origin"].is_object() {
                let origin = serde_json::from_value(p["object_origin"].clone())
                    .map_err(|e| e.to_string())?;
                extras.insert(
                    f.def_hash.clone(),
                    Extra {
                        origin,
                        settings: p["settings"].clone(),
                        source_sha256: sha256_bytes(
                            f.source_text.as_ref().ok_or("missing source")?.as_bytes(),
                        ),
                        partition: paths[pos].to_str().ok_or("non UTF-8 LLVM path")?.to_owned(),
                        partition_sha256: observed.partition_sha256s[&emitted.unit].clone(),
                        emitted: emitted.clone(),
                    },
                );
                return Err("no MIR relation for this ABI".into());
            }
            let input = Input {
                definition: f.def_hash.clone(),
                symbol: p["symbol"].as_str().ok_or("missing symbol")?.into(),
                unit: units[pos].clone(),
                optimized: p["optimized"].clone(),
                referent: serde_json::from_value(p["referent"].clone())
                    .map_err(|e| e.to_string())?,
                fields: serde_json::from_value(p["fields"].clone()).map_err(|e| e.to_string())?,
                interactions: serde_json::from_value(p["interactions"].clone())
                    .map_err(|e| e.to_string())?,
                settings: p["settings"].clone(),
                emitted: emitted.clone(),
            };
            let relation = input.relation()?;
            Ok(Row::WordPaths {
                source_sha256: sha256_bytes(
                    f.source_text.as_ref().ok_or("missing source")?.as_bytes(),
                ),
                partition: paths[pos].clone(),
                partition_sha256: observed.partition_sha256s[&emitted.unit].clone(),
                input: Box::new(input),
                relation,
            })
        };
        let row = lower().unwrap_or_else(|reason| Row::Unsupported { reason });
        if rows.insert(f.def_hash.clone(), row).is_some() {
            return Err("duplicate compiler definition".into());
        }
    }
    Ok(Observed { rows, extras })
}

pub(super) fn append(
    source: &mut String,
    profiles: &[RustM2ProfileEvidence],
) -> Result<Vec<String>, String> {
    let mut names = Vec::new();
    for profile in profiles {
        let ids = profile
            .llvm_instances
            .iter()
            .map(|i| (i.unit.clone(), i.symbol.clone(), i.definition.clone()));
        if instances(ids, &profile.mir_to_llvm, &profile.source_to_optimized)?
            != profile.llvm_instances
        {
            return Err(format!(
                "invalid LLVM instance status in {}",
                profile.profile
            ));
        }
        let digest = canonical_json_sha256(profile).map_err(|e| e.to_string())?;
        for (id, row) in &profile.mir_to_llvm {
            let Row::WordPaths {
                input,
                relation,
                partition,
                partition_sha256,
                source_sha256,
            } = row
            else {
                continue;
            };
            if input.definition != *id
                || !contracts_schema::is_valid_sha256_hex(source_sha256)
                || partition
                    .to_str()
                    .and_then(|path| profile.llvm_partitions.get(path))
                    != Some(partition_sha256)
                || &input.relation().map_err(|e| format!("{id}: {e}"))? != relation
            {
                return Err(format!("stale MIR or LLVM path relation for {id}"));
            }
            let hash = canonical_json_sha256(&(&digest, id, row)).map_err(|e| e.to_string())?;
            let layout = relation
                .geometry
                .iter()
                .map(|(a, b)| format!("(eqb {a} {b})"))
                .collect::<Vec<_>>()
                .join(" && ");
            writeln!(
                source,
                "\npub layout_{hash} : ({layout}) ≡ true\nlayout_{hash} = refl"
            )
            .unwrap();
            writeln!(
                        source,
                        "\npub paths_{hash} : (x y arg owner : ℕ) → {} ≡ {}\npaths_{hash} x y arg owner = refl",
                        relation.mir,
                        relation.llvm,
                    )
                    .unwrap();
            names.push(format!("rust_m2_cert.layout_{hash}"));
            names.push(format!("rust_m2_cert.paths_{hash}"));
        }
    }
    Ok(names)
}

#[cfg(test)]
mod tests;
