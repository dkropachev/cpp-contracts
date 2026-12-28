//! Non-destructive `*.contracts.hpp` sidecar scaffolding (`contracts scaffold`).
//!
//! Reads an inventory/backlog JSON (`functions` + `types` + `profiles`), creates
//! missing `*.contracts.hpp` sidecars with `//@ status pending`, and inserts
//! missing targets or disjoint profile-scoped blocks (`#229`) into existing
//! sidecars while preserving every existing `ready` block byte-exact.
//!
//! Guarantees:
//! - Uses `contracts_schema::fs_safe::atomic_write_text` and `strict_contained_path`.
//! - NEVER modifies upstream `.hh`/`.cc`/`.h` source files.
//! - Supports `--check` dry-run mode failing closed when scaffolding is out of date.

use contracts_schema::{
    atomic_write_text, canonical_json_sha256, is_normalized_relpath, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, strict_contained_path, to_canonical_json_string,
    AnnotationStatus,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::Path;

use crate::error::SidecarError;
use crate::parser::{parse_sidecar_str, verify_monotonic_preservation};
use crate::scanner::is_excluded_relpath;

const BUILTIN_CPP_TYPES: &[&str] = &[
    "void",
    "bool",
    "int",
    "unsigned int",
    "long",
    "unsigned long",
    "long long",
    "unsigned long long",
    "short",
    "unsigned short",
    "char",
    "signed char",
    "unsigned char",
    "float",
    "double",
];

const RECORD_CONTEXT_KINDS: &[&str] = &[
    "ClassDecl",
    "StructDecl",
    "UnionDecl",
    "ClassTemplate",
    "ClassTemplatePartialSpecialization",
];

const UNCONDITIONAL_NOEXCEPT_SPECS: &[i64] = &[1, 4, 7];

/// Options controlling `scaffold_from_inventory`.
#[derive(Debug, Clone, Default)]
pub struct ScaffoldOptions {
    /// Dry-run check mode: write nothing and report whether scaffolding is out of date.
    pub check_only: bool,
    /// Additional path prefixes to exclude from scaffolding.
    pub exclude_prefixes: Vec<String>,
}

/// Summary report returned by `scaffold_from_inventory`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScaffoldReport {
    pub schema_version: u32,
    pub kind: String,
    pub status: String,
    pub check_only: bool,
    pub out_of_date: bool,
    pub created_files: Vec<String>,
    pub updated_files: Vec<String>,
    pub unchanged_files: Vec<String>,
    pub added_targets: usize,
    pub added_types: usize,
    pub preserved_ready_targets: usize,
}

#[derive(Debug, Clone)]
struct FunctionVariant {
    key: String,
    entry: Value,
    profiles: BTreeMap<String, Value>,
}

#[derive(Debug, Clone)]
struct RecordVariant {
    id: String,
    cpp: String,
    location: Value,
    file: String,
    profiles: BTreeSet<String>,
}

#[derive(Debug, Default)]
struct PlannedSidecar {
    aliases: BTreeMap<String, String>,
    type_blocks: Vec<PlannedTypeBlock>,
    target_blocks: Vec<PlannedTargetBlock>,
}

#[derive(Debug, Clone)]
struct PlannedTypeBlock {
    id: String,
    profiles: Vec<String>,
    rendered: String,
}

#[derive(Debug, Clone)]
struct PlannedTargetBlock {
    id: String,
    profiles: Vec<String>,
    rendered: String,
}

/// Compute the deterministic symbolic C++ type alias name (`type_<sha256[:16]>`).
pub fn type_alias_name(cpp: &str) -> String {
    let hex = sha256_bytes(cpp.as_bytes());
    format!("type_{}", &hex[..16])
}

/// Sanitize an arbitrary UTF-8 ID suffix into a safe ASCII `[A-Za-z0-9_]` identifier
/// fragment of at most `max_chars` characters, falling back to a SHA-256 hex prefix
/// if no valid characters remain (preventing UTF-8 panics and C++ stub injection).
fn sanitize_cpp_id_suffix(raw: &str, max_chars: usize) -> String {
    let sanitized: String = raw
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
        .take(max_chars)
        .collect();
    if sanitized.is_empty() {
        let hex = sha256_bytes(raw.as_bytes());
        hex[..max_chars.min(hex.len())].to_string()
    } else {
        sanitized
    }
}

fn is_valid_cpp_ident(s: &str) -> bool {
    !s.is_empty()
        && s.chars().enumerate().all(|(i, c)| {
            if i == 0 {
                c.is_ascii_alphabetic() || c == '_'
            } else {
                c.is_ascii_alphanumeric() || c == '_'
            }
        })
        && s != "self"
        && s != "result"
}

fn parameter_names(params: &[Value]) -> Vec<String> {
    let mut used = BTreeSet::new();
    let mut out = Vec::with_capacity(params.len());
    for (idx, p) in params.iter().enumerate() {
        let candidate = p
            .get("name")
            .and_then(Value::as_str)
            .map(str::trim)
            .unwrap_or("");
        if is_valid_cpp_ident(candidate) && used.insert(candidate.to_string()) {
            out.push(candidate.to_string());
        } else {
            let mut fallback = format!("arg{idx}");
            let mut n = idx;
            while !used.insert(fallback.clone()) {
                n += 1;
                fallback = format!("arg{n}");
            }
            out.push(fallback);
        }
    }
    out
}

fn selector_for_entry(entry: &Value) -> Result<String, SidecarError> {
    let qname = entry
        .get("qualified_name")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| SidecarError::Inventory {
            message: "function entry missing non-empty `qualified_name`".to_string(),
        })?;
    let sig = entry
        .get("canonical_signature")
        .and_then(Value::as_str)
        .unwrap_or("void ()");
    let params = entry
        .get("parameters")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .map(|p| {
                    p.get("canonical_type")
                        .or_else(|| p.get("type"))
                        .and_then(Value::as_str)
                        .unwrap_or("int")
                })
                .collect::<Vec<_>>()
                .join(", ")
        })
        .unwrap_or_default();
    let suffix = match sig.rfind(')') {
        Some(pos) => &sig[pos + 1..],
        None => "",
    };
    Ok(format!("{qname}({params}){suffix}"))
}

fn binding_base(entry: &Value) -> Result<Map<String, Value>, SidecarError> {
    let obj = entry.as_object().ok_or_else(|| SidecarError::Inventory {
        message: "function entry must be a JSON object".to_string(),
    })?;
    let id = obj
        .get("id")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| SidecarError::Inventory {
            message: "function entry missing non-empty `id`".to_string(),
        })?;
    let owner = obj
        .get("owner")
        .and_then(Value::as_object)
        .ok_or_else(|| SidecarError::Inventory {
            message: format!("function `{id}` missing `owner` object"),
        })?;
    let owner_file = owner
        .get("file")
        .and_then(Value::as_str)
        .ok_or_else(|| SidecarError::Inventory {
            message: format!("function `{id}` missing `owner.file`"),
        })?;
    if !is_normalized_relpath(owner_file) {
        return Err(SidecarError::Inventory {
            message: format!(
                "function `{id}` has invalid non-normalized `owner.file`: `{owner_file}`"
            ),
        });
    }
    let line_ok = owner
        .get("line")
        .and_then(Value::as_u64)
        .map(|n| n >= 1)
        .unwrap_or(false);
    if !line_ok {
        return Err(SidecarError::Inventory {
            message: format!("function `{id}` requires positive integer `owner.line` >= 1"),
        });
    }

    let mut out = Map::new();
    out.insert("id".to_string(), Value::String(id.to_string()));
    out.insert(
        "canonical_signature".to_string(),
        obj.get("canonical_signature")
            .cloned()
            .unwrap_or_else(|| Value::String("void ()".to_string())),
    );
    out.insert(
        "qualifiers".to_string(),
        obj.get("qualifiers").cloned().unwrap_or_else(|| {
            json!({
                "const": false,
                "exception_specification": 0,
                "ref": "none",
                "static": false,
            })
        }),
    );
    out.insert(
        "template_context".to_string(),
        obj.get("template_context")
            .cloned()
            .unwrap_or_else(|| Value::Array(Vec::new())),
    );
    out.insert(
        "template_parameters".to_string(),
        obj.get("template_parameters")
            .cloned()
            .unwrap_or_else(|| Value::Array(Vec::new())),
    );
    out.insert("owner".to_string(), Value::Object(owner.clone()));
    out.insert(
        "ownership".to_string(),
        obj.get("ownership")
            .cloned()
            .unwrap_or_else(|| Value::String("definition".to_string())),
    );
    Ok(out)
}

fn generate_stub(entry: &Value) -> Result<(String, BTreeMap<String, String>), SidecarError> {
    let mut aliases = BTreeMap::new();
    let mut spelling = |cpp: &str| -> String {
        if BUILTIN_CPP_TYPES.contains(&cpp) {
            cpp.to_string()
        } else {
            let alias = type_alias_name(cpp);
            aliases.insert(alias.clone(), cpp.to_string());
            alias
        }
    };

    let mut params_out = Vec::new();
    let contexts = entry
        .get("contexts")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    let qualifiers = entry.get("qualifiers").and_then(Value::as_object);
    let is_static = qualifiers
        .and_then(|q| q.get("static"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let is_const = qualifiers
        .and_then(|q| q.get("const"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let exc_spec = qualifiers
        .and_then(|q| q.get("exception_specification"))
        .and_then(Value::as_i64)
        .unwrap_or(0);

    let has_record_ctx = contexts.iter().any(|c| {
        c.get("kind")
            .and_then(Value::as_str)
            .map(|k| RECORD_CONTEXT_KINDS.contains(&k))
            .unwrap_or(false)
    });
    if has_record_ctx && !is_static {
        let owner_cpp = contexts
            .iter()
            .filter_map(|c| c.get("display_name").and_then(Value::as_str))
            .collect::<Vec<_>>()
            .join("::");
        if !owner_cpp.is_empty() {
            let prefix = if is_const { "const " } else { "" };
            let sp = spelling(&owner_cpp);
            params_out.push(format!("{prefix}{sp}& self"));
        }
    }

    let raw_params = entry
        .get("parameters")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    let names = parameter_names(&raw_params);
    for (name, p) in names.into_iter().zip(raw_params.iter()) {
        let ty = p
            .get("type")
            .or_else(|| p.get("canonical_type"))
            .and_then(Value::as_str)
            .unwrap_or("int");
        let sp = spelling(ty);
        params_out.push(format!("{sp} {name}"));
    }

    let kind = entry.get("kind").and_then(Value::as_str).unwrap_or("");
    let result_type = entry
        .get("result_type")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty());
    let ret = if matches!(kind, "CXXConstructor" | "CXXDestructor") || result_type.is_none() {
        "void".to_string()
    } else {
        spelling(result_type.unwrap_or("void"))
    };

    let id = entry
        .get("id")
        .and_then(Value::as_str)
        .ok_or_else(|| SidecarError::Inventory {
            message: "function entry missing `id`".to_string(),
        })?;
    let suffix_id = id.rsplit(':').next().unwrap_or(id);
    let short_id = sanitize_cpp_id_suffix(suffix_id, 20);
    let fn_name = format!("contract_{short_id}");
    let exc_suffix = if UNCONDITIONAL_NOEXCEPT_SPECS.contains(&exc_spec) {
        " noexcept"
    } else {
        ""
    };
    let decl = format!("{ret} {fn_name}({}){exc_suffix};", params_out.join(", "));
    Ok((decl, aliases))
}

fn variant_key(entry: &Value, stub_decl: &str) -> Result<String, SidecarError> {
    let base = Value::Object(binding_base(entry)?);
    let qname = entry
        .get("qualified_name")
        .and_then(Value::as_str)
        .unwrap_or("");
    let param_types: Vec<&str> = entry
        .get("parameters")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .map(|p| {
                    p.get("canonical_type")
                        .or_else(|| p.get("type"))
                        .and_then(Value::as_str)
                        .unwrap_or("")
                })
                .collect()
        })
        .unwrap_or_default();
    let payload = json!({
        "binding": base,
        "qualified_name": qname,
        "parameter_types": param_types,
        "stub": stub_decl,
    });
    Ok(canonical_json_sha256(&payload)?)
}

fn collect_inventory_variants(
    report: &Value,
    extra_excludes: &[String],
) -> Result<(BTreeMap<String, PlannedSidecar>, Vec<String>), SidecarError> {
    let obj = report.as_object().ok_or_else(|| SidecarError::Inventory {
        message: "inventory JSON must be an object".to_string(),
    })?;
    let schema_ver = obj
        .get("schema_version")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    if schema_ver != 1 {
        return Err(SidecarError::Inventory {
            message: format!("unsupported inventory schema_version `{schema_ver}` (expected 1)"),
        });
    }

    let toolchain_fp = obj
        .get("toolchain")
        .and_then(|t| t.get("lock_fingerprint").or_else(|| t.get("fingerprint")))
        .and_then(Value::as_str)
        .unwrap_or("unpinned-toolchain")
        .to_string();

    let mut excludes: Vec<String> = obj
        .get("scope")
        .and_then(|s| s.get("exclude_prefixes"))
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    excludes.extend(extra_excludes.iter().cloned());

    // Normalize both `source-inventory` (per-profile functions) and flat inventory JSON
    // (`functions` + `types` + `profiles`) into profile buckets.
    let mut profile_buckets: Vec<(String, String, Vec<Value>, Vec<Value>)> = Vec::new();
    let mut seen_profile_ids = BTreeSet::new();

    if let Some(profiles) = obj.get("profiles").and_then(Value::as_array) {
        if profiles.iter().all(|p| p.is_object()) && !profiles.is_empty() {
            for p in profiles {
                let pid = p
                    .get("id")
                    .and_then(Value::as_str)
                    .filter(|s| !s.trim().is_empty())
                    .ok_or_else(|| SidecarError::Inventory {
                        message: "inventory profile missing non-empty string `id`".to_string(),
                    })?
                    .to_string();
                if !seen_profile_ids.insert(pid.clone()) {
                    return Err(SidecarError::Inventory {
                        message: format!("duplicate inventory profile `{pid}`"),
                    });
                }
                let status = p
                    .get("status")
                    .and_then(Value::as_str)
                    .unwrap_or("inventoried");
                if matches!(status, "unsupported" | "tool-error") {
                    return Err(SidecarError::Inventory {
                        message: format!(
                            "cannot scaffold from failed inventory profile `{pid}` (status={status})"
                        ),
                    });
                }
                if status != "inventoried" {
                    continue;
                }
                let input_fp = p
                    .get("input_fingerprint")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string();
                let fns = p
                    .get("functions")
                    .and_then(Value::as_array)
                    .cloned()
                    .unwrap_or_default();
                let recs = p
                    .get("types")
                    .or_else(|| p.get("records"))
                    .and_then(Value::as_array)
                    .cloned()
                    .unwrap_or_default();
                profile_buckets.push((pid, input_fp, fns, recs));
            }
        } else {
            // Flat format with `profiles: ["c++23-dev", ...]` + top-level `functions`/`types`.
            let fns = obj
                .get("functions")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            let recs = obj
                .get("types")
                .or_else(|| obj.get("records"))
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            for p in profiles {
                let pid = p
                    .as_str()
                    .filter(|s| !s.trim().is_empty())
                    .ok_or_else(|| SidecarError::Inventory {
                        message: "profile name must be a non-empty string".to_string(),
                    })?
                    .to_string();
                if !seen_profile_ids.insert(pid.clone()) {
                    return Err(SidecarError::Inventory {
                        message: format!("duplicate inventory profile `{pid}`"),
                    });
                }
                profile_buckets.push((pid, String::new(), fns.clone(), recs.clone()));
            }
        }
    } else if obj.get("functions").is_some() || obj.get("types").is_some() {
        let fns = obj
            .get("functions")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let recs = obj
            .get("types")
            .or_else(|| obj.get("records"))
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        profile_buckets.push(("default".to_string(), String::new(), fns, recs));
    } else {
        return Err(SidecarError::Inventory {
            message: "inventory must contain `profiles` or `functions`".to_string(),
        });
    }

    // Group functions by (target_id -> variants), detecting duplicates within the same profile.
    let mut fn_entries: BTreeMap<String, Vec<FunctionVariant>> = BTreeMap::new();
    let mut fn_seen_profiles: HashMap<String, BTreeSet<String>> = HashMap::new();

    // Group types by (record_id -> variants)
    let mut type_entries: BTreeMap<String, BTreeMap<String, RecordVariant>> = BTreeMap::new();

    for (pid, input_fp, fns, recs) in profile_buckets {
        for entry in fns {
            let base = binding_base(&entry)?;
            let id = base["id"].as_str().unwrap().to_string();
            let owner_file = base["owner"]["file"].as_str().unwrap();
            if is_excluded_relpath(owner_file, &excludes) {
                continue;
            }
            if !fn_seen_profiles
                .entry(id.clone())
                .or_default()
                .insert(pid.clone())
            {
                return Err(SidecarError::Inventory {
                    message: format!("duplicate canonical function `{id}` in profile `{pid}`"),
                });
            }
            let (stub_decl, _) = generate_stub(&entry)?;
            let vkey = variant_key(&entry, &stub_decl)?;
            let profile_meta = json!({
                "source_fingerprint": entry.get("source_fingerprint").and_then(Value::as_str).unwrap_or(""),
                "dependency_fingerprint": entry.get("dependency_fingerprint").and_then(Value::as_str).unwrap_or(""),
                "input_fingerprint": input_fp,
            });

            let variants = fn_entries.entry(id).or_default();
            if let Some(existing) = variants.iter_mut().find(|v| v.key == vkey) {
                existing.profiles.insert(pid.clone(), profile_meta);
            } else {
                let mut profiles = BTreeMap::new();
                profiles.insert(pid.clone(), profile_meta);
                variants.push(FunctionVariant {
                    key: vkey,
                    entry,
                    profiles,
                });
            }
        }

        for rec in recs {
            let rec_obj = rec.as_object().ok_or_else(|| SidecarError::Inventory {
                message: "type/record entry must be a JSON object".to_string(),
            })?;
            let id = rec_obj
                .get("id")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .ok_or_else(|| SidecarError::Inventory {
                    message: "type entry missing non-empty `id`".to_string(),
                })?
                .to_string();
            let cpp = rec_obj
                .get("cpp")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .ok_or_else(|| SidecarError::Inventory {
                    message: format!("type `{id}` missing non-empty `cpp`"),
                })?
                .to_string();
            let location = rec_obj
                .get("location")
                .cloned()
                .ok_or_else(|| SidecarError::Inventory {
                    message: format!("type `{id}` missing `location`"),
                })?;
            let file = location
                .get("file")
                .and_then(Value::as_str)
                .ok_or_else(|| SidecarError::Inventory {
                    message: format!("type `{id}` missing `location.file`"),
                })?
                .to_string();
            if !is_normalized_relpath(&file) {
                return Err(SidecarError::Inventory {
                    message: format!("type `{id}` has invalid `location.file`: `{file}`"),
                });
            }
            if is_excluded_relpath(&file, &excludes) {
                continue;
            }
            let rkey = canonical_json_sha256(&json!({
                "id": id,
                "cpp": cpp,
                "location": location,
            }))?;
            let by_rec = type_entries.entry(id.clone()).or_default();
            let entry = by_rec.entry(rkey).or_insert_with(|| RecordVariant {
                id,
                cpp,
                location,
                file,
                profiles: BTreeSet::new(),
            });
            entry.profiles.insert(pid.clone());
        }
    }

    if fn_entries.is_empty() && type_entries.is_empty() {
        return Err(SidecarError::Inventory {
            message: "inventory contains no in-scope functions or types to scaffold".to_string(),
        });
    }

    let mut planned: BTreeMap<String, PlannedSidecar> = BTreeMap::new();

    // Build planned type blocks
    for by_rec in type_entries.values() {
        let multi_variant = by_rec.len() > 1;
        for variant in by_rec.values() {
            let sidecar_rel = format!("{}.contracts.hpp", variant.file);
            let group = planned.entry(sidecar_rel).or_default();
            let short_id = sanitize_cpp_id_suffix(&variant.id, 20);
            let mut payload = Map::new();
            payload.insert("cpp".to_string(), Value::String(variant.cpp.clone()));
            payload.insert("id".to_string(), Value::String(variant.id.clone()));
            payload.insert("location".to_string(), variant.location.clone());
            let profiles_vec: Vec<String> = variant.profiles.iter().cloned().collect();
            if multi_variant {
                payload.insert(
                    "profiles".to_string(),
                    Value::Array(
                        profiles_vec
                            .iter()
                            .map(|p| Value::String(p.clone()))
                            .collect(),
                    ),
                );
            }
            let json_str = to_canonical_json_string(&Value::Object(payload))?;
            let rendered = format!("//@ type {json_str}\nstruct record_{short_id};");
            group.type_blocks.push(PlannedTypeBlock {
                id: variant.id.clone(),
                profiles: if multi_variant {
                    profiles_vec
                } else {
                    Vec::new()
                },
                rendered,
            });
        }
    }

    // Build planned function target blocks
    for (tid, variants) in fn_entries {
        let multi_variant = variants.len() > 1;
        for variant in variants {
            let base = binding_base(&variant.entry)?;
            let owner_file = base["owner"]["file"].as_str().unwrap().to_string();
            let sidecar_rel = format!("{owner_file}.contracts.hpp");
            let (stub_decl, aliases) = generate_stub(&variant.entry)?;
            let sel = selector_for_entry(&variant.entry)?;

            let mut payload = base;
            let profiles_map: Map<String, Value> = variant
                .profiles
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            payload.insert("profiles".to_string(), Value::Object(profiles_map));
            payload.insert("toolchain".to_string(), Value::String(toolchain_fp.clone()));
            let bind_json = to_canonical_json_string(&Value::Object(payload))?;

            let profile_list: Vec<String> = variant.profiles.keys().cloned().collect();
            let mut lines = Vec::new();
            lines.push(format!("//@ target {sel}"));
            if multi_variant {
                lines.push(format!("//@ profiles {}", profile_list.join(", ")));
            }
            lines.push(format!("//@ bind {bind_json}"));
            lines.push("//@ status pending".to_string());
            lines.push(stub_decl);
            let rendered = lines.join("\n");

            let group = planned.entry(sidecar_rel).or_default();
            for (k, v) in aliases {
                group.aliases.entry(k).or_insert(v);
            }
            group.target_blocks.push(PlannedTargetBlock {
                id: tid.clone(),
                profiles: profile_list,
                rendered,
            });
        }
    }

    Ok((planned, excludes))
}

fn render_new_sidecar(plan: &PlannedSidecar) -> String {
    let mut out = String::new();
    out.push_str(
        "// Adjacent source contract declarations. Implementations remain in the original source.\n",
    );
    out.push_str("#pragma once\n");
    out.push_str("namespace cpp_contract_sidecars {\n");
    for (alias, cpp) in &plan.aliases {
        out.push_str("// symbolic C++ type: ");
        out.push_str(&cpp.replace('\n', " "));
        out.push('\n');
        out.push_str("struct ");
        out.push_str(alias);
        out.push_str(";\n");
    }
    let mut blocks: Vec<&str> = Vec::new();
    for tb in &plan.type_blocks {
        blocks.push(&tb.rendered);
    }
    for tgt in &plan.target_blocks {
        blocks.push(&tgt.rendered);
    }
    if !blocks.is_empty() {
        out.push('\n');
        out.push_str(&blocks.join("\n\n"));
        out.push('\n');
    }
    out.push_str("}\n");
    out
}

fn profile_sets_overlap(existing: &[String], incoming: &[String]) -> bool {
    if existing.is_empty() || incoming.is_empty() {
        return true;
    }
    let set: BTreeSet<&str> = existing.iter().map(String::as_str).collect();
    incoming.iter().any(|p| set.contains(p.as_str()))
}

fn merge_existing_sidecar(
    sidecar_rel: &str,
    existing_text: &str,
    plan: &PlannedSidecar,
) -> Result<(Option<String>, usize, usize, usize), SidecarError> {
    let expected_src = sidecar_rel.strip_suffix(".contracts.hpp");
    let parsed = parse_sidecar_str(sidecar_rel, existing_text, expected_src)?;

    let preserved_ready = parsed
        .target_blocks
        .iter()
        .filter(|t| t.status == AnnotationStatus::Ready)
        .count();

    // Missing symbolic type aliases
    let existing_aliases: BTreeSet<&str> = parsed
        .preamble
        .aliases
        .iter()
        .map(|a| a.alias.as_str())
        .collect();
    let missing_aliases: Vec<(&String, &String)> = plan
        .aliases
        .iter()
        .filter(|(alias, _)| !existing_aliases.contains(alias.as_str()))
        .collect();

    // Missing type blocks (disjoint by id + profile scope)
    let mut missing_types = Vec::new();
    for planned_tb in &plan.type_blocks {
        let overlaps = parsed.type_blocks.iter().any(|existing| {
            existing.type_payload.id == planned_tb.id
                && profile_sets_overlap(&existing.effective_profiles, &planned_tb.profiles)
        });
        if !overlaps {
            missing_types.push(planned_tb.rendered.clone());
        }
    }

    // Missing target blocks (disjoint by target_id + profile scope per #229!)
    let mut missing_targets = Vec::new();
    for planned_tgt in &plan.target_blocks {
        let overlaps = parsed.target_blocks.iter().any(|existing| {
            existing.bind.id == planned_tgt.id
                && profile_sets_overlap(&existing.effective_profiles, &planned_tgt.profiles)
        });
        if !overlaps {
            missing_targets.push(planned_tgt.rendered.clone());
        }
    }

    if missing_aliases.is_empty() && missing_types.is_empty() && missing_targets.is_empty() {
        return Ok((None, 0, 0, preserved_ready));
    }

    // Non-destructively insert missing items while keeping every existing line & ready block byte-exact!
    let mut updated = existing_text.to_string();

    // 1. Insert missing symbolic aliases right after `namespace cpp_contract_sidecars {` (or last existing alias)
    if !missing_aliases.is_empty() {
        let mut alias_chunk = String::new();
        for (alias, cpp) in &missing_aliases {
            alias_chunk.push_str("// symbolic C++ type: ");
            alias_chunk.push_str(&cpp.replace('\n', " "));
            alias_chunk.push('\n');
            alias_chunk.push_str("struct ");
            alias_chunk.push_str(alias);
            alias_chunk.push_str(";\n");
        }
        if let Some(pos) = updated.find("namespace cpp_contract_sidecars {") {
            let mut insert_at = pos + "namespace cpp_contract_sidecars {".len();
            let bytes = updated.as_bytes();
            if insert_at < bytes.len() && bytes[insert_at] == b'\r' {
                insert_at += 1;
            }
            if insert_at < bytes.len() && bytes[insert_at] == b'\n' {
                insert_at += 1;
            } else {
                alias_chunk.insert(0, '\n');
            }
            updated.insert_str(insert_at, &alias_chunk);
        } else {
            updated.insert_str(0, &alias_chunk);
        }
    }

    // 2. Insert missing type blocks and target blocks right before the final closing `}`
    let mut additions = Vec::new();
    additions.extend(missing_types.iter().cloned());
    additions.extend(missing_targets.iter().cloned());

    if !additions.is_empty() {
        let insert_body = format!("\n{}\n", additions.join("\n\n"));
        if let Some(close_idx) = updated.rfind('}') {
            let prefix = updated[..close_idx].trim_end_matches(['\r', '\n']);
            let suffix = &updated[close_idx..];
            updated = format!("{prefix}\n{insert_body}{suffix}");
            if !updated.ends_with('\n') {
                updated.push('\n');
            }
        } else {
            updated.push_str(&insert_body);
        }
    }

    // Verify monotonic preservation of every existing alias/type/target/bind/stub and every `ready` block!
    verify_monotonic_preservation(sidecar_rel, existing_text, &updated)?;
    // Verify merged file still parses cleanly fail-closed!
    parse_sidecar_str(sidecar_rel, &updated, expected_src)?;

    Ok((
        Some(updated),
        missing_targets.len(),
        missing_types.len(),
        preserved_ready,
    ))
}

/// Scaffold missing sidecars and targets non-destructively from an inventory JSON value.
///
/// NEVER modifies upstream `.hh`/`.cc` files; writes ONLY `*.contracts.hpp` sidecars
/// atomically (or performs a dry-run check when `opts.check_only == true`).
pub fn scaffold_from_inventory_value(
    repo_root: &Path,
    inventory: &Value,
    opts: &ScaffoldOptions,
) -> Result<ScaffoldReport, SidecarError> {
    reject_symlink_ancestors(repo_root, None)?;
    let root_meta = fs::symlink_metadata(repo_root).map_err(|e| SidecarError::Integrity {
        path: repo_root.display().to_string(),
        message: format!("failed to stat repository root: {e}"),
    })?;
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return Err(SidecarError::Integrity {
            path: repo_root.display().to_string(),
            message: "repository root must be a non-symlink directory".to_string(),
        });
    }

    let (planned, _excludes) = collect_inventory_variants(inventory, &opts.exclude_prefixes)?;

    let mut created_files = Vec::new();
    let mut updated_files = Vec::new();
    let mut unchanged_files = Vec::new();
    let mut added_targets = 0usize;
    let mut added_types = 0usize;
    let mut preserved_ready_targets = 0usize;

    for (sidecar_rel, plan) in &planned {
        // Hard guard: scaffold may ONLY ever write `*.contracts.hpp` sidecars!
        if !sidecar_rel.ends_with(".contracts.hpp") {
            return Err(SidecarError::Scaffold {
                path: sidecar_rel.clone(),
                message: "refusing to write non-sidecar path".to_string(),
            });
        }
        let orig_rel = &sidecar_rel[..sidecar_rel.len() - ".contracts.hpp".len()];
        // Verify adjacent source path is strictly contained and not a symlink.
        let orig_path = strict_contained_path(repo_root, orig_rel)?;
        if let Ok(om) = fs::symlink_metadata(&orig_path) {
            if om.file_type().is_symlink() {
                return Err(SidecarError::Integrity {
                    path: orig_rel.to_string(),
                    message: "refusing symlinked adjacent source file during scaffolding".to_string(),
                });
            }
            if !om.file_type().is_file() {
                return Err(SidecarError::Integrity {
                    path: orig_rel.to_string(),
                    message: "adjacent source path exists but is not a regular file".to_string(),
                });
            }
        }

        let sidecar_path = strict_contained_path(repo_root, sidecar_rel)?;
        match fs::symlink_metadata(&sidecar_path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(SidecarError::Integrity {
                        path: sidecar_rel.clone(),
                        message: "refusing symlinked sidecar file".to_string(),
                    });
                }
                if !meta.file_type().is_file() {
                    return Err(SidecarError::Integrity {
                        path: sidecar_rel.clone(),
                        message: "sidecar path exists but is not a regular file".to_string(),
                    });
                }
                let existing_text = read_regular_to_string(&sidecar_path)?;
                let (merged, add_tgts, add_types, ready_cnt) =
                    merge_existing_sidecar(sidecar_rel, &existing_text, plan)?;
                preserved_ready_targets += ready_cnt;
                if let Some(new_text) = merged {
                    if !opts.check_only {
                        atomic_write_text(&sidecar_path, &new_text)?;
                    }
                    updated_files.push(sidecar_rel.clone());
                    added_targets += add_tgts;
                    added_types += add_types;
                } else {
                    unchanged_files.push(sidecar_rel.clone());
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                let rendered = render_new_sidecar(plan);
                // Validate generated sidecar parses cleanly before writing!
                parse_sidecar_str(sidecar_rel, &rendered, Some(orig_rel))?;
                if !opts.check_only {
                    atomic_write_text(&sidecar_path, &rendered)?;
                }
                created_files.push(sidecar_rel.clone());
                added_targets += plan.target_blocks.len();
                added_types += plan.type_blocks.len();
            }
            Err(e) => {
                return Err(SidecarError::Integrity {
                    path: sidecar_rel.clone(),
                    message: format!("failed to stat sidecar path: {e}"),
                });
            }
        }
    }

    let out_of_date = !created_files.is_empty() || !updated_files.is_empty();
    let status = if opts.check_only && out_of_date {
        "out-of-date".to_string()
    } else {
        "ok".to_string()
    };

    Ok(ScaffoldReport {
        schema_version: 1,
        kind: "sidecar-scaffold".to_string(),
        status,
        check_only: opts.check_only,
        out_of_date,
        created_files,
        updated_files,
        unchanged_files,
        added_targets,
        added_types,
        preserved_ready_targets,
    })
}

/// Load an inventory JSON file (rejecting symlinks) and run `scaffold_from_inventory_value`.
pub fn scaffold_from_inventory_file(
    repo_root: &Path,
    inventory_path: &Path,
    opts: &ScaffoldOptions,
) -> Result<ScaffoldReport, SidecarError> {
    let raw = read_regular_to_string(inventory_path)?;
    let parsed: Value = serde_json::from_str(&raw).map_err(|e| SidecarError::Inventory {
        message: format!(
            "corrupt JSON in inventory `{}`: {e}",
            inventory_path.display()
        ),
    })?;
    scaffold_from_inventory_value(repo_root, &parsed, opts)
}
