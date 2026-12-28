//! Preserve the ordinary MIR observations, including definitions outside the
//! scalar fragment. A dependency is an open obligation, never an axiom.

use super::{array, dispatch, string, Definition, Result};
use crate::canonical_digest;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

fn dependencies(function: &Value) -> Result<Vec<Value>> {
    let mut result = Vec::new();
    for dep in array(function, "dependencies")? {
        let name = string(dep, "crate_name")?;
        let path = string(dep, "callee_path")?;
        let hash = string(dep, "def_hash")?;
        let id = canonical_digest(&json!({"crate_name":name, "def_path":path, "def_hash":hash}))?;
        result.push(json!({
            "target_id":format!("rustc:{id}"), "qualified_name":format!("{name}::{path}"),
            "kind":string(dep,"kind")?, "status":"unproved", "used_as_axiom":false
        }));
    }
    Ok(result)
}

pub(super) struct Selection<'a> {
    pub config: &'a Value,
    pub files: &'a Value,
    pub sources: String,
    pub profile: String,
    pub compiler: String,
    pub frontend: &'a Value,
}

impl Selection<'_> {
    pub fn definition(
        &self,
        row: &Definition,
        mut function: Value,
        version: Option<&str>,
    ) -> Result<Value> {
        let mut unit = serde_json::to_value(row).map_err(|e| e.to_string())?;
        let dependencies = dependencies(&function)?;
        let metadata = match version {
            None => canonical_digest(&json!("none"))?,
            Some(_) => {
                let doc = array(&function, "contract_docs")?
                    .iter()
                    .find(|d| d.as_str().is_some_and(|s| s.starts_with("cpp-contracts:")))
                    .ok_or("missing contract annotation")?;
                canonical_digest(doc)?
            }
        };
        // The native inventory records annotation bytes only. A typed
        // contract or an expanded caller requires a separate scalar check.
        let contract = match version {
            None => canonical_digest(&json!({"status":"pending","def_hash":function["def_hash"]}))?,
            Some(_) => canonical_digest(
                &json!({"status":"unexamined","metadata":metadata,"def_hash":function["def_hash"]}),
            )?,
        };
        let mut receipt = json!({
            "language":"rust","profile_name":"dev",
            "source_file":string(&function["source"]["begin"],"file")?,
            "parameter_projections":function["projections"],
            "macro_version":version.unwrap_or("none"),"contract_metadata_sha256":metadata,
        });
        for key in [
            "package",
            "rustc_args_sha256",
            "mir_stage",
            "target_triple",
            "pointer_width",
            "opt_level",
            "overflow_checks",
            "features",
        ] {
            receipt[key] = self.config[key].clone();
        }
        for key in [
            "crate_name",
            "def_path",
            "def_hash",
            "result_variants",
            "synchronization",
            "constructor",
            "guarded_take",
            "reader_paths",
            "effects",
            "is_async",
            "mutable_parameters",
            "atomic_event",
            "cursor_split",
            "cleanups",
            "coroutines",
            "induction",
            "unrolled_backedges",
        ] {
            receipt[key] = function
                .get_mut(key)
                .ok_or_else(|| format!("missing compiler field {key}"))?
                .take();
        }
        if !function["preservation"].is_null() {
            receipt["preservation"] = function["preservation"].take();
            receipt["preservation"]["text"] = function["source_text"].clone();
        }
        if !function["exits"].is_null() {
            receipt["exits"] = function["exits"].take();
        }
        for frame in receipt["coroutines"]
            .as_array_mut()
            .ok_or("missing coroutine graph list")?
        {
            if !frame.is_object() {
                return Err("invalid coroutine graph".into());
            }
            frame["dispatch"] = dispatch::link(frame);
        }
        // Use rustc's source map. Disk offsets can refer to an unnormalized
        // source file, and a generated function can have no text span.
        let source = match function.get("source_text") {
            Some(Value::String(text)) => hex::encode(Sha256::digest(text.as_bytes())),
            Some(Value::Null) => self.sources.clone(),
            _ => return Err(format!("missing source text for {}", row.qualified_name)),
        };
        unit["profile_id"] = json!("rust-dev");
        unit["freshness"] = json!({
            "source_fingerprint":source,
            "dependency_fingerprint":canonical_digest(&json!({"dep_files":self.files,"callees":dependencies,
                                                              "cleanups":receipt["cleanups"]}))?,
            "ir_fingerprint":canonical_digest(&json!({"extraction_status":function["extraction_status"],
                                           "body":function["body"], "overflow_checks":self.config["overflow_checks"]}))?,
            "contract_fingerprint":contract,"profile_input_fingerprint":self.profile,
            "compiler_fingerprint":self.compiler,"frontend_fingerprint":self.frontend,
        });
        unit["dependencies"] = Value::Array(dependencies);
        unit["receipt_sha256"] = json!(canonical_digest(&receipt)?);
        unit["source_receipt"] = receipt;
        unit["unit_fingerprint"] = json!(canonical_digest(&unit)?);
        Ok(unit)
    }
}
