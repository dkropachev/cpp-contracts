//! A compiler observation about an abstract interface never supplies
//! a source contract or a preservation fact for a concrete implementation.
use crate::CppError;
use contracts_frontend_cpp::members::PureVirtual;
use contracts_incremental::obligations::{Evidence, Fact, Kind};
use contracts_schema::{canonical_json_sha256, sha256_file, strict_contained_path};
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
    ) -> Result<Evidence, CppError> {
        let t = self.target;
        let sc = self.sidecar;
        if sha256_file(&strict_contained_path(root, &sc.source_relpath)?)? != self.source_sha
            || sha256_file(&strict_contained_path(root, &sc.relpath)?)? != sc.sha256
        {
            return Err(CppError::FullVerify(
                "dispatch source or sidecar changed".into(),
            ));
        }
        let ast_sha = canonical_json_sha256(self.declaration)?;
        let fact = Fact {
            receipt_sha256:receipt.into(),
            claims:BTreeSet::from([
                format!("clang.pure_virtual.{}",t.bind.id),
                "decl-kind:pure-virtual".into(),
                format!("ast-sha256:{ast_sha}"),
            ]),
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

// The JSON AST carries the written type, which may contain typedefs.
// Index the same source with the pinned C API before accepting aliases.
const LIBCLANG: &str = "/usr/local/lib64/libclang.so.22.1.8";
const DIGEST: &str = "845410055bd559e18edf124165f60ca70c9a8d5bd33563ced2f26b4d3a9a7829";

fn fail(e: impl std::fmt::Display) -> CppError {
    CppError::FullVerify(format!("canonical member types: {e}"))
}

fn check_library() -> Result<(), CppError> {
    if sha256_file(Path::new(LIBCLANG))? != DIGEST {
        return Err(fail("pinned libclang changed"));
    }
    Ok(())
}

fn valid_binding(binding: &Value) -> bool {
    binding["libclang_sha256"] == DIGEST
        && binding["usr"].as_str().is_some_and(|s| !s.is_empty())
        && binding["spelling"].as_str().is_some_and(|s| !s.is_empty())
}

pub(crate) fn replay(evidence: &Value) -> Result<(), CppError> {
    if evidence.is_null() {
        return Ok(());
    }
    let mut used = false;
    for row in evidence["pure_virtual_declarations"]
        .as_array()
        .ok_or_else(|| fail("missing declarations"))?
    {
        let declaration = &row["declaration"];
        if let Some(context) = declaration.get("primary") {
            if context["kind"] != "ClassTemplate"
                || context["name"].as_str().is_none_or(|s| s.is_empty())
                || context["usr"].as_str().is_none_or(|s| s.is_empty())
                || declaration.get("symbol").is_some()
                || declaration.get("canonicalization").is_none()
            {
                return Err(fail("invalid primary dispatch declaration"));
            }
        } else if declaration["symbol"].as_str().is_none_or(|s| s.is_empty()) {
            return Err(fail("missing dispatch symbol"));
        }
        if let Some(binding) = declaration.get("canonicalization") {
            if !valid_binding(binding) {
                return Err(fail("missing canonical type evidence"));
            }
            used = true;
        }
    }
    for row in evidence["targets"].as_array().into_iter().flatten() {
        let Some(read) = row.get("primary_read") else {
            continue;
        };
        let result = read["result_type"]
            .as_str()
            .ok_or_else(|| fail("missing primary result type"))?;
        let reference = result.ends_with(" &");
        let canonical = result.ends_with(" *") || reference;
        let indirect = read.get("pointee_type").is_some();
        let key = if indirect {
            let field = read["field"]
                .as_str()
                .ok_or_else(|| fail("missing pointer field"))?;
            let pointee = read["pointee_type"]
                .as_str()
                .ok_or_else(|| fail("missing pointee"))?;
            let guard = format!("self.{field} != nullptr");
            if !reference
                || read["field_type"] != format!("{pointee} *")
                || row["equation"]["clause"] != format!("result == *self.{field}")
                || row["caller_precondition"]
                    .as_str()
                    .and_then(|s| s.rsplit(" && ").next())
                    != Some(guard.as_str())
            {
                return Err(fail("invalid reference through pointer"));
            }
            "DerefField"
        } else if reference {
            "RefField"
        } else {
            "Field"
        };
        if canonical != read.get("canonicalization").is_some()
            || indirect != row["member"]["Getter"]["DerefField"].is_string()
            || (reference && !indirect) != row["member"]["Getter"]["RefField"].is_string()
        {
            return Err(fail("result type and canonical evidence disagree"));
        }
        if canonical {
            if !valid_binding(&read["canonicalization"])
                || read["target_id"] != row["target_id"]
                || read["block_sha256"] != row["contract_sha256"]
                || !read["field"].is_string()
                || read["field"] != row["member"]["Getter"][key]
            {
                return Err(fail("invalid canonical field read"));
            }
            used = true;
        }
    }
    if used {
        check_library()?;
    }
    Ok(())
}

pub(crate) fn resolve(
    batch: &mut contracts_frontend_cpp::members::MemberBatch,
    root: &Path,
    probe: &Path,
    profile: &str,
    flags: &[String],
    includes: &[&str],
    deps: &BTreeMap<String, String>,
) -> Result<(), CppError> {
    use contracts_frontend_cpp::{
        libclang::LibClang, CompileCommandEntry, ProfileSpec, ScopeFilter,
    };
    if !batch.needs_canonical_types() {
        return Ok(());
    }
    check_library()?;
    let lib = LibClang::load(Some(Path::new(LIBCLANG))).map_err(fail)?;
    if lib.identity().sha256.as_deref() != Some(DIGEST) {
        return Err(fail("loaded library differs"));
    }
    let mut args: Vec<_> = flags
        .iter()
        .filter(|a| !a.starts_with("-std="))
        .cloned()
        .collect();
    for dir in includes {
        args.push("-I".into());
        args.push(
            root.join(dir)
                .to_str()
                .ok_or_else(|| fail("invalid include directory"))?
                .to_owned(),
        );
    }
    let dialect = flags
        .iter()
        .find_map(|s| s.strip_prefix("-std="))
        .ok_or_else(|| fail("missing C++ dialect"))?;
    let spec = ProfileSpec::new(profile, dialect, "", vec![]);
    let entry = CompileCommandEntry {
        directory: root.to_owned(),
        file: probe.to_owned(),
        rel_path: None,
        cleaned_args: args,
        is_header_probe: false,
        is_c_source: false,
        source_std: None,
        exclusion_reason: None,
        context_id: profile.to_owned(),
    };
    let scope =
        ScopeFilter::new(root, vec!["include".into(), "src".into()], vec![]).map_err(fail)?;
    batch
        .resolve_canonical_types(&lib, &entry, &spec, &scope, deps)
        .map_err(fail)
}

#[cfg(test)]
#[test]
fn reject_unbound_primary_pointer_before_loading_libclang() {
    let mut report = json!({"pure_virtual_declarations":[], "targets":[{
        "target_id":"t", "contract_sha256":"c", "member":{"Getter":{"Field":"ptr"}},
        "primary_read":{"target_id":"t", "block_sha256":"c","field":"ptr", "result_type":"node *"}
    }]});
    assert!(replay(&report).is_err());
    let read = &mut report["targets"][0]["primary_read"];
    read["canonicalization"] = json!({"spelling":"node *()", "usr":"u", "libclang_sha256":DIGEST});
    read["field"] = json!("wrong");
    assert!(replay(&report)
        .unwrap_err()
        .to_string()
        .contains("invalid canonical field read"));
}

#[cfg(test)]
#[test]
fn reject_reference_without_its_canonical_field_binding() {
    let mut evidence = json!({"pure_virtual_declarations":[],"targets":[{
        "target_id":"t","contract_sha256":"c","member":{"Getter":{"RefField":"field"}},
        "primary_read":{"target_id":"t","block_sha256":"c","field":"field","result_type":"node &"}
    }]});
    assert!(replay(&evidence).is_err());
    evidence["targets"][0]["primary_read"]["canonicalization"] =
        json!({"spelling":"node &()","usr":"u","libclang_sha256":DIGEST});
    evidence["targets"][0]["member"]["Getter"] = json!({"Field":"field"});
    assert!(replay(&evidence).is_err());
}

#[cfg(test)]
#[test]
fn replay_rejects_wrong_pointer_and_missing_nonnull_condition() {
    let row = json!({
        "target_id":"t","contract_sha256":"c","member":{"Getter":{"DerefField":"ptr"}},
        "primary_read":{"target_id":"t","block_sha256":"c","field":"ptr","field_type":"T *",
            "result_type":"type-parameter-0-0 &","pointee_type":"T",
            "canonicalization":{"spelling":"T &()","usr":"u","libclang_sha256":DIGEST}},
        "equation":{"clause":"result == *self.ptr"},
        "caller_precondition":"live(self) && self.ptr != nullptr"
    });
    for (path, value) in [
        ("/primary_read/pointee_type", "other"),
        ("/caller_precondition", "live(self)"),
        ("/caller_precondition", "self.other != nullptr"),
        ("/equation/clause", "result == self.ptr"),
        ("/member/Getter/DerefField", "other"),
    ] {
        let mut bad = row.clone();
        *bad.pointer_mut(path).unwrap() = json!(value);
        let err = replay(&json!({"pure_virtual_declarations":[],"targets":[bad]}))
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("invalid reference through pointer")
                || err.contains("invalid canonical field read"),
            "{err}"
        );
    }
}

#[cfg(test)]
#[test]
fn primary_dispatch_requires_a_cursor_without_a_concrete_symbol() {
    let mut declaration = json!({"primary":{"kind":"ClassTemplate","name":"iface","usr":"class"}});
    let check = |d: &Value| {
        let result = replay(&json!({"pure_virtual_declarations":[{"declaration":d}]}));
        assert!(result
            .unwrap_err()
            .to_string()
            .contains("invalid primary dispatch declaration"));
    };
    check(&declaration);
    declaration["canonicalization"] =
        json!({"usr":"method","spelling":"void ()","libclang_sha256":DIGEST});
    declaration["symbol"] = json!("concrete");
    check(&declaration);
}
