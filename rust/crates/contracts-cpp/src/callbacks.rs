use crate::project::CppProjectConfig;
use crate::CppError;
use contracts_exec::llvm_ir::{compiler_command, discover_compiler, probe_compiler_identity};
use contracts_incremental::{
    obligations::{Evidence, Fact, Kind},
    IncrementalError,
};
use contracts_schema::{canonical_json_sha256, sha256_file};
use contracts_verify::decision::probe::Probe;
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

pub(super) fn register(
    root: &Path,
    project: &CppProjectConfig,
    sidecars: &[contracts_sidecar::SidecarFile],
    profile: &str,
    entries: &mut Vec<Evidence>,
) -> Result<Value, CppError> {
    let flags = project.profile_flags(root, profile)?;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    let probe = Probe {
        root,
        include: &root.join("include"),
        profile,
        compiler: &json!(compiler),
        flags: &flags,
    };
    let result =
        contracts_verify::callback::verify(&probe, sidecars, || compiler_command(&compiler))?;
    let fail = || CppError::FullVerify("invalid callback evidence".into());
    let receipt = &result["antt_receipt"];
    if compiler.binary_sha256 != crate::CLANG_SHA256
        || receipt["tools"]["antt_sha256"] != crate::ANTT_SHA256
        || receipt["tools"]["antt_core_sha256"] != crate::ANTT_CORE_SHA256
    {
        return Err(fail());
    }
    let b = &result["binding"];
    let text = |v: &Value| v.as_str().map(String::from).ok_or_else(fail);
    for (target, iteration) in [(b, false), (&b["caller"], true)] {
        let claims = receipt["dual_kernel"]["shown_theorems"]
            .as_array()
            .ok_or_else(fail)?
            .iter()
            .map(text)
            .filter(|name| {
                name.as_ref()
                    .map_or(true, |s| s.starts_with("callback.iteration_") == iteration)
            })
            .collect::<Result<_, _>>()?;
        let fact = Fact {
            receipt_sha256: canonical_json_sha256(&result)?,
            claims,
            premises: serde_json::from_value(b["premises"].clone())?,
        };
        entries.push(Evidence {
            profile_id: profile.into(),
            target_id: text(&target["target_id"])?,
            qualified_name: text(&target["name"])?,
            source_file: text(&target["owner"]["file"])?,
            source_sha256: text(&b["source_sha256"])?,
            sidecar_sha256: text(&b["sidecar_sha256"])?,
            block_sha256: text(&target["block_sha256"])?,
            facts: BTreeMap::from([(Kind::SourceSafety, fact)]),
        });
    }
    Ok(result)
}

pub(super) fn replay(
    root: &Path,
    project: &CppProjectConfig,
    profile: &str,
    report: Option<&Value>,
) -> Result<(), IncrementalError> {
    let fail = || IncrementalError::Integrity("stale callback probe".into());
    let rules = root.join("contracts/callbacks.json");
    if rules.try_exists().map_err(|_| fail())? != report.is_some() {
        return Err(fail());
    }
    let Some(report) = report else { return Ok(()) };
    let b = &report["binding"];
    let flags = project.profile_flags(root, profile).map_err(|_| fail())?;
    let compiler = probe_compiler_identity(&discover_compiler("clang++").map_err(|_| fail())?)
        .map_err(|_| fail())?;
    let input = crate::probes::inputs(
        root,
        &compiler,
        &flags,
        b["probe"].as_str().ok_or_else(fail)?,
    )
    .map_err(|_| fail())?;
    if b["rules_sha256"] != sha256_file(&rules)?
        || b["profile"] != profile
        || b["compiler"] != json!(compiler)
        || b["flags"] != json!(flags)
        || b["probe_inputs"] != json!(input)
    {
        return Err(fail());
    }
    Ok(())
}
