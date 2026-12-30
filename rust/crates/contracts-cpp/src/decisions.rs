use crate::project::CppProjectConfig;
use crate::CppError;
use contracts_exec::llvm_ir::{compiler_command, discover_compiler, probe_compiler_identity};
use contracts_verify::decision::probe::Probe;
use serde_json::{json, Value};
use std::path::Path;

pub(crate) fn verify(root: &Path, profile: &str) -> Result<Value, CppError> {
    let fail = |reason: &str| CppError::FullVerify(reason.to_string());
    let root = root.canonicalize().map_err(|e| fail(&e.to_string()))?;
    let project = CppProjectConfig::load(&root)?;
    let flags = project.profile_flags(&root, profile)?;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("unexpected compiler"));
    }
    let probe = Probe {
        root: &root,
        include: &root.join("include"),
        compiler: &json!(compiler),
        flags: &flags,
        profile,
    };
    let result = probe.verify_file(|| compiler_command(&compiler), None)?;
    for report in result["checks"]
        .as_object()
        .ok_or_else(|| fail("missing checks"))?
        .values()
    {
        if report["status"] == "conditional"
            && (report["antt_receipt"]["tools"]["antt_sha256"] != crate::ANTT_SHA256
                || report["antt_receipt"]["tools"]["antt_core_sha256"] != crate::ANTT_CORE_SHA256)
        {
            return Err(fail("decision kernels changed"));
        }
    }
    Ok(result)
}

pub(crate) fn register(
    root: &Path,
    profile: &str,
    entries: &mut Vec<contracts_incremental::obligations::Evidence>,
) -> Result<Value, CppError> {
    use contracts_incremental::obligations::{Evidence, Fact, Kind};
    use std::collections::BTreeMap;
    let result = verify(root, profile)?;
    let fail = || CppError::FullVerify("invalid decision evidence".into());
    for (id, report) in result["checks"].as_object().ok_or_else(fail)? {
        if report["status"] != "conditional" {
            return Err(CppError::FullVerify(format!(
                "decision violated for {id} in {profile}: {}",
                report["check"]["counterexamples"]
            )));
        }
        let binding = &report["binding"];
        let text = |v: &Value| v.as_str().map(String::from).ok_or_else(fail);
        let fact = Fact {
            receipt_sha256: contracts_schema::canonical_json_sha256(report)?,
            claims: serde_json::from_value(
                report["antt_receipt"]["dual_kernel"]["shown_theorems"].clone(),
            )?,
            premises: serde_json::from_value(binding["premises"].clone())?,
        };
        entries.push(Evidence {
            profile_id: profile.into(),
            target_id: id.clone(),
            qualified_name: text(&binding["name"])?,
            source_file: text(&binding["owner"]["file"])?,
            source_sha256: text(&binding["source_sha256"])?,
            sidecar_sha256: text(&binding["sidecar_sha256"])?,
            block_sha256: text(&binding["block_sha256"])?,
            facts: BTreeMap::from([
                (Kind::FiniteDecision, fact.clone()),
                (Kind::SourceContract, fact),
            ]),
        });
    }
    Ok(result)
}
