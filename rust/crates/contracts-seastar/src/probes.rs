//! Bind isolated Clang probes to their live preprocessor inputs.
use crate::SeastarError;
use contracts_exec::llvm_ir::{
    compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
};
use contracts_frontend_cpp::probe::{snapshot, ProbeInputs};
use serde_json::Value;
use std::path::Path;

// Generated HTTP parser headers are absent in a source-only checkout.
// Include the implementation fragment through its owning public header.
// Other headers can depend on the surrounding batch for declarations.
pub(crate) fn batch_header(header: &str) -> Option<&str> {
    match header {
        "seastar/core/prometheus.hh"
        | "seastar/http/httpd.hh"
        | "seastar/http/internal/content_source.hh"
        | "seastar/websocket/server.hh" => None,
        "seastar/core/iostream-impl.hh" => Some("seastar/core/iostream.hh"),
        _ => Some(header),
    }
}

pub(crate) fn inputs(
    root: &Path,
    compiler: &CompilerIdentity,
    flags: &[String],
    source: &str,
) -> Result<ProbeInputs, SeastarError> {
    Ok(snapshot(
        root,
        compiler_command(compiler)
            .args(flags)
            .arg("-I")
            .arg(root.join("include")),
        source,
    )?)
}

pub(crate) fn replay(
    root: &Path,
    profile: &str,
    gate: &Value,
    member: &Value,
    deleted: &Value,
    deleted_batch: &Value,
    decisions: Option<&Value>,
) -> Result<(), SeastarError> {
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    let flags = crate::gate::flags(profile)?;
    let fail = || {
        SeastarError::FullVerify(format!(
            "compiler or preprocessor inputs changed in {profile}, repeat extraction"
        ))
    };
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail());
    }
    for (report, key, saved) in [
        (
            &gate["evidence"]["deleted_copy"],
            "probe",
            &gate["evidence"]["probe_inputs"],
        ),
        (
            &member["evidence"],
            "probe",
            &member["evidence"]["probe_inputs"],
        ),
        (deleted, "positive_probe", &deleted["positive_inputs"]),
        (deleted, "negative_probe", &deleted["negative_inputs"]),
        (
            &deleted_batch["evidence"],
            "probe",
            &deleted_batch["evidence"]["probe_inputs"],
        ),
    ] {
        let source = report[key].as_str().ok_or_else(fail)?;
        let fresh = inputs(root, &compiler, &flags, source)?;
        if serde_json::to_value(fresh)? != *saved {
            return Err(fail());
        }
    }
    let spec = root.join("contracts/decisions.json");
    if spec.try_exists().map_err(|_| fail())? != decisions.is_some() {
        return Err(fail());
    }
    if let Some(report) = decisions {
        if report["rules_sha256"] != contracts_schema::sha256_file(&spec)? {
            return Err(fail());
        }
        for result in report["checks"].as_object().ok_or_else(fail)?.values() {
            let binding = &result["binding"];
            let source = binding["probe"].as_str().ok_or_else(fail)?;
            if serde_json::to_value(inputs(root, &compiler, &flags, source)?)?
                != binding["probe_inputs"]
            {
                return Err(fail());
            }
        }
    }
    Ok(())
}
