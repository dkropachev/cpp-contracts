//! Bind isolated Clang probes to their live preprocessor inputs.
use crate::SeastarError;
use contracts_exec::llvm_ir::{
    compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
};
use contracts_frontend_cpp::probe::{snapshot, ProbeInputs};
use serde_json::Value;
use std::path::Path;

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
    ] {
        let source = report[key].as_str().ok_or_else(fail)?;
        let fresh = inputs(root, &compiler, &flags, source)?;
        if serde_json::to_value(fresh)? != *saved {
            return Err(fail());
        }
    }
    Ok(())
}
