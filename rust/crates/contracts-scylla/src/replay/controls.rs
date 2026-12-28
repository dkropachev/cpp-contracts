//! Exercise the real primed proof package in disposable storage. Every
//! mutation must fail at its intended check, never just at a missing file.

use super::{evidence::check_stage, request_summary, Result, Value};
use crate::{canonical_digest, io};
use std::{fs, path::Path};

fn copy_stage(from: &Path, to: &Path) -> std::io::Result<()> {
    fs::create_dir(to)?;
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        let dest = to.join(entry.file_name());
        let kind = entry.file_type()?;
        if kind.is_file() {
            fs::copy(entry.path(), dest)?;
        } else if kind.is_dir() {
            if entry.file_name() != "proof-cache" {
                copy_stage(&entry.path(), &dest)?;
            }
        } else {
            return Err(std::io::Error::other(
                "unexpected link or special file in evidence",
            ));
        }
    }
    Ok(())
}

/// Check both original packages, then exercise the verifier on a private copy.
pub fn controls(root: &Path, binding: &Value) -> Result<()> {
    request_summary(root, binding)?;
    let scratch = tempfile::tempdir().map_err(|e| e.to_string())?;
    let primed = scratch.path().join("primed");
    copy_stage(&root.join("primed"), &primed).map_err(|e| e.to_string())?;
    let reject = |expected: &str| match check_stage(&primed, "primed", binding) {
        Err(reason) if reason == expected => Ok(()),
        Err(reason) => Err(format!("expected '{expected}', got '{reason}'")),
        Ok(_) => Err(format!("accepted '{expected}'")),
    };

    for kernel in ["new", "proved"] {
        let log = primed.join(format!("progress/send_request/transfer/{kernel}.log"));
        let saved = scratch.path().join("saved.log");
        fs::rename(&log, &saved).map_err(|e| e.to_string())?;
        reject("missing or altered replay files")?;
        fs::rename(&saved, &log).map_err(|e| e.to_string())?;
    }
    let index = primed.join("replay.json");
    let original = io::read(&index)?;
    let mut changed = original.clone();
    changed["evidence"]["progress"]["send_request"]["premises"]["poll3/response/network"]
        ["statement"] = Value::String("a reply may arrive".into());
    io::save(&index, &changed)?;
    reject("different request progress premises")?;

    // Update both the file index and adapter node. Truncation must still be
    // detected by comparing against the adapter list in the transfer plan.
    let inputs = primed.join("inputs.json");
    let saved = fs::read(&inputs).map_err(|e| e.to_string())?;
    let mut shortened = io::read(&inputs)?;
    shortened["adapters"]["send_request"]
        .as_array_mut()
        .and_then(Vec::pop)
        .ok_or("missing request adapters")?;
    io::save(&inputs, &shortened)?;
    let mut changed = original.clone();
    changed["files"]["inputs.json"] = Value::String(io::sha256(&inputs)?);
    changed["evidence"]["nodes"]["adapters"]["digest"] =
        Value::String(canonical_digest(&shortened["adapters"])?);
    io::save(&index, &changed)?;
    reject("incomplete request adapter list")?;
    io::write(&inputs, &saved)?;

    let name = "progress/send_request/spec.json";
    let path = primed.join(name);
    let mut spec = io::read(&path)?;
    spec["sources"]["caller"]["profile"]["workspace_sources"] = Value::String("0".repeat(64));
    io::save(&path, &spec)?;
    let mut changed = original;
    changed["files"][name] = Value::String(io::sha256(&path)?);
    io::save(&index, &changed)?;
    reject("progress source outside the selected build")
}
