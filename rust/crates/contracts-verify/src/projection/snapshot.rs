//! The caller must retain the digest outside the cache. Check it before
//! using a path, compiler argument or report from the saved run.
use super::{Checked, Request, Result};
use contracts_schema::{
    atomic_write_text, canonical_json_sha256, read_regular_bytes, sha256_bytes, sha256_file,
    to_pretty_canonical_json_string,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::path::{Path, PathBuf};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Snapshot {
    schema_version: u32,
    context_sha256: String,
    reports: Vec<Value>,
}

fn identity(root: &Path, requests: &[Request], context: &Value) -> Result<String> {
    Ok(canonical_json_sha256(&(
        root.canonicalize()?,
        sha256_file(&std::env::current_exe()?)?,
        requests,
        context,
    ))?)
}

/// Only verified results are eligible for a new snapshot.
pub fn save(path: &Path, proofs: &[Checked], context: &Value) -> Result<String> {
    let first = proofs.first().ok_or("empty projection snapshot")?;
    let mut requests = vec![];
    let mut reports = vec![];
    for proof in proofs {
        if proof.root != first.root {
            return Err("mixed production roots".into());
        }
        proof.recheck()?;
        requests.push(proof.request.clone());
        reports.push(proof.report.clone());
    }
    let encoded = to_pretty_canonical_json_string(&Snapshot {
        schema_version: 1,
        context_sha256: identity(&first.root, &requests, context)?,
        reports,
    })?;
    contracts_schema::reject_symlink_ancestors(path, None)?;
    atomic_write_text(path, &encoded)?;
    Ok(sha256_bytes(encoded.as_bytes()))
}

/// Trust the named previous run under its original assumptions. An arbitrary
/// snapshot or a digest read back from the same cache is insufficient.
pub fn restore(
    root: &Path,
    requests: &[Request],
    context: &Value,
    path: &Path,
    trusted_sha256: &str,
) -> Result<Vec<Checked>> {
    contracts_schema::reject_symlink_ancestors(path, None)?;
    let bytes = read_regular_bytes(path)?;
    if sha256_bytes(&bytes) != trusted_sha256 {
        return Err("production snapshot digest mismatch".into());
    }
    let saved: Snapshot = serde_json::from_slice(&bytes)?;
    if saved.schema_version != 1
        || requests.is_empty()
        || saved.reports.len() != requests.len()
        || saved.context_sha256 != identity(root, requests, context)?
    {
        return Err("production snapshot inputs changed".into());
    }
    let root = root.canonicalize()?;
    let mut checked = vec![];
    for (request, report) in requests.iter().zip(saved.reports) {
        let project: PathBuf = serde_json::from_value(report["retained_project"].clone())?;
        contracts_schema::reject_symlink_ancestors(&project, None)?;
        let proof = Checked {
            root: root.clone(),
            request: request.clone(),
            project,
            report,
        };
        proof.recheck()?;
        checked.push(proof);
    }
    Ok(checked)
}
