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
struct Snapshot<T = Value> {
    schema_version: u32,
    context_sha256: String,
    reports: Vec<T>,
}

fn identity<T: Serialize>(root: &Path, requests: &[T], context: &Value) -> Result<String> {
    Ok(canonical_json_sha256(&(
        root.canonicalize()?,
        sha256_file(&std::env::current_exe()?)?,
        requests,
        context,
    ))?)
}

/// Only verified results are eligible for a new snapshot.
pub fn save(path: &Path, proofs: &[Checked], context: &Value, workers: usize) -> Result<String> {
    super::recheck_all(proofs, workers)?;
    let first = proofs.first().ok_or("empty projection snapshot")?;
    let mut requests = Vec::with_capacity(proofs.len());
    let mut reports = Vec::with_capacity(proofs.len());
    for proof in proofs {
        if proof.root != first.root {
            return Err("mixed production roots".into());
        }
        requests.push(&proof.request);
        reports.push(&proof.report);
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
    workers: usize,
) -> Result<Vec<Checked>> {
    contracts_schema::reject_symlink_ancestors(path, None)?;
    let bytes = read_regular_bytes(path)?;
    if sha256_bytes(&bytes) != trusted_sha256 {
        return Err("production snapshot digest mismatch".into());
    }
    let saved: Snapshot = serde_json::from_slice(&bytes)?;
    let root = root.canonicalize()?;
    let mut expanded = Vec::new();
    for request in requests {
        let path = contracts_schema::strict_contained_path(&root, &request.spec)?;
        let count = match serde_json::from_slice::<super::Selection>(&read_regular_bytes(&path)?)? {
            super::Selection::Nullable(_)
            | super::Selection::Pointer(_)
            | super::Selection::Constant(_)
            | super::Selection::Unsigned(_)
            | super::Selection::Network(_)
            | super::Selection::Zeros(_)
            | super::Selection::Arguments(_)
            | super::Selection::Empty(_)
            | super::Selection::Reference(_)
            | super::Selection::Pair(_) => 1,
            super::Selection::Scalar { methods, .. } => methods.len(),
            super::Selection::Inline(_) => {
                return Err("inline site evidence is not a production symbol".into())
            }
        };
        if !(1..=128).contains(&count) {
            return Err("invalid projection count".into());
        }
        expanded.extend(std::iter::repeat_n(request.clone(), count));
    }
    let requests = &expanded;
    if saved.schema_version != 1
        || requests.is_empty()
        || saved.reports.len() != requests.len()
        || saved.context_sha256 != identity(&root, requests, context)?
    {
        return Err("production snapshot inputs changed".into());
    }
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
        checked.push(proof);
    }
    super::recheck_all(&checked, workers)?;
    Ok(checked)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn borrowed_snapshot_preserves_expanded_request_identity_and_report_bytes() {
        let root = tempfile::tempdir().unwrap();
        let context = json!({"plan":"group"});
        let request = Request {
            profile: "dev".into(),
            database: "commands.json".into(),
            image: "image".into(),
            spec: "rule.json".into(),
        };
        let requests = [request.clone(), request];
        let reports = vec![json!({"scalar_index":0}), json!({"scalar_index":1})];
        let borrowed = Snapshot {
            schema_version: 1,
            context_sha256: identity(root.path(), &[&requests[0], &requests[1]], &context).unwrap(),
            reports: reports.iter().collect(),
        };
        let encoded = to_pretty_canonical_json_string(&borrowed).unwrap();
        let owned = Snapshot {
            schema_version: 1,
            context_sha256: identity(root.path(), &requests, &context).unwrap(),
            reports,
        };
        assert_eq!(encoded, to_pretty_canonical_json_string(&owned).unwrap());
    }
}
