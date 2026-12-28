//! Reconstruct the worker selection from the retained projects and compiler
//! results. The standalone gate checks the resulting receipt separately.

use crate::{io::read, Result};
use serde_json::{json, Map, Value};
use std::path::Path;

mod lasso;
mod progress;
mod project;
mod scalars;

pub use project::project;

fn object(value: &Value) -> Result<&Map<String, Value>> {
    value
        .as_object()
        .ok_or_else(|| "expected evidence object".into())
}

fn array(value: &Value) -> Result<&[Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "expected evidence array".into())
}

fn string(value: &Value) -> Result<&str> {
    value
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| "expected evidence string".into())
}

/// Reconstruct the source and full proof fields. The caller supplies the
/// independently checked inventory, feature and event evidence.
pub fn reconstruct(
    root: &Path,
    revision: &str,
    verifier: &str,
    full: bool,
    proof_inputs: &Value,
) -> Result<Value> {
    let summary = read(&root.join("summary.json"))?;
    let scope = if full { "full" } else { "source-contracts" };
    if revision.is_empty()
        || verifier.is_empty()
        || summary["passed"] != true
        || summary["source_revision"] != revision
        || summary["verifier_revision"] != verifier
        || summary["coverage"]["source_dirty"] != false
        || summary["scope"] != scope
    {
        return Err("stale selected source run".into());
    }
    let mut result = object(proof_inputs)?.clone();
    let setup = read(&root.join("setup/summary.json"))?;
    if setup["revision"] != revision
        || setup["configurations"]
            != json!([
                "default",
                "openssl-010",
                "rustls-023",
                "openssl-010,rustls-023"
            ])
    {
        return Err("missing TLS build".into());
    }
    let (claims, controls) = progress::progress(root, &summary, full)?;
    result.insert("progress".into(), claims);
    result.insert("progress_controls".into(), controls);
    result.insert("projects".into(), project::projects(root, full)?);
    result.insert("scalar".into(), scalars::scalars(root, &summary, full)?);
    result.insert("setup".into(), setup);
    result.insert("async_clean_replay".into(), Value::Bool(full));
    result.insert("executable_preservation".into(), json!("unsupported"));
    Ok(Value::Object(result))
}
