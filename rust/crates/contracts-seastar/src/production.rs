use crate::SeastarError;
use contracts_schema::{read_regular_bytes, sha256_file};
use contracts_verify::projection::{Checked, Request};
use serde::Deserialize;
use serde_json::Value;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    workspace: PathBuf,
    bazel_root: PathBuf,
    requests: Vec<Request>,
}

fn fail(e: impl ToString) -> SeastarError {
    SeastarError::FullVerify(e.to_string())
}

pub(crate) fn verify(
    root: &Path,
    plan: Option<&Path>,
    profiles: &BTreeMap<String, Value>,
) -> Result<Vec<Checked>, SeastarError> {
    let Some(path) = plan else { return Ok(vec![]) };
    let raw = read_regular_bytes(path)?;
    let plan: Plan = serde_json::from_slice(&raw)?;
    if plan.requests.is_empty()
        || !plan.workspace.is_absolute()
        || !plan.bazel_root.is_absolute()
        || plan.workspace.starts_with(&plan.bazel_root)
        || plan.bazel_root.starts_with(&plan.workspace)
    {
        return Err(fail(
            "expected projection requests and separate absolute build directories",
        ));
    }
    let mut checked = Vec::new();
    for r in plan.requests {
        let config = profiles
            .get(&r.profile)
            .ok_or_else(|| fail("unknown production profile"))?;
        if let Some(expected) = config.get("compile_commands_sha256") {
            if *expected != sha256_file(&r.database)? {
                return Err(fail("different production compilation database"));
            }
        }
        let proof = Checked::build(root, r, &plan.workspace, &plan.bazel_root).map_err(fail)?;
        let report = proof.report();
        if report["source"]["binding"]["compiler"]["binary_sha256"] != crate::CLANG_SHA256 {
            return Err(fail("unreviewed production compiler"));
        }
        for receipt in [&report["source"]["antt_receipt"], &report["bridge"]] {
            if receipt["tools"]["antt_sha256"] != crate::ANTT_SHA256
                || receipt["tools"]["antt_core_sha256"] != crate::ANTT_CORE_SHA256
            {
                return Err(fail("unreviewed projection proof tools"));
            }
        }
        checked.push(proof);
    }
    if raw != read_regular_bytes(path)? {
        return Err(fail("production plan changed"));
    }
    Ok(checked)
}
