use crate::SeastarError;
use contracts_schema::{read_regular_bytes, sha256_file};
use contracts_verify::projection::{snapshot, Checked, Request};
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
    opts: &crate::verify::SeastarVerifyOptions,
    context: &Value,
    profiles: &BTreeMap<String, Value>,
) -> Result<(Vec<Checked>, Option<String>), SeastarError> {
    let Some(path) = &opts.projection_plan else {
        if opts.reuse_projections_sha256.is_some() {
            return Err(fail("missing production plan"));
        }
        return Ok((vec![], None));
    };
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
    let snapshot_path = opts.work_dir.join("production-evidence.json");
    let context = serde_json::json!({"inputs":context,"plan":contracts_schema::sha256_bytes(&raw)});
    let restored = opts
        .reuse_projections_sha256
        .as_ref()
        .map(|pin| {
            snapshot::restore(
                root,
                &plan.requests,
                &context,
                &snapshot_path,
                pin,
                opts.max_workers,
            )
            .map_err(fail)
        })
        .transpose()?;
    for r in &plan.requests {
        let config = profiles
            .get(&r.profile)
            .ok_or_else(|| fail("unknown production profile"))?;
        if let Some(expected) = config.get("compile_commands_sha256") {
            if *expected != sha256_file(&r.database)? {
                return Err(fail("different production compilation database"));
            }
        }
    }
    let checked = match restored {
        Some(checked) => checked,
        None => Checked::build(
            root,
            &plan.requests,
            &plan.workspace,
            &plan.bazel_root,
            opts.max_workers,
        )
        .map_err(fail)?,
    };
    for proof in &checked {
        let report = proof.report();
        // Preflight precedes concurrent compilation. Also compare the
        // database each compiler check actually consumed with its profile.
        let binding = &report["source"]["binding"];
        let profile = binding["profile"]
            .as_str()
            .and_then(|name| profiles.get(name))
            .ok_or_else(|| fail("unknown checked production profile"))?;
        if profile
            .get("compile_commands_sha256")
            .is_some_and(|digest| *digest != binding["database_sha256"])
        {
            return Err(fail("checked production compilation database changed"));
        }
        if binding["compiler"]["binary_sha256"] != crate::CLANG_SHA256 {
            return Err(fail("unreviewed production compiler"));
        }
        for receipt in [&report["source"]["antt_receipt"], &report["bridge"]] {
            if receipt["tools"]["antt_sha256"] != crate::ANTT_SHA256
                || receipt["tools"]["antt_core_sha256"] != crate::ANTT_CORE_SHA256
            {
                return Err(fail("unreviewed projection proof tools"));
            }
        }
    }
    if raw != read_regular_bytes(path)? {
        return Err(fail("production plan changed"));
    }
    let pin = match &opts.reuse_projections_sha256 {
        Some(pin) => pin.clone(),
        None => {
            snapshot::save(&snapshot_path, &checked, &context, opts.max_workers).map_err(fail)?
        }
    };
    Ok((checked, Some(pin)))
}
