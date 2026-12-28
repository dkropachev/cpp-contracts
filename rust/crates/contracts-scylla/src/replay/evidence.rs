//! Read the caller-selected replay directory. No proof generation, command
//! invocation or appeal to a cached CI verdict is involved.

use super::{
    certificate, graph, hash, object, progress_digest, receipts, string, validate_request, Result,
    Value, STAGES,
};
use crate::canonical_digest;
use serde_json::{json, Map};
use sha2::{Digest, Sha256};
use std::{fs, io, path::Path};

fn read(root: &Path, name: &str) -> Result<Value> {
    let bytes = fs::read(root.join(name)).map_err(|e| format!("{name}: {e}"))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{name}: {e}"))
}

fn files(root: &Path, dir: &Path, output: &mut Map<String, Value>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        let path = entry.path();
        if kind.is_symlink() || !(kind.is_file() || kind.is_dir()) {
            return Err(io::Error::other(
                "unexpected link or special file in evidence",
            ));
        }
        if kind.is_dir() {
            files(root, &path, output)?;
            continue;
        }
        let relative = path.strip_prefix(root).map_err(io::Error::other)?;
        if relative == Path::new("replay.json") || relative.iter().any(|p| p == "proof-cache") {
            continue;
        }
        let mut hasher = Sha256::new();
        io::copy(&mut fs::File::open(&path)?, &mut hasher)?;
        let name = relative
            .to_str()
            .ok_or_else(|| io::Error::other("invalid replay path"))?;
        output.insert(
            name.to_owned(),
            Value::String(hex::encode(hasher.finalize())),
        );
    }
    Ok(())
}

fn native_frontend_digest(manifest: &Value) -> Result<Value> {
    let frontend = &manifest["frontend"];
    if hash(&frontend["fingerprint"]) {
        return Ok(frontend["fingerprint"].clone());
    }
    if hash(&frontend["implementation_fingerprint"]) {
        return Ok(frontend["implementation_fingerprint"].clone());
    }
    Err("missing native Rust frontend digest".into())
}

fn bind_compiler(manifest: &Value, binding: &Value, sources: &Value) -> Result<()> {
    const FIELDS: [&str; 10] = [
        "crate_name",
        "target_triple",
        "pointer_width",
        "opt_level",
        "overflow_checks",
        "debug_assertions",
        "features",
        "mir_stage",
        "panic",
        "cfg",
    ];
    if manifest["source_revision"] != string(&binding["driver"])?
        || manifest["source_dirty"] != false
        || manifest["cargo_inputs"]["Cargo.lock"] != string(&binding["lock"])?
        || manifest["incremental"] != true
        || manifest["profile"]["id"] != "dev"
        || !hash(&manifest["frontend"]["files"]["driver/binary"])
        || native_frontend_digest(manifest).is_err()
        || string(&manifest["compiler"]).is_err()
    {
        return Err("stale request compiler manifest".into());
    }
    let mut builds = Vec::new();
    for invocation in object(&manifest["profile"]["invocations"])?.values() {
        let inputs = object(&invocation["inputs"])?
            .iter()
            .filter_map(|(key, value)| {
                key.strip_prefix("<workspace>/")
                    .map(|path| (path.to_owned(), value.clone()))
            })
            .collect::<Map<_, _>>();
        if inputs.is_empty()
            || invocation["opt_level"] != "No"
            || invocation["overflow_checks"] != true
            || invocation["debug_assertions"] != true
            || invocation["target_triple"] != "x86_64-unknown-linux-gnu"
            || invocation["pointer_width"] != 64
            || invocation["panic"] != "unwind"
            || !invocation["rustc_args"].as_array().is_some_and(|args| {
                args.iter()
                    .any(|s| s.as_str().is_some_and(|a| a.starts_with("incremental=")))
            })
        {
            return Err("unexpected dev compiler invocation".into());
        }
        builds.push((invocation, canonical_digest(&Value::Object(inputs))?));
    }
    for source in object(sources)?.values() {
        let cfg = &source["profile"];
        if source["compiler"]["rustc"] != manifest["compiler"]
            || source["compiler"]["driver_sha256"] != manifest["frontend"]["files"]["driver/binary"]
            || source["source_revision"] != binding["driver"]
            || source["source_dirty"] != false
            || cfg["profile_name"] != "dev"
            || !builds.iter().any(|(inv, digest)| {
                cfg["workspace_sources"] == *digest
                    && FIELDS
                        .iter()
                        .all(|&k| inv.get(k).is_some() && cfg[k] == inv[k])
            })
        {
            return Err("progress source outside the selected build".into());
        }
    }
    Ok(())
}

pub(super) fn check_stage(root: &Path, stage: &str, binding: &Value) -> Result<(Value, Value)> {
    if root.is_symlink() {
        return Err("unexpected link in replay evidence".into());
    }
    let mut hashes = Map::new();
    files(root, root, &mut hashes).map_err(|e| e.to_string())?;
    let mut replay = read(root, "replay.json")?;
    if replay["files"] != Value::Object(hashes) {
        return Err("missing or altered replay files".into());
    }
    if replay["kind"] != "rust-workspace-replay"
        || replay["schema_version"] != 1
        || replay["cache"] != stage
        || replay["passed"] != true
        || replay["status"] != "conditional"
        || replay["outcomes"]
            != json!({"dev":"checked","release":"checked","progress/send_request":"conditional"})
        || replay["whole_driver"] != "unproved"
        || replay["executable_preservation"] != "not-claimed"
        || (stage == "empty" && replay.get("equivalent") != Some(&Value::Null))
        || (stage == "primed"
            && (replay["equivalent"] != true
                || replay["changes"] != json!({"affected":[],"changed":[]})))
    {
        return Err(format!("inconsistent {stage} replay verdict"));
    }
    let evidence = replay
        .get_mut("evidence")
        .ok_or("missing replay evidence")?
        .take();
    let nodes = &evidence["nodes"];
    let inputs = read(root, "inputs.json")?;
    for (key, value) in object(&inputs)? {
        if nodes[key] != json!({"depends":[],"digest":canonical_digest(value)?}) {
            return Err(format!("different replay input {key}"));
        }
    }
    let selection = &inputs["selection"];
    if selection["packages"] != json!(["scylla", "scylla-cql", "scylla-cql-core", "scylla-macros"])
        || selection["features"] != json!([])
        || selection["no_default_features"] != false
        || selection["refute"] != false
        || !hash(&inputs["toolchain_lock"])
    {
        return Err("different default request selection".into());
    }
    let spec = read(root, "progress/send_request/spec.json")?;
    let adapters = inputs["adapters"]["send_request"]
        .as_array()
        .filter(|a| !a.is_empty())
        .ok_or("missing request adapters")?;
    // The nested verifier contributes three modules before the caller's
    // adapter and its helpers. Do not accept a truncated list of helpers.
    let tools = object(&spec["tools"])?;
    if object(&inputs["adapters"])?.len() != 1
        || tools.keys().filter(|k| k.starts_with("adapter")).count() != adapters.len() + 3
        || (0..3).any(|i| !hash(&spec["tools"][format!("adapter{i}")]))
    {
        return Err("incomplete request adapter list".into());
    }
    for (i, adapter) in adapters.iter().enumerate() {
        if !hash(adapter) || spec["tools"][format!("adapter{}", i + 3)] != *adapter {
            return Err("changed request adapter".into());
        }
    }
    let manifest = read(root, "profiles/dev/manifest.json")?;
    bind_compiler(&manifest, binding, &spec["sources"])?;
    let coverage = &evidence["coverage"]["dev"];
    if coverage["manifest"] != canonical_digest(&manifest)?
        || nodes["dev/coverage"]["digest"] != canonical_digest(coverage)?
    {
        return Err("changed request compiler inventory".into());
    }
    let frontend_digest = native_frontend_digest(&manifest)?;
    drop(manifest);
    let mut report = read(root, "progress/send_request/report.json")?;
    let proof = report
        .as_object_mut()
        .and_then(|r| r.remove("transfer"))
        .ok_or("missing request transfer")?;
    let mut row = evidence["progress"]["send_request"].clone();
    if spec["premises"] != report["premises"] || report["premises"] != row["premises"] {
        return Err("different request progress premises".into());
    }
    if spec["sources"]["caller"]["def_path"]
        != "network::connection::Connection::send_request::{closure#0}"
        || report["diagnostics"]["omitted"] != row["omitted"]
        || report["status"] != "conditional"
        || report["passed"] != true
        || report["temporal_validity"] != "checked"
        || report["source_correspondence"] != "adapter-replayed"
        || spec != read(root, "progress/send_request/transfer/spec.json")?
        || proof != read(root, "progress/send_request/transfer/report.json")?
    {
        return Err("different request caller or progress diagnostics".into());
    }
    let certificate = certificate::check(
        root,
        &spec,
        &proof,
        &inputs["toolchain_lock"],
        &frontend_digest,
    )?;
    // Replay nodes hash their payload, including an already hashed certificate.
    let certificate = canonical_digest(&Value::String(certificate))?;
    if nodes["progress/send_request/obligations"]
        != json!({"digest":canonical_digest(&spec)?,
            "depends":["adapters","dev/coverage","environment","libraries","verifier"]})
        || nodes["progress/send_request/certificate"]
            != json!({"digest":certificate,
            "depends":["progress/send_request/obligations","toolchain_lock"]})
        || nodes["progress/send_request"]
            != json!({"digest":canonical_digest(&report)?,
            "depends":["progress/send_request/certificate"]})
    {
        return Err("different request proof dependencies".into());
    }
    object(&row)?;
    row["sources"] = json!(object(&spec["sources"])?.len());
    row["justice"] = json!(object(&spec["concrete"]["fairness"])?.len());
    row["certificate"] = Value::String(certificate);
    row["receipts"] = receipts();
    super::selection::validate_omissions("send_request", &row["omitted"], &super::JUSTICE)?;
    graph::check(&spec, &report["diagnostics"])?;
    Ok((row, evidence))
}

/// Rebuild the send_request summary from the two retained proof packages
/// under build/check. The binding supplies the driver revision and Cargo.lock hash.
pub fn request_summary(root: &Path, binding: &Value) -> Result<Value> {
    let [(mut cold, first), (warm, second)] = [
        check_stage(&root.join(STAGES[0]), STAGES[0], binding)?,
        check_stage(&root.join(STAGES[1]), STAGES[1], binding)?,
    ];
    if first != second || cold != warm {
        return Err("cold and primed default inventories, claims or premises differ".into());
    }
    cold["digests"] = json!({"empty":progress_digest(&cold)?, "primed":progress_digest(&warm)?});
    validate_request(&cold)?;
    Ok(cold)
}
