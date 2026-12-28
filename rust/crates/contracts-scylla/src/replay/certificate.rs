//! Replay only the retained receipts. Recorded commands and paths are data
//! and are never executed or used to locate files outside the selected root.

use super::{object, string, Result, Value};
use crate::{canonical_digest, io};
use serde_json::{json, Map};
use std::{fs, path::Path};

const FOLDER: &str = "progress/send_request/transfer";

pub(super) fn check(
    root: &Path,
    spec: &Value,
    proof: &Value,
    lock: &Value,
    refinement: &Value,
) -> Result<String> {
    let binding = &proof["binding"];
    let fingerprint = canonical_digest(binding)?;
    let theorem = format!("transfer.checked_{fingerprint}");
    let premises = &spec["claims"]["outer"]["allowed_premises"];
    if proof["kind"] != "rust-async-transfer"
        || proof["passed"] != true
        || proof["status"] != "checked"
        || proof["guarantee_level"] != "relation-only"
        || proof["source_correspondence"] != "unproved"
        || proof["claims"]
            != json!({"outer":{"kind":"progress","theorem":"transfer.conclusion0",
                                            "premises":premises}})
        || binding["sources"] != canonical_digest(&spec["sources"])?
        || binding["plan"] != canonical_digest(&json!({"verifier":refinement,"spec":spec}))?
        || binding["adapter"] != spec["tools"]["adapter2"]
        || binding["lock"] != *lock
        || proof["fingerprint"] != fingerprint
        || proof["theorem"] != theorem
        || ["src/Lib.antt", "src/Temporal.antt", "src/Transfer.antt"]
            .iter()
            .any(|name| !super::hash(&proof["generated"][name]))
    {
        return Err("incomplete request transfer certificate".into());
    }
    digest(&root.join(FOLDER), proof, "transfer")
}

fn snapshot(folder: &Path) -> Result<Value> {
    let src = folder.join("src");
    if folder.is_symlink() || src.is_symlink() {
        return Err("unexpected link in generated project".into());
    }
    let mut generated = Map::new();
    let mut add = |name: String| -> Result<()> {
        let path = folder.join(&name);
        if !path.is_file() || path.is_symlink() {
            return Err(format!("missing generated file {name}"));
        }
        generated.insert(name, Value::String(io::sha256(&path)?));
        Ok(())
    };
    add("antt-project.json".into())?;
    add("spec.json".into())?;
    for file in fs::read_dir(src).map_err(|e| e.to_string())? {
        let name = file
            .map_err(|e| e.to_string())?
            .file_name()
            .into_string()
            .map_err(|_| "invalid generated filename")?;
        add(format!("src/{name}"))?;
    }
    Ok(Value::Object(generated))
}

/// The certificate covers the generated project and normalized commands.
/// Verify each log against its receipt before removing location-specific data.
pub(super) fn digest(folder: &Path, proof: &Value, project: &str) -> Result<String> {
    if object(&proof["kernels"])?.len() != 2 || proof["generated"] != snapshot(folder)? {
        return Err("incomplete certificate".into());
    }
    let cwd = string(&proof["elaboration"]["cwd"])?;
    let recorded = Path::new(cwd);
    if !recorded.is_absolute() || recorded.file_name() != folder.file_name() {
        return Err("unexpected certificate location".into());
    }
    let theorem = string(&proof["theorem"])?;
    let mut commands = Map::new();
    for name in ["antt", "new", "proved"] {
        let receipt = if name == "antt" {
            &proof["elaboration"]
        } else {
            &proof["kernels"][name]
        };
        let log = folder.join(format!("{name}.log"));
        if receipt["status"] != "checked"
            || receipt["exit_code"] != 0
            || receipt["cwd"] != cwd
            || receipt["log"] != format!("{cwd}/{name}.log")
            || !log.is_file()
            || log.is_symlink()
            || receipt["log_sha256"] != io::sha256(&log)?
        {
            return Err(format!("missing or stale {name} receipt"));
        }
        if name != "antt" {
            let expected = format!("{theorem}_{name}");
            let text = fs::read_to_string(&log).map_err(|e| e.to_string())?;
            let mut lines = text.lines();
            if receipt["theorem"] != expected {
                return Err(format!("wrong {name} kernel theorem"));
            }
            if lines.next() != Some(format!("kernel: {name}").as_str())
                || lines.next_back() != Some("passed")
                || !lines
                    .next_back()
                    .is_some_and(|s| s.ends_with("axioms: none"))
                || lines.next_back()
                    != Some(format!(r#""{expected}" : "{project}.Certificate""#).as_str())
            {
                return Err(format!("missing or substituted {name} receipt"));
            }
        }
        let args = receipt["command"]
            .as_array()
            .filter(|args| !args.is_empty())
            .ok_or("missing proof command")?;
        let normalized = args
            .iter()
            .map(|arg| Ok(Value::String(string(arg)?.replace(cwd, "<proof>"))))
            .collect::<Result<Vec<_>>>()?;
        commands.insert(name.to_owned(), Value::Array(normalized));
    }
    let mut stable = object(proof)?.clone();
    stable.remove("kernels");
    stable.remove("elaboration");
    stable.insert("commands".to_owned(), Value::Object(commands));
    canonical_digest(&Value::Object(stable))
}
