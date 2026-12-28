//! Run the native rustc driver once per production package. A successful
//! extraction alone gives no credit for either scalar translation or a proof.

use super::{array, backlog, counts, read, string, Definition, PACKAGES};
use crate::{canonical_digest, Result};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::Command;

const NIGHTLY: &str = "nightly-2026-08-20";

fn output(command: &mut Command) -> Result<String> {
    let result = command.output().map_err(|e| format!("{command:?}: {e}"))?;
    if !result.status.success() {
        return Err(format!(
            "{command:?}: {}",
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    Ok(String::from_utf8(result.stdout)
        .map_err(|e| e.to_string())?
        .trim()
        .into())
}

fn source_state(driver: &Path) -> Result<Value> {
    let revision = output(
        Command::new("git")
            .current_dir(driver)
            .args(["rev-parse", "HEAD"]),
    )?;
    let changes = output(
        Command::new("git")
            .current_dir(driver)
            .args(["status", "--porcelain"]),
    )?;
    Ok(json!({"source_revision":revision, "source_dirty":!changes.is_empty()}))
}

fn save(path: &Path, value: &Value) -> Result<()> {
    let mut file = fs::File::create_new(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::to_writer_pretty(&mut file, value).map_err(|e| e.to_string())?;
    writeln!(file).map_err(|e| e.to_string())
}

fn annotation(function: &Value) -> Result<Option<String>> {
    let mut docs = array(function, "contract_docs")?
        .iter()
        .filter_map(Value::as_str)
        .filter(|s| s.starts_with("cpp-contracts:"));
    let Some(doc) = docs.next() else {
        return Ok(None);
    };
    if docs.next().is_some() {
        return Err("duplicate contract annotations".into());
    }
    let encoded = doc
        .strip_prefix("cpp-contracts:v1:")
        .ok_or("unknown annotation version")?;
    let bytes = STANDARD
        .decode(encoded)
        .map_err(|e| format!("invalid annotation: {e}"))?;
    let data: Value =
        serde_json::from_slice(&bytes).map_err(|e| format!("invalid annotation: {e}"))?;
    let requires = array(&data, "requires")?;
    let ensures = array(&data, "ensures")?;
    if data["schema_version"] != 1
        || requires.is_empty() && ensures.is_empty()
        || requires
            .iter()
            .chain(ensures)
            .any(|s| s.as_str().is_none_or(|s| s.trim().is_empty()))
    {
        return Err("invalid contract annotation metadata".into());
    }
    Ok(Some(string(&data, "macro_version")?.into()))
}

fn project(mut info: Value, package: &str, extraction: &Value, nonce: &str) -> Result<Value> {
    let crate_name = package.replace('-', "_");
    if extraction["kind"] != "rust-mir-extraction"
        || extraction["schema_version"] != 1
        || extraction["crate_name"] != crate_name
        || extraction["nonce"] != nonce
    {
        return Err(format!("stale compiler extraction for {package}"));
    }
    let mut versions = BTreeSet::new();
    let mut ids = BTreeSet::new();
    let mut definitions = Vec::new();
    for function in array(extraction, "functions")? {
        let qualified_name = string(function, "qualified_name")?.to_owned();
        let path = string(function, "def_path")?;
        let hash = string(function, "def_hash")?;
        let id =
            canonical_digest(&json!({"crate_name":crate_name, "def_path":path, "def_hash":hash}))?;
        if function["crate_name"] != crate_name
            || qualified_name != format!("{crate_name}::{path}")
            || !ids.insert(id.clone())
        {
            return Err(format!("invalid compiler identity for {qualified_name}"));
        }
        let annotation = match annotation(function)? {
            Some(version) => {
                versions.insert(version);
                "ready"
            }
            None => "pending",
        };
        let (support, reason) = match string(function, "extraction_status")? {
            "unsupported" => ("unsupported", string(function, "unsupported_reason")?),
            "extracted" => ("unexamined", "Scalar translations have not been checked."),
            other => return Err(format!("unknown compiler extraction status {other}")),
        };
        definitions.push(Definition {
            qualified_name,
            target_id: format!("rustc:{id}"),
            source: function["source"].clone(),
            body_support: support.into(),
            reason: json!(reason),
            annotation: annotation.into(),
        });
    }
    if definitions.is_empty() {
        return Err(format!("empty extraction for {package}"));
    }
    definitions
        .sort_by(|a, b| (&a.qualified_name, &a.target_id).cmp(&(&b.qualified_name, &b.target_id)));
    let mut config = json!({"package":package, "profile_name":"dev", "no_default_features":false,
                           "rustc_args_sha256":canonical_digest(&extraction["rustc_args"])?});
    for key in [
        "crate_name",
        "target_triple",
        "pointer_width",
        "opt_level",
        "overflow_checks",
        "debug_assertions",
        "features",
        "cfg",
        "panic",
        "mir_stage",
    ] {
        config[key] = extraction
            .get(key)
            .ok_or_else(|| format!("missing compiler field {key}"))?
            .clone();
    }
    let frontend = &mut info["frontend"];
    frontend["stage"] = config["mir_stage"].clone();
    let compiler = &mut frontend["compiler_identity"];
    compiler["driver_version"] = json!(string(extraction, "driver_version")?);
    compiler["target_triple"] = config["target_triple"].clone();
    compiler["macro_versions"] = json!(versions);
    info["kind"] = json!("rust-function-inventory");
    info["schema_version"] = json!(1);
    info["invocation"] = json!({"selection":"all-function-bodies", "definition_count":definitions.len(),
                                "receipt":"extraction.json", "scalar_translations":"unexamined"});
    info["profiles"] = json!([
        {"id":"rust-dev", "status":"extracted", "configuration":config,
         "input_fingerprint":canonical_digest(extraction)?, "counts":counts(&definitions)?, "definitions":definitions},
        {"id":"rust-release", "status":"unexamined", "configuration":{"profile_id":"rust-release"},
         "input_fingerprint":null, "counts":null, "definitions":[]}
    ]);
    Ok(info)
}

/// Collect raw MIR receipts and the selection backlog in a fresh directory.
/// The caller checks `gaps` after the backlog has been saved.
pub fn collect(driver: &Path, directory: &Path, rustc_wrapper: &Path) -> Result<Value> {
    if directory.try_exists().map_err(|e| e.to_string())? {
        return Err(format!(
            "inventory output already exists: {}",
            directory.display()
        ));
    }
    let driver = driver
        .canonicalize()
        .map_err(|e| format!("{}: {e}", driver.display()))?;
    let wrapper = rustc_wrapper
        .canonicalize()
        .map_err(|e| format!("{}: {e}", rustc_wrapper.display()))?;
    let toolchain = format!("+{NIGHTLY}");
    let rustc = output(Command::new("rustc").args([&toolchain, "-vV"]))?;
    let sysroot = output(Command::new("rustc").args([&toolchain, "--print", "sysroot"]))?;
    let hash = hex::encode(Sha256::digest(
        fs::read(&wrapper).map_err(|e| e.to_string())?,
    ));
    let state = source_state(&driver)?;
    let mut info = state.clone();
    info["source_root"] = json!(driver);
    info["frontend"] = json!({"name":"rust-rustc-mir", "compiler_identity":{
        "rustc":rustc, "toolchain":NIGHTLY, "driver_sha256":hash}});
    // Private target directory ensures that Cargo never skips a selected crate
    // because a previous invocation already built it. Dependencies stay warm.
    let work = tempfile::tempdir().map_err(|e| e.to_string())?;
    for package in PACKAGES {
        let folder = work.path().join(package);
        fs::create_dir(&folder).map_err(|e| e.to_string())?;
        let receipt = folder.join("extraction.json");
        let nonce = format!("{}-{package}", work.path().display());
        let mut command = Command::new("cargo");
        command
            .current_dir(&driver)
            .args([
                &toolchain,
                "check",
                "--locked",
                "--lib",
                "--package",
                package,
                "--target-dir",
            ])
            .arg(work.path().join("target"))
            .env("LD_LIBRARY_PATH", Path::new(&sysroot).join("lib"))
            .env("RUSTC_WRAPPER", &wrapper)
            .env("CPP_CONTRACTS_RUST_EXTRACT_OUT", &receipt)
            .env("CPP_CONTRACTS_RUST_TARGET_CRATE", package.replace('-', "_"))
            .env("CPP_CONTRACTS_RUST_EXTRACT_NONCE", &nonce);
        for key in [
            "COVERAGE",
            "CODEGEN",
            "LLVM",
            "EVENTS",
            "EXIT_ROOTS",
            "PRESERVATION_ROOTS",
        ] {
            command.env_remove(format!("CPP_CONTRACTS_RUST_{key}"));
        }
        output(&mut command)?;
        let report = project(info.clone(), package, &read(&receipt)?, &nonce)?;
        save(&folder.join("inventory.json"), &report)?;
    }
    if source_state(&driver)? != state {
        return Err("driver checkout changed during inventory".into());
    }
    let summary = backlog(work.path())?;
    fs::create_dir(directory).map_err(|e| format!("{}: {e}", directory.display()))?;
    for package in PACKAGES {
        let folder = directory.join(package);
        fs::create_dir(&folder).map_err(|e| e.to_string())?;
        for name in ["extraction.json", "inventory.json"] {
            fs::copy(work.path().join(package).join(name), folder.join(name))
                .map_err(|e| e.to_string())?;
        }
    }
    save(&directory.join("backlog.json"), &summary)?;
    Ok(summary)
}
