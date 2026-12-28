//! Bind the exact compiler arguments, observed sources and imported artifacts
//! while Cargo's private target directory is still available.

use super::{array, output, string, Result};
use crate::{canonical_digest, io::sha256};
use serde_json::{json, Value};
use std::path::Path;
use std::process::Command;

pub(super) fn packages(driver: &Path, toolchain: &str) -> Result<Value> {
    let data = output(Command::new("cargo").current_dir(driver).args([
        toolchain,
        "metadata",
        "--locked",
        "--no-deps",
        "--format-version",
        "1",
    ]))?;
    let metadata: Value = serde_json::from_str(&data).map_err(|e| e.to_string())?;
    if Path::new(string(&metadata, "workspace_root")?) != driver {
        return Err("expected the driver workspace root".into());
    }
    Ok(metadata)
}

pub(super) struct Inputs {
    pub args: String,
    pub sources: Value,
    pub workspace: String,
    pub dependencies: Value,
}

impl Inputs {
    pub fn capture(
        driver: &Path,
        target: &Path,
        package: &str,
        metadata: &Value,
        raw: &Value,
    ) -> Result<Self> {
        let selected = array(metadata, "packages")?
            .iter()
            .find(|p| p["name"] == package)
            .ok_or_else(|| format!("missing Cargo package {package}"))?;
        let mut dependencies = json!({});
        for name in ["Cargo.toml", "Cargo.lock"] {
            dependencies[name] = json!(sha256(&driver.join(name))?);
        }
        let manifest = Path::new(string(selected, "manifest_path")?);
        let key = manifest
            .strip_prefix(driver)
            .map_err(|_| "package outside driver workspace")?;
        dependencies[key.to_string_lossy().as_ref()] = json!(sha256(manifest)?);
        for dep in array(selected, "dependencies")? {
            let Some(path) = dep["path"].as_str() else {
                continue;
            };
            for file in ["Cargo.toml", "src/lib.rs"] {
                let path = Path::new(path).join(file);
                if path.is_file() {
                    let name = string(dep, "name")?;
                    dependencies[format!("dep:{name}/{file}")] = json!(sha256(&path)?);
                }
            }
        }
        let args = array(raw, "rustc_args")?;
        let mut normalized = Vec::new();
        let target = target.to_str().ok_or("non-UTF-8 Cargo target directory")?;
        for (i, arg) in args.iter().enumerate() {
            let arg = arg.as_str().ok_or("invalid rustc argument")?;
            normalized.push(arg.replace(target, "<cargo-target>"));
            let binding = arg
                .strip_prefix("--extern=")
                .or_else(|| (i > 0 && args[i - 1] == "--extern").then_some(arg));
            if let Some((name, path)) = binding.and_then(|b| b.split_once('=')) {
                let path = driver.join(path);
                dependencies[format!("extern:{i}:{name}")] = json!(sha256(&path).map_err(
                    |e| format!("cannot bind dependency {name} from {}: {e}", path.display())
                )?);
            }
        }
        let mut sources = json!({});
        let mut workspace = json!({});
        for file in array(raw, "source_files")? {
            let path = driver.join(file.as_str().ok_or("invalid compiler source file")?);
            // rustc also reports virtual sources with no corresponding disk file.
            if !path.is_file() {
                continue;
            }
            let path = path.canonicalize().map_err(|e| e.to_string())?;
            let hash = sha256(&path)?;
            if let Ok(relative) = path.strip_prefix(driver) {
                let name = relative.to_string_lossy();
                workspace[name.as_ref()] = json!(hash);
                sources[name.as_ref()] = json!(hash);
            } else {
                // Generated files disappear with the private Cargo target.
                // Retain their digests without the run-specific temporary path.
                sources[path.to_string_lossy().replace(target, "<cargo-target>")] = json!(hash);
            }
        }
        if workspace.as_object().is_none_or(|o| o.is_empty()) {
            return Err(format!("no workspace sources from {package}"));
        }
        Ok(Self {
            args: canonical_digest(&json!(normalized))?,
            workspace: canonical_digest(&workspace)?,
            sources,
            dependencies,
        })
    }
}

// Frame replay checks the proof frontend and rustc wrapper independently
// of the inventory collector. Keep this file set aligned with
// rust_frontend_identity in cpp_contracts/rust_frontend/extract.py.
pub(super) fn frontend(wrapper: &Path, driver_hash: &str) -> Result<String> {
    let verifier = wrapper
        .ancestors()
        .find(|p| p.join("rust/driver/Cargo.toml").is_file())
        .unwrap_or_else(|| Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../..")));
    let mut files = json!({"driver/binary":driver_hash});
    for name in [
        "driver/Cargo.toml",
        "driver/rust-toolchain.toml",
        "driver/src/atomic.rs",
        "driver/src/boundaries.rs",
        "driver/src/boundaries/callbacks.rs",
        "driver/src/cleanup.rs",
        "driver/src/counted.rs",
        "driver/src/coverage.rs",
        "driver/src/cursor.rs",
        "driver/src/dispatch.rs",
        "driver/src/effects.rs",
        "driver/src/events.rs",
        "driver/src/external.rs",
        "driver/src/frame.rs",
        "driver/src/loans.rs",
        "driver/src/lowering.rs",
        "driver/src/main.rs",
        "driver/src/origins.rs",
        "driver/src/ownership.rs",
        "driver/src/preservation.rs",
        "driver/src/reader.rs",
        "driver/src/specialization.rs",
        "driver/src/structured.rs",
        "driver/src/suspension.rs",
        "driver/src/sync.rs",
        "driver/src/take.rs",
        "rust_frontend/boundaries.py",
        "rust_frontend/callbacks.py",
        "rust_frontend/collections.py",
        "rust_frontend/composition.py",
        "rust_frontend/contracts.py",
        "rust_frontend/coverage.py",
        "rust_frontend/cursor.py",
        "rust_frontend/dispatch.py",
        "rust_frontend/effects.py",
        "rust_frontend/exits.py",
        "rust_frontend/external.py",
        "rust_frontend/extract.py",
        "rust_frontend/features.py",
        "rust_frontend/frame.py",
        "rust_frontend/inventory.py",
        "rust_frontend/llvm.py",
        "rust_frontend/loans.py",
        "rust_frontend/nested.py",
        "rust_frontend/origins.py",
        "rust_frontend/progress.py",
        "rust_frontend/refinement.py",
        "rust_frontend/rlib.py",
        "rust_frontend/specialization.py",
        "rust_frontend/suspension.py",
        "rust_frontend/synchronization.py",
        "rust_frontend/waker.py",
        "rust_frontend/waker_paths.py",
        "verification/finite.py",
    ] {
        let path = verifier
            .join(if name.starts_with("driver/") {
                "rust"
            } else {
                "cpp_contracts"
            })
            .join(name);
        files[name] = json!(sha256(&path)
            .map_err(|e| format!("cannot bind frontend file {}: {e}", path.display()))?);
    }
    canonical_digest(&files)
}
