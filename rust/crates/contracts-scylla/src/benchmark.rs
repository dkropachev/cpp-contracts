//! Compare incremental and independent proofs, then isolate the compile and
//! runtime costs of applying the Scylla annotations on stable Rust.

mod phases;
mod stable;

pub use phases::phase_summary;

use crate::{io, Result};
use serde_json::json;
use std::{fs, path::Path, process::Command};

fn checked(command: &mut Command) -> Result<()> {
    let status = command.status().map_err(|e| format!("{command:?}: {e}"))?;
    if !status.success() {
        return Err(format!("{command:?}: {status}"));
    }
    Ok(())
}

fn edit(original: &str) -> Result<String> {
    let literal = "bits.wrapping_add(0x8000_0000_0000_0000)";
    if original.matches(literal).count() != 1 {
        return Err("expected exactly one token bias helper".into());
    }
    Ok(original.replace(literal, "bits.wrapping_add(0x8000_0000_0000_0000u64)"))
}

// Each invocation gives the engine a fresh process for independent RSS
// accounting. Only warm and edit consult an earlier index. Reference must
// prove the same edited tree with a completely separate evidence store.
fn trial(driver: &Path, verifier: &Path, root: &Path, phase: &str) -> Result<()> {
    let mut command = Command::new("python3");
    command
        .current_dir(driver)
        .arg("-u")
        .arg(verifier.join("cpp_contracts/scylla/incremental_trial.py"))
        .arg(verifier)
        .arg(root.join("source"))
        .arg(root.join("target"))
        .arg(root.join(phase))
        .arg(root.join(if phase == "reference" {
            "reference-store"
        } else {
            "store"
        }));
    match phase {
        "warm" => {
            command.arg(root.join("cold/index.json"));
        }
        "edit" => {
            command.arg(root.join("warm/index.json"));
        }
        "cold" | "reference" => {}
        _ => return Err(format!("unknown benchmark phase {phase}")),
    }
    checked(&mut command)
}

fn measure(driver: &Path, verifier: &Path, root: &Path) -> Result<()> {
    let source = root.join("source");
    checked(
        Command::new("git")
            .args([
                "clone",
                "--local",
                "--quiet",
                "--no-hardlinks",
                "--single-branch",
                "--",
            ])
            .arg(driver)
            .arg(&source),
    )?;
    let revision = io::revision(&source)?;
    let lock = source.join("Cargo.lock");
    fs::copy(driver.join("Cargo.lock"), &lock).map_err(|e| format!("{}: {e}", lock.display()))?;
    let mut summary = json!({
        "scope": "full", "package": "scylla", "profile": "dev",
        "revision": revision, "cargo_lock_sha256": io::sha256(&lock)?,
        "peak_measure": "largest single process RSS in KiB per fresh phase process",
        "phases": {},
    });
    let path = root.join("benchmark.json");
    let sharding = source.join("scylla/src/routing/sharding.rs");
    let original =
        fs::read_to_string(&sharding).map_err(|e| format!("{}: {e}", sharding.display()))?;
    for phase in ["cold", "warm", "edit", "reference"] {
        if phase == "edit" {
            fs::write(&sharding, edit(&original)?).map_err(|e| e.to_string())?;
            summary["edit"] = json!("explicit u64 suffix on the token bias constant");
        }
        trial(driver, verifier, root, phase)?;
        let metrics = phase_summary(root, &revision, phase)?;
        println!("{phase} {metrics}");
        summary["phases"][phase] = metrics;
        if phase == "warm" {
            summary["warm_matches_cold"] = json!(true);
        } else if phase == "reference" {
            summary["edit_matches_fresh_verification"] = json!(true);
        }
        io::save(&path, &summary)?;
    }
    fs::write(&sharding, original).map_err(|e| e.to_string())?;
    summary["stable"] = stable::measure(root)?;
    io::save(&path, &summary)
}

/// Only create disposable working trees below the driver's build directory.
/// Retain proof packages, phase summaries and logs even on failure.
pub fn run(driver: &Path, verifier: &Path, root: &Path) -> Result<()> {
    let build = driver
        .join("build")
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let parent = root
        .parent()
        .ok_or("missing benchmark parent")?
        .canonicalize()
        .map_err(|e| e.to_string())?;
    if !parent.starts_with(&build) || root.file_name().is_none() {
        return Err("choose a fresh benchmark directory under build/".into());
    }
    fs::create_dir(root).map_err(|e| format!("{}: {e}", root.display()))?;
    let root = root.canonicalize().map_err(|e| e.to_string())?;
    let result = measure(driver, verifier, &root);
    let mut cleanup = Ok(());
    for dir in ["source", "target", "stable"] {
        if let Err(e) = fs::remove_dir_all(root.join(dir)) {
            if e.kind() != std::io::ErrorKind::NotFound {
                cleanup = Err(format!("removing benchmark {dir}: {e}"));
            }
        }
    }
    result.and(cleanup)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edit_requires_one_exact_bias_expression() {
        let literal = "bits.wrapping_add(0x8000_0000_0000_0000)";
        assert_eq!(
            edit(literal).unwrap(),
            "bits.wrapping_add(0x8000_0000_0000_0000u64)"
        );
        assert!(edit("bits").is_err());
        assert!(edit(&literal.repeat(2)).is_err());
    }
}
