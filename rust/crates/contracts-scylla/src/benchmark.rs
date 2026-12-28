//! Compare incremental and independent proofs, then isolate the compile and
//! runtime costs of applying the Scylla annotations on stable Rust.

mod phases;
mod stable;

pub use phases::phase_summary;
pub(crate) use phases::targets;

use crate::{io, Result};
use serde_json::{json, Value};
use std::{collections::BTreeSet, fs, path::Path, process::Command};

const PHASES: [&str; 4] = ["cold", "warm", "edit", "reference"];

/// Recheck the underlying proofs, even when the summary claims equivalence.
pub fn reconstruct(root: &Path, revision: &str) -> Result<Value> {
    let summary = io::read(&root.join("benchmark.json"))?;
    for phase in PHASES {
        if phase_summary(root, revision, phase)? != summary["phases"][phase] {
            return Err(format!("changed {phase} benchmark evidence"));
        }
    }
    Ok(summary)
}

/// The final join receives the summary alone. Require all four phases,
/// explicit cache accounting and both sides of the runtime comparison.
pub fn validate(s: &Value) -> Result<()> {
    let targets = phases::targets()?;
    if s["package"] != "scylla"
        || s["profile"] != "dev"
        || s["warm_matches_cold"] != true
        || s["edit_matches_fresh_verification"] != true
        || s["phases"]
            .as_object()
            .is_none_or(|p| p.len() != PHASES.len())
    {
        return Err("missing incremental benchmark observations".into());
    }
    for phase in PHASES {
        let row = &s["phases"][phase];
        let rows = row["rechecked"]
            .as_array()
            .ok_or("missing rechecked targets")?;
        let names = rows
            .iter()
            .filter_map(Value::as_str)
            .collect::<BTreeSet<_>>();
        let n = names.len();
        let expected = match phase {
            "warm" => n == 0,
            "edit" => {
                names.contains("scylla::routing::sharding::bias_token")
                    && names.contains("scylla::routing::sharding::Sharder::shard_of")
            }
            _ => n == targets.len(),
        };
        if !expected
            || n != rows.len()
            || !names.iter().all(|name| targets.contains(*name))
            || row["misses"] != n
            || row["evidence_misses"] != n
            || row["hits"] != targets.len() - n
            || row["evidence_hits"] != row["hits"]
        {
            return Err(format!("incomplete {phase} cache accounting"));
        }
    }
    let timings = &s["stable"];
    let observations = timings["observations"]
        .as_array()
        .ok_or("missing compile observations")?;
    let runtime = &timings["runtime"];
    let positive = |v: &Value| v.as_f64().is_some_and(|n| n.is_finite() && n > 0.);
    if observations.len() != stable::ORDER.len()
        || observations
            .iter()
            .zip(stable::ORDER)
            .any(|(r, enabled)| r["annotated"] != enabled || !positive(&r["seconds"]))
        || runtime["operation"] != "Sharder::shard_of"
        || ["calls_per_sample", "checksum"]
            .iter()
            .any(|k| runtime[k].as_u64().unwrap_or_default() == 0)
        || ["annotated_ns", "stripped_ns"].iter().any(|k| {
            !runtime[k]
                .as_array()
                .is_some_and(|a| a.len() == 6 && a.iter().all(positive))
        })
    {
        return Err("missing balanced benchmark observations".into());
    }
    Ok(())
}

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

// Each invocation gives the native Rust engine a fresh process for independent
// RSS accounting. Only warm and edit consult an earlier index. Reference must
// prove the same edited tree with a completely separate evidence store.
fn trial(driver: &Path, verifier: &Path, root: &Path, phase: &str) -> Result<()> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut command = Command::new(exe);
    command
        .current_dir(driver)
        .args(["scylla", "benchmark-phase", "--verifier"])
        .arg(verifier)
        .arg("--source")
        .arg(root.join("source"))
        .arg("--target")
        .arg(root.join("target"))
        .arg("--output")
        .arg(root.join(phase))
        .arg("--store")
        .arg(root.join(if phase == "reference" {
            "reference-store"
        } else {
            "store"
        }))
        .arg("--phase")
        .arg(phase);
    match phase {
        "warm" => {
            command.arg("--previous").arg(root.join("cold/index.json"));
        }
        "edit" => {
            command.arg("--previous").arg(root.join("warm/index.json"));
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
    for phase in PHASES {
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
