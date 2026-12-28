//! The proc macro stays in the dependency graph for both variants. Time
//! only the requested operation, excluding dependency warm-up and cleanup.

use super::checked;
use crate::Result;
use regex::Regex;
use serde_json::{json, Value};
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
    process::Command,
    time::Instant,
};

pub(super) const ORDER: [bool; 4] = [true, false, false, true];

#[derive(Default)]
struct Annotations {
    files: Vec<(PathBuf, String, String)>,
    count: usize,
    bytes: usize,
}

impl Annotations {
    fn collect(&mut self, root: &Path, pattern: &Regex) -> std::io::Result<()> {
        for entry in fs::read_dir(root)? {
            let entry = entry?;
            let path = entry.path();
            let kind = entry.file_type()?;
            if kind.is_dir() {
                self.collect(&path, pattern)?;
            } else if kind.is_file()
                && path.extension().is_some_and(|ext| ext == "rs")
                && entry.file_name() != "contract_mutations.rs"
            {
                let original = fs::read_to_string(&path)?;
                let stripped = pattern.replace_all(&original, |m: &regex::Captures<'_>| {
                    self.count += 1;
                    self.bytes += m[0].len();
                    ""
                });
                if let std::borrow::Cow::Owned(stripped) = stripped {
                    self.files.push((path, original, stripped));
                }
            }
        }
        Ok(())
    }

    fn read(root: &Path) -> Result<Self> {
        let pattern =
            Regex::new(r"(?ms)^[ \t]*#\[cpp_contracts_macros::contract\(.*?\)\]\n").unwrap();
        let mut result = Self::default();
        result
            .collect(root, &pattern)
            .map_err(|e| format!("{}: {e}", root.display()))?;
        if result.count == 0 {
            return Err("no annotations measured".into());
        }
        Ok(result)
    }

    fn apply(&self, annotated: bool) -> Result<()> {
        for (path, original, stripped) in &self.files {
            fs::write(path, if annotated { original } else { stripped })
                .map_err(|e| format!("{}: {e}", path.display()))?;
        }
        Ok(())
    }
}

fn samples(mut run: impl FnMut(bool) -> Result<String>) -> Result<Value> {
    let mut control = None;
    let mut annotated = Vec::new();
    let mut stripped = Vec::new();
    for enabled in ORDER.repeat(3) {
        let line = run(enabled)?;
        let fields = line
            .split_whitespace()
            .map(|x| {
                x.parse::<u64>()
                    .map_err(|_| format!("invalid routing sample: {line}"))
            })
            .collect::<Result<Vec<_>>>()?;
        let [calls, nanos, checksum] = fields[..] else {
            return Err(format!("invalid routing sample: {line}"));
        };
        if calls == 0
            || nanos == 0
            || checksum == 0
            || *control.get_or_insert((calls, checksum)) != (calls, checksum)
        {
            return Err("routing benchmark results differ or are empty".into());
        }
        let values = if enabled {
            &mut annotated
        } else {
            &mut stripped
        };
        values.push(nanos as f64 / calls as f64);
    }
    let (calls, checksum) = control.ok_or("missing routing samples")?;
    let median = |samples: &[f64]| {
        let mut sorted = samples.to_vec();
        sorted.sort_by(f64::total_cmp);
        let mid = sorted.len() / 2;
        (sorted[mid - 1] + sorted[mid]) / 2.0
    };
    let delta = 100.0 * (median(&annotated) / median(&stripped) - 1.0);
    Ok(json!({
        "operation": "Sharder::shard_of", "calls_per_sample": calls, "checksum": checksum,
        "annotated_ns": annotated, "stripped_ns": stripped,
        "median_delta_percent": (delta * 1000.0).round_ties_even() / 1000.0,
    }))
}

pub(super) fn measure(root: &Path) -> Result<Value> {
    let source = root.join("source");
    let target = root.join("stable");
    let log = File::create_new(root.join("stable.log")).map_err(|e| e.to_string())?;
    let cargo = |args: &[&str]| -> Result<()> {
        let stream = || log.try_clone().map_err(|e| e.to_string());
        checked(
            Command::new(args[0])
                .args(&args[1..])
                .current_dir(&source)
                .env("CARGO_INCREMENTAL", "0")
                .env("CARGO_PROFILE_DEV_DEBUG", "0")
                .stdout(stream()?)
                .stderr(stream()?),
        )
    };
    let dir = target.to_str().ok_or("non-UTF8 Cargo target path")?;
    let check = [
        "cargo",
        "+stable",
        "check",
        "--locked",
        "--lib",
        "-p",
        "scylla",
        "--target-dir",
        dir,
    ];
    let files = Annotations::read(&source.join("scylla/src"))?;
    cargo(&check)?;
    let mut observations = Vec::new();
    for annotated in ORDER {
        files.apply(annotated)?;
        cargo(&[
            "cargo",
            "+stable",
            "clean",
            "--locked",
            "-p",
            "scylla",
            "--target-dir",
            dir,
        ])?;
        let start = Instant::now();
        cargo(&check)?;
        let seconds = (start.elapsed().as_secs_f64() * 10000.0).round_ties_even() / 10000.0;
        observations.push(json!({"annotated": annotated, "seconds": seconds}));
    }

    // Build and retain both release binaries before starting the timed runs.
    let examples = source.join("scylla/examples");
    fs::create_dir_all(&examples)
        .and_then(|_| {
            fs::copy(
                source.join("contracts/routing_cost.rs"),
                examples.join("routing_cost.rs"),
            )
        })
        .map_err(|e| format!("copy routing_cost.rs: {e}"))?;
    let build = [
        "cargo",
        "+stable",
        "build",
        "--release",
        "--locked",
        "-p",
        "scylla",
        "--example",
        "routing_cost",
        "--target-dir",
        dir,
    ];
    let binary = |enabled: bool| target.join(if enabled { "annotated" } else { "stripped" });
    for annotated in [false, true] {
        files.apply(annotated)?;
        cargo(&build)?;
        fs::copy(
            target.join("release/examples/routing_cost"),
            binary(annotated),
        )
        .map_err(|e| e.to_string())?;
    }
    let mut runtime = samples(|annotated| {
        let output = Command::new(binary(annotated))
            .output()
            .map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err(format!(
                "routing_cost failed: {}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        String::from_utf8(output.stdout).map_err(|e| e.to_string())
    })?;
    runtime["command"] = json!(build);
    Ok(json!({
        "runtime":runtime, "annotations":files.count, "annotation_bytes":files.bytes,
        "observations":observations, "command":check,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn count_bytes_and_restore_only_production_attributes() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("routing");
        fs::create_dir(&dir).unwrap();
        let input = dir.join("sharding.rs");
        let fixture = dir.join("contract_mutations.rs");
        let first = "    #[cpp_contracts_macros::contract(\n    ensures(π)\n    )]\n";
        let second = "#[cpp_contracts_macros::contract(requires(true))]\n";
        let original = format!("{first}fn f() {{}}\n{second}fn g() {{}}\n");
        fs::write(&input, &original).unwrap();
        fs::write(&fixture, &original).unwrap();
        let edits = Annotations::read(tmp.path()).unwrap();
        assert_eq!((edits.count, edits.bytes), (2, first.len() + second.len()));
        edits.apply(false).unwrap();
        assert_eq!(
            fs::read_to_string(&input).unwrap(),
            "fn f() {}\nfn g() {}\n"
        );
        assert_eq!(fs::read_to_string(&fixture).unwrap(), original);
        assert!(Annotations::read(tmp.path()).is_err());
        edits.apply(true).unwrap();
        assert_eq!(fs::read_to_string(&input).unwrap(), original);
    }

    #[test]
    fn balanced_samples_use_both_middle_times_and_keep_original_order() {
        let mut times = [90, 10, 30, 40, 50, 20].into_iter();
        let mut order = vec![];
        let result = samples(|enabled| {
            order.push(enabled);
            let nanos = if enabled { times.next().unwrap() } else { 30 };
            Ok(format!("10 {nanos} 123\n"))
        })
        .unwrap();
        assert_eq!(order, [true, false, false, true].repeat(3));
        assert_eq!(
            result["annotated_ns"],
            json!([9.0, 1.0, 3.0, 4.0, 5.0, 2.0])
        );
        assert_eq!(result["stripped_ns"], json!([3.0, 3.0, 3.0, 3.0, 3.0, 3.0]));
        assert_eq!(result["median_delta_percent"], json!(16.667));
    }

    #[test]
    fn every_sample_must_match_the_same_nonzero_control() {
        for wrong in [
            "0 10 77",
            "1 10 77",
            "2 10 78",
            "2 10 0",
            "2 0 77",
            "2 10",
            "2 10 77 extra",
        ] {
            let mut index = 0;
            assert!(samples(|_| {
                index += 1;
                Ok(if index == 12 { wrong } else { "2 10 77" }.to_owned())
            })
            .is_err());
        }
    }

    #[test]
    #[ignore = "requires rustup stable and a local linker"]
    fn check_and_sample_a_tiny_local_workspace() {
        let tmp = tempfile::tempdir().unwrap();
        let source = tmp.path().join("source");
        fs::create_dir_all(source.join("scylla/src")).unwrap();
        fs::create_dir(source.join("contracts")).unwrap();
        fs::write(
            source.join("Cargo.toml"),
            "[workspace]\nmembers=['scylla']\nresolver='2'\n",
        )
        .unwrap();
        fs::write(
            source.join("scylla/Cargo.toml"),
            "[package]\nname='scylla'\nversion='0.1.0'\nedition='2021'\n",
        )
        .unwrap();
        fs::write(
            source.join("Cargo.lock"),
            "version = 4\n\n[[package]]\nname='scylla'\nversion='0.1.0'\n",
        )
        .unwrap();
        // A local macro makes the two variants distinguishable without
        // measuring the host's speed or depending on the real proc macro.
        let input = r#"macro_rules! sample {
    (#[$attribute:meta]) => { 120 };
    () => { 80 };
}
pub fn sample_time() -> u64 {
    sample! {
        #[cpp_contracts_macros::contract(requires(true))]
    }
}
"#;
        fs::write(source.join("scylla/src/lib.rs"), input).unwrap();
        fs::write(
            source.join("contracts/routing_cost.rs"),
            r#"fn main() { println!("20 {} 42", scylla::sample_time()); }"#,
        )
        .unwrap();
        let result = measure(tmp.path()).unwrap();
        let order: Vec<_> = result["observations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["annotated"].as_bool().unwrap())
            .collect();
        assert_eq!(order, ORDER);
        assert_eq!(result["annotations"], 1);
        assert_eq!(result["runtime"]["median_delta_percent"], json!(50.0));
        assert_eq!(
            fs::read_to_string(source.join("scylla/src/lib.rs")).unwrap(),
            input
        );
    }
}
