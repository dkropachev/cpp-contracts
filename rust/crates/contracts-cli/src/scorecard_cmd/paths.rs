//! Cache measurements are written before aggregation. Neither destination
//! may alias the other or replace an input, even when a later check fails.
use super::*;
use contracts_schema::reject_symlink_ancestors;
use std::path::PathBuf;

struct FileId {
    path: PathBuf,
    #[cfg(unix)]
    inode: Option<(u64, u64)>,
}

impl FileId {
    fn read(path: &Path) -> Result<Self, String> {
        // Apply the same rules as atomic_write_text and read_regular_to_string
        // now, including for destinations whose directories do not yet exist.
        reject_symlink_ancestors(path, None).map_err(|e| e.to_string())?;
        let path = std::path::absolute(path).map_err(|e| e.to_string())?;
        #[cfg(unix)]
        let inode = {
            use std::os::unix::fs::MetadataExt;
            match path.symlink_metadata() {
                Ok(meta) => Some((meta.dev(), meta.ino())),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(e) => return Err(format!("{}: {e}", path.display())),
            }
        };
        Ok(Self {
            path,
            #[cfg(unix)]
            inode,
        })
    }

    fn aliases(&self, other: &Self) -> bool {
        #[cfg(unix)]
        if self.inode.is_some() && self.inode == other.inode {
            return true;
        }
        self.path == other.path
    }
}

pub(super) fn check(cli: &Cli, args: &ScorecardArgs) -> Result<(), String> {
    let mut destinations = Vec::<(&str, FileId)>::new();
    for (option, path) in [
        ("--rust-cache-report", args.rust_cache_report.as_ref()),
        ("--output", args.output.as_ref()),
    ] {
        let Some(path) = path else { continue };
        let id = FileId::read(path)?;
        if let Some((other, _)) = destinations.iter().find(|(_, dest)| dest.aliases(&id)) {
            return Err(format!("{option} overlaps {other} at {}", path.display()));
        }
        destinations.push((option, id));
    }
    if destinations.is_empty() {
        return Ok(());
    }
    for (option, inputs) in [
        ("--verify", args.verify.as_slice()),
        ("--dep-verify", args.dep_verify.as_slice()),
        ("--matrix", args.matrix.as_slice()),
        ("--budget", args.budget.as_slice()),
        ("--vc-benchmark", args.vc_benchmark.as_slice()),
        ("--rust-limits", args.rust_limits.as_slice()),
        ("--baseline", args.baseline.as_slice()),
        ("--config", cli.config.as_slice()),
    ] {
        for path in inputs {
            let id = FileId::read(path)?;
            if let Some((dest, _)) = destinations.iter().find(|(_, d)| d.aliases(&id)) {
                return Err(format!("{dest} overlaps {option} at {}", path.display()));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::run_with_io;
    use contracts_schema::ExitCode;
    use std::{fs, path::Path};

    #[test]
    fn reject_aliases_before_reading_or_replacing_any_report() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let sentinel = root.join("keep.json");
        fs::write(&sentinel, "preserve evidence").unwrap();
        let reject = |cache: &Path, option: &str, input: &Path, reason: &str| {
            let mut out = Vec::new();
            let mut err = Vec::new();
            let code = run_with_io(
                [
                    "contracts",
                    "scorecard",
                    "--verify",
                    "unused.json",
                    "--rust-target-dir",
                    "unused",
                    "--rust-cache-report",
                    cache.to_str().unwrap(),
                    option,
                    input.to_str().unwrap(),
                    "--format",
                    "json",
                ],
                &mut out,
                &mut err,
            );
            let diagnostics: serde_json::Value = serde_json::from_slice(&err).unwrap();
            assert_eq!(code, ExitCode::ToolOrIntegrityError, "{diagnostics}");
            assert!(
                diagnostics["reasons"][0].as_str().unwrap().contains(reason),
                "{diagnostics}"
            );
            assert!(out.is_empty());
            assert_eq!(fs::read_to_string(&sentinel).unwrap(), "preserve evidence");
        };

        for option in [
            "--output",
            "--baseline",
            "--verify",
            "--dep-verify",
            "--matrix",
            "--vc-benchmark",
            "--rust-limits",
            "--config",
        ] {
            reject(&root.join("./keep.json"), option, &sentinel, "overlaps");
        }
        reject(
            &root.join("new/./report"),
            "--output",
            &root.join("new/report"),
            "overlaps",
        );
        assert!(!root.join("new").exists());
        reject(
            &root.join("new/../keep.json"),
            "--output",
            &sentinel,
            "parent directory",
        );
        #[cfg(unix)]
        {
            let hard = root.join("hard");
            fs::hard_link(&sentinel, &hard).unwrap();
            reject(&hard, "--output", &sentinel, "overlaps");
            reject(&sentinel, "--baseline", &hard, "overlaps");
            let link = root.join("link");
            std::os::unix::fs::symlink(root, &link).unwrap();
            reject(&link.join("keep.json"), "--output", &sentinel, "symlink");
        }
    }
}
