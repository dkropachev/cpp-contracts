//! Run the driver's actual Tokio and proxy tests against one fault at a time.

use crate::Result;
use std::ffi::OsStr;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

// Let Cargo resolve the complete workspace, including local transitive
// dependencies. The target layout is not an interface to compiled crates.
fn workspace(driver: &Path, parent: &Path) -> Result<TempDir> {
    let root = tempfile::tempdir_in(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let tracked = Command::new("git")
        .args(["ls-files", "-z"])
        .current_dir(driver)
        .output()
        .map_err(|e| format!("git ls-files: {e}"))?;
    if !tracked.status.success() {
        return Err(format!(
            "git ls-files: {}",
            String::from_utf8_lossy(&tracked.stderr)
        ));
    }
    for name in tracked
        .stdout
        .split(|&b| b == 0)
        .filter(|name| !name.is_empty() && *name != b"Cargo.lock")
        .map(OsStr::from_bytes)
        .chain([OsStr::new("Cargo.lock")])
    {
        let src = driver.join(name);
        let dest = root.path().join(name);
        fs::create_dir_all(dest.parent().unwrap())
            .and_then(|_| fs::copy(&src, dest))
            .map_err(|e| format!("copy {}: {e}", src.display()))?;
    }
    Ok(root)
}

fn mutate(code: &str, before: &str, after: &str) -> Result<String> {
    if code.matches(before).count() != 1 {
        return Err(format!("ambiguous mutation of {before}"));
    }
    Ok(code.replace(before, after))
}

fn read(path: &Path) -> Result<String> {
    fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn cargo(root: &Path) -> Command {
    // Bound the whole command group, including any hung test binary.
    let mut command = Command::new("timeout");
    command
        .current_dir(root)
        .args([
            "--kill-after=30s",
            "900s",
            "cargo",
            "+stable",
            "test",
            "--locked",
            "-p",
            "scylla",
            "--lib",
        ])
        .env("CARGO_PROFILE_DEV_DEBUG", "0");
    command
}

#[derive(Clone, Copy)]
enum Expected<'a> {
    Pass,
    Failure(&'a [&'a str]),
}

fn matched(test: &str, expected: Expected<'_>, status: Option<i32>, log: &str) -> bool {
    let (code, verdict, totals) = match expected {
        Expected::Pass => (0, "ok", "test result: ok. 1 passed; 0 failed;"),
        Expected::Failure(markers) => {
            // Neither a compiler error (also exit 101) nor a different panic
            // in the same test demonstrates the expected counterexample.
            let Some((_, failure)) = log.split_once(&format!("---- {test} stdout ----")) else {
                return false;
            };
            if !markers.iter().all(|m| failure.contains(m)) {
                return false;
            }
            (101, "FAILED", "test result: FAILED. 0 passed; 1 failed;")
        }
    };
    let case = format!("test {test} ... {verdict}");
    status == Some(code)
        && log.lines().any(|line| line == case)
        && log.lines().any(|line| line.starts_with(totals))
}

fn check(command: &mut Command, test: &str, expected: Expected<'_>, log: &Path) -> Result<()> {
    let stream = fs::File::create(log).map_err(|e| format!("{}: {e}", log.display()))?;
    let stderr = stream.try_clone().map_err(|e| e.to_string())?;
    let status = command
        .args([test, "--", "--exact"])
        .stdout(stream)
        .stderr(stderr)
        .status()
        .map_err(|e| format!("running {test}: {e}"))?;
    let text = read(log)?;
    if !matched(test, expected, status.code(), &text) {
        return Err(format!(
            "unexpected result for {test} ({status}) in {}\n{text}",
            log.display()
        ));
    }
    Ok(())
}

/// Inject an unwind in Registry::push. The production guard must abort the
/// task before its first poll. Delaying the guard must expose a detached task.
pub fn registration(driver: &Path, target: &Path) -> Result<()> {
    const PUSH: &str = "self.handles.push(handle);";
    const FAULT: &str = r#"if !self.handles.is_empty() { panic!("fault inside Registry::push"); }"#;
    const TEST: &str = "utils::background_tasks::registration_unwind";

    fs::create_dir_all(target).map_err(|e| format!("{}: {e}", target.display()))?;
    let target = target.canonicalize().map_err(|e| e.to_string())?;
    let root = workspace(driver, &target)?;
    let source = root.path().join("scylla/src/utils/background_tasks.rs");
    let fixture = read(&root.path().join("contracts/registration_test.rs"))?;
    let guarded = mutate(&read(&source)?, PUSH, &format!("{FAULT}\n{PUSH}"))?;
    let late = mutate(
        &guarded,
        "AbortOnDropHandle::new(self.tracker.spawn(fut))",
        "self.tracker.spawn(fut)",
    )?;
    let late = mutate(
        &late,
        "_handle: Some(handle)",
        "_handle: Some(AbortOnDropHandle::new(handle))",
    )?;
    for (code, expected, outcome) in [
        (guarded, Expected::Pass, "guard before registration aborted"),
        (
            late,
            Expected::Failure(&["registration detached the task"]),
            "guard after registration detached",
        ),
    ] {
        fs::write(&source, format!("{code}\n{fixture}"))
            .map_err(|e| format!("{}: {e}", source.display()))?;
        let mut command = cargo(root.path());
        command
            .arg("--target-dir")
            .arg(&target)
            .args(["--features", "metrics"]);
        check(
            &mut command,
            TEST,
            expected,
            &root.path().join("registration.log"),
        )?;
        println!("{outcome}");
    }
    Ok(())
}

/// Retain one diagnostic log per pager mutation, removing the private copy
/// of the workspace even when a control fails to reproduce.
pub fn paging(driver: &Path, output: &Path) -> Result<()> {
    const ORDER: &str = "opaque_tokens_and_empty_pages_preserve_server_order";
    const INSTALL: &str = "s.current_page = RawRowLendingIterator::new(received_page.rows);";
    let controls = [
        (
            "stale",
            "self.paging_state = state;\n                        self.stable_coordinator = Some(coordinator);",
            "drop(state);\n                        self.stable_coordinator = Some(coordinator);",
            ORDER,
            ["left: Some([0, 255])", "right: Some([98])"],
        ),
        (
            "skipped",
            INSTALL,
            "s.current_page = RawRowLendingIterator::new(received_page.rows);\n        let _ = s.current_page.next();",
            ORDER,
            ["left: (-9,)", "right: (11,)"],
        ),
        (
            "swallowed", "let _ = sender.send(Err(err)).await;", "drop(err);",
            "prefetched_failure_follows_buffered_rows_once",
            ["assertion failed: matches!", "DbError::Invalid"],
        ),
        (
            "detached",
            "_worker: worker,",
            "_worker: { std::mem::forget(worker); TaskHandle::untracked(tokio::spawn(async {})) },",
            "dropping_unread_stream_aborts_pending_prefetch",
            ["dropped pager retained its in-flight guard", "Elapsed(())"],
        ),
    ];

    if let Some(parent) = output.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    fs::create_dir(output).map_err(|e| format!("{}: {e}", output.display()))?;
    let root = workspace(driver, output)?;
    let source = root.path().join("scylla/src/client/pager.rs");
    let baseline = read(&source)?;
    for (name, before, after, case, markers) in controls {
        let mutated = mutate(&baseline, before, after).map_err(|e| format!("{name}: {e}"))?;
        fs::write(&source, mutated).map_err(|e| format!("{}: {e}", source.display()))?;
        let test = format!("client::session::paging_tests::{case}");
        check(
            &mut cargo(root.path()),
            &test,
            Expected::Failure(&markers),
            &output.join(format!("{name}.log")),
        )?;
        println!("{name} rejected");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_unambiguous_source_site_can_be_mutated() {
        assert_eq!(mutate("a(); b();", "b();", "c();").unwrap(), "a(); c();");
        assert!(mutate("a();", "b();", "c();").is_err());
        assert!(mutate("b(); b();", "b();", "c();").is_err());
    }

    #[test]
    fn failed_compile_or_unrelated_panic_is_not_a_counterexample() {
        let failure = Expected::Failure(&["left: (-9,)", "right: (11,)"]);
        let log = "test pager ... FAILED\n\n---- pager stdout ----\n  left: (-9,)\n right: (11,)\n\n\
                   test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 12 filtered out;\n";
        assert!(matched("pager", failure, Some(101), log));
        assert!(!matched("pager", failure, Some(124), log));
        assert!(!matched("other", failure, Some(101), log));
        for wrong in [
            "error: could not compile scylla".to_string(),
            log.replace("right: (11,)", "right: (12,)"),
            log.replace("1 failed", "2 failed"),
            log.replace("---- pager", "---- other"),
        ] {
            assert!(!matched("pager", failure, Some(101), &wrong));
        }
    }

    #[test]
    fn passing_guard_must_have_run_one_named_case() {
        let log = "test guard ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 1 filtered out;\n";
        assert!(matched("guard", Expected::Pass, Some(0), log));
        assert!(!matched("other", Expected::Pass, Some(0), log));
        assert!(!matched("guard", Expected::Pass, Some(101), log));
        assert!(!matched(
            "guard",
            Expected::Pass,
            Some(0),
            &log.replace("1 passed", "0 passed")
        ));
    }
}
