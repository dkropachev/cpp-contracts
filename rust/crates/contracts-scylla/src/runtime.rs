//! Evidence from real driver executions, separate from the static proofs.

mod controls;

pub use controls::{paging, registration};

use crate::Result;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::HashSet;
use std::fs;
use std::path::Path;

fn suites() -> [(&'static str, String); 4] {
    let race =
        "network::connection::stream_slots::tests::stream_slots_fail_all_concurrent_with_allocate";
    [
        ("stable", format!("scylla {race}")),
        ("miri", race.into()),
        ("doctests", "client::session::Session::query_unpaged".into()),
        (
            "integration",
            "scylla::integration session::public_contracts::public_query_observations".into(),
        ),
    ]
}

// A named passing case catches a changed test filter even if the runner still
// reports a nonzero count. Independently reconcile the entire list of passes.
fn runtime_counts(suite: &str, sentinel: &str, log: &str) -> Result<Value> {
    let number = |s: &str| {
        s.parse::<u64>()
            .map_err(|_| format!("invalid {suite} count"))
    };
    let mut names = Vec::new();
    let [passed, skipped, filtered] = if matches!(suite, "stable" | "integration") {
        let summary = Regex::new(concat!(
            r"^ *Summary +\[[^\n]+\] ([0-9]+) tests? run: ([0-9]+) passed",
            r"(?: \([^\n]*\))?(?:, ([0-9]+) skipped)?$"
        ))
        .unwrap();
        let pass = Regex::new(r"^ *PASS +\[[^\n]+\] +\( *[0-9]+/[0-9]+\) (.+)$").unwrap();
        let mut totals = None;
        for line in log.lines() {
            if line.trim_start().starts_with("Summary ") {
                let row = summary
                    .captures(line)
                    .ok_or_else(|| format!("invalid {suite} nextest summary"))?;
                let passed = number(&row[2])?;
                if totals.is_some() || number(&row[1])? != passed {
                    return Err(format!("incomplete or repeated {suite} nextest run"));
                }
                let skipped = number(row.get(3).map_or("0", |s| s.as_str()))?;
                totals = Some([passed, skipped, 0]);
            } else if let Some(row) = pass.captures(line) {
                names.push(row.get(1).unwrap().as_str());
            }
        }
        totals.ok_or_else(|| format!("missing {suite} nextest summary"))?
    } else {
        // Cargo emits a separate libtest summary for each doctest crate.
        let summary = Regex::new(concat!(
            r"^test result: ok\. ([0-9]+) passed; 0 failed; ([0-9]+) ignored; ",
            r"0 measured; ([0-9]+) filtered out;"
        ))
        .unwrap();
        let mut totals = [0_u64; 3];
        for line in log.lines() {
            if line.starts_with("test result:") {
                let row = summary
                    .captures(line)
                    .ok_or_else(|| format!("invalid {suite} libtest summary"))?;
                for (i, total) in totals.iter_mut().enumerate() {
                    *total = total
                        .checked_add(number(&row[i + 1])?)
                        .ok_or_else(|| format!("{suite} count overflow"))?;
                }
            } else if let Some(name) = line
                .strip_prefix("test ")
                .and_then(|s| s.strip_suffix(" ... ok"))
            {
                names.push(name);
            }
        }
        totals
    };
    let observed = match suite {
        "miri" => {
            let stale: HashSet<_> = names
                .iter()
                .filter(|name| name.contains("::stale_responses::"))
                .collect();
            names.contains(&sentinel) && passed == 4 && skipped == 0 && stale.len() == 3
        }
        "doctests" => {
            let marker = format!(" - {sentinel} (line ");
            names.iter().any(|name| name.contains(&marker))
        }
        _ => names.contains(&sentinel),
    };
    if passed == 0 || names.len() as u64 != passed || !observed {
        return Err(format!(
            "incomplete {suite} pass list or missing {sentinel}"
        ));
    }
    Ok(json!({"passed":passed, "skipped":skipped, "filtered":filtered, "sentinel":sentinel}))
}

pub fn runtime_selection(logs: &Path) -> Result<Value> {
    let mut tests = serde_json::Map::new();
    for (suite, sentinel) in suites() {
        let path = logs.join(format!("{suite}.log"));
        let log = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        tests.insert(suite.to_owned(), runtime_counts(suite, &sentinel, &log)?);
    }
    Ok(json!({"tests": tests, "ccm": "unexamined"}))
}

pub fn validate_runtime(selected: &Value) -> Result<()> {
    let tests = selected["tests"]
        .as_object()
        .ok_or("missing regression suite")?;
    let expected = suites();
    if tests.len() != expected.len() || selected["ccm"] != "unexamined" {
        return Err("missing regression suite".into());
    }
    for (suite, sentinel) in expected {
        let row = tests.get(suite).ok_or("missing regression suite")?;
        if row["sentinel"] != sentinel
            || row["passed"].as_u64().unwrap_or(0) == 0
            || row["skipped"].as_u64().is_none()
            || row["filtered"].as_u64().is_none()
            || (suite == "miri" && (row["passed"] != 4 || row["skipped"] != 0))
        {
            return Err(format!("empty or incomplete {suite} suite"));
        }
    }
    Ok(())
}
