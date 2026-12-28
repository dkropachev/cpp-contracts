//! Validate one attempt. A selected proof cannot close unexamined operations.
use crate::{
    digest, features, io,
    plan::{plan, FULL},
    replay, runtime, selection, Result,
};
use serde_json::{json, Map, Value};
use std::{fmt::Write, path::Path};

const OUTCOMES: [&str; 6] = [
    "proved",
    "conditional",
    "violated",
    "unsupported",
    "unproved",
    "tool-error",
];

pub fn validate(driver: &Path, job: &str, receipt: &Value, identity: &Value) -> Result<()> {
    if &receipt["identity"] != identity || receipt["job"] != job {
        return Err(format!("stale {job} receipt"));
    }
    if receipt["passed"] != true {
        return Err(receipt["error"]
            .as_str()
            .unwrap_or("interrupted job")
            .into());
    }
    let expected = plan(job)?;
    let steps = receipt["stages"].as_object().ok_or("missing stages")?;
    let elapsed = receipt["seconds"].as_f64().ok_or("missing job duration")?;
    if steps.len() != expected.stages.len()
        || receipt["budget_seconds"].as_u64() != Some(expected.seconds)
        || !(elapsed > 0.0 && elapsed <= expected.seconds as f64)
    {
        return Err(format!("incomplete or over-budget {job}"));
    }
    let mut total = 0.0;
    for (stage, command) in expected.stages {
        let row = steps
            .get(stage)
            .ok_or_else(|| format!("missing {job}/{stage}"))?;
        let hash = row["log_sha256"].as_str().unwrap_or_default();
        if row["command"] != json!(command)
            || row["exit_code"] != 0
            || hash.len() != 64
            || !hash.bytes().all(|c| c.is_ascii_hexdigit())
            || row["log"] != format!("{stage}.log")
            || row["seconds"]
                .as_f64()
                .is_none_or(|s| s <= 0.0 || s > elapsed)
            || row["peak_process_kib"].as_u64().unwrap_or(0) == 0
            || !matches!((row["minimum_free_bytes"].as_u64(),row["initial_free_bytes"].as_u64()),(Some(low),Some(initial)) if low<=initial)
        {
            return Err(format!("missing or failed {job}/{stage}"));
        }
        total += row["seconds"].as_f64().unwrap();
    }
    if total > elapsed + 0.001 {
        return Err("stage durations exceed job duration".into());
    }
    let s = &receipt["selection"];
    if receipt["selection_sha256"] != digest(s)? {
        return Err("changed selection receipt".into());
    }
    if matches!(job, "source" | "full" | "matrix" | "loaded") {
        features::check_inputs(driver, &s["space"])?;
    }
    match job {
        "source" | "full" => {
            if s["decoder_requests"] != features::requests(driver, &s["space"])? {
                return Err("changed decoder requests".into());
            }
            selection::validate(s, job == "full")
        }
        "matrix" => {
            if s["whole_driver"] != "unproved" {
                return Err("promoted matrix result".into());
            }
            features::validate(driver, s)?;
            replay::validate_request(&s["request_replay"])
        }
        "runtime" => runtime::validate_runtime(s),
        "loaded" => {
            if s["revision"] != identity["driver"]
                || !s["files"].as_object().is_some_and(|m| !m.is_empty())
            {
                return Err("missing current loaded entry records".into());
            }
            features::requests(driver, &s["space"])?;
            replay::validate_loaded(s, identity)
        }
        "benchmark" => {
            if s["revision"] != identity["driver"]
                || s["cargo_lock_sha256"] != identity["lock"]
                || s["scope"] != "full"
            {
                return Err("stale benchmark measurements".into());
            }
            replay::validate_benchmark(s)
        }
        _ => Err("unknown job".into()),
    }
}

pub fn consolidate(driver: &Path, scope: &str, identity: &Value) -> Result<Value> {
    let jobs: &[&str] = match scope {
        "source" => &["source"],
        "full" => &FULL,
        _ => return Err("expected source or full".into()),
    };
    let mut reports = Map::new();
    let mut errors = Vec::new();
    if let Ok(entries) = std::fs::read_dir(driver.join("build/receipts")) {
        for file in entries {
            let file = file.map_err(|e| e.to_string())?;
            let name = file.file_name();
            if !file.file_type().map_err(|e| e.to_string())?.is_file()
                || !jobs
                    .iter()
                    .any(|job| name == std::ffi::OsStr::new(&format!("{job}.json")))
            {
                errors.push(format!("unexpected receipt {}", name.to_string_lossy()));
            }
        }
    }
    for &job in jobs {
        match io::read(&driver.join(format!("build/receipts/{job}.json"))) {
            Err(e) => errors.push(format!("{job} — {e}")),
            Ok(r) => {
                if let Err(e) = validate(driver, job, &r, identity) {
                    errors.push(format!("{job} — {e}"));
                    if &r["identity"] != identity || r["passed"] != false {
                        continue;
                    }
                }
                reports.insert(job.into(), r);
            }
        }
    }
    let mut blockers = Vec::new();
    if errors.is_empty() {
        let selected = &reports[scope]["selection"];
        let space = &selected["space"];
        if scope == "full" {
            let matrix = &reports["matrix"]["selection"];
            let loaded = &reports["loaded"]["selection"];
            if &matrix["space"] != space || &loaded["space"] != space {
                errors.push("jobs select different Cargo inputs".into());
            }
            blockers.push(format!(
                "{} executable configurations remain unexamined. Session execution is unproved.",
                loaded["missing_cells"]
            ));
            blockers.push(format!("Only {} of {} stable requests per profile have decoder certificates. The remaining {} lack them.",
                selected["decoder_requests"].as_array().ok_or("missing requests")?.len(),space["requests"],matrix["unexamined_requests"]));
        } else {
            blockers.push(format!(
                "PR selection omits {}. The stable domain has {} requests per profile.",
                FULL.join(", "),
                space["requests"]
            ));
        }
        for row in selected["builds"].as_array().ok_or("missing inventory")? {
            if row["blockers"].as_object().is_some_and(|m| !m.is_empty()) {
                blockers.push(format!(
                    "{} {} has unresolved operations. See {}.",
                    string(&row["features"]),
                    string(&row["id"]),
                    string(&row["operations"])
                ));
            }
        }
    }
    blockers.extend([
        "Complete refinement and replay across all reachable bodies remain open.".to_owned(),
        "Compiler, dependency, scheduler and wake guarantees remain explicit assumptions."
            .to_owned(),
        "Dynamic Session startup, providers and request execution remain unproved.".to_owned(),
    ]);
    Ok(
        json!({"kind":"rust-driver-ci","schema_version":2,"identity":identity,"scope":scope,"jobs":reports,
        "selected_passed":errors.is_empty(),"whole_driver":if errors.is_empty(){"unproved"}else{"tool-error"},
        "errors":errors,"blockers":blockers,"outcomes":OUTCOMES,"progress_discharged_by_safety":false}),
    )
}

fn string(v: &Value) -> &str {
    v.as_str().unwrap_or("?")
}

pub fn markdown(report: &Value) -> String {
    let scope = string(&report["scope"]);
    let mut out=format!("# Rust driver contract checks\n\nDriver `{}` · Verifier `{}`\n\nSelected {scope} checks **{}**. Whole driver **{}**.\n\n",
        string(&report["identity"]["driver"]),string(&report["identity"]["verifier"]),
        if report["selected_passed"]==true {"passed"} else {"failed"},string(&report["whole_driver"]));
    let jobs = &report["jobs"];
    out.push_str("| Job | Seconds | Budget (s) | Peak process KiB | Minimum free GiB |\n|---|---:|---:|---:|---:|\n");
    for (job, row) in jobs.as_object().into_iter().flatten() {
        if let Some(stages) = row["stages"].as_object() {
            let peak = stages
                .values()
                .filter_map(|s| s["peak_process_kib"].as_u64())
                .max()
                .unwrap_or(0);
            let free = stages
                .values()
                .filter_map(|s| s["minimum_free_bytes"].as_u64())
                .min()
                .unwrap_or(0);
            writeln!(
                out,
                "| {job} | {} | {} | {peak} | {:.2} |",
                row["seconds"],
                row["budget_seconds"],
                free as f64 / 1073741824.
            )
            .unwrap();
        }
    }
    if report["selected_passed"] == true {
        let selection = &jobs[scope]["selection"];
        out.push_str("\n## Operation inventories\n\n| Features | Profile | Roots | Source laws | Pending | Reachable definitions | Reachable instances | Open boundaries | Listing |\n|---|---|---:|---:|---:|---:|---:|---:|---|\n");
        for row in selection["builds"].as_array().into_iter().flatten() {
            writeln!(
                out,
                "| {} | {} | {} | {} | {} | {} | {} | {} | `{}` |",
                string(&row["features"]),
                string(&row["id"]),
                row["roots"],
                row["complete_public_source_laws"],
                row["annotations"]["pending"],
                row["reachable_definitions"],
                row["reachable_instances"],
                row["reachable_boundaries"],
                string(&row["operations"])
            )
            .unwrap();
        }
        writeln!(
            out,
            "\n## Selected dev scalar cases\n\n| Role | {} |\n|---|{}|",
            OUTCOMES.join(" | "),
            ["---:"; 6].join("|")
        )
        .unwrap();
        for role in ["production", "composition", "mutation"] {
            let counts = OUTCOMES.map(|status| {
                selection["scalar"]["cases"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter(|row| row["role"] == role && row["outcome"] == status)
                    .count()
                    .to_string()
            });
            writeln!(out, "| {role} | {} |", counts.join(" | ")).unwrap();
        }
        out.push_str("\nMutation cases require checked counterexamples. Progress remains conditional. See `coverage.json` for the assumptions.\n");
        if scope == "full" {
            let classes = &jobs["matrix"]["selection"]["checked_classes"];
            let b = &jobs["benchmark"]["selection"];
            writeln!(out,"\nDefault decoder replay agreed in both profiles. Checked {} dev and {} release classes. Default dev request progress retains nine omission cycles.\n\nRouting median delta {}%. Warm hits {}. Edited misses {}.",classes["dev"],classes["release"],b["stable"]["runtime"]["median_delta_percent"],b["phases"]["warm"]["hits"],b["phases"]["edit"]["misses"]).unwrap();
            out.push_str("\n## Runtime regressions\n\n| Suite | Passed | Skipped | Filtered |\n|---|---:|---:|---:|\n");
            for (name, r) in jobs["runtime"]["selection"]["tests"]
                .as_object()
                .into_iter()
                .flatten()
            {
                writeln!(
                    out,
                    "| {name} | {} | {} | {} |",
                    r["passed"], r["skipped"], r["filtered"]
                )
                .unwrap();
            }
        }
    }
    out.push_str("\n## Blockers\n\n");
    for field in ["errors", "blockers"] {
        for item in report[field].as_array().into_iter().flatten() {
            writeln!(out, "- {}", string(item)).unwrap();
        }
    }
    out
}
