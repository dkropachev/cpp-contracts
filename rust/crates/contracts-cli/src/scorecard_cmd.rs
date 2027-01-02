//! Live CLI handler for `contracts scorecard` (6-axis verification coverage
//! scorecard, `docs/verification-metrics.md`).

pub(crate) mod limits;
mod paths;
mod replay;

use contracts_boundaries::load_registry;
use contracts_gate::{
    build_scorecard_from_reports, compare_scorecards, render_scorecard_json,
    render_scorecard_markdown, render_scorecard_table, VerificationScorecard,
};
use contracts_schema::{
    atomic_write_text, read_regular_to_string, ContractsConfig, ExitCode, ProjectLanguage,
};
use contracts_sidecar::{
    scanner::scan_files, summarize_spec_richness, ScanOptions, SpecRichnessSummary,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;

use crate::cli::{Cli, OutputFormat, ScorecardArgs};
use crate::{resolve_root, try_load_optional_config};

fn scan_repo_spec_richness(
    root: &Path,
    contracts_dir: Option<&Path>,
    cfg: Option<&ContractsConfig>,
) -> Result<Option<SpecRichnessSummary>, String> {
    let Some(c) = cfg else {
        return Ok(None);
    };
    if c.project.language == ProjectLanguage::Rust {
        // Rust specifications come from the checked compiler inventory.
        return Ok(None);
    }
    let sidecars = scan_files(
        root,
        &ScanOptions {
            source_roots: c.project.source_roots.clone(),
            exclude_prefixes: c.project.exclude_prefixes.clone(),
            paths: Vec::new(),
            sidecar_root: contracts_dir.map(Path::to_path_buf),
        },
    )
    .map_err(|e| format!("failed to scan sidecars for L2 spec richness: {e}"))?;
    if sidecars.is_empty() {
        return Ok(None);
    }
    Ok(Some(summarize_spec_richness(&sidecars)))
}

fn load_boundary_classes(
    root: &Path,
    contracts_dir: Option<&Path>,
    cfg: Option<&ContractsConfig>,
) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let Some(c) = cfg else {
        return map;
    };
    let reg_raw = &c.boundaries.registry;
    if reg_raw.trim().is_empty() {
        return map;
    }
    let base = contracts_dir.unwrap_or(root);
    let reg_path = if Path::new(reg_raw).is_absolute() {
        Path::new(reg_raw).to_path_buf()
    } else {
        let candidate = base.join(reg_raw);
        if candidate.exists() {
            candidate
        } else {
            root.join(reg_raw)
        }
    };
    if let Ok((reg, _)) = load_registry(&reg_path, root, false) {
        for entry in &reg.entries {
            map.insert(
                entry.id.clone(),
                entry.effective_boundary_class().as_str().to_string(),
            );
        }
    }
    map
}

fn read_json_vec(paths: &[std::path::PathBuf], label: &str) -> Result<Vec<Value>, String> {
    let mut out = Vec::with_capacity(paths.len());
    for path in paths {
        let raw = read_regular_to_string(path)
            .map_err(|e| format!("failed to read {label} `{}`: {e}", path.display()))?;
        let val: Value = serde_json::from_str(&raw)
            .map_err(|e| format!("invalid {label} JSON in `{}`: {e}", path.display()))?;
        out.push(val);
    }
    Ok(out)
}

fn load_baseline(path: &Path, rust: bool) -> Result<VerificationScorecard, String> {
    let raw = read_regular_to_string(path)
        .map_err(|e| format!("failed to read baseline `{}`: {e}", path.display()))?;
    let mut value: Value = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid baseline JSON: {e}"))?;
    let inner = value.get_mut("scorecard").map(Value::take).unwrap_or(value);
    let mut base: VerificationScorecard = serde_json::from_value(inner)
        .map_err(|e| format!("invalid baseline scorecard JSON: {e}"))?;
    if rust {
        contracts_gate::scorecard::rust::validate_baseline(&mut base)
            .map_err(|e| format!("invalid Rust baseline `{}`: {e}", path.display()))?;
    }
    Ok(base)
}

#[derive(Default)]
struct Diagnostics {
    failures: Vec<String>,
    dependency_failures: Vec<Value>,
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &ScorecardArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    // Keep all earlier policy failures even when a later replay or aggregation
    // error prevents rendering a scorecard.
    let mut diagnostics = Diagnostics::default();
    let mut messages = Vec::new();
    let code = run_checked(cli, args, out, &mut messages, &mut diagnostics);
    for failure in diagnostics.failures {
        let _ = writeln!(messages, "contracts scorecard: {failure}");
    }
    if !messages.is_empty() {
        if args.format.unwrap_or(cli.format) == OutputFormat::Json {
            let report = json!({
                "command": "scorecard",
                "exit_code": code.as_i32(),
                "reasons": String::from_utf8_lossy(&messages).lines().collect::<Vec<_>>(),
                "dependency_failures": diagnostics.dependency_failures,
            });
            let _ = writeln!(err, "{report}");
        } else {
            let _ = err.write_all(&messages);
        }
    }
    code
}

fn run_checked(
    cli: &Cli,
    args: &ScorecardArgs,
    out: &mut impl Write,
    err: &mut impl Write,
    diagnostics: &mut Diagnostics,
) -> ExitCode {
    let fmt = args.format.unwrap_or(cli.format);
    if args.compact_rust_baseline && fmt != OutputFormat::Json {
        let _ = writeln!(
            err,
            "contracts scorecard: --compact-rust-baseline requires JSON"
        );
        return ExitCode::ToolOrIntegrityError;
    }
    if args.fail_on_regression && args.baseline.is_none() {
        let _ = writeln!(
            err,
            "contracts scorecard: --fail-on-regression requires --baseline"
        );
        return ExitCode::ToolOrIntegrityError;
    }
    if args.verify.is_empty() {
        let _ = writeln!(
            err,
            "contracts scorecard: at least one --verify report is required"
        );
        return ExitCode::ToolOrIntegrityError;
    }
    if let Err(e) = paths::check(cli, args) {
        let _ = writeln!(err, "contracts scorecard: {e}");
        return ExitCode::ToolOrIntegrityError;
    }
    let verify_vals = match read_json_vec(&args.verify, "verify report") {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
    if verify_vals.iter().any(|report| {
        report["kind"] == "rust-verification-bundle" && report.get("dep_reports").is_some()
    }) {
        let _ = writeln!(err, "contracts scorecard: supply Rust dependency reports separately with --dep-verify for compiler replay");
        return ExitCode::ToolOrIntegrityError;
    }
    let budget_vals = match read_json_vec(&args.budget, "budget report") {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let vc_benchmark_val: Option<Value> = match &args.vc_benchmark {
        Some(path) => {
            let raw = match read_regular_to_string(path) {
                Ok(s) => s,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts scorecard: failed to read vc-benchmark report `{}`: {e}",
                        path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            match serde_json::from_str(&raw) {
                Ok(v) => Some(v),
                Err(e) => {
                    let _ = writeln!(err, "contracts scorecard: invalid vc-benchmark JSON: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
        None => None,
    };

    let matrix_val: Option<Value> = if args.matrix.is_empty() {
        None
    } else if args.matrix.len() == 1 {
        let path = &args.matrix[0];
        let raw = match read_regular_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts scorecard: failed to read matrix report `{}`: {e}",
                    path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        };
        match serde_json::from_str(&raw) {
            Ok(v) => Some(v),
            Err(e) => {
                let _ = writeln!(err, "contracts scorecard: invalid matrix JSON: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    } else {
        let receipts = match read_json_vec(&args.matrix, "matrix report") {
            Ok(v) => v,
            Err(e) => {
                let _ = writeln!(err, "contracts scorecard: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        };
        Some(json!({
            "kind": "rust-m2-matrix-bundle",
            "receipts": receipts,
        }))
    };

    let mut project_name = args.project.clone();
    let mut language = args.lang.clone();
    let mut spec_richness = None;
    let mut boundary_classes = BTreeMap::new();
    let mut rust_project = false;

    if let Ok(root) = resolve_root(cli) {
        match try_load_optional_config(cli, &root) {
            Ok(Some(cfg)) => {
                rust_project = cfg.project.language == ProjectLanguage::Rust;
                boundary_classes =
                    load_boundary_classes(&root, cli.contracts_dir.as_deref(), Some(&cfg));
                if !args.no_sidecar_scan {
                    if project_name.is_none() {
                        project_name = Some(cfg.project.name.clone());
                    }
                    if language.is_none() {
                        language = Some(cfg.project.language.to_string());
                    }
                    match scan_repo_spec_richness(&root, cli.contracts_dir.as_deref(), Some(&cfg)) {
                        Ok(sr) => spec_richness = sr,
                        Err(e) => {
                            let _ = writeln!(err, "contracts scorecard: {e}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                    }
                }
            }
            Ok(None) => {}
            Err(e) => {
                if !args.no_sidecar_scan {
                    let _ = writeln!(err, "contracts scorecard: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
    }

    let is_rust_reports = verify_vals
        .iter()
        .all(|v| v.get("kind").and_then(Value::as_str) == Some("contracts-verification-report"));
    let mut verify_val: Value = if is_rust_reports {
        // Only the CLI assembles a bundle. Never consume embedded dependency
        // or budget rows from a source file that bypasses replay.
        let mut bundle = json!({
            "kind": "rust-verification-bundle",
            "boundary_classes": boundary_classes,
        });
        bundle["reports"] = Value::Array(verify_vals);
        bundle["budgets"] = Value::Array(budget_vals);
        bundle
    } else if verify_vals.len() == 1
        && verify_vals[0]["kind"] != "rust-verification-bundle"
    {
        verify_vals.into_iter().next().unwrap()
    } else {
        let _ = writeln!(err, "contracts scorecard: supply one native --verify report per profile");
        return ExitCode::ToolOrIntegrityError;
    };

    // Validate the comparison input before launching costly builds. Keep
    // exactly the checked value even if the file changes during replay.
    let baseline = match args.baseline.as_deref().map(|path| load_baseline(path, is_rust_reports)) {
        Some(Ok(value)) => Some(value),
        Some(Err(e)) => {
            let _ = writeln!(err, "contracts scorecard: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
        None => None,
    };

    let limits = match args.rust_limits.as_deref().map(limits::load).transpose() {
        Ok(limits) => limits,
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: invalid Rust limits: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let mut budget_checks = BTreeMap::new();
    let rust_matrix = matrix_val.as_ref().is_some_and(|m| {
        matches!(
            m["kind"].as_str(),
            Some("rust-m2-matrix-bundle" | "rust-m2-artifact-accounting-receipt")
        )
    });
    if is_rust_reports
        || rust_project
        || !args.dep_verify.is_empty()
        || args.compact_rust_baseline
        || args.rust_target_dir.is_some()
        || limits.is_some()
        || rust_matrix
    {
        match replay::check(cli, &mut verify_val, args, matrix_val.as_ref(), diagnostics) {
            Ok(budgets) if args.rust_cache_report.is_some() => {
                verify_val["budgets"] = json!(budgets.values().collect::<Vec<_>>());
                budget_checks.extend(budgets.into_iter().map(|(name, b)| (name, b.checks)));
            }
            Ok(_) => (),
            Err(e) => {
                let _ = writeln!(err, "contracts scorecard: Rust replay failed: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    }

    let mut card = match build_scorecard_from_reports(
        &verify_val,
        matrix_val.as_ref(),
        vc_benchmark_val.as_ref(),
        spec_richness,
        project_name,
        language,
    ) {
        Ok(c) => c,
        Err(e @ contracts_gate::GateError::FailedRustDependencyProofs(_)) => {
            let _ = writeln!(err, "contracts scorecard: {e}");
            return ExitCode::GateFailed;
        }
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let failures = &mut diagnostics.failures;
    if !diagnostics.dependency_failures.is_empty() {
        return ExitCode::GateFailed;
    }
    if args.rust_cache_report.is_some() {
        card.integrity.replay_equivalent = Some(true);
        card.fingerprint.clear();
        card.fingerprint = match contracts_schema::canonical_json_sha256(&card) {
            Ok(digest) => digest,
            Err(e) => {
                let _ = writeln!(err, "contracts scorecard: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        };
    }

    let comparison = baseline.as_ref().map(|base| compare_scorecards(&card, base));

    let checks = limits
        .as_ref()
        .map(|limits| limits::evaluate(&card.rust_profiles, limits));
    if let Some(rows) = &checks {
        if rows.is_empty() {
            failures.push("no Rust profile or build evidence for limits".into());
        }
        failures.extend(rows.iter().filter_map(limits::Check::failure));
    }
    if args.require_rust_complete {
        failures.extend(limits::release_failures(&card));
    }
    let regression = comparison
        .as_ref()
        .filter(|cmp| args.fail_on_regression && !cmp.passed);
    if let Some(cmp) = regression {
        failures.extend(cmp.regressions.iter().cloned());
    }
    let failed = regression.is_some() || !failures.is_empty();
    let card = if args.compact_rust_baseline {
        // A regular scorecard can explain a policy failure. A comparison
        // baseline must never be published from a failed run.
        if failed {
            return ExitCode::GateFailed;
        }
        match contracts_gate::scorecard::rust::compact_baseline(card) {
            Ok(card) => card,
            Err(e) => {
                let _ = writeln!(err, "contracts scorecard: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    } else {
        card
    };
    let mut rendered = match fmt {
        OutputFormat::Json if checks.is_some() => {
            let mut report = json!({"scorecard":card, "limit_checks": checks});
            if let Some(cmp) = &comparison {
                report["comparison"] = json!(cmp);
            }
            if !budget_checks.is_empty() {
                report["budget_checks"] = json!(budget_checks);
            }
            match contracts_schema::to_pretty_canonical_json_string(&report) {
                Ok(s) => s,
                Err(e) => {
                    let _ = writeln!(err, "contracts scorecard: JSON serialization failed: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
        OutputFormat::Json => match render_scorecard_json(&card, comparison.as_ref()) {
            Ok(s) => s,
            Err(e) => {
                let _ = writeln!(err, "contracts scorecard: JSON serialization failed: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
        OutputFormat::Markdown => render_scorecard_markdown(&card, comparison.as_ref()),
        OutputFormat::Human | OutputFormat::Table => {
            render_scorecard_table(&card, comparison.as_ref())
        }
        OutputFormat::Sarif => {
            let _ = writeln!(
                err,
                "contracts scorecard: sarif format is not supported (use markdown, json, or table)"
            );
            return ExitCode::ToolOrIntegrityError;
        }
    };

    if !matches!(fmt, OutputFormat::Json) {
        if let Some(rows) = checks {
            rendered.push_str("\nRust absolute limits\n\n");
            for row in rows {
                rendered.push_str(&format!("- {}\n", row.description()));
            }
        }
    }
    if let Some(ref dest) = args.output {
        if let Err(e) = atomic_write_text(dest, &rendered) {
            let _ = writeln!(
                err,
                "contracts scorecard: failed to write `{}`: {e}",
                dest.display()
            );
            return ExitCode::ToolOrIntegrityError;
        }
    }
    if let Err(e) = write!(out, "{rendered}") {
        let _ = writeln!(err, "contracts scorecard: write failed: {e}");
        return ExitCode::ToolOrIntegrityError;
    }

    if failed {
        ExitCode::GateFailed
    } else {
        ExitCode::Pass
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn regression_requires_a_baseline_before_writing_output() {
        let root = tempfile::tempdir().unwrap();
        let dest = root.path().join("scorecard.json");
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = crate::run_with_io(
            [
                "contracts",
                "scorecard",
                "--verify",
                "unused.json",
                "--fail-on-regression",
                "--output",
                dest.to_str().unwrap(),
                "--format",
                "json",
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, ExitCode::ToolOrIntegrityError);
        let diagnostics: Value = serde_json::from_slice(&err).unwrap();
        assert!(diagnostics["reasons"][0]
            .as_str()
            .unwrap()
            .contains("requires --baseline"));
        assert!(out.is_empty());
        assert!(!dest.exists());
    }

    #[test]
    fn scorecard_cli_ingests_vc_benchmark_and_gates_refutation_rate_regression() {
        use clap::Parser;
        use tempfile::TempDir;

        let tmp = TempDir::new().unwrap();
        let verify_path = tmp.path().join("verify.json");
        let bench_ok_path = tmp.path().join("bench-ok.json");
        let bench_drop_path = tmp.path().join("bench-drop.json");
        let base_path = tmp.path().join("baseline-scorecard.json");

        fs::write(
            &verify_path,
            serde_json::to_string_pretty(&json!({
                "overall_verdict": "conditional",
                "unconditional_proved": false,
                "whole_project_complete": true,
                "progress": { "discharged_by_safety": false, "outcome": "unproved", "premises": [] },
                "profiles": { "c++23-dev": {} },
                "targets": [{ "outcome": "conditional" }]
            }))
            .unwrap(),
        )
        .unwrap();

        use contracts_verify::vc::{discover_clang_driver, VcBenchmarkSuite};
        let Ok(runner) = contracts_antt::AnTTRunner::discover() else {
            assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
            return;
        };
        let report = VcBenchmarkSuite::standard_systems_cpp_suite()
            .run(&discover_clang_driver().unwrap(), Some(&runner))
            .unwrap();
        fs::write(&bench_ok_path, serde_json::to_vec(&report).unwrap()).unwrap();
        let mut drop = report;
        for case in &mut drop.cases[..2] {
            case.buggy_refuted = false;
        }
        drop.buggy_refuted -= 2;
        drop.vc_bug_refutation_rate = drop.buggy_refuted as f64 / drop.total as f64;
        drop.fingerprint.clear();
        drop.fingerprint = contracts_schema::canonical_json_sha256(&drop).unwrap();
        fs::write(&bench_drop_path, serde_json::to_vec(&drop).unwrap()).unwrap();

        let cli_base = Cli::parse_from([
            "contracts",
            "--format",
            "json",
            "scorecard",
            "--verify",
            verify_path.to_str().unwrap(),
            "--vc-benchmark",
            bench_ok_path.to_str().unwrap(),
            "--no-sidecar-scan",
            "--output",
            base_path.to_str().unwrap(),
        ]);
        let crate::cli::Commands::Scorecard(ref args_base) = cli_base.command else {
            panic!("expected Scorecard command");
        };
        let mut out = Vec::new();
        let mut err = Vec::new();
        assert_eq!(run(&cli_base, args_base, &mut out, &mut err), ExitCode::Pass);
        let base_text = String::from_utf8(out).unwrap();
        assert!(base_text.contains("\"vc_bug_refutation_rate\": 1.0"));

        let cli_reg = Cli::parse_from([
            "contracts",
            "--format",
            "markdown",
            "scorecard",
            "--verify",
            verify_path.to_str().unwrap(),
            "--vc-benchmark",
            bench_drop_path.to_str().unwrap(),
            "--baseline",
            base_path.to_str().unwrap(),
            "--fail-on-regression",
            "--no-sidecar-scan",
        ]);
        let crate::cli::Commands::Scorecard(ref args_reg) = cli_reg.command else {
            panic!("expected Scorecard command");
        };
        let mut out2 = Vec::new();
        let mut err2 = Vec::new();
        assert_eq!(
            run(&cli_reg, args_reg, &mut out2, &mut err2),
            ExitCode::GateFailed
        );
        let md_text = String::from_utf8(out2).unwrap();
        assert!(md_text.contains("VC Bug Refutation Rate (`vc_bug_refutation_rate`)"));
        assert!(md_text.contains("vc_bug_refutation_rate regressed"));
    }
}
