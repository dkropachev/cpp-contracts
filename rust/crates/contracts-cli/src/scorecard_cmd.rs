//! Live CLI handler for `contracts scorecard` (6-axis verification coverage
//! scorecard, `docs/verification-metrics.md`).

mod limits;
mod replay;

use contracts_boundaries::load_registry;
use contracts_gate::{
    build_scorecard_from_reports, compare_scorecards, render_scorecard_json,
    render_scorecard_markdown, render_scorecard_table, VerificationScorecard,
};
use contracts_schema::{
    atomic_write_text, discover_config, load_config, read_regular_to_string, ContractsConfig,
    ExitCode, ProjectLanguage, SchemaError,
};
use contracts_sidecar::{
    scanner::scan_files, summarize_spec_richness, ScanOptions, SpecRichnessSummary,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;

use crate::cli::{Cli, OutputFormat, ScorecardArgs};
use crate::{resolve_contracts_root, resolve_root};

fn try_load_optional_config(cli: &Cli, root: &Path) -> Result<Option<ContractsConfig>, String> {
    let contracts_root = resolve_contracts_root(cli, root);
    if let Some(ref explicit) = cli.config {
        let cfg = load_config(explicit)
            .map_err(|e| format!("failed to load config `{}`: {e}", explicit.display()))?;
        return Ok(Some(cfg));
    }
    match discover_config(&contracts_root).or_else(|_| discover_config(root)) {
        Ok(path) => {
            let cfg = load_config(&path)
                .map_err(|e| format!("failed to load config `{}`: {e}", path.display()))?;
            Ok(Some(cfg))
        }
        Err(SchemaError::ConfigNotFound { .. }) => Ok(None),
        Err(e) => Err(format!("config discovery failed: {e}")),
    }
}

fn scan_rust_contract_attributes_in_file(text: &str, out: &mut SpecRichnessSummary) {
    let bytes = text.as_bytes();
    let needle = b"#[cpp_contracts_macros::contract(";
    let mut i = 0usize;
    while i + needle.len() <= bytes.len() {
        if &bytes[i..i + needle.len()] == needle {
            let start = i + needle.len();
            let mut depth = 1usize;
            let mut j = start;
            while j < bytes.len() && depth > 0 {
                match bytes[j] {
                    b'(' => depth += 1,
                    b')' => depth -= 1,
                    _ => {}
                }
                j += 1;
            }
            if depth == 0 {
                let body: String = text[start..j - 1]
                    .chars()
                    .filter(|c| !c.is_whitespace())
                    .collect();
                out.total_targets += 1;
                if body == "ensures(true)" {
                    out.opaque_placeholder += 1;
                } else if body == "exits(unwind)" {
                    out.throws_or_decl_only += 1;
                } else {
                    out.concrete_functional += 1;
                }
                if body.contains("provenance(inferred)") {
                    out.provenance.inferred += 1;
                } else if body.contains("provenance(independent)") {
                    out.provenance.independent += 1;
                } else if body.contains("provenance(rfc)") {
                    out.provenance.rfc += 1;
                } else if body.contains("provenance(bug-regression)")
                    || body.contains("provenance(bug_regression)")
                {
                    out.provenance.bug_regression += 1;
                } else {
                    out.provenance.unspecified += 1;
                }
                i = j;
                continue;
            }
        }
        i += 1;
    }
}

fn walk_rust_sources_for_richness(
    root: &Path,
    dir: &Path,
    exclude_prefixes: &[String],
    out: &mut SpecRichnessSummary,
) -> Result<(), String> {
    let meta = fs::symlink_metadata(dir)
        .map_err(|e| format!("failed to stat `{}`: {e}", dir.display()))?;
    if meta.file_type().is_symlink() {
        return Ok(());
    }
    if meta.is_file() {
        if dir.extension().and_then(|e| e.to_str()) == Some("rs") {
            let text = read_regular_to_string(dir)
                .map_err(|e| format!("failed to read `{}`: {e}", dir.display()))?;
            scan_rust_contract_attributes_in_file(&text, out);
        }
        return Ok(());
    }
    if !meta.is_dir() {
        return Ok(());
    }
    let mut entries: Vec<_> = fs::read_dir(dir)
        .map_err(|e| format!("failed to read dir `{}`: {e}", dir.display()))?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .collect();
    entries.sort();
    for entry in entries {
        if let Ok(rel) = entry.strip_prefix(root) {
            let rel_posix = rel.to_string_lossy().replace('\\', "/");
            if exclude_prefixes
                .iter()
                .any(|p| rel_posix == *p || rel_posix.starts_with(&format!("{p}/")))
            {
                continue;
            }
        }
        walk_rust_sources_for_richness(root, &entry, exclude_prefixes, out)?;
    }
    Ok(())
}

fn scan_repo_spec_richness(
    root: &Path,
    contracts_dir: Option<&Path>,
    cfg: Option<&ContractsConfig>,
) -> Result<Option<SpecRichnessSummary>, String> {
    let Some(c) = cfg else {
        return Ok(None);
    };
    if c.project.language == ProjectLanguage::Rust {
        let mut summary = SpecRichnessSummary::default();
        let roots = if c.project.source_roots.is_empty() {
            vec![".".to_string()]
        } else {
            c.project.source_roots.clone()
        };
        for sr in &roots {
            let target = root.join(sr);
            if target.exists() {
                walk_rust_sources_for_richness(
                    root,
                    &target,
                    &c.project.exclude_prefixes,
                    &mut summary,
                )?;
            }
        }
        if summary.total_targets == 0 {
            return Ok(None);
        }
        return Ok(Some(summary));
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

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &ScorecardArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    if args.verify.is_empty() {
        let _ = writeln!(err, "contracts scorecard: at least one --verify report is required");
        return ExitCode::ToolOrIntegrityError;
    }
    let verify_vals = match read_json_vec(&args.verify, "verify report") {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let dep_verify_vals = match read_json_vec(&args.dep_verify, "dep-verify report") {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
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

    if let Some(matrix) = &matrix_val {
        let receipts = match matrix["kind"].as_str() {
            Some("rust-m2-matrix-bundle") => matrix["receipts"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default(),
            Some("rust-m2-artifact-accounting-receipt") => std::slice::from_ref(matrix),
            _ => &[],
        };
        for item in receipts {
            if let Err(e) = crate::exec_cmd::validate_rust_accounting(item) {
                let _ = writeln!(err, "contracts scorecard: invalid artifact accounting: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    }

    let mut project_name = args.project.clone();
    let mut language = args.lang.clone();
    let mut spec_richness = None;
    let mut boundary_classes = BTreeMap::new();

    if let Ok(root) = resolve_root(cli) {
        match try_load_optional_config(cli, &root) {
            Ok(Some(cfg)) => {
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
    let mut verify_val: Value = if is_rust_reports
        && (args.rust_cache_report.is_some()
            || verify_vals.len() > 1
            || !dep_verify_vals.is_empty()
            || !budget_vals.is_empty()
            || !boundary_classes.is_empty())
    {
        json!({
            "kind": "rust-verification-bundle",
            "reports": verify_vals,
            "dep_reports": dep_verify_vals,
            "budgets": budget_vals,
            "boundary_classes": boundary_classes,
        })
    } else if verify_vals.len() == 1 {
        verify_vals.into_iter().next().unwrap()
    } else {
        let _ = writeln!(
            err,
            "contracts scorecard: multiple --verify reports are only supported for Rust `contracts-verification-report` inputs"
        );
        return ExitCode::ToolOrIntegrityError;
    };

    let limits = match args.rust_limits.as_deref().map(limits::load).transpose() {
        Ok(limits) => limits,
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: invalid Rust limits: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let rust = matches!(verify_val["kind"].as_str(), Some("contracts-verification-report" | "rust-verification-bundle"));
    if args.replay_rust
        || args.compact_rust_baseline
        || args.rust_target_dir.is_some()
        || limits.is_some()
        || (args.fail_on_regression && rust)
    {
        match replay::check(
            cli, &verify_val, args.rust_target_dir.as_deref(), args.rust_cache_report.as_deref(),
        ) {
            Ok(budgets) if args.rust_cache_report.is_some() => verify_val["budgets"] = json!(budgets),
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
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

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

    let comparison = match &args.baseline {
        Some(path) => {
            let raw = match read_regular_to_string(path) {
                Ok(s) => s,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts scorecard: failed to read baseline `{}`: {e}",
                        path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let mut base: VerificationScorecard = match serde_json::from_str::<Value>(&raw) {
                Ok(mut val) => {
                    let inner = val.get_mut("scorecard").map(Value::take).unwrap_or(val);
                    match serde_json::from_value(inner) {
                        Ok(b) => b,
                        Err(e) => {
                            let _ = writeln!(
                                err,
                                "contracts scorecard: invalid baseline scorecard JSON: {e}"
                            );
                            return ExitCode::ToolOrIntegrityError;
                        }
                    }
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts scorecard: invalid baseline JSON: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            if !card.rust_profiles.is_empty() {
                if let Err(e) = contracts_gate::scorecard::rust::validate_baseline(&mut base) {
                    let _ = writeln!(err, "contracts scorecard: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
            Some(compare_scorecards(&card, &base))
        }
        None => None,
    };

    let fmt = args.format.unwrap_or(cli.format);
    let card = if args.compact_rust_baseline {
        if !matches!(fmt, OutputFormat::Json) {
            let _ = writeln!(err, "contracts scorecard: --compact-rust-baseline requires JSON");
            return ExitCode::ToolOrIntegrityError;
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
    let rendered = match fmt {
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

    let mut failed = false;
    if let Some(limits) = &limits {
        for reason in limits::failures(&card.rust_profiles, limits) {
            let _ = writeln!(err, "contracts scorecard: {reason}");
            failed = true;
        }
    }
    if args.fail_on_regression {
        if let Some(ref cmp) = comparison {
            if !cmp.passed {
                return ExitCode::GateFailed;
            }
        } else {
            let _ = writeln!(
                err,
                "contracts scorecard: --fail-on-regression requires --baseline"
            );
            return ExitCode::ToolOrIntegrityError;
        }
    }

    if failed { ExitCode::GateFailed } else { ExitCode::Pass }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_attribute_scanner_classifies_functional_exit_only_and_unwind() {
        let src = r#"
#[cpp_contracts_macros::contract(ensures(result >= 0))]
fn f1() -> i32 { 1 }

#[cpp_contracts_macros::contract(ensures(true))]
fn f2() {}

#[cpp_contracts_macros::contract(exits(unwind))]
fn f3() { panic!(); }

#[cpp_contracts_macros::contract(
    requires(n > 0),
    decreases(n)
)]
fn f4(n: usize) -> usize { n }
"#;
        let mut summary = SpecRichnessSummary::default();
        scan_rust_contract_attributes_in_file(src, &mut summary);
        assert_eq!(summary.total_targets, 4);
        assert_eq!(summary.concrete_functional, 2);
        assert_eq!(summary.opaque_placeholder, 1);
        assert_eq!(summary.throws_or_decl_only, 1);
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
