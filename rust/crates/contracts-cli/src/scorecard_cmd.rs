//! Live CLI handler for `contracts scorecard` (5-axis verification coverage
//! scorecard, `docs/verification-metrics.md`).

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
        let mut summary = SpecRichnessSummary {
            total_targets: 0,
            concrete_functional: 0,
            opaque_placeholder: 0,
            deleted_compile_time: 0,
            throws_or_decl_only: 0,
            pending: 0,
        };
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

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &ScorecardArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let verify_raw = match read_regular_to_string(&args.verify) {
        Ok(s) => s,
        Err(e) => {
            let _ = writeln!(
                err,
                "contracts scorecard: failed to read verify report `{}`: {e}",
                args.verify.display()
            );
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let verify_val: Value = match serde_json::from_str(&verify_raw) {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(err, "contracts scorecard: invalid verify JSON: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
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
        let mut receipts = Vec::with_capacity(args.matrix.len());
        for path in &args.matrix {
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
            let v: Value = match serde_json::from_str(&raw) {
                Ok(v) => v,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts scorecard: invalid matrix JSON in `{}`: {e}",
                        path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            receipts.push(v);
        }
        Some(json!({
            "kind": "rust-m2-matrix-bundle",
            "receipts": receipts,
        }))
    };

    let mut project_name = args.project.clone();
    let mut language = args.lang.clone();
    let mut spec_richness = None;

    if !args.no_sidecar_scan {
        if let Ok(root) = resolve_root(cli) {
            match try_load_optional_config(cli, &root) {
                Ok(Some(cfg)) => {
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
                Ok(None) => {}
                Err(e) => {
                    let _ = writeln!(err, "contracts scorecard: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
    }

    let card = match build_scorecard_from_reports(
        &verify_val,
        matrix_val.as_ref(),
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
            let base: VerificationScorecard = match serde_json::from_str::<Value>(&raw) {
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
            Some(compare_scorecards(&card, &base))
        }
        None => None,
    };

    let fmt = args.format.unwrap_or(cli.format);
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

    ExitCode::Pass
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
        let mut summary = SpecRichnessSummary {
            total_targets: 0,
            concrete_functional: 0,
            opaque_placeholder: 0,
            deleted_compile_time: 0,
            throws_or_decl_only: 0,
            pending: 0,
        };
        scan_rust_contract_attributes_in_file(src, &mut summary);
        assert_eq!(summary.total_targets, 4);
        assert_eq!(summary.concrete_functional, 2);
        assert_eq!(summary.opaque_placeholder, 1);
        assert_eq!(summary.throws_or_decl_only, 1);
    }
}
