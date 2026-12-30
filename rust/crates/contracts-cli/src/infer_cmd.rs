//! Live CLI handler for `contracts infer-specs` (`#540`).

use contracts_boundaries::load_registry;
use contracts_schema::{
    discover_config, load_config, strict_contained_path, to_pretty_canonical_json_string, ExitCode,
};
use contracts_sidecar::{
    infer::{infer_specs_in_repo, InferOptions},
    scan_and_parse, ScanOptions,
};
use std::collections::BTreeSet;
use std::io::Write;

use crate::cli::{Cli, InferSpecsArgs, OutputFormat};
use crate::resolve_root;

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &InferSpecsArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts infer-specs: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let config_path = match &cli.config {
        Some(p) => p.clone(),
        None => match discover_config(&root) {
            Ok(p) => p,
            Err(e) => {
                let _ = writeln!(err, "contracts infer-specs: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
    };
    let cfg = match load_config(&config_path) {
        Ok(c) => c,
        Err(e) => {
            let _ = writeln!(err, "contracts infer-specs: failed to load config: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let registry = strict_contained_path(&root, &cfg.boundaries.registry)
        .ok()
        .and_then(|p| load_registry(&p, &root, false).ok())
        .map(|(r, _)| r);

    let (sidecars, _) = match scan_and_parse(
        &root,
        &ScanOptions {
            source_roots: cfg.project.source_roots.clone(),
            exclude_prefixes: cfg.project.exclude_prefixes.clone(),
            paths: args.paths.iter().map(std::path::PathBuf::from).collect(),
            sidecar_root: cli.contracts_dir.clone(),
        },
    ) {
        Ok(res) => res,
        Err(e) => {
            let _ = writeln!(err, "contracts infer-specs: failed to scan sidecars: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let opts = InferOptions {
        write: args.write,
        exclude_paths: args.exclude.iter().cloned().collect::<BTreeSet<_>>(),
    };
    let report = match infer_specs_in_repo(&root, &sidecars, registry.as_ref(), &opts) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts infer-specs: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let fmt = args.format.unwrap_or(cli.format);
    match fmt {
        OutputFormat::Json => match to_pretty_canonical_json_string(&report) {
            Ok(s) => {
                let _ = writeln!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts infer-specs: json error: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
        _ => {
            let mode = if args.write { "written" } else { "dry-run" };
            let _ = writeln!(
                out,
                "contracts infer-specs ({mode}): scanned {} file(s), modified {}, upgraded {} target(s), reverted_lint={}, skipped_uninferrable={}, excluded={}",
                report.files_scanned,
                report.files_modified,
                report.targets_upgraded,
                report.targets_reverted_lint,
                report.targets_skipped_uninferrable,
                report.targets_skipped_excluded,
            );
            let _ = writeln!(
                out,
                "  L2 concrete spec ratio: {:.1}% impl ({}/{}, raw {:.1}% of {}, opaque={}, deleted/ct={}) -> {:.1}% impl ({}/{}, raw {:.1}% of {}, opaque={}, deleted/ct={})",
                report.before.concrete_implementable_pct(),
                report.before.concrete_functional,
                report.before.implementable_targets(),
                report.before.concrete_ratio() * 100.0,
                report.before.total_targets,
                report.before.opaque_placeholder,
                report.before.deleted_compile_time,
                report.after.concrete_implementable_pct(),
                report.after.concrete_functional,
                report.after.implementable_targets(),
                report.after.concrete_ratio() * 100.0,
                report.after.total_targets,
                report.after.opaque_placeholder,
                report.after.deleted_compile_time,
            );
        }
    }

    ExitCode::Pass
}
