//! Live CLI handlers for `contracts bundle export|inspect` and `contracts replay` (`#296`).

use contracts_incremental::{
    export_replay_bundle_from_run, inspect_replay_bundle, replay_bundle, IncrementalError,
    ReplayOptions,
};
use contracts_schema::{
    load_config, reject_symlink_ancestors, to_pretty_canonical_json_string, ExitCode,
    CONFIG_FILENAME,
};
use std::fs;
use std::io::Write;

use crate::cli::{BundleArgs, BundleCommand, Cli, OutputFormat, ReplayArgs};

pub fn run_bundle<W1: Write, W2: Write>(
    cli: &Cli,
    args: &BundleArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    match &args.command {
        BundleCommand::Export { run, out: out_dir, format } => {
            let fmt = format.unwrap_or(cli.format);
            let source_override = cli.root.as_deref();
            match export_replay_bundle_from_run(run, out_dir, source_override) {
                Ok(manifest) => {
                    match fmt {
                        OutputFormat::Json => {
                            if let Ok(s) = to_pretty_canonical_json_string(&manifest) {
                                let _ = write!(out, "{s}");
                            }
                        }
                        _ => {
                            let _ = writeln!(
                                out,
                                "Exported replay bundle to `{}`",
                                out_dir.display()
                            );
                            let _ = writeln!(out, "  Bundle SHA-256:  {}", manifest.bundle_sha256);
                            let _ = writeln!(out, "  Proof Scope:     {}", manifest.proof_scope);
                            let _ = writeln!(out, "  Overall Verdict: {}", manifest.overall_verdict);
                            let _ = writeln!(out, "  Pinned Files:    {}", manifest.files.len());
                            let _ = writeln!(out, "  Targets:         {}", manifest.targets.len());
                            let _ = writeln!(
                                out,
                                "  Progress Discharged By Safety: {}",
                                manifest.progress.discharged_by_safety
                            );
                        }
                    }
                    ExitCode::Pass
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts bundle export failed: {e}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }
        BundleCommand::Inspect { bundle, format } => {
            let fmt = format.unwrap_or(cli.format);
            match inspect_replay_bundle(bundle) {
                Ok(info) => {
                    match fmt {
                        OutputFormat::Json => {
                            if let Ok(s) = to_pretty_canonical_json_string(&info) {
                                let _ = write!(out, "{s}");
                            }
                        }
                        _ => {
                            let _ = writeln!(out, "Replay Bundle Inspection: {}", info.bundle_path);
                            let _ = writeln!(out, "  Schema Version:  {}", info.schema_version);
                            let _ = writeln!(out, "  Kind:            {}", info.kind);
                            let _ = writeln!(out, "  Bundle SHA-256:  {}", info.bundle_sha256);
                            let _ = writeln!(out, "  Proof Scope:     {}", info.proof_scope);
                            let _ = writeln!(out, "  Strategy:        {}", info.strategy);
                            let _ = writeln!(out, "  Overall Verdict: {}", info.overall_verdict);
                            let _ = writeln!(
                                out,
                                "  Progress Discharged By Safety: {}",
                                info.progress_discharged_by_safety
                            );
                            let _ = writeln!(
                                out,
                                "  Profiles ({}):    {}",
                                info.profile_ids.len(),
                                info.profile_ids.join(", ")
                            );
                            let _ = writeln!(
                                out,
                                "  Targets:         {} (cache_hits={}, cache_misses={})",
                                info.target_count, info.cache_hits, info.cache_misses
                            );
                            let _ = writeln!(out, "  Pinned Files:    {}", info.pinned_file_count);
                            let _ = writeln!(
                                out,
                                "  Boundaries:      {} (sha256={})",
                                info.boundary_entry_count, info.boundary_registry_sha256
                            );
                        }
                    }
                    ExitCode::Pass
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts bundle inspect failed: {e}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }
    }
}

pub fn run_replay<W1: Write, W2: Write>(
    cli: &Cli,
    args: &ReplayArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let fmt = args.format.unwrap_or(cli.format);
    let mut include_dirs = Vec::new();
    if let Some(ref source_root) = args.verify_against_source {
        if let Err(e) = reject_symlink_ancestors(source_root, None) {
            let _ = writeln!(err, "contracts replay failed: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
        let cfg_path = source_root.join(CONFIG_FILENAME);
        match fs::symlink_metadata(&cfg_path) {
            Ok(_) => match load_config(&cfg_path) {
                Ok(cfg) => {
                    include_dirs = cfg.project.source_roots;
                }
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts replay failed: invalid `{}`: {e}",
                        cfg_path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            },
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts replay failed: cannot stat `{}`: {e}",
                    cfg_path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        }
    }

    let opts = ReplayOptions {
        verify_against_source: args.verify_against_source.clone(),
        strict: args.strict,
        expected_toolkit_digest: None,
        include_dirs,
    };

    match replay_bundle(&args.bundle, &opts) {
        Ok(report) => {
            match fmt {
                OutputFormat::Json => {
                    if let Ok(s) = to_pretty_canonical_json_string(&report) {
                        let _ = write!(out, "{s}");
                    }
                }
                _ => {
                    let _ = writeln!(out, "Replay Verification PASSED: {}", report.bundle_path);
                    let _ = writeln!(out, "  Bundle SHA-256:    {}", report.bundle_sha256);
                    let _ = writeln!(out, "  Proof Scope:       {}", report.proof_scope);
                    let _ = writeln!(out, "  Overall Verdict:   {}", report.overall_verdict);
                    let _ = writeln!(out, "  Verified Files:    {}", report.verified_files);
                    let _ = writeln!(out, "  Verified Profiles: {}", report.verified_profiles);
                    let _ = writeln!(out, "  Verified Targets:  {}", report.verified_targets);
                    let c = &report.evidence_coverage;
                    let _ = writeln!(out, "  Scoped evidence by target");
                    for (label, count) in [
                        ("No scoped evidence", c.no_scoped_evidence),
                        ("Declaration only", c.declaration_only),
                        ("Partial checks", c.partial),
                        ("Source contract only", c.source_only),
                        ("Preservation only", c.preservation_only),
                        ("Source contract and preservation", c.source_and_preservation),
                    ] {
                        let _ = writeln!(out, "    {label:<34} {count}");
                    }
                    let _ = writeln!(
                        out,
                        "  Live Source Check: {}",
                        report.verified_against_source
                    );
                    let _ = writeln!(
                        out,
                        "  Progress Discharged By Safety: {}",
                        report.progress_discharged_by_safety
                    );
                }
            }
            ExitCode::Pass
        }
        Err(e) => {
            let _ = writeln!(err, "contracts replay failed: {e}");
            match e {
                IncrementalError::Replay(_) => ExitCode::GateFailed,
                _ => ExitCode::ToolOrIntegrityError,
            }
        }
    }
}
