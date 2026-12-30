//! Live CLI handlers for `contracts bundle export|import|inspect` and `contracts replay` (`#296`, `#596`).

use contracts_incremental::{
    export_replay_bundle_from_run_with_options, inspect_replay_bundle, replay_bundle,
    validate_compositional_bundle, CompositionalExportOptions, CompositionalImportOptions,
    ExportedAbiSymbol, IncrementalError, ReplayOptions,
};
use contracts_schema::{
    atomic_write_json, load_config, read_regular_to_string, reject_symlink_ancestors,
    to_pretty_canonical_json_string, ExitCode, CONFIG_FILENAME,
};
use std::fs;
use std::io::Write;

use crate::cli::{BundleArgs, BundleCommand, Cli, OutputFormat, ReplayArgs};

/// Split `<SYM>:<SIG>` on the first single `:` not belonging to a C++ `::` scope operator.
fn parse_expected_symbol_arg(raw: &str) -> Result<(String, String), String> {
    let bytes = raw.as_bytes();
    let mut split_idx = None;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b':' {
            if i + 1 < bytes.len() && bytes[i + 1] == b':' {
                i += 2;
                continue;
            }
            split_idx = Some(i);
            break;
        }
        i += 1;
    }
    let Some(idx) = split_idx else {
        return Err(format!(
            "invalid --expected-symbol `{raw}`: expected `<SYM>:<SIGNATURE>`"
        ));
    };
    let sym = raw[..idx].trim();
    let sig = raw[idx + 1..].trim();
    if sym.is_empty() || sig.is_empty() {
        return Err(format!(
            "invalid --expected-symbol `{raw}`: both symbol name and ABI signature must be non-empty"
        ));
    }
    Ok((sym.to_string(), sig.to_string()))
}

pub fn run_bundle<W1: Write, W2: Write>(
    cli: &Cli,
    args: &BundleArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    match &args.command {
        BundleCommand::Export {
            run,
            out: out_dir,
            abi_exports,
            libraries,
            abi_spec,
            format,
        } => {
            let fmt = format.unwrap_or(cli.format);
            let source_override = cli.root.as_deref();
            let explicit_abi_exports: Vec<ExportedAbiSymbol> = if let Some(spec_path) = abi_spec {
                let raw = match read_regular_to_string(spec_path) {
                    Ok(s) => s,
                    Err(e) => {
                        let _ = writeln!(
                            err,
                            "contracts bundle export failed: cannot read --abi-spec `{}`: {e}",
                            spec_path.display()
                        );
                        return ExitCode::ToolOrIntegrityError;
                    }
                };
                match serde_json::from_str(&raw) {
                    Ok(list) => list,
                    Err(e) => {
                        let _ = writeln!(
                            err,
                            "contracts bundle export failed: invalid --abi-spec JSON `{}`: {e}",
                            spec_path.display()
                        );
                        return ExitCode::ToolOrIntegrityError;
                    }
                }
            } else {
                Vec::new()
            };

            let export_opts = CompositionalExportOptions {
                emit_abi_exports: *abi_exports,
                explicit_abi_exports,
                library_paths: libraries.clone(),
                default_linkage: None,
            };

            match export_replay_bundle_from_run_with_options(
                run,
                out_dir,
                source_override,
                &export_opts,
            ) {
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
                            let _ = writeln!(out, "  Bundle SHA-256:    {}", manifest.bundle_sha256);
                            let _ = writeln!(out, "  Proof Scope:       {}", manifest.proof_scope);
                            let _ =
                                writeln!(out, "  Overall Verdict:   {}", manifest.overall_verdict);
                            let _ = writeln!(out, "  Pinned Files:      {}", manifest.files.len());
                            let _ = writeln!(out, "  Targets:           {}", manifest.targets.len());
                            if !manifest.abi_exports.is_empty()
                                || !manifest.library_artifacts.is_empty()
                            {
                                let _ = writeln!(
                                    out,
                                    "  ABI Exports:       {}",
                                    manifest.abi_exports.len()
                                );
                                let _ = writeln!(
                                    out,
                                    "  Library Artifacts: {}",
                                    manifest.library_artifacts.len()
                                );
                            }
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
        BundleCommand::Import {
            bundle,
            verify_libraries,
            expected_symbols,
            expected_bundle_sha256,
            out: receipt_out,
            format,
        } => {
            let fmt = format.unwrap_or(cli.format);
            let mut parsed_expected = Vec::with_capacity(expected_symbols.len());
            for item in expected_symbols {
                match parse_expected_symbol_arg(item) {
                    Ok(pair) => parsed_expected.push(pair),
                    Err(msg) => {
                        let _ = writeln!(err, "contracts bundle import failed: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                }
            }
            let import_opts = CompositionalImportOptions {
                expected_bundle_sha256: expected_bundle_sha256.clone(),
                verify_libraries: verify_libraries.clone(),
                expected_symbols: parsed_expected,
                verify_against_source: None,
                strict: true,
            };

            match validate_compositional_bundle(bundle, &import_opts) {
                Ok(receipt) => {
                    if let Some(ref out_path) = receipt_out {
                        if let Err(e) = atomic_write_json(out_path, &receipt) {
                            let _ = writeln!(
                                err,
                                "contracts bundle import failed: cannot write receipt `{}`: {e}",
                                out_path.display()
                            );
                            return ExitCode::ToolOrIntegrityError;
                        }
                    }
                    match fmt {
                        OutputFormat::Json => {
                            if let Ok(s) = to_pretty_canonical_json_string(&receipt) {
                                let _ = write!(out, "{s}");
                            }
                        }
                        _ => {
                            let _ = writeln!(
                                out,
                                "Compositional Bundle Import PASSED: {}",
                                receipt.bundle_path
                            );
                            let _ = writeln!(out, "  Bundle SHA-256:        {}", receipt.bundle_sha256);
                            let _ = writeln!(out, "  Receipt SHA-256:       {}", receipt.receipt_sha256);
                            let _ = writeln!(out, "  Overall Verdict:       {}", receipt.overall_verdict);
                            let _ = writeln!(
                                out,
                                "  Unconditional Proved:  {}",
                                receipt.unconditional_proved
                            );
                            let _ = writeln!(
                                out,
                                "  Verified ABI Symbols:  {}",
                                receipt.verified_symbols.len()
                            );
                            let _ = writeln!(
                                out,
                                "  Verified Libraries:    {} (live_verified={})",
                                receipt.verified_libraries.len(),
                                receipt
                                    .verified_libraries
                                    .iter()
                                    .filter(|l| l.live_verified)
                                    .count()
                            );
                            let _ = writeln!(
                                out,
                                "  Residual Boundaries:   {}",
                                if receipt.residual_boundary_ids.is_empty() {
                                    "none".to_string()
                                } else {
                                    receipt.residual_boundary_ids.join(", ")
                                }
                            );
                            let _ = writeln!(
                                out,
                                "  Progress Discharged By Safety: {}",
                                receipt.progress.discharged_by_safety
                            );
                        }
                    }
                    ExitCode::Pass
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts bundle import failed: {e}");
                    match e {
                        IncrementalError::Replay(_) => ExitCode::GateFailed,
                        _ => ExitCode::ToolOrIntegrityError,
                    }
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
                            if info.abi_export_count > 0 || info.library_artifact_count > 0 {
                                let _ = writeln!(
                                    out,
                                    "  ABI Exports:     {}",
                                    info.abi_export_count
                                );
                                let _ = writeln!(
                                    out,
                                    "  Libraries:       {}",
                                    info.library_artifact_count
                                );
                            }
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
        let cfg_base = cli.contracts_dir.as_deref().unwrap_or(source_root.as_path());
        let cfg_path = cfg_base.join(CONFIG_FILENAME);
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
        contracts_dir: cli.contracts_dir.clone(),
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
