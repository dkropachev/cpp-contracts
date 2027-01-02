//! `contracts mutate` — run systematic negative-control mutation suite and fail
//! closed if ANY mutant survives.

mod edits;
mod rust;

use contracts_antt::AnTTRunner;
use contracts_schema::{atomic_write_json, reject_symlink_ancestors, ExitCode, RunManager};
use contracts_verify::{MutationSuite, VerificationEngine};
use std::io::Write;
use std::path::Path;

use crate::cli::{Cli, MutateArgs, OutputFormat};
use crate::container::{build_container_argv_with_overlay, plan_container_execution, ContainerPlan};
use crate::resolve_root;
use crate::verify_cmd::{
    build_host_probe_env, execute_container_plan, map_path_to_container, normalize_lexical_path,
    resolve_toolchain,
};

/// Build the container-delegated argument vector for `contracts mutate`, mapping
/// workspace-relative `--output` to `/workspace/...` and forwarding `--quiet`.
pub fn build_delegated_mutate_args(
    cli: &Cli,
    args: &MutateArgs,
    repo_root: &Path,
) -> Result<Vec<String>, String> {
    let mut sub = Vec::new();
    let fmt = if args.json {
        OutputFormat::Json
    } else {
        cli.format
    };
    sub.push("--format".to_string());
    sub.push(
        match fmt {
            OutputFormat::Human => "human",
            OutputFormat::Table => "table",
            OutputFormat::Json => "json",
            OutputFormat::Markdown => "markdown",
            OutputFormat::Sarif => "sarif",
        }
        .to_string(),
    );
    if cli.quiet {
        sub.push("--quiet".to_string());
    }
    if let Some(ref out_path) = cli.output {
        sub.push("--output".to_string());
        sub.push(map_path_to_container(out_path, repo_root, "--output")?);
    }
    sub.push("mutate".to_string());
    if args.rust_group.is_some() || args.rust_edits.is_some() {
        if let Some(group) = &args.rust_group {
            sub.extend(["--rust-group".into(), group.clone()]);
        }
        if let Some(path) = &args.rust_edits {
            sub.extend(["--rust-edits".into(), map_path_to_container(path, repo_root, "--rust-edits")?]);
        }
        if let Some(path) = &args.replay {
            sub.extend(["--replay".into(), map_path_to_container(path, repo_root, "--replay")?]);
        }
        return Ok(sub);
    }
    sub.push("--suite".to_string());
    sub.push(args.suite.clone());
    sub.push("--seed".to_string());
    sub.push(args.seed.to_string());
    if let Some(ref target) = args.target {
        sub.push("--target".to_string());
        sub.push(target.clone());
    }
    Ok(sub)
}

fn persist_mutation_output<T: serde::Serialize>(
    output_path: &Path,
    root: &Path,
    value: &T,
    exit_code: ExitCode,
) -> Result<(), String> {
    reject_symlink_ancestors(output_path, None).map_err(|e| e.to_string())?;
    if output_path.extension().and_then(|s| s.to_str()) == Some("json") {
        atomic_write_json(output_path, value).map_err(|e| e.to_string())?;
        return Ok(());
    }
    let canonical_root = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let build_dir = canonical_root.join("build");
    let raw_out = if output_path.is_absolute() {
        output_path.to_path_buf()
    } else {
        canonical_root.join(output_path)
    };
    let resolved_out = normalize_lexical_path(&raw_out)?;
    reject_symlink_ancestors(&resolved_out, None).map_err(|e| e.to_string())?;
    if resolved_out.starts_with(&build_dir) && resolved_out != build_dir {
        let mut run = RunManager::create_at(&resolved_out, &canonical_root, "mutate")
            .map_err(|e| e.to_string())?;
        run.add_artifact("mutation-report.json", value)
            .map_err(|e| e.to_string())?;
        run.finish(exit_code).map_err(|e| e.to_string())?;
    } else {
        atomic_write_json(&resolved_out.join("mutation-report.json"), value)
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &MutateArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts mutate: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let explicit_tools = args.antt_bin.is_some()
        && args.antt_core_bin.is_some()
        && args.antt_root.is_some();

    let (probe_env, _) = match build_host_probe_env(cli, &root, explicit_tools) {
        Ok(pair) => pair,
        Err(msg) => {
            let _ = writeln!(err, "contracts mutate: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let initial_plan = plan_container_execution(cli.container, true, &probe_env, &[]);
    let effective_plan = match initial_plan {
        ContainerPlan::Delegate {
            runtime,
            image,
            reason,
            ..
        } => match build_delegated_mutate_args(cli, args, &root) {
            Ok(mapped_args) => match build_container_argv_with_overlay(
                runtime,
                &image,
                &probe_env.repo_root,
                probe_env.config_path.as_deref(),
                probe_env.contracts_dir.as_deref(),
                &mapped_args,
            ) {
                Ok(argv) => ContainerPlan::Delegate {
                    runtime,
                    image,
                    argv,
                    reason,
                },
                Err(reason) => ContainerPlan::Unavailable { reason },
            },
            Err(reason) => ContainerPlan::Unavailable { reason },
        },
        other => other,
    };
    if let Some(code) = execute_container_plan(&effective_plan, out, err) {
        return code;
    }

    let toolchain = match resolve_toolchain(
        args.antt_bin.as_deref(),
        args.antt_core_bin.as_deref(),
        args.antt_root.as_deref(),
    ) {
        Ok(tc) => tc,
        Err(msg) => {
            let _ = writeln!(err, "contracts mutate: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let control = if let Some(path) = &args.rust_edits {
        Some(edits::run(cli, args, &root, path, &toolchain, out))
    } else {
        args.rust_group.as_ref().map(|group| rust::run(cli, args, &root, group, &toolchain, out))
    };
    if let Some(result) = control {
        return match result {
            Ok(true) => ExitCode::Pass,
            Ok(false) => ExitCode::GateFailed,
            Err(reason) => {
                let _ = writeln!(err, "Rust mutation controls: {reason}");
                ExitCode::ToolOrIntegrityError
            }
        };
    }
    let engine = VerificationEngine::new(AnTTRunner::new(toolchain));
    let suite = MutationSuite::new(args.suite.clone(), args.seed, args.target.clone());
    let report = match suite.run(&engine) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts mutate: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let exit_code = if report.passed {
        ExitCode::Pass
    } else {
        ExitCode::GateFailed
    };

    if let Some(ref out_path) = cli.output {
        if let Err(msg) = persist_mutation_output(out_path, &root, &report, exit_code) {
            let _ = writeln!(err, "contracts mutate: failed to write output: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    }

    let format = if args.json {
        OutputFormat::Json
    } else {
        cli.format
    };

    if !cli.quiet {
        match format {
            OutputFormat::Json => {
                if let Ok(json_text) = report.to_canonical_json() {
                    let _ = write!(out, "{json_text}");
                }
            }
            _ => {
                let _ = write!(out, "{}", report.to_human_text());
            }
        }
    }

    exit_code
}
