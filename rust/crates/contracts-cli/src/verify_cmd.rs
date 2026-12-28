//! `contracts verify` — run dual-kernel AnTT verification across source
//! verification domains (`verification`, `lifetime`, `asynchronous`, `preservation`).

use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_boundaries::load_registry;
use contracts_schema::{
    atomic_write_json, discover_config, load_config, read_regular_to_string,
    to_pretty_canonical_json_string, ExitCode, ProofStatus, RunManager,
};
use contracts_verify::{VerificationEngine, VerificationTarget};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::cli::{Cli, OutputFormat, VerifyArgs};
use crate::container::{
    detect_in_container, plan_container_execution, ContainerPlan, ContainerRuntime, HostProbeEnv,
};
use crate::resolve_root;

pub(crate) fn find_on_path(bin: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

pub(crate) fn resolve_toolchain(
    antt_bin: Option<&Path>,
    antt_core_bin: Option<&Path>,
    antt_root: Option<&Path>,
) -> Result<AnTTToolchain, String> {
    match (antt_bin, antt_core_bin, antt_root) {
        (Some(a), Some(c), Some(r)) => Ok(AnTTToolchain::explicit(
            a.to_path_buf(),
            c.to_path_buf(),
            r.to_path_buf(),
        )),
        _ => {
            let mut tc = AnTTToolchain::discover().map_err(|e| e.to_string())?;
            if let Some(a) = antt_bin {
                tc.antt_bin = a.to_path_buf();
            }
            if let Some(c) = antt_core_bin {
                tc.antt_core_bin = c.to_path_buf();
            }
            if let Some(r) = antt_root {
                tc.antt_root = r.to_path_buf();
            }
            Ok(tc)
        }
    }
}

pub(crate) fn execute_container_plan<W1: Write, W2: Write>(
    plan: &ContainerPlan,
    out: &mut W1,
    err: &mut W2,
) -> Option<ExitCode> {
    match plan {
        ContainerPlan::NativeHost { .. } | ContainerPlan::NativeInContainer { .. } => None,
        ContainerPlan::Unavailable { reason } => {
            let _ = writeln!(err, "contracts: container delegation unavailable: {reason}");
            Some(ExitCode::ToolOrIntegrityError)
        }
        ContainerPlan::Delegate { argv, .. } => {
            if argv.is_empty() {
                let _ = writeln!(err, "contracts: empty container delegation command");
                return Some(ExitCode::ToolOrIntegrityError);
            }
            match Command::new(&argv[0]).args(&argv[1..]).output() {
                Ok(output) => {
                    let _ = out.write_all(&output.stdout);
                    let _ = err.write_all(&output.stderr);
                    let code = output
                        .status
                        .code()
                        .and_then(ExitCode::from_i32)
                        .unwrap_or(ExitCode::ToolOrIntegrityError);
                    Some(code)
                }
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts: failed to execute container runtime `{}`: {e}",
                        argv[0]
                    );
                    Some(ExitCode::ToolOrIntegrityError)
                }
            }
        }
    }
}

pub(crate) fn build_host_probe_env(
    cli: &Cli,
    root: &Path,
    explicit_tools_present: bool,
) -> Result<(HostProbeEnv, Option<contracts_schema::ContractsConfig>), String> {
    let (config_path, loaded_cfg) = match &cli.config {
        Some(explicit) => {
            let cfg = load_config(explicit).map_err(|e| format!("failed to load config: {e}"))?;
            (Some(explicit.clone()), Some(cfg))
        }
        None => match discover_config(root) {
            Ok(found) => {
                let cfg =
                    load_config(&found).map_err(|e| format!("failed to load config: {e}"))?;
                (Some(found), Some(cfg))
            }
            Err(contracts_schema::SchemaError::ConfigNotFound { .. }) => (None, None),
            Err(e) => return Err(format!("config discovery error: {e}")),
        },
    };

    let runtime = if find_on_path("podman").is_some() {
        Some(ContainerRuntime::Podman)
    } else if find_on_path("docker").is_some() {
        Some(ContainerRuntime::Docker)
    } else {
        None
    };

    let host_tools_match =
        explicit_tools_present || AnTTToolchain::discover().is_ok();
    let env = HostProbeEnv {
        in_container: detect_in_container(),
        runtime,
        host_tools_match,
        image: loaded_cfg.as_ref().map(|c| c.toolchain.image.clone()),
        repo_root: root.to_path_buf(),
        config_path,
    };
    Ok((env, loaded_cfg))
}

fn build_delegated_verify_args(cli: &Cli, args: &VerifyArgs) -> Vec<String> {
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
    sub.push("verify".to_string());
    sub.push("--suite".to_string());
    sub.push(args.suite.clone());
    sub.push("--profile".to_string());
    sub.push(args.profile.clone());
    if let Some(ref target) = args.target {
        sub.push("--target".to_string());
        sub.push(target.clone());
    }
    if let Some(ref package) = args.package {
        sub.push("--package".to_string());
        sub.push(package.clone());
    }
    sub
}

fn persist_output<T: serde::Serialize>(
    output_path: &Path,
    root: &Path,
    command: &str,
    artifact_name: &str,
    value: &T,
    exit_code: ExitCode,
) -> Result<(), String> {
    if output_path.extension().and_then(|s| s.to_str()) == Some("json") {
        atomic_write_json(output_path, value).map_err(|e| e.to_string())?;
        return Ok(());
    }
    // When `--output` is beneath `<root>/build/`, create a cryptographically sealed RunManager directory.
    let canonical_root = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let build_dir = canonical_root.join("build");
    let resolved_out = if output_path.is_absolute() {
        output_path.to_path_buf()
    } else {
        canonical_root.join(output_path)
    };
    if resolved_out.starts_with(&build_dir) && resolved_out != build_dir {
        let mut run =
            RunManager::create_at(&resolved_out, &canonical_root, command).map_err(|e| e.to_string())?;
        run.add_artifact(artifact_name, value)
            .map_err(|e| e.to_string())?;
        run.finish(exit_code).map_err(|e| e.to_string())?;
    } else {
        atomic_write_json(&output_path.join(artifact_name), value).map_err(|e| e.to_string())?;
    }
    Ok(())
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &VerifyArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts verify: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let explicit_tools = args.antt_bin.is_some()
        && args.antt_core_bin.is_some()
        && args.antt_root.is_some();

    let (probe_env, loaded_cfg) = match build_host_probe_env(cli, &root, explicit_tools) {
        Ok(pair) => pair,
        Err(msg) => {
            let _ = writeln!(err, "contracts verify: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let sub_args = build_delegated_verify_args(cli, args);
    let plan = plan_container_execution(cli.container, true, &probe_env, &sub_args);
    if let Some(code) = execute_container_plan(&plan, out, err) {
        return code;
    }

    let toolchain = match resolve_toolchain(
        args.antt_bin.as_deref(),
        args.antt_core_bin.as_deref(),
        args.antt_root.as_deref(),
    ) {
        Ok(tc) => tc,
        Err(msg) => {
            let _ = writeln!(err, "contracts verify: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let mut engine = VerificationEngine::new(AnTTRunner::new(toolchain));

    // Load explicit or config-declared `#219` boundary registry if available.
    let boundary_path = args.boundaries.clone().or_else(|| {
        loaded_cfg
            .as_ref()
            .map(|cfg| root.join(&cfg.boundaries.registry))
            .filter(|p| p.is_file())
    });
    if let Some(ref reg_path) = boundary_path {
        match load_registry(reg_path, &root, false) {
            Ok((registry, _)) => {
                engine = engine.with_boundaries(registry, root.clone());
            }
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts verify: failed to load boundary registry `{}`: {e}",
                    reg_path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        }
    }

    let receipt = match &args.spec {
        Some(spec_path) => {
            let text = match read_regular_to_string(spec_path) {
                Ok(t) => t,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts verify: failed to read spec `{}`: {e}",
                        spec_path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let mut targets: Vec<VerificationTarget> = match serde_json::from_str(&text) {
                Ok(t) => t,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts verify: invalid JSON verification spec `{}`: {e}",
                        spec_path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            if let Some(ref filter) = args.target {
                targets.retain(|t| {
                    t.id == *filter
                        || t.qualified_name == *filter
                        || t.id.contains(filter.as_str())
                        || t.qualified_name.contains(filter.as_str())
                });
            }
            match engine.verify_targets(&args.suite, &args.profile, &targets) {
                Ok(r) => r,
                Err(e) => {
                    let _ = writeln!(err, "contracts verify: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
        None => match engine.verify_suite(&args.suite, &args.profile, args.target.as_deref()) {
            Ok(r) => r,
            Err(e) => {
                let _ = writeln!(err, "contracts verify: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
    };

    let exit_code = match receipt.overall_status {
        ProofStatus::Proved | ProofStatus::Conditional => ExitCode::Pass,
        ProofStatus::Violated | ProofStatus::Unproved | ProofStatus::Unsupported => {
            ExitCode::GateFailed
        }
        ProofStatus::ToolError => ExitCode::ToolOrIntegrityError,
    };

    if let Some(ref out_path) = cli.output {
        if let Err(msg) = persist_output(
            out_path,
            &root,
            "verify",
            "verification-report.json",
            &receipt,
            exit_code,
        ) {
            let _ = writeln!(err, "contracts verify: failed to write output: {msg}");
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
                if let Ok(json_text) = receipt.to_canonical_json() {
                    let _ = write!(out, "{json_text}");
                }
            }
            OutputFormat::Markdown => {
                let _ = write!(out, "{}", receipt.to_markdown());
            }
            OutputFormat::Sarif => {
                if let Ok(sarif_text) = to_pretty_canonical_json_string(&receipt.to_sarif()) {
                    let _ = write!(out, "{sarif_text}");
                }
            }
            OutputFormat::Human | OutputFormat::Table => {
                let _ = write!(out, "{}", receipt.to_human_text());
            }
        }
    }

    exit_code
}
