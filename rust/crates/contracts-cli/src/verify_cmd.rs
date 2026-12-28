//! `contracts verify` — run dual-kernel AnTT verification across source
//! verification domains (`verification`, `lifetime`, `asynchronous`, `preservation`).

use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_boundaries::load_registry;
use contracts_schema::{
    atomic_write_json, discover_config, load_config, read_regular_to_string,
    reject_symlink_ancestors, to_pretty_canonical_json_string, ExitCode, ProofStatus, RunManager,
};
use contracts_verify::{VerificationEngine, VerificationTarget};
use std::fs;
use std::io::Write;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use crate::cli::{Cli, OutputFormat, VerifyArgs};
use crate::container::{
    build_container_argv, detect_in_container, plan_container_execution, ContainerPlan,
    ContainerRuntime, HostProbeEnv,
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

pub(crate) fn normalize_lexical_path(path: &Path) -> Result<PathBuf, String> {
    let mut out = PathBuf::new();
    let is_abs = path.is_absolute();
    for comp in path.components() {
        match comp {
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::Normal(seg) => out.push(seg),
            Component::ParentDir => {
                if !out.pop() {
                    if !is_abs {
                        return Err(format!(
                            "path `{}` traverses above root via `..`",
                            path.display()
                        ));
                    }
                } else if is_abs && out.as_os_str().is_empty() {
                    out.push("/");
                }
            }
        }
    }
    Ok(out)
}

/// Map a host path into `/workspace/...` for container delegation, failing closed
/// on symlinks or any path outside `repo_root`.
pub fn map_path_to_container(path: &Path, repo_root: &Path, label: &str) -> Result<String, String> {
    reject_symlink_ancestors(repo_root, None)
        .map_err(|e| format!("invalid repo_root for container delegation: {e}"))?;
    let canonical_root = fs::canonicalize(repo_root)
        .map_err(|e| format!("failed to canonicalize repo_root `{}`: {e}", repo_root.display()))?;

    let candidate = if path.is_absolute() {
        path.to_path_buf()
    } else {
        canonical_root.join(path)
    };
    reject_symlink_ancestors(&candidate, None)
        .map_err(|e| format!("{label} path `{}` failed symlink check: {e}", path.display()))?;

    let normalized = if candidate.exists() {
        fs::canonicalize(&candidate)
            .map_err(|e| format!("failed to resolve {label} `{}`: {e}", path.display()))?
    } else {
        normalize_lexical_path(&candidate)?
    };

    let rel = normalized.strip_prefix(&canonical_root).map_err(|_| {
        format!(
            "{label} path `{}` lies outside repository root `{}` and cannot be mapped into `/workspace` for container delegation",
            path.display(),
            canonical_root.display()
        )
    })?;
    let rel_str = rel
        .components()
        .filter_map(|c| match c {
            Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect::<Vec<_>>()
        .join("/");
    if rel_str.is_empty() {
        Ok("/workspace".to_string())
    } else {
        Ok(format!("/workspace/{rel_str}"))
    }
}

/// Build the container-delegated argument vector for `contracts verify`, mapping
/// workspace-relative `--output`, `--spec`, `--boundaries`, and `--manifest-path`
/// to `/workspace/...` and forwarding `--quiet`.
pub fn build_delegated_verify_args(
    cli: &Cli,
    args: &VerifyArgs,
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
    if let Some(ref spec) = args.spec {
        sub.push("--spec".to_string());
        sub.push(map_path_to_container(spec, repo_root, "--spec")?);
    }
    if let Some(ref boundaries) = args.boundaries {
        sub.push("--boundaries".to_string());
        sub.push(map_path_to_container(boundaries, repo_root, "--boundaries")?);
    }
    if let Some(ref manifest) = args.manifest_path {
        sub.push("--manifest-path".to_string());
        sub.push(map_path_to_container(manifest, repo_root, "--manifest-path")?);
    }
    Ok(sub)
}

fn persist_output<T: serde::Serialize>(
    output_path: &Path,
    root: &Path,
    command: &str,
    artifact_name: &str,
    value: &T,
    exit_code: ExitCode,
) -> Result<(), String> {
    reject_symlink_ancestors(output_path, None).map_err(|e| e.to_string())?;
    if output_path.extension().and_then(|s| s.to_str()) == Some("json") {
        atomic_write_json(output_path, value).map_err(|e| e.to_string())?;
        return Ok(());
    }
    // When `--output` is strictly beneath `<root>/build/`, create a cryptographically sealed RunManager directory.
    let canonical_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let build_dir = canonical_root.join("build");
    let raw_out = if output_path.is_absolute() {
        output_path.to_path_buf()
    } else {
        canonical_root.join(output_path)
    };
    let resolved_out = normalize_lexical_path(&raw_out)?;
    reject_symlink_ancestors(&resolved_out, None).map_err(|e| e.to_string())?;
    if resolved_out.starts_with(&build_dir) && resolved_out != build_dir {
        let mut run = RunManager::create_at(&resolved_out, &canonical_root, command)
            .map_err(|e| e.to_string())?;
        run.add_artifact(artifact_name, value)
            .map_err(|e| e.to_string())?;
        run.finish(exit_code).map_err(|e| e.to_string())?;
    } else {
        atomic_write_json(&resolved_out.join(artifact_name), value).map_err(|e| e.to_string())?;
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

    // Determine delegation plan first; only map paths into `/workspace/...` when actually delegating.
    let initial_plan = plan_container_execution(cli.container, true, &probe_env, &[]);
    let effective_plan = match initial_plan {
        ContainerPlan::Delegate {
            runtime,
            image,
            reason,
            ..
        } => match build_delegated_verify_args(cli, args, &root) {
            Ok(mapped_args) => match build_container_argv(
                runtime,
                &image,
                &probe_env.repo_root,
                probe_env.config_path.as_deref(),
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
            let _ = writeln!(err, "contracts verify: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let mut engine = VerificationEngine::new(AnTTRunner::new(toolchain));

    // Load explicit or config-declared `#219` boundary registry, failing closed on symlinks!
    let boundary_path = if let Some(ref explicit) = args.boundaries {
        Some(explicit.clone())
    } else if let Some(ref cfg) = loaded_cfg {
        let candidate = root.join(&cfg.boundaries.registry);
        if let Err(e) = reject_symlink_ancestors(&candidate, None) {
            let _ = writeln!(
                err,
                "contracts verify: config-declared boundary registry `{}` failed symlink check: {e}",
                candidate.display()
            );
            return ExitCode::ToolOrIntegrityError;
        }
        match fs::symlink_metadata(&candidate) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                    let _ = writeln!(
                        err,
                        "contracts verify: config-declared boundary registry `{}` must be a regular non-symlink file",
                        candidate.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
                Some(candidate)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts verify: failed to stat config-declared boundary registry `{}`: {e}",
                    candidate.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        }
    } else {
        None
    };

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
            if targets.is_empty() {
                let _ = writeln!(
                    err,
                    "contracts verify: verification spec `{}` produced zero targets{}",
                    spec_path.display(),
                    args.target
                        .as_deref()
                        .map(|f| format!(" matching `--target {f}`"))
                        .unwrap_or_default()
                );
                return ExitCode::ToolOrIntegrityError;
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
