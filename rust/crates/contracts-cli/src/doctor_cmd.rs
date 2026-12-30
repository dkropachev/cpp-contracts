//! `contracts doctor [--check-container]` — inspect `contracts.toml`,
//! host tool versions, and `--container auto|always|never` delegation plan.

use contracts_schema::{
    discover_config, load_config, to_pretty_canonical_json_string, ExitCode,
};
use serde::{Deserialize, Serialize};
use std::io::Write;
use std::path::PathBuf;
use std::process::Command;

use crate::cli::{Cli, DoctorArgs, OutputFormat};
use crate::container::{
    detect_in_container, plan_container_execution, ContainerPlan, ContainerRuntime, HostProbeEnv,
};
use crate::resolve_root;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ToolProbe {
    pub name: String,
    pub available: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub version: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DoctorReport {
    pub status: String,
    pub root: String,
    pub config_path: Option<String>,
    pub config_valid: bool,
    pub config_error: Option<String>,
    pub in_container: bool,
    pub container_mode: String,
    pub container_plan: ContainerPlan,
    pub tools: Vec<ToolProbe>,
}

fn find_on_path(bin: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn probe_tool(bin: &str, version_arg: &str) -> ToolProbe {
    let Some(path) = find_on_path(bin) else {
        return ToolProbe {
            name: bin.to_string(),
            available: false,
            path: None,
            version: None,
        };
    };

    let version = Command::new(&path)
        .arg(version_arg)
        .output()
        .ok()
        .and_then(|out| {
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            let combined = if !stdout.trim().is_empty() {
                stdout
            } else {
                stderr
            };
            combined
                .lines()
                .find(|l| !l.trim().is_empty())
                .map(|l| l.trim().to_string())
        });

    ToolProbe {
        name: bin.to_string(),
        available: true,
        path: Some(path.display().to_string()),
        version,
    }
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &DoctorArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts doctor: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    // Inspect contracts.toml
    let (config_path, loaded_cfg, config_error) = match &cli.config {
        Some(explicit) => match load_config(explicit) {
            Ok(cfg) => (Some(explicit.clone()), Some(cfg), None),
            Err(e) => (Some(explicit.clone()), None, Some(e.to_string())),
        },
        None => match discover_config(&root) {
            Ok(found) => match load_config(&found) {
                Ok(cfg) => (Some(found), Some(cfg), None),
                Err(e) => (Some(found), None, Some(e.to_string())),
            },
            Err(contracts_schema::SchemaError::ConfigNotFound { .. }) => (None, None, None),
            Err(e) => (None, None, Some(e.to_string())),
        },
    };

    let tools = vec![
        probe_tool("clang++", "--version"),
        probe_tool("clang-query", "--version"),
        probe_tool("rustc", "--version"),
        probe_tool("cargo", "--version"),
        probe_tool("antt", "--version"),
        probe_tool("antt-core", "--version"),
        probe_tool("podman", "--version"),
        probe_tool("docker", "--version"),
    ];

    let has = |name: &str| tools.iter().any(|t| t.name == name && t.available);
    let runtime = if has("podman") {
        Some(ContainerRuntime::Podman)
    } else if has("docker") {
        Some(ContainerRuntime::Docker)
    } else {
        None
    };

    let host_tools_match = has("clang++") && has("antt") && has("antt-core");
    let in_container = detect_in_container();
    let image = loaded_cfg.as_ref().map(|c| c.toolchain.image.clone());

    let probe_env = HostProbeEnv {
        in_container,
        runtime,
        host_tools_match,
        image,
        repo_root: root.clone(),
        config_path: config_path.clone(),
        contracts_dir: cli.contracts_dir.clone(),
    };

    let preview_args = vec!["doctor".to_string()];
    // When `--check-container` is requested, evaluate as a toolchain-requiring command
    // so users see the real delegation plan for verification commands.
    let container_plan =
        plan_container_execution(cli.container, args.check_container, &probe_env, &preview_args);

    let config_valid = config_error.is_none();
    let container_ok = !matches!(container_plan, ContainerPlan::Unavailable { .. });
    let overall_ok = config_valid && (!args.check_container || container_ok);

    let report = DoctorReport {
        status: if overall_ok { "ok" } else { "degraded" }.to_string(),
        root: root.display().to_string(),
        config_path: config_path.map(|p| p.display().to_string()),
        config_valid,
        config_error,
        in_container,
        container_mode: cli.container.to_string(),
        container_plan,
        tools,
    };

    match cli.format {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(&report) {
                let _ = write!(out, "{s}");
            }
        }
        _ => {
            let _ = writeln!(out, "contracts doctor — status: {}", report.status.to_uppercase());
            let _ = writeln!(out, "  Root:           {}", report.root);
            let _ = writeln!(
                out,
                "  Config:         {}",
                report.config_path.as_deref().unwrap_or("<none discovered>")
            );
            if let Some(ref e) = report.config_error {
                let _ = writeln!(out, "  Config Error:   {e}");
            }
            let _ = writeln!(out, "  In Container:   {}", report.in_container);
            let _ = writeln!(out, "  Container Mode: {}", report.container_mode);
            match &report.container_plan {
                ContainerPlan::NativeHost { reason } => {
                    let _ = writeln!(out, "  Execution Plan: native-host ({reason})");
                }
                ContainerPlan::NativeInContainer { reason } => {
                    let _ = writeln!(out, "  Execution Plan: native-in-container ({reason})");
                }
                ContainerPlan::Delegate {
                    runtime,
                    image,
                    argv,
                    reason,
                } => {
                    let _ = writeln!(
                        out,
                        "  Execution Plan: delegate via {runtime} ({image}) — {reason}"
                    );
                    let _ = writeln!(out, "  Container Argv: {}", argv.join(" "));
                }
                ContainerPlan::Unavailable { reason } => {
                    let _ = writeln!(out, "  Execution Plan: unavailable ({reason})");
                }
            }
            let _ = writeln!(out, "\nHost Toolchain Probes:");
            let _ = writeln!(out, "  {:<14} {:<10} VERSION", "TOOL", "STATUS");
            for t in &report.tools {
                let status = if t.available { "found" } else { "missing" };
                let ver = t.version.as_deref().unwrap_or("-");
                let _ = writeln!(out, "  {:<14} {:<10} {}", t.name, status, ver);
            }
        }
    }

    if !config_valid {
        return ExitCode::ToolOrIntegrityError;
    }
    if args.check_container && !container_ok {
        return ExitCode::ToolOrIntegrityError;
    }
    ExitCode::Pass
}
