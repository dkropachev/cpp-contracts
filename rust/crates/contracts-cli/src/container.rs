//! Safe, testable toolchain container delegation engine (`--container auto|always|never`).

use clap::ValueEnum;
use contracts_schema::{is_safe_container_image, reject_symlink_ancestors};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};

/// Container execution policy selected via `--container`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ContainerMode {
    /// Run natively inside containers or matching hosts; delegate to container otherwise.
    Auto,
    /// Always delegate to the pinned toolchain container (fail closed if unavailable).
    Always,
    /// Never invoke a container runtime; always run natively on the host.
    Never,
}

impl std::fmt::Display for ContainerMode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Auto => f.write_str("auto"),
            Self::Always => f.write_str("always"),
            Self::Never => f.write_str("never"),
        }
    }
}

/// Supported OCI container runtimes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ContainerRuntime {
    Podman,
    Docker,
}

impl ContainerRuntime {
    pub const fn binary(self) -> &'static str {
        match self {
            Self::Podman => "podman",
            Self::Docker => "docker",
        }
    }
}

impl std::fmt::Display for ContainerRuntime {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.binary())
    }
}

/// Observable host environment inputs for container delegation planning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostProbeEnv {
    pub in_container: bool,
    pub runtime: Option<ContainerRuntime>,
    pub host_tools_match: bool,
    pub image: Option<String>,
    pub repo_root: PathBuf,
    pub config_path: Option<PathBuf>,
    pub contracts_dir: Option<PathBuf>,
}

/// Resolution result for `--container auto|always|never`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "strategy", rename_all = "kebab-case")]
pub enum ContainerPlan {
    NativeHost {
        reason: String,
    },
    NativeInContainer {
        reason: String,
    },
    Delegate {
        runtime: ContainerRuntime,
        image: String,
        argv: Vec<String>,
        reason: String,
    },
    Unavailable {
        reason: String,
    },
}

/// Detect whether the current process is already running inside a container.
pub fn detect_in_container() -> bool {
    if std::env::var("CPP_CONTRACTS_IN_CONTAINER")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false)
    {
        return true;
    }
    Path::new("/.dockerenv").exists() || Path::new("/run/.containerenv").exists()
}

fn validate_bind_host_path(path: &Path, label: &str) -> Result<(), String> {
    let s = path.to_string_lossy();
    if s.contains(':') || s.contains('\0') || s.chars().any(char::is_control) {
        return Err(format!(
            "{label} `{}` contains characters forbidden in container bind-mount specs (`:`, NUL, or control chars)",
            path.display()
        ));
    }
    Ok(())
}

/// Construct a hardened, deterministic `podman`/`docker` argument vector.
///
/// Safety invariants enforced fail-closed:
/// - Validates `image` via `is_safe_container_image` (rejects leading `-`, whitespace, control chars).
/// - Never mounts filesystem root `/`.
/// - Rejects symlinked `repo_root` or external `config_path`, and verifies `config_path` is a regular file.
/// - Rejects `:` / NUL / control characters in host bind-mount paths.
/// - Runs with `--rm` and `--network none` (zero implicit network access).
/// - Uses `--userns=keep-id` for Podman so host file ownership is preserved.
/// - Passes `--container never` inside the container to prevent recursive delegation.
pub fn build_container_argv(
    runtime: ContainerRuntime,
    image: &str,
    repo_root: &Path,
    config_path: Option<&Path>,
    subcommand_args: &[String],
) -> Result<Vec<String>, String> {
    build_container_argv_with_overlay(runtime, image, repo_root, config_path, None, subcommand_args)
}

/// Like [`build_container_argv`], also bind-mounting an optional external
/// `--contracts-dir` overlay read-only at `/etc/contracts/overlay:ro` (or mapping
/// it inside `/workspace` when contained within `repo_root`) and forwarding
/// `--contracts-dir` inside the container.
pub fn build_container_argv_with_overlay(
    runtime: ContainerRuntime,
    image: &str,
    repo_root: &Path,
    config_path: Option<&Path>,
    contracts_dir: Option<&Path>,
    subcommand_args: &[String],
) -> Result<Vec<String>, String> {
    if !is_safe_container_image(image) {
        return Err(format!(
            "toolchain container image {image:?} is invalid (must be non-empty, must not start with `-`, and must not contain whitespace or control chars)"
        ));
    }
    if repo_root == Path::new("/") {
        return Err("refusing to mount filesystem root `/` into container".to_string());
    }
    reject_symlink_ancestors(repo_root, None)
        .map_err(|e| format!("invalid repo_root for container mount: {e}"))?;
    let meta = fs::symlink_metadata(repo_root)
        .map_err(|e| format!("repo_root `{}` is not accessible: {e}", repo_root.display()))?;
    if !meta.file_type().is_dir() {
        return Err(format!(
            "repo_root `{}` is not a directory",
            repo_root.display()
        ));
    }
    let canonical_root = fs::canonicalize(repo_root)
        .map_err(|e| format!("failed to resolve repo_root `{}`: {e}", repo_root.display()))?;
    if canonical_root == Path::new("/") {
        return Err("refusing to mount resolved filesystem root `/` into container".to_string());
    }
    validate_bind_host_path(&canonical_root, "repo_root")?;

    let mut argv: Vec<String> = vec![
        runtime.binary().to_string(),
        "run".to_string(),
        "--rm".to_string(),
        "--network".to_string(),
        "none".to_string(),
    ];

    if runtime == ContainerRuntime::Podman {
        argv.push("--userns=keep-id".to_string());
    }

    argv.push("-v".to_string());
    argv.push(format!("{}:/workspace:rw", canonical_root.display()));
    argv.push("-w".to_string());
    argv.push("/workspace".to_string());

    let mut container_config_flag: Option<String> = None;
    if let Some(cfg) = config_path {
        reject_symlink_ancestors(cfg, None)
            .map_err(|e| format!("invalid config path for container mount: {e}"))?;
        let cfg_meta = fs::symlink_metadata(cfg)
            .map_err(|e| format!("config path `{}` is not accessible: {e}", cfg.display()))?;
        if cfg_meta.file_type().is_symlink() || !cfg_meta.file_type().is_file() {
            return Err(format!(
                "config path `{}` must be an existing regular non-symlink file",
                cfg.display()
            ));
        }
        let canonical_cfg = fs::canonicalize(cfg)
            .map_err(|e| format!("failed to resolve config path `{}`: {e}", cfg.display()))?;
        if let Ok(rel) = canonical_cfg.strip_prefix(&canonical_root) {
            container_config_flag = Some(format!("/workspace/{}", rel.display()));
        } else {
            validate_bind_host_path(&canonical_cfg, "config_path")?;
            argv.push("-v".to_string());
            argv.push(format!(
                "{}:/etc/contracts/contracts.toml:ro",
                canonical_cfg.display()
            ));
            container_config_flag = Some("/etc/contracts/contracts.toml".to_string());
        }
    }

    let mut container_overlay_flag: Option<String> = None;
    if let Some(overlay) = contracts_dir {
        reject_symlink_ancestors(overlay, None)
            .map_err(|e| format!("invalid contracts_dir for container mount: {e}"))?;
        let ov_meta = fs::symlink_metadata(overlay)
            .map_err(|e| format!("contracts_dir `{}` is not accessible: {e}", overlay.display()))?;
        if ov_meta.file_type().is_symlink() || !ov_meta.file_type().is_dir() {
            return Err(format!(
                "contracts_dir `{}` must be an existing regular non-symlink directory",
                overlay.display()
            ));
        }
        let canonical_ov = fs::canonicalize(overlay)
            .map_err(|e| format!("failed to resolve contracts_dir `{}`: {e}", overlay.display()))?;
        if canonical_ov == Path::new("/") {
            return Err("refusing to mount filesystem root `/` as contracts_dir".to_string());
        }
        if let Ok(rel) = canonical_ov.strip_prefix(&canonical_root) {
            container_overlay_flag = Some(if rel.as_os_str().is_empty() {
                "/workspace".to_string()
            } else {
                format!("/workspace/{}", rel.display())
            });
        } else {
            validate_bind_host_path(&canonical_ov, "contracts_dir")?;
            argv.push("-v".to_string());
            argv.push(format!(
                "{}:/etc/contracts/overlay:ro",
                canonical_ov.display()
            ));
            container_overlay_flag = Some("/etc/contracts/overlay".to_string());
        }
    }

    argv.push(image.to_string());
    argv.push("contracts".to_string());
    argv.push("--container".to_string());
    argv.push("never".to_string());
    if let Some(cfg_arg) = container_config_flag {
        argv.push("--config".to_string());
        argv.push(cfg_arg);
    }
    if let Some(ov_arg) = container_overlay_flag {
        argv.push("--contracts-dir".to_string());
        argv.push(ov_arg);
    }
    argv.extend(subcommand_args.iter().cloned());

    Ok(argv)
}

/// Evaluate `--container auto|always|never` against the observed host environment.
pub fn plan_container_execution(
    mode: ContainerMode,
    command_needs_toolchain: bool,
    env: &HostProbeEnv,
    subcommand_args: &[String],
) -> ContainerPlan {
    match mode {
        ContainerMode::Never => ContainerPlan::NativeHost {
            reason: "--container never requested native host execution".to_string(),
        },
        ContainerMode::Always => {
            if env.in_container {
                return ContainerPlan::NativeInContainer {
                    reason: "already executing inside a container; skipping nested container launch"
                        .to_string(),
                };
            }
            let Some(runtime) = env.runtime else {
                return ContainerPlan::Unavailable {
                    reason: "--container always requested, but neither `podman` nor `docker` was found on PATH".to_string(),
                };
            };
            let Some(image) = env.image.as_deref().filter(|s| !s.trim().is_empty()) else {
                return ContainerPlan::Unavailable {
                    reason: "--container always requested, but no `[toolchain].image` is configured in contracts.toml".to_string(),
                };
            };
            match build_container_argv_with_overlay(
                runtime,
                image,
                &env.repo_root,
                env.config_path.as_deref(),
                env.contracts_dir.as_deref(),
                subcommand_args,
            ) {
                Ok(argv) => ContainerPlan::Delegate {
                    runtime,
                    image: image.to_string(),
                    argv,
                    reason: "--container always delegates execution to the pinned toolchain image"
                        .to_string(),
                },
                Err(reason) => ContainerPlan::Unavailable { reason },
            }
        }
        ContainerMode::Auto => {
            if env.in_container {
                return ContainerPlan::NativeInContainer {
                    reason: "already executing inside a container; running natively in-process"
                        .to_string(),
                };
            }
            if !command_needs_toolchain {
                return ContainerPlan::NativeHost {
                    reason: "pure-Rust host command runs natively without container delegation"
                        .to_string(),
                };
            }
            if env.host_tools_match {
                return ContainerPlan::NativeHost {
                    reason: "host toolchain binaries (clang++/antt/antt-core) are present; running natively"
                        .to_string(),
                };
            }
            let Some(runtime) = env.runtime else {
                return ContainerPlan::Unavailable {
                    reason: "host proof toolchain is incomplete and neither `podman` nor `docker` is available for --container auto delegation".to_string(),
                };
            };
            let Some(image) = env.image.as_deref().filter(|s| !s.trim().is_empty()) else {
                return ContainerPlan::Unavailable {
                    reason: "host proof toolchain is incomplete and no `[toolchain].image` is configured in contracts.toml".to_string(),
                };
            };
            match build_container_argv_with_overlay(
                runtime,
                image,
                &env.repo_root,
                env.config_path.as_deref(),
                env.contracts_dir.as_deref(),
                subcommand_args,
            ) {
                Ok(argv) => ContainerPlan::Delegate {
                    runtime,
                    image: image.to_string(),
                    argv,
                    reason: "host proof toolchain is incomplete; delegating via --container auto"
                        .to_string(),
                },
                Err(reason) => ContainerPlan::Unavailable { reason },
            }
        }
    }
}
