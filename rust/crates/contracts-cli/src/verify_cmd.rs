//! `contracts verify` — run dual-kernel AnTT verification across source
//! verification domains (`verification`, `lifetime`, `asynchronous`, `preservation`).

pub(crate) mod library_inventory;
pub(crate) mod rust_checks;

use contracts_antt::{embedded_manifest_sha256, AnTTRunner, AnTTToolchain};
use contracts_boundaries::load_registry;
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, verify_driver_toolchain_match,
    verify_toolchain, DriverConfig, DriverMode, PinnedDriver, RustTargetKind, PINNED_NIGHTLY,
};
use contracts_incremental::{
    evaluate_incremental_only_budget, peak_rss_kib, BudgetThresholds, PhaseTelemetry,
};
use contracts_schema::{
    atomic_write_json, discover_config, load_config, read_regular_to_string,
    reject_symlink_ancestors, canonical_json_sha256, sha256_file, to_pretty_canonical_json_string,
    ContractsConfig, ExitCode, ProofStatus, RunManager,
};
use contracts_verify::{
    rust_mir::source::{verify_dep_extraction_verdicts, verify_rust_extraction_verdicts},
    RustMirProofCache, VerificationEngine,
    VerificationReceipt, VerificationTarget,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crate::cli::{Cli, OutputFormat, VerifyArgs};
use crate::container::{
    build_container_argv_with_overlay, detect_in_container, plan_container_execution,
    ContainerPlan, ContainerRuntime, HostProbeEnv,
};
use crate::{resolve_contracts_root, resolve_root};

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
    let contracts_root = resolve_contracts_root(cli, root);
    let (config_path, loaded_cfg) = match &cli.config {
        Some(explicit) => {
            let cfg = load_config(explicit).map_err(|e| format!("failed to load config: {e}"))?;
            (Some(explicit.clone()), Some(cfg))
        }
        None => match discover_config(&contracts_root).or_else(|_| discover_config(root)) {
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
        contracts_dir: cli.contracts_dir.clone(),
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
    if let Some(group) = &args.dependency_group {
        sub.push("--dependency-group".to_string());
        sub.push(group.clone());
    } else {
        sub.push("--profile".to_string());
        sub.push(args.profile.clone());
    }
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
    if let Some(ref driver_bin) = args.driver_bin {
        sub.push("--driver-bin".to_string());
        sub.push(map_path_to_container(driver_bin, repo_root, "--driver-bin")?);
    }
    if let Some(path) = &args.library_inventory {
        sub.push("--library-inventory".into());
        sub.push(map_path_to_container(
            path,
            repo_root,
            "--library-inventory",
        )?);
    }
    if args.require_progress {
        sub.push("--require-progress".to_string());
    }
    if args.check_error_sources {
        sub.push("--check-error-sources".into());
    }
    if args.deny_anti_masking {
        sub.push("--deny-anti-masking".into());
    }
    if args.cargo_check {
        sub.push("--cargo-check".to_string());
    }
    if args.require_specializations {
        sub.push("--require-specializations".to_string());
    }
    if args.require_memory {
        sub.push("--require-memory".to_string());
    }
    if args.require_closed_calls {
        sub.push("--require-closed-calls".to_string());
    }
    if args.include_proc_macros {
        sub.push("--include-proc-macros".to_string());
    }
    if args.bins {
        sub.push("--bins".to_string());
    }
    if args.examples {
        sub.push("--examples".to_string());
    }
    if args.benches {
        sub.push("--benches".to_string());
    }
    if args.all_targets {
        sub.push("--all-targets".to_string());
    }
    if !args.cfg.is_empty() {
        sub.push("--cfg".to_string());
        sub.push(args.cfg.join(","));
    }
    if !args.features.is_empty() {
        sub.push("--features".to_string());
        sub.push(args.features.join(","));
    }
    if args.no_default_features {
        sub.push("--no-default-features".to_string());
    }
    if args.feature_plan {
        sub.push("--feature-plan".to_string());
    }
    if let Some(ref shard) = args.shard {
        sub.push("--shard".to_string());
        sub.push(shard.clone());
    }
    if !args.verify_dep.is_empty() {
        sub.push("--verify-dep".to_string());
        sub.push(args.verify_dep.join(","));
    }
    if let Some(ref td) = args.target_dir {
        sub.push("--target-dir".to_string());
        sub.push(map_path_to_container(td, repo_root, "--target-dir")?);
    }
    if let Some(ref cd) = args.cache_dir {
        sub.push("--cache-dir".to_string());
        sub.push(map_path_to_container(cd, repo_root, "--cache-dir")?);
    }
    if let Some(path) = &args.cache_trace {
        sub.push("--cache-trace".into());
        sub.push(map_path_to_container(path, repo_root, "--cache-trace")?);
    }
    if args.enforce_budget {
        sub.push("--enforce-budget".into());
    }
    if args.no_cache {
        sub.push("--no-cache".to_string());
    }
    if let Some(ref br) = args.budget_report {
        sub.push("--budget-report".to_string());
        sub.push(map_path_to_container(br, repo_root, "--budget-report")?);
    }
    Ok(sub)
}

pub(crate) fn resolve_rust_driver_binary(
    explicit: Option<&Path>,
    root: &Path,
) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        return Ok(p.to_path_buf());
    }
    if let Ok(env_path) = std::env::var("CPP_CONTRACTS_DRIVER_BIN") {
        let trimmed = env_path.trim();
        if !trimmed.is_empty() {
            return Ok(PathBuf::from(trimmed));
        }
    }
    if let Some(on_path) = find_on_path("cpp-contracts-rustc-driver") {
        return Ok(on_path);
    }
    let in_root = root.join("rust/driver/target/debug/cpp-contracts-rustc-driver");
    if in_root.is_file() {
        return Ok(in_root);
    }
    if let Ok(exe) = std::env::current_exe() {
        // Handle `<workspace>/rust/target/{debug,release}/contracts`.
        if let Some(rust_dir) = exe
            .parent()
            .and_then(Path::parent)
            .and_then(Path::parent)
        {
            let sibling = rust_dir.join("driver/target/debug/cpp-contracts-rustc-driver");
            if sibling.is_file() {
                return Ok(sibling);
            }
        }
    }
    Err(
        "could not locate `cpp-contracts-rustc-driver` (pass `--driver-bin <PATH>`, set `CPP_CONTRACTS_DRIVER_BIN`, or build `rust/driver/Cargo.toml` under `nightly-2026-08-20`)"
            .to_string(),
    )
}

fn resolve_manifest_targets(
    manifest_path: &Path,
    explicit_package: Option<&str>,
    include_proc_macros: bool,
    include_bins: bool,
    include_examples: bool,
    include_benches: bool,
    schedule: Option<&mut BTreeMap<String, usize>>,
) -> Result<Vec<(String, RustTargetKind, Vec<String>)>, String> {
    let out = Command::new("cargo")
        .args(["metadata", "--no-deps", "--format-version", "1", "--manifest-path"])
        .arg(manifest_path)
        .output()
        .map_err(|e| format!("failed to run `cargo metadata`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "`cargo metadata` failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let meta: serde_json::Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("failed to parse `cargo metadata` JSON: {e}"))?;
    let mut selected = Vec::new();
    if let Some(arr) = meta.get("packages").and_then(|v| v.as_array()) {
        for pkg in arr {
            let Some(pkg_name) = pkg.get("name").and_then(|n| n.as_str()) else {
                continue;
            };
            if let Some(wanted) = explicit_package {
                if pkg_name != wanted {
                    continue;
                }
            }
            let Some(targets) = pkg.get("targets").and_then(|t| t.as_array()) else {
                continue;
            };
            let mut pkg_targets = Vec::new();
            for t in targets {
                let Some(tname) = t.get("name").and_then(|n| n.as_str()) else {
                    continue;
                };
                let kinds: Vec<&str> = t
                    .get("kind")
                    .and_then(|k| k.as_array())
                    .map(|ks| ks.iter().filter_map(|v| v.as_str()).collect())
                    .unwrap_or_default();
                let req_feats: Vec<String> = t
                    .get("required-features")
                    .and_then(|rf| rf.as_array())
                    .map(|arr| {
                        arr.iter()
                            .filter_map(|v| v.as_str().map(String::from))
                            .collect()
                    })
                    .unwrap_or_default();
                let is_lib = kinds
                    .iter()
                    .any(|k| matches!(*k, "lib" | "rlib" | "cdylib" | "dylib" | "staticlib"));
                let is_pm = kinds.contains(&"proc-macro");
                let is_bin = kinds.contains(&"bin");
                let is_example = kinds.contains(&"example");
                let is_bench = kinds.contains(&"bench");
                if is_lib || (is_pm && (include_proc_macros || explicit_package.is_some())) {
                    pkg_targets.push((pkg_name.to_string(), RustTargetKind::Lib, req_feats));
                } else if is_bin && include_bins {
                    pkg_targets.push((
                        pkg_name.to_string(),
                        RustTargetKind::Bin(tname.to_string()),
                        req_feats,
                    ));
                } else if is_example && include_examples {
                    pkg_targets.push((
                        pkg_name.to_string(),
                        RustTargetKind::Example(tname.to_string()),
                        req_feats,
                    ));
                } else if is_bench && include_benches {
                    pkg_targets.push((
                        pkg_name.to_string(),
                        RustTargetKind::Bench(tname.to_string()),
                        req_feats,
                    ));
                }
            }
            // If an explicit package defines only bin/example/bench targets (no lib) and no
            // non-lib flag was explicitly passed, fall back to its declared bin/example targets.
            if pkg_targets.is_empty() && explicit_package.is_some() {
                for t in targets {
                    let Some(tname) = t.get("name").and_then(|n| n.as_str()) else {
                        continue;
                    };
                    let kinds: Vec<&str> = t
                        .get("kind")
                        .and_then(|k| k.as_array())
                        .map(|ks| ks.iter().filter_map(|v| v.as_str()).collect())
                        .unwrap_or_default();
                    let req_feats: Vec<String> = t
                        .get("required-features")
                        .and_then(|rf| rf.as_array())
                        .map(|arr| {
                            arr.iter()
                                .filter_map(|v| v.as_str().map(String::from))
                                .collect()
                        })
                        .unwrap_or_default();
                    if kinds.contains(&"bin") {
                        pkg_targets.push((
                            pkg_name.to_string(),
                            RustTargetKind::Bin(tname.to_string()),
                            req_feats,
                        ));
                    } else if kinds.contains(&"example") {
                        pkg_targets.push((
                            pkg_name.to_string(),
                            RustTargetKind::Example(tname.to_string()),
                            req_feats,
                        ));
                    } else if kinds.contains(&"bench") {
                        pkg_targets.push((
                            pkg_name.to_string(),
                            RustTargetKind::Bench(tname.to_string()),
                            req_feats,
                        ));
                    }
                }
            }
            selected.extend(pkg_targets);
        }
    }
    if selected.is_empty() {
        return Err(format!(
            "manifest `{}` defines no matching Cargo targets to verify",
            manifest_path.display()
        ));
    }
    if let Some(order) = schedule {
        *order = schedule::package_order(&meta, &selected);
    }
    Ok(selected)
}

// The installed AnTT tree includes symlinked source files. Bind the bytes
// visible at each mounted path. Never use the path as a substitute digest.
fn library_digest(root: &Path) -> Result<String, String> {
    let mut files = BTreeMap::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for item in fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let item = item.map_err(|e| e.to_string())?;
            let path = item.path();
            if item.file_type().map_err(|e| e.to_string())?.is_dir() {
                pending.push(path);
            } else {
                let file = fs::canonicalize(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                let digest = sha256_file(&file).map_err(|e| e.to_string())?;
                files.insert(path.strip_prefix(root).unwrap().to_owned(), digest);
            }
        }
    }
    if files.is_empty() {
        return Err(format!("empty AnTT library at {}", root.display()));
    }
    canonical_json_sha256(&files).map_err(|e| e.to_string())
}

fn compute_toolchain_digest(
    pinned: &PinnedDriver,
    rustc_version: &str,
    toolchain: &AnTTToolchain,
) -> Result<String, String> {
    let verifier = std::env::current_exe().map_err(|e| e.to_string())?;
    canonical_json_sha256(&(
        sha256_file(&verifier).map_err(|e| e.to_string())?,
        &pinned.sha256,
        rustc_version,
        toolchain.probe_tool_identity().map_err(|e| e.to_string())?,
        toolchain.std_lib_dir(),
        library_digest(&toolchain.std_lib_dir())?,
        embedded_manifest_sha256(),
    )).map_err(|e| e.to_string())
}

fn dir_is_writable(dir: &Path) -> bool {
    if fs::create_dir_all(dir).is_err() {
        return false;
    }
    let probe = dir.join(format!(".contracts-probe-{}", std::process::id()));
    if fs::write(&probe, b"ok").is_ok() {
        let _ = fs::remove_file(&probe);
        true
    } else {
        false
    }
}

fn resolve_shared_target_root(
    explicit: Option<&Path>,
    work_dir: &Path,
) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        reject_symlink_ancestors(p, None)
            .map_err(|e| format!("--target-dir `{}` failed symlink check: {e}", p.display()))?;
        fs::create_dir_all(p).map_err(|e| {
            format!("failed to create --target-dir `{}`: {e}", p.display())
        })?;
        return Ok(p.to_path_buf());
    }
    if let Ok(env_dir) = std::env::var("CARGO_TARGET_DIR") {
        let trimmed = env_dir.trim();
        if !trimmed.is_empty() {
            let candidate = PathBuf::from(trimmed).join("contracts-verify");
            if reject_symlink_ancestors(&candidate, None).is_ok() && dir_is_writable(&candidate) {
                return Ok(candidate);
            }
        }
    }
    let fallback = work_dir.join("shared-target");
    fs::create_dir_all(&fallback)
        .map_err(|e| format!("failed to create shared target dir `{}`: {e}", fallback.display()))?;
    Ok(fallback)
}

fn resolve_cache_root(
    explicit: Option<&Path>,
    root: &Path,
    work_dir: &Path,
) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        reject_symlink_ancestors(p, None)
            .map_err(|e| format!("--cache-dir `{}` failed symlink check: {e}", p.display()))?;
        return Ok(p.to_path_buf());
    }
    if let Ok(env_dir) = std::env::var("CPP_CONTRACTS_CACHE_DIR") {
        let trimmed = env_dir.trim();
        if !trimmed.is_empty() {
            let candidate = PathBuf::from(trimmed);
            if reject_symlink_ancestors(&candidate, None).is_ok() && dir_is_writable(&candidate) {
                return Ok(candidate);
            }
        }
    }
    let build_cache = root.join("build/contracts/rust-mir-cache");
    if root.join("build").is_dir()
        && reject_symlink_ancestors(&build_cache, None).is_ok()
        && dir_is_writable(&build_cache)
    {
        return Ok(build_cache);
    }
    Ok(work_dir.join("rust-mir-cache"))
}

/// Remove only the target package's compiled artifacts/fingerprints inside a shared
/// Cargo target directory so `RUSTC_WRAPPER` is guaranteed to emit a fresh MIR
/// extraction receipt with the current nonce while preserving all compiled third-party
/// dependencies (#527 G-1).
fn clean_package_in_shared_target(
    manifest_path: &Path,
    target_dir: &Path,
    cargo_profile: &str,
    pkg: &str,
    driver_env: &BTreeMap<String, String>,
) {
    if !target_dir.exists() {
        return;
    }
    // Cargo refuses `cargo clean` on pre-created target dirs lacking `CACHEDIR.TAG`.
    let tag_path = target_dir.join("CACHEDIR.TAG");
    if !tag_path.exists() {
        let _ = fs::write(
            &tag_path,
            "Signature: 8a477f597d28d172789f06886806bc55\n# This file is a cache directory tag created by contracts-cli.\n",
        );
    }
    let mut cmd = Command::new("cargo");
    cmd.arg(format!("+{PINNED_NIGHTLY}"))
        .arg("clean")
        .arg("--manifest-path")
        .arg(manifest_path)
        .arg("--target-dir")
        .arg(target_dir)
        .arg("--profile")
        .arg(cargo_profile)
        .arg("-p")
        .arg(pkg);
    for (k, v) in driver_env {
        cmd.env(k, v);
    }
    let _ = cmd.output();
}

fn parse_shard_spec(raw: &str) -> Result<(usize, usize), String> {
    let (k_str, n_str) = raw
        .split_once('/')
        .ok_or_else(|| format!("invalid --shard `{raw}`: expected `K/N` (1-indexed)"))?;
    let k: usize = k_str
        .parse()
        .map_err(|_| format!("invalid --shard `{raw}`: shard index `{k_str}` is not a positive integer"))?;
    let n: usize = n_str
        .parse()
        .map_err(|_| format!("invalid --shard `{raw}`: shard count `{n_str}` is not a positive integer"))?;
    if n == 0 || k == 0 || k > n {
        return Err(format!(
            "invalid --shard `{raw}`: require 1 <= K <= N with N >= 1"
        ));
    }
    Ok((k, n))
}

fn select_feature_plan_profiles(
    configured: Vec<(String, String)>,
    requested_profile: &str,
) -> Result<Vec<(String, String)>, String> {
    if requested_profile == "default" {
        return Ok(configured);
    }
    if let Some(found) = configured.iter().find(|(name, _)| name == requested_profile) {
        return Ok(vec![found.clone()]);
    }
    let mut matches = configured.iter().filter(|(_, cargo)| cargo == requested_profile);
    if let Some(found) = matches.next() {
        if matches.next().is_some() {
            return Err(format!("ambiguous Cargo profile `{requested_profile}`, use a declared profile name"));
        }
        return Ok(vec![found.clone()]);
    }
    let declared: Vec<&str> = configured.iter().map(|(n, _)| n.as_str()).collect();
    Err(format!(
        "unknown --profile `{requested_profile}` for --feature-plan (declared: {})",
        declared.join(", ")
    ))
}

fn pending_verify_dep_crates(
    requested: &[String],
    verified: &BTreeSet<String>,
) -> Vec<(String, String)> {
    let mut seen = BTreeSet::new();
    let mut pending = Vec::new();
    for dep in requested {
        let dep_crate = dep.replace('-', "_");
        if !verified.contains(&dep_crate) && seen.insert(dep_crate.clone()) {
            pending.push((dep.clone(), dep_crate));
        }
    }
    pending
}

fn apply_verify_dep_env(
    env: &mut BTreeMap<String, String>,
    pending: &[(String, String)],
    deps_out_dir: &Path,
) {
    if pending.is_empty() {
        return;
    }
    let dep_list: Vec<&str> = pending.iter().map(|(package, _)| package.as_str()).collect();
    env.insert(
        "CPP_CONTRACTS_RUST_VERIFY_DEPS".to_string(),
        dep_list.join(","),
    );
    env.insert(
        "CPP_CONTRACTS_RUST_VERIFY_DEPS_DIR".to_string(),
        deps_out_dir.to_string_lossy().to_string(),
    );
}

// Host tools and the selected target can compile different copies of a
// package. Never select a provider by directory order or by crate name alone.
fn dependency_unit(
    dir: &Path,
    name: &str,
    nonce: &str,
    profile: &str,
    parent: &contracts_verify::evidence::RustBuild,
    separate: bool,
) -> Result<(contracts_frontend_rust::RustExtractionReport, String), String> {
    let mut selected = None;
    for entry in fs::read_dir(dir).map_err(|e| e.to_string())? {
        let path = entry.map_err(|e| e.to_string())?.path();
        let text = read_regular_to_string(&path)
            .map_err(|e| format!("failed to read dep MIR `{name}`: {e}"))?;
        let report = contracts_frontend_rust::parse_driver_output(&text, nonce, profile)
            .map_err(|e| format!("failed to parse dep MIR `{name}`: {e}"))?;
        let raw = &report.extraction;
        let provider = raw
            .functions
            .first()
            .and_then(|f| f.mir_safety["provider_hash"].as_str())
            .filter(|p| !p.is_empty())
            .ok_or_else(|| format!("missing compiler provider for {name}"))?;
        if raw.crate_name != name
            || raw
                .functions
                .iter()
                .any(|f| f.crate_name != name || f.mir_safety["provider_hash"] != provider)
        {
            return Err(format!("wrong compiler provider for {name}"));
        }
        if separate
            || parent
                .resolved_providers
                .iter()
                .any(|(krate, hash)| krate == name && hash == provider)
        {
            if selected.is_some() {
                return Err(format!("ambiguous compiler providers for {name}"));
            }
            let provider = provider.to_owned();
            selected = Some((report, provider));
        }
    }
    selected.ok_or_else(|| {
        format!(
            "dependency {name} provider was not loaded by {} {:?}",
            parent.package, parent.target
        )
    })
}

mod feature_plan;
pub(crate) mod reconcile;
mod grouped;
mod schedule;

fn compiler_digest(
    extraction: &contracts_frontend_rust::RustExtractionReport,
    pinned: &PinnedDriver,
    dcfg: &DriverConfig,
) -> Result<String, String> {
    // Bind the complete compiler inventory before closure. Omit transient
    // wrapper nonces and Cargo scratch paths, never the actual function MIR.
    let raw = &extraction.extraction;
    if raw.instance_ids.is_some() != (dcfg.mode == DriverMode::Build) {
        return Err(format!("wrong codegen inventory for {}", raw.crate_name));
    }
    contracts_schema::canonical_json_sha256(&(
        (
            &pinned.sha256,
            &raw.driver_version,
            &raw.mir_stage,
            &raw.crate_name,
            &dcfg.profile,
        ),
        (
            &raw.target_triple,
            &raw.opt_level,
            &raw.panic,
            raw.pointer_width,
            raw.debug_assertions,
            raw.overflow_checks,
        ),
        (&raw.cfg, &raw.features, &dcfg.rustflags, &dcfg.extra_cfgs),
        &raw.functions,
        &raw.compiler_items,
        &raw.instance_ids,
        &raw.proc_macros,
        &raw.missing_error_sources,
        &raw.events,
    ))
    .map_err(|e| format!("failed to bind compiler evidence for {}: {e}", raw.crate_name))
}

pub(crate) fn rust_build_evidence(
    extraction: &contracts_frontend_rust::RustExtractionReport,
    pinned: &PinnedDriver,
    dcfg: &DriverConfig,
    pkg: &str,
    profile: &str,
    feature_selection: Option<contracts_verify::evidence::FeatureSelection>,
    checks: Option<(&VerifyArgs, &VerificationEngine<AnTTRunner>)>,
) -> Result<contracts_verify::evidence::RustBuild, String> {
    let raw = &extraction.extraction;
    let compiler_sha256 = compiler_digest(extraction, pinned, dcfg)?;
    let memory = checks
        .filter(|(args, _)| args.require_memory)
        .map(|(_, engine)| {
            contracts_verify::rust_mir::memory::verify(extraction, engine, &compiler_sha256)
                .map_err(|e| format!("failed to verify {pkg} memory: {e}"))
        })
        .transpose()?;
    let specializations = checks
        .filter(|(args, _)| args.require_specializations)
        .map(|(_, engine)| {
            contracts_verify::rust_mir::specialization::verify(extraction, engine, &compiler_sha256)
                .map_err(|e| format!("failed to verify {pkg} specializations: {e}"))
        })
        .transpose()?;
    Ok(contracts_verify::evidence::RustBuild {
        specializations,
        memory,
        poll_dispatch: Vec::new(),
        feature_selection,
        dependencies: Vec::new(),
        resolved_providers: raw.resolved_providers.clone(),
        cargo_profile: dcfg.profile.clone(),
        cargo_check: dcfg.mode == DriverMode::Check,
        target_triple: raw.target_triple.clone(),
        instance_ids: raw.instance_ids.clone(),
        crate_name: raw.crate_name.clone(),
        profile: profile.to_owned(),
        package: pkg.to_owned(),
        target: dcfg.target_kind.cargo_args(),
        features: dcfg.features.clone(),
        no_default_features: dcfg.no_default_features,
        compiler_sha256,
        target_ids: extraction.units.iter().map(|u| u.id.clone()).collect(),
        registrations: extraction
            .units
            .iter()
            .filter_map(|u| {
                contracts_verify::rust_mir::progress::registration::Registration::extract(
                    &raw.functions[u.function_index],
                    &u.id,
                )
                .map(|r| (u.id.clone(), r))
            })
            .collect(),
        resolutions: extraction
            .units
            .iter()
            .filter_map(|u| {
                contracts_verify::rust_mir::progress::registration::resolution::Resolution::extract(
                    &raw.functions[u.function_index],
                    &u.id,
                )
                .map(|r| (u.id.clone(), r))
            })
            .collect(),
        structured: extraction
            .units
            .iter()
            .map(|u| {
                contracts_verify::rust_mir::functional::structured_obligation(
                    &raw.functions[u.function_index], u,
                )
                .map_err(|e| format!("failed to reconstruct obligation for {}: {e}", u.id))
            })
            .collect::<Result<_, _>>()?,
        direct_contracts: extraction
            .units
            .iter()
            .filter_map(|unit| {
                let site = &raw.functions[unit.function_index].mir_safety["direct_contract"];
                (!site.is_null()).then(|| {
                    serde::Deserialize::deserialize(site)
                        .map(|span| (unit.id.clone(), span))
                        .map_err(|e| format!("invalid contract site for {}: {e}", unit.id))
                })
            })
            .collect::<Result<_, _>>()?,
        annotations: extraction
            .units
            .iter()
            .map(|u| u.annotation.clone())
            .collect(),
        delegations: extraction
            .units
            .iter()
            .map(|unit| {
                let f = &raw.functions[unit.function_index];
                contracts_verify::rust_mir::delegations::Delegations::extract(f).ok_or_else(|| {
                    format!("incomplete call and drop evidence for {}", f.qualified_name)
                })
            })
            .collect::<Result<_, _>>()?,
    })
}

fn expand_dependency_group(
    args: &VerifyArgs,
    config: Option<&ContractsConfig>,
) -> Result<VerifyArgs, String> {
    let name = args
        .dependency_group
        .as_deref()
        .ok_or("missing dependency group")?;
    let group = config
        .and_then(|c| c.rust_dependencies.get(name))
        .ok_or_else(|| format!("unknown rust_dependencies group `{name}`"))?;
    Ok(VerifyArgs {
        dependency_group: None,
        package: Some(group.package.clone()),
        profile: group.profile.clone(),
        features: group.features.clone(),
        no_default_features: group.no_default_features,
        verify_dep: group.dependencies.clone(),
        ..args.clone()
    })
}

pub(crate) fn verify_rust_manifest(
    cli: &Cli,
    root: &Path,
    args: &VerifyArgs,
    engine: &VerificationEngine<AnTTRunner>,
    toolchain: &AnTTToolchain,
    loaded_cfg: Option<&ContractsConfig>,
    manifest_raw: &Path,
) -> Result<(VerificationReceipt, Option<PhaseTelemetry>), String> {
    let started = Instant::now();
    let compiled_only = args.dependency_group.as_ref()
        .and_then(|name| loaded_cfg?.rust_dependencies.get(name))
        .map(|group| group.compiled_only.as_slice())
        .unwrap_or_default();
    let expanded;
    let args = if args.dependency_group.is_some() {
        expanded = expand_dependency_group(args, loaded_cfg)?;
        &expanded
    } else {
        args
    };
    if args.cargo_check {
        for key in [
            "CPP_CONTRACTS_RUST_CODEGEN",
            "CPP_CONTRACTS_RUST_LLVM",
            "CPP_CONTRACTS_RUST_EVENTS",
        ] {
            if std::env::var_os(key).is_some() {
                return Err(format!("--cargo-check cannot capture artifacts requested by {key}"));
            }
        }
    }
    let manifest_path = if manifest_raw.is_absolute() {
        manifest_raw.to_path_buf()
    } else {
        root.join(manifest_raw)
    };
    reject_symlink_ancestors(&manifest_path, None)
        .map_err(|e| format!("manifest path `{}` failed symlink check: {e}", manifest_path.display()))?;

    let cfg_kinds: &[String] = loaded_cfg
        .and_then(|c| c.features.as_ref())
        .map(|f| f.target_kinds.as_slice())
        .unwrap_or(&[]);
    let want_pm = args.library_inventory.is_some()
        || args.include_proc_macros
        || args.all_targets
        || cfg_kinds.iter().any(|k| k == "proc-macro");
    let want_bins = args.bins || args.all_targets || cfg_kinds.iter().any(|k| k == "bin");
    let want_examples =
        args.examples || args.all_targets || cfg_kinds.iter().any(|k| k == "example");
    let want_benches = args.benches || args.all_targets || cfg_kinds.iter().any(|k| k == "bench");
    let mut schedule = BTreeMap::new();
    let reorder = args.cargo_check && args.verify_dep.is_empty() && args.library_inventory.is_none();
    let targets = resolve_manifest_targets(
        &manifest_path,
        args.package.as_deref(),
        want_pm,
        want_bins,
        want_examples,
        want_benches,
        reorder.then_some(&mut schedule),
    )?;
    let packages: Vec<String> = targets
        .iter()
        .map(|(p, _, _)| p.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let driver_path = resolve_rust_driver_binary(args.driver_bin.as_deref(), root)?;
    let pinned = PinnedDriver::locate_and_pin(&driver_path, None)
        .map_err(|e| format!("failed to pin rustc driver `{}`: {e}", driver_path.display()))?;
    let tc_info = verify_toolchain(PINNED_NIGHTLY)
        .map_err(|e| format!("pinned Rust nightly `{PINNED_NIGHTLY}` unavailable: {e}"))?;
    let driver_env = verify_driver_toolchain_match(&pinned, &tc_info)
        .map_err(|e| format!("rustc driver toolchain mismatch: {e}"))?;

    if let Some(path) = &args.library_inventory {
        let libs = targets
            .iter()
            .filter(|(_, kind, _)| matches!(kind, RustTargetKind::Lib))
            .map(|(pkg, _, _)| pkg.as_str())
            .collect();
        let config = loaded_cfg.and_then(|c| c.profiles.get(&args.profile));
        let cargo = config
            .and_then(|p| p.cargo_profile.as_deref().or(p.mode.as_deref()))
            .unwrap_or_else(|| args.profile.strip_prefix("rust-").unwrap_or(&args.profile));
        let flags = config
            .map(|p| contracts_frontend_rust::encode_cargo_rustflags(&p.cfgs, &p.rustflags))
            .transpose()
            .map_err(|e| e.to_string())?
            .flatten();
        let units = library_inventory::extract(
            &library_inventory::read_inventory(path)?,
            &manifest_path,
            cargo,
            libs,
            &pinned,
            driver_env,
            flags,
        )?;
        return contracts_verify::rust_mir::source::LibraryReplay::run(
            &units,
            engine,
            &args.profile,
        )
        .map(|r| (r.into_receipt(), None))
        .map_err(|e| e.to_string());
    }

    // C-1 (#502): Build the `(profile_label, cargo_profile, features, no_default_features)` matrix
    // and track any `#339` excluded/omitted unstable features from `contracts.toml`.
    let mut excluded_unstable_features: Vec<String> = Vec::new();
    let (profiles, plans) = if args.feature_plan {
        let mut profiles: Vec<(String, String)> = Vec::new();
        if let Some(cfg) = loaded_cfg {
            if let Some(ref fcfg) = cfg.features {
                excluded_unstable_features.extend(fcfg.exclude.iter().cloned());
            }
            for (name, profile) in &cfg.profiles {
                let cargo = profile.cargo_profile.as_deref()
                    .or(profile.mode.as_deref()).unwrap_or(name);
                profiles.push((name.clone(), cargo.to_owned()));
            }
        }
        if profiles.is_empty() {
            profiles.push(("rust-dev".to_string(), "dev".to_string()));
            profiles.push(("rust-release".to_string(), "release".to_string()));
        }
        let profiles = select_feature_plan_profiles(profiles, &args.profile)?;
        let plans = profiles.iter().map(|(name, cargo)| {
            let features = loaded_cfg.and_then(|cfg| cfg.profiles.get(name))
                .map(|p| p.features.as_slice()).unwrap_or_default();
            crate::features_cmd::compute_feature_plan_cells(cli, root, cargo, features)
        }).collect::<Result<Vec<_>, _>>()?;
        (profiles, plans)
    } else {
        if args.shard.is_some() {
            return Err("--shard is only supported together with --feature-plan".to_string());
        }
        let cargo_profile = loaded_cfg.and_then(|cfg| cfg.profiles.get(&args.profile))
            .and_then(|p| p.cargo_profile.as_deref().or(p.mode.as_deref()))
            .unwrap_or(match args.profile.as_str() {
                "default" | "rust-dev" | "dev" => "dev",
                "rust-release" | "release" => "release",
                other => other,
            });
        let mut features = loaded_cfg.and_then(|cfg| cfg.profiles.get(&args.profile))
            .map(|p| p.features.clone()).unwrap_or_default();
        features.extend_from_slice(&args.features);
        features.sort();
        features.dedup();
        (
            vec![(args.profile.clone(), cargo_profile.to_string())],
            vec![crate::features_cmd::VerificationPlan {
                fingerprint: String::new(),
                requests: vec![(features, args.no_default_features)],
            }],
        )
    };
    // Cargo unification is profile-dependent. Plan each matrix separately,
    // including its required-feature supplements and shard assignment.
    let mut run_cells = Vec::new();
    for (index, plan) in plans.iter().enumerate() {
        let enabled = feature_plan::enabled_targets(
            &manifest_path, &profiles[index].1, &plan.requests, &targets,
        )?;
        let mut cells = feature_plan::plan(
            std::slice::from_ref(&profiles[index]),
            &plan.requests, &targets, &enabled, loaded_cfg, args.shard.as_deref(),
        )?;
        for cell in &mut cells {
            cell.profile = index;
        }
        run_cells.extend(cells);
    }
    let cell_count = run_cells.len();

    let work_dir =
        tempfile::tempdir().map_err(|e| format!("failed to create extraction tempdir: {e}"))?;
    let deps_out_dir = work_dir.path().join("deps");
    fs::create_dir_all(&deps_out_dir)
        .map_err(|e| format!("failed to create deps extraction dir: {e}"))?;

    // G-1 (#527): Shared per-profile Cargo target directories + content-addressed proof cache.
    let shared_target_root = resolve_shared_target_root(args.target_dir.as_deref(), work_dir.path())?;
    let proof_cache = if args.no_cache {
        None
    } else {
        let cache_root = resolve_cache_root(args.cache_dir.as_deref(), root, work_dir.path())?;
        let tc_digest = compute_toolchain_digest(&pinned, &tc_info.raw_version, toolchain)?;
        let cache = RustMirProofCache::open(&cache_root, tc_digest, engine)
            .map_err(|e| format!("failed to initialize Rust MIR proof cache: {e}"))?
            .with_project_reuse(toolchain.clone());
        Some(if args.cache_trace.is_some() { cache.with_trace() } else { cache })
    };

    let mut all_verdicts = Vec::new();
    let mut rust_builds = Vec::new();
    let mut cell_summaries: Vec<String> = Vec::new();
    let mut verified_dep_crates = BTreeSet::new();

    for (cell_idx, mut cell) in run_cells.into_iter().enumerate() {
        let (prof_label, cargo_profile) = &profiles[cell.profile];
        let (cell_features, cell_no_default) = &plans[cell.profile].requests[cell.request];
        let profile_target_dir = shared_target_root.join(cargo_profile);
        fs::create_dir_all(&shared_target_root).map_err(|e| {
            format!(
                "failed to create shared target root `{}`: {e}",
                shared_target_root.display()
            )
        })?;
        let mut cell_verdicts = Vec::new();
        let mut cell_extractions = Vec::new();
        let first_build = rust_builds.len();
        let mut separate_verdicts = Vec::new();
        let mut cell_dep_ids = BTreeSet::new();
        // Merge profile-configured `cfgs`/`rustflags` from `contracts.toml` with CLI `--cfg` (#530 G-4).
        let mut cell_cfgs: Vec<String> = loaded_cfg
            .and_then(|c| c.profiles.get(prof_label))
            .map(|p| p.cfgs.clone())
            .unwrap_or_default();
        for c in &args.cfg {
            if !cell_cfgs.contains(c) {
                cell_cfgs.push(c.clone());
            }
        }
        let cell_rustflags: Vec<String> = loaded_cfg
            .and_then(|c| c.profiles.get(prof_label))
            .map(|p| p.rustflags.clone())
            .unwrap_or_default();

        // Cargo clean -p removes every target in the package. Distinct
        // examples and benches in this cell need only one cleanup. A library
        // can already have been built as a dependency, so always clean before
        // its own extraction. Every invocation still requires a fresh nonce.
        let mut cleaned = BTreeSet::new();
        let mut grouped_reports = BTreeMap::new();
        let mut scheduled = BTreeMap::new();
        if reorder {
            // Check each library before examples and benches can build it
            // with additional dev-dependencies and feature combinations.
            cell.builds.sort_by_key(|(index, _)| {
                let (package, kind, _) = &targets[*index];
                (!matches!(kind, RustTargetKind::Lib), schedule.get(package))
            });
        }
        // Overlap at most one proof with the next Cargo invocation. The
        // compiler still runs serially against the same target directory.
        // Only owned extraction data travels to the proof worker.
        std::thread::scope(|scope| -> Result<(), String> {
            let mut pending = None;
            type Worker<'a, T> = std::thread::ScopedJoinHandle<'a, Result<T, String>>;
            let mut collect = |pending: &mut Option<(usize, Worker<'_, _>)>| -> Result<(), String> {
                if let Some((idx, worker)) = pending.take() {
                    let verified = worker.join().map_err(|_| "Rust proof worker panicked")??;
                    scheduled.insert(idx, verified);
                }
                Ok(())
            };
            for (position, (target_idx, pkg_features)) in cell.builds.iter().cloned().enumerate() {
                let (pkg, target_kind, _) = &targets[target_idx];
                if cleaned.insert(pkg) || matches!(target_kind, RustTargetKind::Lib) {
                    clean_package_in_shared_target(
                        &manifest_path,
                        &profile_target_dir,
                        cargo_profile,
                        pkg,
                        &driver_env,
                    );
                }
                let pending_verify_deps =
                    pending_verify_dep_crates(&args.verify_dep, &verified_dep_crates);
                for (dep, _) in &pending_verify_deps {
                    clean_package_in_shared_target(
                        &manifest_path,
                        &profile_target_dir,
                        cargo_profile,
                        dep,
                        &driver_env,
                    );
                }
                let out_file = work_dir.path().join(format!(
                    "extract-{cell_idx}-{target_idx}-{pkg}-{}.json",
                    target_kind.label()
                ));
                let nonce = generate_random_nonce()
                    .map_err(|e| format!("failed to generate extraction nonce: {e}"))?;
                let dcfg = DriverConfig {
                    manifest_path: manifest_path.clone(),
                    packages: vec![pkg.clone()],
                    profile: cargo_profile.clone(),
                    features: pkg_features,
                    no_default_features: *cell_no_default,
                    toolchain: Some(PINNED_NIGHTLY.to_string()),
                    target_dir: profile_target_dir.clone(),
                    mode: if args.cargo_check {
                        DriverMode::Check
                    } else {
                        DriverMode::Build
                    },
                    target_kind: target_kind.clone(),
                    extra_cfgs: cell_cfgs.clone(),
                    rustflags: cell_rustflags.clone(),
                };
                let mut plan = build_driver_plan(&dcfg, pinned.clone(), out_file, nonce.clone())
                    .map_err(|e| format!("failed to build Rust extraction plan for `{pkg}`: {e}"))?;
                for (k, v) in &driver_env {
                    plan.env.insert(k.clone(), v.clone());
                }
                if args.include_proc_macros || args.package.is_some() {
                    plan.env.insert(
                        "CPP_CONTRACTS_RUST_INCLUDE_PROC_MACROS".to_string(),
                        "1".to_string(),
                    );
                }
                if dcfg.mode == DriverMode::Build {
                    plan.env.insert("CPP_CONTRACTS_RUST_VERIFY_INSTANCES".into(), "1".into());
                }
                if args.require_memory {
                    plan.env.insert("CPP_CONTRACTS_RUST_MEMORY".into(), "1".into());
                }
                if args.require_specializations || args.require_memory {
                    plan.env.insert("CPP_CONTRACTS_RUST_SPECIALIZATIONS".into(), "1".into());
                }
                apply_verify_dep_env(&mut plan.env, &pending_verify_deps, &deps_out_dir);
                if !args.verify_dep.is_empty() {
                    // Cargo may have built a verified dependency for an earlier
                    // target. Keep selecting its provider for every consumer
                    // without scheduling the dependency extraction again.
                    plan.env.entry("CPP_CONTRACTS_RUST_VERIFY_DEPS".into()).or_default();
                    if dcfg.mode == DriverMode::Build {
                        let providers = args.verify_dep.iter()
                            .filter(|name| !compiled_only.contains(name))
                            .map(String::as_str).collect::<Vec<_>>();
                        if !providers.is_empty() {
                            plan.env.insert("CPP_CONTRACTS_RUST_POLL_PROVIDERS".into(), providers.join(","));
                        }
                    }
                }
                if args.cargo_check && args.verify_dep.is_empty() && grouped_reports.is_empty()
                    && matches!(target_kind, RustTargetKind::Example(_) | RustTargetKind::Bench(_))
                {
                    let group = grouped::group(position, &cell.builds, &targets);
                    if group.len() > 1 {
                        grouped_reports = grouped::extract(&dcfg, &plan, &group, &targets)?;
                    }
                }
                let extraction = match grouped_reports.remove(&target_idx) {
                    Some(report) => report,
                    None => execute_driver_plan(&plan, cargo_profile)
                        .map_err(|e| format!("Rust MIR extraction failed for `{pkg}`: {e}"))?,
                };
                // Only this private primary receipt is consumed. The validated report
                // owns all evidence needed for closure. TempDir retries any failed cleanup.
                let _ = fs::remove_file(&plan.output_path);
                let cell_profile_tag = format!(
                    "{prof_label}[opt={},overflow={},no_default={},features={}]",
                    extraction.extraction.opt_level,
                    extraction.extraction.overflow_checks,
                    cell_no_default,
                    if cell_features.is_empty() {
                        "default".to_string()
                    } else {
                        cell_features.join("+")
                    }
                );
                let cache = proof_cache.as_ref();
                let pinned = &pinned;
                let selection = args.feature_plan.then(|| contracts_verify::evidence::FeatureSelection {
                    plan_sha256: plans[cell.profile].fingerprint.clone(),
                    request: cell.request,
                });
                if loaded_cfg.and_then(|c| c.profiles.get(prof_label))
                    .and_then(|p| p.target_triple.as_ref())
                    .is_some_and(|t| t != &extraction.extraction.target_triple)
                {
                    return Err(format!(
                        "unexpected compiler target {} for {prof_label} {pkg}",
                        extraction.extraction.target_triple
                    ));
                }
                let check = move || -> Result<_, String> {
                    let pkg_verdicts = if contracts_verify::rust_mir::source::matches_build(
                        &extraction, args.target.as_deref(),
                    ).map_err(|e| e.to_string())? {
                        verify_rust_extraction_verdicts(
                            &extraction, engine, args.target.as_deref(), cache,
                        ).map_err(|e| format!("Rust source verification failed for `{pkg}`: {e}"))?
                    } else {
                        Vec::new()
                    };
                    let build = rust_build_evidence(
                        &extraction, pinned, &dcfg, pkg, prof_label, selection,
                        Some((args, engine)),
                    )?;
                    Ok((build, cell_profile_tag, pkg_verdicts, extraction, dcfg))
                };
                if reorder && cell.builds.len() > 1 {
                    collect(&mut pending)?;
                    let worker = std::thread::Builder::new()
                        .stack_size(8 * 1024 * 1024)
                        .spawn_scoped(scope, check)
                        .map_err(|e| format!("cannot start Rust proof worker: {e}"))?;
                    pending = Some((target_idx, worker));
                    continue;
                }
                let (build, cell_profile_tag, pkg_verdicts, extraction, dcfg) = check()?;
                rust_builds.push(build);
                cell_summaries.push(cell_profile_tag);
                cell_verdicts.extend(pkg_verdicts);
                if args.target.is_none() {
                    cell_extractions.push(extraction);
                } else {
                    drop(extraction);
                }

                // C-2 (#503): Verify any extracted pure-Rust dependency crates offline (once per crate)
                for (requested, dep_crate) in &pending_verify_deps {
                    let dir = deps_out_dir.join(format!("dep-{dep_crate}"));
                    if dir.is_dir() && verified_dep_crates.insert(dep_crate.clone()) {
                        let separate = compiled_only.contains(requested);
                        let parent = rust_builds.last_mut().ok_or("missing parent build")?;
                        let (dep_report, provider) = dependency_unit(
                            &dir, dep_crate, &nonce, cargo_profile, parent, separate,
                        )?;
                        if !contracts_verify::rust_mir::source::matches_build(
                            &dep_report,
                            args.target.as_deref(),
                        )
                        .map_err(|e| e.to_string())?
                        {
                            continue;
                        }
                        let raw = &dep_report.extraction;
                        let dependency = contracts_verify::evidence::RustDependency {
                            compiled_only: separate,
                            package: requested.clone(),
                            crate_name: raw.crate_name.clone(),
                            provider,
                            instance_ids: raw.instance_ids.clone(),
                            compiler_sha256: compiler_digest(
                                &dep_report, pinned, &dcfg,
                            )?,
                            target_ids: dep_report.units.iter().map(|u| u.id.clone()).collect(),
                        };
                        if separate && (dependency.instance_ids.is_none() || dependency.target_ids.is_empty()) {
                            return Err(format!(
                                "missing compiled dependency inventory for {dep_crate} in {pkg} {:?}",
                                parent.target
                            ));
                        }
                        parent.dependencies.push(dependency);
                        let dep_verdicts = verify_dep_extraction_verdicts(
                            &dep_report,
                            engine,
                            args.target.as_deref(),
                            proof_cache.as_ref(),
                        )
                        .map_err(|e| format!("dep verification failed for `{dep_crate}`: {e}"))?;
                        if separate {
                            // Preserve report order without admitting this crate to
                            // the parent's proof environment or call graph.
                            separate_verdicts.push((cell_verdicts.len(), dep_verdicts));
                            continue;
                        }
                        cell_verdicts.extend(dep_verdicts);
                        if args.target.is_none() {
                            cell_dep_ids.extend(dep_report.units.iter().map(|unit| unit.id.clone()));
                            cell_extractions.push(dep_report);
                        }
                    }
                }
            }
            collect(&mut pending)
        })?;

        // Keep verdicts, proof edges and compiler receipts in the original
        // plan order, independent of Cargo scheduling.
        for (build, tag, verdicts, extraction, _) in scheduled.into_values() {
            rust_builds.push(build);
            cell_summaries.push(tag);
            cell_verdicts.extend(verdicts);
            if args.target.is_none() {
                cell_extractions.push(extraction);
            }
        }
        if cell_extractions.len() > 1 && args.target.is_none() {
            let dispatch = contracts_verify::rust_mir::source::check_workspace_edges(
                &cell_extractions, &mut cell_verdicts, &cell_dep_ids, engine,
            ).map_err(|e| e.to_string())?;
            for record in dispatch {
                let mut owners = rust_builds[first_build..].iter_mut()
                    .filter(|build| build.target_ids.contains(&record.caller));
                let Some(owner) = owners.next() else {
                    return Err(format!("missing build for await in {}", record.caller));
                };
                if owners.next().is_some() {
                    return Err(format!("ambiguous build for await in {}", record.caller));
                }
                owner.poll_dispatch.push(record);
            }
        }
        for (offset, verdicts) in separate_verdicts.into_iter().rev() {
            cell_verdicts.splice(offset..offset, verdicts);
        }
        all_verdicts.extend(cell_verdicts);
    }

    for package in compiled_only {
        let dep = package.replace('-', "_");
        if let Some(parent) = rust_builds.iter().find(|build| {
            build.resolved_providers.iter().any(|(name, _)| name == &dep)
        }) {
            return Err(format!(
                "expected a separately compiled, unloaded dependency {package}, loaded by {} {:?}",
                parent.package, parent.target
            ));
        }
    }
    let missing = pending_verify_dep_crates(&args.verify_dep, &verified_dep_crates);
    if !missing.is_empty() {
        return Err(format!("no compiler extraction for requested dependencies {missing:?}"));
    }
    if let Some(filter) = &args.target {
        if all_verdicts.is_empty() {
            return Err(format!(
                "no extracted Rust definitions matched target filter `{filter}`"
            ));
        }
    }
    let mut suite_label = if args.feature_plan {
        if let Some(ref shard) = args.shard {
            format!(
                "rust-source:feature-plan:shard={shard}:{}cells:excluded_unstable={}",
                cell_count,
                excluded_unstable_features.len()
            )
        } else {
            format!(
                "rust-source:feature-plan:{}cells:excluded_unstable={}",
                cell_count,
                excluded_unstable_features.len()
            )
        }
    } else if !plans[0].requests[0].0.is_empty() || args.no_default_features {
        format!(
            "rust-source:{}:features={}:no_default={}",
            packages.join("+"),
            if plans[0].requests[0].0.is_empty() {
                "none".to_string()
            } else {
                plans[0].requests[0].0.join("+")
            },
            args.no_default_features
        )
    } else if packages.len() == 1 {
        format!("rust-source:{}", packages[0])
    } else {
        format!("rust-source:{}packages", packages.len())
    };
    if args.cargo_check {
        suite_label.push_str(":cargo-check");
    }
    let effective_profile = if cell_summaries.len() == 1 {
        cell_summaries[0].clone()
    } else {
        format!("{}:{}cells", args.profile, cell_summaries.len())
    };
    let receipt = VerificationReceipt::build_with_inventory(suite_label, effective_profile, all_verdicts, rust_builds)
        .map_err(|e| format!("failed to seal Rust verification receipt: {e}"))?;
    let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    let (hits, misses) = match proof_cache.as_ref() {
        Some(c) => {
            let s = c.stats(elapsed_ms as u64);
            (s.cache_hits as u64, s.cache_misses as u64)
        }
        None => (0u64, receipt.target_count as u64),
    };
    if hits + misses != receipt.target_count as u64 {
        return Err("MIR cache statistics do not cover the full target inventory".into());
    }
    if let (Some(path), Some(cache)) = (&args.cache_trace, &proof_cache) {
        reject_symlink_ancestors(path, None)
            .map_err(|e| format!("--cache-trace {}: {e}", path.display()))?;
        let decisions = cache.take_trace();
        atomic_write_json(path, &serde_json::json!({
            "receipt_sha256": receipt.receipt_sha256,
            "profile": receipt.profile,
            "decisions": decisions,
            "project_hits": cache.project_hits(),
        })).map_err(|e| format!("failed to write cache trace: {e}"))?;
    }
    let telemetry = PhaseTelemetry::from_measured(
        elapsed_ms,
        peak_rss_kib(),
        hits,
        misses,
        args.no_cache,
    )
    .map_err(|e| format!("failed to build phase telemetry: {e}"))?;
    Ok((receipt, Some(telemetry)))
}

fn write_budget_report(
    budget_path: &Path,
    telemetry: &PhaseTelemetry,
    loaded_cfg: Option<&ContractsConfig>,
) -> Result<Vec<String>, String> {
    reject_symlink_ancestors(budget_path, None).map_err(|e| {
        format!(
            "--budget-report `{}` failed symlink check: {e}",
            budget_path.display()
        )
    })?;
    let thresholds = match loaded_cfg.and_then(|c| c.budgets.as_ref()) {
        Some(bcfg) => BudgetThresholds::from_config(bcfg)
            .map_err(|e| format!("invalid contracts.toml [budgets]: {e}"))?,
        None => BudgetThresholds::default(),
    };
    let evaluation = evaluate_incremental_only_budget(telemetry, &thresholds)
        .map_err(|e| format!("failed to evaluate incremental budgets: {e}"))?;
    atomic_write_json(budget_path, &evaluation).map_err(|e| {
        format!(
            "failed to write budget report `{}`: {e}",
            budget_path.display()
        )
    })?;
    Ok(evaluation.violations)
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
            let _ = writeln!(err, "contracts verify: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let mut runner = AnTTRunner::new(toolchain.clone());
    if args.manifest_path.is_some() && args.spec.is_none() && !args.no_cache {
        runner = runner.with_project_cache();
    }
    let check_error_sources = args.check_error_sources
        || loaded_cfg
            .as_ref()
            .and_then(|c| c.lints.as_ref())
            .is_some_and(|l| l.check_error_sources);
    let deny_anti_masking = args.deny_anti_masking
        || loaded_cfg
            .as_ref()
            .and_then(|c| c.lints.as_ref())
            .is_some_and(|l| l.deny_anti_masking);
    let mut engine = VerificationEngine::new(runner)
        .with_check_error_sources(check_error_sources)
        .with_deny_anti_masking(deny_anti_masking);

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

    let mut budget_failed = false;
    let receipt = if let Some(ref spec_path) = args.spec {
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
    } else if let Some(ref manifest_path) = args.manifest_path {
        match verify_rust_manifest(
            cli,
            &root,
            args,
            &engine,
            &toolchain,
            loaded_cfg.as_ref(),
            manifest_path,
        ) {
            Ok((receipt, telemetry)) => {
                if let (Some(path), Some(metrics)) = (&args.budget_report, telemetry) {
                    match write_budget_report(path, &metrics, loaded_cfg.as_ref()) {
                        Ok(violations) if args.enforce_budget && !violations.is_empty() => {
                            budget_failed = true;
                            for violation in violations {
                                let _ = writeln!(err, "contracts verify: {violation}");
                            }
                        }
                        Ok(_) => {}
                        Err(message) => {
                            let _ = writeln!(err, "contracts verify: {message}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                    }
                }
                receipt
            }
            Err(e) => {
                let _ = writeln!(err, "contracts verify: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    } else {
        match engine.verify_suite(&args.suite, &args.profile, args.target.as_deref()) {
            Ok(r) => r,
            Err(e) => {
                let _ = writeln!(err, "contracts verify: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    };

    let progress_failed = args.manifest_path.is_some()
        && (args.require_progress && receipt.verdicts.is_empty()
            || receipt.verdicts.iter().any(|v| {
                v.progress.outcome == ProofStatus::Violated
                    || (args.require_progress && !v.progress.outcome.is_discharged())
            }));
    let calls_open = args.require_closed_calls
        && (receipt.verdicts.is_empty() || receipt.verdicts.iter().any(|v| {
            v.active_boundaries.iter().any(|b| {
                b.boundary_id == contracts_verify::rust_mir::closure::DELEGATED_BOUNDARY_ID
            })
        }));
    let mut memory_open = args.require_memory && receipt.rust_builds.is_empty();
    if args.require_memory {
        for build in &receipt.rust_builds {
            if !build.memory.as_ref().is_some_and(|report| report.complete()) {
                memory_open = true;
                let reason = build.memory.as_ref().map_or_else(
                    || "missing memory inventory".to_owned(), |report| report.first_open(),
                );
                let _ = writeln!(err, "open memory obligation in {} {:?}: {reason}", build.package, build.target);
            }
        }
    }
    let mut instances_open = args.require_specializations && receipt.rust_builds.is_empty();
    if args.require_specializations {
        for build in &receipt.rust_builds {
            if !build.specializations.as_ref().is_some_and(|s| s.complete()) {
                instances_open = true;
                let reason = build
                    .specializations
                    .as_ref()
                    .map_or_else(|| "missing inventory".to_owned(), |s| s.first_open());
                let _ = writeln!(
                    err,
                    "contracts verify: open specialization in {} {} {:?}: {reason}",
                    build.profile, build.package, build.target
                );
            }
        }
    }
    let mut exit_code = match receipt.overall_status {
        ProofStatus::ToolError => ExitCode::ToolOrIntegrityError,
        _ if budget_failed || progress_failed || calls_open || instances_open || memory_open => ExitCode::GateFailed,
        ProofStatus::Proved
        | ProofStatus::Conditional
        | ProofStatus::NonCallable
        | ProofStatus::InterfaceContract
        | ProofStatus::AssumedBoundary => ExitCode::Pass,
        ProofStatus::Violated | ProofStatus::Unproved | ProofStatus::Unsupported => {
            ExitCode::GateFailed
        }
    };

    if args.manifest_path.is_some() && exit_code == ExitCode::Pass {
        if let Some(policy) = loaded_cfg.as_ref().and_then(|c| c.rust_checks.as_ref()) {
            let failures = if args.all_targets
                && !args.feature_plan
                && args.package.is_none()
                && args.target.is_none()
                && args.verify_dep.is_empty()
            {
                rust_checks::workspace_failures(&receipt, policy)
            } else {
                rust_checks::proof_failures(&receipt, policy)
            };
            for reason in failures {
                let _ = writeln!(err, "contracts verify: {reason}");
                exit_code = ExitCode::GateFailed;
            }
        }
    }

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

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

    #[test]
    fn dependency_group_is_the_only_cargo_selection_even_after_delegation() {
        let tmp = tempfile::tempdir().unwrap();
        let manifest = tmp.path().join("Cargo.toml");
        fs::write(&manifest, "").unwrap();
        let command = [
            "contracts",
            "verify",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--dependency-group",
            "io",
        ];
        for flag in [
            "--profile",
            "--verify-dep",
            "--features",
            "--package",
            "--target",
        ] {
            assert!(Cli::try_parse_from(command.into_iter().chain([flag, "other"])).is_err());
        }
        let cli = Cli::try_parse_from(command).unwrap();
        let crate::cli::Commands::Verify(args) = &cli.command else {
            unreachable!()
        };
        assert!(expand_dependency_group(args, None).is_err());
        let mapped = build_delegated_verify_args(&cli, args, tmp.path()).unwrap();
        assert!(mapped.windows(2).any(|p| p == ["--dependency-group", "io"]));
        assert!(!mapped.iter().any(|s| s == "--profile"));
        Cli::try_parse_from(std::iter::once("contracts".to_owned()).chain(mapped)).unwrap();
    }

    #[test]
    fn manifest_feature_plans_bind_the_cargo_profile_and_required_bin_features() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let manifest = root.join("Cargo.toml");
        fs::write(
            &manifest,
            r#"[package]
name = "demo"
version = "0.1.0"
edition = "2021"

[features]
extra = []

[[bin]]
name = "example-bin"
path = "src/main.rs"
required-features = ["extra"]
"#,
        )
        .unwrap();
        fs::create_dir(root.join("src")).unwrap();
        fs::write(
            root.join("src/main.rs"),
            r#"fn main() { println!("{}", cfg!(feature = "extra")); }"#,
        )
        .unwrap();
        let targets = resolve_manifest_targets(&manifest, None, false, true, false, false, None).unwrap();
        assert_eq!(
            targets,
            [(
                "demo".into(),
                RustTargetKind::Bin("example-bin".into()),
                vec!["extra".into()]
            )]
        );
        let cli = Cli::try_parse_from(["contracts", "verify", "--feature-plan"]).unwrap();
        let plan = |profile| crate::features_cmd::compute_feature_plan_cells(&cli, root, profile, &[]);
        fs::write(root.join("src/lib.rs"), "").unwrap();
        assert!(Command::new("cargo").args(["generate-lockfile", "--offline"]).current_dir(root)
            .status().unwrap().success());
        let dev_plan = plan("dev").unwrap();
        let release_plan = plan("release").unwrap();
        assert_ne!(dev_plan.fingerprint, release_plan.fingerprint);
        let dev = dev_plan.requests;
        assert_eq!(dev, release_plan.requests);
        assert!(dev.contains(&(vec![], true)));
        assert!(dev.contains(&(vec![], false)));
        assert!(dev.contains(&(vec!["demo/extra".into()], true)));
    }

    #[test]
    fn cargo_check_requires_rust_source_verification() {
        assert!(Cli::try_parse_from(["contracts", "verify", "--cargo-check"]).is_err());
        assert!(Cli::try_parse_from([
            "contracts", "verify", "--manifest-path", "Cargo.toml", "--cargo-check",
            "--spec", "targets.json",
        ]).is_err());
        let cli = Cli::try_parse_from(["contracts", "verify", "--manifest-path", "Cargo.toml"])
            .unwrap();
        let crate::cli::Commands::Verify(args) = cli.command else {
            panic!("expected Verify command");
        };
        assert!(!args.cargo_check);
    }

    #[test]
    fn delegated_verify_args_forward_caching_and_budget_flags() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::create_dir_all(root.join("build/cache")).unwrap();
        fs::create_dir_all(root.join("build/target")).unwrap();
        let cli = Cli::try_parse_from([
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--feature-plan",
            "--cargo-check",
            "--require-progress",
            "--target-dir",
            "build/target",
            "--cache-dir",
            "build/cache",
            "--no-cache",
            "--budget-report",
            "build/budget.json",
        ])
        .unwrap();
        let crate::cli::Commands::Verify(ref vargs) = cli.command else {
            panic!("expected Verify command");
        };
        let mapped = build_delegated_verify_args(&cli, vargs, root).unwrap();
        assert!(mapped.contains(&"--feature-plan".to_string()));
        assert!(mapped.contains(&"--cargo-check".to_string()));
        assert!(mapped.contains(&"--require-progress".to_string()));
        assert!(mapped.contains(&"--target-dir".to_string()));
        assert!(mapped.contains(&"/workspace/build/target".to_string()));
        assert!(mapped.contains(&"--cache-dir".to_string()));
        assert!(mapped.contains(&"/workspace/build/cache".to_string()));
        assert!(mapped.contains(&"--no-cache".to_string()));
        assert!(mapped.contains(&"--budget-report".to_string()));
        assert!(mapped.contains(&"/workspace/build/budget.json".to_string()));
    }

    #[test]
    fn incremental_gate_requires_measured_cache_and_reports_every_breach() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let args = [
            "contracts", "verify", "--manifest-path", "Cargo.toml",
            "--check-error-sources", "--deny-anti-masking", "--enforce-budget",
        ];
        assert!(Cli::try_parse_from(args).is_err());
        let args = args.into_iter().chain([
            "--budget-report", "budget.json", "--cache-trace", "trace.json",
        ]);
        assert!(Cli::try_parse_from(args.clone().chain(["--no-cache"])).is_err());
        let cli = Cli::try_parse_from(args).unwrap();
        let crate::cli::Commands::Verify(ref verify) = cli.command else {
            panic!("expected Verify command");
        };
        let mapped = build_delegated_verify_args(&cli, verify, root).unwrap();
        for arg in [
            "--check-error-sources", "--deny-anti-masking", "--enforce-budget",
            "--cache-trace", "/workspace/trace.json", "/workspace/budget.json",
        ] {
            assert!(mapped.iter().any(|s| s == arg), "{mapped:?}");
        }
        let path = root.join("budget.json");
        let run = PhaseTelemetry::from_measured(60_001.0, 512, 9, 1, false).unwrap();
        let failures = write_budget_report(&path, &run, None).unwrap();
        assert!(failures.iter().any(|v| v.contains("incremental.elapsed_ms")));
        let report: contracts_incremental::BudgetEvaluation =
            serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
        assert!(!report.passed);
        assert_eq!(failures, report.violations);
    }

    #[test]
    fn mounted_library_changes_invalidate_toolchain_inputs() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        assert!(library_digest(root).is_err());
        let path = root.join("module.antt");
        fs::write(&path, "first").unwrap();
        let initial = library_digest(root).unwrap();
        fs::write(&path, "second").unwrap();
        assert_ne!(library_digest(root).unwrap(), initial);
        fs::remove_file(&path).unwrap();
        assert!(library_digest(root).is_err());
    }

    #[test]
    fn delegated_verify_args_forward_non_lib_targets_and_custom_cfgs() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let cli = Cli::try_parse_from([
            "contracts",
            "--root",
            root.to_str().unwrap(),
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--bins",
            "--examples",
            "--benches",
            "--all-targets",
            "--require-closed-calls",
            "--require-specializations",
            "--cfg",
            "custom_unstable,extra_flag",
        ])
        .unwrap();
        let crate::cli::Commands::Verify(ref vargs) = cli.command else {
            panic!("expected Verify command");
        };
        let mapped = build_delegated_verify_args(&cli, vargs, root).unwrap();
        assert!(mapped.contains(&"--bins".to_string()));
        assert!(mapped.contains(&"--examples".to_string()));
        assert!(mapped.contains(&"--benches".to_string()));
        assert!(mapped.contains(&"--all-targets".to_string()));
        assert!(mapped.contains(&"--require-closed-calls".to_string()));
        assert!(mapped.contains(&"--require-specializations".to_string()));
        assert!(mapped.contains(&"--cfg".to_string()));
        assert!(mapped.contains(&"custom_unstable,extra_flag".to_string()));
    }

    #[test]
    fn shared_target_and_cache_root_prefer_explicit_paths_and_reject_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let work = tmp.path().join("work");
        let explicit_target = tmp.path().join("my-target");
        let explicit_cache = tmp.path().join("my-cache");
        fs::create_dir_all(&work).unwrap();

        let resolved_t = resolve_shared_target_root(Some(&explicit_target), &work).unwrap();
        assert_eq!(resolved_t, explicit_target);
        assert!(resolved_t.is_dir());

        let resolved_c = resolve_cache_root(Some(&explicit_cache), tmp.path(), &work).unwrap();
        assert_eq!(resolved_c, explicit_cache);
    }

    #[test]
    fn feature_plan_selects_profiles_and_delegates_shard() {
        let configured = vec![
            ("rust-dev".to_string(), "dev".to_string()),
            ("rust-release".to_string(), "release".to_string()),
        ];
        assert_eq!(
            select_feature_plan_profiles(configured.clone(), "default").unwrap(),
            configured
        );
        assert_eq!(
            select_feature_plan_profiles(configured.clone(), "rust-dev").unwrap(),
            vec![("rust-dev".to_string(), "dev".to_string())]
        );
        assert_eq!(
            select_feature_plan_profiles(configured.clone(), "release").unwrap(),
            vec![("rust-release".to_string(), "release".to_string())]
        );
        assert!(select_feature_plan_profiles(configured, "unknown").is_err());

        for bad in ["0/2", "3/2", "1/0", "abc", "1/", "/2"] {
            assert!(parse_shard_spec(bad).is_err(), "expected error for {bad}");
        }

        let tmp = tempfile::tempdir().unwrap();
        let cli = Cli::try_parse_from([
            "contracts",
            "--root",
            tmp.path().to_str().unwrap(),
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--feature-plan",
            "--profile",
            "rust-release",
            "--shard",
            "2/3",
        ])
        .unwrap();
        let crate::cli::Commands::Verify(ref vargs) = cli.command else {
            panic!("expected Verify command");
        };
        let mapped = build_delegated_verify_args(&cli, vargs, tmp.path()).unwrap();
        assert!(mapped.contains(&"--feature-plan".to_string()));
        assert!(mapped.contains(&"--shard".to_string()));
        assert!(mapped.contains(&"2/3".to_string()));
    }

    #[test]
    fn verify_dep_skips_already_verified_crates_on_later_builds() {
        let requested = vec![
            "scylla-cql".to_string(),
            "bytes".to_string(),
            "scylla_cql".to_string(),
        ];
        let mut verified = BTreeSet::new();
        let deps_dir = Path::new("/tmp/deps-out");

        // Build 1: both distinct deps are pending (deduplicated by crate name).
        let pending1 = pending_verify_dep_crates(&requested, &verified);
        assert_eq!(
            pending1,
            vec![
                ("scylla-cql".to_string(), "scylla_cql".to_string()),
                ("bytes".to_string(), "bytes".to_string()),
            ]
        );
        let mut env1 = BTreeMap::new();
        apply_verify_dep_env(&mut env1, &pending1, deps_dir);
        assert_eq!(
            env1.get("CPP_CONTRACTS_RUST_VERIFY_DEPS").map(String::as_str),
            Some("scylla-cql,bytes")
        );
        assert_eq!(
            env1.get("CPP_CONTRACTS_RUST_VERIFY_DEPS_DIR")
                .map(String::as_str),
            Some("/tmp/deps-out")
        );

        // After build 1 verifies `scylla_cql`, build 2 only requests `bytes`.
        verified.insert("scylla_cql".to_string());
        let pending2 = pending_verify_dep_crates(&requested, &verified);
        assert_eq!(pending2, vec![("bytes".to_string(), "bytes".to_string())]);
        let mut env2 = BTreeMap::new();
        apply_verify_dep_env(&mut env2, &pending2, deps_dir);
        assert_eq!(
            env2.get("CPP_CONTRACTS_RUST_VERIFY_DEPS").map(String::as_str),
            Some("bytes")
        );

        // Once all requested deps are verified, build 3 omits dep-extraction env vars entirely.
        verified.insert("bytes".to_string());
        let pending3 = pending_verify_dep_crates(&requested, &verified);
        assert!(pending3.is_empty());
        let mut env3 = BTreeMap::new();
        apply_verify_dep_env(&mut env3, &pending3, deps_dir);
        assert!(!env3.contains_key("CPP_CONTRACTS_RUST_VERIFY_DEPS"));
        assert!(!env3.contains_key("CPP_CONTRACTS_RUST_VERIFY_DEPS_DIR"));
    }
}
