//! Live Wave 3 CLI command: `contracts inventory`.
//!
//! Runs native C++ `libclang` or Rust `rustc_driver` / `#185` feature extraction
//! (delegating cleanly to the pinned container when `--container auto` and the
//! host lacks `libclang.so` or `cpp-contracts-rustc-driver`), writes sealed
//! `run.json` + inventory/backlog JSON (+ compressed durable store when `--durable`),
//! and explicitly reports `unobserved_source_files` and `unexamined_profiles`.

mod rust;

use contracts_frontend_cpp::{
    load_compile_commands, CombinedDurableInventory, CppFrontendError, LibClang, ProfileInventory,
    ProfileSpec, ScopeFilter,
};
use contracts_frontend_rust::{
    inventory_workspace_coverage, partition_feature_space, FeatureSpace, PinnedDriver,
    WorkspaceCoverageConfig, PINNED_NIGHTLY,
};
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, discover_config, load_config,
    reject_symlink_ancestors, to_pretty_canonical_json_string, AnnotationStatus, ContractsConfig,
    ExitCode, ProjectLanguage, ProofStatus, RunManager, SchemaError,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::cli::{Cli, InventoryArgs, OutputFormat};
use crate::container::{
    detect_in_container, plan_container_execution, ContainerPlan, ContainerRuntime, HostProbeEnv,
};
use crate::resolve_root;

#[derive(Debug, Clone, Serialize, Deserialize)]
struct ProfileSummary {
    id: String,
    status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
    functions: usize,
    records: usize,
    error_diagnostics: usize,
    unobserved_source_files: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct InventoryCliSummary {
    schema_version: u32,
    kind: String,
    language: String,
    status: String,
    annotation_status: AnnotationStatus,
    proof_status: ProofStatus,
    run_dir: String,
    durable_dir: Option<String>,
    total_functions: usize,
    total_records: usize,
    profiles: Vec<ProfileSummary>,
    unexamined_profiles: Vec<String>,
    unobserved_source_files: Vec<String>,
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

fn detect_container_runtime() -> Option<ContainerRuntime> {
    if find_on_path("podman").is_some() {
        Some(ContainerRuntime::Podman)
    } else if find_on_path("docker").is_some() {
        Some(ContainerRuntime::Docker)
    } else {
        None
    }
}

fn build_inventory_subcommand_args(args: &InventoryArgs, fmt: OutputFormat) -> Vec<String> {
    let mut sub = vec!["inventory".to_string()];
    if let Some(path) = &args.workspace_coverage {
        sub.extend(["--workspace-coverage".into(), path.display().to_string()]);
    }
    if let Some(digest) = &args.driver_sha256 {
        sub.extend(["--driver-sha256".into(), digest.clone()]);
    }
    if args.rust_identities {
        sub.push("--rust-identities".into());
    }
    if args.all_profiles {
        sub.push("--all-profiles".to_string());
    }
    if let Some(ref p) = args.profile {
        sub.push("--profile".to_string());
        sub.push(p.clone());
    }
    if let Some(ref cc) = args.compilation_database {
        sub.push("--compilation-database".to_string());
        sub.push(cc.to_string_lossy().into_owned());
    }
    if args.durable {
        sub.push("--durable".to_string());
    }
    if args.jobs > 0 {
        sub.push("--jobs".to_string());
        sub.push(args.jobs.to_string());
    }
    let fmt_str = match fmt {
        OutputFormat::Human => "human",
        OutputFormat::Table => "table",
        OutputFormat::Json => "json",
        OutputFormat::Markdown => "markdown",
        OutputFormat::Sarif => "sarif",
    };
    sub.push("--format".to_string());
    sub.push(fmt_str.to_string());
    sub
}

struct InventoryContext<'a> {
    cli: &'a Cli,
    args: &'a InventoryArgs,
    fmt: OutputFormat,
    repo_root: &'a Path,
    cfg_path: Option<&'a Path>,
    cfg: Option<&'a ContractsConfig>,
}

fn maybe_delegate_container<W1: Write, W2: Write>(
    ctx: &InventoryContext<'_>,
    host_tool_available: bool,
    out: &mut W1,
    err: &mut W2,
) -> Option<ExitCode> {
    let env = HostProbeEnv {
        in_container: detect_in_container(),
        runtime: detect_container_runtime(),
        host_tools_match: host_tool_available,
        image: ctx.cfg.map(|c| c.toolchain.image.clone()),
        repo_root: ctx.repo_root.to_path_buf(),
        config_path: ctx.cfg_path.map(Path::to_path_buf),
        contracts_dir: ctx.cli.contracts_dir.clone(),
    };
    let sub_args = build_inventory_subcommand_args(ctx.args, ctx.fmt);
    let plan = plan_container_execution(ctx.cli.container, true, &env, &sub_args);
    match plan {
        ContainerPlan::NativeHost { .. } | ContainerPlan::NativeInContainer { .. } => None,
        ContainerPlan::Unavailable { reason } => {
            let _ = writeln!(err, "contracts inventory: {reason}");
            Some(ExitCode::ToolOrIntegrityError)
        }
        ContainerPlan::Delegate { argv, .. } => {
            if argv.is_empty() {
                let _ = writeln!(err, "contracts inventory: empty container delegation argv");
                return Some(ExitCode::ToolOrIntegrityError);
            }
            let res = Command::new(&argv[0]).args(&argv[1..]).output();
            match res {
                Ok(output) => {
                    let _ = out.write_all(&output.stdout);
                    let _ = err.write_all(&output.stderr);
                    let code = output.status.code().unwrap_or(2);
                    Some(match code {
                        0 => ExitCode::Pass,
                        1 => ExitCode::GateFailed,
                        130 => ExitCode::Interrupted,
                        _ => ExitCode::ToolOrIntegrityError,
                    })
                }
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts inventory: failed to invoke container runtime `{}`: {e}",
                        argv[0]
                    );
                    Some(ExitCode::ToolOrIntegrityError)
                }
            }
        }
    }
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &InventoryArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let fmt = args.format.unwrap_or(cli.format);
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts inventory: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let (cfg_path, cfg) = match &cli.config {
        Some(p) => match load_config(p) {
            Ok(c) => (Some(p.clone()), Some(c)),
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts inventory: failed to load `{}`: {e}",
                    p.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        },
        None => match cli
            .contracts_dir
            .as_deref()
            .map(discover_config)
            .unwrap_or_else(|| discover_config(&root))
            .or_else(|_| discover_config(&root))
        {
            Ok(found) => match load_config(&found) {
                Ok(c) => (Some(found), Some(c)),
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts inventory: failed to load `{}`: {e}",
                        found.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            },
            Err(SchemaError::ConfigNotFound { .. }) => (None, None),
            Err(e) => {
                let _ = writeln!(err, "contracts inventory: config discovery failed: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
    };

    let repo_root = if cli.root.is_some() {
        root
    } else if let Some(ref cp) = cfg_path {
        cp.parent().unwrap_or(&root).to_path_buf()
    } else {
        root
    };

    if let Err(e) = reject_symlink_ancestors(&repo_root, None) {
        let _ = writeln!(err, "contracts inventory: invalid repository root: {e}");
        return ExitCode::ToolOrIntegrityError;
    }

    let language = cfg
        .as_ref()
        .map(|c| c.project.language)
        .unwrap_or_else(|| {
            if args.compilation_database.is_some() {
                ProjectLanguage::Cpp
            } else if repo_root.join("Cargo.toml").is_file() {
                ProjectLanguage::Rust
            } else {
                ProjectLanguage::Cpp
            }
        });

    if args.rust_identities && language != ProjectLanguage::Rust {
        let _ = writeln!(err, "contracts inventory: --rust-identities requires a Rust workspace");
        return ExitCode::ToolOrIntegrityError;
    }
    let ctx = InventoryContext {
        cli,
        args,
        fmt,
        repo_root: &repo_root,
        cfg_path: cfg_path.as_deref(),
        cfg: cfg.as_ref(),
    };

    match language {
        ProjectLanguage::Cpp => run_cpp_inventory(&ctx, out, err),
        ProjectLanguage::Rust => run_rust_inventory(&ctx, out, err),
    }
}

// The CLI builds profiles and their functions from ID-keyed BTreeMaps.
// Validate those invariants before creating a run. Only the durable writer
// needs to compute binding keys and materialize cross-profile variants.
fn cpp_unexamined_profiles(profiles: &[ProfileInventory]) -> Result<Vec<String>, CppFrontendError> {
    if let Some(pair) = profiles.windows(2).find(|p| p[0].id >= p[1].id) {
        return Err(CppFrontendError::Durable(if pair[0].id == pair[1].id {
            format!("duplicate profile `{}` in multi-profile merge", pair[1].id)
        } else {
            "unordered profile IDs".into()
        }));
    }

    let mut unexamined = Vec::new();
    for profile in profiles {
        if profile.status == "unexamined" {
            unexamined.push(profile.id.clone());
        }
        if profile.status != "inventoried" {
            continue;
        }
        if let Some(pair) = profile.functions.windows(2).find(|f| f[0].id >= f[1].id) {
            return Err(CppFrontendError::Durable(if pair[0].id == pair[1].id {
                format!(
                    "duplicate function id `{}` within profile `{}`",
                    pair[1].id, profile.id
                )
            } else {
                format!("unordered function IDs within profile `{}`", profile.id)
            }));
        }
    }
    Ok(unexamined)
}

fn run_cpp_inventory<W1: Write, W2: Write>(
    ctx: &InventoryContext<'_>,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let cli = ctx.cli;
    let args = ctx.args;
    let fmt = ctx.fmt;
    let repo_root = ctx.repo_root;
    let cfg = ctx.cfg;

    let host_has_libclang = LibClang::find_library_path(args.libclang.as_deref()).is_some();
    if let Some(code) = maybe_delegate_container(ctx, host_has_libclang, out, err) {
        return code;
    }

    let clang = match LibClang::load(args.libclang.as_deref()) {
        Ok(c) => c,
        Err(e) => {
            let _ = writeln!(err, "contracts inventory: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let source_roots = cfg
        .map(|c| c.project.source_roots.clone())
        .unwrap_or_else(|| vec![".".to_string()]);
    let exclude_prefixes = cfg
        .map(|c| c.project.exclude_prefixes.clone())
        .unwrap_or_default();

    let scope = match ScopeFilter::new(repo_root, source_roots, exclude_prefixes) {
        Ok(s) => s,
        Err(e) => {
            let _ = writeln!(err, "contracts inventory: invalid source scope: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    // Build declared profile list from contracts.toml (or default single profile).
    let mut declared_profiles: BTreeMap<String, (ProfileSpec, Option<PathBuf>)> = BTreeMap::new();
    if let Some(c) = cfg {
        for (pid, pcfg) in &c.profiles {
            let dialect = pcfg.std.clone().unwrap_or_else(|| "c++23".to_string());
            let mode = pcfg.mode.clone().unwrap_or_else(|| "dev".to_string());
            let mut spec = ProfileSpec::new(
                pid.clone(),
                dialect,
                mode.clone(),
                ProfileSpec::default_mode_flags(&mode),
            );
            if let Some(ref triple) = pcfg.target_triple {
                spec.target_triple = triple.clone();
            }
            let cc_path = pcfg.compile_commands.as_ref().map(|rel| repo_root.join(rel));
            declared_profiles.insert(pid.clone(), (spec, cc_path));
        }
    } else {
        let default_id = args
            .profile
            .clone()
            .unwrap_or_else(|| "c++23-dev".to_string());
        let spec = ProfileSpec::new(
            default_id.clone(),
            "c++23",
            "dev",
            ProfileSpec::default_mode_flags("dev"),
        );
        declared_profiles.insert(default_id, (spec, None));
    }

    // Validate selected profile(s).
    let selected_ids: Vec<String> = if let Some(ref chosen) = args.profile {
        if !declared_profiles.contains_key(chosen) {
            let _ = writeln!(
                err,
                "contracts inventory: unknown profile `{chosen}` (declared: {:?})",
                declared_profiles.keys().collect::<Vec<_>>()
            );
            return ExitCode::ToolOrIntegrityError;
        }
        vec![chosen.clone()]
    } else if args.all_profiles || declared_profiles.len() == 1 {
        declared_profiles.keys().cloned().collect()
    } else {
        // Default: first declared profile; all other profiles stay explicitly `unexamined`.
        vec![declared_profiles.keys().next().unwrap().clone()]
    };

    let mut profile_inventories = Vec::with_capacity(declared_profiles.len());
    let mut any_failed = false;

    for (pid, (spec, cfg_cc)) in &declared_profiles {
        if !selected_ids.contains(pid) {
            let fp = canonical_json_sha256(&(pid, "unexamined")).unwrap_or_default();
            profile_inventories.push(ProfileInventory {
                id: pid.clone(),
                dialect: spec.dialect.clone(),
                mode: spec.mode.clone(),
                status: "unexamined".to_string(),
                reason: Some("not selected".to_string()),
                translation_units: Vec::new(),
                functions: Vec::new(),
                records: Vec::new(),
                unobserved_source_files: Vec::new(),
                error_diagnostic_count: 0,
                input_fingerprint: fp,
            });
            continue;
        }

        let db_path = args
            .compilation_database
            .clone()
            .or_else(|| cfg_cc.clone())
            .unwrap_or_else(|| repo_root.join("build/compile_commands.json"));

        let db = match load_compile_commands(&db_path, &scope) {
            Ok(d) => d,
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts inventory: failed to load compilation database `{}` for profile `{pid}`: {e}",
                    db_path.display()
                );
                return ExitCode::ToolOrIntegrityError;
            }
        };

        let mut inv = match clang.extract_profile_parallel(&db, spec, &scope, args.jobs, true) {
            Ok(i) => i,
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts inventory: libclang extraction failed for profile `{pid}`: {e}"
                );
                return ExitCode::ToolOrIntegrityError;
            }
        };
        if inv.status != "inventoried" {
            any_failed = true;
        }
        // Only durable output writes per-unit chunks. Release their declarations
        // and dependencies before extracting the next profile.
        if !args.durable {
            inv.translation_units = Vec::new();
        }
        profile_inventories.push(inv);
    }

    let unexamined_profiles = match cpp_unexamined_profiles(&profile_inventories) {
        Ok(ids) => ids,
        Err(e) => {
            let _ = writeln!(err, "contracts inventory: cross-profile merge failed: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    // Create fresh sealed run directory.
    let run_mgr = match &cli.output {
        Some(custom_out) => RunManager::create_at(custom_out, repo_root, "contracts inventory"),
        None => RunManager::create_fresh(repo_root, "contracts inventory"),
    };
    let mut run_mgr = match run_mgr {
        Ok(m) => m,
        Err(e) => {
            let _ = writeln!(
                err,
                "contracts inventory: failed to create fresh run directory: {e}"
            );
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let durable_dir = if args.durable {
        let ddir = run_mgr.directory().join("durable");
        match CombinedDurableInventory::write(
            &ddir,
            repo_root,
            Some(clang.identity().clone()),
            &profile_inventories,
        ) {
            Ok(store) => {
                let scaffold_json = match store.to_scaffold_inventory_json() {
                    Ok(v) => v,
                    Err(e) => {
                        let _ = writeln!(err, "contracts inventory: failed to render inventory: {e}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                };
                if let Err(e) = run_mgr.add_artifact("inventory.json", &scaffold_json) {
                    let _ = writeln!(err, "contracts inventory: failed to seal inventory.json: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
                let mut backlog_json = scaffold_json;
                if let Some(obj) = backlog_json.as_object_mut() {
                    obj.insert("annotation_status".to_string(), json!(AnnotationStatus::Pending));
                    obj.insert("proof_status".to_string(), json!(ProofStatus::Unproved));
                }
                if let Err(e) = run_mgr.add_artifact("initial-backlog.json", &backlog_json) {
                    let _ = writeln!(
                        err,
                        "contracts inventory: failed to seal initial-backlog.json: {e}"
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
                Some(ddir)
            }
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts inventory: failed to write durable inventory store: {e}"
                );
                return ExitCode::ToolOrIntegrityError;
            }
        }
    } else {
        let inventory_payload = build_scaffold_compatible_json(repo_root, &profile_inventories);
        if let Err(e) = run_mgr.add_artifact("inventory.json", &inventory_payload) {
            let _ = writeln!(err, "contracts inventory: failed to seal inventory.json: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
        let mut backlog_json = inventory_payload;
        if let Some(obj) = backlog_json.as_object_mut() {
            obj.insert("annotation_status".to_string(), json!(AnnotationStatus::Pending));
            obj.insert("proof_status".to_string(), json!(ProofStatus::Unproved));
        }
        if let Err(e) = run_mgr.add_artifact("initial-backlog.json", &backlog_json) {
            let _ = writeln!(
                err,
                "contracts inventory: failed to seal initial-backlog.json: {e}"
            );
            return ExitCode::ToolOrIntegrityError;
        }
        None
    };

    let mut all_unobserved = std::collections::BTreeSet::new();
    let mut profile_summaries = Vec::with_capacity(profile_inventories.len());
    let mut total_functions = 0usize;
    let mut total_records = 0usize;
    for p in &profile_inventories {
        total_functions += p.functions.len();
        total_records += p.records.len();
        all_unobserved.extend(p.unobserved_source_files.iter().cloned());
        profile_summaries.push(ProfileSummary {
            id: p.id.clone(),
            status: p.status.clone(),
            reason: p.reason.clone(),
            functions: p.functions.len(),
            records: p.records.len(),
            error_diagnostics: p.error_diagnostic_count,
            unobserved_source_files: p.unobserved_source_files.clone(),
        });
    }

    let exit_code = if any_failed {
        ExitCode::GateFailed
    } else {
        ExitCode::Pass
    };

    if let Err(e) = run_mgr.finish(exit_code) {
        let _ = writeln!(err, "contracts inventory: failed to seal run.json: {e}");
        return ExitCode::ToolOrIntegrityError;
    }

    let summary = InventoryCliSummary {
        schema_version: 1,
        kind: "inventory-summary".to_string(),
        language: "cpp".to_string(),
        status: if any_failed {
            "failed".to_string()
        } else {
            "inventoried".to_string()
        },
        annotation_status: AnnotationStatus::Pending,
        proof_status: ProofStatus::Unproved,
        run_dir: run_mgr.directory().display().to_string(),
        durable_dir: durable_dir.map(|d| d.display().to_string()),
        total_functions,
        total_records,
        profiles: profile_summaries,
        unexamined_profiles,
        unobserved_source_files: all_unobserved.into_iter().collect(),
    };

    render_inventory_summary(&summary, fmt, out, err);
    exit_code
}

fn rust_identities(
    report: &contracts_frontend_rust::coverage::WorkspaceCoverageReport,
) -> Result<Value, String> {
    let mut profiles = BTreeMap::new();
    for profile in &report.profiles {
        let mut targets = BTreeMap::new();
        for (hash, definition) in &profile.definitions {
            let unit = profile.invocations.get(&definition.unit)
                .ok_or_else(|| format!("missing compiler unit for {hash}"))?;
            let id = contracts_frontend_rust::rust_definition_id(
                &unit.crate_name, hash, &definition.name
            ).map_err(|e| e.to_string())?;
            let row = json!({
                "unit": definition.unit, "source_file": definition.source_file,
                "qualified_name": definition.name, "kind": definition.kind,
            });
            if targets.insert(id.clone(), row).is_some() {
                return Err(format!("duplicate target {id} in {}", profile.id));
            }
        }
        if profiles.insert(&profile.id, targets).is_some() {
            return Err(format!("duplicate compiler profile {}", profile.id));
        }
    }
    Ok(json!({
        "kind": "rust-compiler-identities", "proof_status": ProofStatus::Unproved,
        "inventory_sha256": report.fingerprint, "profiles": profiles,
    }))
}

fn run_rust_inventory<W1: Write, W2: Write>(
    ctx: &InventoryContext<'_>,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let cli = ctx.cli;
    let args = ctx.args;
    let fmt = ctx.fmt;
    let repo_root = ctx.repo_root;
    let cfg = ctx.cfg;

    let driver_path = args
        .driver
        .clone()
        .or_else(|| {
            std::env::var("CPP_CONTRACTS_RUSTC_DRIVER")
                .ok()
                .filter(|s| !s.trim().is_empty())
                .map(PathBuf::from)
        })
        .or_else(|| {
            std::env::var("CPP_CONTRACTS_DRIVER_BIN")
                .ok()
                .filter(|s| !s.trim().is_empty())
                .map(PathBuf::from)
        })
        .or_else(|| {
            std::env::current_exe().ok().and_then(|exe| {
                let sibling = exe
                    .parent()?
                    .parent()?
                    .parent()?
                    .join("driver/target/debug/cpp-contracts-rustc-driver");
                sibling.is_file().then_some(sibling)
            })
        });
    let host_has_driver = driver_path
        .as_deref()
        .map(Path::is_file)
        .unwrap_or(false);

    if !host_has_driver && cli.container != crate::container::ContainerMode::Never {
        if let Some(code) = maybe_delegate_container(ctx, false, out, err) {
            return code;
        }
    }

    let manifest_path = repo_root.join("Cargo.toml");

    // Emit a sealed 2-profile Rust WorkspaceCoverageReport JSON when `--workspace-coverage` is requested.
    if let Some(ref cov_out) = args.workspace_coverage {
        let Some(ref dpath) = driver_path else {
            let _ = writeln!(
                err,
                "contracts inventory: `--workspace-coverage` requires `--driver <PATH>` or `CPP_CONTRACTS_DRIVER_BIN`"
            );
            return ExitCode::ToolOrIntegrityError;
        };
        if let Err(e) = PinnedDriver::locate_and_pin(dpath, args.driver_sha256.as_deref()) {
            let _ = writeln!(err, "contracts inventory: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
        let configured_packages = cfg
            .and_then(|c| c.features.as_ref())
            .filter(|f| !f.packages.is_empty())
            .map(|f| f.packages.as_slice());
        let roots = cfg
            .map(|c| c.project.source_roots.as_slice())
            .unwrap_or_default();
        let packages =
            match rust::select_coverage_packages(repo_root, configured_packages, roots) {
                Ok(pkgs) => pkgs,
                Err(e) => {
                    let _ = writeln!(err, "contracts inventory: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };

        let verifier_root = std::env::current_exe()
            .ok()
            .and_then(|exe| {
                let candidate = exe.parent()?.parent()?.parent()?.parent()?.to_path_buf();
                candidate
                    .join("rust/driver/Cargo.toml")
                    .is_file()
                    .then_some(candidate)
            })
            .unwrap_or_else(|| repo_root.to_path_buf());
        let mut cov_cfg = WorkspaceCoverageConfig::new(&manifest_path, verifier_root, packages);
        cov_cfg.toolchain = PINNED_NIGHTLY.to_string();
        cov_cfg.driver_binary = Some(dpath.clone());
        if let Some(config) = cfg {
            for (id, profile) in &config.profiles {
                let cargo = profile
                    .cargo_profile
                    .as_deref()
                    .or(profile.mode.as_deref())
                    .unwrap_or_else(|| id.strip_prefix("rust-").unwrap_or(id));
                if let Err(e) = cov_cfg.set_profile_flags(cargo, &profile.cfgs, &profile.rustflags)
                {
                    let _ = writeln!(err, "contracts inventory: profile {id}: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
        }
        let report = match inventory_workspace_coverage(&cov_cfg) {
            Ok(r) => r,
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts inventory: Rust workspace coverage failed: {e}"
                );
                return ExitCode::ToolOrIntegrityError;
            }
        };
        let target_out = if cov_out.is_absolute() {
            cov_out.clone()
        } else {
            repo_root.join(cov_out)
        };
        if let Err(e) = atomic_write_json(&target_out, &report) {
            let _ = writeln!(
                err,
                "contracts inventory: failed to write workspace coverage report `{}`: {e}",
                target_out.display()
            );
            return ExitCode::ToolOrIntegrityError;
        }
        if args.rust_identities {
            let output = rust_identities(&report).and_then(|rows| {
                serde_json::to_writer_pretty(&mut *out, &rows).map_err(|e| e.to_string())
            });
            if let Err(e) = output {
                let _ = writeln!(err, "contracts inventory: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        } else if fmt == OutputFormat::Json {
            if let Ok(s) = to_pretty_canonical_json_string(&report) {
                let _ = write!(out, "{s}");
            }
        } else {
            let _ = writeln!(
                out,
                "Rust workspace coverage written to `{}` (profiles={}, whole_driver={}, fingerprint={})",
                target_out.display(),
                report.profiles.len(),
                report.whole_driver,
                report.fingerprint
            );
        }
        return ExitCode::Pass;
    }
    let selection = if driver_path.is_some() {
        let roots = cfg
            .map(|c| c.project.source_roots.as_slice())
            .unwrap_or_default();
        match rust::select(repo_root, roots) {
            Ok(selection) => Some(selection),
            Err(e) => {
                let _ = writeln!(
                    err,
                    "contracts inventory: failed to select Rust packages: {e}"
                );
                return ExitCode::ToolOrIntegrityError;
            }
        }
    } else {
        None
    };
    let packages = selection
        .as_ref()
        .map(|s| s.packages.as_slice())
        .unwrap_or_default();
    let space = match FeatureSpace::from_cargo_manifest(
        &manifest_path,
        packages,
        &[],
        "x86_64-unknown-linux-gnu",
    ) {
        Ok(s) => s,
        Err(e) => {
            let _ = writeln!(
                err,
                "contracts inventory: failed to inspect Cargo feature space at `{}`: {e}",
                manifest_path.display()
            );
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let partition = match partition_feature_space(&space) {
        Ok(p) => p,
        Err(e) => {
            let _ = writeln!(err, "contracts inventory: feature partition failed: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    // Build full declared profile map: profile_id -> (cargo_profile, features)
    let mut declared_profiles: BTreeMap<String, (String, Vec<String>)> = BTreeMap::new();
    if let Some(c) = cfg {
        for (pid, pcfg) in &c.profiles {
            let cargo_profile = pcfg
                .cargo_profile
                .clone()
                .or_else(|| pcfg.mode.clone())
                .unwrap_or_else(|| "dev".to_string());
            declared_profiles.insert(pid.clone(), (cargo_profile, pcfg.features.clone()));
        }
    } else {
        declared_profiles.insert("dev".to_string(), ("dev".to_string(), Vec::new()));
    }

    let selected_ids: Vec<String> = if let Some(ref chosen) = args.profile {
        if !declared_profiles.contains_key(chosen) {
            let _ = writeln!(
                err,
                "contracts inventory: unknown profile `{chosen}` (declared: {:?})",
                declared_profiles.keys().collect::<Vec<_>>()
            );
            return ExitCode::ToolOrIntegrityError;
        }
        vec![chosen.clone()]
    } else if args.all_profiles || declared_profiles.len() == 1 {
        declared_profiles.keys().cloned().collect()
    } else {
        vec![declared_profiles.keys().next().unwrap().clone()]
    };

    let run_mgr = match &cli.output {
        Some(custom_out) => RunManager::create_at(custom_out, repo_root, "contracts inventory"),
        None => RunManager::create_fresh(repo_root, "contracts inventory"),
    };
    let mut run_mgr = match run_mgr {
        Ok(m) => m,
        Err(e) => {
            let _ = writeln!(
                err,
                "contracts inventory: failed to create fresh run directory: {e}"
            );
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let pinned_driver = if let Some(ref dpath) = driver_path {
        match PinnedDriver::locate_and_pin(dpath, args.driver_sha256.as_deref()) {
            Ok(p) => Some(p),
            Err(e) => {
                let _ = writeln!(err, "contracts inventory: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    } else {
        None
    };

    let mut total_extracted_units = 0usize;
    let mut profile_summaries = Vec::with_capacity(declared_profiles.len());
    let mut profile_artifacts = Vec::with_capacity(declared_profiles.len());
    let mut unexamined_profiles = Vec::new();

    for (profile_index, (pid, (cargo_profile, features))) in declared_profiles.iter().enumerate() {
        if !selected_ids.contains(pid) {
            unexamined_profiles.push(pid.clone());
            profile_summaries.push(ProfileSummary {
                id: pid.clone(),
                status: "unexamined".to_string(),
                reason: Some("not selected".to_string()),
                functions: 0,
                records: 0,
                error_diagnostics: 0,
                unobserved_source_files: Vec::new(),
            });
            profile_artifacts.push(json!({
                "id": pid,
                "cargo_profile": cargo_profile,
                "features": features,
                "status": "unexamined",
                "reason": "not selected",
                "driver_extractions": Value::Null,
            }));
            continue;
        }

        let (units_count, driver_extractions) = match (&selection, &pinned_driver) {
            (Some(members), Some(pinned)) => match members.extract(
                &mut run_mgr,
                &manifest_path,
                pinned,
                profile_index,
                cargo_profile,
                features,
            ) {
                Ok(result) => result,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts inventory: rustc_driver failed for profile `{pid}`: {e}"
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            },
            _ => (0, Value::Null),
        };
        let unobserved = selection
            .as_ref()
            .map(|s| s.unobserved.clone())
            .unwrap_or_default();
        total_extracted_units += units_count;
        profile_summaries.push(ProfileSummary {
            id: pid.clone(),
            status: "inventoried".to_string(),
            reason: None,
            functions: units_count,
            records: 0,
            error_diagnostics: 0,
            unobserved_source_files: unobserved.clone(),
        });
        profile_artifacts.push(json!({
            "id": pid,
            "cargo_profile": cargo_profile,
            "features": features,
            "status": "inventoried",
            "reason": Value::Null,
            "driver_extractions": driver_extractions,
            "unobserved_source_files":unobserved,
        }));
    }

    let inv_artifact = json!({
        "schema_version": 1,
        "kind": "rust-source-inventory",
        "annotation_status": AnnotationStatus::Pending,
        "proof_status": ProofStatus::Unproved,
        "feature_space": space,
        "feature_partition": partition,
        "profiles": profile_artifacts,
        "unexamined_profiles": unexamined_profiles,
    });
    if let Err(e) = run_mgr.add_artifact("inventory.json", &inv_artifact) {
        let _ = writeln!(err, "contracts inventory: failed to seal inventory.json: {e}");
        return ExitCode::ToolOrIntegrityError;
    }
    if let Err(e) = run_mgr.finish(ExitCode::Pass) {
        let _ = writeln!(err, "contracts inventory: failed to seal run.json: {e}");
        return ExitCode::ToolOrIntegrityError;
    }

    let summary = InventoryCliSummary {
        schema_version: 1,
        kind: "inventory-summary".to_string(),
        language: "rust".to_string(),
        status: "inventoried".to_string(),
        annotation_status: AnnotationStatus::Pending,
        proof_status: ProofStatus::Unproved,
        run_dir: run_mgr.directory().display().to_string(),
        durable_dir: None,
        total_functions: total_extracted_units,
        total_records: 0,
        profiles: profile_summaries,
        unexamined_profiles,
        unobserved_source_files: selection.map(|s| s.unobserved).unwrap_or_default(),
    };
    render_inventory_summary(&summary, fmt, out, err);
    ExitCode::Pass
}

fn build_scaffold_compatible_json(source_root: &Path, profiles: &[ProfileInventory]) -> Value {
    let profiles_json: Vec<Value> = profiles
        .iter()
        .map(|p| {
            let types_json: Vec<Value> = p
                .records
                .iter()
                .map(|r| {
                    json!({
                        "id": r.id,
                        "cpp": r.cpp,
                        "location": r.owner,
                    })
                })
                .collect();
            json!({
                "id": p.id,
                "dialect": p.dialect,
                "mode": p.mode,
                "status": p.status,
                "reason": p.reason,
                "input_fingerprint": p.input_fingerprint,
                "unobserved_source_files": p.unobserved_source_files,
                "functions": p.functions,
                "types": types_json,
            })
        })
        .collect();

    json!({
        "schema_version": 1,
        "kind": "source-inventory",
        "source_root": source_root.display().to_string(),
        "profiles": profiles_json,
    })
}

fn render_inventory_summary<W1: Write, W2: Write>(
    summary: &InventoryCliSummary,
    fmt: OutputFormat,
    out: &mut W1,
    err: &mut W2,
) {
    match fmt {
        OutputFormat::Json => match to_pretty_canonical_json_string(summary) {
            Ok(s) => {
                let _ = write!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts inventory: JSON render failed: {e}");
            }
        },
        _ => {
            let _ = writeln!(
                out,
                "Inventory ({}) — status={} annotation_status={} proof_status={}",
                summary.language, summary.status, summary.annotation_status, summary.proof_status
            );
            let _ = writeln!(out, "Run directory: {}", summary.run_dir);
            if let Some(ref dd) = summary.durable_dir {
                let _ = writeln!(out, "Durable store: {dd}");
            }
            for p in &summary.profiles {
                let _ = writeln!(
                    out,
                    "  profile {}: status={} functions={} records={} diagnostics={} unobserved={}",
                    p.id,
                    p.status,
                    p.functions,
                    p.records,
                    p.error_diagnostics,
                    p.unobserved_source_files.len()
                );
            }
            if !summary.unexamined_profiles.is_empty() {
                let _ = writeln!(
                    out,
                    "Unexamined profiles: {}",
                    summary.unexamined_profiles.join(", ")
                );
            }
            if !summary.unobserved_source_files.is_empty() {
                let _ = writeln!(
                    out,
                    "Unobserved source files ({}):",
                    summary.unobserved_source_files.len()
                );
                for f in &summary.unobserved_source_files {
                    let _ = writeln!(out, "  - {f}");
                }
            }
        }
    }
}
