//! Native Rust `contracts` CLI library, shared by both the `contracts` binary
//! and the `cargo-contracts` Cargo subcommand (zero Python dependency).

pub mod boundaries_cmd;
pub mod bundle_cmd;
pub mod check_cmd;
pub mod cli;
pub mod container;
mod decisions;
mod test_intent;
mod projection;
pub mod doctor_cmd;
pub mod exec_cmd;
pub mod features_cmd;
pub mod gate_cmd;
pub mod infer_cmd;
pub mod init;
pub mod inventory_cmd;
pub mod kernel_abi_cmd;
pub mod mutate_cmd;
mod protocol_cmd;
pub mod report_cmd;
pub mod scorecard_cmd;
pub mod sidecar_cmd;
pub mod verify_cmd;
pub mod verify_macros_cmd;

use clap::Parser;
use contracts_schema::{discover_config, load_config, ContractsConfig, ExitCode, SchemaError};
use std::ffi::OsString;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use crate::cli::{Cli, Commands};

fn try_load_optional_config(cli: &Cli, root: &Path) -> Result<Option<ContractsConfig>, String> {
    let contracts_root = resolve_contracts_root(cli, root);
    if let Some(ref explicit) = cli.config {
        let cfg = load_config(explicit)
            .map_err(|e| format!("failed to load config `{}`: {e}", explicit.display()))?;
        return Ok(Some(cfg));
    }
    match discover_config(&contracts_root).or_else(|_| discover_config(root)) {
        Ok(path) => {
            let cfg = load_config(&path)
                .map_err(|e| format!("failed to load config `{}`: {e}", path.display()))?;
            Ok(Some(cfg))
        }
        Err(SchemaError::ConfigNotFound { .. }) => Ok(None),
        Err(e) => Err(format!("config discovery failed: {e}")),
    }
}

/// Execute the `contracts` CLI with arbitrary `argv` and custom stdout/stderr sinks.
pub fn run_with_io<I, T, W1, W2>(args: I, out: &mut W1, err: &mut W2) -> ExitCode
where
    I: IntoIterator<Item = T>,
    T: Into<OsString> + Clone,
    W1: Write,
    W2: Write,
{
    let parsed = match Cli::try_parse_from(args) {
        Ok(cli) => cli,
        Err(clap_err) => {
            let is_help_or_version = matches!(
                clap_err.kind(),
                clap::error::ErrorKind::DisplayHelp | clap::error::ErrorKind::DisplayVersion
            );
            if is_help_or_version {
                let _ = write!(out, "{clap_err}");
                return ExitCode::Pass;
            }
            let _ = write!(err, "{clap_err}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    // Keep the command's report on stdout, even for an incomplete verdict.
    // Callers can distinguish a missing obligation from an invalid input
    // without having to recognize human error prefixes or parse log files.
    let stage = match &parsed.command {
        Commands::Mutate(args)
            if (args.rust_group.is_some() || args.rust_edits.is_some())
                && (args.json || parsed.format == cli::OutputFormat::Json) =>
        {
            Some("mutate")
        }
        Commands::Scorecard(args)
            if args.format.unwrap_or(parsed.format) == cli::OutputFormat::Json =>
        {
            Some("scorecard")
        }
        Commands::Features(args)
            if parsed.format == cli::OutputFormat::Json
                && matches!(args.command, cli::FeaturesCommand::Reconcile(_)) =>
        {
            Some("features reconcile")
        }
        Commands::Expectations { .. } if parsed.format == cli::OutputFormat::Json => {
            Some("expectations")
        }
        _ => None,
    };
    if let Some(stage) = stage {
        let mut messages = Vec::new();
        let code = dispatch(&parsed, out, &mut messages);
        if !messages.is_empty() {
            let messages = String::from_utf8_lossy(&messages);
            let diagnostics = serde_json::json!({
                "command": stage, "exit_code": code.as_i32(),
                "reasons": messages.lines().collect::<Vec<_>>(),
            });
            let _ = writeln!(err, "{diagnostics}");
        }
        code
    } else {
        dispatch(&parsed, out, err)
    }
}

/// Execute the `contracts` CLI using process standard streams.
pub fn run_cli<I, T>(args: I) -> ExitCode
where
    I: IntoIterator<Item = T>,
    T: Into<OsString> + Clone,
{
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    run_with_io(args, &mut stdout, &mut stderr)
}

/// Execute `cargo-contracts` by stripping Cargo's injected `"contracts"` subcommand
/// token when present and delegating directly to `contracts-cli`.
pub fn run_cargo_subcommand<I, T>(args: I) -> ExitCode
where
    I: IntoIterator<Item = T>,
    T: Into<OsString> + Clone,
{
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    run_cargo_subcommand_with_io(args, &mut stdout, &mut stderr)
}

/// Testable version of `run_cargo_subcommand` with injectable stdout/stderr.
pub fn run_cargo_subcommand_with_io<I, T, W1, W2>(args: I, out: &mut W1, err: &mut W2) -> ExitCode
where
    I: IntoIterator<Item = T>,
    T: Into<OsString> + Clone,
    W1: Write,
    W2: Write,
{
    let mut raw: Vec<OsString> = args.into_iter().map(Into::into).collect();
    if raw.len() >= 2 && raw[1] == "contracts" {
        raw.remove(1);
    }
    if raw.is_empty() {
        raw.push(OsString::from("cargo-contracts"));
    }
    run_with_io(raw, out, err)
}

pub(crate) fn resolve_root(cli: &Cli) -> Result<PathBuf, String> {
    match &cli.root {
        Some(p) => Ok(p.clone()),
        None => std::env::current_dir().map_err(|e| format!("failed to determine CWD: {e}")),
    }
}

pub(crate) fn resolve_contracts_root(cli: &Cli, repo_root: &std::path::Path) -> PathBuf {
    cli.contracts_dir
        .clone()
        .unwrap_or_else(|| repo_root.to_path_buf())
}

fn dispatch<W1: Write, W2: Write>(cli: &Cli, out: &mut W1, err: &mut W2) -> ExitCode {
    match &cli.command {
        Commands::Init(args) => init::run(cli, args, out, err),
        Commands::Boundaries(args) => boundaries_cmd::run(cli, args, out, err),
        Commands::Report(args) => {
            let fmt = args.format.unwrap_or(cli.format);
            report_cmd::run(cli, args, fmt, out, err)
        }
        Commands::Doctor(args) => doctor_cmd::run(cli, args, out, err),
        Commands::Cpp(args) => {
            let result = resolve_root(cli).and_then(|root| {
                contracts_cpp::cli::execute_with_contracts_dir(
                    &root,
                    cli.contracts_dir.as_deref(),
                    args,
                    out,
                )
            });
            match result {
                Ok(true) => ExitCode::Pass,
                Ok(false) => ExitCode::GateFailed,
                Err(message) => {
                    let _ = writeln!(err, "{message}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }

        // Wave 2 live sidecar commands (#293)
        Commands::Scaffold(args) => sidecar_cmd::run_scaffold(cli, args, out, err),
        Commands::InferSpecs(args) => infer_cmd::run(cli, args, out, err),
        Commands::Backlog(args) => sidecar_cmd::run_backlog(cli, args, out, err),
        Commands::Lint(args) => sidecar_cmd::run_lint(cli, args, out, err),

        // Wave 3 live frontend commands (#294)
        Commands::Inventory(args) => inventory_cmd::run(cli, args, out, err),
        Commands::Check(args) => check_cmd::run(cli, args, out, err),

        // Wave 4 live verification & mutation commands (#295)
        Commands::Projection { profile, spec, database, image } => {
            match projection::run(cli, profile, spec, database, image, out) {
                Ok(()) => ExitCode::Pass,
                Err(error) => {
                    let _ = writeln!(err, "contracts projection: {error}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }
        Commands::Decisions { profile, define, .. } | Commands::Callbacks { profile, define } => {
            match decisions::run(cli, profile, define, out) {
                Ok(true) => ExitCode::Pass,
                Ok(false) => ExitCode::GateFailed,
                Err(error) => {
                    let _ = writeln!(err, "contracts header check: {error}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }
        Commands::Protocol { model, build } => {
            let result = resolve_root(cli).and_then(|root| {
                let report = protocol_cmd::check(&root, model, *build)?;
                serde_json::to_writer_pretty(&mut *out, &report).map_err(|e| e.to_string())?;
                writeln!(out).map_err(|e| e.to_string())?;
                Ok(report.model.passed)
            });
            match result {
                Ok(true) => ExitCode::Pass,
                Ok(false) => ExitCode::GateFailed,
                Err(message) => {
                    let _ = writeln!(err, "contracts protocol: {message}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }
        Commands::Verify(args) => verify_cmd::run(cli, args, out, err),
        Commands::VerifyMacros(args) => verify_macros_cmd::run(cli, args, out, err),
        Commands::Mutate(args) => mutate_cmd::run(cli, args, out, err),
        // Wave 5 live incremental replay, PR CI, and complete-coverage gate (#296)
        Commands::Bundle(args) => bundle_cmd::run_bundle(cli, args, out, err),
        Commands::Replay(args) => bundle_cmd::run_replay(cli, args, out, err),
        Commands::Ci(args) => gate_cmd::run_ci(cli, args, out, err),
        Commands::Gate(args) => gate_cmd::run_gate(cli, args, out, err),
        Commands::Expectations {
            stage,
            review_pr,
            test_source,
            compilation_database,
            replay,
            all_profiles,
            rust_coverage,
        } => {
            use cli::ExpectationStage as E;
            use contracts_gate::expectations::{assess_with_databases, baseline_path, Stage};
            let result = (|| -> Result<_, String> {
                let root = resolve_root(cli)?;
                if review_pr.is_some() && !matches!(stage, E::Inventory) {
                    return Err("--review-pr requires expectations inventory".into());
                }
                if !matches!(stage, E::Discover) && test_source.is_some() {
                    return Err("test discovery inputs require expectations discover".into());
                }
                let stage = match stage {
                    E::Discover => {
                        if *all_profiles || rust_coverage.is_some() || cli.contracts_dir.is_some() {
                            return Err("discover requires only the test compilation context".into());
                        }
                        let (Some(source), Some(database)) = (test_source, compilation_database) else {
                            return Err("discover requires --test-source and --compilation-database".into());
                        };
                        return test_intent::discover(&root, source, database, replay.as_deref(), cli.format, out);
                    }
                    E::Inventory => Stage::Inventory,
                    E::Validate => Stage::Validate,
                    E::Approvals => Stage::Approvals,
                    E::Prove => Stage::Prove,
                    E::Verify => Stage::Verify,
                    E::Mutate => Stage::Mutate,
                };
                let cfg = contracts_schema::load_config(&root.join("contracts.toml"))
                    .map_err(|e| e.to_string())?;
                if cli.contracts_dir.is_some() {
                    return Err("expectations require the target checkout's own project and sidecars".into());
                }
                let flags = contracts_cpp::CppProjectConfig::load(&root)
                    .and_then(|project| project.expectation_flags(&root, &root, &cfg))
                    .map_err(|e| e.to_string())?;
                let mut assessment = if let Some(path) = rust_coverage {
                    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
                    let mut req = contracts_gate::CoverageGateRequest::for_repo(root.clone());
                    req.rust_coverage_path = Some(path.clone());
                    req.declared_profiles = cfg.profiles.clone();
                    req.expectation_baseline = baseline_path();
                    req.expectation_flags = flags;
                    req.boundary_registry_path = Some(root.join(&cfg.boundaries.registry));
                    verify_cmd::library_inventory::replay_libraries(
                        &mut req,
                        &dir.path().join("proofs"),
                        true,
                    )?;
                    req.assess_rust_expectations(stage)?
                } else {
                    assess_with_databases(
                        &root,
                        &cfg.profiles,
                        baseline_path().as_deref(),
                        stage,
                        &Default::default(),
                        &flags,
                    )?
                };
                if *all_profiles && rust_coverage.is_some() {
                    for result in &assessment.results {
                        let e = &result["expectation"];
                        let id = e["id"].as_str().ok_or("missing expectation ID")?;
                        let covered = e["profiles"]
                            .as_array()
                            .ok_or("missing expectation profiles")?;
                        for profile in cfg.profiles.keys() {
                            if !covered.iter().any(|p| p.as_str() == Some(profile)) {
                                assessment
                                    .gaps
                                    .push(format!("{id} missing required Rust profile {profile}"));
                            }
                        }
                    }
                }
                if *all_profiles && !matches!(stage, Stage::Approvals | Stage::Verify) {
                    let covered: std::collections::BTreeSet<_> = assessment.results.iter()
                        .filter_map(|r| r["expectation"]["profiles"].as_array())
                        .flatten().filter_map(serde_json::Value::as_str).collect();
                    for id in cfg.profiles.keys() {
                        if !covered.contains(id.as_str()) {
                            assessment.gaps.push(format!("no expectations cover profile {id}"));
                        }
                    }
                    if cfg.profiles.is_empty() {
                        assessment.gaps.push("project declares no profiles".into());
                    }
                }
                let pull = review_pr.map(|number| {
                    contracts_gate::expectations::observe_pull(&root, number, &assessment)
                }).transpose()?;
                // Move the potentially large profile traces without copying them.
                let results = std::mem::take(&mut assessment.results);
                let mut document = serde_json::json!({
                    "stage":format!("{stage:?}"), "all_profiles":all_profiles,
                    "declared_profiles":cfg.profiles, "assessment":assessment,
                });
                document["assessment"]["results"] = serde_json::Value::Array(results);
                if let Some(pull) = pull {
                    document["review_pr"] = pull;
                }
                let report = if replay.is_some() || cli.format != cli::OutputFormat::Table {
                    document.to_string()
                } else {
                    String::new()
                };
                if let Some(path) = replay {
                    let raw = contracts_schema::read_regular_to_string(path)
                        .map_err(|e| e.to_string())?;
                    // Compare the emitted representation, preserving duplicate keys and
                    // array order as integrity failures instead of collapsing them.
                    if raw.trim() != report {
                        return Err("expectations differ from fresh replay".into());
                    }
                }
                if cli.format == cli::OutputFormat::Table {
                    if let Some(pr) = document.get("review_pr") {
                        writeln!(out, "PR {}#{}    {}    head={}    merged={}    reviewer authority not checked",
                            pr["repository"].as_str().unwrap_or("?"), pr["number"],
                            pr["state"].as_str().unwrap_or("?"), pr["head"].as_str().unwrap_or("?"),
                            pr["merged"]).map_err(|e| e.to_string())?;
                        for review in pr["other_user_reviews"].as_array().into_iter().flatten() {
                            writeln!(out, "    review {}    user {}    {}", review["review_id"],
                                review["reviewer_id"], review["state"].as_str().unwrap_or("?"))
                                .map_err(|e| e.to_string())?;
                        }
                    }
                    writeln!(out, "Expectation    Profile    Evidence").map_err(|e| e.to_string())?;
                    for item in document["assessment"]["results"].as_array().into_iter().flatten() {
                        let id = item["expectation"]["id"].as_str().unwrap_or("?");
                        let lifecycle = &item["lifecycle"];
                        writeln!(out, "{id}    {}    approval={}    validation={}    proof={}    verification={}",
                            lifecycle["state"].as_str().unwrap_or("?"), lifecycle["approval"].as_str().unwrap_or("?"),
                            lifecycle["validation"].as_str().unwrap_or("?"), lifecycle["proof"].as_str().unwrap_or("?"),
                            lifecycle["verification"].as_str().unwrap_or("?")).map_err(|e| e.to_string())?;
                        for profile in item["expectation"]["profiles"].as_array().into_iter()
                            .flatten().filter_map(serde_json::Value::as_str) {
                            let evidence = &item["profiles"][profile];
                            let summary = if evidence.is_null() {
                                "no profile evidence"
                            } else {
                                evidence["cfg"].as_str().unwrap_or("see JSON for profile evidence")
                            };
                            writeln!(out, "{id}    {profile}    {summary}")
                                .map_err(|e| e.to_string())?;
                            for control in evidence["single_row_controls"]
                                .as_array()
                                .into_iter()
                                .flatten()
                            {
                                let outcome = if control["detected"] == true {
                                    "detected"
                                } else {
                                    "survived"
                                };
                                writeln!(
                                    out,
                                    "    {outcome}    {} -> {}",
                                    control["input"], control["mutated_result"]
                                )
                                .map_err(|e| e.to_string())?;
                            }
                            if let Some(version) = evidence["operator_version"].as_u64() {
                                writeln!(out, "    operator version {version}")
                                    .map_err(|e| e.to_string())?;
                            }
                            for skip in evidence["skipped"].as_array().into_iter().flatten() {
                                writeln!(out, "    skipped    {skip}").map_err(|e|e.to_string())?;
                            }
                            if let Some(sites) = evidence["mutations"].as_array() {
                                if sites.is_empty() {
                                    writeln!(out, "    no supported mutation sites").map_err(|e|e.to_string())?;
                                }
                                for site in sites {
                                    let operator = site["operator"].as_str().unwrap_or("mutation");
                                    let outcome = site["outcome"].as_str().unwrap_or("see JSON");
                                    let reason = site["reason"].as_str().unwrap_or_default();
                                    writeln!(out, "    {operator}    byte {}    {outcome}    {reason}",site["offset"])
                                        .map_err(|e| e.to_string())?;
                                }
                            }
                        }
                    }
                    for gap in &assessment.gaps {
                        writeln!(out, "Gap    {gap}").map_err(|e| e.to_string())?;
                    }
                } else {
                    writeln!(out, "{report}").map_err(|e| e.to_string())?;
                }
                Ok(if assessment.gaps.is_empty() {
                    ExitCode::Pass
                } else {
                    ExitCode::GateFailed
                })
            })();
            result.unwrap_or_else(|e| {
                let _ = writeln!(err, "contracts expectations: {e}");
                ExitCode::ToolOrIntegrityError
            })
        }
        Commands::Scorecard(args) => scorecard_cmd::run(cli, args, out, err),

        // Wave 6 live native Rust M2 executable assurance engine (#297)
        Commands::Exec(args) => exec_cmd::run(cli, args, out, err),

        // #185 / #339 Feature Interference Matrix & user-specific shrinking
        Commands::Features(args) => features_cmd::run(cli, args, out, err),

        // #595 Formal Linux Kernel ABI contract, seccomp export & live host conformance
        Commands::KernelAbi(args) => kernel_abi_cmd::run(cli, args, out, err),
    }
}
