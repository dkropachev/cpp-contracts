//! Clean `clap::Args` subcommand tree (`contracts cpp {prepare, verify, verify-binary, matrix, pilot, suite, coverage, verify-assets, align-values, gate-methods, decisions, getter-backend}`)
//! mounted in `contracts-cli`.

use clap::Subcommand;
use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_exec::linked::{verify_linked_binary_deployment, BinaryDeploymentVerifyOptions};
use contracts_exec::pilot::PilotEvidenceReceipt;
use contracts_schema::{atomic_write_json, read_regular_to_string, to_pretty_canonical_json_string};
use serde::Serialize;
use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};

use crate::coverage::audit_cpp_coverage_policy_with_overlay;
use crate::harnesses::{
    stage_all_harnesses, stage_core_suite_fixtures, verify_project_harnesses_and_fixtures,
};
use crate::library::{stage_project_models, verify_project_manifest};
use crate::matrix::run_cpp_executable_matrix;
use crate::pilot::{
    build_cpp_pilot_config, run_cpp_pilot, verify_cpp_pilot_receipt, verify_pilot_source_anchors,
};
use crate::project::CppProjectConfig;
use crate::suite::{inspect_cpp_core_suite, resolve_cpp_core_area};
use crate::verify::{CppVerifyOptions, Outcome, PreparationStage};

/// Top-level `contracts cpp` CLI arguments.
#[derive(Debug, clap::Args)]
pub struct Args {
    #[command(subcommand)]
    pub command: Command,
}

/// Subcommands under `contracts cpp`.
#[derive(Debug, Subcommand)]
pub enum Command {
    /// Run the paired generic C++ VC benchmark and emit the sealed JSON report.
    VcBenchmark {
        /// Run automatic mutation controls separately from the paired cases.
        #[arg(long)]
        mutations: bool,
        /// Require a byte-for-byte match with fresh mutation controls.
        #[arg(long, requires = "mutations")]
        replay: Option<PathBuf>,
    },
    /// Run, verify, or inspect anchors for configured C++ executable pilots.
    Pilot(PilotArgs),

    /// Validate configured C++ core-suite sidecars, anchors, boundaries, and progress separation.
    Suite(SuiteArgs),

    /// Check return bits of the configured unsigned 64-bit alignment pilot through object code.
    AlignValues {
        #[arg(long)]
        profile: String,
        #[arg(long)]
        output: PathBuf,
        #[arg(long)]
        json: bool,
    },

    /// Check decision tables, zero-count bounds and byte reversals from contracts/decisions.json.
    Decisions {
        #[arg(long)]
        profile: String,
    },

    /// Build the checked Rattle projection of a byte getter at a live target.
    GetterBackend {
        #[arg(long)]
        profile: String,
        #[arg(long)]
        target: String,
        #[arg(long)]
        output: PathBuf,
        #[arg(long)]
        bazel_root: PathBuf,
    },

    /// Check reviewed gate accounting, holder transfers and finalizers in an isolated header profile.
    GateMethods {
        #[arg(long)]
        profile: String,
        /// Repeat extraction and both kernel checks and compare the entire prior report.
        #[arg(long)]
        replay: Option<PathBuf>,
        #[arg(long)]
        json: bool,
    },

    /// Audit declared C++ profiles and known unlisted headers.
    Coverage(CoverageArgs),

    /// Verify repository `.antt` constructive purity, SHA-256 manifests, harnesses, and fixtures.
    VerifyAssets(VerifyAssetsArgs),

    /// Prepare fresh evidence for a later verification. Does not run the release gate.
    Prepare {
        #[arg(value_enum)]
        stage: PreparationStage,
        #[command(flatten)]
        inputs: VerificationInputs,
    },

    /// Run complete multi-profile C++ source verification, incremental replay equivalence (#186), and coverage gate (#189).
    Verify(VerifyArgs),

    /// Verify a linked ELF64 executable against a deployment manifest, pinned `.so` digests, WS-2 kernel receipt, and `uninstantiated-template-unit == 0` (#599).
    VerifyBinary(VerifyBinaryArgs),

    /// Directly verify declared `[[generated_sources]]` (e.g. Ragel/protoc C++ outputs) with dual-SHA binding and FSM bounds/termination audits.
    Generated(GeneratedArgs),

    /// Run configured C++ pilot matrix builds and report missing preservation proofs (#210).
    Matrix(MatrixArgs),
}

#[derive(Debug, clap::Args)]
pub struct PilotArgs {
    #[command(subcommand)]
    pub action: PilotAction,
}

#[derive(Debug, Subcommand)]
pub enum PilotAction {
    /// Inspect real header/sidecar anchors and `#219` compiler boundaries without compiling.
    Anchors {
        #[arg(long)]
        name: String,
        #[arg(long)]
        json: bool,
    },

    /// Execute the 4-stage axiom-clean C++ executable pilot declared in `contracts/cpp-project.toml`.
    Run {
        #[arg(long)]
        name: String,
        #[arg(long, default_value = "c++23-dev")]
        profile: String,
        #[arg(long)]
        output: PathBuf,
        #[arg(long)]
        clang: Option<PathBuf>,
        #[arg(long = "include-dir")]
        include_dirs: Vec<PathBuf>,
        #[arg(long)]
        no_link_pie: bool,
        #[arg(long)]
        json: bool,
    },

    /// Re-verify a sealed C++ pilot receipt across all 10 invalidation axes.
    Verify {
        #[arg(long)]
        receipt: PathBuf,
        #[arg(long)]
        workspace: PathBuf,
        #[arg(long)]
        name: String,
        #[arg(long)]
        profile: String,
        #[arg(long = "include-dir")]
        include_dirs: Vec<PathBuf>,
        #[arg(long)]
        no_link_pie: bool,
        #[arg(long)]
        json: bool,
    },
}

#[derive(Debug, clap::Args)]
pub struct SuiteArgs {
    /// Optional single core area filter (short or canonical name).
    #[arg(long)]
    pub area: Option<String>,
    /// Emit canonical JSON output.
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, clap::Args)]
pub struct CoverageArgs {
    /// Optional newline-delimited list of CMake-listed headers for strict unlisted-header auditing.
    #[arg(long)]
    pub headers_file: Option<PathBuf>,
    /// Emit canonical JSON output.
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, clap::Args)]
pub struct VerifyAssetsArgs {
    /// Optional staging directory to materialize verified models, harnesses, and fixtures.
    #[arg(long)]
    pub stage_dir: Option<PathBuf>,
    /// Emit canonical JSON output.
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, clap::Args)]
pub struct VerifyArgs {
    #[command(flatten)]
    pub inputs: VerificationInputs,
    /// Restore a trusted production snapshot and recheck its live dependencies.
    #[arg(long, requires = "projection_plan")]
    pub reuse_projections_sha256: Option<String>,
    /// Restore scoped-evidence.json using a digest retained from a trusted prior run.
    #[arg(long)]
    pub reuse_scoped_sha256: Option<String>,
}

#[derive(Debug, clap::Args)]
pub struct VerificationInputs {
    /// Bind checked production images and Rattle correspondence builds from this local JSON plan.
    #[arg(long)]
    pub projection_plan: Option<PathBuf>,
    /// Output directory for incremental cache, replay bundles, and consolidated gate report.
    #[arg(long)]
    pub output: PathBuf,
    /// Worker limit for production compiler checks and incremental passes.
    #[arg(long, default_value_t = 4)]
    pub workers: usize,
    /// Optional directory containing configured CMake profile builds (`<dir>/<profile>/compile_commands.json`).
    #[arg(long, conflicts_with = "compile_commands")]
    pub cmake_build_dir: Option<PathBuf>,
    /// Direct path to a single `compile_commands.json` file (for non-CMake / Kbuild / Makefile C/C++ projects).
    #[arg(long, conflicts_with = "cmake_build_dir")]
    pub compile_commands: Option<PathBuf>,
    /// Optional explicit 40-hex Git source revision (useful for read-only worktree container mounts).
    #[arg(long)]
    pub source_revision: Option<String>,
    /// Allow dirty git working tree during local development runs.
    #[arg(long)]
    pub allow_dirty: bool,
    /// Emit canonical JSON output.
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, clap::Args)]
pub struct VerifyBinaryArgs {
    /// Path to the linked ELF64 executable (`ET_EXEC` or `ET_DYN` PIE).
    #[arg(long)]
    pub binary: PathBuf,
    /// Path to the strict `deployment-manifest.toml` pinning target arch, compiler, flags, platform/AMI, and `.so`/`.a` digests.
    #[arg(long)]
    pub manifest: PathBuf,
    /// Optional path to `scoped-evidence.json` or M2 target-binding JSON to enforce `uninstantiated-template-unit == 0`.
    #[arg(long)]
    pub scoped_evidence: Option<PathBuf>,
    /// Optional path to a WS-2 `KernelConformanceReceipt` JSON file.
    #[arg(long)]
    pub kernel_receipt: Option<PathBuf>,
    /// Optional destination path to write the sealed `BinaryDeploymentCertificate` JSON.
    #[arg(long)]
    pub output: Option<PathBuf>,
    /// Emit canonical JSON output.
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, clap::Args)]
pub struct GeneratedArgs {
    /// Directory containing configured CMake profile builds (`<dir>/<profile>/...`).
    #[arg(long)]
    pub cmake_build_dir: PathBuf,
    /// Optional single profile ID filter (defaults to all declared profiles).
    #[arg(long)]
    pub profile: Option<String>,
    /// Optional incremental cache directory for dual-SHA cache persistence.
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// Emit canonical JSON output.
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, clap::Args)]
pub struct MatrixArgs {
    /// Output directory for all pilot workspaces/receipts and the sealed matrix report.
    #[arg(long)]
    pub output: PathBuf,
    /// Optional explicit clang++ binary path.
    #[arg(long)]
    pub clang: Option<PathBuf>,
    /// Extra include directories passed to clang++.
    #[arg(long = "include-dir")]
    pub include_dirs: Vec<PathBuf>,
    /// Disable PIE executable linking in Stage 3.
    #[arg(long)]
    pub no_link_pie: bool,
    /// Emit canonical JSON output.
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, Serialize)]
struct AssetVerificationSummary {
    status: &'static str,
    antt_count: usize,
    model_total: usize,
    manifest_sha256: String,
    harness_count: usize,
    fixture_count: usize,
    fixture_metadata_count: usize,
    constructive_audit_passed: bool,
    staged_dir: Option<String>,
}

/// Execute a `contracts cpp` subcommand against `repo_root`.
///
/// Returns `Ok(true)` on pass, `Ok(false)` on policy/verification failure (exit 1),
/// or `Err(message)` on tool/input integrity error (exit 2).
pub fn execute(repo_root: &Path, args: &Args, out: &mut impl Write) -> Result<bool, String> {
    execute_with_contracts_dir(repo_root, None, args, out)
}

/// Execute a `contracts cpp` subcommand against `repo_root` with an optional
/// external `--contracts-dir` overlay holding `contracts.toml`, `cpp-project.toml`,
/// `boundaries.toml`, and `*.contracts.hpp` sidecars.
pub fn execute_with_contracts_dir(
    repo_root: &Path,
    contracts_dir: Option<&Path>,
    args: &Args,
    out: &mut impl Write,
) -> Result<bool, String> {
    let contracts_root = contracts_dir.unwrap_or(repo_root);
    match &args.command {
        Command::AlignValues {
            profile,
            output,
            json,
        } => {
            let report =
                crate::align::verify(repo_root, profile, output).map_err(|e| e.to_string())?;
            if *json {
                let rendered =
                    to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
                writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
            } else {
                writeln!(out, "{profile} align u64 return-bit correspondence is conditional. Executable behavior remains unproved.")
                    .map_err(|e| e.to_string())?;
            }
            Ok(true)
        }
        Command::VcBenchmark { mutations, replay } => {
            if *mutations {
                let report = contracts_verify::vc::benchmark::mutations::run()?;
                let text = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
                if let Some(path) = replay {
                    let saved = read_regular_to_string(path).map_err(|e| e.to_string())?;
                    if saved.strip_suffix('\n') != Some(text.as_str()) {
                        return Err("mutation benchmark differs from fresh replay".into());
                    }
                }
                writeln!(out, "{text}").map_err(|e| e.to_string())?;
                return Ok(true);
            }
            use contracts_verify::vc::{discover_clang_driver, VcBenchmarkSuite};

            let runner = contracts_antt::AnTTRunner::discover().map_err(|e| e.to_string())?;
            let clang = discover_clang_driver().map_err(|e| e.to_string())?;
            let report = VcBenchmarkSuite::standard_systems_cpp_suite()
                .run(&clang, Some(&runner))
                .map_err(|e| e.to_string())?;
            let text = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
            writeln!(out, "{text}").map_err(|e| e.to_string())?;
            Ok(report.total > 0
                && report.buggy_refuted == report.total
                && report.fixed_verified == report.total
                && report.dual_kernel_verified_cases == report.total
                && !report.progress_discharged_by_safety
                && !report.allow_axioms_used
                && !report.allow_holes_used)
        }
        Command::Decisions { profile } => {
            let report =
                crate::decisions::verify(repo_root, profile).map_err(|e| e.to_string())?;
            let text = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
            writeln!(out, "{text}").map_err(|e| e.to_string())?;
            Ok(report["checks"].as_object().is_some_and(|checks| {
                !checks.is_empty() && checks.values().all(|c| c["status"] == "conditional")
            }))
        }
        Command::GetterBackend {
            profile,
            target,
            output,
            bazel_root,
        } => {
            let report =
                crate::members::getter_backend(repo_root, profile, target, output, bazel_root)
                    .map_err(|e| e.to_string())?;
            let text = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
            writeln!(out, "{text}").map_err(|e| e.to_string())?;
            Ok(true)
        }
        Command::GateMethods {
            profile,
            replay,
            json,
        } => {
            let prior = replay
                .as_ref()
                .map(|path| {
                    let raw = read_regular_to_string(path).map_err(|e| e.to_string())?;
                    serde_json::from_str::<serde_json::Value>(&raw).map_err(|e| e.to_string())
                })
                .transpose()?;
            let report = crate::gate::verify_gate_methods(repo_root, profile)
                .map_err(|e| e.to_string())?;
            if prior.is_some_and(|saved| saved != report) {
                return Err(format!(
                    "gate source evidence differs from fresh replay for {profile}"
                ));
            }
            if *json {
                let rendered =
                    to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
                writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
            } else {
                writeln!(out, "{profile} gate methods and finite drain are conditional. Progress and executable behavior remain unproved.")
                    .map_err(|e| e.to_string())?;
            }
            Ok(true)
        }
        Command::VerifyAssets(vargs) => run_verify_assets(contracts_root, vargs, out),
        Command::Suite(sargs) => run_suite(repo_root, sargs, out),
        Command::Coverage(cargs) => run_coverage(repo_root, contracts_dir, cargs, out),
        Command::Pilot(pargs) => run_pilot(repo_root, pargs, out),
        Command::Prepare { stage, inputs } => run_verification(
            repo_root,
            contracts_dir,
            inputs,
            Some(*stage),
            None,
            None,
            out,
        ),
        Command::Verify(vargs) => run_verification(
            repo_root,
            contracts_dir,
            &vargs.inputs,
            None,
            vargs.reuse_projections_sha256.clone(),
            vargs.reuse_scoped_sha256.clone(),
            out,
        ),
        Command::VerifyBinary(bargs) => run_verify_binary(repo_root, bargs, out),
        Command::Generated(gargs) => run_generated(repo_root, gargs, out),
        Command::Matrix(margs) => run_matrix(repo_root, margs, out),
    }
}

fn resolve_input_path(repo_root: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() || path.exists() {
        path.to_path_buf()
    } else {
        let joined = repo_root.join(path);
        if joined.exists() {
            joined
        } else {
            path.to_path_buf()
        }
    }
}

fn run_verify_binary(
    repo_root: &Path,
    args: &VerifyBinaryArgs,
    out: &mut impl Write,
) -> Result<bool, String> {
    let opts = BinaryDeploymentVerifyOptions {
        binary_path: resolve_input_path(repo_root, &args.binary),
        manifest_path: resolve_input_path(repo_root, &args.manifest),
        scoped_evidence_path: args
            .scoped_evidence
            .as_deref()
            .map(|p| resolve_input_path(repo_root, p)),
        kernel_receipt_path: args
            .kernel_receipt
            .as_deref()
            .map(|p| resolve_input_path(repo_root, p)),
    };

    let cert = verify_linked_binary_deployment(&opts).map_err(|e| e.to_string())?;
    if let Some(ref dest) = args.output {
        atomic_write_json(dest, &cert).map_err(|e| {
            format!(
                "failed to write BinaryDeploymentCertificate to `{}`: {e}",
                dest.display()
            )
        })?;
    }

    if args.json {
        let rendered = to_pretty_canonical_json_string(&cert).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts cpp verify-binary: {} (arch={}, profile={}, can_link={}, dt_needed={}, linked_targets={}, direct_elf={}, inlined_dwarf={}, uninstantiated_template_unit={}, unconditional_proved={}, violations={}, fingerprint={})",
            if cert.passed { "PASSED" } else { "FAILED" },
            cert.target_arch,
            cert.build_profile,
            cert.can_link_passed,
            cert.binary.dt_needed.len(),
            cert.linked_target_count,
            cert.direct_elf_symbol_count,
            cert.inlined_dwarf_subprogram_count,
            cert.uninstantiated_template_unit_count,
            cert.unconditional_proved,
            cert.violations.len(),
            &cert.certificate_fingerprint[..16]
        )
        .map_err(|e| e.to_string())?;
        for v in &cert.violations {
            writeln!(
                out,
                "  - [{}] {}{}",
                v.code,
                v.target
                    .as_deref()
                    .map(|t| format!("target={t}: "))
                    .unwrap_or_default(),
                v.message
            )
            .map_err(|e| e.to_string())?;
        }
    }

    Ok(cert.passed)
}

fn run_generated(
    repo_root: &Path,
    args: &GeneratedArgs,
    out: &mut impl Write,
) -> Result<bool, String> {
    let toolchain = AnTTToolchain::discover().map_err(|e| e.to_string())?;
    let runner = AnTTRunner::new(toolchain);
    let report = crate::generated::run_generated_verification(
        repo_root,
        &runner,
        &args.cmake_build_dir,
        args.profile.as_deref(),
        args.cache_dir.as_deref(),
    )
    .map_err(|e| e.to_string())?;
    if args.json {
        let rendered = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts cpp generated: {} ({} generated source(s) across {} profile(s), {} exit checks, {} FSMs, {} functional refutations, cache_hits={}, cache_misses={}, progress.discharged_by_safety={})",
            if report.total_functional_refutations == 0 { "PASSED" } else { "FAILED" },
            report.total_generated_sources,
            report.profiles.len(),
            report.total_verified_targets,
            report.total_fsm_verified,
            report.total_functional_refutations,
            report.total_cache_hits,
            report.total_cache_misses,
            report.progress_discharged_by_safety
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(report.total_functional_refutations == 0)
}

fn run_verification(
    repo_root: &Path,
    contracts_dir: Option<&Path>,
    args: &VerificationInputs,
    preparation: Option<PreparationStage>,
    reuse_projections_sha256: Option<String>,
    reuse_scoped_sha256: Option<String>,
    out: &mut impl Write,
) -> Result<bool, String> {
    let toolchain = AnTTToolchain::discover().map_err(|e| e.to_string())?;
    let runner = AnTTRunner::new(toolchain);
    let opts = CppVerifyOptions {
        contracts_dir: contracts_dir.map(Path::to_path_buf),
        projection_plan: args.projection_plan.clone(),
        reuse_projections_sha256,
        reuse_scoped_sha256,
        work_dir: args.output.clone(),
        max_workers: args.workers.max(1),
        cmake_build_dir: args.cmake_build_dir.clone(),
        compile_commands: args.compile_commands.clone(),
        source_revision: args.source_revision.clone(),
        allow_dirty: args.allow_dirty,
    };
    let report = match crate::verify::run(repo_root, &runner, &opts, preparation)
        .map_err(|e| e.to_string())?
    {
        Outcome::Verified(report) => report,
        Outcome::Prepared(receipt) => {
            let text = if args.json {
                to_pretty_canonical_json_string(&receipt).map_err(|e| e.to_string())?
            } else {
                format!(
                    "Prepared {:?} snapshot {}. Release gate has not run.",
                    receipt.stage, receipt.snapshot_sha256
                )
            };
            writeln!(out, "{text}").map_err(|e| e.to_string())?;
            return Ok(true);
        }
    };
    if args.json {
        let rendered = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts cpp verify: {} (verdict={}, whole_project_complete={}, proved_pure={}, conditional_tcb={}, unverified_tcb={}, spec_premises={}, lint_errors={}, clean_misses={}, warm_hits={}, progress.discharged_by_safety={})",
            if report.gate_report.exit_code == 0 {
                "PASSED"
            } else {
                "FAILED"
            },
            report.overall_verdict,
            report.whole_project_complete,
            report.proved_pure_targets,
            report.conditional_tcb_targets,
            report.unverified_tcb_boundaries,
            report.specification_premises,
            report.lint_error_count,
            report.clean_cache_misses,
            report.warm_cache_hits,
            report.progress.discharged_by_safety
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(report.gate_report.exit_code == 0 && report.whole_project_complete)
}

fn run_matrix(
    repo_root: &Path,
    args: &MatrixArgs,
    out: &mut impl Write,
) -> Result<bool, String> {
    let toolchain = AnTTToolchain::discover().map_err(|e| e.to_string())?;
    let runner = AnTTRunner::new(toolchain);
    let result = run_cpp_executable_matrix(
        repo_root,
        &args.output,
        &runner,
        args.clang.clone(),
        args.include_dirs.clone(),
        !args.no_link_pie,
    )
    .map_err(|e| e.to_string())?;
    if args.json {
        let rendered = to_pretty_canonical_json_string(&result).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts cpp matrix: {:?} ({} pilot cells across {} profiles, unconditional_proved={}, progress.discharged_by_safety={})",
            result.overall_verdict,
            result.pilot_runs.len(),
            result.declared_profiles.len(),
            result.unconditional_proved,
            result.progress.discharged_by_safety
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(result.overall_verdict == contracts_exec::matrix::MatrixVerdict::CompleteConditional)
}

fn run_verify_assets(
    repo_root: &Path,
    args: &VerifyAssetsArgs,
    out: &mut impl Write,
) -> Result<bool, String> {
    let project = CppProjectConfig::load(repo_root).map_err(|e| e.to_string())?;
    let verified = verify_project_manifest(repo_root).map_err(|e| e.to_string())?;
    let _harnesses = verify_project_harnesses_and_fixtures(repo_root).map_err(|e| e.to_string())?;

    let staged_dir = if let Some(ref dir) = args.stage_dir {
        let _ = stage_project_models(repo_root, &dir.join("antt")).map_err(|e| e.to_string())?;
        let _ = stage_all_harnesses(repo_root, &dir.join("harnesses"))
            .map_err(|e| e.to_string())?;
        let _ = stage_core_suite_fixtures(repo_root, &dir.join("fixtures"))
            .map_err(|e| e.to_string())?;
        Some(dir.display().to_string())
    } else {
        None
    };

    let summary = AssetVerificationSummary {
        status: "passed",
        antt_count: verified.antt_count,
        model_total: verified.antt_count + verified.rt_count,
        manifest_sha256: verified.manifest_sha256,
        harness_count: project.assets.harnesses.len(),
        fixture_count: project.assets.fixtures.len(),
        fixture_metadata_count: project.assets.fixture_metadata.len(),
        constructive_audit_passed: true,
        staged_dir,
    };

    if args.json {
        let rendered = to_pretty_canonical_json_string(&summary).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts cpp verify-assets: PASSED ({} .antt + {} .rt models, {} harnesses, {} fixtures, constructive audit clean)",
            summary.antt_count,
            verified.rt_count,
            summary.harness_count,
            summary.fixture_count
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(true)
}

fn run_suite(repo_root: &Path, args: &SuiteArgs, out: &mut impl Write) -> Result<bool, String> {
    let project = CppProjectConfig::load(repo_root).map_err(|e| e.to_string())?;
    let mut report = inspect_cpp_core_suite(repo_root).map_err(|e| e.to_string())?;
    if let Some(ref filter) = args.area {
        let canonical = resolve_cpp_core_area(&project, filter).map_err(|e| e.to_string())?;
        report.areas.retain(|k, _| k == &canonical);
    }

    if args.json {
        let rendered = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts cpp suite: {} area(s) aligned (status={}, progress.discharged_by_safety={})",
            report.areas.len(),
            report.status,
            report.progress.discharged_by_safety
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(true)
}

fn run_coverage(
    repo_root: &Path,
    contracts_dir: Option<&Path>,
    args: &CoverageArgs,
    out: &mut impl Write,
) -> Result<bool, String> {
    let listed = if let Some(ref path) = args.headers_file {
        let raw = read_regular_to_string(path).map_err(|e| e.to_string())?;
        let set: BTreeSet<String> = raw
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(ToString::to_string)
            .collect();
        Some(set)
    } else {
        None
    };

    let report =
        audit_cpp_coverage_policy_with_overlay(repo_root, contracts_dir, listed.as_ref())
            .map_err(|e| e.to_string())?;
    if args.json {
        let rendered = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts cpp coverage: {} ({} profiles, {} known unlisted headers verified, {} discovered headers, proof_status={})",
            if report.passed { "PASSED" } else { "FAILED" },
            report.declared_profiles.len(),
            report.known_unlisted_headers.len(),
            report.header_policy.discovered_headers.len(),
            report.proof_status
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(report.passed)
}

fn run_pilot(repo_root: &Path, args: &PilotArgs, out: &mut impl Write) -> Result<bool, String> {
    match &args.action {
        PilotAction::Anchors { name, json } => {
            let report =
                verify_pilot_source_anchors(repo_root, name).map_err(|e| e.to_string())?;
            if *json {
                let rendered =
                    to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
                writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
            } else {
                writeln!(
                    out,
                    "contracts cpp pilot anchors ({}): {} verified ready anchor(s), compiler_boundary_enforced={}, proof_status={}",
                    report.pilot,
                    report.verified_anchors.len(),
                    report.compiler_boundary_enforced,
                    report.proof_status
                )
                .map_err(|e| e.to_string())?;
            }
            Ok(true)
        }
        PilotAction::Run {
            name,
            profile,
            output,
            clang,
            include_dirs,
            no_link_pie,
            json,
        } => {
            let toolchain = AnTTToolchain::discover().map_err(|e| e.to_string())?;
            let runner = AnTTRunner::new(toolchain);
            let result = run_cpp_pilot(
                repo_root,
                name,
                profile,
                output,
                &runner,
                clang.clone(),
                include_dirs.clone(),
                !*no_link_pie,
            )
            .map_err(|e| e.to_string())?;
            if *json {
                let rendered =
                    to_pretty_canonical_json_string(&result.receipt).map_err(|e| e.to_string())?;
                writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
            } else {
                writeln!(
                    out,
                    "contracts cpp pilot run ({}/{}): outcome={}, unconditional_proved={}, workspace={}",
                    result.pilot,
                    result.receipt.profile_id,
                    result.receipt.executable_outcome,
                    result.receipt.unconditional_proved,
                    result.workspace_dir.display()
                )
                .map_err(|e| e.to_string())?;
            }
            Ok(true)
        }
        PilotAction::Verify {
            receipt,
            workspace,
            name,
            profile,
            include_dirs,
            no_link_pie,
            json,
        } => {
            let raw = read_regular_to_string(receipt).map_err(|e| e.to_string())?;
            let parsed: PilotEvidenceReceipt =
                serde_json::from_str(&raw).map_err(|e| format!("invalid pilot receipt JSON: {e}"))?;
            let expected_cfg = build_cpp_pilot_config(
                repo_root,
                name,
                profile,
                workspace.parent().unwrap_or(workspace),
                None,
                include_dirs.clone(),
                !*no_link_pie,
            )
            .map_err(|e| e.to_string())?;
            let report =
                verify_cpp_pilot_receipt(&parsed, repo_root, workspace, &expected_cfg);
            if *json {
                let rendered =
                    to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
                writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
            } else {
                writeln!(
                    out,
                    "contracts cpp pilot verify ({}/{}): valid={}, invalidated_axes={:?}",
                    report.pilot_name, report.profile_id, report.valid, report.invalidated_axes
                )
                .map_err(|e| e.to_string())?;
            }
            Ok(report.valid)
        }
    }
}
