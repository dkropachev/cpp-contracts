//! Clean `clap::Args` subcommand tree (`contracts seastar {pilot, align-values, gate-methods, suite, coverage, verify-assets}`)
//! ready for direct mounting in `contracts-cli`.

use clap::{Subcommand, ValueEnum};
use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_exec::pilot::PilotEvidenceReceipt;
use contracts_schema::{read_regular_to_string, to_pretty_canonical_json_string};
use serde::Serialize;
use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};

use crate::coverage::audit_seastar_coverage_policy;
use crate::harnesses::{
    stage_all_harnesses, stage_core_suite_fixtures, verify_embedded_harnesses_and_fixtures,
    SEASTAR_CORE_FIXTURES, SEASTAR_FIXTURE_METADATA, SEASTAR_HARNESSES,
};
use crate::library::{
    embedded_seastar_manifest_sha256, stage_seastar_models, verify_embedded_seastar_manifest,
    EMBEDDED_ANTT_COUNT, EMBEDDED_MODEL_TOTAL,
};
use crate::matrix::run_seastar_executable_matrix;
use crate::pilot::{
    build_seastar_pilot_config, run_seastar_pilot, verify_pilot_source_anchors,
    verify_seastar_pilot_receipt, SeastarPilotKind,
};
use crate::suite::{inspect_seastar_core_suite, resolve_seastar_core_area};
use crate::verify::{run_seastar_full_verification, SeastarVerifyOptions};

/// Top-level `contracts seastar` CLI arguments.
#[derive(Debug, clap::Args)]
pub struct Args {
    #[command(subcommand)]
    pub command: Command,
}

/// Pilot selector value enum for `contracts seastar pilot`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum PilotArg {
    Align,
    Gate,
}

impl From<PilotArg> for SeastarPilotKind {
    fn from(value: PilotArg) -> Self {
        match value {
            PilotArg::Align => Self::Align,
            PilotArg::Gate => Self::Gate,
        }
    }
}

/// Subcommands under `contracts seastar`.
#[derive(Debug, Subcommand)]
pub enum Command {
    /// Run, verify, or inspect anchors for Seastar `align` and `gate` executable pilots.
    Pilot(PilotArgs),

    /// Validate Seastar's 7-area core-suite sidecars, anchors, boundaries, and progress separation.
    Suite(SuiteArgs),

    /// Check return bits of the unsigned 64-bit alignment pilot through object code.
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

    /// Check gate accounting, holder transfers and finalizers in an isolated header profile.
    GateMethods {
        #[arg(long)]
        profile: String,
        /// Repeat extraction and both kernel checks and compare the entire prior report.
        #[arg(long)]
        replay: Option<PathBuf>,
        #[arg(long)]
        json: bool,
    },

    /// Audit Seastar's 6 declared profiles and 5 known unlisted headers (replaces header-checks.cmake).
    Coverage(CoverageArgs),

    /// Verify embedded `.antt` constructive purity, SHA-256 manifests, harnesses, and fixtures.
    VerifyAssets(VerifyAssetsArgs),

    /// Run complete 6-profile source verification, incremental replay equivalence (#186), and coverage gate (#189).
    Verify(VerifyArgs),

    /// Check the 12 Seastar pilot builds and report missing preservation proofs (#210).
    Matrix(MatrixArgs),
}

#[derive(Debug, clap::Args)]
pub struct PilotArgs {
    #[command(subcommand)]
    pub action: PilotAction,
}

#[derive(Debug, Subcommand)]
pub enum PilotAction {
    /// Inspect real Seastar header/sidecar anchors and `#219` compiler boundaries without compiling.
    Anchors {
        #[arg(long, value_enum)]
        name: PilotArg,
        #[arg(long)]
        json: bool,
    },

    /// Execute the 4-stage axiom-clean Seastar executable pilot (`align` or `gate`).
    Run {
        #[arg(long, value_enum)]
        name: PilotArg,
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

    /// Re-verify a sealed Seastar pilot receipt across all 10 invalidation axes.
    Verify {
        #[arg(long)]
        receipt: PathBuf,
        #[arg(long)]
        workspace: PathBuf,
        #[arg(long, value_enum)]
        name: PilotArg,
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
    /// Optional single core area filter (short or canonical name, e.g. `gate` or `shard-ownership`).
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
    /// Optional staging directory to materialize embedded models, harnesses, and fixtures.
    #[arg(long)]
    pub stage_dir: Option<PathBuf>,
    /// Emit canonical JSON output.
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, clap::Args)]
pub struct VerifyArgs {
    /// Bind checked production images and Rattle correspondence builds from this local JSON plan.
    #[arg(long)]
    pub projection_plan: Option<PathBuf>,
    /// Restore a trusted production snapshot and recheck its live dependencies.
    #[arg(long, requires="projection_plan")]
    pub reuse_projections_sha256: Option<String>,
    /// Restore scoped-evidence.json using a digest retained from a trusted prior run.
    #[arg(long)]
    pub reuse_scoped_sha256: Option<String>,
    /// Output directory for incremental cache, replay bundles, and consolidated gate report.
    #[arg(long)]
    pub output: PathBuf,
    /// Worker limit for production compiler checks and incremental passes.
    #[arg(long, default_value_t = 4)]
    pub workers: usize,
    /// Optional directory containing configured 6-profile CMake builds (`<dir>/<profile>/compile_commands.json`).
    #[arg(long)]
    pub cmake_build_dir: Option<PathBuf>,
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
pub struct MatrixArgs {
    /// Output directory for all 12 pilot workspaces/receipts and the sealed matrix report.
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

/// Execute a `contracts seastar` subcommand against `seastar_root`.
///
/// Returns `Ok(true)` on pass, `Ok(false)` on policy/verification failure (exit 1),
/// or `Err(message)` on tool/input integrity error (exit 2).
pub fn execute(seastar_root: &Path, args: &Args, out: &mut impl Write) -> Result<bool, String> {
    match &args.command {
        Command::AlignValues {
            profile,
            output,
            json,
        } => {
            let report =
                crate::align::verify(seastar_root, profile, output).map_err(|e| e.to_string())?;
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
        Command::Decisions { profile } => {
            let report = crate::decisions::verify(seastar_root, profile).map_err(|e| e.to_string())?;
            let text = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
            writeln!(out, "{text}").map_err(|e| e.to_string())?;
            Ok(report["checks"].as_object().is_some_and(|checks|
                !checks.is_empty() && checks.values().all(|c| c["status"] == "conditional")))
        }
        Command::GetterBackend { profile, target, output, bazel_root } => {
            let report = crate::members::getter_backend(seastar_root, profile, target, output, bazel_root)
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
            let report = crate::gate::verify_gate_methods(seastar_root, profile)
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
        Command::VerifyAssets(vargs) => run_verify_assets(seastar_root, vargs, out),
        Command::Suite(sargs) => run_suite(seastar_root, sargs, out),
        Command::Coverage(cargs) => run_coverage(seastar_root, cargs, out),
        Command::Pilot(pargs) => run_pilot(seastar_root, pargs, out),
        Command::Verify(vargs) => run_full_verify(seastar_root, vargs, out),
        Command::Matrix(margs) => run_matrix(seastar_root, margs, out),
    }
}

fn run_full_verify(
    seastar_root: &Path,
    args: &VerifyArgs,
    out: &mut impl Write,
) -> Result<bool, String> {
    let toolchain = AnTTToolchain::discover().map_err(|e| e.to_string())?;
    let runner = AnTTRunner::new(toolchain);
    let opts = SeastarVerifyOptions {
        projection_plan: args.projection_plan.clone(),
        reuse_projections_sha256: args.reuse_projections_sha256.clone(),
        reuse_scoped_sha256: args.reuse_scoped_sha256.clone(),
        work_dir: args.output.clone(),
        max_workers: args.workers.max(1),
        cmake_build_dir: args.cmake_build_dir.clone(),
        source_revision: args.source_revision.clone(),
        allow_dirty: args.allow_dirty,
    };
    let report =
        run_seastar_full_verification(seastar_root, &runner, &opts).map_err(|e| e.to_string())?;
    if args.json {
        let rendered = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts seastar verify: {} (verdict={}, whole_project_complete={}, lint_errors={}, clean_misses={}, warm_hits={}, progress.discharged_by_safety={})",
            if report.gate_report.exit_code == 0 {
                "PASSED"
            } else {
                "FAILED"
            },
            report.overall_verdict,
            report.whole_project_complete,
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
    seastar_root: &Path,
    args: &MatrixArgs,
    out: &mut impl Write,
) -> Result<bool, String> {
    let toolchain = AnTTToolchain::discover().map_err(|e| e.to_string())?;
    let runner = AnTTRunner::new(toolchain);
    let result = run_seastar_executable_matrix(
        seastar_root,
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
            "contracts seastar matrix: {:?} ({} pilot cells across {} profiles, unconditional_proved={}, progress.discharged_by_safety={})",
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
    seastar_root: &Path,
    args: &VerifyAssetsArgs,
    out: &mut impl Write,
) -> Result<bool, String> {
    let _models = verify_embedded_seastar_manifest().map_err(|e| e.to_string())?;
    let _harnesses = verify_embedded_harnesses_and_fixtures().map_err(|e| e.to_string())?;

    let staged_dir = if let Some(ref dir) = args.stage_dir {
        let _ = stage_seastar_models(&dir.join("antt")).map_err(|e| e.to_string())?;
        let _ = stage_all_harnesses(&dir.join("harnesses"), seastar_root)
            .map_err(|e| e.to_string())?;
        let _ = stage_core_suite_fixtures(&dir.join("fixtures"), seastar_root)
            .map_err(|e| e.to_string())?;
        Some(dir.display().to_string())
    } else {
        None
    };

    let summary = AssetVerificationSummary {
        status: "passed",
        antt_count: EMBEDDED_ANTT_COUNT,
        model_total: EMBEDDED_MODEL_TOTAL,
        manifest_sha256: embedded_seastar_manifest_sha256(),
        harness_count: SEASTAR_HARNESSES.len(),
        fixture_count: SEASTAR_CORE_FIXTURES.len(),
        fixture_metadata_count: SEASTAR_FIXTURE_METADATA.len(),
        constructive_audit_passed: true,
        staged_dir,
    };

    if args.json {
        let rendered = to_pretty_canonical_json_string(&summary).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts seastar verify-assets: PASSED ({} .antt + 1 .rt models, {} harnesses, {} fixtures, constructive audit clean)",
            summary.antt_count, summary.harness_count, summary.fixture_count
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(true)
}

fn run_suite(seastar_root: &Path, args: &SuiteArgs, out: &mut impl Write) -> Result<bool, String> {
    let mut report = inspect_seastar_core_suite(seastar_root).map_err(|e| e.to_string())?;
    if let Some(ref filter) = args.area {
        let canonical = resolve_seastar_core_area(filter).map_err(|e| e.to_string())?;
        report.areas.retain(|k, _| k == canonical);
    }

    if args.json {
        let rendered = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts seastar suite: {} area(s) aligned (status={}, progress.discharged_by_safety={})",
            report.areas.len(),
            report.status,
            report.progress.discharged_by_safety
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(true)
}

fn run_coverage(
    seastar_root: &Path,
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
        audit_seastar_coverage_policy(seastar_root, listed.as_ref()).map_err(|e| e.to_string())?;
    if args.json {
        let rendered = to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
        writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
    } else {
        writeln!(
            out,
            "contracts seastar coverage: {} ({} profiles, {} known unlisted headers verified, {} discovered headers, proof_status={})",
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

fn run_pilot(seastar_root: &Path, args: &PilotArgs, out: &mut impl Write) -> Result<bool, String> {
    match &args.action {
        PilotAction::Anchors { name, json } => {
            let report =
                verify_pilot_source_anchors(seastar_root, (*name).into()).map_err(|e| e.to_string())?;
            if *json {
                let rendered =
                    to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
                writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
            } else {
                writeln!(
                    out,
                    "contracts seastar pilot anchors ({}): {} verified ready anchor(s), compiler_boundary_enforced={}, proof_status={}",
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
            let result = run_seastar_pilot(
                seastar_root,
                (*name).into(),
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
                    "contracts seastar pilot run ({}/{}): outcome={}, unconditional_proved={}, workspace={}",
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
            let expected_cfg = build_seastar_pilot_config(
                seastar_root,
                (*name).into(),
                profile,
                workspace.parent().unwrap_or(workspace),
                None,
                include_dirs.clone(),
                !*no_link_pie,
            )
            .map_err(|e| e.to_string())?;
            let report =
                verify_seastar_pilot_receipt(&parsed, seastar_root, workspace, &expected_cfg);
            if *json {
                let rendered =
                    to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?;
                writeln!(out, "{rendered}").map_err(|e| e.to_string())?;
            } else {
                writeln!(
                    out,
                    "contracts seastar pilot verify ({}/{}): valid={}, invalidated_axes={:?}",
                    report.pilot_name, report.profile_id, report.valid, report.invalidated_axes
                )
                .map_err(|e| e.to_string())?;
            }
            Ok(report.valid)
        }
    }
}
