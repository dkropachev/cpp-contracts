//! Clean `clap::Args` subcommand tree (`contracts seastar {pilot, suite, coverage, verify-assets}`)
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
use crate::pilot::{
    build_seastar_pilot_config, run_seastar_pilot, verify_pilot_source_anchors,
    verify_seastar_pilot_receipt, SeastarPilotKind,
};
use crate::suite::{inspect_seastar_core_suite, resolve_seastar_core_area};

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

    /// Audit Seastar's 6 declared profiles and 5 known unlisted headers (replaces header-checks.cmake).
    Coverage(CoverageArgs),

    /// Verify embedded `.antt` constructive purity, SHA-256 manifests, harnesses, and fixtures.
    VerifyAssets(VerifyAssetsArgs),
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
        Command::VerifyAssets(vargs) => run_verify_assets(seastar_root, vargs, out),
        Command::Suite(sargs) => run_suite(seastar_root, sargs, out),
        Command::Coverage(cargs) => run_coverage(seastar_root, cargs, out),
        Command::Pilot(pargs) => run_pilot(seastar_root, pargs, out),
    }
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
