//! Complete `clap` derive CLI tree for `contracts` and `cargo contracts`.

use clap::{ArgAction, Args, Parser, Subcommand, ValueEnum};
use std::path::PathBuf;

use crate::container::ContainerMode;

/// Output rendering format across CLI commands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum OutputFormat {
    Human,
    Table,
    Json,
    Markdown,
    Sarif,
}

/// Target project language for `contracts init`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum InitLang {
    Cpp,
    Rust,
}

/// Build system for `contracts init`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum InitBuild {
    Cmake,
    Cargo,
}

/// Native Rust CLI for C++ and Rust formal contract verification.
#[derive(Debug, Parser)]
#[command(
    name = "contracts",
    version,
    about = "Native Rust CLI for C++ and Rust formal contract verification"
)]
pub struct Cli {
    /// Explicit path to contracts.toml (default: discover upward from root/CWD)
    #[arg(long, global = true)]
    pub config: Option<PathBuf>,

    /// Repository root directory (default: current working directory)
    #[arg(long, global = true)]
    pub root: Option<PathBuf>,

    /// Output directory for run artifacts or generated files
    #[arg(long, global = true)]
    pub output: Option<PathBuf>,

    /// Output format (human, table, json, markdown, sarif)
    #[arg(long, global = true, value_enum, default_value_t = OutputFormat::Human)]
    pub format: OutputFormat,

    /// Toolchain container delegation mode (auto, always, never)
    #[arg(long, global = true, value_enum, default_value_t = ContainerMode::Auto)]
    pub container: ContainerMode,

    /// Increase diagnostic verbosity (-v, -vv)
    #[arg(short = 'v', long, global = true, action = ArgAction::Count)]
    pub verbose: u8,

    /// Suppress non-essential output
    #[arg(short = 'q', long, global = true)]
    pub quiet: bool,

    #[command(subcommand)]
    pub command: Commands,
}

#[derive(Debug, Subcommand)]
pub enum Commands {
    /// Initialize contracts.toml, contracts/boundaries.toml, and CI workflow
    Init(InitArgs),

    /// Validate, audit, diff, or convert trust/impossibility boundary registries (#211-#219)
    Boundaries(BoundariesArgs),

    /// Validate a sealed run directory and render table/Markdown/JSON/SARIF reports
    Report(ReportArgs),

    /// Diagnose contracts.toml, host toolchain versions, and container delegation
    Doctor(DoctorArgs),

    /// Extract durable multi-profile C++/Rust function inventory (Wave 3, #294)
    Inventory(InventoryArgs),

    /// Scaffold sidecar contract stubs non-destructively from an inventory JSON
    Scaffold(ScaffoldArgs),

    /// Show annotation readiness backlog (pending vs ready, never proof verdicts)
    Backlog(BacklogArgs),

    /// Lint sidecar contract syntax, hygiene, and bindings
    Lint(LintArgs),

    /// Fast frontend contract & binding check without full proof dispatch (Wave 3, #294)
    Check(CheckArgs),

    /// Run dual-kernel AnTT verification against extracted source models (Wave 4, #295)
    Verify(VerifyArgs),

    /// Run adversarial contract mutation checks (Wave 4, #295)
    Mutate(MutateArgs),

    /// Export or inspect self-contained two-phase replay verification bundles
    Bundle(BundleArgs),

    /// Replay a sealed verification bundle fail-closed (Phase 1 integrity check)
    Replay(ReplayArgs),

    /// Run bounded PR incremental verification CI lane
    Ci(CiArgs),

    /// Run whole-library complete-coverage gate and budget checks
    Gate(GateArgs),

    /// Run M2 executable assurance pipelines (IR, x86-64, concurrency, pilots) (Wave 6, #297)
    Exec(ExecArgs),
}

#[derive(Debug, Args)]
pub struct InitArgs {
    /// Project language (`cpp` or `rust`)
    #[arg(long, value_enum)]
    pub lang: InitLang,

    /// Build system (`cmake` or `cargo`; defaults based on `--lang`)
    #[arg(long, value_enum)]
    pub build: Option<InitBuild>,

    /// Project name (defaults to directory basename)
    #[arg(long)]
    pub name: Option<String>,

    /// Overwrite existing generated files (still refuses symlinks)
    #[arg(long)]
    pub force: bool,
}

#[derive(Debug, Args)]
pub struct BoundariesArgs {
    #[command(subcommand)]
    pub command: BoundariesCommand,
}

#[derive(Debug, Subcommand)]
pub enum BoundariesCommand {
    /// Validate a boundary registry (.toml or .json) fail-closed
    Validate {
        /// Path to boundaries.toml or impossible-and-trusted.json
        #[arg(long)]
        registry: Option<PathBuf>,

        /// Skip on-disk source path existence verification
        #[arg(long)]
        no_path_check: bool,
    },

    /// Audit a verification report JSON against a boundary registry
    Audit {
        /// Path to boundaries.toml or impossible-and-trusted.json
        #[arg(long)]
        registry: Option<PathBuf>,

        /// Path to verification report JSON
        #[arg(long)]
        report: PathBuf,

        /// Skip on-disk source path existence verification on registry
        #[arg(long)]
        no_path_check: bool,
    },

    /// Diff base and head boundary registries and fail closed on any weakening/hollowing
    Diff {
        /// Path to base boundary registry (.toml or .json)
        #[arg(long)]
        base: PathBuf,

        /// Path to head boundary registry (.toml or .json)
        #[arg(long)]
        head: PathBuf,

        /// Skip on-disk source path existence verification
        #[arg(long)]
        no_path_check: bool,
    },

    /// Convert a legacy JSON boundary registry into canonical boundaries.toml
    Convert {
        /// Input JSON boundary registry
        #[arg(long)]
        input: PathBuf,

        /// Output TOML file path (writes atomically, refusing symlinks)
        #[arg(long)]
        output: PathBuf,

        /// Skip on-disk source path existence verification
        #[arg(long)]
        no_path_check: bool,
    },
}

#[derive(Debug, Args)]
pub struct ReportArgs {
    /// Path to a sealed contract run directory containing run.json
    #[arg(long)]
    pub run: PathBuf,

    /// Output format override (human, table, markdown, json, sarif)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct DoctorArgs {
    /// Evaluate container delegation plan and show container command preview
    #[arg(long)]
    pub check_container: bool,
}

// --- Wave 2–6 Stub Argument Definitions ---

#[derive(Debug, Args)]
pub struct InventoryArgs {
    #[arg(long)]
    pub all_profiles: bool,
    #[arg(long)]
    pub profile: Option<String>,
    #[arg(long)]
    pub compile_commands: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub struct ScaffoldArgs {
    /// Path to schema-1 inventory/backlog JSON file
    #[arg(long)]
    pub from_inventory: PathBuf,

    /// Dry-run fail-closed check: exit 1 if scaffolding is out of date
    #[arg(long)]
    pub check: bool,

    /// Output format override (human, table, json, markdown)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct BacklogArgs {
    /// Optional paths (sidecar files, source files, or directories) to scan
    pub paths: Vec<PathBuf>,

    /// List individual pending targets with file:line and qualified name
    #[arg(long)]
    pub pending: bool,

    /// Show per-subsystem annotation readiness breakdown
    #[arg(long)]
    pub by_subsystem: bool,

    /// Exit 1 when any pending target remains
    #[arg(long)]
    pub fail_on_pending: bool,

    /// Output format override (human, table, json, markdown)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct LintArgs {
    /// Optional paths (sidecar files, source files, or directories) to lint
    pub paths: Vec<PathBuf>,

    /// Enable strict hygiene checks (extended boilerplate denylist, boundary markers, warnings as errors)
    #[arg(long)]
    pub strict_hygiene: bool,

    /// Fail with exit 1 if any target has `//@ status pending`
    #[arg(long)]
    pub fail_on_pending: bool,

    /// Optional explicit boundary registry (.toml or .json) for boundary-target checks
    #[arg(long)]
    pub boundaries: Option<PathBuf>,

    /// Output format override (human, table, json, markdown, sarif)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct CheckArgs {
    #[arg(long)]
    pub profile: Option<String>,
    #[arg(long)]
    pub target: Option<String>,
}

#[derive(Debug, Args)]
pub struct VerifyArgs {
    #[arg(long)]
    pub profile: Option<String>,
    #[arg(long)]
    pub target: Option<String>,
    #[arg(long)]
    pub manifest_path: Option<PathBuf>,
    #[arg(long)]
    pub package: Option<String>,
}

#[derive(Debug, Args)]
pub struct MutateArgs {
    #[arg(long)]
    pub target: Option<String>,
    #[arg(long)]
    pub seed: Option<u64>,
}

#[derive(Debug, Args)]
pub struct BundleArgs {
    #[command(subcommand)]
    pub command: BundleCommand,
}

#[derive(Debug, Subcommand)]
pub enum BundleCommand {
    /// Export a sealed two-phase replay bundle from a sealed run directory
    Export {
        /// Path to a sealed contract run directory containing run.json
        #[arg(long)]
        run: PathBuf,

        /// Output directory for the exported replay bundle
        #[arg(long)]
        out: PathBuf,

        /// Output format override (human, json)
        #[arg(long, value_enum)]
        format: Option<OutputFormat>,
    },

    /// Inspect an exported replay bundle directory or bundle.json file
    Inspect {
        /// Path to replay bundle directory or bundle.json
        bundle: PathBuf,

        /// Output format override (human, json)
        #[arg(long, value_enum)]
        format: Option<OutputFormat>,
    },
}

#[derive(Debug, Args)]
pub struct ReplayArgs {
    /// Path to replay bundle directory or bundle.json
    pub bundle: PathBuf,

    /// Verify every pinned source, sidecar, transitive #include header, and registry against a live directory
    #[arg(long)]
    pub verify_against_source: Option<PathBuf>,

    /// Enforce strict replay mode (non-empty targets, clean tree)
    #[arg(long)]
    pub strict: bool,

    /// Output format override (human, json)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct CiArgs {
    /// Base git ref for diff-based incremental widening
    #[arg(long)]
    pub base: Option<String>,

    /// Optional head git ref (defaults to working tree against --base)
    #[arg(long)]
    pub head: Option<String>,

    /// Profile ID to evaluate incrementally (defaults to contracts.toml profiles or c++23-dev)
    #[arg(long)]
    pub profile: Option<String>,

    /// Write SARIF v2.1.0 report atomically to this path
    #[arg(long)]
    pub sarif: Option<PathBuf>,

    /// Enforce incremental telemetry budget thresholds
    #[arg(long)]
    pub budget_check: bool,

    /// Enable strict sidecar hygiene checks
    #[arg(long)]
    pub strict_hygiene: bool,

    /// Fail if any widened sidecar target has `//@ status pending`
    #[arg(long)]
    pub fail_on_pending: bool,

    /// Skip on-disk source path existence verification on boundary registry
    #[arg(long)]
    pub no_path_check: bool,

    /// Output format override (human, markdown, json, sarif)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct GateArgs {
    /// Require all declared profiles (default: true; partial profiles can NEVER pass exit 0)
    #[arg(long)]
    pub all_profiles: bool,

    /// Clean reference replay bundle directory/file for Phase 2 equivalence check
    #[arg(long)]
    pub clean_reference: Option<PathBuf>,

    /// Incremental replay bundle directory/file for Phase 1 & Phase 2 checks
    #[arg(long)]
    pub incremental: Option<PathBuf>,

    /// Path to JSON profile reports file for multi-profile coverage reconciliation
    #[arg(long)]
    pub profile_reports: Option<PathBuf>,

    /// Explicit path to boundary registry (.toml or .json)
    #[arg(long)]
    pub boundary_registry: Option<PathBuf>,

    /// Optional explicit boundary audit report JSON file
    #[arg(long)]
    pub boundary_report: Option<PathBuf>,

    /// Skip on-disk source path existence verification on boundary registry
    #[arg(long)]
    pub no_path_check: bool,

    /// Enforce budget checks when incremental telemetry is present
    #[arg(long)]
    pub budget_check: bool,

    /// Output format override (human, table, markdown, json, sarif)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct ExecArgs {
    #[command(subcommand)]
    pub command: ExecCommand,
}

#[derive(Debug, Subcommand)]
pub enum ExecCommand {
    /// LLVM IR lowering correspondence
    Ir {
        #[arg(long)]
        pilot: Option<String>,
    },
    /// x86-64 target lowering correspondence
    X86 {
        #[arg(long)]
        pilot: Option<String>,
    },
    /// Concurrency lowering correspondence
    Conc {
        #[arg(long)]
        pilot: Option<String>,
    },
    /// Run a named executable assurance pilot
    Pilot {
        #[arg(long)]
        name: String,
    },
    /// Verify executable assurance models in both AnTT kernels
    Verify {
        #[arg(long)]
        pilot: Option<String>,
    },
    /// Produce full M2 executable assurance matrix
    Matrix {
        #[arg(long)]
        profile: Option<String>,
    },
}
