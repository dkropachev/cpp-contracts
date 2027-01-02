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

    /// External contract overlay directory (`contracts.toml`, `cpp-project.toml`,
    /// `boundaries.toml`, and `*.contracts.hpp` sidecars) for verifying an unmodified,
    /// read-only upstream repository at `--root`
    #[arg(long, global = true)]
    pub contracts_dir: Option<PathBuf>,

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
#[allow(clippy::large_enum_variant)]
pub enum Commands {
    /// Initialize contracts.toml, contracts/boundaries.toml, and CI workflow
    Init(InitArgs),

    /// Validate, audit, or diff trust/impossibility boundary registries (#211-#219)
    Boundaries(BoundariesArgs),

    /// Validate a sealed run directory and render table/Markdown/JSON/SARIF reports
    Report(ReportArgs),

    /// Diagnose contracts.toml, host toolchain versions, and container delegation
    Doctor(DoctorArgs),

    /// Run generic C++ verification, executable matrix, pilots, core-suite, coverage, and project asset checks.
    Cpp(contracts_cpp::cli::Args),

    /// Extract durable multi-profile C++/Rust function inventory
    Inventory(InventoryArgs),

    /// Scaffold sidecar contract stubs non-destructively from an inventory JSON
    Scaffold(ScaffoldArgs),

    /// Synthesize source-linked concrete functional clauses for opaque sidecar blocks (#540)
    InferSpecs(InferSpecsArgs),

    /// Show annotation readiness backlog (pending vs ready, never proof verdicts)
    Backlog(BacklogArgs),

    /// Lint sidecar contract syntax, hygiene, and bindings
    Lint(LintArgs),

    /// Fast frontend contract, hygiene, boundary, and parse check without full proof dispatch
    Check(CheckArgs),

    /// Run dual-kernel AnTT verification against extracted source models (Wave 4, #295)
    Verify(VerifyArgs),

    /// Run generic adversarial expansion probes & expanded-MIR audit on workspace proc-macros (WS-4)
    VerifyMacros(VerifyMacrosArgs),

    /// Verify scalar getters and setters or a nullable bitfield getter in a CMake object and linked x86-64 executable.
    Projection {
        #[arg(long)]
        profile: String,
        #[arg(long)]
        spec: PathBuf,
        #[arg(long)]
        database: PathBuf,
        #[arg(long)]
        image: PathBuf,
    },

    /// Check a project's finite C++ decisions with a standalone header probe.
    Decisions {
        /// Check an optimized two-byte record predicate in LLVM, x86-64 and a linked PIE.
        #[arg(long)]
        check_lowering: bool,
        #[arg(long)]
        profile: String,
        /// Define a preprocessor macro for this probe. May be repeated.
        #[arg(long)]
        define: Vec<String>,
    },

    /// Verify detachment, one-shot dispatch, reentry and the immediate caller's loop.
    Callbacks {
        #[arg(long)]
        profile: String,
        #[arg(long)]
        define: Vec<String>,
    },

    /// Check a finite protocol model and emit JSON (no source proof)
    Protocol {
        model: PathBuf,
        /// Read a build manifest and compare locally compiled LLVM transitions
        #[arg(long)]
        build: bool,
    },

    /// Run adversarial contract mutation checks (Wave 4, #295)
    Mutate(MutateArgs),

    /// Export, import, or inspect self-contained replay & compositional FFI proof bundles
    Bundle(BundleArgs),

    /// Replay a sealed verification bundle fail-closed (Phase 1 integrity check)
    Replay(ReplayArgs),

    /// Run bounded PR incremental verification CI lane
    Ci(CiArgs),

    /// Run whole-library complete-coverage gate and budget checks
    Gate(GateArgs),

    /// Inspect, validate and prove behavioral expectations
    Expectations {
        #[arg(value_enum)]
        stage: ExpectationStage,
        /// Inspect the exact target PR head during inventory. Requires Git and gh.
        #[arg(long)]
        review_pr: Option<u64>,
        /// Test translation unit for discover, relative to the checkout
        #[arg(long, requires = "compilation_database")]
        test_source: Option<String>,
        /// Actual test compilation commands for discover
        #[arg(long, requires = "test_source")]
        compilation_database: Option<PathBuf>,
        /// Rebuild the exact rustc library units from this workspace inventory
        #[arg(long)]
        rust_coverage: Option<PathBuf>,
        /// Require the inventory to cover every configured profile
        #[arg(long)]
        all_profiles: bool,
        #[arg(long)]
        replay: Option<PathBuf>,
    },

    /// Render the 6-axis verification coverage scorecard (Breadth, Depth L0–L4, Progress, Trust, Integrity, Adequacy)
    Scorecard(ScorecardArgs),

    /// Run M2 executable assurance pipelines (IR, x86-64, concurrency, pilots) (Wave 6, #297)
    Exec(ExecArgs),

    /// Analyze feature interference matrices, plan sound minimal builds, and shrink to user-specific usage (#185, #339)
    Features(FeaturesArgs),

    /// Validate Linux Kernel ABI contracts, export seccomp profiles, audit async rings, and run live kernel conformance probes (#595)
    KernelAbi(KernelAbiArgs),
}

/// Default fail-closed seccomp action override for `contracts kernel-abi export-seccomp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum SeccompActionArg {
    Errno,
    KillProcess,
}

impl SeccompActionArg {
    pub const fn as_scmp_action(self) -> &'static str {
        match self {
            Self::Errno => "SCMP_ACT_ERRNO",
            Self::KillProcess => "SCMP_ACT_KILL_PROCESS",
        }
    }
}

#[derive(Debug, Args)]
pub struct KernelAbiArgs {
    #[command(subcommand)]
    pub command: KernelAbiCommand,
}

#[derive(Debug, Subcommand)]
pub enum KernelAbiCommand {
    /// Validate a formal Linux Kernel ABI contract (`kernel-abi.toml`) fail-closed
    Validate {
        /// Path to `kernel-abi.toml`
        #[arg(long)]
        contract: PathBuf,

        /// Output format override (human, json, markdown)
        #[arg(long, value_enum)]
        format: Option<OutputFormat>,
    },

    /// Export a canonical Docker/OCI seccomp JSON allowlist bound to `kernel-abi.toml`
    ExportSeccomp {
        /// Path to `kernel-abi.toml`
        #[arg(long)]
        contract: PathBuf,

        /// Destination file path for the generated seccomp JSON profile
        #[arg(long)]
        output: Option<PathBuf>,

        /// Override default fail-closed seccomp action (`errno` or `kill-process`)
        #[arg(long, value_enum)]
        default_action: Option<SeccompActionArg>,

        /// Output format override (human, json)
        #[arg(long, value_enum)]
        format: Option<OutputFormat>,
    },

    /// Execute live standalone Linux host/AWS kernel conformance probes and emit a sealed receipt
    Check {
        /// Path to `kernel-abi.toml`
        #[arg(long)]
        contract: PathBuf,

        /// Optional destination path to write sealed `KernelConformanceReceipt` JSON atomically
        #[arg(long)]
        output: Option<PathBuf>,

        /// Allow probes blocked by container sandboxes (`EPERM`/`ENOSYS`) without failing the receipt (never fakes `passed`)
        #[arg(long)]
        allow_sandbox_skip: bool,

        /// Output format override (human, json, markdown)
        #[arg(long, value_enum)]
        format: Option<OutputFormat>,
    },

    /// Audit caller-side async-ring buffer lifetime, alignment, and error-handling invariants
    Audit {
        /// Path to `kernel-abi.toml`
        #[arg(long)]
        contract: PathBuf,

        /// Optional path to project `boundaries.toml` to verify async-ring boundary coverage
        #[arg(long)]
        boundaries: Option<PathBuf>,

        /// Optional path to caller-side `AsyncBufferLifetimeEvidence` JSON
        #[arg(long)]
        evidence: Option<PathBuf>,

        /// Skip on-disk source path existence verification
        #[arg(long)]
        no_path_check: bool,

        /// Optional destination path to write sealed `AsyncBufferLifetimeAuditReport` JSON atomically
        #[arg(long)]
        output: Option<PathBuf>,

        /// Output format override (human, json)
        #[arg(long, value_enum)]
        format: Option<OutputFormat>,
    },

    /// Bind Mode A static verification + Mode B live kernel conformance receipt + consumer `kernel-abi.toml` into a sealed 3rd-party kernel slice receipt (#602)
    ValidateSlice {
        /// Path to consumer formal Linux Kernel ABI contract (`kernel-abi.toml`)
        #[arg(long)]
        contract: PathBuf,

        /// Path to Mode A static verification report (`cpp-full-verification-report.json`) or sealed replay bundle directory
        #[arg(long)]
        static_report: PathBuf,

        /// Path to Mode B live `KernelConformanceReceipt` JSON from `contracts kernel-abi check`
        #[arg(long)]
        live_receipt: PathBuf,

        /// Optional path to upstream source repository root to verify pinned source SHA-256s live
        #[arg(long)]
        source_root: Option<PathBuf>,

        /// Optional expected 40-hex upstream git commit SHA
        #[arg(long)]
        expected_revision: Option<String>,

        /// Optional expected live host kernel release (`uname -r`)
        #[arg(long)]
        expected_kernel_release: Option<String>,

        /// Optional destination path to write sealed `ThirdPartyKernelSliceReceipt` JSON atomically
        #[arg(long)]
        output: Option<PathBuf>,

        /// Output format override (human, json, markdown)
        #[arg(long, value_enum)]
        format: Option<OutputFormat>,
    },
}

#[derive(Debug, Args)]
pub struct FeaturesArgs {
    #[command(subcommand)]
    pub command: FeaturesCommand,
}

#[derive(Debug, Args)]
pub struct ReconcileArgs {
    /// Declared Rust profile name
    #[arg(long)]
    pub profile: String,

    /// Raw verification reports, one per shard in increasing order
    #[arg(long = "report", required = true)]
    pub reports: Vec<PathBuf>,

    /// Re-extract source and check the complete proof receipts
    #[arg(long)]
    pub replay: bool,

    /// Cargo artifact directory used to generate the submitted reports
    #[arg(long, requires = "replay")]
    pub target_dir: Option<PathBuf>,

    /// Apply absolute limits to projected feature requests or individual compiler builds.
    #[arg(long, requires = "replay")]
    pub rust_limits: Option<PathBuf>,

    /// Require complete proofs and dependency closure in each cell and proved feature equivalence.
    #[arg(long, requires = "replay")]
    pub require_complete: bool,
}

#[derive(Debug, Subcommand)]
pub enum FeaturesCommand {
    /// Certify a feature partition using fresh compiled artifacts and source proofs
    Certify {
        /// Name of a declared Rust profile
        #[arg(long)]
        profile: String,

        /// Compare every class and witness with an earlier certification
        #[arg(long)]
        expected: Option<PathBuf>,

        /// Bound the number of raw requests to build. Omitted requests remain uncovered.
        #[arg(long)]
        max_requests: Option<usize>,

        /// Select zero-based raw request indices, repeated or comma-separated.
        #[arg(long, value_delimiter = ',', conflicts_with = "max_requests")]
        request_index: Vec<usize>,
    },

    /// Reconcile a complete set of Cargo feature shards against the workspace
    Reconcile(ReconcileArgs),

    /// Compute the 5-edge Feature Interference Matrix (AST cfg-support + Cargo unification)
    Analyze {
        /// Cargo profile to probe (`dev` or `release`)
        #[arg(long, default_value = "dev")]
        profile: String,

        /// Override workspace packages to analyze
        #[arg(long = "package")]
        packages: Vec<String>,

        /// Override excluded unstable features
        #[arg(long = "exclude")]
        exclude: Vec<String>,

        /// Skip live Cargo --unit-graph unification probing (AST-only mode)
        #[arg(long)]
        no_cargo_probe: bool,
    },

    /// Plan representative builds and report remaining raw Cargo requests
    Plan {
        /// Cargo profile to plan (`dev` or `release`)
        #[arg(long, default_value = "dev")]
        profile: String,

        /// Override workspace packages
        #[arg(long = "package")]
        packages: Vec<String>,

        /// Override excluded unstable features
        #[arg(long = "exclude")]
        exclude: Vec<String>,

        /// Skip live Cargo --unit-graph unification probing
        #[arg(long)]
        no_cargo_probe: bool,

        /// Override strategy (exhaustive, interference-components, per-crate-exhaustive, user-pinned, t-wise, explicit)
        #[arg(long)]
        strategy: Option<String>,
    },

    /// Shrink feature space, call graph, and boundary obligations to a user-specific slice
    Shrink {
        /// Cargo profile (`dev` or `release`)
        #[arg(long, default_value = "dev")]
        profile: String,

        /// Path to WorkspaceCoverageReport JSON, ProfileCoverage JSON, or rustc_driver receipt directory
        #[arg(long)]
        coverage: PathBuf,

        /// Consumer profile label
        #[arg(long)]
        consumer_name: Option<String>,

        /// Path to a downstream consumer Cargo.toml to extract features from
        #[arg(long)]
        consumer_manifest: Option<PathBuf>,

        /// Concrete features enabled by the consumer (e.g. `my_crate/tls`)
        #[arg(long = "feature")]
        features: Vec<String>,

        /// Consumer disables default features
        #[arg(long)]
        no_default_features: bool,

        /// Keep feature space open and prune only features unreachable from entrypoints
        #[arg(long)]
        unpinned: bool,

        /// Public API entrypoints (exact symbol or prefix wildcard with trailing `*`)
        #[arg(long = "entrypoint")]
        entrypoints: Vec<String>,

        /// Workspace crates directly used by the consumer
        #[arg(long = "crate")]
        crates: Vec<String>,

        /// Override excluded unstable features
        #[arg(long = "exclude")]
        exclude: Vec<String>,

        /// Skip live Cargo --unit-graph unification probing
        #[arg(long)]
        no_cargo_probe: bool,
    },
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

    /// Generate and validate an audited runtime TCB manifest from a deployment manifest (#600)
    AuditTcb {
        /// Path to deployment-manifest.toml
        #[arg(long)]
        manifest: PathBuf,

        /// Optional external formal proof attestation TOML/JSON file (repeatable)
        #[arg(long = "attestation", value_name = "PATH")]
        attestations: Vec<PathBuf>,

        /// Optional WS-3 DependencyImportReceipt JSON file (repeatable)
        #[arg(long = "dependency-receipt", value_name = "PATH")]
        dependency_receipts: Vec<PathBuf>,

        /// Verify live on-disk ELF/archive SHA-256 digests of every linked binary
        #[arg(long)]
        verify_live_files: bool,

        /// Optional output path to write the sealed AuditedTcbManifest JSON
        #[arg(long)]
        output: Option<PathBuf>,

        /// Emit canonical JSON output (shorthand for `--format json`)
        #[arg(long)]
        json: bool,
    },
}

#[derive(Debug, Args)]
pub struct ReportArgs {
    /// Path to a sealed contract run directory containing run.json
    #[arg(long)]
    pub run: Option<PathBuf>,

    /// Require the run or combined reports to be in completed state
    #[arg(long)]
    pub require_completed: bool,

    /// Require the run or combined reports to have succeeded (implies --require-completed)
    #[arg(long)]
    pub require_success: bool,

    /// Combine and validate one or more schema-1 report JSON files fail-closed
    #[arg(long, num_args = 1..)]
    pub combine: Vec<PathBuf>,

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
    /// Inventory all declared profiles from contracts.toml
    #[arg(long, conflicts_with = "profile")]
    pub all_profiles: bool,

    /// Inventory a single named profile (unselected profiles remain explicitly unexamined)
    #[arg(long)]
    pub profile: Option<String>,

    /// Explicit path to compile_commands.json (C++ projects)
    #[arg(long = "compilation-database", alias = "compile-commands")]
    pub compilation_database: Option<PathBuf>,

    /// Write multi-profile compressed durable inventory store (chunks + manifest.json)
    #[arg(long)]
    pub durable: bool,

    /// Number of parallel worker threads for TU extraction (0 = auto)
    #[arg(long, default_value_t = 0)]
    pub jobs: usize,

    /// Explicit path to pinned libclang.so (overrides LIBCLANG_LIBRARY)
    #[arg(long)]
    pub libclang: Option<PathBuf>,

    /// Explicit path to pinned cpp-contracts-rustc-driver binary (Rust projects)
    #[arg(long)]
    pub driver: Option<PathBuf>,

    /// Expected SHA-256 hex digest of pinned rustc_driver binary
    #[arg(long)]
    pub driver_sha256: Option<String>,

    /// Emit a sealed Rust `WorkspaceCoverageReport` JSON file (consumable by `contracts gate --rust-coverage`)
    #[arg(long)]
    pub workspace_coverage: Option<PathBuf>,

    /// Print the compiler target IDs from this workspace extraction as JSON.
    #[arg(long, requires = "workspace_coverage")]
    pub rust_identities: bool,

    /// Output format override (human, json)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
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
    /// Check a repository-relative protocol model alongside source checks (repeatable)
    #[arg(long = "protocol", value_name = "MODEL")]
    pub protocols: Vec<PathBuf>,

    /// Compile and check a repository-relative protocol build manifest (repeatable)
    #[arg(long = "protocol-build", value_name = "MANIFEST")]
    pub protocol_builds: Vec<PathBuf>,

    /// Optional source files, sidecar files, or directories to check
    pub paths: Vec<PathBuf>,

    /// Check only files changed since git ref (e.g. `origin/main` or `HEAD~1`)
    #[arg(long)]
    pub changed_since: Option<String>,

    /// Profile identifier to use for optional live libclang parse verification
    #[arg(long)]
    pub profile: Option<String>,

    /// Enable strict hygiene checks (extended boilerplate denylist, boundary markers, warnings as errors)
    #[arg(long)]
    pub strict_hygiene: bool,

    /// Fail with exit 1 if any target has `//@ status pending`
    #[arg(long)]
    pub fail_on_pending: bool,

    /// Optional explicit compilation database for live libclang parse checks
    #[arg(long = "compilation-database", alias = "compile-commands")]
    pub compilation_database: Option<PathBuf>,

    /// Explicit path to libclang.so for live parse checks
    #[arg(long)]
    pub libclang: Option<PathBuf>,

    /// Pin and verify zero-regression coverage against an immutable Git baseline (`<40-hex-git-sha>:<repo-rel-path>`)
    #[arg(long, value_name = "GIT_SHA:PATH")]
    pub trusted_baseline: Option<String>,

    /// Optional sealed AnnotationSession directory to verify against live source and sidecar files
    #[arg(long)]
    pub session_dir: Option<PathBuf>,

    /// Output format override (human, json, markdown, sarif)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args, Default, Clone)]
pub struct VerifyArgs {
    /// Verification suite or domain (`all`, `verification`, `lifetime`, `async`, `preservation`, or specific domain)
    #[arg(long, default_value = "all")]
    pub suite: String,

    /// Optional JSON specification file containing custom verification targets
    #[arg(long)]
    pub spec: Option<PathBuf>,

    /// Optional `#219` boundary registry (.toml or .json) to enforce during verification
    #[arg(long)]
    pub boundaries: Option<PathBuf>,

    /// Verification profile label recorded in receipts
    #[arg(long, default_value = "default")]
    pub profile: String,

    /// Filter verification to a specific target ID or substring
    #[arg(long)]
    pub target: Option<String>,

    /// Optional Cargo manifest path for Rust workspace targets
    #[arg(long)]
    pub manifest_path: Option<PathBuf>,

    /// Extract source MIR with Cargo check, skipping code generation and link diagnostics
    #[arg(long, requires = "manifest_path", conflicts_with = "spec")]
    pub cargo_check: bool,

    /// Rebuild the libraries in a workspace coverage inventory together and verify each compiler unit.
    #[arg(long, requires = "manifest_path", conflicts_with_all = ["cargo_check", "spec", "package", "target",
        "bins", "examples", "benches", "all_targets", "feature_plan", "verify_dep", "shard", "features",
        "no_default_features", "target_dir", "cache_dir", "budget_report", "cfg"])]
    pub library_inventory: Option<PathBuf>,

    /// Fail when a call, closure invocation, or drop lacks a closed proof.
    #[arg(long, requires = "manifest_path", conflicts_with_all = ["spec", "target", "cargo_check"])]
    pub require_closed_calls: bool,

    /// Check every emitted and reachable specialization and reject unresolved dispatch.
    #[arg(long, requires = "manifest_path", conflicts_with_all = ["spec", "target", "cargo_check", "library_inventory", "verify_dep", "dependency_group"])]
    pub require_specializations: bool,

    /// Check memory, lifetime, destruction and synchronization on every compiled Rust body.
    #[arg(long, requires = "manifest_path", conflicts_with_all = ["spec", "target", "cargo_check", "library_inventory", "verify_dep", "dependency_group"])]
    pub require_memory: bool,

    /// Optional Cargo package selector
    #[arg(long)]
    pub package: Option<String>,

    /// Explicit path to pinned `cpp-contracts-rustc-driver` binary for Rust source verification
    #[arg(long)]
    pub driver_bin: Option<PathBuf>,

    /// Include `proc-macro` crates when verifying all library packages in a Cargo workspace (#498 A-3)
    #[arg(long)]
    pub include_proc_macros: bool,

    /// Include `[[bin]]` targets when verifying Rust packages (#530 G-4)
    #[arg(long)]
    pub bins: bool,

    /// Include `[[example]]` targets when verifying Rust packages (#530 G-4)
    #[arg(long)]
    pub examples: bool,

    /// Include `[[bench]]` targets when verifying Rust packages (#530 G-4)
    #[arg(long)]
    pub benches: bool,

    /// Include all Cargo target kinds (`lib`, `proc-macro`, `bin`, `example`, `bench`) (#530 G-4)
    #[arg(long)]
    pub all_targets: bool,

    /// Comma-separated custom `--cfg` flags forwarded to `rustc` during extraction (#530 G-4)
    #[arg(long, value_delimiter = ',')]
    pub cfg: Vec<String>,

    /// Comma-separated Cargo features to enable during Rust verification (#502 C-1)
    #[arg(long, value_delimiter = ',')]
    pub features: Vec<String>,

    /// Disable default Cargo features during Rust verification (#502 C-1)
    #[arg(long)]
    pub no_default_features: bool,

    /// Execute verification across the minimal FIM feature cover from `contracts.toml` across all declared profiles (or a single `--profile` when specified) (#502 C-1)
    #[arg(long)]
    pub feature_plan: bool,

    /// Optional deterministic 1-indexed shard `K/N` (`1 <= K <= N`) for balancing Cargo builds across `--feature-plan` workers
    #[arg(long)]
    pub shard: Option<String>,

    /// Comma-separated pure-Rust dependency crates to extract & verify from the offline Cargo graph (#503 C-2)
    #[arg(long, value_delimiter = ',')]
    pub verify_dep: Vec<String>,

    /// Verify a named [rust_dependencies.<group>] selection from contracts.toml.
    #[arg(long, requires = "manifest_path", conflicts_with_all = ["profile", "package",
        "verify_dep", "features", "no_default_features", "cargo_check", "library_inventory",
        "target", "cfg", "shard", "feature_plan", "spec", "all_targets", "bins", "examples",
        "benches", "include_proc_macros"])]
    pub dependency_group: Option<String>,

    /// Optional shared Cargo target directory reused across feature cells/profiles (#527 G-1)
    #[arg(long)]
    pub target_dir: Option<PathBuf>,

    /// Optional content-addressed Rust MIR proof cache directory (#527 G-1)
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,

    /// Write per-target Rust proof cache keys and hit decisions as JSON.
    #[arg(long, requires = "manifest_path", conflicts_with_all = ["no_cache", "spec", "library_inventory"])]
    pub cache_trace: Option<PathBuf>,

    /// Return a failing status if the measured incremental budget is exceeded.
    #[arg(long, requires_all = ["manifest_path", "budget_report"], conflicts_with_all = ["no_cache", "spec"])]
    pub enforce_budget: bool,

    /// Disable Rust MIR caching and sharing of identical AnTT checks within this run
    #[arg(long)]
    pub no_cache: bool,

    /// Optional path to write sealed incremental cache & `contracts.toml` budget telemetry JSON (#527 G-1)
    #[arg(long)]
    pub budget_report: Option<PathBuf>,

    /// Fail closed when local `impl std::error::Error` leaves `Error::source()` returning `None` despite holding Error fields (WS-6)
    #[arg(long)]
    pub check_error_sources: bool,

    /// Fail unless each selected Rust target has an independent progress proof
    #[arg(long, requires = "manifest_path", conflicts_with_all = ["spec", "library_inventory"])]
    pub require_progress: bool,

    /// Fail closed on MIR anti-masking warnings in `Result`-returning functions (WS-6)
    #[arg(long)]
    pub deny_anti_masking: bool,

    /// Emit canonical JSON output (shorthand for `--format json`)
    #[arg(long)]
    pub json: bool,

    /// Explicit path to `antt` binary (overrides PATH / ANTT_BIN)
    #[arg(long)]
    pub antt_bin: Option<PathBuf>,

    /// Explicit path to `antt-core` binary (overrides PATH / ANTT_CORE_BIN)
    #[arg(long)]
    pub antt_core_bin: Option<PathBuf>,

    /// Explicit path to AnTT standard library root (overrides ANTT_ROOT)
    #[arg(long)]
    pub antt_root: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub struct MutateArgs {
    /// Build the ordinary Cargo package, then check the declared cfg variant.
    #[arg(long, group = "rust_controls", conflicts_with_all = ["suite", "target", "seed"])]
    pub rust_group: Option<String>,

    /// Check declared Rust source edits in an isolated copy of the workspace.
    #[arg(long, group = "rust_controls", conflicts_with_all = ["suite", "target", "seed"])]
    pub rust_edits: Option<PathBuf>,

    /// Require an earlier Rust control report to equal fresh compiler replay.
    #[arg(long, requires = "rust_controls")]
    pub replay: Option<PathBuf>,

    /// Mutation suite name
    #[arg(long, default_value = "all")]
    pub suite: String,

    /// Filter mutations to a specific mutant ID or mutation kind
    #[arg(long)]
    pub target: Option<String>,

    /// Deterministic permutation seed (0 = canonical order)
    #[arg(long, default_value_t = 0)]
    pub seed: u64,

    /// Emit canonical JSON output (shorthand for `--format json`)
    #[arg(long)]
    pub json: bool,

    /// Explicit path to `antt` binary (overrides PATH / ANTT_BIN)
    #[arg(long)]
    pub antt_bin: Option<PathBuf>,

    /// Explicit path to `antt-core` binary (overrides PATH / ANTT_CORE_BIN)
    #[arg(long)]
    pub antt_core_bin: Option<PathBuf>,

    /// Explicit path to AnTT standard library root (overrides ANTT_ROOT)
    #[arg(long)]
    pub antt_root: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub struct BundleArgs {
    #[command(subcommand)]
    pub command: BundleCommand,
}

#[derive(Debug, Subcommand)]
pub enum BundleCommand {
    /// Export a sealed two-phase replay or compositional ABI proof bundle from a sealed run directory
    Export {
        /// Path to a sealed contract run directory containing run.json
        #[arg(long)]
        run: PathBuf,

        /// Output directory for the exported replay bundle
        #[arg(long)]
        out: PathBuf,

        /// Emit compositional ABI symbol exports for verified targets in the bundle
        #[arg(long)]
        abi_exports: bool,

        /// Pin compiled static/shared/object library ELF SHA-256 artifact(s) (repeatable)
        #[arg(long = "library", value_name = "PATH")]
        libraries: Vec<PathBuf>,

        /// Optional JSON file providing explicit ExportedAbiSymbol records
        #[arg(long = "abi-spec", value_name = "PATH")]
        abi_spec: Option<PathBuf>,

        /// Output format override (human, json)
        #[arg(long, value_enum)]
        format: Option<OutputFormat>,
    },

    /// Import and validate a compositional FFI proof bundle fail-closed, emitting a sealed DependencyImportReceipt
    Import {
        /// Path to exported compositional proof bundle directory or bundle.json
        #[arg(long)]
        bundle: PathBuf,

        /// Verify live static/shared/object library ELF SHA-256 against pinned bundle artifact (repeatable)
        #[arg(long = "verify-library", value_name = "PATH")]
        verify_libraries: Vec<PathBuf>,

        /// Require exported symbol with exact ABI signature (`<SYM>:<SIG>`, repeatable)
        #[arg(long = "expected-symbol", value_name = "SYM:SIG")]
        expected_symbols: Vec<String>,

        /// Optional expected bundle SHA-256 hex digest to pin
        #[arg(long)]
        expected_bundle_sha256: Option<String>,

        /// Optional output path to write the sealed DependencyImportReceipt JSON
        #[arg(long)]
        out: Option<PathBuf>,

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

    /// Persistent incremental cache directory for PR CI passes
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,

    /// Disable persistent incremental cache reuse (use an isolated ephemeral cache)
    #[arg(long)]
    pub no_cache: bool,

    /// Output format override (human, markdown, json, sarif)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct GateArgs {
    /// Compilation database used by the source verification being re-gated
    #[arg(long, conflicts_with = "cmake_build_dir")]
    pub compile_commands: Option<PathBuf>,

    /// Build tree containing the original <profile>/compile_commands.json files
    #[arg(long)]
    pub cmake_build_dir: Option<PathBuf>,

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

    /// Path to a compiler-extracted Rust WorkspaceCoverageReport JSON for live Rust target reconciliation
    #[arg(long)]
    pub rust_coverage: Option<PathBuf>,

    /// Rebuild the inventory's libraries and write fresh proof receipts in a new directory
    #[arg(long, requires = "rust_coverage", conflicts_with_all = ["profile_reports", "boundary_report", "incremental", "clean_reference"])]
    pub rust_library_proofs: Option<PathBuf>,

    /// Skip on-disk source path existence verification on boundary registry
    #[arg(long)]
    pub no_path_check: bool,

    /// Enforce budget checks when incremental telemetry is present
    #[arg(long)]
    pub budget_check: bool,

    /// Fail closed if any public API target relies on `exits(unwind)` (WS-6)
    #[arg(long)]
    pub deny_unwind_in_public_api: bool,

    /// Fail closed if total `exits(unwind)` target count exceeds this cap (WS-6)
    #[arg(long)]
    pub max_unwind: Option<usize>,

    /// Fail closed if any target carries anti-masking warnings (WS-6)
    #[arg(long)]
    pub deny_anti_masking: bool,

    /// Output format override (human, table, markdown, json, sarif)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct InferSpecsArgs {
    /// Persist upgraded sidecars atomically to disk (omit for dry-run preview)
    #[arg(long)]
    pub write: bool,

    /// Relative sidecar or source paths to exclude (repeatable)
    #[arg(long)]
    pub exclude: Vec<String>,

    /// Optional explicit sidecar/source paths to inspect
    #[arg(long)]
    pub paths: Vec<String>,

    /// Output format (human, table, json)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Args)]
pub struct ScorecardArgs {
    /// Cargo build root used by verify --target-dir. Keeps location-sensitive provider identities stable.
    #[arg(long)]
    pub rust_target_dir: Option<PathBuf>,

    /// Recompile and require all specialized contracts across Rust profiles.
    #[arg(long, requires = "rust_target_dir")]
    pub require_rust_specializations: bool,

    /// Require complete unconditional Rust memory proofs in each live build.
    #[arg(long, requires = "rust_target_dir")]
    pub require_rust_memory: bool,

    /// Measure fresh and warm proof caches during Rust replay, writing per-profile comparisons to JSON.
    #[arg(long, requires = "rust_target_dir", conflicts_with = "budget")]
    pub rust_cache_report: Option<PathBuf>,

    /// Fail if any measured clean or warm Rust replay misses a configured budget.
    #[arg(long, requires = "rust_cache_report")]
    pub require_rust_budgets: bool,

    /// Require all Rust dimensions, trust, closure, artifacts, measured budgets and baseline comparison.
    #[arg(long, requires_all = ["rust_cache_report", "baseline", "fail_on_regression"])]
    pub require_rust_complete: bool,

    /// Emit a compact JSON baseline after replay, keeping every denominator and inventory digest.
    #[arg(long, conflicts_with_all = ["baseline", "fail_on_regression", "rust_limits"])]
    pub compact_rust_baseline: bool,

    /// Apply absolute Rust proof limits per profile or compiler build after live replay.
    #[arg(long)]
    pub rust_limits: Option<PathBuf>,

    /// Path(s) to verification JSON report (`verify-summary.json`, `cpp-full-verification-report.json`, `gate.json`, or Rust `contracts-verification-report`; may be repeated for multi-profile aggregation)
    #[arg(long, required = true)]
    pub verify: Vec<PathBuf>,

    /// Optional path(s) to executable matrix JSON report (`matrix-summary.json` or Rust M2 `exec rust` receipt(s); may be repeated)
    #[arg(long)]
    pub matrix: Vec<PathBuf>,

    /// One verification JSON report per declared Rust dependency group (repeatable).
    #[arg(long = "dep-verify")]
    pub dep_verify: Vec<PathBuf>,

    /// Optional path(s) to sealed incremental `--budget-report` JSON artifact(s) (may be repeated)
    #[arg(long = "budget")]
    pub budget: Vec<PathBuf>,

    /// Optional path to a sealed VC refutation benchmark JSON report (`vc-refutation-benchmark-report`)
    #[arg(long = "vc-benchmark")]
    pub vc_benchmark: Option<PathBuf>,

    /// Optional path to a prior baseline scorecard JSON for delta comparison
    #[arg(long)]
    pub baseline: Option<PathBuf>,

    /// Exit with code 1 if any coverage, progress, closure, replay, or budget regression is detected against --baseline
    #[arg(long)]
    pub fail_on_regression: bool,

    /// Skip live sidecar scanning under --root for L2 concrete spec richness
    #[arg(long)]
    pub no_sidecar_scan: bool,

    /// Optional explicit project name override
    #[arg(long)]
    pub project: Option<String>,

    /// Optional explicit project language override (`cpp` or `rust`)
    #[arg(long)]
    pub lang: Option<String>,

    /// Optional output file path to write the rendered scorecard atomically
    #[arg(long)]
    pub output: Option<PathBuf>,

    /// Output format override (markdown, json, table, human)
    #[arg(long, value_enum)]
    pub format: Option<OutputFormat>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum AsmAbiMode {
    /// System V AMD64 context-switch ABI verification (callee-saved GPRs, stack alignment, red zone)
    ContextSwitch,
    /// Explicit memory-ordering barrier / fence / pause verification
    Barrier,
    /// Explicit lock-prefixed atomic RMW or memory xchg verification
    Atomic,
    /// Explicit hardware bit-manipulation instruction verification
    Bitop,
}

#[derive(Debug, Args)]
pub struct ExecArgs {
    #[command(subcommand)]
    pub command: ExecCommand,
}

#[derive(Debug, Subcommand)]
pub enum ExecCommand {
    /// LLVM IR extraction, DataLayout/symbolic correspondence, and LlvmCorrespondence.antt replay (#201)
    Ir {
        /// Optional named pilot from contracts.toml
        #[arg(long)]
        pilot: Option<String>,
        /// Target language (`cpp` or `rust`)
        #[arg(long, value_enum, default_value_t = InitLang::Cpp)]
        lang: InitLang,
        /// Build profile (`dev`, `release`, `o3`)
        #[arg(long, default_value = "dev")]
        profile: String,
        /// Optional source file path (defaults to built-in validation fixture)
        #[arg(long)]
        source: Option<PathBuf>,
        /// Target function name to verify
        #[arg(long, default_value = "scalar_convert_add")]
        function: String,
        /// Emit canonical JSON output
        #[arg(long)]
        json: bool,
        /// Explicit compiler binary override (`clang++` or `rustc`)
        #[arg(long)]
        compiler_bin: Option<PathBuf>,
        /// Explicit path to `antt` binary
        #[arg(long)]
        antt_bin: Option<PathBuf>,
        /// Explicit path to `antt-core` binary
        #[arg(long)]
        antt_core_bin: Option<PathBuf>,
        /// Explicit path to AnTT standard library root
        #[arg(long)]
        antt_root: Option<PathBuf>,
    },
    /// x86-64 ELF64 ET_REL decoding, ABI symbolic refinement, and TargetX86_64.antt replay (#203)
    X86 {
        /// Optional named pilot from contracts.toml
        #[arg(long)]
        pilot: Option<String>,
        /// Target language (`cpp` or `rust`)
        #[arg(long, value_enum, default_value_t = InitLang::Cpp)]
        lang: InitLang,
        /// Build profile (`dev`, `release`, `o3`)
        #[arg(long, default_value = "release")]
        profile: String,
        /// Optional pre-compiled ELF64 `.o` object path (else compiles built-in fixture)
        #[arg(long)]
        object: Option<PathBuf>,
        /// Target function name to verify
        #[arg(long, default_value = "scalar_convert_add")]
        function: String,
        /// Optional machine-level inline asm / context-switch ABI verification mode (#597)
        #[arg(long, value_enum)]
        asm_abi: Option<AsmAbiMode>,
        /// Emit canonical JSON output
        #[arg(long)]
        json: bool,
        /// Explicit compiler binary override
        #[arg(long)]
        compiler_bin: Option<PathBuf>,
        /// Explicit path to `antt` binary
        #[arg(long)]
        antt_bin: Option<PathBuf>,
        /// Explicit path to `antt-core` binary
        #[arg(long)]
        antt_core_bin: Option<PathBuf>,
        /// Explicit path to AnTT standard library root
        #[arg(long)]
        antt_root: Option<PathBuf>,
    },
    /// Concurrency TSO memory-ordering, coroutine/RAII drop, HALO escape, and ConcurrencyLowering.antt replay (#205, #598)
    Conc {
        /// Optional named pilot from contracts.toml
        #[arg(long)]
        pilot: Option<String>,
        /// Target language (`cpp` or `rust`)
        #[arg(long, value_enum, default_value_t = InitLang::Cpp)]
        lang: InitLang,
        /// Build profile (`dev`, `release`, `o3`)
        #[arg(long, default_value = "release")]
        profile: String,
        /// Optional C++20/23 source file for real Clang pre-split vs. post-split `-O2/-O3` coroutine lowering + HALO + ELF64 validation (#598)
        #[arg(long)]
        source: Option<PathBuf>,
        /// Optional coroutine function name filter when using `--source` (defaults to all coroutines in the source file)
        #[arg(long)]
        function: Option<String>,
        /// Additional `-I` include directories for `--source` compilation (repeatable)
        #[arg(long = "include-dir")]
        include_dirs: Vec<PathBuf>,
        /// Additional compiler flags for `--source` compilation (repeatable, e.g. `--flag=-fno-exceptions`)
        #[arg(long = "flag")]
        extra_flags: Vec<String>,
        /// Emit canonical JSON output
        #[arg(long)]
        json: bool,
        /// Explicit compiler binary override
        #[arg(long)]
        compiler_bin: Option<PathBuf>,
        /// Explicit path to `antt` binary
        #[arg(long)]
        antt_bin: Option<PathBuf>,
        /// Explicit path to `antt-core` binary
        #[arg(long)]
        antt_core_bin: Option<PathBuf>,
        /// Explicit path to AnTT standard library root
        #[arg(long)]
        antt_root: Option<PathBuf>,
    },
    /// Run a declarative 4-stage axiom-clean executable pilot from [exec.pilots.<name>] (#18, #209)
    Pilot {
        /// Pilot name declared in `[exec.pilots.<name>]`
        #[arg(long)]
        name: String,
        /// Declared profile ID to run (defaults to first profile declared on the pilot)
        #[arg(long)]
        profile: Option<String>,
        /// Emit canonical JSON output
        #[arg(long)]
        json: bool,
        /// Explicit clang++ binary override
        #[arg(long)]
        clang_bin: Option<PathBuf>,
        /// Explicit path to `antt` binary
        #[arg(long)]
        antt_bin: Option<PathBuf>,
        /// Explicit path to `antt-core` binary
        #[arg(long)]
        antt_core_bin: Option<PathBuf>,
        /// Explicit path to AnTT standard library root
        #[arg(long)]
        antt_root: Option<PathBuf>,
    },
    /// Verify a sealed pilot receipt against live on-disk inputs across all 10 invalidation axes
    Verify {
        /// Path to a sealed `PilotEvidenceReceipt` JSON file
        #[arg(long)]
        receipt: PathBuf,
        /// Optional pilot name override
        #[arg(long)]
        pilot: Option<String>,
        /// Optional expected profile ID (fails Axis 4 if mismatched)
        #[arg(long)]
        expected_profile: Option<String>,
        /// Emit canonical JSON output
        #[arg(long)]
        json: bool,
    },
    /// Evaluate a 5-stage executable coverage matrix and replay ExecutableMatrix.antt (#210)
    Matrix {
        /// Optional path to clean `ExecutableMatrixSpec` JSON (defaults to canonical fixture)
        #[arg(long)]
        spec: Option<PathBuf>,
        /// Optional path to incremental `ExecutableMatrixSpec` JSON for clean-vs-incremental equivalence
        #[arg(long)]
        incremental_spec: Option<PathBuf>,
        /// Repository kind (`generic`, `cpp`, or `rust`) when using built-in fixture
        #[arg(long, default_value = "generic")]
        repo: String,
        /// Optional profile filter
        #[arg(long)]
        profile: Option<String>,
        /// Skip dual-kernel AnTT replay (evaluate schema & coverage matrix only)
        #[arg(long)]
        eval_only: bool,
        /// Emit canonical JSON output
        #[arg(long)]
        json: bool,
        /// Explicit path to `antt` binary
        #[arg(long)]
        antt_bin: Option<PathBuf>,
        /// Explicit path to `antt-core` binary
        #[arg(long)]
        antt_core_bin: Option<PathBuf>,
        /// Explicit path to AnTT standard library root
        #[arg(long)]
        antt_root: Option<PathBuf>,
    },
    /// Check Rust M2 artifact accounting across dev and release (#505 C-4)
    Rust {
        /// Cargo manifest path (`Cargo.toml`)
        #[arg(long)]
        manifest_path: PathBuf,
        /// Cargo package name to inspect
        #[arg(long)]
        package: String,
        /// Comma-separated profiles to run (default: `rust-dev,rust-release`)
        #[arg(long, value_delimiter = ',', default_values_t = vec!["rust-dev".to_string(), "rust-release".to_string()])]
        profiles: Vec<String>,
        /// Optional comma-separated Cargo features
        #[arg(long, value_delimiter = ',')]
        features: Vec<String>,
        /// Disable default Cargo features
        #[arg(long)]
        no_default_features: bool,
        /// Explicit path to pinned `cpp-contracts-rustc-driver` binary
        #[arg(long)]
        driver_bin: Option<PathBuf>,
        /// Prove source-to-optimized MIR correspondence for every compiled instance
        #[arg(long, conflicts_with = "eval_only")]
        check_mir: bool,
        /// Rebuild and reprove, requiring exact agreement with this MIR receipt
        #[arg(long, requires = "check_mir")]
        expected_mir: Option<PathBuf>,
        /// Skip dual-kernel AnTT certificate replay (inspect LLVM IR, ELF64, x86-64, and `#341` accounting only)
        #[arg(long)]
        eval_only: bool,
        /// Explicit path to `antt` binary
        #[arg(long)]
        antt_bin: Option<PathBuf>,
        /// Explicit path to `antt-core` binary
        #[arg(long)]
        antt_core_bin: Option<PathBuf>,
        /// Explicit path to AnTT standard library root
        #[arg(long)]
        antt_root: Option<PathBuf>,
        /// Emit canonical JSON output
        #[arg(long)]
        json: bool,
    },
    /// Verify an eBPF ELF64 (EM_BPF=247) object fail-closed and emit a SHA-256-sealed witness (#600)
    Ebpf {
        /// Path to Clang-compiled eBPF ELF64 `.o` object
        #[arg(long)]
        object: PathBuf,
        /// Optional ELF section name of the BPF program (e.g., `xdp`, `tc`, `.text`)
        #[arg(long)]
        program: Option<String>,
        /// Approved BPF helper numeric ID (repeatable; deny-by-default if omitted)
        #[arg(long = "allowed-helper", value_name = "ID")]
        allowed_helpers: Vec<i32>,
        /// Optional output path to write the sealed EbpfVerificationWitness JSON
        #[arg(long)]
        output: Option<PathBuf>,
        /// Emit canonical JSON output
        #[arg(long)]
        json: bool,
    },
}

/// Arguments for `contracts verify-macros` (WS-4 generic proc-macro verification).
#[derive(Debug, Args)]
pub struct VerifyMacrosArgs {
    /// Additional derive macro path to probe (repeatable; merges with `[proc_macros]` in contracts.toml)
    #[arg(long = "derive", value_name = "PATH")]
    pub derives: Vec<String>,

    /// Workspace crate dependency mapping `crate_name=relative/path` (repeatable)
    #[arg(long = "dep", value_name = "NAME=PATH")]
    pub deps: Vec<String>,

    /// Disable borrowed-lifetime & `Cow<'a, str>` probes for CLI-specified `--derive` targets
    #[arg(long)]
    pub no_borrowed_probes: bool,

    /// Disable `Self`-in-field-type & generic-collision probes for CLI-specified `--derive` targets
    #[arg(long)]
    pub no_self_probes: bool,

    /// Also extract and verify MIR of the macro-expanded probe crate via `cpp-contracts-rustc-driver`
    #[arg(long)]
    pub verify_expanded_mir: bool,

    /// Explicit path to `cpp-contracts-rustc-driver` (used with `--verify-expanded-mir`)
    #[arg(long, requires = "verify_expanded_mir")]
    pub driver_bin: Option<PathBuf>,

    /// Optional shared Cargo target directory reused across synthesized probes
    #[arg(long)]
    pub target_dir: Option<PathBuf>,

    /// Optional output path to write the sealed JSON report
    #[arg(long)]
    pub out: Option<PathBuf>,

    /// Emit JSON output on stdout
    #[arg(long)]
    pub json: bool,
}

#[derive(Clone, Copy, Debug, ValueEnum)]
pub enum ExpectationStage {
    /// Extract test assertions for review from a C or C++ compilation database
    Discover,
    Inventory,
    Validate,
    Approvals,
    Prove,
    Verify,
    Mutate,
}
