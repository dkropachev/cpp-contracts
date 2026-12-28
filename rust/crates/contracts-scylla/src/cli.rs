use crate::{
    assets, features, gate, inventory, io, native, ownership, replay, runner, runtime, selection,
    Result,
};
use clap::{Subcommand, ValueEnum};
use serde_json::{json, Value};
use std::{
    io::Write,
    path::{Path, PathBuf},
};

#[derive(Debug, clap::Args)]
pub struct Args {
    #[command(subcommand)]
    command: Action,
}

#[derive(Debug, Clone, Copy, ValueEnum)]
enum Scope {
    Source,
    Full,
}
impl Scope {
    fn name(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Full => "full",
        }
    }
    fn full(self) -> bool {
        matches!(self, Self::Full)
    }
}
#[derive(Debug, Clone, clap::Args)]
struct Attempt {
    #[arg(long)]
    verifier: PathBuf,
    #[arg(long)]
    run_id: String,
}
#[derive(Debug, Clone, Subcommand)]
enum Action {
    /// Collect one source, full, matrix, loaded, runtime or benchmark receipt.
    Run {
        job: String,
        #[command(flatten)]
        attempt: Attempt,
    },
    /// Validate the receipts for a single attempt and write the coverage report.
    Gate {
        scope: Scope,
        #[command(flatten)]
        attempt: Attempt,
        #[arg(long)]
        require_whole: bool,
    },
    /// Inspect an individual receipt from this checkout.
    Validate {
        job: String,
        receipt: PathBuf,
        #[command(flatten)]
        attempt: Attempt,
    },
    /// Replay the loaded executable for default and all stable features.
    Loaded {
        directory: PathBuf,
        #[arg(long)]
        verifier: PathBuf,
        /// Append stable Cargo requests from a JSON array.
        #[arg(long)]
        requests: Option<PathBuf>,
        #[arg(long)]
        require_whole: bool,
    },
    /// Extract the production package inventories. Translation remains unexamined.
    Collect {
        directory: PathBuf,
        #[arg(long)]
        rustc_wrapper: PathBuf,
    },
    /// Reconcile the source targets in the three package inventories.
    Backlog { directory: PathBuf },
    /// Reconcile operation listings and the handoff evidence.
    Ledger { scope: Scope, directory: PathBuf },
    /// Inject a panic during task registration and check the abort guard.
    Registration,
    /// Exercise the paging contract against production and mutated sources.
    Paging,
    /// Run real dual-kernel AnTT verification across all 39 embedded Scylla .antt models.
    AnttSuite,
    /// Run live rustc_driver 2-profile workspace coverage, 100% obligation classification, and Rust domain AnTT verification.
    Coverage {
        #[arg(long)]
        verifier: PathBuf,
        #[arg(long)]
        driver_bin: Option<PathBuf>,
        #[arg(long)]
        coverage_json: Option<PathBuf>,
        #[arg(long)]
        skip_antt_domains: bool,
        #[arg(long)]
        allow_dirty: bool,
    },
    /// Run #185 Cargo feature-space partitioning and checked EquivalenceJustification across all canonical feature representatives.
    Features,
    /// Run real compiled Rust M2 executable verification matrix across dev and release (#346).
    Matrix {
        #[arg(long)]
        work_dir: PathBuf,
    },
    /// Run unified full ScyllaDB Rust driver verification (39 AnTT models, live 2-profile rustc_driver coverage, #185 feature audit, #186 two-phase replay, and #189 complete-coverage gate) (#347).
    Verify {
        #[arg(long)]
        verifier: PathBuf,
        #[arg(long)]
        work_dir: PathBuf,
        #[arg(long)]
        driver_bin: Option<PathBuf>,
        #[arg(long)]
        coverage_json: Option<PathBuf>,
        #[arg(long)]
        source_revision: Option<String>,
        #[arg(long, default_value_t = 4)]
        workers: usize,
        #[arg(long)]
        allow_dirty: bool,
    },
    #[command(hide = true)]
    Projects { scope: Scope },
    #[command(hide = true)]
    PublicLaws,
    #[command(hide = true)]
    Domain,
    #[command(hide = true)]
    Space,
    #[command(hide = true)]
    Requests,
    #[command(hide = true)]
    Ownership,
    #[command(hide = true)]
    Materialize,
    #[command(hide = true)]
    Omissions,
    #[command(hide = true)]
    ReplayControls,
    #[command(hide = true)]
    Benchmark {
        #[arg(long)]
        verifier: PathBuf,
    },
    #[command(hide = true)]
    Native {
        stage: String,
        #[arg(long)]
        verifier: Option<PathBuf>,
        #[arg(last = true, allow_hyphen_values = true)]
        args: Vec<String>,
    },
    #[command(hide = true)]
    BenchmarkPhase {
        #[arg(long)]
        verifier: PathBuf,
        #[arg(long)]
        source: PathBuf,
        #[arg(long)]
        target: PathBuf,
        #[arg(long)]
        output: PathBuf,
        #[arg(long)]
        store: PathBuf,
        #[arg(long)]
        previous: Option<PathBuf>,
        #[arg(long)]
        phase: String,
    },
    #[command(hide = true)]
    LoadedCapture {
        #[arg(long)]
        verifier: PathBuf,
        #[arg(long)]
        output: PathBuf,
        #[arg(long)]
        request: String,
    },
}
fn absolute(path: &Path) -> Result<PathBuf> {
    path.canonicalize()
        .map_err(|e| format!("{}: {e}", path.display()))
}
fn input() -> Result<Value> {
    io::read(Path::new("/dev/stdin"))
}
pub fn execute(root: &Path, cli: &Args, out: &mut impl Write) -> Result<bool> {
    let driver = absolute(root)?;
    let id = |a: &Attempt| runner::binding(&driver, &absolute(&a.verifier)?, &a.run_id);
    let value = match cli.command.clone() {
        Action::Run { job, attempt } => {
            runner::run(
                &driver,
                &absolute(&attempt.verifier)?,
                &job,
                &attempt.run_id,
            )?;
            return Ok(true);
        }
        Action::Gate {
            scope,
            attempt,
            require_whole,
        } => {
            let report = gate::consolidate(&driver, scope.name(), &id(&attempt)?)?;
            let markdown = gate::markdown(&report);
            io::save(&driver.join("build/coverage.json"), &report)?;
            io::write(&driver.join("build/coverage.md"), markdown.as_bytes())?;
            write!(out, "{markdown}").map_err(|e| e.to_string())?;
            return Ok(report["selected_passed"] == true
                && (!require_whole || report["whole_driver"] == "proved"));
        }
        Action::Validate {
            job,
            receipt,
            attempt,
        } => {
            gate::validate(&driver, &job, &io::read(&receipt)?, &id(&attempt)?)?;
            return Ok(true);
        }
        Action::Loaded {
            directory,
            verifier,
            requests,
            require_whole,
        } => {
            let extra = requests
                .as_deref()
                .map(io::read)
                .transpose()?
                .unwrap_or_else(|| json!([]));
            let report = replay::loaded::run(
                &driver,
                &absolute(&verifier)?,
                &directory,
                extra
                    .as_array()
                    .ok_or("expected an array of Cargo requests")?,
            )?;
            writeln!(
                out,
                "{} outcomes, {} unexamined cells. Whole executable {}",
                report["outcomes"], report["missing_cells"], report["whole_executable"]
            )
            .map_err(|e| e.to_string())?;
            return Ok(!require_whole || report["complete"] == true);
        }
        Action::Collect {
            directory,
            rustc_wrapper,
        } => inventory::collect(&driver, &directory, &absolute(&rustc_wrapper)?)?,
        Action::Backlog { directory } => inventory::backlog(&directory)?,
        Action::Ledger { scope, directory } => {
            inventory::ledger(&directory, &io::revision(&driver)?, scope.full())?
        }
        Action::Registration => {
            runtime::registration(&driver, &driver.join("build/check/stable"))?;
            return Ok(true);
        }
        Action::Paging => {
            runtime::paging(&driver, &driver.join("build/check/paging/controls"))?;
            return Ok(true);
        }
        Action::AnttSuite => {
            let report = crate::antt_suite::run_all_scylla_antt_models()?;
            serde_json::to_value(&report).map_err(|e| e.to_string())?
        }
        Action::Coverage {
            verifier,
            driver_bin,
            coverage_json,
            skip_antt_domains,
            allow_dirty,
        } => {
            let opts = crate::workspace_audit::WorkspaceAuditOptions {
                driver_binary: driver_bin.as_deref().map(absolute).transpose()?,
                coverage_json: coverage_json.as_deref().map(absolute).transpose()?,
                run_antt_domains: !skip_antt_domains,
                allow_dirty,
            };
            let report =
                crate::workspace_audit::run_workspace_audit(&driver, &absolute(&verifier)?, &opts)?;
            serde_json::to_value(&report).map_err(|e| e.to_string())?
        }
        Action::Features => {
            let report = crate::feature_audit::run_feature_audit(&driver)?;
            serde_json::to_value(&report).map_err(|e| e.to_string())?
        }
        Action::Matrix { work_dir } => {
            let report = crate::matrix::run_scylla_executable_matrix(&driver, &work_dir)?;
            serde_json::to_value(&report).map_err(|e| e.to_string())?
        }
        Action::Verify {
            verifier,
            work_dir,
            driver_bin,
            coverage_json,
            source_revision,
            workers,
            allow_dirty,
        } => {
            let opts = crate::verify::ScyllaVerifyOptions {
                work_dir,
                max_workers: workers,
                driver_binary: driver_bin.as_deref().map(absolute).transpose()?,
                coverage_json: coverage_json.as_deref().map(absolute).transpose()?,
                source_revision,
                allow_dirty,
            };
            let report =
                crate::verify::run_scylla_full_verification(&driver, &absolute(&verifier)?, &opts)?;
            serde_json::to_value(&report).map_err(|e| e.to_string())?
        }
        Action::Projects { scope } => selection::required_projects(scope.full()),
        Action::PublicLaws => crate::public::declarations(&driver)?,
        Action::Domain => {
            json!({"packages":features::PACKAGES,"extensions":features::EXTENSIONS,"laws":features::laws()})
        }
        Action::Space => crate::domain::space(&driver)?,
        Action::Requests => features::requests(&driver, &input()?)?,
        Action::Ownership => ownership::registration(&input()?)?,
        Action::Materialize => json!(ownership::materialize(
            &input()?,
            assets::REGISTRATION_ANTT
        )?),
        Action::Omissions => {
            selection::validate_omissions("send_request", &input()?, &replay::JUSTICE)?;
            json!(true)
        }
        Action::ReplayControls => {
            replay::controls(
                &driver.join("build/check"),
                &io::identity(&driver, "controls")?,
            )?;
            return Ok(true);
        }
        Action::Benchmark { verifier } => {
            crate::benchmark::run(&driver, &absolute(&verifier)?, &driver.join("build/check"))?;
            return Ok(true);
        }
        Action::Native {
            stage,
            verifier,
            args,
        } => {
            let verifier = verifier.as_deref().map(absolute).transpose()?;
            native::dispatch(&driver, verifier.as_deref(), &stage, &args)?
        }
        Action::BenchmarkPhase {
            verifier,
            source,
            target,
            output,
            store,
            previous,
            phase,
        } => native::benchmark_phase::run_phase(
            &absolute(&verifier)?,
            &source,
            &target,
            &output,
            &store,
            previous.as_deref(),
            &phase,
        )?,
        Action::LoadedCapture {
            verifier,
            output,
            request,
        } => {
            let verifier = absolute(&verifier)?;
            let binding = runner::binding(&driver, &verifier, "loaded")?;
            let space = crate::domain::space(&driver)?;
            let req: Value =
                serde_json::from_str(&request).map_err(|e| format!("invalid request JSON: {e}"))?;
            let primed = output.file_name().and_then(|s| s.to_str()) == Some("primed");
            native::loaded_capture::capture_phase(
                &driver, &verifier, &output, &space, &req, primed, &binding,
            )?
        }
    };
    writeln!(out, "{value}").map_err(|e| e.to_string())?;
    Ok(true)
}
