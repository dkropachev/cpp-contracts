use crate::{features, gate, inventory, io, ownership, replay, runner, runtime, selection, Result};
use clap::{Subcommand, ValueEnum};
use serde_json::{json, Value};
use std::{
    fs,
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
        Action::Projects { scope } => selection::required_projects(scope.full()),
        Action::PublicLaws => crate::public::declarations(&driver)?,
        Action::Domain => {
            json!({"packages":features::PACKAGES,"extensions":features::EXTENSIONS,"laws":features::laws()})
        }
        Action::Space => crate::domain::space(&driver)?,
        Action::Requests => features::requests(&driver, &input()?)?,
        Action::Ownership => ownership::registration(&input()?)?,
        Action::Materialize => {
            let template = fs::read_to_string(driver.join("contracts/Registration.antt"))
                .map_err(|e| e.to_string())?;
            json!(ownership::materialize(&input()?, &template)?)
        }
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
    };
    writeln!(out, "{value}").map_err(|e| e.to_string())?;
    Ok(true)
}
