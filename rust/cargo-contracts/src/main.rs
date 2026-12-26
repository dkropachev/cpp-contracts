//! Rust-facing Cargo command (`cargo contracts ...`) exposing the shared
//! verification pipeline for Rust crates (#47).

use std::env;
use std::path::PathBuf;
use std::process::{self, Command};

const VERSION: &str = env!("CARGO_PKG_VERSION");

fn usage() {
    eprintln!(
        "cargo-contracts {VERSION} — Rust contract extraction and shared verification\n\
         \n\
         USAGE:\n\
         \tcargo contracts inventory [OPTIONS]\n\
         \tcargo contracts coverage [OPTIONS]\n\
         \tcargo contracts verify [OPTIONS]\n\
         \tcargo contracts report --run <DIR> [--format text|json]\n\
         \tcargo contracts --version\n\
         \n\
         ENVIRONMENT:\n\
         \tCPP_CONTRACTS_PYTHON   Python 3 interpreter (default: python3)\n\
         \tCPP_CONTRACTS_ROOT     Path to cpp-contracts checkout (optional if installed)\n"
    );
}

fn find_repo_root() -> Option<PathBuf> {
    if let Ok(root) = env::var("CPP_CONTRACTS_ROOT") {
        let p = PathBuf::from(root);
        if p.join("cpp_contracts").is_dir() {
            return Some(p);
        }
    }
    if let Ok(exe) = env::current_exe() {
        for ancestor in exe.ancestors() {
            if ancestor.join("cpp_contracts").is_dir() {
                return Some(ancestor.to_path_buf());
            }
        }
    }
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    for ancestor in manifest_dir.ancestors() {
        if ancestor.join("cpp_contracts").is_dir() {
            return Some(ancestor.to_path_buf());
        }
    }
    None
}

fn main() {
    let mut args: Vec<String> = env::args().skip(1).collect();
    // When invoked as `cargo contracts ...`, Cargo passes "contracts" as argv[1].
    if args.first().map(|s| s.as_str()) == Some("contracts") {
        args.remove(0);
    }
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        usage();
        process::exit(0);
    }
    if matches!(args[0].as_str(), "-V" | "--version") {
        println!("cargo-contracts {VERSION}");
        process::exit(0);
    }

    let sub = args[0].as_str();
    let cli_sub = match sub {
        "inventory" => "inventory-rust",
        "coverage" => "coverage-rust",
        "verify" => "verify-rust",
        "report" => "report",
        other => {
            eprintln!("cargo-contracts: unknown subcommand `{other}` (expected `inventory`, `verify` or `report`)");
            process::exit(2);
        }
    };

    let python = env::var("CPP_CONTRACTS_PYTHON").unwrap_or_else(|_| "python3".into());
    let mut cmd = Command::new(&python);
    cmd.arg("-m").arg("cpp_contracts.cli").arg(cli_sub);
    cmd.args(&args[1..]);

    if let Some(root) = find_repo_root() {
        let existing = env::var("PYTHONPATH").unwrap_or_default();
        let py_path = if existing.is_empty() {
            root.to_string_lossy().into_owned()
        } else {
            format!("{}:{existing}", root.display())
        };
        cmd.env("PYTHONPATH", py_path);
    }

    match cmd.status() {
        Ok(status) => process::exit(status.code().unwrap_or(2)),
        Err(err) => {
            eprintln!("cargo-contracts: failed to launch `{python} -m cpp_contracts.cli`: {err}");
            process::exit(2);
        }
    }
}
