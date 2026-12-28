//! Exercise the real CLI parser, the Cargo entry point and both failure exits.
#![cfg(target_os = "linux")]

use contracts_cli::{run_cargo_subcommand_with_io, run_with_io};
use contracts_schema::ExitCode;
use std::fs;

#[test]
fn both_entry_points_share_the_scylla_commands() {
    let mut plain = Vec::new();
    let mut cargo = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        ["contracts", "scylla", "projects", "source"],
        &mut plain,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass);
    let code = run_cargo_subcommand_with_io(
        [
            "cargo-contracts",
            "contracts",
            "scylla",
            "projects",
            "source",
        ],
        &mut cargo,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass);
    assert!(err.is_empty());
    assert_eq!(cargo, plain);
    let projects: serde_json::Value = serde_json::from_slice(&plain).unwrap();
    assert_eq!(projects.as_object().unwrap().len(), 41);
}

#[test]
fn unknown_jobs_and_missing_manifests_cannot_pass() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().to_str().unwrap();
    for (cmd, scope) in [("run", "omitted"), ("gate", "source")] {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_with_io(
            [
                "contracts",
                "scylla",
                cmd,
                scope,
                "--root",
                path,
                "--verifier",
                path,
                "--run-id",
                "one",
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, ExitCode::ToolOrIntegrityError);
        assert!(!err.is_empty());
        assert!(out.is_empty());
        assert!(fs::read_dir(root.path()).unwrap().next().is_none());
    }
}
