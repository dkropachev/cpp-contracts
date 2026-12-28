//! Native Rust Scylla verification stages, controls, incremental benchmark
//! phase runner, and loaded executable matrix capture.
//!
//! Replaces all legacy Python proof adapter subprocesses with direct native
//! Rust engines built on `contracts-antt`, `contracts-exec`,
//! `contracts-frontend-rust`, `contracts-gate`, `contracts-incremental`,
//! `contracts-verify`, `contracts-boundaries`, and `contracts-schema`.

pub mod benchmark_phase;
pub mod controls;
pub mod loaded_capture;
pub mod source_stages;

use crate::Result;
use serde_json::Value;
use std::path::{Path, PathBuf};

/// Resolve the repository verifier root cleanly without `..` path components.
pub fn default_verifier_root() -> PathBuf {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .ancestors()
        .nth(3)
        .unwrap_or(manifest_dir)
        .to_path_buf()
}

pub(crate) fn canonical_verifier(verifier: Option<&Path>) -> Result<PathBuf> {
    let base = verifier
        .map(Path::to_path_buf)
        .unwrap_or_else(default_verifier_root);
    base.canonicalize()
        .map_err(|e| format!("{}: {e}", base.display()))
}

/// Complete list of native Scylla proof and control stage names dispatched by
/// `contracts scylla native <stage>`.
pub const KNOWN_STAGES: &[&str] = &[
    "kernel-controls",
    "check",
    "test_stream_interference",
    "nested_request",
    "reader_progress",
    "test_reader_progress",
    "frames",
    "connection_setup",
    "pool",
    "metadata",
    "session",
    "writer",
    "test_public_api",
    "public_api",
    "handoff",
    "codec",
    "scalar_preservation",
    "test_scalar_preservation",
    "stream_machine",
    "test_stream_machine",
    "linkage",
    "test_linkage",
    "extensions",
    "build_matrix",
    "test_trust",
    "test_executable_matrix",
];

/// Dispatch one native Scylla proof or control stage inside the driver checkout.
pub fn dispatch(
    driver: &Path,
    verifier: Option<&Path>,
    stage: &str,
    args: &[String],
) -> Result<Value> {
    match stage {
        "kernel-controls" => controls::kernel_controls(),
        "test_public_api" => controls::test_public_api(),
        "test_trust" => controls::test_trust(),
        "test_scalar_preservation" => controls::test_scalar_preservation(),
        "test_stream_machine" => controls::test_stream_machine(),
        "test_linkage" => controls::test_linkage(),
        "test_reader_progress" => controls::test_reader_progress(),
        "test_executable_matrix" => controls::test_executable_matrix(driver, args),
        "check" => source_stages::check(driver, verifier, args),
        "test_stream_interference" => source_stages::stream_interference(driver, args),
        "nested_request" => source_stages::nested_request(driver, args),
        "reader_progress" => source_stages::reader_progress(driver, args),
        "frames" => source_stages::frames(driver, args),
        "connection_setup" => source_stages::connection_setup(driver, args),
        "pool" => source_stages::pool(driver, args),
        "metadata" => source_stages::metadata(driver, args),
        "session" => source_stages::session(driver, args),
        "writer" => source_stages::writer(driver, args),
        "public_api" => source_stages::public_api(driver, args),
        "handoff" => source_stages::handoff(driver, args),
        "codec" => source_stages::codec(driver, args),
        "scalar_preservation" => source_stages::scalar_preservation(driver, verifier, args),
        "stream_machine" => source_stages::stream_machine(driver, verifier, args),
        "linkage" => source_stages::linkage(driver, verifier, args),
        "extensions" => source_stages::extensions(driver, args),
        "build_matrix" => source_stages::build_matrix(driver, verifier, args),
        other => Err(format!("unknown native Scylla stage `{other}`")),
    }
}
