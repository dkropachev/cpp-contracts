//! Unified fail-closed error types for `contracts-cpp`.

use std::path::PathBuf;
use thiserror::Error;

/// Error type returned across `contracts-cpp` project manifest, model library,
/// harness, pilot, core-suite, coverage, and full-verification orchestration modules.
#[derive(Debug, Error)]
pub enum CppError {
    #[error("I/O error at `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("JSON serialization/deserialization error: {0}")]
    Json(#[from] serde_json::Error),

    #[error("TOML serialization/deserialization error: {0}")]
    Toml(#[from] toml::de::Error),

    #[error("schema error: {0}")]
    Schema(#[from] contracts_schema::SchemaError),

    #[error("AnTT verification/audit error: {0}")]
    AnTT(#[from] contracts_antt::AnTTError),

    #[error("boundary policy error: {0}")]
    Boundary(#[from] contracts_boundaries::BoundaryError),

    #[error("executable assurance error: {0}")]
    Exec(#[from] contracts_exec::ExecError),

    #[error("C++ frontend/coverage policy error: {0}")]
    FrontendCpp(#[from] contracts_frontend_cpp::CppFrontendError),

    #[error("sidecar parse/hygiene error: {0}")]
    Sidecar(#[from] contracts_sidecar::SidecarError),

    #[error("verification/suite error: {0}")]
    Verify(#[from] contracts_verify::VerifyError),

    #[error("incremental/replay error: {0}")]
    Incremental(#[from] contracts_incremental::IncrementalError),

    #[error("coverage gate error: {0}")]
    Gate(#[from] contracts_gate::GateError),

    #[error("C++ project manifest error: {0}")]
    Project(String),

    #[error("C++ project model library error: {0}")]
    Library(String),

    #[error("C++ project harness/fixture error: {0}")]
    Harness(String),

    #[error("C++ executable pilot error: {0}")]
    Pilot(String),

    #[error("C++ executable matrix error: {0}")]
    Matrix(String),

    #[error("C++ core-suite alignment error: {0}")]
    Suite(String),

    #[error("C++ coverage policy error: {0}")]
    Coverage(String),

    #[error("C++ full verification error: {0}")]
    FullVerify(String),
}
