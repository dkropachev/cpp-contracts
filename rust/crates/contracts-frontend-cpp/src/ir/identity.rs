//! Canonical IR implementation identity and per-function / per-report digests.

use contracts_schema::canonical_json_sha256;
use serde::{Deserialize, Serialize};
use std::sync::OnceLock;

use crate::error::CppFrontendError;
use crate::ir::schema::{IrFunction, IrReport, IR_SCHEMA_VERSION, IR_SEMANTICS};

// Bump when extractor or executor behavior changes independently of the schema.
const IMPLEMENTATION_REVISION: u32 = 2;

/// Deterministic implementation identity for the native Rust C++ IR extractor/executor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IrImplementationIdentity {
    pub extractor: String,
    pub crate_version: String,
    pub implementation_revision: u32,
    pub schema_version: u32,
    pub semantics: String,
    pub fingerprint: String,
}

/// Return the canonical implementation identity for this Rust scalar IR frontend.
pub fn ir_implementation_identity() -> Result<IrImplementationIdentity, CppFrontendError> {
    Ok(current_identity()?.clone())
}

// Only compile-time constants enter this process-wide key. Source evidence
// and function fingerprints are recomputed for every extraction.
pub(super) fn current_identity() -> Result<&'static IrImplementationIdentity, CppFrontendError> {
    static IDENTITY: OnceLock<IrImplementationIdentity> = OnceLock::new();
    if let Some(identity) = IDENTITY.get() {
        return Ok(identity);
    }
    let extractor = "contracts-frontend-cpp::ir".to_string();
    let crate_version = env!("CARGO_PKG_VERSION").to_string();
    let semantics = IR_SEMANTICS.to_string();
    let fingerprint = canonical_json_sha256(&(
        &extractor,
        &crate_version,
        IMPLEMENTATION_REVISION,
        IR_SCHEMA_VERSION,
        &semantics,
    ))?;
    Ok(IDENTITY.get_or_init(|| IrImplementationIdentity {
        extractor,
        crate_version,
        implementation_revision: IMPLEMENTATION_REVISION,
        schema_version: IR_SCHEMA_VERSION,
        semantics,
        fingerprint,
    }))
}

/// Compute the deterministic canonical SHA-256 fingerprint of an `IrFunction`
/// (excluding `ir_fingerprint` itself).
pub fn compute_function_ir_fingerprint(func: &IrFunction) -> Result<String, CppFrontendError> {
    Ok(canonical_json_sha256(&(
        &current_identity()?.fingerprint,
        &func.id,
        &func.usr,
        &func.qualified_name,
        &func.canonical_signature,
        func.noexcept,
        func.extraction_status,
        func.closure_status,
        &func.unsupported_reason,
        &func.parameters,
        &func.result_type,
        &func.body,
        &func.dependencies,
    ))?)
}

/// Compute the deterministic canonical SHA-256 digest of a complete `IrReport`.
pub fn compute_report_ir_fingerprint(report: &IrReport) -> Result<String, CppFrontendError> {
    Ok(canonical_json_sha256(report)?)
}
