//! Cohesive Rust source-level MIR verification passes:
//! - `scalar`: MIR scalar lowering, preservation, structured values, collections/slices/buffers
//! - `ownership`: loans, origins, cleanup/drop-glue, exit paths, unsafe/FFI boundaries
//! - `async_mir`: coroutine frames, suspension points, boolean poll progress, waker paths,
//!   nested futures, and cancellation/request/timeout/speculation refinement
//! - `concurrency`: synchronization lock ordering, atomic orderings, stream/slot interference,
//!   callback dispatch, trait/generic specialization, and external-call discharge.

use crate::error::VerifyError;
use contracts_antt::{AnTTProjectInput, DualKernelVerdict};

pub mod async_mir;
pub mod cache;
pub mod closure;
pub mod concurrency;
pub mod delegations;
pub mod functional;
pub mod memory;
pub mod ownership;
mod poll_state;
pub mod poll_dispatch;
pub mod progress;
pub mod scalar;
pub mod source;
pub mod specialization;
pub mod structural;

pub use cache::{
    RustMirCacheStats, RustMirProofCache, RUST_MIR_CACHE_KEY_PREFIX, RUST_MIR_CACHE_SCHEMA_VERSION,
};

pub use async_mir::{
    check_boolean_poll_progress, check_coroutine_frame, check_nested_future_progress,
    check_refinement_obligations, check_waker_paths, CoroutineFrameReport, CoroutineFrameSpec,
    FrameLocal, NestedFutureSpec, RefinementKind, RefinementPlan, RefinementReport,
    SuspensionPoint, WakerPathReport, WakerPollBranch, WakerProtocolSpec, WakerWakeSite,
};
pub use concurrency::{
    check_atomic_orderings, check_callback_dispatch, check_external_call_discharge,
    check_lock_ordering, check_specialization_binding, check_stream_slot_interference,
    AtomicOpSpec, AtomicOrdering, AtomicOrderingReport, CallbackDispatchResult,
    CallbackDispatchSpec, ExternalCallResult, ExternalCallSpec, InterferenceCheckResult,
    LockOrderSpec, SpecializationBindingSpec, SpecializationResult, StreamSlotResult,
    StreamSlotSpec,
};
pub use ownership::{
    audit_unsafe_boundaries, check_cleanup_drop_glue, check_exit_paths, check_loans, check_origins,
    CleanupAuditReport, DropGlueSpec, ExitPathAuditReport, ExitPathKind, ExitPathRecord,
    LoanAuditReport, LoanInterval, LoanKind, OriginAuditReport, OriginConstraint,
    UnsafeBoundarySite,
};
pub use scalar::{
    check_collection_bounds, check_structured_value, lower_and_check_rust_scalar,
    CollectionBoundsResult, MirScalarPreservationReport, SliceBoundsSpec, StructFieldSpec,
    StructuredCheckResult, StructuredValueSpec,
};
pub use source::{verify_rust_extraction_report, verify_rust_extraction_report_with_cache};
pub use functional::{
    try_verify_functional_mir_rust_function, verify_async_protocol_refinement,
    verify_codec_roundtrip_spec, verify_collection_buffer_spec, verify_generic_specialization_spec,
    verify_map_semantics_spec, verify_precondition_guarded_spec, verify_set_semantics_spec,
    verify_struct_opaque_fields_spec, AsyncProtocolSpec, AsyncTransitionEdge, CodecRoundTripKind,
    CodecRoundTripSpec, CollectionBufferSpec, FunctionalFamily, FunctionalVerdict,
    GenericSpecializationSpec, MapOperationSpec, PreconditionGuardedSpec, SetOperationSpec,
    StructOpaqueFieldSpec, TaggedCtorKind,
};

/// Compare a kernel receipt with the complete project regenerated from MIR.
fn check_project(
    receipt: &contracts_antt::AnTTReceipt,
    project: &AnTTProjectInput,
) -> Result<(), VerifyError> {
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || !receipt.dual_kernel.terminal_passed
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
        || !project.extra_mounts.is_empty()
        || receipt.project_name != project.project_name
        || receipt.native_extensions != project.native_extensions
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || receipt.dual_kernel.axioms_none_count != project.shown_theorems.len()
        || receipt.input_digests.len() != project.files.len() + 1
        || !receipt.input_digests.contains_key("antt-project.json")
        || project.files.iter().any(|(name, contents)| {
            receipt.input_digests.get(name)
                != Some(&contracts_schema::sha256_bytes(contents.as_bytes()))
        })
    {
        return Err(VerifyError::IntegrityViolation(
            "receipt does not prove the current MIR project".into(),
        ));
    }
    Ok(())
}
