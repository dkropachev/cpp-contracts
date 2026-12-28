//! x86-64 TSO memory-ordering verification, coroutine/RAII drop modeling,
//! HALO taint-escape analysis, and dual-kernel AnTT replay (#205).

pub mod coroutine;
pub mod memory_ordering;
pub mod proof;

pub use coroutine::{
    analyze_halo_taint_escape, has_cleanup_or_unwind_pad, verify_coroutine_raii_model,
    CoroutineEdge, CoroutineLoweringModel, CoroutineState, CoroutineVerificationSummary,
    ExitPathDropSummary, HaloEscapeFinding, HaloEscapeKind, HaloTaintAnalysis, ResourceDropRecord,
    MANDATORY_EXIT_KINDS,
};
pub use memory_ordering::{
    check_observe_before_payload, check_payload_before_publish, extract_llvm_memory_events,
    extract_x86_memory_events, tso_fence_ok, tso_load_ok, tso_rmw_ok, tso_store_ok,
    tso_store_with_fence_ok, verify_tso_memory_ordering, AtomicLoweringRequirement, LlvmMemEvent,
    MemOrder, MemoryOrderingCheckResult, X86MemEvent, X86MemEventKind,
};
pub use proof::{
    replay_concurrency_dual_kernel, run_concurrency_lowering_pipeline, ConcurrencyLoweringReceipt,
    CPP_CONCURRENCY_FIXTURE, RUST_CONCURRENCY_FIXTURE,
};
