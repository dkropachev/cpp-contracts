//! Rust M2 executable assurance bridges (Phase 4 / #328 Part 1).
//!
//! Cohesive native Rust implementation covering:
//!   - `llvm` — post-optimization Rust LLVM IR partition observation, typed acyclic SSA
//!     body lowering, inline-body region checking, and `RustLlvmPreservationReceipt`.
//!   - `machine` — standalone & inline x86-64 object refinement, Rattle checksum encoding,
//!     and codegen scalar-CPU/stack certificate validation producing `RustMachineRefinementReceipt`.
//!   - `linkage` — GNU `ar` `.rlib` parser, ELF64 envelope/table inspection, static-link
//!     & dynamic runtime-link verification, loaded enum tag predicate binding, and embedded
//!     ABI/composition boundary assumptions.
//!   - `events` — event object LSDA/jump-table parsing, event machine decoding & execution,
//!     fence/coherence checks, coroutine frame mapping, and driver wake-transfer handoff lowering.
//!   - `matrix` — multi-profile (`dev` + `release`), multi-request Rust executable matrix
//!     orchestrator enforcing cold-vs-primed equivalence and fail-closed non-promotion.

pub mod events;
pub mod linkage;
pub mod loaded;
pub mod llvm;
pub mod machine;
pub mod matrix;
pub mod paths;
pub mod refinement;

pub use events::{
    check_memory_coherence_order, decode_event_function, extract_event_tables,
    lower_driver_handoff, parse_lsda_landing_pads, validate_event_path,
    verify_coroutine_frame_mapping, verify_fence_barrier, verify_rust_event_traces,
    CoroutineFrameSpec, CoroutineVariantLayout, DriverTransitionEdge, EventAddress,
    EventInstruction, EventMachine, EventObjectTables, EventRunOutcome, EventTableIndex,
    EventTraceRecord, EventValue, LockOrderKind, LoweredHandoffGraph, LsdaCallSite,
    MemoryOrderObservation, RmwVerification, RustEventVerificationReceipt,
    RustEventVerificationSpec, CANONICAL_EVENT_OPERATIONS, RUST_EVENTS_RECEIPT_KIND,
    RUST_EVENTS_SCHEMA_VERSION,
};
pub use linkage::{
    assess_composition_boundaries, decode_loaded_tag_predicate, default_backend_assumptions,
    default_closed_boundaries, extract_rlib_object_member, inspect_elf64_envelope,
    inspect_rlib_archive, lower_call_signature, parse_linked_elf_tables, parse_rlib_members,
    validate_static_exchange, verify_loaded_tag_entry, verify_runtime_link_inventory,
    verify_static_link_image, verify_static_startup_code, workspace_archive_digest, AbiClass,
    AbiProfile, AbiType, BackendAssumptionInventory, BoundaryCategory, BoundaryCategoryStatus,
    BoundaryClassification, CallSignature, CompositionBoundaryAssessment, DecodedTagPredicate,
    Elf64DynamicEntry, Elf64Envelope, Elf64Segment, LinkedElfTables, LoadedTagEntryInput,
    LoadedTagProfile, LoadedTagReceipt, LoweredCallSignature, LoweredParamLocation,
    LoweredReturnLocation, RlibArchiveIndex, RlibMember, RuntimeLinkInventoryReceipt,
    RuntimeLinkPlacement, StaticLinkExchange, StaticLinkReceipt, StaticRelocReference,
    StaticStartupSummary, LOADED_TAG_PREMISES, RUNTIME_OPEN_OBLIGATIONS,
};
pub use llvm::{
    check_rust_llvm_inline_regions, check_rust_llvm_preservation, lower_rust_llvm_body,
    observe_rust_llvm_partitions, parse_llvm_constant, rust_scalar_bits, CheckedInlineLlvmRegion,
    CheckedStandaloneLlvmBody, InlineAuxiliaryBound, InlineStoreHandoff, LlvmInventoryRecord,
    ObservedLlvmDefinition, PreservationExpr, PreservationProgram, RustBufferGeometry,
    RustInlineRegionKind, RustInlineSiteRef, RustLayoutObservation, RustLlvmClaimInput,
    RustLlvmClaimReport, RustLlvmPartitionFile, RustLlvmPartitionObservation,
    RustLlvmPreservationReceipt, RustLtoMode, RustMemoryKind, RUST_LLVM_RECEIPT_KIND,
    RUST_LLVM_RECEIPT_SCHEMA_VERSION, RUST_X86_64_LINUX_DATALAYOUT,
};
pub use machine::{
    check_rust_machine_refinement, packaged_codegen_antt_digests, prepare_compilation_certificate,
    rattle_checksum, render_antt_byte_definitions, validate_codegen_optimization_flags,
    verify_compilation_certificate_state, verify_rattle_checksum, verify_rust_inline_machine_site,
    verify_rust_machine_function, ByteSpan, CodegenOptimizationPolicy, CodegenPreset,
    CompilationCertificatePlan, RustInlineMachineRegionReport, RustInlineMachineSite,
    RustMachineAbiSummary, RustMachineFunctionReport, RustMachineObjectInput,
    RustMachineRefinementReceipt, CERTIFICATE_ROOTS, RUST_BASELINE_X86_FEATURES,
    RUST_MACHINE_RECEIPT_KIND, RUST_MACHINE_RECEIPT_SCHEMA_VERSION,
};
pub use matrix::{
    evaluate_rust_executable_matrix, EvaluatedRustExecutableCell, RustExecutableCellInput,
    RustExecutableMatrixInput, RustExecutableMatrixReceipt, RustFeatureRequest, RustRequestSpace,
    RustRootCellEntry, RUST_EXEC_MATRIX_KIND, RUST_EXEC_MATRIX_SCHEMA_VERSION,
};
