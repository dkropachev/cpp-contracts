//! Native Rust C++ frontend (`contracts-frontend-cpp`):
//! - `compile_commands`: strict `compile_commands.json` loader, scope filter, header-probe detection, unobserved source file computation
//! - `libclang`: dynamic `dlopen`/`dlsym` FFI loader against pinned `libclang.so` with parallel `rayon` extraction
//! - `durable`: multi-profile gzip-compressed chunked durable inventory store (`CombinedDurableInventory`) with `#229` disjoint variant merging
//! - `session`: sealed multi-profile `AnnotationSession` (`bootstrap`, `check`, `seal`, `validate_session_receipt`)
//! - `cpp191`: native Rust `#191` C++ IR/lifetime extraction models (`templates`, `subobjects`, `intrusive`, `dispatch`, `unwinding`)

pub mod compile_commands;
pub mod cpp191;
pub mod durable;
pub mod error;
pub mod libclang;
pub mod session;

pub use compile_commands::{
    compute_unobserved_source_files, load_compile_commands, prefix_matches_component_boundary,
    split_shell_command, CompileCommandEntry, CompileDatabase, ProfileSpec, RawCompileCommand,
    ScopeFilter, CPP_HEADER_EXTENSIONS, CPP_SOURCE_EXTENSIONS, DEFAULT_EXCLUDED_COMPONENTS,
};
pub use cpp191::{
    build_virtual_dispatch_contract, extract_dispatch_table, extract_intrusive_model,
    extract_subobject_model, extract_template_receipts, extract_unwinding_model,
    map_cpp_type_to_shared, seal_template_receipt, to_shared_verification_unit,
    validate_dispatch_contract, validate_intrusive_model, validate_subobject_model,
    validate_template_receipt, validate_unwinding_model, Cpp191Bundle, DispatchContract,
    DispatchContractKind, ExceptionSpecKind, FrameAliasingMode, IntrusiveLinkMode,
    IntrusiveOwnershipModel, LandingPadCleanup, OptionalSubobjectSpec, ReentrancyMode,
    SpecializationKind, SubobjectFieldLayout, SubobjectLayoutModel, TemplateArgument,
    TemplateSpecializationReceipt, TerminationMode, UnionPayloadSpec,
    UnresolvedDispatchAssumption, UnwindingEdge, UnwindingEdgeKind, UnwindingModel,
    VirtualDispatchTable, VirtualSlotEntry,
};
pub use durable::{
    detect_git_provenance, merge_cross_profile_variants, read_verified_gzip_with_limit,
    sanitize_profile_dir_name, variant_binding_key, CombinedDurableInventory, DurableManifest,
    DurableProfileIndex, GitProvenance, MergedFunctionVariant, MergedInventory, TuChunkRef,
    DURABLE_KIND, DURABLE_MANIFEST_FILENAME, DURABLE_SCHEMA_VERSION, MAX_DECOMPRESSED_BYTES,
};
pub use error::CppFrontendError;
pub use libclang::{
    merge_extracted_function, ContextEntry, ExtractedBase, ExtractedDiagnostic, ExtractedField,
    ExtractedFunction, ExtractedRecord, FunctionParam, FunctionQualifiers, IncludedFile, LibClang,
    LibClangIdentity, MacroOwner, ProfileInventory, SourceLoc, TemplateArgInfo, TemplateParam,
    TuExtractionResult, COMPUTED_OR_UNEVALUATED_NOEXCEPT_EST, DEFAULT_LIBCLANG_CANDIDATES,
    UNCONDITIONAL_NOEXCEPT_EST,
};
pub use session::{
    validate_session_receipt, AnnotationSession, CaptureReceiptBinding, SessionCheckResult,
    SessionReceipt, SessionState, INITIAL_BACKLOG_FILENAME, SESSION_KIND,
    SESSION_RECEIPT_FILENAME, SESSION_SCHEMA_VERSION,
};
