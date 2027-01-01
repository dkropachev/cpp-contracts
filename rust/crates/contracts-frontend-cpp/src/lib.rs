//! Native Rust C++ frontend (`contracts-frontend-cpp`):
//! - `compile_commands`: strict `compile_commands.json` loader, scope filter, header-probe detection, unobserved source file computation
//! - `libclang`: dynamic `dlopen`/`dlsym` FFI loader against pinned `libclang.so` with parallel `rayon` extraction
//! - `durable`: multi-profile gzip-compressed chunked durable inventory store (`CombinedDurableInventory`) with `#229` disjoint variant merging
//! - `session`: sealed multi-profile `AnnotationSession` (`bootstrap`, `check`, `seal`, `validate_session_receipt`) with held-open `O_NOFOLLOW` FD pinning
//! - `coverage_policy`: immutable Git `trusted_baseline` policy, zero-regression coverage baseline checks, configuration matrix tracking, and declarative unlisted-header checks
//! - `native_replay`: VFS-frozen `-ivfsoverlay` generator, volatile macro & flag guards, `.d` depfile parser, `clang-query` role/macro-owner transport, `#embed` raw-token guard, and `O_NOFOLLOW` FD pinning
//! - `ir`: native C++ scalar IR v1 schema & validator, Clang AST JSON lowerer, reference `Machine` interpreter, builtin & instantiated destructor capture, and canonical IR digests
//! - `cpp191`: native Rust `#191` C++ IR/lifetime extraction models + real IR body & typed contract adaptation into `SharedVerificationUnit`

pub mod compile_commands;
pub mod coverage_policy;
pub mod cpp191;
mod ast_json;
pub use ast_json::declarations as parse_ast_roots;
pub mod deleted;
pub mod durable;
pub mod error;
pub mod exits;
pub mod fsm;
pub mod ir;
pub mod libclang;
pub mod members;
pub mod native_replay;
pub mod probe;
pub mod session;
pub mod transitions;

pub use compile_commands::{
    compute_unobserved_source_files, is_c_dialect, is_cpp_only_flag, is_gcc_only_kernel_flag,
    load_compile_commands, prefix_matches_component_boundary, split_shell_command,
    CompileCommandEntry, CompileDatabase, ProfileSpec, RawCompileCommand, ScopeFilter,
    CPP_HEADER_EXTENSIONS, CPP_SOURCE_EXTENSIONS, C_SOURCE_EXTENSIONS, DEFAULT_EXCLUDED_COMPONENTS,
};
pub use coverage_policy::{
    build_coverage_snapshot, check_coverage_against_baseline, check_unlisted_headers,
    combine_configuration_matrix, compute_baseline_fingerprint, is_valid_git_sha,
    load_trusted_baseline, seal_annotation_baseline, validate_annotation_baseline,
    validate_synchronization_ancestor, AnnotationBaseline, BaselineFunctionEntry,
    CiBaselineEvidence, ConfigurationMatrixReport, ConfigurationReportRef, CoverageCheckReport,
    CoverageCounts, CoverageDiagnostic, CoverageFunctionResult, CoverageProfileSummary,
    CoverageScope, CoverageSnapshot, ForkSynchronizationRecord, FunctionCompletion, GitRefRecord,
    LintedContractEntry, LintedTypeEntry, SynchronizationMethod, SynchronizationProvenance,
    UnlistedHeaderReport, BASELINE_KIND, BASELINE_SCHEMA_VERSION, CI_BASELINE_KIND,
    COVERAGE_LIMITS, COVERAGE_REPORT_KIND,
};
pub use cpp191::{
    adapt_expr_type_to_shared, adapt_ir_body_to_shared, adapt_ir_expr_to_shared,
    adapt_ir_type_to_shared, adapt_typed_contract_expr, build_shared_contract_from_clauses,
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
pub use ir::{
    binary_expr_domain_and_outcomes, collect_unsupported_constructs,
    compute_function_ir_fingerprint, compute_report_ir_fingerprint, convert_rule_for_types,
    dump_clang_ast_json, execute_ir_function, expand_ast_json_locations,
    extract_builtin_calls_from_ast_json, extract_instantiated_destructors_from_ast_json,
    extract_scalar_ir_from_file, ir_implementation_identity, is_narrowing_conversion,
    is_noexcept_signature, lower_clang_ast_json, lower_clang_ast_json_to_cfg,
    lower_cpp_file_to_cfg, normalize_rel_path, parse_cpp_type_to_shared,
    validate_builtin_call_descriptor, validate_ir_function, validate_ir_report, validate_ir_type,
    validate_lifecycle_descriptor, AliasingCastRecord, AtomicOpRecord, CalleeContractSpec,
    CfgLowerOptions, CfgLoweredFunction, CoawaitSiteRecord, ContainerMutationRecord,
    CppTuTypeIndex, ExecOutcomeKind, ExecutionOutcome, ExpandedAstLocations, ExtractionStatus,
    HeapObject, IrCatchHandler, IrCleanupPolicy, IrDomain, IrExceptionLifetime, IrExpr,
    IrFunction, IrImplementationIdentity, IrPlace, IrProfile, IrReport, IrSourceLoc, IrSourceSpan,
    IrStmt, IrType, IrVariable, LambdaCaptureEntry, LambdaCaptureRecord, LifecycleOwnerRecord,
    LoopAnnotation, Machine, MachineValue, NativeBuiltinCallDescriptor, NativeLifecycleDescriptor,
    RefBindingRecord, ReferenceTrace, SwitchEnumRecord, TraceEvent, UninitLocalRecord,
    UnsupportedConstructDiagnostic, IR_SCHEMA_VERSION, IR_SEMANTICS,
};
pub use libclang::{
    merge_extracted_function, Constraint, ContextEntry, ExtractedBase, ExtractedDiagnostic, ExtractedField,
    ExtractedFunction, ExtractedRecord, FunctionParam, FunctionQualifiers, IncludedFile, LibClang,
    LibClangIdentity, MacroOwner, ProfileInventory, SourceLoc, TemplateArgInfo, TemplateParam,
    TuExtractionResult, COMPUTED_OR_UNEVALUATED_NOEXCEPT_EST, DEFAULT_LIBCLANG_CANDIDATES,
    UNCONDITIONAL_NOEXCEPT_EST,
};
pub use native_replay::{
    associated_role_queries, build_macro_owner_query_plan, check_embed_raw_tokens,
    check_volatile_macros, find_embed_candidates, invoke_clang_query, parse_clang_query_diagnostic,
    parse_clang_query_sections, parse_make_depfile, parse_raw_token_hashes, run_bounded_command,
    run_embed_raw_token_guard, validate_clang_query_commands, validate_replay_arguments,
    EmbedCandidate, EmbedGuardReceipt, EmbedGuardRecord, FileIdentity, FrozenVfsOverlay,
    MacroOwnerQueryGroup, MacroOwnerQueryPlan, MacroOwnerQueryTransaction, NativeQueryReceipt,
    PinnedFile, PinnedFileSet, QueryDiagPoint, QuerySections, VfsFileEntry, VfsOverlayReceipt,
    CLANG_QUERY_TRANSPORT_FLAGS, MAX_MACRO_OWNERS, MAX_QUERY_COMMANDS, MAX_QUERY_COMMAND_CHARS,
    MAX_QUERY_TRANSACTION_CHARS, NATIVE_AST_DEP_TARGET, VOLATILE_PREPROCESSING_MACROS,
};
pub use session::{
    validate_session_receipt, AnnotationSession, CaptureReceiptBinding, SessionCheckResult,
    SessionReceipt, SessionState, INITIAL_BACKLOG_FILENAME, SESSION_KIND,
    SESSION_RECEIPT_FILENAME, SESSION_SCHEMA_VERSION,
};
