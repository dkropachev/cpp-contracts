//! Native C++ verification IR modules:
//! - `schema`: strongly-typed scalar IR v1 AST and fail-closed structural validator
//! - `lower`: Clang AST JSON (`-ast-dump=json`) scalar body lowerer & call-graph closure propagation
//! - `cfg_lower`: Clang AST JSON -> `contracts_ir::CfgFunction` full C++ CFG/SSA lowerer (VC-3)
//! - `execute`: bounded concrete reference `Machine` interpreter (C++23 / C++26)
//! - `native`: compiler-builtin (`BuiltinAttr`) and compiler-instantiated destructor capture
//! - `identity`: canonical IR implementation & per-function/per-report digests.

pub mod cfg_lower;
pub mod execute;
pub mod identity;
pub mod lower;
pub mod native;
pub mod schema;

pub use cfg_lower::{
    binary_expr_domain_and_outcomes, collect_unsupported_constructs, convert_rule_for_types,
    is_narrowing_conversion, is_noexcept_signature, lower_clang_ast_json_to_cfg,
    lower_cpp_file_to_cfg, normalize_rel_path, parse_cpp_type_to_shared, AliasingCastRecord,
    AtomicOpRecord, CalleeContractSpec, CfgLowerOptions, CfgLoweredFunction, CoawaitSiteRecord,
    ContainerMutationRecord, CppTuTypeIndex, LambdaCaptureEntry, LambdaCaptureRecord,
    LoopAnnotation, RefBindingRecord, SwitchEnumRecord, UninitLocalRecord,
    UnsupportedConstructDiagnostic,
};

pub use execute::{
    execute_ir_function, ExecOutcomeKind, ExecutionOutcome, HeapObject, Machine, MachineValue,
    ReferenceTrace, TraceEvent,
};
pub use identity::{
    compute_function_ir_fingerprint, compute_report_ir_fingerprint, ir_implementation_identity,
    IrImplementationIdentity,
};
pub use lower::{
    dump_clang_ast_json, expand_ast_json_locations, extract_scalar_ir_from_file,
    lower_clang_ast_json, ExpandedAstLocations,
};
pub use native::{
    extract_builtin_calls_from_ast_json, extract_instantiated_destructors_from_ast_json,
    validate_builtin_call_descriptor, validate_lifecycle_descriptor, LifecycleOwnerRecord,
    NativeBuiltinCallDescriptor, NativeLifecycleDescriptor,
};
pub use schema::{
    validate_ir_function, validate_ir_report, validate_ir_type, ExtractionStatus, IrCatchHandler,
    IrCleanupPolicy, IrDomain, IrExceptionLifetime, IrExpr, IrFunction, IrPlace, IrProfile,
    IrReport, IrSourceLoc, IrSourceSpan, IrStmt, IrType, IrVariable, IR_SCHEMA_VERSION,
    IR_SEMANTICS,
};
