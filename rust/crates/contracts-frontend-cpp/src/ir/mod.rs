//! Native C++ scalar verification IR v1 (`cpp-contracts.scalar-cpp23.v1`):
//! - `schema`: strongly-typed IR v1 AST and fail-closed structural validator
//! - `lower`: Clang AST JSON (`-ast-dump=json`) body lowerer & call-graph closure propagation
//! - `execute`: bounded concrete reference `Machine` interpreter (C++23 / C++26)
//! - `native`: compiler-builtin (`BuiltinAttr`) and compiler-instantiated destructor capture
//! - `identity`: canonical IR implementation & per-function/per-report digests.

pub mod execute;
pub mod identity;
pub mod lower;
pub mod native;
pub mod schema;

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
