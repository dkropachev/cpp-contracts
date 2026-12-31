//! Native Rust C++ sidecar parser, hygiene linter, non-destructive scaffolding,
//! parallel backlog scanner, and transitive `#include` closure engine (`#293`).

pub mod contract_expr;
pub mod error;
pub mod expressions;
pub mod hygiene;
pub mod includes;
pub mod infer;
pub mod parser;
pub mod scaffold;
pub mod scanner;
pub mod source;

pub use contract_expr::{
    parse_contract_expr, parse_modifies_clause, parse_target_contract, ClausePhase, ContractEnv,
    ContractExprDomain, ContractExprError, PureFunctionInfo, RecordInfo, RecordMethodInfo,
    SourcePos,
};
pub use error::SidecarError;
pub use expressions::{
    parse_contract_expression, BinaryOp, ContractPhase, ExprContext, ExprDomainMode, ExprLocation,
    ExprObligation, ExprType, OwnershipOp, PureModelSig, RecordMethodSig, RecordSchema, TypedExpr,
    TypedExprKind, UnaryOp, ValueCategory, DEFAULT_MAX_EXPR_DEPTH,
};
pub use hygiene::{
    lint_sidecar, lint_sidecars, lint_with_context, render_lint_human, render_lint_json, render_lint_markdown,
    render_lint_sarif, LintDiagnostic, LintOptions, LintReport, LintSeverity,
    CORE_BOILERPLATE_DENYLIST, STRICT_BOILERPLATE_DENYLIST,
};
pub use includes::{
    parse_include_directives, trace_transitive_includes, trace_transitive_includes_many,
    IncludeDelimiter, IncludeDirective, PinnedHeader, TransitiveIncludesResult,
    DEFAULT_INCLUDE_DIRS,
};
pub use infer::{
    infer_specs_for_sidecar, infer_specs_in_repo, synthesize_concrete_clause_for_target,
    validate_pure_virtual_liskov, InferOptions, InferReport, LiskovViolation,
};
pub use contracts_ir::ExecutionDomain;
pub use parser::{
    parse_cpp_stub, parse_progress_clause_text, parse_resource_bound_clause_text,
    parse_sidecar_str, parse_untrusted_clause_text, qualified_name_from_selector,
    summarize_spec_richness, verify_monotonic_preservation, verify_structural_preservation,
    AnTTDecl, BindQualifiers, BindRecord, ClauseKind, ContractClause, CppStub, OwnerLocation,
    ProfileScope, ProgressClauseSpec, SidecarFile, SidecarPreamble, SpecProvenance,
    SpecProvenanceSummary, SpecRichnessSummary, StubParam, TargetBlock, TargetSpecRichness,
    TypeAliasDecl, TypeBlock, TypePayload,
};
pub use scaffold::{
    scaffold_from_inventory_file, scaffold_from_inventory_value, type_alias_name, ScaffoldOptions,
    ScaffoldReport,
};
pub use scanner::{
    aggregate_backlog, discover_and_parse_parallel, discover_lint_inputs, discover_sidecars,
    is_excluded_relpath, parse_lint_inputs_from_discovered, scan_and_parse, scan_repository,
    subsystem_for_relpath, BacklogReport, FileBacklog, ParsedSidecarOutcome, PendingTarget,
    ScanOptions, SubsystemBacklog, DEFAULT_EXCLUDE_PREFIXES, DEFAULT_SOURCE_ROOTS,
};
pub use source::{
    canonical_record_identity, extract_parameter_names, strip_top_level_cv,
    CanonicalRecordIdentity, SourceFunctionTypeInfo, SourceTypeInfo, RECORD_DECL_KINDS,
    RESERVED_SPEC_SYMBOLS,
};
pub mod expectations;
