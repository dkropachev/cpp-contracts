//! Native Rust C++ sidecar parser, hygiene linter, non-destructive scaffolding,
//! parallel backlog scanner, and transitive `#include` closure engine (`#293`).

pub mod error;
pub mod hygiene;
pub mod includes;
pub mod parser;
pub mod scaffold;
pub mod scanner;

pub use error::SidecarError;
pub use hygiene::{
    lint_sidecar, lint_sidecars, render_lint_human, render_lint_json, render_lint_markdown,
    render_lint_sarif, LintDiagnostic, LintOptions, LintReport, LintSeverity,
    CORE_BOILERPLATE_DENYLIST, STRICT_BOILERPLATE_DENYLIST,
};
pub use includes::{
    parse_include_directives, trace_transitive_includes, trace_transitive_includes_many,
    IncludeDelimiter, IncludeDirective, PinnedHeader, TransitiveIncludesResult,
    DEFAULT_INCLUDE_DIRS,
};
pub use parser::{
    parse_cpp_stub, parse_sidecar_str, qualified_name_from_selector,
    verify_monotonic_preservation, verify_structural_preservation, AnTTDecl, BindQualifiers,
    BindRecord, ClauseKind, ContractClause, CppStub, OwnerLocation, ProfileScope, SidecarFile,
    SidecarPreamble, StubParam, TargetBlock, TypeAliasDecl, TypeBlock, TypePayload,
};
pub use scaffold::{
    scaffold_from_inventory_file, scaffold_from_inventory_value, type_alias_name, ScaffoldOptions,
    ScaffoldReport,
};
pub use scanner::{
    aggregate_backlog, discover_and_parse_parallel, discover_sidecars, is_excluded_relpath,
    scan_and_parse, scan_repository, subsystem_for_relpath, BacklogReport, FileBacklog,
    ParsedSidecarOutcome, PendingTarget, ScanOptions, SubsystemBacklog, DEFAULT_EXCLUDE_PREFIXES,
    DEFAULT_SOURCE_ROOTS,
};
