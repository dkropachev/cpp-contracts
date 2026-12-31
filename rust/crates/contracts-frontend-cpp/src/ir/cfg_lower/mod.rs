//! Real C++ function body lowering (`Clang AST JSON` -> `contracts_ir::CfgFunction`).
//!
//! Lowers Clang-parsed C++ function, method, constructor, destructor, and
//! coroutine definitions into validated, canonically fingerprinted
//! [`contracts_ir::CfgFunction`] graphs with exact integer widths/signedness,
//! overflow modes, SSA phi nodes, loop headers, exception/RAII unwind edges,
//! field/index/slice memory operations, `assert`, `std::atomic` ordering records,
//! lambda capture / `co_await` lifecycle records, modular callee contracts, and
//! strict fail-closed `CfgStmt::UnsupportedIrConstruct` diagnostics.

mod body;
mod ssa;
mod types;

use contracts_ir::{BlockId, CfgContract, CfgFunction, CfgStmt, OverflowMode, SharedExpr, SourceSpan};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

use crate::error::CppFrontendError;
use crate::ir::cfg_lower::body::{collect_cfg_functions, lower_collected_function};
use crate::ir::cfg_lower::types::TuTypeIndex;
use crate::ir::lower::{dump_clang_ast_json, expand_ast_json_locations};
use crate::native_replay::FrozenVfsOverlay;

pub use types::{
    binary_expr_domain_and_outcomes, convert_rule_for_types, is_narrowing_conversion,
    is_noexcept_signature, normalize_rel_path, parse_cpp_type_to_shared, TuTypeIndex as CppTuTypeIndex,
};

/// Modular callee contract specification attached to resolved `CfgStmt::Call` sites.
#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CalleeContractSpec {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub callee_id: Option<String>,
    #[serde(default)]
    pub contract: CfgContract,
    /// Optional explicit override for whether the callee is `noexcept`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub is_noexcept: Option<bool>,
}

/// Loop-level specification (`invariant` / `decreases`) attached to a lowered [`contracts_ir::LoopHeader`].
#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LoopAnnotation {
    /// Optional 1-based source line identifying the loop statement.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub line: Option<u32>,
    /// Optional 0-based loop ordinal within the function.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub loop_index: Option<usize>,
    #[serde(default)]
    pub invariants: Vec<SharedExpr>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decreases: Option<SharedExpr>,
}

/// Configuration options for VC-3 C++ CFG/SSA lowering.
#[derive(Debug, Clone)]
pub struct CfgLowerOptions {
    /// Repository root used to normalize Clang source paths into repository-relative POSIX paths.
    pub repo_root: Option<PathBuf>,
    /// Optional build profile identifier recorded in `CfgMetadata.profile`.
    pub profile: Option<String>,
    /// Optional 64-hex SHA-256 digest of the source file recorded in `CfgMetadata.source_sha256`.
    pub source_sha256: Option<String>,
    /// Signed integer overflow semantics (`OverflowMode::Undefined` by default; `Trap` for `-ftrapv`).
    pub signed_overflow_mode: OverflowMode,
    /// Emit explicit `CfgStmt::Assert` obligations for signed arithmetic `BinaryFits`,
    /// implicit narrowing `Fits`, and non-zero divisors (default: `true`).
    pub emit_overflow_checks: bool,
    /// Maximum stdout size allowed for `clang++ -Xclang -ast-dump=json` (default: 256 MiB).
    pub max_ast_json_bytes: usize,
    /// Modular callee contracts keyed by qualified name, mangled name, or unqualified symbol.
    pub callee_contracts: BTreeMap<String, CalleeContractSpec>,
    /// Function-level sidecar contracts keyed by qualified name, mangled name, or unqualified symbol.
    pub function_contracts: BTreeMap<String, CfgContract>,
    /// Loop-level invariants and ranking (`decreases`) expressions.
    pub loop_annotations: Vec<LoopAnnotation>,
}

impl Default for CfgLowerOptions {
    fn default() -> Self {
        Self {
            repo_root: None,
            profile: None,
            source_sha256: None,
            signed_overflow_mode: OverflowMode::Undefined,
            emit_overflow_checks: true,
            max_ast_json_bytes: 256 * 1024 * 1024,
            callee_contracts: BTreeMap::new(),
            function_contracts: BTreeMap::new(),
            loop_annotations: Vec::new(),
        }
    }
}

impl CfgLowerOptions {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_repo_root(mut self, root: impl Into<PathBuf>) -> Self {
        self.repo_root = Some(root.into());
        self
    }

    pub fn with_profile(mut self, profile: impl Into<String>) -> Self {
        self.profile = Some(profile.into());
        self
    }

    pub fn with_source_sha256(mut self, sha256: impl Into<String>) -> Self {
        self.source_sha256 = Some(sha256.into());
        self
    }

    pub fn with_signed_overflow_mode(mut self, mode: OverflowMode) -> Self {
        self.signed_overflow_mode = mode;
        self
    }

    pub fn with_emit_overflow_checks(mut self, emit: bool) -> Self {
        self.emit_overflow_checks = emit;
        self
    }

    pub fn with_max_ast_json_bytes(mut self, bytes: usize) -> Self {
        self.max_ast_json_bytes = bytes;
        self
    }

    pub fn with_callee_contract(
        mut self,
        symbol: impl Into<String>,
        spec: CalleeContractSpec,
    ) -> Self {
        self.callee_contracts.insert(symbol.into(), spec);
        self
    }

    pub fn with_function_contract(
        mut self,
        symbol: impl Into<String>,
        contract: CfgContract,
    ) -> Self {
        self.function_contracts.insert(symbol.into(), contract);
        self
    }

    pub fn with_loop_annotation(mut self, annotation: LoopAnnotation) -> Self {
        self.loop_annotations.push(annotation);
        self
    }

    pub(crate) fn lookup_function_contract(
        &self,
        qualified: &str,
        short: &str,
        mangled: &str,
    ) -> Option<&CfgContract> {
        self.function_contracts
            .get(qualified)
            .or_else(|| {
                if !mangled.is_empty() {
                    self.function_contracts.get(mangled)
                } else {
                    None
                }
            })
            .or_else(|| self.function_contracts.get(short))
    }
}

/// Exact fail-closed diagnostic for an emitted [`CfgStmt::UnsupportedIrConstruct`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnsupportedConstructDiagnostic {
    pub block: BlockId,
    pub stmt_index: usize,
    pub construct: String,
    pub reason: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Extracted `std::atomic` operation and memory-ordering metadata for VC-5/VC-8.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AtomicOpRecord {
    pub block: BlockId,
    pub stmt_index: usize,
    pub op: String,
    pub ordering: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub failure_ordering: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Single captured binding inside a C++ `LambdaExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LambdaCaptureEntry {
    pub name: String,
    pub mode: String,
    pub captured_type: String,
}

/// Recorded lambda capture site for automatic async-lifecycle escape checks (VC-5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LambdaCaptureRecord {
    pub block: BlockId,
    pub stmt_index: usize,
    pub captures_this: bool,
    pub captures_by_ref: bool,
    pub captures: Vec<LambdaCaptureEntry>,
    #[serde(default)]
    pub escapes_scope: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_call: Option<String>,
    #[serde(default)]
    pub has_ownership_guard: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Recorded uninitialized local variable declaration for definite-initialization VCs (VC-5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UninitLocalRecord {
    pub var_name: String,
    pub ssa_name: String,
    pub block: BlockId,
    pub stmt_index: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Recorded enum switch site for exhaustive fail-closed enum handling VCs (VC-5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SwitchEnumRecord {
    pub block: BlockId,
    pub enum_name: String,
    pub all_values: Vec<i128>,
    pub handled_values: Vec<i128>,
    pub has_default: bool,
    pub default_is_fail_closed: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Recorded local reference/iterator bound to a container element for invalidation VCs (VC-5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RefBindingRecord {
    pub ref_var: String,
    pub container: String,
    pub block: BlockId,
    pub stmt_index: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Recorded potentially-reallocating container mutation for invalidation VCs (VC-5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContainerMutationRecord {
    pub container: String,
    pub method: String,
    pub block: BlockId,
    pub stmt_index: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Recorded pointer type-punning cast for strict-aliasing VCs (VC-5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AliasingCastRecord {
    pub src_type: String,
    pub dst_type: String,
    pub block: BlockId,
    pub stmt_index: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Recorded `co_await` suspension point for automatic async-lifecycle checks (VC-5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoawaitSiteRecord {
    pub block: BlockId,
    pub stmt_index: usize,
    pub awaited_type: String,
    #[serde(default)]
    pub active_ref_captures: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Complete lowered output for a single C++ function/method/coroutine definition.
#[derive(Debug, Clone, PartialEq)]
pub struct CfgLoweredFunction {
    /// Validated, canonically sealed [`CfgFunction`] ready for VC-4.
    pub cfg: CfgFunction,
    /// Exact diagnostics for every fail-closed `UnsupportedIrConstruct` emitted.
    pub unsupported: Vec<UnsupportedConstructDiagnostic>,
    /// Extracted `std::atomic` operations with memory orderings.
    pub atomic_ops: Vec<AtomicOpRecord>,
    /// Extracted lambda capture sites (including `[&]` and `this` captures).
    pub lambda_captures: Vec<LambdaCaptureRecord>,
    /// Extracted `co_await` suspension points.
    pub coawait_sites: Vec<CoawaitSiteRecord>,
}

impl CfgLoweredFunction {
    /// Returns `true` if any fail-closed `UnsupportedIrConstruct` was emitted.
    pub fn has_unsupported_constructs(&self) -> bool {
        self.cfg.has_unsupported_constructs()
    }
}

/// Inspect any [`CfgFunction`] and collect exact diagnostics for all
/// [`CfgStmt::UnsupportedIrConstruct`] nodes present across all basic blocks.
pub fn collect_unsupported_constructs(cfg: &CfgFunction) -> Vec<UnsupportedConstructDiagnostic> {
    let mut out = Vec::new();
    for bb in &cfg.blocks {
        for (stmt_index, stmt) in bb.statements.iter().enumerate() {
            if let CfgStmt::UnsupportedIrConstruct {
                construct,
                reason,
                span,
            } = stmt
            {
                out.push(UnsupportedConstructDiagnostic {
                    block: bb.id,
                    stmt_index,
                    construct: construct.clone(),
                    reason: reason.clone(),
                    span: span.clone(),
                });
            }
        }
    }
    out
}

/// Lower all non-implicit defined C++ functions, methods, constructors, destructors,
/// and coroutines belonging to `source_file` in a Clang `-ast-dump=json`
/// `TranslationUnitDecl` into validated, sealed [`CfgFunction`]s.
pub fn lower_clang_ast_json_to_cfg(
    ast: &Value,
    source_file: &str,
    options: &CfgLowerOptions,
) -> Result<Vec<CfgLoweredFunction>, CppFrontendError> {
    if ast.get("kind").and_then(Value::as_str) != Some("TranslationUnitDecl") {
        return Err(CppFrontendError::Ir(
            "lower_clang_ast_json_to_cfg expects a TranslationUnitDecl JSON root".to_string(),
        ));
    }

    let locations = expand_ast_json_locations(ast, source_file);
    let type_index = TuTypeIndex::from_ast(ast);
    let collected = collect_cfg_functions(ast, source_file, &locations)?;

    let mut lowered_by_id: BTreeMap<String, CfgLoweredFunction> = BTreeMap::new();
    for cf in &collected {
        let res = lower_collected_function(cf, source_file, &locations, &type_index, options)?;
        lowered_by_id.insert(res.cfg.id.clone(), res);
    }

    Ok(lowered_by_id.into_values().collect())
}

/// End-to-end driver: invoke real `clang++ -fsyntax-only -Xclang -ast-dump=json`
/// on `source_file` and lower all defined functions into validated, sealed [`CfgFunction`]s.
#[allow(clippy::too_many_arguments)]
pub fn lower_cpp_file_to_cfg(
    clang_driver: &Path,
    working_dir: &Path,
    source_file: &Path,
    arguments: &[String],
    overlay: Option<&FrozenVfsOverlay<'_>>,
    options: &CfgLowerOptions,
    timeout: Duration,
) -> Result<Vec<CfgLoweredFunction>, CppFrontendError> {
    let ast = dump_clang_ast_json(
        clang_driver,
        working_dir,
        source_file,
        arguments,
        overlay,
        timeout,
        options.max_ast_json_bytes,
    )?;
    let source_str = source_file.to_string_lossy();
    lower_clang_ast_json_to_cfg(&ast, &source_str, options)
}

/// A declaration dump spells plain char identically under -fsigned-char
/// and -funsigned-char. It also omits the widths of long and wchar_t.
/// Check both written and desugared types, including casts and field reads.
fn abi_dependent_type(ty: &str) -> bool {
    for part in
        ty.split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && !c.is_ascii_whitespace())
    {
        let mut previous = "";
        for word in part.split_ascii_whitespace() {
            match word {
                "char" if !matches!(previous, "signed" | "unsigned") => return true,
                "long" | "wchar_t" | "size_t" | "ssize_t" | "ptrdiff_t" | "intptr_t"
                | "uintptr_t" => return true,
                _ => previous = word,
            }
        }
    }
    false
}

/// A streamed declaration lacks the translation unit's global initializers,
/// record layouts and callee summaries. Keep those dependencies explicit.
/// Treating them as free inputs can produce impossible counterexamples.
pub(crate) fn check_definition_context(node: &Value) -> Result<(), CppFrontendError> {
    use std::collections::BTreeSet;

    let mut locals = BTreeSet::new();
    let mut references = BTreeSet::new();
    let mut pending = vec![node];
    while let Some(n) = pending.pop() {
        match n["kind"].as_str().unwrap_or_default() {
            "ParmVarDecl" | "VarDecl"
                if ["qualType", "desugaredQualType"].iter().any(|key| {
                    n["type"][*key].as_str().is_some_and(|ty| ty.contains('&'))
                }) =>
            {
                return Err(CppFrontendError::Ir("unsupported reference alias".into()));
            }
            "UnaryOperator" if n["opcode"] == "&" => {
                return Err(CppFrontendError::Ir("unsupported address alias".into()));
            }
            "ParmVarDecl" | "VarDecl" if n.get("storageClass").is_none() => {
                if let Some(id) = n["id"].as_str() {
                    locals.insert(id);
                }
            }
            "DeclRefExpr" => {
                let id = n["referencedDecl"]["id"].as_str().ok_or_else(|| {
                    CppFrontendError::Ir("unresolved declaration reference".into())
                })?;
                references.insert(id);
            }
            kind @ ("StringLiteral"
            | "UnaryExprOrTypeTraitExpr"
            | "CXXConstructExpr"
            | "CallExpr"
            | "CXXOperatorCallExpr"
            | "CXXMemberCallExpr") => {
                return Err(CppFrontendError::Ir(format!(
                    "missing translation unit context for {kind}"
                )));
            }
            _ => {}
        }
        for key in ["qualType", "desugaredQualType"] {
            if let Some(ty) = n["type"][key].as_str().filter(|t| abi_dependent_type(t)) {
                return Err(CppFrontendError::Ir(format!(
                    "missing translation unit context for ABI-dependent type `{ty}`"
                )));
            }
        }
        if let Some(children) = n["inner"].as_array() {
            pending.extend(children);
        }
    }
    if !references.is_subset(&locals) {
        return Err(CppFrontendError::Ir(
            "missing translation unit context for external declaration".into(),
        ));
    }
    Ok(())
}

/// The streaming matcher checked the definition context and declaration identity.
/// Clang may elide its file name relative to the preceding streamed declaration.
pub(crate) fn lower_definition(
    node: &Value,
    file: &str,
    qualified: &str,
    options: &CfgLowerOptions,
) -> Result<CfgFunction, CppFrontendError> {
    let locations = expand_ast_json_locations(node, file);
    let mut definitions = collect_cfg_functions(node, "", &locations)?;
    let [definition] = definitions.as_mut_slice() else {
        return Err(CppFrontendError::Ir(
            "expected one matched function definition".into(),
        ));
    };
    definition.qualified_name = qualified.to_owned();
    if definition.kind != "FunctionDecl" {
        definition.owner_record = Some(
            qualified
                .rsplit_once("::")
                .ok_or_else(|| CppFrontendError::Ir("missing receiver context".into()))?
                .0
                .to_owned(),
        );
    }
    let types = TuTypeIndex::from_ast(node);
    Ok(lower_collected_function(definition, file, &locations, &types, options)?.cfg)
}

#[test]
fn streamed_types_distinguish_plain_char_and_size_aliases() {
    for ty in [
        "int (unsigned, char)",
        "unsigned long int",
        "const wchar_t &",
        "std::span<char>",
        "std::size_t () const",
        "ptrdiff_t",
        "std::uintptr_t",
    ] {
        assert!(abi_dependent_type(ty), "{ty}");
    }
    for ty in [
        "signed char",
        "unsigned char",
        "int (int)",
        "bool () const noexcept",
        "long_name",
    ] {
        assert!(!abi_dependent_type(ty), "{ty}");
    }
}
