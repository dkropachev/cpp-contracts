//! Clang AST JSON C++ function body -> `contracts_ir::CfgFunction` lowerer.
//!
//! Lowers real C++ statements, expressions, types, control flow, loops, SSA
//! phis, exception/RAII unwind paths, field/index/slice memory ops, `assert`,
//! `std::atomic` orderings, lambda captures, `co_await` sites, and modular
//! callee contracts, failing closed via `CfgStmt::UnsupportedIrConstruct` on
//! any unsupported construct.

use contracts_ir::{
    BlockId, CfgFunction, CfgMetadata, CfgStmt, CfgTerminator,
    OverflowMode, SharedExpr, SharedLanguage, SharedParameter, SharedType, SourceSpan,
    SwitchCase, UnwindEdge, CFG_IR_SCHEMA_VERSION, CFG_IR_SEMANTICS,
};
use contracts_schema::canonical_json_sha256;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::CppFrontendError;
use crate::ir::cfg_lower::ssa::{CfgBuilder, SsaState};
use crate::ir::cfg_lower::types::{
    binary_expr_domain_and_outcomes, convert_rule_for_types, extract_const_int_from_expr,
    is_floating_type, is_narrowing_conversion, is_noexcept_signature, node_desugared_type,
    node_written_type, normalize_rel_path, parse_cpp_type_to_shared, parse_fixed_array_len,
    parse_return_type_from_signature, strip_type_qualifiers_and_elaboration, to_shared_span,
    TuTypeIndex,
};
use crate::ir::cfg_lower::{
    AliasingCastRecord, AtomicOpRecord, CalleeContractSpec, CfgLowerOptions, CfgLoweredFunction,
    CoawaitSiteRecord, ContainerMutationRecord, LambdaCaptureEntry, LambdaCaptureRecord,
    LoopAnnotation, RefBindingRecord, SwitchEnumRecord, UninitLocalRecord,
    UnsupportedConstructDiagnostic,
};
use crate::ir::lower::ExpandedAstLocations;
use crate::ir::schema::IrSourceSpan;

#[derive(Debug, Clone)]
struct RaiiLocal {
    var_name: String,
    dtor_symbol: String,
    dtor_noexcept: bool,
    scope_depth: usize,
    span: Option<SourceSpan>,
}

struct LoopTarget {
    break_target: BlockId,
    break_incoming: Vec<(BlockId, SsaState)>,
    continue_target: Option<BlockId>,
    continue_incoming: Vec<(BlockId, SsaState)>,
    scope_depth: usize,
}

struct TryScope {
    raii_depth: usize,
    dispatch_bb: BlockId,
    unwind_incoming: Vec<(BlockId, SsaState)>,
}

enum LValuePlace {
    Var {
        name: String,
        ty: SharedType,
    },
    Field {
        base: Box<SharedExpr>,
        field: String,
        ty: SharedType,
    },
    Index {
        base: Box<SharedExpr>,
        index: Box<SharedExpr>,
        ty: SharedType,
    },
    Deref {
        pointer: Box<SharedExpr>,
        ty: SharedType,
    },
    Unsupported,
}

enum SwitchItem<'a> {
    Case { value: i128 },
    CaseRange { lo: i128, hi: i128 },
    CaseUnsupported { reason: String, span: Option<SourceSpan> },
    Default,
    Stmt(&'a Value),
}

pub(super) struct CollectedCfgFn<'a> {
    pub json_id: String,
    pub canonical_id: String,
    pub qualified_name: String,
    pub short_name: String,
    pub mangled_name: String,
    pub written_sig: String,
    pub desugared_sig: String,
    pub kind: String,
    pub owner_record: Option<String>,
    pub is_static_method: bool,
    pub is_const_method: bool,
    pub is_extern_c: bool,
    pub function_kind: String,
    pub is_uninstantiated_template: bool,
    pub node: &'a Value,
}

pub(super) fn lower_collected_function(
    cf: &CollectedCfgFn<'_>,
    source_file: &str,
    locations: &ExpandedAstLocations,
    type_index: &TuTypeIndex,
    options: &CfgLowerOptions,
) -> Result<CfgLoweredFunction, CppFrontendError> {
    let fallback_rel = normalize_rel_path(source_file, options.repo_root.as_deref(), "source.cpp");
    let fn_ir_span = locations
        .spans
        .get(&cf.json_id)
        .cloned()
        .unwrap_or_else(|| IrSourceSpan::point(source_file, 1, 1, 0));
    let fn_span = to_shared_span(&fn_ir_span, options.repo_root.as_deref(), &fallback_rel);

    let inner = cf
        .node
        .get("inner")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    let is_ctor = cf.kind == "CXXConstructorDecl";
    let is_dtor = cf.kind == "CXXDestructorDecl";
    let is_noexcept =
        is_noexcept_signature(&cf.desugared_sig) || (is_dtor && !cf.desugared_sig.contains("noexcept(false)"));

    let return_type = if is_ctor || is_dtor {
        SharedType::Void {
            source_type: Some("void".to_string()),
        }
    } else {
        parse_return_type_from_signature(&cf.written_sig, &cf.desugared_sig, type_index)
    };

    let mut params = Vec::new();
    let mut builder = CfgBuilder::new();
    let mut var_names_by_id: BTreeMap<String, String> = BTreeMap::new();
    let mut used_var_names: BTreeSet<String> = BTreeSet::new();

    // Implicit `this` parameter for non-static C++ member functions / ctors / dtors.
    let this_ty = if cf.kind != "FunctionDecl" && !cf.is_static_method {
        if let Some(ref owner) = cf.owner_record {
            let rec_ty = SharedType::Record {
                id: format!("rec:{owner}"),
                name: owner.clone(),
                source_type: Some(owner.clone()),
            };
            let ptr_source = if cf.is_const_method {
                format!("const {owner} *")
            } else {
                format!("{owner} *")
            };
            let ptr_ty = SharedType::Pointer {
                pointee: Some(Box::new(rec_ty)),
                is_const: cf.is_const_method,
                source_type: Some(ptr_source.clone()),
            };
            params.push(SharedParameter {
                name: "this".to_string(),
                ty: ptr_ty.clone(),
                source_type: ptr_source,
            });
            builder.bind_var(
                "this",
                SharedExpr::Parameter {
                    name: "this".to_string(),
                    ty: ptr_ty.clone(),
                },
                ptr_ty.clone(),
            );
            used_var_names.insert("this".to_string());
            Some(ptr_ty)
        } else {
            None
        }
    } else {
        None
    };

    // Lower explicit parameters.
    let mut param_idx = 0usize;
    let mut known_array_lens: BTreeMap<String, u64> = BTreeMap::new();
    let mut record_fields_map: BTreeMap<String, String> = BTreeMap::new();
    if let Some(ref owner) = cf.owner_record {
        if let Some(rmeta) = type_index.lookup_record(owner) {
            record_fields_map = rmeta.fields.clone();
            for (fname, fty_str) in &rmeta.fields {
                if let Some(n) = parse_fixed_array_len(fty_str, fty_str) {
                    known_array_lens.insert(format!("self.{fname}"), n);
                }
            }
        }
    }
    for child in inner {
        if child.get("kind").and_then(Value::as_str) != Some("ParmVarDecl") {
            continue;
        }
        let raw_name = child.get("name").and_then(Value::as_str).unwrap_or("").trim();
        let mut pname = if raw_name.is_empty() {
            format!("__param_{param_idx}")
        } else {
            raw_name.to_string()
        };
        if !used_var_names.insert(pname.clone()) {
            pname = format!("{pname}__{param_idx}");
            used_var_names.insert(pname.clone());
        }
        let written = node_written_type(child);
        let desug = node_desugared_type(child);
        if let Some(n) = parse_fixed_array_len(written, desug) {
            known_array_lens.insert(pname.clone(), n);
        }
        let ty = parse_cpp_type_to_shared(written, desug, type_index);
        let source_type = if !written.is_empty() {
            written.to_string()
        } else if !desug.is_empty() {
            desug.to_string()
        } else {
            "unknown".to_string()
        };
        if let Some(pid) = child.get("id").and_then(Value::as_str) {
            var_names_by_id.insert(pid.to_string(), pname.clone());
        }
        builder.bind_var(
            pname.clone(),
            SharedExpr::Parameter {
                name: pname.clone(),
                ty: ty.clone(),
            },
            ty.clone(),
        );
        params.push(SharedParameter {
            name: pname,
            ty,
            source_type,
        });
        param_idx += 1;
    }

    // Resolve optional function-level contract attached by caller.
    let contract = options
        .lookup_function_contract(&cf.qualified_name, &cf.short_name, &cf.mangled_name)
        .cloned()
        .unwrap_or_default();

    let mut lowerer = CfgFnLowerer {
        fallback_rel,
        locations,
        type_index,
        options,
        builder,
        return_type: return_type.clone(),
        this_ty,
        var_names_by_id,
        used_var_names,
        scope_depth: 0,
        raii_locals: Vec::new(),
        loop_stack: Vec::new(),
        try_stack: Vec::new(),
        fn_unwind_blocks: Vec::new(),
        fn_ensures_on_throw: contract.ensures_on_throw.clone(),
        loop_counter: 0,
        is_coroutine: false,
        unsupported: Vec::new(),
        atomic_ops: Vec::new(),
        lambda_captures: Vec::new(),
        coawait_sites: Vec::new(),
        uninit_locals: Vec::new(),
        known_array_lens,
        enum_switches: Vec::new(),
        ref_bindings: Vec::new(),
        container_mutations: Vec::new(),
        aliasing_casts: Vec::new(),
        raii_var_names: BTreeSet::new(),
        lambda_ssa_to_idx: BTreeMap::new(),
        lambda_var_to_idx: BTreeMap::new(),
    };

    // Lower `CXXCtorInitializer` member initializers before constructor body.
    if is_ctor {
        if let Some(this_ptr_ty) = lowerer.this_ty.clone() {
            let this_expr = SharedExpr::Parameter {
                name: "this".to_string(),
                ty: this_ptr_ty,
            };
            for child in inner {
                if child.get("kind").and_then(Value::as_str) == Some("CXXCtorInitializer") {
                    if let Some(field_name) = child
                        .get("anyInit")
                        .and_then(|a| a.get("name"))
                        .and_then(Value::as_str)
                    {
                        if let Some(init_expr_node) = child
                            .get("inner")
                            .and_then(Value::as_array)
                            .and_then(|a| a.first())
                        {
                            let val = lowerer.lower_expr(init_expr_node);
                            let sp = lowerer.span_of(init_expr_node);
                            lowerer.builder.push_stmt(CfgStmt::FieldStore {
                                base: Box::new(this_expr.clone()),
                                field: field_name.to_string(),
                                value: Box::new(val),
                                span: Some(sp),
                            });
                        }
                    }
                }
            }
        }
    }

    // If this is an uninstantiated template definition with no concrete specialization,
    // fail closed immediately with an explicit `dependent_template_ast` marker.
    if cf.is_uninstantiated_template {
        lowerer.emit_unsupported(
            "dependent_template_ast",
            format!(
                "uninstantiated function template `{}` requires concrete specialization",
                cf.qualified_name
            ),
            Some(fn_span.clone()),
        );
    }

    // Locate body (`CompoundStmt`, `CoroutineBodyStmt`, or function-try `CXXTryStmt`).
    let body_node = inner.iter().find(|c| {
        matches!(
            c.get("kind").and_then(Value::as_str),
            Some("CompoundStmt" | "CoroutineBodyStmt" | "CXXTryStmt")
        )
    });

    if let Some(body) = body_node {
        lowerer.lower_stmt(body);
    } else {
        lowerer.emit_unsupported(
            "missing_function_body",
            "function declaration has no concrete AST definition body",
            Some(fn_span.clone()),
        );
    }

    let is_void = matches!(return_type, SharedType::Void { .. } | SharedType::Unit { .. });
    let blocks = lowerer.builder.finish(is_void, Some(fn_span.clone()));

    let mut attributes = BTreeMap::new();
    attributes.insert("cpp.noexcept".to_string(), is_noexcept.to_string());
    if cf.is_extern_c {
        attributes.insert("cpp.extern_c".to_string(), "true".to_string());
    }
    attributes.insert("cpp.function_kind".to_string(), cf.function_kind.clone());
    if !record_fields_map.is_empty() {
        attributes.insert(
            "cpp.record_fields".to_string(),
            serde_json::to_string(&record_fields_map)?,
        );
    }
    if !cf.mangled_name.is_empty() {
        attributes.insert("cpp.mangled_name".to_string(), cf.mangled_name.clone());
    }
    if lowerer.is_coroutine {
        attributes.insert("cpp.is_coroutine".to_string(), "true".to_string());
    }
    if !lowerer.atomic_ops.is_empty() {
        attributes.insert(
            "cpp.atomic_ops".to_string(),
            serde_json::to_string(&lowerer.atomic_ops)?,
        );
    }
    if !lowerer.lambda_captures.is_empty() {
        attributes.insert(
            "cpp.lambda_captures".to_string(),
            serde_json::to_string(&lowerer.lambda_captures)?,
        );
    }
    if !lowerer.coawait_sites.is_empty() {
        attributes.insert(
            "cpp.coawait_sites".to_string(),
            serde_json::to_string(&lowerer.coawait_sites)?,
        );
    }
    if !lowerer.uninit_locals.is_empty() {
        attributes.insert(
            "cpp.uninit_locals".to_string(),
            serde_json::to_string(&lowerer.uninit_locals)?,
        );
    }
    if !lowerer.known_array_lens.is_empty() {
        attributes.insert(
            "cpp.known_array_lens".to_string(),
            serde_json::to_string(&lowerer.known_array_lens)?,
        );
    }
    if !lowerer.enum_switches.is_empty() {
        attributes.insert(
            "cpp.enum_switches".to_string(),
            serde_json::to_string(&lowerer.enum_switches)?,
        );
    }
    if !lowerer.ref_bindings.is_empty() {
        attributes.insert(
            "cpp.ref_bindings".to_string(),
            serde_json::to_string(&lowerer.ref_bindings)?,
        );
    }
    if !lowerer.container_mutations.is_empty() {
        attributes.insert(
            "cpp.container_mutations".to_string(),
            serde_json::to_string(&lowerer.container_mutations)?,
        );
    }
    if !lowerer.aliasing_casts.is_empty() {
        attributes.insert(
            "cpp.aliasing_casts".to_string(),
            serde_json::to_string(&lowerer.aliasing_casts)?,
        );
    }
    if !lowerer.raii_var_names.is_empty() {
        let names: Vec<&String> = lowerer.raii_var_names.iter().collect();
        attributes.insert("cpp.raii_locals".to_string(), serde_json::to_string(&names)?);
    }

    let metadata = CfgMetadata {
        provenance: Some("clang-ast-json".to_string()),
        source_sha256: options.source_sha256.clone(),
        profile: options.profile.clone(),
        execution_domains: Vec::new(),
        object_domains: BTreeMap::new(),
        attributes,
    };

    let cfg = CfgFunction {
        schema_version: CFG_IR_SCHEMA_VERSION,
        semantics: CFG_IR_SEMANTICS.to_string(),
        language: SharedLanguage::Cpp,
        id: cf.canonical_id.clone(),
        symbol: cf.qualified_name.clone(),
        source: fn_span,
        params,
        return_type,
        entry_block: BlockId(0),
        blocks,
        contract,
        metadata,
        fingerprint: None,
    }
    .seal()?;

    Ok(CfgLoweredFunction {
        cfg,
        unsupported: lowerer.unsupported,
        atomic_ops: lowerer.atomic_ops,
        lambda_captures: lowerer.lambda_captures,
        coawait_sites: lowerer.coawait_sites,
    })
}

struct CfgFnLowerer<'a> {
    fallback_rel: String,
    locations: &'a ExpandedAstLocations,
    type_index: &'a TuTypeIndex,
    options: &'a CfgLowerOptions,
    builder: CfgBuilder,
    return_type: SharedType,
    this_ty: Option<SharedType>,
    var_names_by_id: BTreeMap<String, String>,
    used_var_names: BTreeSet<String>,
    scope_depth: usize,
    raii_locals: Vec<RaiiLocal>,
    loop_stack: Vec<LoopTarget>,
    try_stack: Vec<TryScope>,
    fn_unwind_blocks: Vec<BlockId>,
    fn_ensures_on_throw: Vec<SharedExpr>,
    loop_counter: usize,
    is_coroutine: bool,
    unsupported: Vec<UnsupportedConstructDiagnostic>,
    atomic_ops: Vec<AtomicOpRecord>,
    lambda_captures: Vec<LambdaCaptureRecord>,
    coawait_sites: Vec<CoawaitSiteRecord>,
    uninit_locals: Vec<UninitLocalRecord>,
    known_array_lens: BTreeMap<String, u64>,
    enum_switches: Vec<SwitchEnumRecord>,
    ref_bindings: Vec<RefBindingRecord>,
    container_mutations: Vec<ContainerMutationRecord>,
    aliasing_casts: Vec<AliasingCastRecord>,
    raii_var_names: BTreeSet<String>,
    lambda_ssa_to_idx: BTreeMap<String, usize>,
    lambda_var_to_idx: BTreeMap<String, usize>,
}

impl<'a> CfgFnLowerer<'a> {
    fn span_of(&self, node: &Value) -> SourceSpan {
        if let Some(jid) = node.get("id").and_then(Value::as_str) {
            if let Some(ir_sp) = self.locations.spans.get(jid) {
                return to_shared_span(
                    ir_sp,
                    self.options.repo_root.as_deref(),
                    &self.fallback_rel,
                );
            }
        }
        to_shared_span(
            &IrSourceSpan::point(&self.fallback_rel, 1, 1, 0),
            self.options.repo_root.as_deref(),
            &self.fallback_rel,
        )
    }

    fn node_type(&self, node: &Value) -> SharedType {
        parse_cpp_type_to_shared(
            node_written_type(node),
            node_desugared_type(node),
            self.type_index,
        )
    }

    fn emit_unsupported(&mut self, construct: &str, reason: impl Into<String>, span: Option<SourceSpan>) {
        let reason_str = reason.into();
        let block = self.builder.current;
        let stmt_index = self.builder.push_stmt(CfgStmt::UnsupportedIrConstruct {
            construct: construct.to_string(),
            reason: reason_str.clone(),
            span: span.clone(),
        });
        self.unsupported.push(UnsupportedConstructDiagnostic {
            block,
            stmt_index,
            construct: construct.to_string(),
            reason: reason_str,
            span,
        });
    }

    fn fresh_unsupported_placeholder(&mut self, ty: SharedType) -> SharedExpr {
        let safe_ty = match ty {
            SharedType::MathematicalInteger => SharedType::integer(64, true, Some("int64_t".into())),
            other => other,
        };
        let ssa = self.builder.fresh_ssa("__unsupported", safe_ty.clone());
        self.builder.push_stmt(CfgStmt::Assign {
            target: ssa.clone(),
            value: Box::new(SharedExpr::Call {
                target_id: "cpp::unsupported_value".to_string(),
                args: Vec::new(),
                ty: safe_ty.clone(),
                may_throw: false,
            }),
            span: None,
        });
        SharedExpr::Parameter {
            name: ssa.ssa_name(),
            ty: safe_ty,
        }
    }

    fn register_local_var(&mut self, decl: &Value) -> (String, SharedType) {
        let jid = decl.get("id").and_then(Value::as_str).unwrap_or("");
        if let Some(existing) = self.var_names_by_id.get(jid) {
            let ty = self.node_type(decl);
            return (existing.clone(), ty);
        }
        let raw_name = decl.get("name").and_then(Value::as_str).unwrap_or("").trim();
        let base = if raw_name.is_empty() {
            "__local".to_string()
        } else {
            raw_name.to_string()
        };
        let mut final_name = base.clone();
        if !self.used_var_names.insert(final_name.clone()) {
            let mut idx = 1usize;
            loop {
                let cand = format!("{base}__s{idx}");
                if self.used_var_names.insert(cand.clone()) {
                    final_name = cand;
                    break;
                }
                idx += 1;
            }
        }
        if !jid.is_empty() {
            self.var_names_by_id.insert(jid.to_string(), final_name.clone());
        }
        let ty = self.node_type(decl);
        (final_name, ty)
    }

    fn resolve_decl_ref_name(&self, decl_ref: &Value) -> Option<String> {
        let rd = decl_ref.get("referencedDecl")?;
        if let Some(id) = rd.get("id").and_then(Value::as_str) {
            if let Some(name) = self.var_names_by_id.get(id) {
                return Some(name.clone());
            }
        }
        rd.get("name")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(ToString::to_string)
    }

    fn ensure_bool(&mut self, expr: SharedExpr) -> SharedExpr {
        if matches!(expr.ty(), SharedType::Bool { .. }) {
            return expr;
        }
        SharedExpr::Convert {
            rule: "nonzero".to_string(),
            operand: Box::new(expr),
            ty: SharedType::bool_type(),
        }
    }

    fn convert_expr(
        &mut self,
        expr: SharedExpr,
        target_ty: &SharedType,
        is_explicit: bool,
        span: Option<SourceSpan>,
    ) -> SharedExpr {
        if expr.ty() == target_ty || matches!(target_ty, SharedType::Void { .. }) {
            return expr;
        }
        let from_ty = expr.ty().clone();
        let is_int_or_bool_src =
            matches!(from_ty, SharedType::Integer { .. } | SharedType::Bool { .. });
        let is_int_or_bool_dst =
            matches!(target_ty, SharedType::Integer { .. } | SharedType::Bool { .. });

        if matches!(target_ty, SharedType::Bool { .. }) {
            return SharedExpr::Convert {
                rule: "nonzero".to_string(),
                operand: Box::new(expr),
                ty: SharedType::bool_type(),
            };
        }
        if is_int_or_bool_src && is_int_or_bool_dst {
            // Emit explicit `Fits` assertion on implicit narrowing conversions when enabled.
            if self.options.emit_overflow_checks
                && !is_explicit
                && is_narrowing_conversion(&from_ty, target_ty)
                && matches!(target_ty, SharedType::Integer { signed: true, .. })
            {
                self.builder.push_stmt(CfgStmt::Assert {
                    condition: Box::new(SharedExpr::Fits {
                        value: Box::new(expr.clone()),
                        target_type: target_ty.clone(),
                        ty: SharedType::bool_type(),
                    }),
                    message: "implicit narrowing conversion fits destination type".to_string(),
                    span,
                });
            }
            let rule = convert_rule_for_types(&from_ty, target_ty, is_explicit);
            return SharedExpr::Convert {
                rule: rule.to_string(),
                operand: Box::new(expr),
                ty: target_ty.clone(),
            };
        }
        expr
    }

    /// Emit reverse-order RAII destructor calls for all locals with `scope_depth >= min_depth`.
    fn emit_raii_cleanups(&mut self, min_depth: usize) {
        let locals: Vec<RaiiLocal> = self
            .raii_locals
            .iter()
            .rev()
            .filter(|l| l.scope_depth >= min_depth)
            .cloned()
            .collect();
        for local in locals {
            if self.builder.is_terminated() {
                break;
            }
            let arg = self
                .builder
                .read_var(&local.var_name)
                .map(|(v, _)| v)
                .unwrap_or_else(|| SharedExpr::Parameter {
                    name: local.var_name.clone(),
                    ty: SharedType::Opaque {
                        source_type: "raii".to_string(),
                    },
                });
            let unwind = if local.dtor_noexcept {
                None
            } else {
                Some(self.build_unwind_edge(None, Vec::new(), local.span.clone()))
            };
            self.builder.push_stmt(CfgStmt::Call {
                callee_symbol: local.dtor_symbol,
                callee_id: None,
                args: vec![arg],
                result_binding: None,
                callee_requires: Vec::new(),
                callee_ensures: Vec::new(),
                callee_modifies: Vec::new(),
                unwind,
                span: local.span,
            });
        }
    }

    /// Build an `UnwindEdge` from the current program point for a `throw` or potentially-throwing
    /// call, wiring reverse-order RAII cleanup blocks if any RAII locals need destruction before
    /// reaching the enclosing `try` handler or function unwind exit.
    fn build_unwind_edge(
        &mut self,
        exception_type: Option<String>,
        callee_ensures_on_throw: Vec<SharedExpr>,
        span: Option<SourceSpan>,
    ) -> UnwindEdge {
        let (target_raii_depth, direct_target, is_fn_exit) =
            if let Some(try_scope) = self.try_stack.last() {
                (try_scope.raii_depth, try_scope.dispatch_bb, false)
            } else {
                let unwind_bb = self.builder.new_block();
                self.builder.terminate_block(
                    unwind_bb,
                    CfgTerminator::Unwind {
                        exception_type: exception_type.clone(),
                        span: span.clone(),
                    },
                );
                self.fn_unwind_blocks.push(unwind_bb);
                (0, unwind_bb, true)
            };

        let cleanups: Vec<RaiiLocal> = self
            .raii_locals
            .iter()
            .rev()
            .filter(|l| l.scope_depth >= target_raii_depth)
            .cloned()
            .collect();

        let cur_bb = self.builder.current;
        let cur_ssa = self.builder.ssa.clone();

        let unwind_target = if cleanups.is_empty() {
            if let Some(try_scope) = self.try_stack.last_mut() {
                try_scope.unwind_incoming.push((cur_bb, cur_ssa));
            }
            direct_target
        } else {
            // Emit a dedicated RAII unwind cleanup block running destructors in reverse order.
            let cleanup_bb = self.builder.new_block();
            let saved_cur = self.builder.current;
            let saved_ssa = self.builder.ssa.clone();
            self.builder.switch_to(cleanup_bb);
            self.builder.ssa = cur_ssa.clone();
            for local in cleanups {
                let arg = self
                    .builder
                    .read_var(&local.var_name)
                    .map(|(v, _)| v)
                    .unwrap_or_else(|| SharedExpr::Parameter {
                        name: local.var_name.clone(),
                        ty: SharedType::Opaque {
                            source_type: "raii".to_string(),
                        },
                    });
                self.builder.push_stmt(CfgStmt::Call {
                    callee_symbol: local.dtor_symbol,
                    callee_id: None,
                    args: vec![arg],
                    result_binding: None,
                    callee_requires: Vec::new(),
                    callee_ensures: Vec::new(),
                    callee_modifies: Vec::new(),
                    unwind: None,
                    span: local.span,
                });
            }
            if is_fn_exit {
                self.builder.terminate(CfgTerminator::Unwind {
                    exception_type: exception_type.clone(),
                    span: span.clone(),
                });
            } else {
                let cleanup_ssa = self.builder.ssa.clone();
                self.builder.terminate(CfgTerminator::Goto {
                    target: direct_target,
                    span: span.clone(),
                });
                if let Some(try_scope) = self.try_stack.last_mut() {
                    try_scope.unwind_incoming.push((cleanup_bb, cleanup_ssa));
                }
            }
            self.builder.switch_to(saved_cur);
            self.builder.ssa = saved_ssa;
            cleanup_bb
        };

        let ensures_on_throw = if !callee_ensures_on_throw.is_empty() {
            callee_ensures_on_throw
        } else if is_fn_exit {
            self.fn_ensures_on_throw.clone()
        } else {
            Vec::new()
        };

        UnwindEdge {
            target: unwind_target,
            exception_type,
            ensures_on_throw,
        }
    }

    fn lower_stmt(&mut self, node: &Value) {
        if self.builder.is_terminated() {
            return;
        }
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = node
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        match kind {
            "CompoundStmt" => {
                self.scope_depth += 1;
                let my_depth = self.scope_depth;
                for child in inner {
                    if self.builder.is_terminated() {
                        break;
                    }
                    self.lower_stmt(child);
                }
                if !self.builder.is_terminated() {
                    self.emit_raii_cleanups(my_depth);
                }
                self.raii_locals.retain(|l| l.scope_depth < my_depth);
                self.scope_depth -= 1;
            }
            "CoroutineBodyStmt" => {
                self.is_coroutine = true;
                if let Some(user_body) = inner.first() {
                    self.lower_stmt(user_body);
                }
            }
            "DeclStmt" => {
                for child in inner {
                    let ck = child.get("kind").and_then(Value::as_str).unwrap_or("");
                    match ck {
                        "VarDecl" => self.lower_var_decl(child),
                        "TypedefDecl" | "TypeAliasDecl" | "StaticAssertDecl" | "UsingDirectiveDecl"
                        | "UsingDecl" => {}
                        _ => {
                            self.emit_unsupported(
                                ck,
                                format!("unsupported local declaration `{ck}`"),
                                Some(self.span_of(child)),
                            );
                        }
                    }
                }
            }
            "ReturnStmt" => {
                let sp = self.span_of(node);
                let val = if let Some(expr_node) = inner.first() {
                    let v = self.lower_expr(expr_node);
                    self.mark_lambda_escaped(&v, "return");
                    let rt = self.return_type.clone();
                    if matches!(rt, SharedType::Void { .. }) {
                        None
                    } else {
                        Some(Box::new(self.convert_expr(v, &rt, false, Some(sp.clone()))))
                    }
                } else {
                    None
                };
                self.emit_raii_cleanups(0);
                self.builder.terminate(CfgTerminator::Return {
                    value: val,
                    span: Some(sp),
                });
            }
            "CoreturnStmt" => {
                let sp = self.span_of(node);
                let val = if let Some(expr_node) = inner.first() {
                    if expr_node.get("kind").is_some() {
                        let v = self.lower_expr(expr_node);
                        self.mark_lambda_escaped(&v, "co_return");
                        if matches!(v.ty(), SharedType::Void { .. }) {
                            None
                        } else {
                            Some(Box::new(v))
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                self.emit_raii_cleanups(0);
                self.builder.terminate(CfgTerminator::Return {
                    value: val,
                    span: Some(sp),
                });
            }
            "IfStmt" => self.lower_if_stmt(node, inner),
            "SwitchStmt" => self.lower_switch_stmt(node, inner),
            "WhileStmt" => self.lower_while_stmt(node, inner),
            "ForStmt" => self.lower_for_stmt(node, inner),
            "DoStmt" => self.lower_do_stmt(node, inner),
            "BreakStmt" => {
                let sp = self.span_of(node);
                if let Some(min_depth) = self.loop_stack.last().map(|l| l.scope_depth) {
                    self.emit_raii_cleanups(min_depth);
                    let cur_bb = self.builder.current;
                    let cur_ssa = self.builder.ssa.clone();
                    let target = self.loop_stack.last().unwrap().break_target;
                    self.builder.terminate(CfgTerminator::Goto {
                        target,
                        span: Some(sp),
                    });
                    self.loop_stack
                        .last_mut()
                        .unwrap()
                        .break_incoming
                        .push((cur_bb, cur_ssa));
                } else {
                    self.emit_unsupported("break", "break outside loop or switch", Some(sp));
                }
            }
            "ContinueStmt" => {
                let sp = self.span_of(node);
                // Find innermost enclosing loop (skipping switches, which have continue_target == None).
                if let Some(idx) = self
                    .loop_stack
                    .iter()
                    .rposition(|l| l.continue_target.is_some())
                {
                    let min_depth = self.loop_stack[idx].scope_depth;
                    let target = self.loop_stack[idx].continue_target.unwrap();
                    self.emit_raii_cleanups(min_depth);
                    let cur_bb = self.builder.current;
                    let cur_ssa = self.builder.ssa.clone();
                    self.builder.terminate(CfgTerminator::Goto {
                        target,
                        span: Some(sp),
                    });
                    self.loop_stack[idx]
                        .continue_incoming
                        .push((cur_bb, cur_ssa));
                } else {
                    self.emit_unsupported("continue", "continue outside loop", Some(sp));
                }
            }
            "CXXTryStmt" => self.lower_try_stmt(node, inner),
            "NullStmt" => {}
            "LabelStmt" => {
                // Lower the labeled substatement; any `GotoStmt` targeting it already emits
                // an explicit fail-closed `UnsupportedIrConstruct`.
                if let Some(sub) = inner.first() {
                    self.lower_stmt(sub);
                }
            }
            "GCCAsmStmt" | "MSAsmStmt" => {
                self.emit_unsupported(
                    "inline_asm",
                    format!("inline assembly `{kind}` cannot be faithfully lowered to pure CFG/SSA"),
                    Some(self.span_of(node)),
                );
            }
            "GotoStmt" => {
                self.emit_unsupported(
                    "goto",
                    "unstructured `goto` statement cannot be faithfully lowered to structured CFG/SSA",
                    Some(self.span_of(node)),
                );
            }
            "IndirectGotoStmt" => {
                self.emit_unsupported(
                    "computed_goto",
                    "computed `goto *addr` cannot be faithfully lowered to structured CFG/SSA",
                    Some(self.span_of(node)),
                );
            }
            "CXXForRangeStmt" => {
                self.emit_unsupported(
                    "range_for",
                    "range-based `for` requires iterator desugaring extension",
                    Some(self.span_of(node)),
                );
            }
            _ if kind.ends_with("Stmt") => {
                self.emit_unsupported(
                    kind,
                    format!("unsupported C++ statement kind `{kind}`"),
                    Some(self.span_of(node)),
                );
            }
            _ => {
                let _ = self.lower_expr_stmt(node);
            }
        }
    }

    fn lower_var_decl(&mut self, decl: &Value) {
        let sp = self.span_of(decl);
        if decl.get("tls").is_some()
            || matches!(
                decl.get("storageClass").and_then(Value::as_str),
                Some("static" | "extern")
            )
        {
            self.emit_unsupported(
                "static_or_tls_local",
                "static/extern/thread_local local variable requires storage-duration extension",
                Some(sp),
            );
            return;
        }

        let (var_name, ty) = self.register_local_var(decl);
        let inner = decl
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        // Register static fixed-size array length (`T[N]` / `std::array<T, N>`) when known.
        let written_ty = node_written_type(decl);
        let desug_ty = node_desugared_type(decl);
        if let Some(arr_len) = parse_fixed_array_len(written_ty, desug_ty) {
            self.known_array_lens.insert(var_name.clone(), arr_len);
        }

        // Register RAII destructor cleanup if the variable's type is a record with a destructor.
        let type_key = strip_type_qualifiers_and_elaboration(desug_ty);
        let dtor_meta = self
            .type_index
            .lookup_record(type_key)
            .and_then(|r| r.dtor.clone());

        let init_node = inner.iter().find(|c| {
            let ck = c.get("kind").and_then(Value::as_str).unwrap_or("");
            !ck.ends_with("Attr")
        });

        // Track local reference/iterator bound to a container element (`auto& r = v[i]`, `v.front()`, `v.begin()`).
        let is_ref_or_iter = matches!(ty, SharedType::Reference { .. })
            || written_ty.contains("iterator")
            || desug_ty.contains("iterator");
        let bound_container = if is_ref_or_iter {
            init_node.and_then(|n| self.extract_container_ref_source(n))
        } else {
            None
        };

        let is_uninitialized = init_node.is_none()
            && match &ty {
                SharedType::Integer { .. }
                | SharedType::Bool { .. }
                | SharedType::Pointer { .. } => true,
                SharedType::Collection { kind_tag, .. } => kind_tag == "array",
                _ => false,
            };

        let init_val = if let Some(init) = init_node {
            let v = self.lower_expr(init);
            self.convert_expr(v, &ty, false, Some(sp.clone()))
        } else {
            default_value_for_type(&ty)
        };

        if let SharedExpr::Parameter { name: ref rhs_name, .. } = init_val {
            if let Some(&lidx) = self
                .lambda_ssa_to_idx
                .get(rhs_name)
                .or_else(|| self.lambda_var_to_idx.get(rhs_name))
            {
                self.lambda_var_to_idx.insert(var_name.clone(), lidx);
            }
        }

        if !self.builder.is_terminated() {
            let assign_block = self.builder.current;
            let stmt_idx_before = self.builder.blocks[assign_block.0 as usize].statements.len();
            let ssa_var = self
                .builder
                .assign_var(&var_name, init_val, ty, Some(sp.clone()));
            if is_uninitialized {
                self.uninit_locals.push(UninitLocalRecord {
                    var_name: var_name.clone(),
                    ssa_name: ssa_var.ssa_name(),
                    block: assign_block,
                    stmt_index: stmt_idx_before,
                    span: Some(sp.clone()),
                });
            }
            if let Some(container) = bound_container {
                self.ref_bindings.push(RefBindingRecord {
                    ref_var: var_name.clone(),
                    container,
                    block: assign_block,
                    stmt_index: stmt_idx_before,
                    span: Some(sp.clone()),
                });
            }
            if let Some(dtor) = dtor_meta {
                self.raii_var_names.insert(var_name.clone());
                self.raii_locals.push(RaiiLocal {
                    var_name,
                    dtor_symbol: dtor.symbol,
                    dtor_noexcept: dtor.is_noexcept,
                    scope_depth: self.scope_depth,
                    span: Some(sp),
                });
            }
        }
    }

    fn lower_if_stmt(&mut self, node: &Value, inner: &[Value]) {
        let sp = self.span_of(node);
        let has_init = node.get("hasInit").and_then(Value::as_bool) == Some(true);
        let has_var = node.get("hasVar").and_then(Value::as_bool) == Some(true);

        let mut idx = 0usize;
        let pushed_scope = has_init || has_var;
        if pushed_scope {
            self.scope_depth += 1;
        }
        if has_init && idx < inner.len() {
            self.lower_stmt(&inner[idx]);
            idx += 1;
        }
        if has_var && idx < inner.len() {
            self.lower_stmt(&inner[idx]);
            idx += 1;
        }
        if idx + 1 >= inner.len() {
            self.emit_unsupported("if_stmt", "malformed IfStmt child list", Some(sp));
            if pushed_scope {
                self.scope_depth -= 1;
            }
            return;
        }

        let cond_node = &inner[idx];
        let then_node = &inner[idx + 1];
        let else_node = inner.get(idx + 2);

        let cond_expr = self.lower_expr(cond_node);
        let cond_bool = self.ensure_bool(cond_expr);
        if self.builder.is_terminated() {
            if pushed_scope {
                self.raii_locals.retain(|l| l.scope_depth < self.scope_depth);
                self.scope_depth -= 1;
            }
            return;
        }

        let cond_end_bb = self.builder.current;
        let pre_ssa = self.builder.ssa.clone();
        let then_bb = self.builder.new_block();
        let merge_bb = self.builder.new_block();
        let else_bb = if else_node.is_some() {
            self.builder.new_block()
        } else {
            merge_bb
        };

        self.builder.terminate(CfgTerminator::Branch {
            condition: Box::new(cond_bool),
            then_block: then_bb,
            else_block: else_bb,
            span: Some(sp.clone()),
        });

        let mut merge_incoming = Vec::new();

        // Lower `then` branch.
        self.builder.switch_to(then_bb);
        self.builder.ssa = pre_ssa.clone();
        self.lower_stmt(then_node);
        if !self.builder.is_terminated() {
            let then_end = self.builder.current;
            let then_ssa = self.builder.ssa.clone();
            self.builder.terminate(CfgTerminator::Goto {
                target: merge_bb,
                span: None,
            });
            merge_incoming.push((then_end, then_ssa));
        }

        // Lower `else` branch (if present) or record fallthrough edge from condition.
        if let Some(else_n) = else_node {
            self.builder.switch_to(else_bb);
            self.builder.ssa = pre_ssa;
            self.lower_stmt(else_n);
            if !self.builder.is_terminated() {
                let else_end = self.builder.current;
                let else_ssa = self.builder.ssa.clone();
                self.builder.terminate(CfgTerminator::Goto {
                    target: merge_bb,
                    span: None,
                });
                merge_incoming.push((else_end, else_ssa));
            }
        } else {
            merge_incoming.push((cond_end_bb, pre_ssa));
        }

        self.builder.switch_to(merge_bb);
        if !self.builder.merge_predecessors(merge_bb, &merge_incoming) {
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
        }

        if pushed_scope {
            let my_depth = self.scope_depth;
            if !self.builder.is_terminated() {
                self.emit_raii_cleanups(my_depth);
            }
            self.raii_locals.retain(|l| l.scope_depth < my_depth);
            self.scope_depth -= 1;
        }
    }

    fn lower_switch_stmt(&mut self, node: &Value, inner: &[Value]) {
        let sp = self.span_of(node);
        let has_init = node.get("hasInit").and_then(Value::as_bool) == Some(true);
        let has_var = node.get("hasVar").and_then(Value::as_bool) == Some(true);
        let mut idx = 0usize;
        if has_init && idx < inner.len() {
            self.lower_stmt(&inner[idx]);
            idx += 1;
        }
        if has_var && idx < inner.len() {
            self.lower_stmt(&inner[idx]);
            idx += 1;
        }
        if idx + 1 >= inner.len() {
            self.emit_unsupported("switch_stmt", "malformed SwitchStmt", Some(sp));
            return;
        }
        let scrutinee_node = &inner[idx];
        let scrut_enum_info = self.find_enum_type_of_expr(scrutinee_node);
        let scrutinee = self.lower_expr(scrutinee_node);
        let body_node = &inner[idx + 1];
        if self.builder.is_terminated() {
            return;
        }

        // Flatten switch body into label + statement stream.
        let mut items = Vec::new();
        self.flatten_switch_body(body_node, &mut items);

        // Partition into case groups: each group has (labels, is_default, stmts, unsupported_cases).
        struct CaseGroup<'b> {
            values: Vec<i128>,
            is_default: bool,
            stmts: Vec<&'b Value>,
            unsupported: Vec<(String, Option<SourceSpan>)>,
            block: BlockId,
        }
        let mut groups: Vec<CaseGroup<'_>> = Vec::new();
        let mut saw_any_label = false;

        for item in items {
            match item {
                SwitchItem::Case { value } => {
                    saw_any_label = true;
                    let reuse = groups
                        .last()
                        .is_some_and(|g| g.stmts.is_empty() && g.unsupported.is_empty());
                    if reuse {
                        groups.last_mut().unwrap().values.push(value);
                    } else {
                        let block = self.builder.new_block();
                        groups.push(CaseGroup {
                            values: vec![value],
                            is_default: false,
                            stmts: Vec::new(),
                            unsupported: Vec::new(),
                            block,
                        });
                    }
                }
                SwitchItem::CaseRange { lo, hi } => {
                    saw_any_label = true;
                    if hi - lo > 64 || hi < lo {
                        let block = self.builder.new_block();
                        groups.push(CaseGroup {
                            values: Vec::new(),
                            is_default: false,
                            stmts: Vec::new(),
                            unsupported: vec![(
                                format!("GNU case range `{lo}...{hi}` exceeds bounded expansion"),
                                Some(sp.clone()),
                            )],
                            block,
                        });
                    } else {
                        let reuse = groups
                            .last()
                            .is_some_and(|g| g.stmts.is_empty() && g.unsupported.is_empty());
                        let g = if reuse {
                            groups.last_mut().unwrap()
                        } else {
                            let block = self.builder.new_block();
                            groups.push(CaseGroup {
                                values: Vec::new(),
                                is_default: false,
                                stmts: Vec::new(),
                                unsupported: Vec::new(),
                                block,
                            });
                            groups.last_mut().unwrap()
                        };
                        for v in lo..=hi {
                            g.values.push(v);
                        }
                    }
                }
                SwitchItem::CaseUnsupported { reason, span } => {
                    saw_any_label = true;
                    let block = self.builder.new_block();
                    groups.push(CaseGroup {
                        values: Vec::new(),
                        is_default: false,
                        stmts: Vec::new(),
                        unsupported: vec![(reason, span)],
                        block,
                    });
                }
                SwitchItem::Default => {
                    saw_any_label = true;
                    let reuse = groups
                        .last()
                        .is_some_and(|g| g.stmts.is_empty() && g.unsupported.is_empty());
                    if reuse {
                        groups.last_mut().unwrap().is_default = true;
                    } else {
                        let block = self.builder.new_block();
                        groups.push(CaseGroup {
                            values: Vec::new(),
                            is_default: true,
                            stmts: Vec::new(),
                            unsupported: Vec::new(),
                            block,
                        });
                    }
                }
                SwitchItem::Stmt(s) => {
                    if saw_any_label {
                        if let Some(g) = groups.last_mut() {
                            g.stmts.push(s);
                        }
                    }
                }
            }
        }

        let switch_entry_bb = self.builder.current;
        let entry_ssa = self.builder.ssa.clone();
        let exit_bb = self.builder.new_block();

        let mut cases = Vec::new();
        let mut seen_vals = BTreeSet::new();
        let mut default_block = exit_bb;
        let mut has_default = false;
        let mut default_is_fail_closed = false;
        for g in &groups {
            for &v in &g.values {
                if seen_vals.insert(v) {
                    cases.push(SwitchCase {
                        value: v,
                        target: g.block,
                    });
                }
            }
            if g.is_default {
                default_block = g.block;
                has_default = true;
                // A default branch is fail-closed if it contains at least one substantive
                // statement beyond a bare `break;` / empty `NullStmt`.
                default_is_fail_closed = g.stmts.iter().any(|s| {
                    let k = s.get("kind").and_then(Value::as_str).unwrap_or("");
                    !matches!(k, "BreakStmt" | "NullStmt")
                });
            }
        }

        if let Some((enum_name, members)) = scrut_enum_info {
            let all_values: Vec<i128> = members.iter().map(|(_, v)| *v).collect();
            let handled_values: Vec<i128> = seen_vals.iter().copied().collect();
            self.enum_switches.push(SwitchEnumRecord {
                block: switch_entry_bb,
                enum_name,
                all_values,
                handled_values,
                has_default,
                default_is_fail_closed,
                span: Some(sp.clone()),
            });
        }

        self.builder.terminate(CfgTerminator::Switch {
            scrutinee: Box::new(scrutinee),
            cases,
            default_block,
            span: Some(sp),
        });

        self.loop_stack.push(LoopTarget {
            break_target: exit_bb,
            break_incoming: Vec::new(),
            continue_target: None,
            continue_incoming: Vec::new(),
            scope_depth: self.scope_depth,
        });

        let mut fallthrough: Option<(BlockId, SsaState)> = None;
        for gi in 0..groups.len() {
            let g_block = groups[gi].block;
            let is_direct_target = !groups[gi].values.is_empty() || groups[gi].is_default;
            let mut group_incoming = Vec::new();
            if is_direct_target {
                group_incoming.push((switch_entry_bb, entry_ssa.clone()));
            }
            if let Some(ft) = fallthrough.take() {
                group_incoming.push(ft);
            }

            self.builder.switch_to(g_block);
            if !self.builder.merge_predecessors(g_block, &group_incoming) {
                self.builder.ssa = entry_ssa.clone();
            }

            for (reason, usp) in &groups[gi].unsupported {
                self.emit_unsupported("non_constant_switch_case", reason.clone(), usp.clone());
            }
            for stmt in &groups[gi].stmts {
                if self.builder.is_terminated() {
                    break;
                }
                self.lower_stmt(stmt);
            }
            if !self.builder.is_terminated() {
                let end_bb = self.builder.current;
                let end_ssa = self.builder.ssa.clone();
                let next_target = if gi + 1 < groups.len() {
                    groups[gi + 1].block
                } else {
                    exit_bb
                };
                self.builder.terminate(CfgTerminator::Goto {
                    target: next_target,
                    span: None,
                });
                if gi + 1 < groups.len() {
                    fallthrough = Some((end_bb, end_ssa));
                } else {
                    self.loop_stack
                        .last_mut()
                        .unwrap()
                        .break_incoming
                        .push((end_bb, end_ssa));
                }
            }
        }

        let mut exit_incoming = self.loop_stack.pop().unwrap().break_incoming;
        if !has_default {
            exit_incoming.push((switch_entry_bb, entry_ssa));
        }

        self.builder.switch_to(exit_bb);
        if !self.builder.merge_predecessors(exit_bb, &exit_incoming) {
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
        }
    }

    fn flatten_switch_body<'b>(&self, node: &'b Value, out: &mut Vec<SwitchItem<'b>>) {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = node
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        match kind {
            "CompoundStmt" => {
                for child in inner {
                    self.flatten_switch_body(child, out);
                }
            }
            "CaseStmt" => {
                // CaseStmt inner: [lhs, sub_stmt] or [lhs, rhs, sub_stmt] (GNU range).
                if inner.len() == 2 {
                    if let Some(v) = self.resolve_const_int(&inner[0]) {
                        out.push(SwitchItem::Case { value: v });
                    } else {
                        out.push(SwitchItem::CaseUnsupported {
                            reason: "could not statically evaluate switch case constant".into(),
                            span: Some(self.span_of(node)),
                        });
                    }
                    self.flatten_switch_body(&inner[1], out);
                } else if inner.len() == 3 {
                    match (
                        self.resolve_const_int(&inner[0]),
                        self.resolve_const_int(&inner[1]),
                    ) {
                        (Some(lo), Some(hi)) => out.push(SwitchItem::CaseRange { lo, hi }),
                        _ => out.push(SwitchItem::CaseUnsupported {
                            reason: "could not statically evaluate GNU switch case range".into(),
                            span: Some(self.span_of(node)),
                        }),
                    }
                    self.flatten_switch_body(&inner[2], out);
                }
            }
            "DefaultStmt" => {
                out.push(SwitchItem::Default);
                if let Some(sub) = inner.first() {
                    self.flatten_switch_body(sub, out);
                }
            }
            _ => out.push(SwitchItem::Stmt(node)),
        }
    }

    fn resolve_const_int(&self, node: &Value) -> Option<i128> {
        if let Some(v) = extract_const_int_from_expr(node) {
            return Some(v);
        }
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        if kind == "DeclRefExpr" {
            if let Some(rd) = node.get("referencedDecl") {
                if let Some(id) = rd.get("id").and_then(Value::as_str) {
                    if let Some(&v) = self.type_index.enum_constants.get(id) {
                        return Some(v);
                    }
                }
                if let Some(name) = rd.get("name").and_then(Value::as_str) {
                    if let Some(&v) = self.type_index.enum_constants.get(name) {
                        return Some(v);
                    }
                }
            }
        }
        if let Some(first) = node
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
        {
            if matches!(
                kind,
                "ConstantExpr" | "ImplicitCastExpr" | "CStyleCastExpr" | "CXXStaticCastExpr" | "ParenExpr"
            ) {
                return self.resolve_const_int(first);
            }
        }
        None
    }

    fn next_loop_annotation(&mut self, sp: &SourceSpan) -> Option<LoopAnnotation> {
        let idx = self.loop_counter;
        self.loop_counter += 1;
        self.options
            .loop_annotations
            .iter()
            .find(|a| {
                a.line.is_some_and(|l| l == sp.begin.line)
                    || a.loop_index.is_some_and(|li| li == idx)
            })
            .cloned()
    }

    fn collect_modified_vars(&self, node: &Value, out: &mut BTreeSet<String>) {
        if let Some(arr) = node.as_array() {
            for item in arr {
                self.collect_modified_vars(item, out);
            }
            return;
        }
        let Some(obj) = node.as_object() else {
            return;
        };
        let kind = obj.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = obj
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        match kind {
            "BinaryOperator" | "CompoundAssignOperator" => {
                let op = obj.get("opcode").and_then(Value::as_str).unwrap_or("");
                if matches!(
                    op,
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" | "&=" | "|=" | "^="
                ) {
                    if let Some(lhs) = inner.first() {
                        if let Some(vname) = self.extract_decl_ref_target(lhs) {
                            out.insert(vname);
                        }
                    }
                }
            }
            "UnaryOperator" => {
                let op = obj.get("opcode").and_then(Value::as_str).unwrap_or("");
                if matches!(op, "++" | "--" | "&") {
                    if let Some(operand) = inner.first() {
                        if let Some(vname) = self.extract_decl_ref_target(operand) {
                            out.insert(vname);
                        }
                    }
                }
            }
            _ => {}
        }

        for child in inner {
            self.collect_modified_vars(child, out);
        }
    }

    fn extract_decl_ref_target(&self, node: &Value) -> Option<String> {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        match kind {
            "DeclRefExpr" => self.resolve_decl_ref_name(node),
            "ParenExpr" | "ImplicitCastExpr" => node
                .get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .and_then(|c| self.extract_decl_ref_target(c)),
            _ => None,
        }
    }

    fn lower_while_stmt(&mut self, node: &Value, inner: &[Value]) {
        let sp = self.span_of(node);
        let has_var = node.get("hasVar").and_then(Value::as_bool) == Some(true);
        let (cond_node, body_node) = if has_var && inner.len() >= 3 {
            (&inner[1], &inner[2])
        } else if inner.len() >= 2 {
            (&inner[0], &inner[1])
        } else {
            self.emit_unsupported("while_stmt", "malformed WhileStmt", Some(sp));
            return;
        };

        let ann = self.next_loop_annotation(&sp);
        let mut modified = BTreeSet::new();
        self.collect_modified_vars(cond_node, &mut modified);
        self.collect_modified_vars(body_node, &mut modified);

        let pre_bb = self.builder.current;
        let pre_ssa = self.builder.ssa.clone();
        let header_bb = self.builder.new_block();
        let body_bb = self.builder.new_block();
        let exit_bb = self.builder.new_block();

        self.builder.terminate(CfgTerminator::Goto {
            target: header_bb,
            span: Some(sp.clone()),
        });

        self.builder.switch_to(header_bb);
        self.builder.ssa = pre_ssa.clone();
        let phi_vars = self
            .builder
            .install_loop_header_phis(header_bb, pre_bb, &pre_ssa, &modified);

        let cond_expr = self.lower_expr(cond_node);
        let cond_bool = self.ensure_bool(cond_expr);
        let cond_end_bb = self.builder.current;
        let cond_ssa = self.builder.ssa.clone();

        if !self.builder.is_terminated() {
            self.builder.terminate(CfgTerminator::Branch {
                condition: Box::new(cond_bool),
                then_block: body_bb,
                else_block: exit_bb,
                span: Some(sp),
            });
        }

        self.loop_stack.push(LoopTarget {
            break_target: exit_bb,
            break_incoming: vec![(cond_end_bb, cond_ssa.clone())],
            continue_target: Some(header_bb),
            continue_incoming: Vec::new(),
            scope_depth: self.scope_depth,
        });

        let body_start_idx = self.builder.blocks.len();
        self.builder.switch_to(body_bb);
        self.builder.ssa = cond_ssa;
        self.lower_stmt(body_node);

        if !self.builder.is_terminated() {
            let end_bb = self.builder.current;
            let end_ssa = self.builder.ssa.clone();
            self.builder.terminate(CfgTerminator::Goto {
                target: header_bb,
                span: None,
            });
            self.loop_stack
                .last_mut()
                .unwrap()
                .continue_incoming
                .push((end_bb, end_ssa));
        }

        let target = self.loop_stack.pop().unwrap();
        let mut body_blocks = vec![header_bb, body_bb];
        for idx in body_start_idx..self.builder.blocks.len() {
            let id = BlockId(idx as u32);
            if id != exit_bb && !body_blocks.contains(&id) {
                body_blocks.push(id);
            }
        }

        let (invariants, decreases) = ann
            .map(|a| (a.invariants, a.decreases))
            .unwrap_or_default();
        self.builder.finalize_loop_header(
            header_bb,
            &phi_vars,
            &target.continue_incoming,
            body_blocks,
            invariants,
            decreases,
        );

        self.builder.switch_to(exit_bb);
        if !self
            .builder
            .merge_predecessors(exit_bb, &target.break_incoming)
        {
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
        }
    }

    fn lower_for_stmt(&mut self, node: &Value, inner: &[Value]) {
        let sp = self.span_of(node);
        // Clang AST JSON `ForStmt` has 5 children: [init, cond_var, cond, inc, body]
        // (omitted slots appear as empty `{}` JSON objects).
        if inner.len() < 5 {
            self.emit_unsupported("for_stmt", "malformed ForStmt child list", Some(sp));
            return;
        }
        let init_node = &inner[0];
        let cond_var_node = &inner[1];
        let cond_node = &inner[2];
        let inc_node = &inner[3];
        let body_node = &inner[4];

        self.scope_depth += 1;
        let for_scope_depth = self.scope_depth;

        if init_node.get("kind").is_some() {
            self.lower_stmt(init_node);
        }
        if self.builder.is_terminated() {
            self.raii_locals.retain(|l| l.scope_depth < for_scope_depth);
            self.scope_depth -= 1;
            return;
        }

        let ann = self.next_loop_annotation(&sp);
        let mut modified = BTreeSet::new();
        self.collect_modified_vars(cond_var_node, &mut modified);
        self.collect_modified_vars(cond_node, &mut modified);
        self.collect_modified_vars(inc_node, &mut modified);
        self.collect_modified_vars(body_node, &mut modified);

        let pre_bb = self.builder.current;
        let pre_ssa = self.builder.ssa.clone();
        let header_bb = self.builder.new_block();
        let body_bb = self.builder.new_block();
        let inc_bb = self.builder.new_block();
        let exit_bb = self.builder.new_block();

        self.builder.terminate(CfgTerminator::Goto {
            target: header_bb,
            span: Some(sp.clone()),
        });

        self.builder.switch_to(header_bb);
        self.builder.ssa = pre_ssa.clone();
        let phi_vars = self
            .builder
            .install_loop_header_phis(header_bb, pre_bb, &pre_ssa, &modified);

        if cond_var_node.get("kind").is_some() {
            self.lower_stmt(cond_var_node);
        }
        let cond_bool = if cond_node.get("kind").is_some() {
            let c = self.lower_expr(cond_node);
            self.ensure_bool(c)
        } else {
            SharedExpr::Literal {
                value: json!(true),
                ty: SharedType::bool_type(),
            }
        };
        let cond_end_bb = self.builder.current;
        let cond_ssa = self.builder.ssa.clone();
        if !self.builder.is_terminated() {
            self.builder.terminate(CfgTerminator::Branch {
                condition: Box::new(cond_bool),
                then_block: body_bb,
                else_block: exit_bb,
                span: Some(sp),
            });
        }

        self.loop_stack.push(LoopTarget {
            break_target: exit_bb,
            break_incoming: vec![(cond_end_bb, cond_ssa.clone())],
            continue_target: Some(inc_bb),
            continue_incoming: Vec::new(),
            scope_depth: for_scope_depth + 1,
        });

        let body_start_idx = self.builder.blocks.len();
        self.builder.switch_to(body_bb);
        self.builder.ssa = cond_ssa;
        self.lower_stmt(body_node);
        if !self.builder.is_terminated() {
            let end_bb = self.builder.current;
            let end_ssa = self.builder.ssa.clone();
            self.builder.terminate(CfgTerminator::Goto {
                target: inc_bb,
                span: None,
            });
            self.loop_stack
                .last_mut()
                .unwrap()
                .continue_incoming
                .push((end_bb, end_ssa));
        }

        let target = self.loop_stack.pop().unwrap();

        // Lower increment block (`inc_bb`) -> back-edge to `header_bb`.
        let mut back_edges = Vec::new();
        self.builder.switch_to(inc_bb);
        if self
            .builder
            .merge_predecessors(inc_bb, &target.continue_incoming)
        {
            if inc_node.get("kind").is_some() {
                let _ = self.lower_expr_stmt(inc_node);
            }
            if !self.builder.is_terminated() {
                let inc_end = self.builder.current;
                let inc_ssa = self.builder.ssa.clone();
                self.builder.terminate(CfgTerminator::Goto {
                    target: header_bb,
                    span: None,
                });
                back_edges.push((inc_end, inc_ssa));
            }
        } else {
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
        }

        let mut body_blocks = vec![header_bb, body_bb, inc_bb];
        for idx in body_start_idx..self.builder.blocks.len() {
            let id = BlockId(idx as u32);
            if id != exit_bb && !body_blocks.contains(&id) {
                body_blocks.push(id);
            }
        }

        let (invariants, decreases) = ann
            .map(|a| (a.invariants, a.decreases))
            .unwrap_or_default();
        self.builder.finalize_loop_header(
            header_bb,
            &phi_vars,
            &back_edges,
            body_blocks,
            invariants,
            decreases,
        );

        self.builder.switch_to(exit_bb);
        if !self
            .builder
            .merge_predecessors(exit_bb, &target.break_incoming)
        {
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
        } else {
            self.emit_raii_cleanups(for_scope_depth);
        }
        self.raii_locals.retain(|l| l.scope_depth < for_scope_depth);
        self.scope_depth -= 1;
    }

    fn lower_do_stmt(&mut self, node: &Value, inner: &[Value]) {
        let sp = self.span_of(node);
        if inner.len() < 2 {
            self.emit_unsupported("do_stmt", "malformed DoStmt", Some(sp));
            return;
        }
        let body_node = &inner[0];
        let cond_node = &inner[1];

        let ann = self.next_loop_annotation(&sp);
        let mut modified = BTreeSet::new();
        self.collect_modified_vars(body_node, &mut modified);
        self.collect_modified_vars(cond_node, &mut modified);

        let pre_bb = self.builder.current;
        let pre_ssa = self.builder.ssa.clone();
        let header_bb = self.builder.new_block();
        let cond_bb = self.builder.new_block();
        let exit_bb = self.builder.new_block();

        self.builder.terminate(CfgTerminator::Goto {
            target: header_bb,
            span: Some(sp.clone()),
        });

        self.builder.switch_to(header_bb);
        self.builder.ssa = pre_ssa.clone();
        let phi_vars = self
            .builder
            .install_loop_header_phis(header_bb, pre_bb, &pre_ssa, &modified);

        self.loop_stack.push(LoopTarget {
            break_target: exit_bb,
            break_incoming: Vec::new(),
            continue_target: Some(cond_bb),
            continue_incoming: Vec::new(),
            scope_depth: self.scope_depth,
        });

        let body_start_idx = self.builder.blocks.len();
        self.lower_stmt(body_node);
        if !self.builder.is_terminated() {
            let end_bb = self.builder.current;
            let end_ssa = self.builder.ssa.clone();
            self.builder.terminate(CfgTerminator::Goto {
                target: cond_bb,
                span: None,
            });
            self.loop_stack
                .last_mut()
                .unwrap()
                .continue_incoming
                .push((end_bb, end_ssa));
        }

        let mut target = self.loop_stack.pop().unwrap();
        let mut back_edges = Vec::new();
        self.builder.switch_to(cond_bb);
        if self
            .builder
            .merge_predecessors(cond_bb, &target.continue_incoming)
        {
            let cond_expr = self.lower_expr(cond_node);
            let cond_bool = self.ensure_bool(cond_expr);
            if !self.builder.is_terminated() {
                let cond_end = self.builder.current;
                let cond_ssa = self.builder.ssa.clone();
                self.builder.terminate(CfgTerminator::Branch {
                    condition: Box::new(cond_bool),
                    then_block: header_bb,
                    else_block: exit_bb,
                    span: Some(sp),
                });
                back_edges.push((cond_end, cond_ssa.clone()));
                target.break_incoming.push((cond_end, cond_ssa));
            }
        } else {
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
        }

        let mut body_blocks = vec![header_bb, cond_bb];
        for idx in body_start_idx..self.builder.blocks.len() {
            let id = BlockId(idx as u32);
            if id != exit_bb && !body_blocks.contains(&id) {
                body_blocks.push(id);
            }
        }

        let (invariants, decreases) = ann
            .map(|a| (a.invariants, a.decreases))
            .unwrap_or_default();
        self.builder.finalize_loop_header(
            header_bb,
            &phi_vars,
            &back_edges,
            body_blocks,
            invariants,
            decreases,
        );

        self.builder.switch_to(exit_bb);
        if !self
            .builder
            .merge_predecessors(exit_bb, &target.break_incoming)
        {
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
        }
    }

    fn lower_try_stmt(&mut self, node: &Value, inner: &[Value]) {
        let sp = self.span_of(node);
        if inner.len() < 2 {
            self.emit_unsupported("try_stmt", "CXXTryStmt missing body or catch handler", Some(sp));
            return;
        }
        let try_body = &inner[0];
        let catch_nodes = &inner[1..];

        let dispatch_bb = self.builder.new_block();
        let after_bb = self.builder.new_block();
        let pre_try_ssa = self.builder.ssa.clone();

        self.try_stack.push(TryScope {
            raii_depth: self.scope_depth + 1,
            dispatch_bb,
            unwind_incoming: Vec::new(),
        });

        self.lower_stmt(try_body);
        let mut after_incoming = Vec::new();
        if !self.builder.is_terminated() {
            let end_bb = self.builder.current;
            let end_ssa = self.builder.ssa.clone();
            self.builder.terminate(CfgTerminator::Goto {
                target: after_bb,
                span: None,
            });
            after_incoming.push((end_bb, end_ssa));
        }

        let try_scope = self.try_stack.pop().unwrap();

        // Build catch dispatch and handler blocks.
        self.builder.switch_to(dispatch_bb);
        if !self
            .builder
            .merge_predecessors(dispatch_bb, &try_scope.unwind_incoming)
        {
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
        } else {
            let mut cur_dispatch_bb = dispatch_bb;
            let dispatch_ssa = self.builder.ssa.clone();
            let mut caught_all = false;

            for (ci, catch_node) in catch_nodes.iter().enumerate() {
                if catch_node.get("kind").and_then(Value::as_str) != Some("CXXCatchStmt") {
                    continue;
                }
                let c_inner = catch_node
                    .get("inner")
                    .and_then(Value::as_array)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let (catch_var_decl, catch_body) = match c_inner {
                    [only_body] => (None, only_body),
                    [decl, body_n] if decl.get("kind").is_none() => (None, body_n),
                    [decl, body_n] => (Some(decl), body_n),
                    _ => continue,
                };
                let catch_sp = self.span_of(catch_node);
                let handler_bb = self.builder.new_block();

                self.builder.switch_to(cur_dispatch_bb);
                self.builder.ssa = dispatch_ssa.clone();

                if let Some(decl) = catch_var_decl {
                    // Typed catch handler: branch on type-match predicate.
                    let exc_ty_str = node_written_type(decl);
                    let next_bb = if ci + 1 < catch_nodes.len() {
                        self.builder.new_block()
                    } else {
                        // Re-unwind if no catch-all follows.
                        let re_unwind = self.builder.new_block();
                        let outer_edge = self.build_unwind_edge(None, Vec::new(), Some(catch_sp.clone()));
                        self.builder.terminate_block(
                            re_unwind,
                            CfgTerminator::Throw {
                                value: None,
                                exception_type: None,
                                unwind: Some(outer_edge),
                                span: Some(catch_sp.clone()),
                            },
                        );
                        re_unwind
                    };
                    let match_var = self
                        .builder
                        .fresh_ssa("__catch_match", SharedType::bool_type());
                    self.builder.push_stmt(CfgStmt::Call {
                        callee_symbol: format!("__cxa_catch_match<{exc_ty_str}>"),
                        callee_id: Some("cpp:eh:catch_match".to_string()),
                        args: Vec::new(),
                        result_binding: Some(match_var.clone()),
                        callee_requires: Vec::new(),
                        callee_ensures: Vec::new(),
                        callee_modifies: Vec::new(),
                        unwind: None,
                        span: Some(catch_sp.clone()),
                    });
                    self.builder.terminate(CfgTerminator::Branch {
                        condition: Box::new(SharedExpr::Parameter {
                            name: match_var.ssa_name(),
                            ty: SharedType::bool_type(),
                        }),
                        then_block: handler_bb,
                        else_block: next_bb,
                        span: Some(catch_sp.clone()),
                    });
                    cur_dispatch_bb = next_bb;
                } else {
                    // `catch (...)` catches all exceptions unconditionally.
                    caught_all = true;
                    self.builder.terminate(CfgTerminator::Goto {
                        target: handler_bb,
                        span: Some(catch_sp.clone()),
                    });
                }

                // Lower catch handler body in `handler_bb`.
                self.builder.switch_to(handler_bb);
                self.builder.ssa = dispatch_ssa.clone();
                self.scope_depth += 1;
                let catch_depth = self.scope_depth;
                if let Some(decl) = catch_var_decl {
                    let (cname, cty) = self.register_local_var(decl);
                    let exc_ssa = self.builder.fresh_ssa(&cname, cty.clone());
                    self.builder.push_stmt(CfgStmt::Call {
                        callee_symbol: "__cxa_begin_catch".to_string(),
                        callee_id: Some("cpp:eh:begin_catch".to_string()),
                        args: Vec::new(),
                        result_binding: Some(exc_ssa.clone()),
                        callee_requires: Vec::new(),
                        callee_ensures: Vec::new(),
                        callee_modifies: Vec::new(),
                        unwind: None,
                        span: Some(catch_sp),
                    });
                    self.builder.bind_var(
                        cname,
                        SharedExpr::Parameter {
                            name: exc_ssa.ssa_name(),
                            ty: cty.clone(),
                        },
                        cty,
                    );
                }
                self.lower_stmt(catch_body);
                if !self.builder.is_terminated() {
                    self.emit_raii_cleanups(catch_depth);
                    let end_bb = self.builder.current;
                    let end_ssa = self.builder.ssa.clone();
                    self.builder.terminate(CfgTerminator::Goto {
                        target: after_bb,
                        span: None,
                    });
                    after_incoming.push((end_bb, end_ssa));
                }
                self.raii_locals.retain(|l| l.scope_depth < catch_depth);
                self.scope_depth -= 1;

                if caught_all {
                    break;
                }
            }
        }

        self.builder.switch_to(after_bb);
        if !self.builder.merge_predecessors(after_bb, &after_incoming) {
            self.builder.ssa = pre_try_ssa;
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
        }
    }

    fn lower_expr_stmt(&mut self, node: &Value) -> SharedExpr {
        // Check for glibc `assert(...)` macro expansion before general expression lowering.
        if let Some(handled) = self.try_lower_assert_pattern(node) {
            return handled;
        }
        self.lower_expr(node)
    }

    /// Recognize standard C/C++ `assert(cond)` expansions:
    /// `(cond) ? (void)0 : __assert_fail("cond", ...)` (glibc) or direct `__assert_fail`.
    fn try_lower_assert_pattern(&mut self, node: &Value) -> Option<SharedExpr> {
        let unwrapped = unwrap_transparent_wrappers(node);
        let kind = unwrapped.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = unwrapped
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        if kind == "ConditionalOperator" && inner.len() == 3 {
            let then_is_assert_fail = is_assert_fail_call(&inner[1]);
            let else_is_assert_fail = is_assert_fail_call(&inner[2]);
            if else_is_assert_fail || then_is_assert_fail {
                let cond_raw = self.lower_expr(&inner[0]);
                let mut cond_bool = self.ensure_bool(cond_raw);
                if then_is_assert_fail {
                    cond_bool = SharedExpr::Unary {
                        operator: "!".to_string(),
                        operand: Box::new(cond_bool),
                        ty: SharedType::bool_type(),
                    };
                }
                let fail_call = if else_is_assert_fail {
                    &inner[2]
                } else {
                    &inner[1]
                };
                let msg = extract_assert_message(fail_call)
                    .unwrap_or_else(|| "assertion failed".to_string());
                let sp = self.span_of(node);
                self.builder.push_stmt(CfgStmt::Assert {
                    condition: Box::new(cond_bool),
                    message: msg,
                    span: Some(sp),
                });
                return Some(SharedExpr::Literal {
                    value: json!(0),
                    ty: SharedType::Void {
                        source_type: Some("void".to_string()),
                    },
                });
            }
        }
        if is_assert_fail_call(unwrapped) {
            let msg = extract_assert_message(unwrapped)
                .unwrap_or_else(|| "assertion failed".to_string());
            let sp = self.span_of(node);
            self.builder.push_stmt(CfgStmt::Assert {
                condition: Box::new(SharedExpr::Literal {
                    value: json!(false),
                    ty: SharedType::bool_type(),
                }),
                message: msg,
                span: Some(sp),
            });
            return Some(SharedExpr::Literal {
                value: json!(0),
                ty: SharedType::Void {
                    source_type: Some("void".to_string()),
                },
            });
        }
        None
    }

    fn lower_lvalue(&mut self, node: &Value) -> LValuePlace {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = node
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let ty = self.node_type(node);

        match kind {
            "ParenExpr" | "ExprWithCleanups" | "MaterializeTemporaryExpr" => {
                if let Some(child) = inner.first() {
                    self.lower_lvalue(child)
                } else {
                    LValuePlace::Unsupported
                }
            }
            "ImplicitCastExpr" => {
                let ck = node.get("castKind").and_then(Value::as_str).unwrap_or("");
                if matches!(ck, "NoOp" | "LValueToRValue") && !inner.is_empty() {
                    self.lower_lvalue(&inner[0])
                } else {
                    self.emit_unsupported(
                        "cast_lvalue",
                        format!("lvalue cast `{ck}` cannot be lowered cleanly"),
                        Some(self.span_of(node)),
                    );
                    LValuePlace::Unsupported
                }
            }
            "DeclRefExpr" => {
                if let Some(name) = self.resolve_decl_ref_name(node) {
                    LValuePlace::Var { name, ty }
                } else {
                    self.emit_unsupported(
                        "unresolved_lvalue",
                        "DeclRefExpr on LHS has no resolvable variable name",
                        Some(self.span_of(node)),
                    );
                    LValuePlace::Unsupported
                }
            }
            "MemberExpr" => {
                let field = node
                    .get("name")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string();
                if field.is_empty() || inner.is_empty() {
                    self.emit_unsupported(
                        "member_lvalue",
                        "MemberExpr missing field name or base expression",
                        Some(self.span_of(node)),
                    );
                    return LValuePlace::Unsupported;
                }
                let base = self.lower_expr(&inner[0]);
                LValuePlace::Field {
                    base: Box::new(base),
                    field,
                    ty,
                }
            }
            "ArraySubscriptExpr" => {
                if inner.len() != 2 {
                    self.emit_unsupported(
                        "array_subscript",
                        "ArraySubscriptExpr missing base or index",
                        Some(self.span_of(node)),
                    );
                    return LValuePlace::Unsupported;
                }
                let base = self.lower_expr(&inner[0]);
                let index = self.lower_expr(&inner[1]);
                LValuePlace::Index {
                    base: Box::new(base),
                    index: Box::new(index),
                    ty,
                }
            }
            "CXXOperatorCallExpr" => {
                if let Some(op_name) = extract_operator_call_name(inner) {
                    if op_name == "operator[]" && inner.len() >= 3 {
                        let base = self.lower_expr(&inner[1]);
                        let index = self.lower_expr(&inner[2]);
                        return LValuePlace::Index {
                            base: Box::new(base),
                            index: Box::new(index),
                            ty,
                        };
                    }
                }
                self.emit_unsupported(
                    "operator_lvalue",
                    "overloaded operator lvalue requires aliasing extension",
                    Some(self.span_of(node)),
                );
                LValuePlace::Unsupported
            }
            "UnaryOperator" if node.get("opcode").and_then(Value::as_str) == Some("*") => {
                if inner.len() != 1 {
                    return LValuePlace::Unsupported;
                }
                let pointer = self.lower_expr(&inner[0]);
                LValuePlace::Deref {
                    pointer: Box::new(pointer),
                    ty,
                }
            }
            _ => {
                self.emit_unsupported(
                    kind,
                    format!("unsupported lvalue expression `{kind}`"),
                    Some(self.span_of(node)),
                );
                LValuePlace::Unsupported
            }
        }
    }

    fn load_place(&mut self, place: &LValuePlace, span: Option<SourceSpan>) -> SharedExpr {
        match place {
            LValuePlace::Var { name, ty } => self
                .builder
                .read_var(name)
                .map(|(v, _)| v)
                .unwrap_or_else(|| SharedExpr::Parameter {
                    name: name.clone(),
                    ty: ty.clone(),
                }),
            LValuePlace::Field { base, field, ty } => {
                let target = self.builder.fresh_ssa(&format!("fld_{field}"), ty.clone());
                self.builder.push_stmt(CfgStmt::FieldLoad {
                    target: target.clone(),
                    base: base.clone(),
                    field: field.clone(),
                    span,
                });
                SharedExpr::Parameter {
                    name: target.ssa_name(),
                    ty: ty.clone(),
                }
            }
            LValuePlace::Index { base, index, ty } => {
                let target = self.builder.fresh_ssa("idx_val", ty.clone());
                self.builder.push_stmt(CfgStmt::IndexLoad {
                    target: target.clone(),
                    base: base.clone(),
                    index: index.clone(),
                    span,
                });
                SharedExpr::Parameter {
                    name: target.ssa_name(),
                    ty: ty.clone(),
                }
            }
            LValuePlace::Deref { pointer, ty } => {
                let target = self.builder.fresh_ssa("deref_val", ty.clone());
                self.builder.push_stmt(CfgStmt::Assign {
                    target: target.clone(),
                    value: Box::new(SharedExpr::Deref {
                        pointer: pointer.clone(),
                        ty: ty.clone(),
                    }),
                    span,
                });
                SharedExpr::Parameter {
                    name: target.ssa_name(),
                    ty: ty.clone(),
                }
            }
            LValuePlace::Unsupported => self.fresh_unsupported_placeholder(SharedType::Opaque {
                source_type: "unsupported_lvalue".to_string(),
            }),
        }
    }

    fn store_place(&mut self, place: LValuePlace, value: SharedExpr, span: Option<SourceSpan>) {
        match place {
            LValuePlace::Var { name, ty } => {
                let converted = self.convert_expr(value, &ty, false, span.clone());
                self.builder.assign_var(&name, converted, ty, span);
            }
            LValuePlace::Field { base, field, ty } => {
                self.mark_lambda_escaped(&value, &format!("field_store:{field}"));
                let converted = self.convert_expr(value, &ty, false, span.clone());
                self.builder.push_stmt(CfgStmt::FieldStore {
                    base,
                    field,
                    value: Box::new(converted),
                    span,
                });
            }
            LValuePlace::Index { base, index, ty } => {
                let converted = self.convert_expr(value, &ty, false, span.clone());
                self.builder.push_stmt(CfgStmt::IndexStore {
                    base,
                    index,
                    value: Box::new(converted),
                    span,
                });
            }
            LValuePlace::Deref { pointer, ty } => {
                let converted = self.convert_expr(value, &ty, false, span.clone());
                self.builder.push_stmt(CfgStmt::IndexStore {
                    base: pointer,
                    index: Box::new(SharedExpr::Literal {
                        value: json!(0),
                        ty: SharedType::integer(64, false, Some("size_t".into())),
                    }),
                    value: Box::new(converted),
                    span,
                });
            }
            LValuePlace::Unsupported => {}
        }
    }

    fn make_binary_expr(
        &mut self,
        op: &str,
        left: SharedExpr,
        right: SharedExpr,
        result_ty: SharedType,
        span: Option<SourceSpan>,
    ) -> SharedExpr {
        if is_floating_type(left.ty()) || is_floating_type(right.ty()) || is_floating_type(&result_ty) {
            self.emit_unsupported(
                "floating_point",
                format!("floating-point binary operator `{op}` requires IEEE-754 extension"),
                span,
            );
            return self.fresh_unsupported_placeholder(result_ty);
        }

        let (domain, requires, outcomes) = binary_expr_domain_and_outcomes(
            op,
            left.ty(),
            &result_ty,
            self.options.signed_overflow_mode,
        );

        // Emit explicit `BinaryFits` assertion for C++ signed overflow UB on `+`, `-`, `*`.
        if self.options.emit_overflow_checks
            && matches!(op, "+" | "-" | "*")
            && matches!(domain.ty, SharedType::Integer { signed: true, .. })
            && domain.overflow != OverflowMode::Modulo2Bits
        {
            self.builder.push_stmt(CfgStmt::Assert {
                condition: Box::new(SharedExpr::BinaryFits {
                    operator: op.to_string(),
                    left: Box::new(left.clone()),
                    right: Box::new(right.clone()),
                    machine_type: domain.ty.clone(),
                    ty: SharedType::bool_type(),
                }),
                message: format!("signed `{op}` overflow check"),
                span: span.clone(),
            });
        }

        // Emit explicit non-zero divisor assertion for `/` and `%`.
        if self.options.emit_overflow_checks && matches!(op, "/" | "%") {
            let zero = SharedExpr::Literal {
                value: json!(0),
                ty: right.ty().clone(),
            };
            let nz_cond = SharedExpr::Binary {
                operator: "!=".to_string(),
                left: Box::new(right.clone()),
                right: Box::new(zero),
                ty: SharedType::bool_type(),
                domain: contracts_ir::ExprDomain {
                    arithmetic: contracts_ir::ArithmeticDomain::NonArithmetic,
                    ty: SharedType::bool_type(),
                    overflow: OverflowMode::NotApplicable,
                },
                requires: Vec::new(),
                outcomes: vec![contracts_ir::OutcomeKind::Normal],
            };
            self.builder.push_stmt(CfgStmt::Assert {
                condition: Box::new(nz_cond),
                message: format!("non-zero divisor check for `{op}`"),
                span,
            });
        }

        SharedExpr::Binary {
            operator: op.to_string(),
            left: Box::new(left),
            right: Box::new(right),
            ty: result_ty,
            domain,
            requires,
            outcomes,
        }
    }

    fn lower_expr(&mut self, node: &Value) -> SharedExpr {
        if let Some(handled) = self.try_lower_assert_pattern(node) {
            return handled;
        }
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = node
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let ty = self.node_type(node);
        let sp = self.span_of(node);

        match kind {
            "ParenExpr"
            | "ExprWithCleanups"
            | "MaterializeTemporaryExpr"
            | "CXXBindTemporaryExpr"
            | "SubstNonTypeTemplateParmExpr" => {
                if let Some(child) = inner.first() {
                    self.lower_expr(child)
                } else {
                    default_value_for_type(&ty)
                }
            }
            "ConstantExpr" => {
                if let Some(v) = extract_const_int_from_expr(node) {
                    return int_literal_expr(v, ty);
                }
                if let Some(child) = inner.first() {
                    self.lower_expr(child)
                } else {
                    default_value_for_type(&ty)
                }
            }
            "IntegerLiteral" => {
                let raw = node.get("value").and_then(Value::as_str).unwrap_or("0");
                let v = raw.parse::<i128>().unwrap_or(0);
                int_literal_expr(v, ty)
            }
            "CharacterLiteral" => {
                let v = node.get("value").and_then(Value::as_i64).unwrap_or(0) as i128;
                int_literal_expr(v, ty)
            }
            "CXXBoolLiteralExpr" => SharedExpr::Literal {
                value: json!(node.get("value").and_then(Value::as_bool).unwrap_or(false)),
                ty: SharedType::bool_type(),
            },
            "CXXNullPtrLiteralExpr" => SharedExpr::Literal {
                value: Value::Null,
                ty: SharedType::Pointer {
                    pointee: None,
                    is_const: true,
                    source_type: Some("std::nullptr_t".to_string()),
                },
            },
            "StringLiteral" => SharedExpr::Literal {
                value: json!(node.get("value").and_then(Value::as_str).unwrap_or("")),
                ty,
            },
            "ImplicitValueInitExpr" | "CXXDefaultInitExpr" => {
                if let Some(child) = inner.first() {
                    self.lower_expr(child)
                } else {
                    default_value_for_type(&ty)
                }
            }
            "CXXDefaultArgExpr" => {
                if let Some(child) = inner.first() {
                    self.lower_expr(child)
                } else {
                    default_value_for_type(&ty)
                }
            }
            "FloatingLiteral" => {
                self.emit_unsupported(
                    "floating_point",
                    "floating-point literal requires IEEE-754 extension",
                    Some(sp),
                );
                self.fresh_unsupported_placeholder(ty)
            }
            "CXXThisExpr" => SharedExpr::Parameter {
                name: "this".to_string(),
                ty: self.this_ty.clone().unwrap_or(ty),
            },
            "DeclRefExpr" => {
                // Enum constant -> exact integer literal.
                if let Some(rd) = node.get("referencedDecl") {
                    if rd.get("kind").and_then(Value::as_str) == Some("EnumConstantDecl") {
                        if let Some(v) = self.resolve_const_int(node) {
                            return int_literal_expr(v, ty);
                        }
                    }
                }
                let name = self
                    .resolve_decl_ref_name(node)
                    .unwrap_or_else(|| "__unknown_ref".to_string());
                if let Some((val, _)) = self.builder.read_var(&name) {
                    val
                } else {
                    SharedExpr::Parameter { name, ty }
                }
            }
            "ImplicitCastExpr" | "CStyleCastExpr" | "CXXStaticCastExpr" | "CXXFunctionalCastExpr"
            | "CXXConstCastExpr" => {
                let is_explicit = kind != "ImplicitCastExpr";
                let ck = node.get("castKind").and_then(Value::as_str).unwrap_or("");
                if matches!(ck, "BitCast" | "LValueBitCast") && !is_explicit {
                    // Implicit void* pointer decay (e.g. memcpy arguments) is safe to unwrap.
                    if let Some(child) = inner.first() {
                        return self.lower_expr(child);
                    }
                }
                if ck == "ToVoid" || matches!(ty, SharedType::Void { .. }) {
                    if let Some(child) = inner.first() {
                        let _ = self.lower_expr(child);
                    }
                    return default_value_for_type(&SharedType::Void {
                        source_type: Some("void".to_string()),
                    });
                }
                let Some(child) = inner.first() else {
                    return default_value_for_type(&ty);
                };
                if is_explicit && matches!(ck, "BitCast" | "LValueBitCast") {
                    let src_raw = node_desugared_type(child);
                    let dst_raw = node_desugared_type(node);
                    if is_strict_aliasing_ptr_cast(src_raw, dst_raw) {
                        let block = self.builder.current;
                        let stmt_index = self.builder.blocks[block.0 as usize].statements.len();
                        self.aliasing_casts.push(AliasingCastRecord {
                            src_type: src_raw.to_string(),
                            dst_type: dst_raw.to_string(),
                            block,
                            stmt_index,
                            span: Some(sp.clone()),
                        });
                    }
                }
                if matches!(
                    ck,
                    "LValueToRValue"
                        | "NoOp"
                        | "FunctionToPointerDecay"
                        | "ArrayToPointerDecay"
                        | "UncheckedDerivedToBase"
                        | "DerivedToBase"
                ) {
                    let sub = self.lower_expr(child);
                    return self.convert_expr(sub, &ty, is_explicit, Some(sp));
                }
                if ck == "NullToPointer" {
                    return SharedExpr::Literal {
                        value: Value::Null,
                        ty,
                    };
                }
                let sub = self.lower_expr(child);
                self.convert_expr(sub, &ty, is_explicit, Some(sp))
            }
            "CXXReinterpretCastExpr" => {
                self.emit_unsupported(
                    "reinterpret_cast",
                    "`reinterpret_cast` breaks type-safe aliasing and requires low-level byte model",
                    Some(sp),
                );
                self.fresh_unsupported_placeholder(ty)
            }
            "MemberExpr" => {
                let field = node.get("name").and_then(Value::as_str).unwrap_or("");
                if field.is_empty() || inner.is_empty() {
                    self.emit_unsupported(
                        "member_expr",
                        "MemberExpr missing field name or base",
                        Some(sp),
                    );
                    return self.fresh_unsupported_placeholder(ty);
                }
                let base = self.lower_expr(&inner[0]);
                let target = self.builder.fresh_ssa(&format!("fld_{field}"), ty.clone());
                self.builder.push_stmt(CfgStmt::FieldLoad {
                    target: target.clone(),
                    base: Box::new(base),
                    field: field.to_string(),
                    span: Some(sp),
                });
                SharedExpr::Parameter {
                    name: target.ssa_name(),
                    ty,
                }
            }
            "ArraySubscriptExpr" => {
                if inner.len() != 2 {
                    self.emit_unsupported(
                        "array_subscript",
                        "ArraySubscriptExpr missing base or index",
                        Some(sp),
                    );
                    return self.fresh_unsupported_placeholder(ty);
                }
                let base = self.lower_expr(&inner[0]);
                let index = self.lower_expr(&inner[1]);
                let target = self.builder.fresh_ssa("elem", ty.clone());
                self.builder.push_stmt(CfgStmt::IndexLoad {
                    target: target.clone(),
                    base: Box::new(base),
                    index: Box::new(index),
                    span: Some(sp),
                });
                SharedExpr::Parameter {
                    name: target.ssa_name(),
                    ty,
                }
            }
            "UnaryOperator" => self.lower_unary_op(node, inner, ty, sp),
            "BinaryOperator" | "CompoundAssignOperator" => self.lower_binary_op(node, inner, ty, sp),
            "ConditionalOperator" => self.lower_conditional_op(inner, ty, sp),
            "CallExpr" => self.lower_call_expr(node, inner, ty, sp),
            "CXXMemberCallExpr" => self.lower_member_call_expr(node, inner, ty, sp),
            "CXXOperatorCallExpr" => self.lower_operator_call_expr(node, inner, ty, sp),
            "CXXConstructExpr" => self.lower_construct_expr(node, inner, ty, sp),
            "InitListExpr" => self.lower_init_list_expr(inner, ty, sp),
            "CXXThrowExpr" => self.lower_throw_expr(inner, sp),
            "LambdaExpr" => self.lower_lambda_expr(node, inner, ty, sp),
            "CoawaitExpr" => self.lower_coawait_expr(inner, ty, sp),
            "UnaryExprOrTypeTraitExpr" => self.lower_sizeof_expr(node, inner, ty, sp),
            "VAArgExpr" => {
                self.emit_unsupported(
                    "va_arg",
                    "variadic `va_arg` cannot be lowered to typed CFG/SSA",
                    Some(sp),
                );
                self.fresh_unsupported_placeholder(ty)
            }
            "AddrLabelExpr" => {
                self.emit_unsupported(
                    "computed_goto",
                    "GNU label-address `&&label` cannot be lowered to structured CFG/SSA",
                    Some(sp),
                );
                self.fresh_unsupported_placeholder(ty)
            }
            "StmtExpr" => {
                self.emit_unsupported(
                    "gnu_stmt_expr",
                    "GNU statement-expression `({...})` requires statement-expression extension",
                    Some(sp),
                );
                self.fresh_unsupported_placeholder(ty)
            }
            "UnresolvedLookupExpr"
            | "DependentScopeDeclRefExpr"
            | "CXXDependentScopeMemberExpr"
            | "CXXUnresolvedConstructExpr"
            | "PackExpansionExpr" => {
                self.emit_unsupported(
                    "dependent_template_ast",
                    format!("uninstantiated template-dependent AST node `{kind}`"),
                    Some(sp),
                );
                self.fresh_unsupported_placeholder(ty)
            }
            _ => {
                self.emit_unsupported(
                    kind,
                    format!("unsupported C++ expression kind `{kind}`"),
                    Some(sp),
                );
                self.fresh_unsupported_placeholder(ty)
            }
        }
    }

    fn lower_unary_op(
        &mut self,
        node: &Value,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        let op = node.get("opcode").and_then(Value::as_str).unwrap_or("");
        if inner.len() != 1 {
            self.emit_unsupported("unary_op", format!("UnaryOperator `{op}` missing operand"), Some(sp));
            return self.fresh_unsupported_placeholder(ty);
        }
        match op {
            "__extension__" => self.lower_expr(&inner[0]),
            "++" | "--" => {
                let is_postfix = node.get("isPostfix").and_then(Value::as_bool) == Some(true);
                let place = self.lower_lvalue(&inner[0]);
                let old_val = self.load_place(&place, Some(sp.clone()));
                let one = int_literal_expr(1, old_val.ty().clone());
                let arith_op = if op == "++" { "+" } else { "-" };
                let new_val = self.make_binary_expr(
                    arith_op,
                    old_val.clone(),
                    one,
                    old_val.ty().clone(),
                    Some(sp.clone()),
                );
                self.store_place(place, new_val.clone(), Some(sp));
                if is_postfix { old_val } else { new_val }
            }
            "*" => {
                let ptr = self.lower_expr(&inner[0]);
                SharedExpr::Deref {
                    pointer: Box::new(ptr),
                    ty,
                }
            }
            "&" => {
                let target = self.lower_expr(&inner[0]);
                SharedExpr::Call {
                    target_id: "cpp::addr_of".to_string(),
                    args: vec![target],
                    ty,
                    may_throw: false,
                }
            }
            "!" => {
                let operand = self.lower_expr(&inner[0]);
                let b = self.ensure_bool(operand);
                SharedExpr::Unary {
                    operator: "!".to_string(),
                    operand: Box::new(b),
                    ty: SharedType::bool_type(),
                }
            }
            "-" | "+" | "~" => {
                let operand = self.lower_expr(&inner[0]);
                if is_floating_type(operand.ty()) || is_floating_type(&ty) {
                    self.emit_unsupported(
                        "floating_point",
                        format!("floating-point unary `{op}` requires IEEE-754 extension"),
                        Some(sp),
                    );
                    return self.fresh_unsupported_placeholder(ty);
                }
                SharedExpr::Unary {
                    operator: op.to_string(),
                    operand: Box::new(operand),
                    ty,
                }
            }
            _ => {
                self.emit_unsupported(
                    "unary_op",
                    format!("unsupported unary operator `{op}`"),
                    Some(sp),
                );
                self.fresh_unsupported_placeholder(ty)
            }
        }
    }

    fn lower_binary_op(
        &mut self,
        node: &Value,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        let op = node.get("opcode").and_then(Value::as_str).unwrap_or("");
        if inner.len() != 2 {
            self.emit_unsupported("binary_op", format!("BinaryOperator `{op}` missing operands"), Some(sp));
            return self.fresh_unsupported_placeholder(ty);
        }

        // Short-circuit `&&` and `||` lowered into explicit CFG branches + SSA phi.
        if op == "&&" || op == "||" {
            return self.lower_short_circuit(op, &inner[0], &inner[1], sp);
        }

        // Comma operator: evaluate LHS for side effects, return RHS.
        if op == "," {
            let _ = self.lower_expr(&inner[0]);
            return self.lower_expr(&inner[1]);
        }

        // Assignment and compound assignments (`=`, `+=`, `-=`, etc.).
        if matches!(
            op,
            "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" | "&=" | "|=" | "^="
        ) {
            let rhs = self.lower_expr(&inner[1]);
            let place = self.lower_lvalue(&inner[0]);
            let final_val = if op == "=" {
                rhs
            } else {
                let lhs_val = self.load_place(&place, Some(sp.clone()));
                let base_op = &op[..op.len() - 1];
                let lhs_ty = lhs_val.ty().clone();
                let rhs_conv = self.convert_expr(rhs, &lhs_ty, false, Some(sp.clone()));
                self.make_binary_expr(base_op, lhs_val, rhs_conv, lhs_ty, Some(sp.clone()))
            };
            self.store_place(place, final_val.clone(), Some(sp));
            return final_val;
        }

        let left = self.lower_expr(&inner[0]);
        let right = self.lower_expr(&inner[1]);
        if matches!(
            op,
            "+" | "-" | "*" | "/" | "%" | "<<" | ">>" | "&" | "|" | "^" | "==" | "!=" | "<"
                | "<=" | ">" | ">="
        ) {
            return self.make_binary_expr(op, left, right, ty, Some(sp));
        }

        self.emit_unsupported(
            "binary_op",
            format!("unsupported binary operator `{op}`"),
            Some(sp),
        );
        self.fresh_unsupported_placeholder(ty)
    }

    fn lower_short_circuit(
        &mut self,
        op: &str,
        lhs_node: &Value,
        rhs_node: &Value,
        sp: SourceSpan,
    ) -> SharedExpr {
        let lhs_raw = self.lower_expr(lhs_node);
        let lhs_bool = self.ensure_bool(lhs_raw);
        if self.builder.is_terminated() {
            return SharedExpr::Literal {
                value: json!(false),
                ty: SharedType::bool_type(),
            };
        }

        let lhs_end = self.builder.current;
        let lhs_ssa = self.builder.ssa.clone();
        let rhs_bb = self.builder.new_block();
        let merge_bb = self.builder.new_block();

        let (then_block, else_block, short_val) = if op == "&&" {
            (rhs_bb, merge_bb, false)
        } else {
            (merge_bb, rhs_bb, true)
        };

        self.builder.terminate(CfgTerminator::Branch {
            condition: Box::new(lhs_bool),
            then_block,
            else_block,
            span: Some(sp),
        });

        let mut merge_incoming = vec![(lhs_end, lhs_ssa.clone())];
        let mut phi_values = vec![(
            lhs_end,
            SharedExpr::Literal {
                value: json!(short_val),
                ty: SharedType::bool_type(),
            },
        )];

        self.builder.switch_to(rhs_bb);
        self.builder.ssa = lhs_ssa;
        let rhs_raw = self.lower_expr(rhs_node);
        let rhs_bool = self.ensure_bool(rhs_raw);
        if !self.builder.is_terminated() {
            let rhs_end = self.builder.current;
            let rhs_ssa = self.builder.ssa.clone();
            self.builder.terminate(CfgTerminator::Goto {
                target: merge_bb,
                span: None,
            });
            merge_incoming.push((rhs_end, rhs_ssa));
            phi_values.push((rhs_end, rhs_bool));
        }

        self.builder.switch_to(merge_bb);
        self.builder.merge_predecessors(merge_bb, &merge_incoming);
        self.builder
            .merge_value_phi(merge_bb, "__sc", SharedType::bool_type(), &phi_values)
            .unwrap_or(SharedExpr::Literal {
                value: json!(short_val),
                ty: SharedType::bool_type(),
            })
    }

    fn lower_conditional_op(
        &mut self,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        if inner.len() != 3 {
            self.emit_unsupported("conditional_op", "malformed ConditionalOperator", Some(sp));
            return self.fresh_unsupported_placeholder(ty);
        }
        let cond_raw = self.lower_expr(&inner[0]);
        let cond_bool = self.ensure_bool(cond_raw);
        if self.builder.is_terminated() {
            return default_value_for_type(&ty);
        }

        let pre_ssa = self.builder.ssa.clone();
        let then_bb = self.builder.new_block();
        let else_bb = self.builder.new_block();
        let merge_bb = self.builder.new_block();

        self.builder.terminate(CfgTerminator::Branch {
            condition: Box::new(cond_bool),
            then_block: then_bb,
            else_block: else_bb,
            span: Some(sp.clone()),
        });

        let mut merge_incoming = Vec::new();
        let mut phi_values = Vec::new();

        self.builder.switch_to(then_bb);
        self.builder.ssa = pre_ssa.clone();
        let then_val = self.lower_expr(&inner[1]);
        if !self.builder.is_terminated() {
            let then_conv = self.convert_expr(then_val, &ty, false, Some(sp.clone()));
            let end_bb = self.builder.current;
            let end_ssa = self.builder.ssa.clone();
            self.builder.terminate(CfgTerminator::Goto {
                target: merge_bb,
                span: None,
            });
            merge_incoming.push((end_bb, end_ssa));
            phi_values.push((end_bb, then_conv));
        }

        self.builder.switch_to(else_bb);
        self.builder.ssa = pre_ssa;
        let else_val = self.lower_expr(&inner[2]);
        if !self.builder.is_terminated() {
            let else_conv = self.convert_expr(else_val, &ty, false, Some(sp));
            let end_bb = self.builder.current;
            let end_ssa = self.builder.ssa.clone();
            self.builder.terminate(CfgTerminator::Goto {
                target: merge_bb,
                span: None,
            });
            merge_incoming.push((end_bb, end_ssa));
            phi_values.push((end_bb, else_conv));
        }

        self.builder.switch_to(merge_bb);
        if !self.builder.merge_predecessors(merge_bb, &merge_incoming) {
            self.builder
                .terminate(CfgTerminator::Unreachable { span: None });
            return default_value_for_type(&ty);
        }

        if matches!(ty, SharedType::Void { .. }) {
            return default_value_for_type(&ty);
        }
        self.builder
            .merge_value_phi(merge_bb, "__tern", ty.clone(), &phi_values)
            .unwrap_or_else(|| default_value_for_type(&ty))
    }

    fn lower_call_expr(
        &mut self,
        _node: &Value,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        if inner.is_empty() {
            self.emit_unsupported("call_expr", "CallExpr missing callee", Some(sp));
            return self.fresh_unsupported_placeholder(ty);
        }
        let callee_node = unwrap_transparent_wrappers(&inner[0]);
        let arg_nodes = &inner[1..];

        let (callee_symbol, callee_short, callee_mangled, sig_noexcept) =
            self.resolve_call_target(callee_node);

        // 1. Lower `memcpy` / `memmove` / `__builtin_memcpy` / `__builtin_memmove` -> `CfgStmt::SliceCopy`.
        if matches!(
            callee_short.as_str(),
            "memcpy" | "memmove" | "__builtin_memcpy" | "__builtin_memmove"
        ) && arg_nodes.len() == 3
        {
            let (dst, dst_offset) = self.lower_ptr_and_offset(&arg_nodes[0]);
            let (src, src_offset) = self.lower_ptr_and_offset(&arg_nodes[1]);
            let len = self.lower_expr(&arg_nodes[2]);
            self.builder.push_stmt(CfgStmt::SliceCopy {
                dst: Box::new(dst.clone()),
                dst_offset: Box::new(dst_offset),
                src: Box::new(src),
                src_offset: Box::new(src_offset),
                len: Box::new(len),
                span: Some(sp),
            });
            return dst;
        }

        // 2. Detect free-function C++11/GCC atomic intrinsics (`std::atomic_load_explicit`, `__atomic_*`).
        if let Some(atomic_op) = classify_free_atomic_call(&callee_short) {
            return self.lower_atomic_call(
                atomic_op,
                None,
                arg_nodes,
                ty,
                sp,
            );
        }

        // 3. Standard modular function call with contract lookup and unwind edge.
        let mut args = Vec::with_capacity(arg_nodes.len());
        let is_sync_algo = is_known_sync_higher_order_call(&callee_short);
        for a in arg_nodes {
            let lowered = self.lower_expr(a);
            if !is_sync_algo {
                self.mark_lambda_escaped(&lowered, &callee_symbol);
            }
            args.push(lowered);
        }

        let spec = self.lookup_callee_spec(&callee_symbol, &callee_short, &callee_mangled);
        let is_noexcept = spec
            .and_then(|s| s.is_noexcept)
            .unwrap_or(sig_noexcept || is_known_noexcept_symbol(&callee_short));

        self.emit_modular_call(callee_symbol, spec, args, ty, is_noexcept, sp)
    }

    fn lower_member_call_expr(
        &mut self,
        _node: &Value,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        if inner.is_empty() {
            self.emit_unsupported("member_call", "CXXMemberCallExpr missing callee", Some(sp));
            return self.fresh_unsupported_placeholder(ty);
        }
        let callee = &inner[0];
        let arg_nodes = &inner[1..];
        let method_name = callee
            .get("name")
            .and_then(Value::as_str)
            .unwrap_or("unknown_method");
        let receiver_node = callee
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first());

        // Check for `std::atomic` / `std::__atomic_base` member calls!
        if let Some(recv) = receiver_node {
            let recv_w = node_written_type(recv);
            let recv_d = node_desugared_type(recv);
            if is_atomic_type_str(recv_w) || is_atomic_type_str(recv_d) {
                if let Some(op) = classify_member_atomic_op(method_name) {
                    return self.lower_atomic_call(op, Some(recv), arg_nodes, ty, sp);
                }
            }
        }

        // Resolve receiver & qualified method name.
        let mut args = Vec::with_capacity(arg_nodes.len() + 1);
        let mut owner_name = String::new();
        let mut receiver_canon: Option<String> = None;
        if let Some(recv) = receiver_node {
            let recv_ty = self.node_type(recv);
            owner_name = extract_record_name_from_type(&recv_ty)
                .unwrap_or_else(|| strip_type_qualifiers_and_elaboration(node_written_type(recv)).to_string());
            receiver_canon = self.extract_expr_container_name(recv);
            let recv_expr = self.lower_expr(recv);

            // Recognize `.size()` / `.length()` on collections without side effects or contracts -> `SliceLen`.
            if arg_nodes.is_empty()
                && matches!(method_name, "size" | "length")
                && matches!(recv_ty, SharedType::Collection { .. })
                && self
                    .lookup_callee_spec(&format!("{owner_name}::{method_name}"), method_name, "")
                    .is_none()
            {
                return SharedExpr::SliceLen {
                    expr: Box::new(recv_expr),
                    ty,
                };
            }
            args.push(recv_expr);
        }
        let is_sync_member = method_name == "operator()"
            || is_known_sync_higher_order_call(method_name);
        for a in arg_nodes {
            let lowered = self.lower_expr(a);
            if !is_sync_member {
                self.mark_lambda_escaped(&lowered, method_name);
            }
            args.push(lowered);
        }

        // Record potentially-reallocating container mutations for VC-5 invalidation checks.
        if is_reallocating_container_method(method_name) {
            if let Some(container) = receiver_canon {
                let block = self.builder.current;
                let stmt_index = self.builder.blocks[block.0 as usize].statements.len();
                self.container_mutations.push(ContainerMutationRecord {
                    container,
                    method: method_name.to_string(),
                    block,
                    stmt_index,
                    span: Some(sp.clone()),
                });
            }
        }

        let (callee_symbol, callee_mangled, sig_noexcept) =
            if let Some(md_id) = callee.get("referencedMemberDecl").and_then(Value::as_str) {
                if let Some(meta) = self.type_index.functions_by_id.get(md_id) {
                    (
                        meta.qualified_name.clone(),
                        meta.mangled_name.clone(),
                        meta.is_noexcept,
                    )
                } else {
                    let sym = if owner_name.is_empty() {
                        method_name.to_string()
                    } else {
                        format!("{owner_name}::{method_name}")
                    };
                    (sym, String::new(), false)
                }
            } else {
                let sym = if owner_name.is_empty() {
                    method_name.to_string()
                } else {
                    format!("{owner_name}::{method_name}")
                };
                (sym, String::new(), false)
            };

        let spec = self.lookup_callee_spec(&callee_symbol, method_name, &callee_mangled);
        let is_noexcept = spec
            .and_then(|s| s.is_noexcept)
            .unwrap_or(sig_noexcept);

        self.emit_modular_call(callee_symbol, spec, args, ty, is_noexcept, sp)
    }

    fn lower_operator_call_expr(
        &mut self,
        _node: &Value,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        if inner.is_empty() {
            self.emit_unsupported("operator_call", "CXXOperatorCallExpr missing callee", Some(sp));
            return self.fresh_unsupported_placeholder(ty);
        }
        let op_name = extract_operator_call_name(inner).unwrap_or_else(|| "operator".to_string());

        // `v[i]` lowered directly to `CfgStmt::IndexLoad`.
        if op_name == "operator[]" && inner.len() >= 3 {
            let base = self.lower_expr(&inner[1]);
            let index = self.lower_expr(&inner[2]);
            let target = self.builder.fresh_ssa("elem", ty.clone());
            self.builder.push_stmt(CfgStmt::IndexLoad {
                target: target.clone(),
                base: Box::new(base),
                index: Box::new(index),
                span: Some(sp),
            });
            return SharedExpr::Parameter {
                name: target.ssa_name(),
                ty,
            };
        }

        let callee_node = unwrap_transparent_wrappers(&inner[0]);
        let (callee_symbol, callee_short, callee_mangled, sig_noexcept) =
            self.resolve_call_target(callee_node);
        let mut args = Vec::with_capacity(inner.len() - 1);
        for a in &inner[1..] {
            args.push(self.lower_expr(a));
        }
        let spec = self.lookup_callee_spec(&callee_symbol, &callee_short, &callee_mangled);
        let is_noexcept = spec
            .and_then(|s| s.is_noexcept)
            .unwrap_or(sig_noexcept);

        self.emit_modular_call(callee_symbol, spec, args, ty, is_noexcept, sp)
    }

    fn lower_construct_expr(
        &mut self,
        node: &Value,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        let mut args = Vec::with_capacity(inner.len());
        for a in inner {
            args.push(self.lower_expr(a));
        }
        let rec_name = extract_record_name_from_type(&ty)
            .unwrap_or_else(|| strip_type_qualifiers_and_elaboration(node_written_type(node)).to_string());
        let callee_symbol = if rec_name.is_empty() {
            "ctor".to_string()
        } else {
            format!("{rec_name}::{rec_name}")
        };
        let spec = self.lookup_callee_spec(&callee_symbol, &rec_name, "");
        let is_noexcept = spec.and_then(|s| s.is_noexcept).unwrap_or(true);
        self.emit_modular_call(callee_symbol, spec, args, ty, is_noexcept, sp)
    }

    fn lower_init_list_expr(
        &mut self,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        if inner.len() == 1 && matches!(ty, SharedType::Integer { .. } | SharedType::Bool { .. }) {
            let v = self.lower_expr(&inner[0]);
            return self.convert_expr(v, &ty, false, Some(sp));
        }
        let mut args = Vec::with_capacity(inner.len());
        for a in inner {
            args.push(self.lower_expr(a));
        }
        let target_name = extract_record_name_from_type(&ty).unwrap_or_else(|| "aggregate".into());
        let target = self.builder.fresh_ssa("init", ty.clone());
        self.builder.push_stmt(CfgStmt::Call {
            callee_symbol: format!("cpp::init_list<{target_name}>"),
            callee_id: Some("cpp:init_list".to_string()),
            args,
            result_binding: Some(target.clone()),
            callee_requires: Vec::new(),
            callee_ensures: Vec::new(),
            callee_modifies: Vec::new(),
            unwind: None,
            span: Some(sp),
        });
        SharedExpr::Parameter {
            name: target.ssa_name(),
            ty,
        }
    }

    fn lower_atomic_call(
        &mut self,
        op: &str,
        receiver_node: Option<&Value>,
        arg_nodes: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        let mut args = Vec::new();
        if let Some(recv) = receiver_node {
            // Unwrap ImplicitCastExpr(UncheckedDerivedToBase) so receiver keeps `std::atomic<T>*`.
            let clean_recv = unwrap_atomic_receiver(recv);
            args.push(self.lower_expr(clean_recv));
        }

        let mut orderings = Vec::new();
        for arg in arg_nodes {
            if let Some(ord) = extract_memory_ordering(arg) {
                orderings.push(ord);
            } else if arg.get("kind").and_then(Value::as_str) == Some("CXXDefaultArgExpr") {
                if node_written_type(arg).contains("memory_order") {
                    orderings.push("memory_order_seq_cst".to_string());
                } else {
                    args.push(self.lower_expr(arg));
                }
            } else {
                args.push(self.lower_expr(arg));
            }
        }
        let ordering = orderings
            .first()
            .cloned()
            .unwrap_or_else(|| "memory_order_seq_cst".to_string());
        let failure_ordering = orderings.get(1).cloned();

        let is_void = matches!(ty, SharedType::Void { .. });
        let result_binding = if is_void {
            None
        } else {
            Some(self.builder.fresh_ssa(&format!("atomic_{op}"), ty.clone()))
        };

        let block = self.builder.current;
        let stmt_index = self.builder.push_stmt(CfgStmt::Call {
            callee_symbol: format!("std::atomic::{op}"),
            callee_id: Some(format!("cpp:atomic:{op}:{ordering}")),
            args,
            result_binding: result_binding.clone(),
            callee_requires: Vec::new(),
            callee_ensures: Vec::new(),
            callee_modifies: Vec::new(),
            unwind: None,
            span: Some(sp.clone()),
        });

        self.atomic_ops.push(AtomicOpRecord {
            block,
            stmt_index,
            op: op.to_string(),
            ordering,
            failure_ordering,
            span: Some(sp),
        });

        match result_binding {
            Some(rb) => SharedExpr::Parameter {
                name: rb.ssa_name(),
                ty,
            },
            None => default_value_for_type(&ty),
        }
    }

    fn lower_throw_expr(&mut self, inner: &[Value], sp: SourceSpan) -> SharedExpr {
        let (value, exception_type) = if let Some(expr_node) = inner.first() {
            let v = self.lower_expr(expr_node);
            let et = node_written_type(expr_node).trim();
            let et_opt = if et.is_empty() {
                None
            } else {
                Some(et.to_string())
            };
            (Some(Box::new(v)), et_opt)
        } else {
            // Bare `throw;` (rethrow active exception).
            (None, None)
        };
        let unwind = self.build_unwind_edge(exception_type.clone(), Vec::new(), Some(sp.clone()));
        self.builder.terminate(CfgTerminator::Throw {
            value,
            exception_type,
            unwind: Some(unwind),
            span: Some(sp),
        });
        default_value_for_type(&SharedType::Void {
            source_type: Some("void".to_string()),
        })
    }

    fn lower_lambda_expr(
        &mut self,
        node: &Value,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        // Clang AST `LambdaExpr` inner:
        // [0]: implicit CXXRecordDecl (fields = captures in order, plus operator())
        // [1..len-1]: capture initializer expressions (DeclRefExpr / CXXThisExpr)
        // [len-1]: duplicate CompoundStmt body
        let mut field_types = Vec::new();
        let mut mangled = String::new();
        if let Some(rec) = inner.first() {
            if let Some(rec_inner) = rec.get("inner").and_then(Value::as_array) {
                for item in rec_inner {
                    match item.get("kind").and_then(Value::as_str) {
                        Some("FieldDecl") => {
                            field_types.push(node_written_type(item).to_string());
                        }
                        Some("CXXMethodDecl")
                            if item.get("name").and_then(Value::as_str) == Some("operator()") =>
                        {
                            if let Some(m) = item.get("mangledName").and_then(Value::as_str) {
                                mangled = m.to_string();
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let cap_inits = if inner.len() >= 2 {
            &inner[1..inner.len() - 1]
        } else {
            &[]
        };

        let mut captures = Vec::new();
        let mut capture_args = Vec::new();
        let mut captures_this = false;
        let mut captures_by_ref = false;

        for (ci, init) in cap_inits.iter().enumerate() {
            let ftype = field_types.get(ci).cloned().unwrap_or_default();
            let clean_init = unwrap_transparent_wrappers(init);
            let ikind = clean_init.get("kind").and_then(Value::as_str).unwrap_or("");

            let (name, mode) = if ikind == "CXXThisExpr" {
                captures_this = true;
                ("this".to_string(), "this-pointer".to_string())
            } else if ikind == "UnaryOperator"
                && clean_init.get("opcode").and_then(Value::as_str) == Some("*")
                && clean_init
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                    .is_some_and(|c| c.get("kind").and_then(Value::as_str) == Some("CXXThisExpr"))
            {
                captures_this = true;
                ("*this".to_string(), "this-copy".to_string())
            } else {
                let vname = self
                    .resolve_decl_ref_name(clean_init)
                    .unwrap_or_else(|| format!("capture_{ci}"));
                let is_ref = ftype.trim().ends_with('&');
                if is_ref {
                    captures_by_ref = true;
                }
                let mode = if is_ref { "by-ref" } else { "by-value" };
                (vname, mode.to_string())
            };

            let lowered = self.lower_expr(init);
            capture_args.push(lowered);
            captures.push(LambdaCaptureEntry {
                name,
                mode,
                captured_type: if ftype.is_empty() {
                    node_written_type(init).to_string()
                } else {
                    ftype
                },
            });
        }

        let target = self.builder.fresh_ssa("lambda", ty.clone());
        let block = self.builder.current;
        let callee_id = if mangled.is_empty() {
            let loc_id = node.get("id").and_then(Value::as_str).unwrap_or("anon");
            format!("cpp:lambda:{loc_id}")
        } else {
            format!("cpp:lambda:{mangled}")
        };
        let stmt_index = self.builder.push_stmt(CfgStmt::Call {
            callee_symbol: "cpp::lambda_capture".to_string(),
            callee_id: Some(callee_id),
            args: capture_args,
            result_binding: Some(target.clone()),
            callee_requires: Vec::new(),
            callee_ensures: Vec::new(),
            callee_modifies: Vec::new(),
            unwind: None,
            span: Some(sp.clone()),
        });

        let has_ownership_guard = captures.iter().any(|c| {
            c.mode == "by-value" && {
                let lower_name = c.name.to_ascii_lowercase();
                let lower_ty = c.captured_type.to_ascii_lowercase();
                lower_name.contains("guard")
                    || lower_name.contains("keep")
                    || lower_name.contains("hold")
                    || lower_name.contains("alive")
                    || lower_name.contains("owner")
                    || lower_name.contains("shared")
                    || lower_name.contains("pin")
                    || lower_ty.contains("shared_ptr")
                    || lower_ty.contains("unique_ptr")
                    || lower_ty.contains("holder")
                    || lower_ty.contains("guard")
                    || lower_ty.contains("keep_alive")
            }
        });

        let lambda_idx = self.lambda_captures.len();
        self.lambda_captures.push(LambdaCaptureRecord {
            block,
            stmt_index,
            captures_this,
            captures_by_ref,
            captures,
            escapes_scope: false,
            target_call: None,
            has_ownership_guard,
            span: Some(sp),
        });
        self.lambda_ssa_to_idx
            .insert(target.ssa_name(), lambda_idx);

        SharedExpr::Parameter {
            name: target.ssa_name(),
            ty,
        }
    }

    fn mark_lambda_escaped(&mut self, expr: &SharedExpr, target: &str) {
        if let SharedExpr::Parameter { name, .. } = expr {
            let idx = self
                .lambda_ssa_to_idx
                .get(name)
                .or_else(|| self.lambda_var_to_idx.get(name))
                .copied();
            if let Some(i) = idx {
                if let Some(rec) = self.lambda_captures.get_mut(i) {
                    rec.escapes_scope = true;
                    if rec.target_call.is_none() {
                        rec.target_call = Some(target.to_string());
                    }
                }
            }
        }
    }

    fn find_enum_type_of_expr(&self, node: &Value) -> Option<(String, Vec<(String, i128)>)> {
        let mut cur = node;
        loop {
            let w = node_written_type(cur);
            let d = node_desugared_type(cur);
            if let Some((ename, members)) = self.type_index.lookup_enum_members(w, d) {
                return Some((ename, members.to_vec()));
            }
            let kind = cur.get("kind").and_then(Value::as_str).unwrap_or("");
            if matches!(
                kind,
                "ImplicitCastExpr" | "ParenExpr" | "ExprWithCleanups" | "MaterializeTemporaryExpr"
            ) {
                if let Some(first) = cur
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                {
                    cur = first;
                    continue;
                }
            }
            return None;
        }
    }

    fn extract_container_ref_source(&self, node: &Value) -> Option<String> {
        let cur = unwrap_transparent_wrappers(node);
        let kind = cur.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = cur
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        match kind {
            "ArraySubscriptExpr" if !inner.is_empty() => self.extract_expr_container_name(&inner[0]),
            "CXXOperatorCallExpr" if inner.len() >= 2 => {
                if extract_operator_call_name(inner).as_deref() == Some("operator[]") {
                    self.extract_expr_container_name(&inner[1])
                } else {
                    None
                }
            }
            "CXXMemberCallExpr" if !inner.is_empty() => {
                let mname = inner[0].get("name").and_then(Value::as_str).unwrap_or("");
                if matches!(
                    mname,
                    "front" | "back" | "at" | "begin" | "cbegin" | "end" | "cend" | "data"
                ) {
                    let recv = inner[0]
                        .get("inner")
                        .and_then(Value::as_array)
                        .and_then(|a| a.first())?;
                    self.extract_expr_container_name(recv)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn extract_expr_container_name(&self, node: &Value) -> Option<String> {
        let cur = unwrap_transparent_wrappers(node);
        let kind = cur.get("kind").and_then(Value::as_str).unwrap_or("");
        match kind {
            "DeclRefExpr" => self.resolve_decl_ref_name(cur),
            "MemberExpr" => {
                let field = cur.get("name").and_then(Value::as_str)?;
                let base = cur
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())?;
                let base_unw = unwrap_transparent_wrappers(base);
                if base_unw.get("kind").and_then(Value::as_str) == Some("CXXThisExpr") {
                    Some(format!("self.{field}"))
                } else if let Some(bname) = self.extract_expr_container_name(base_unw) {
                    Some(format!("{bname}.{field}"))
                } else {
                    Some(field.to_string())
                }
            }
            _ => None,
        }
    }

    fn lower_coawait_expr(&mut self, inner: &[Value], ty: SharedType, sp: SourceSpan) -> SharedExpr {
        self.is_coroutine = true;
        let (awaited_expr, awaited_type) = if let Some(operand) = inner.first() {
            let wt = node_written_type(operand).to_string();
            (self.lower_expr(operand), wt)
        } else {
            (
                default_value_for_type(&SharedType::Opaque {
                    source_type: "awaitable".to_string(),
                }),
                "awaitable".to_string(),
            )
        };

        // Snapshot any active reference/`this` captures in lambdas seen before this suspension point.
        let mut active_ref_captures = Vec::new();
        for lc in &self.lambda_captures {
            if lc.captures_this {
                active_ref_captures.push("this".to_string());
            }
            for cap in &lc.captures {
                if cap.mode == "by-ref" {
                    active_ref_captures.push(cap.name.clone());
                }
            }
        }
        active_ref_captures.sort();
        active_ref_captures.dedup();

        let is_void = matches!(ty, SharedType::Void { .. });
        let result_binding = if is_void {
            None
        } else {
            Some(self.builder.fresh_ssa("coawait", ty.clone()))
        };
        let unwind = Some(self.build_unwind_edge(None, Vec::new(), Some(sp.clone())));
        let block = self.builder.current;
        let stmt_index = self.builder.push_stmt(CfgStmt::Call {
            callee_symbol: "cpp::co_await".to_string(),
            callee_id: Some("cpp:co_await".to_string()),
            args: vec![awaited_expr],
            result_binding: result_binding.clone(),
            callee_requires: Vec::new(),
            callee_ensures: Vec::new(),
            callee_modifies: Vec::new(),
            unwind,
            span: Some(sp.clone()),
        });

        self.coawait_sites.push(CoawaitSiteRecord {
            block,
            stmt_index,
            awaited_type,
            active_ref_captures,
            span: Some(sp),
        });

        match result_binding {
            Some(rb) => SharedExpr::Parameter {
                name: rb.ssa_name(),
                ty,
            },
            None => default_value_for_type(&ty),
        }
    }

    fn lower_sizeof_expr(
        &mut self,
        node: &Value,
        inner: &[Value],
        ty: SharedType,
        sp: SourceSpan,
    ) -> SharedExpr {
        let name = node.get("name").and_then(Value::as_str).unwrap_or("");
        if name != "sizeof" {
            self.emit_unsupported(
                "type_trait_expr",
                format!("unsupported UnaryExprOrTypeTraitExpr `{name}`"),
                Some(sp),
            );
            return self.fresh_unsupported_placeholder(ty);
        }
        let target_ty = if let Some(arg_ty) = node.get("argType") {
            let w = arg_ty.get("qualType").and_then(Value::as_str).unwrap_or("");
            let d = arg_ty
                .get("desugaredQualType")
                .and_then(Value::as_str)
                .unwrap_or(w);
            parse_cpp_type_to_shared(w, d, self.type_index)
        } else if let Some(expr) = inner.first() {
            self.node_type(expr)
        } else {
            SharedType::Opaque {
                source_type: "unknown".to_string(),
            }
        };
        SharedExpr::SizeOf {
            target_type: target_ty,
            ty,
        }
    }

    fn lower_ptr_and_offset(&mut self, node: &Value) -> (SharedExpr, SharedExpr) {
        let u64_ty = SharedType::integer(64, false, Some("size_t".into()));
        let zero = SharedExpr::Literal {
            value: json!(0),
            ty: u64_ty.clone(),
        };
        let unwrapped = unwrap_ptr_casts(node);
        if unwrapped.get("kind").and_then(Value::as_str) == Some("BinaryOperator")
            && unwrapped.get("opcode").and_then(Value::as_str) == Some("+")
        {
            if let Some(inner) = unwrapped.get("inner").and_then(Value::as_array) {
                if inner.len() == 2 {
                    let base = self.lower_expr(&inner[0]);
                    let off = self.lower_expr(&inner[1]);
                    return (base, off);
                }
            }
        }
        let ptr = self.lower_expr(unwrapped);
        (ptr, zero)
    }

    fn resolve_call_target(&self, callee_node: &Value) -> (String, String, String, bool) {
        if let Some(rd) = callee_node.get("referencedDecl") {
            let jid = rd.get("id").and_then(Value::as_str).unwrap_or("");
            let short = rd
                .get("name")
                .and_then(Value::as_str)
                .unwrap_or("unknown")
                .to_string();
            let rd_sig = node_desugared_type(rd);
            if let Some(meta) = self.type_index.functions_by_id.get(jid) {
                return (
                    meta.qualified_name.clone(),
                    meta.short_name.clone(),
                    meta.mangled_name.clone(),
                    meta.is_noexcept || is_noexcept_signature(rd_sig),
                );
            }
            let mangled = rd
                .get("mangledName")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            return (
                short.clone(),
                short,
                mangled,
                is_noexcept_signature(rd_sig),
            );
        }
        let name = callee_node
            .get("name")
            .and_then(Value::as_str)
            .unwrap_or("indirect_call")
            .to_string();
        (name.clone(), name, String::new(), false)
    }

    fn lookup_callee_spec(
        &self,
        qualified: &str,
        short: &str,
        mangled: &str,
    ) -> Option<&'a CalleeContractSpec> {
        self.options
            .callee_contracts
            .get(qualified)
            .or_else(|| {
                if !mangled.is_empty() {
                    self.options.callee_contracts.get(mangled)
                } else {
                    None
                }
            })
            .or_else(|| self.options.callee_contracts.get(short))
    }

    fn emit_modular_call(
        &mut self,
        callee_symbol: String,
        spec: Option<&CalleeContractSpec>,
        args: Vec<SharedExpr>,
        ty: SharedType,
        is_noexcept: bool,
        sp: SourceSpan,
    ) -> SharedExpr {
        let is_void = matches!(ty, SharedType::Void { .. });
        let result_binding = if is_void {
            None
        } else {
            Some(self.builder.fresh_ssa("call_res", ty.clone()))
        };
        let (callee_id, callee_requires, callee_ensures, callee_modifies, callee_eot) =
            if let Some(s) = spec {
                (
                    s.callee_id.clone(),
                    s.contract.requires.clone(),
                    s.contract.ensures.clone(),
                    s.contract.modifies.clone(),
                    s.contract.ensures_on_throw.clone(),
                )
            } else {
                (None, Vec::new(), Vec::new(), Vec::new(), Vec::new())
            };

        let unwind = if is_noexcept {
            None
        } else {
            Some(self.build_unwind_edge(None, callee_eot, Some(sp.clone())))
        };

        self.builder.push_stmt(CfgStmt::Call {
            callee_symbol,
            callee_id,
            args,
            result_binding: result_binding.clone(),
            callee_requires,
            callee_ensures,
            callee_modifies,
            unwind,
            span: Some(sp),
        });

        match result_binding {
            Some(rb) => SharedExpr::Parameter {
                name: rb.ssa_name(),
                ty,
            },
            None => default_value_for_type(&ty),
        }
    }
}

/// Walk the Clang AST JSON and collect all non-implicit defined functions,
/// methods, constructors, and destructors belonging to `source_file`.
pub(super) fn collect_cfg_functions<'a>(
    ast: &'a Value,
    source_file: &str,
    locations: &ExpandedAstLocations,
) -> Result<Vec<CollectedCfgFn<'a>>, CppFrontendError> {
    let mut out = Vec::new();
    let mut ns = Vec::new();
    collect_walk(ast, source_file, locations, &mut ns, None, false, &mut out)?;
    Ok(out)
}

fn collect_walk<'a>(
    node: &'a Value,
    source_file: &str,
    locations: &ExpandedAstLocations,
    ns: &mut Vec<String>,
    owner_record: Option<&str>,
    in_extern_c: bool,
    out: &mut Vec<CollectedCfgFn<'a>>,
) -> Result<(), CppFrontendError> {
    if let Some(arr) = node.as_array() {
        for item in arr {
            collect_walk(item, source_file, locations, ns, owner_record, in_extern_c, out)?;
        }
        return Ok(());
    }
    let Some(obj) = node.as_object() else {
        return Ok(());
    };
    let kind = obj.get("kind").and_then(Value::as_str).unwrap_or("");
    let inner = obj
        .get("inner")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    match kind {
        "LinkageSpecDecl" => {
            let lang = obj.get("language").and_then(Value::as_str).unwrap_or("");
            let next_extern_c = in_extern_c || lang == "C";
            for child in inner {
                collect_walk(
                    child,
                    source_file,
                    locations,
                    ns,
                    owner_record,
                    next_extern_c,
                    out,
                )?;
            }
            return Ok(());
        }
        "NamespaceDecl" => {
            let pushed = match obj.get("name").and_then(Value::as_str) {
                Some(n) if !n.is_empty() => {
                    ns.push(n.to_string());
                    true
                }
                _ => false,
            };
            for child in inner {
                collect_walk(child, source_file, locations, ns, owner_record, in_extern_c, out)?;
            }
            if pushed {
                ns.pop();
            }
            return Ok(());
        }
        "CXXRecordDecl" | "ClassTemplateSpecializationDecl" => {
            if obj.get("isImplicit").and_then(Value::as_bool) == Some(true) {
                return Ok(());
            }
            let rname = obj.get("name").and_then(Value::as_str).unwrap_or("");
            if rname.is_empty() {
                return Ok(());
            }
            let qualified = if ns.is_empty() {
                rname.to_string()
            } else {
                format!("{}::{rname}", ns.join("::"))
            };
            ns.push(rname.to_string());
            for child in inner {
                collect_walk(
                    child,
                    source_file,
                    locations,
                    ns,
                    Some(&qualified),
                    in_extern_c,
                    out,
                )?;
            }
            ns.pop();
            return Ok(());
        }
        "FunctionDecl" | "CXXMethodDecl" | "CXXConstructorDecl" | "CXXDestructorDecl" => {
            if obj.get("isImplicit").and_then(Value::as_bool) == Some(true) {
                return Ok(());
            }
            let jid = obj.get("id").and_then(Value::as_str).unwrap_or("");
            let file_matches = source_file.is_empty()
                || locations
                    .spans
                    .get(jid)
                    .is_some_and(|sp| sp.begin.file == source_file);
            if !file_matches {
                return Ok(());
            }
            let has_body = inner.iter().any(|c| {
                matches!(
                    c.get("kind").and_then(Value::as_str),
                    Some("CompoundStmt" | "CoroutineBodyStmt" | "CXXTryStmt")
                )
            });
            if !has_body {
                return Ok(());
            }
            let short_name = obj.get("name").and_then(Value::as_str).unwrap_or("").to_string();
            if short_name.is_empty() {
                return Ok(());
            }
            let qualified_name = if ns.is_empty() {
                short_name.clone()
            } else {
                format!("{}::{short_name}", ns.join("::"))
            };
            let mangled_name = obj
                .get("mangledName")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let written_sig = node_written_type(node).to_string();
            let desugared_sig = node_desugared_type(node).to_string();
            let key_hash = canonical_json_sha256(&(&qualified_name, &mangled_name, &desugared_sig))?;
            let canonical_id = format!("clang:{key_hash}");
            let is_static_method =
                obj.get("storageClass").and_then(Value::as_str) == Some("static");
            let is_const_method = written_sig.contains(") const") || desugared_sig.contains(") const");
            let is_rvalue_param = inner.iter().any(|c| {
                c.get("kind").and_then(Value::as_str) == Some("ParmVarDecl")
                    && node_desugared_type(c).trim().ends_with("&&")
            });
            let function_kind = match kind {
                "CXXDestructorDecl" => "dtor",
                "CXXConstructorDecl" => {
                    if is_rvalue_param {
                        "move_ctor"
                    } else {
                        "ctor"
                    }
                }
                "CXXMethodDecl" => {
                    if short_name == "operator=" && is_rvalue_param {
                        "move_assign"
                    } else {
                        "method"
                    }
                }
                _ => "function",
            }
            .to_string();

            out.push(CollectedCfgFn {
                json_id: jid.to_string(),
                canonical_id,
                qualified_name,
                short_name,
                mangled_name,
                written_sig,
                desugared_sig,
                kind: kind.to_string(),
                owner_record: owner_record.map(ToString::to_string),
                is_static_method,
                is_const_method,
                is_extern_c: in_extern_c,
                function_kind,
                is_uninstantiated_template: false,
                node,
            });
            return Ok(());
        }
        "FunctionTemplateDecl" => {
            // Collect concrete specializations if present; if none exist in this TU,
            // collect the uninstantiated primary template marked fail-closed.
            let mut specs = Vec::new();
            let mut primary = None;
            for child in inner {
                if child.get("kind").and_then(Value::as_str) == Some("FunctionDecl") {
                    if child.get("mangledName").is_some() {
                        specs.push(child);
                    } else if primary.is_none() {
                        primary = Some(child);
                    }
                }
            }
            if !specs.is_empty() {
                for spec in specs {
                    collect_walk(
                        spec,
                        source_file,
                        locations,
                        ns,
                        owner_record,
                        in_extern_c,
                        out,
                    )?;
                }
            } else if let Some(prim) = primary {
                let before = out.len();
                collect_walk(
                    prim,
                    source_file,
                    locations,
                    ns,
                    owner_record,
                    in_extern_c,
                    out,
                )?;
                for added in &mut out[before..] {
                    added.is_uninstantiated_template = true;
                }
            }
            return Ok(());
        }
        _ => {}
    }

    for child in inner {
        collect_walk(child, source_file, locations, ns, owner_record, in_extern_c, out)?;
    }
    Ok(())
}

// ============================================================================
// Pure AST inspection helpers
// ============================================================================

fn unwrap_transparent_wrappers(mut node: &Value) -> &Value {
    loop {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let is_transparent = matches!(
            kind,
            "ParenExpr" | "ExprWithCleanups" | "MaterializeTemporaryExpr" | "CXXBindTemporaryExpr"
        ) || (kind == "ImplicitCastExpr"
            && matches!(
                node.get("castKind").and_then(Value::as_str),
                Some("NoOp" | "FunctionToPointerDecay" | "LValueToRValue")
            ));
        if !is_transparent {
            return node;
        }
        let Some(first) = node
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
        else {
            return node;
        };
        node = first;
    }
}

fn unwrap_ptr_casts(mut node: &Value) -> &Value {
    loop {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let is_ptr_cast = matches!(kind, "ParenExpr" | "CStyleCastExpr" | "CXXStaticCastExpr")
            || (kind == "ImplicitCastExpr"
                && matches!(
                    node.get("castKind").and_then(Value::as_str),
                    Some("BitCast" | "NoOp" | "LValueToRValue" | "ArrayToPointerDecay")
                ));
        if !is_ptr_cast {
            return node;
        }
        let Some(first) = node
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
        else {
            return node;
        };
        node = first;
    }
}

fn unwrap_atomic_receiver(mut node: &Value) -> &Value {
    loop {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        if kind == "ImplicitCastExpr"
            && matches!(
                node.get("castKind").and_then(Value::as_str),
                Some("UncheckedDerivedToBase" | "DerivedToBase" | "NoOp")
            )
        {
            if let Some(first) = node
                .get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
            {
                node = first;
                continue;
            }
        }
        return node;
    }
}

fn is_assert_fail_call(node: &Value) -> bool {
    let n = unwrap_transparent_wrappers(node);
    if n.get("kind").and_then(Value::as_str) != Some("CallExpr") {
        return false;
    }
    let Some(first) = n
        .get("inner")
        .and_then(Value::as_array)
        .and_then(|a| a.first())
    else {
        return false;
    };
    let callee = unwrap_transparent_wrappers(first);
    let name = callee
        .get("referencedDecl")
        .and_then(|rd| rd.get("name"))
        .and_then(Value::as_str)
        .unwrap_or("");
    matches!(
        name,
        "__assert_fail" | "__assert_rtn" | "_wassert" | "__assert" | "__assert_func"
    )
}

fn extract_assert_message(call_node: &Value) -> Option<String> {
    let n = unwrap_transparent_wrappers(call_node);
    let inner = n.get("inner").and_then(Value::as_array)?;
    for arg in inner.iter().skip(1) {
        if let Some(s) = find_first_string_literal(arg) {
            let trimmed = s.trim_matches('"').trim();
            if !trimmed.is_empty() {
                return Some(format!("assert({trimmed})"));
            }
        }
    }
    None
}

fn find_first_string_literal(node: &Value) -> Option<&str> {
    if node.get("kind").and_then(Value::as_str) == Some("StringLiteral") {
        return node.get("value").and_then(Value::as_str);
    }
    if let Some(inner) = node.get("inner").and_then(Value::as_array) {
        for c in inner {
            if let Some(s) = find_first_string_literal(c) {
                return Some(s);
            }
        }
    }
    None
}

fn extract_operator_call_name(inner: &[Value]) -> Option<String> {
    let callee = unwrap_transparent_wrappers(inner.first()?);
    callee
        .get("referencedDecl")
        .and_then(|rd| rd.get("name"))
        .and_then(Value::as_str)
        .map(ToString::to_string)
}

fn is_atomic_type_str(s: &str) -> bool {
    s.contains("std::atomic") || s.contains("__atomic_base") || s.contains("_Atomic")
}

fn classify_member_atomic_op(name: &str) -> Option<&'static str> {
    match name {
        "load" => Some("load"),
        "store" => Some("store"),
        "exchange" => Some("exchange"),
        "fetch_add" => Some("fetch_add"),
        "fetch_sub" => Some("fetch_sub"),
        "fetch_and" => Some("fetch_and"),
        "fetch_or" => Some("fetch_or"),
        "fetch_xor" => Some("fetch_xor"),
        "compare_exchange_weak" => Some("compare_exchange_weak"),
        "compare_exchange_strong" => Some("compare_exchange_strong"),
        _ => None,
    }
}

fn classify_free_atomic_call(name: &str) -> Option<&'static str> {
    match name {
        "atomic_load" | "atomic_load_explicit" | "__atomic_load_n" => Some("load"),
        "atomic_store" | "atomic_store_explicit" | "__atomic_store_n" => Some("store"),
        "atomic_exchange" | "atomic_exchange_explicit" | "__atomic_exchange_n" => Some("exchange"),
        "atomic_fetch_add" | "atomic_fetch_add_explicit" | "__atomic_fetch_add" => {
            Some("fetch_add")
        }
        "atomic_fetch_sub" | "atomic_fetch_sub_explicit" | "__atomic_fetch_sub" => {
            Some("fetch_sub")
        }
        "atomic_fetch_and" | "atomic_fetch_and_explicit" | "__atomic_fetch_and" => {
            Some("fetch_and")
        }
        "atomic_fetch_or" | "atomic_fetch_or_explicit" | "__atomic_fetch_or" => Some("fetch_or"),
        "atomic_fetch_xor" | "atomic_fetch_xor_explicit" | "__atomic_fetch_xor" => {
            Some("fetch_xor")
        }
        "atomic_compare_exchange_weak" | "atomic_compare_exchange_weak_explicit" => {
            Some("compare_exchange_weak")
        }
        "atomic_compare_exchange_strong" | "atomic_compare_exchange_strong_explicit" => {
            Some("compare_exchange_strong")
        }
        "atomic_thread_fence" | "__atomic_thread_fence" => Some("fence"),
        _ => None,
    }
}

fn is_known_sync_higher_order_call(short: &str) -> bool {
    matches!(
        short,
        "sort"
            | "stable_sort"
            | "for_each"
            | "find_if"
            | "all_of"
            | "any_of"
            | "none_of"
            | "count_if"
            | "transform"
            | "remove_if"
            | "partition"
            | "lower_bound"
            | "upper_bound"
            | "accumulate"
            | "operator()"
    )
}

fn is_reallocating_container_method(method: &str) -> bool {
    matches!(
        method,
        "push_back"
            | "emplace_back"
            | "resize"
            | "reserve"
            | "insert"
            | "emplace"
            | "clear"
            | "shrink_to_fit"
            | "assign"
            | "erase"
            | "pop_back"
    )
}

fn strip_pointer_pointee(s: &str) -> Option<&str> {
    let t = s
        .trim()
        .trim_end_matches("const")
        .trim_end_matches("volatile")
        .trim_end_matches("__restrict")
        .trim_end_matches("restrict")
        .trim();
    t.strip_suffix('*').map(strip_type_qualifiers_and_elaboration)
}

fn is_strict_aliasing_ptr_cast(src_raw: &str, dst_raw: &str) -> bool {
    let (Some(src_p), Some(dst_p)) = (strip_pointer_pointee(src_raw), strip_pointer_pointee(dst_raw))
    else {
        return false;
    };
    let is_byte_or_void = |t: &str| {
        matches!(
            t,
            "void"
                | "char"
                | "signed char"
                | "unsigned char"
                | "std::byte"
                | "byte"
                | "uint8_t"
                | "int8_t"
        )
    };
    if is_byte_or_void(src_p) || is_byte_or_void(dst_p) {
        return false;
    }
    src_p != dst_p
}

fn extract_memory_ordering(node: &Value) -> Option<String> {
    let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
    if kind == "DeclRefExpr" {
        if let Some(name) = node
            .get("referencedDecl")
            .and_then(|rd| rd.get("name"))
            .and_then(Value::as_str)
        {
            if let Some(norm) = normalize_memory_order_name(name) {
                return Some(norm.to_string());
            }
        }
    }
    if node_written_type(node).contains("memory_order") {
        if let Some(v) = extract_const_int_from_expr(node) {
            return Some(memory_order_from_int(v).to_string());
        }
    }
    if let Some(inner) = node.get("inner").and_then(Value::as_array) {
        for c in inner {
            if let Some(ord) = extract_memory_ordering(c) {
                return Some(ord);
            }
        }
    }
    None
}

fn normalize_memory_order_name(name: &str) -> Option<&'static str> {
    match name {
        "memory_order_relaxed" | "relaxed" => Some("memory_order_relaxed"),
        "memory_order_consume" | "consume" => Some("memory_order_consume"),
        "memory_order_acquire" | "acquire" => Some("memory_order_acquire"),
        "memory_order_release" | "release" => Some("memory_order_release"),
        "memory_order_acq_rel" | "acq_rel" => Some("memory_order_acq_rel"),
        "memory_order_seq_cst" | "seq_cst" => Some("memory_order_seq_cst"),
        _ => None,
    }
}

fn memory_order_from_int(v: i128) -> &'static str {
    match v {
        0 => "memory_order_relaxed",
        1 => "memory_order_consume",
        2 => "memory_order_acquire",
        3 => "memory_order_release",
        4 => "memory_order_acq_rel",
        _ => "memory_order_seq_cst",
    }
}

fn is_known_noexcept_symbol(short: &str) -> bool {
    matches!(
        short,
        "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "strlen"
            | "__builtin_memcpy"
            | "__builtin_memmove"
            | "__builtin_memset"
            | "__builtin_expect"
            | "__builtin_unreachable"
    )
}

fn int_literal_expr(v: i128, ty: SharedType) -> SharedExpr {
    let val = if let Ok(i) = i64::try_from(v) {
        json!(i)
    } else if let Ok(u) = u64::try_from(v) {
        json!(u)
    } else {
        json!(v.to_string())
    };
    let final_ty = match ty {
        SharedType::Bool { .. } => {
            return SharedExpr::Literal {
                value: json!(v != 0),
                ty: SharedType::bool_type(),
            };
        }
        SharedType::Integer { .. } => ty,
        _ => SharedType::integer(64, true, Some("int64_t".into())),
    };
    SharedExpr::Literal {
        value: val,
        ty: final_ty,
    }
}

fn extract_record_name_from_type(ty: &SharedType) -> Option<String> {
    match ty {
        SharedType::Record { name, .. } => Some(name.clone()),
        SharedType::Pointer {
            pointee: Some(inner),
            ..
        } => extract_record_name_from_type(inner),
        SharedType::Reference {
            referent: Some(inner),
            ..
        } => extract_record_name_from_type(inner),
        _ => None,
    }
}

fn default_value_for_type(ty: &SharedType) -> SharedExpr {
    match ty {
        SharedType::Bool { .. } => SharedExpr::Literal {
            value: json!(false),
            ty: SharedType::bool_type(),
        },
        SharedType::Integer { .. } => SharedExpr::Literal {
            value: json!(0),
            ty: ty.clone(),
        },
        SharedType::Pointer { .. } => SharedExpr::Literal {
            value: Value::Null,
            ty: ty.clone(),
        },
        _ => SharedExpr::Literal {
            value: Value::Null,
            ty: ty.clone(),
        },
    }
}
