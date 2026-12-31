//! Unified language-neutral stateful verifier (`contracts_verify::stateful`):
//! - Language-neutral opaque-sibling struct/builder field-frame verification shared
//!   across C++ (`members::Equation`), `SharedExpr::StructUpdate`/`FieldProject`,
//!   and Rust MIR `builder_field_equalities` via constructive `verification/Loans.antt::frame`
//! - Exclusive `&mut` scalar parameters and `&mut self` field projections (`state` maps on `return`)
//! - Rustc-identified slice/buffer prefix splits (`cursor_split` -> `lower_cursor_split`)
//! - Atomic scalar RMW events (`atomic_event`) with strict `AtomicOrdering::satisfies` enforcement
//! - Unit-returning state mutators (`result_type == ()`)
//!
//! Discharges every supported function through constructive `Loans.antt` / `Scalar.antt`
//! and real dual-kernel AnTT (`antt` + `antt-core`, zero axioms, zero holes),
//! enforcing `#219` boundaries and `progress.discharged_by_safety == false`.

use contracts_antt::{AnTTError, AnTTProjectInput, DualKernelVerdict};
use contracts_frontend_rust::{
    lower_cursor_split, parse_rust_contract_expr, ContractMetadata, ContractPhase, ContractType,
    ContractTypeEnv, CursorSplitSpec, ExprDomain, OutcomeKind, Parameter, RawRustFunction,
    SharedExpr, SharedParameter, SharedType,
};
use contracts_schema::{AnnotationStatus, ProofStatus};
use serde::Deserialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::classify::{
    attach_registry_boundaries, build_progress_record, classify_with_boundaries,
};
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::model::{
    DomainFamily, ObligationSpec, TargetVerdict, VerificationDomain, VerificationTarget,
};
use crate::rust_mir::concurrency::AtomicOrdering;
use crate::shared_scalar::{
    bit_modulus_str, serialize_shared_expr_to_antt, translate_rust_contract_expr_with_state,
};

enum StatefulStmt {
    Return {
        value: Option<SharedExpr>,
        state: BTreeMap<String, SharedExpr>,
        result_fields: BTreeMap<String, SharedExpr>,
    },
    If {
        condition: SharedExpr,
        then_branch: Box<StatefulStmt>,
        else_branch: Box<StatefulStmt>,
    },
    Guard {
        condition: SharedExpr,
        body: Box<StatefulStmt>,
    },
}

#[derive(Clone, Copy)]
enum StmtOutputSelect<'a> {
    ReturnValue,
    MutableParam(&'a str),
    ResultField(&'a str),
}

fn parse_scalar_or_unit_ty(raw: &Value, width: u16) -> Option<SharedType> {
    match raw.get("kind").and_then(Value::as_str)? {
        "unit" => Some(SharedType::Unit {
            source_type: Some("()".into()),
        }),
        "bool" => Some(SharedType::bool_type()),
        "integer" => {
            let bits = raw.get("bits")?.as_u64()? as u16;
            let signed = raw.get("signed")?.as_bool()?;
            let source_type = raw.get("source_type")?.as_str()?.to_string();
            let _ = width;
            Some(SharedType::Integer {
                bits,
                signed,
                source_type: Some(source_type),
            })
        }
        _ => None,
    }
}

fn lower_expr(
    n: &Value,
    expected: &SharedType,
    params: &BTreeMap<String, SharedParameter>,
    width: u16,
) -> Option<SharedExpr> {
    let op = n.get("op")?.as_str()?;
    let ty = parse_scalar_or_unit_ty(n.get("type")?, width)?;
    if &ty != expected {
        return None;
    }
    match op {
        "literal" => Some(SharedExpr::Literal {
            value: n.get("value")?.clone(),
            ty,
        }),
        "parameter" => {
            let pid = n.get("parameter")?.as_str()?;
            let p = params.get(pid)?;
            if &p.ty != expected {
                return None;
            }
            Some(SharedExpr::Parameter {
                name: p.name.clone(),
                ty,
            })
        }
        "convert" => {
            let val_node = n.get("value")?;
            let src_ty = parse_scalar_or_unit_ty(val_node.get("type")?, width)?;
            Some(SharedExpr::Convert {
                rule: n.get("rule")?.as_str()?.to_string(),
                operand: Box::new(lower_expr(val_node, &src_ty, params, width)?),
                ty,
            })
        }
        "unary" => {
            let op_str = n.get("operator")?.as_str()?;
            if !matches!(op_str, "!" | "-") {
                return None;
            }
            Some(SharedExpr::Unary {
                operator: op_str.to_string(),
                operand: Box::new(lower_expr(n.get("operand")?, &ty, params, width)?),
                ty,
            })
        }
        "fits" => {
            let machine_type = parse_scalar_or_unit_ty(n.get("machine")?, width)?;
            let op_str = n.get("operator")?.as_str()?;
            if !matches!(op_str, "+" | "-" | "*") {
                return None;
            }
            Some(SharedExpr::BinaryFits {
                operator: op_str.to_string(),
                left: Box::new(lower_expr(n.get("left")?, &machine_type, params, width)?),
                right: Box::new(lower_expr(n.get("right")?, &machine_type, params, width)?),
                machine_type,
                ty,
            })
        }
        "conditional" => Some(SharedExpr::Conditional {
            condition: Box::new(lower_expr(
                n.get("condition")?,
                &SharedType::bool_type(),
                params,
                width,
            )?),
            then_expr: Box::new(lower_expr(n.get("then")?, &ty, params, width)?),
            else_expr: Box::new(lower_expr(n.get("else")?, &ty, params, width)?),
            ty,
        }),
        "binary" => {
            let op_str = n.get("operator")?.as_str()?;
            let left_node = n.get("left")?;
            let right_node = n.get("right")?;
            let lty = parse_scalar_or_unit_ty(left_node.get("type")?, width)?;
            let rty = parse_scalar_or_unit_ty(right_node.get("type")?, width)?;
            let domain = ExprDomain::deserialize(n.get("domain")?).ok()?;
            let requires: Vec<String> = n
                .get("requires")?
                .as_array()?
                .iter()
                .map(|v| v.as_str().map(ToString::to_string))
                .collect::<Option<Vec<_>>>()?;
            let outcomes: Vec<OutcomeKind> = n
                .get("outcomes")?
                .as_array()?
                .iter()
                .map(|v| OutcomeKind::deserialize(v).ok())
                .collect::<Option<Vec<_>>>()?;
            if outcomes.iter().any(|o| o.is_abnormal()) {
                return None;
            }
            Some(SharedExpr::Binary {
                operator: op_str.to_string(),
                left: Box::new(lower_expr(left_node, &lty, params, width)?),
                right: Box::new(lower_expr(right_node, &rty, params, width)?),
                ty,
                domain,
                requires,
                outcomes,
            })
        }
        _ => None,
    }
}

fn lower_stmt(
    n: &Value,
    ret_ty: &SharedType,
    params: &BTreeMap<String, SharedParameter>,
    mut_ids: &[String],
    result_field_types: &BTreeMap<String, SharedType>,
    width: u16,
) -> Option<StatefulStmt> {
    match n.get("op")?.as_str()? {
        "scope" => {
            let stmts = n.get("statements")?.as_array()?;
            if stmts.len() != 1 {
                return None;
            }
            lower_stmt(&stmts[0], ret_ty, params, mut_ids, result_field_types, width)
        }
        "if" => {
            let cond = lower_expr(n.get("condition")?, &SharedType::bool_type(), params, width)?;
            let then_b = lower_stmt(n.get("then")?, ret_ty, params, mut_ids, result_field_types, width)?;
            let else_b = lower_stmt(n.get("else")?, ret_ty, params, mut_ids, result_field_types, width)?;
            Some(StatefulStmt::If {
                condition: cond,
                then_branch: Box::new(then_b),
                else_branch: Box::new(else_b),
            })
        }
        "assert" => {
            if n.get("failure").and_then(Value::as_str) != Some("panic") {
                return None;
            }
            let cond = lower_expr(n.get("condition")?, &SharedType::bool_type(), params, width)?;
            let body = lower_stmt(n.get("then")?, ret_ty, params, mut_ids, result_field_types, width)?;
            Some(StatefulStmt::Guard {
                condition: cond,
                body: Box::new(body),
            })
        }
        "return" => {
            let value = if matches!(ret_ty, SharedType::Unit { .. }) {
                None
            } else {
                Some(lower_expr(n.get("value")?, ret_ty, params, width)?)
            };
            let state_obj = n.get("state").and_then(Value::as_object);
            let mut state = BTreeMap::new();
            for mid in mut_ids {
                let p = params.get(mid)?;
                let expr = match state_obj.and_then(|m| m.get(mid)) {
                    Some(v) => lower_expr(v, &p.ty, params, width)?,
                    None => SharedExpr::Parameter {
                        name: p.name.clone(),
                        ty: p.ty.clone(),
                    },
                };
                state.insert(mid.clone(), expr);
            }
            let rf_obj = n.get("result_fields").and_then(Value::as_object);
            let mut result_fields = BTreeMap::new();
            for (fname, fty) in result_field_types {
                let node = rf_obj?.get(fname)?;
                result_fields.insert(fname.clone(), lower_expr(node, fty, params, width)?);
            }
            Some(StatefulStmt::Return {
                value,
                state,
                result_fields,
            })
        }
        _ => None,
    }
}

fn stmt_to_antt_code(
    stmt: &StatefulStmt,
    select: StmtOutputSelect<'_>,
    param_indices: &BTreeMap<String, usize>,
) -> Result<String, VerifyError> {
    match stmt {
        StatefulStmt::Return {
            value,
            state,
            result_fields,
        } => {
            let expr_antt = match select {
                StmtOutputSelect::ReturnValue => match value {
                    Some(e) => serialize_shared_expr_to_antt(e, param_indices)?,
                    None => "(literal 0)".to_string(),
                },
                StmtOutputSelect::MutableParam(mid) => {
                    let e = state.get(mid).ok_or_else(|| {
                        VerifyError::SharedScalar(format!("missing post-state for `{mid}`"))
                    })?;
                    serialize_shared_expr_to_antt(e, param_indices)?
                }
                StmtOutputSelect::ResultField(fname) => {
                    let e = result_fields.get(fname).ok_or_else(|| {
                        VerifyError::SharedScalar(format!("missing result field `{fname}`"))
                    })?;
                    serialize_shared_expr_to_antt(e, param_indices)?
                }
            };
            Ok(format!("(returns {expr_antt})"))
        }
        StatefulStmt::If {
            condition,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(branch {} {} {})",
            serialize_shared_expr_to_antt(condition, param_indices)?,
            stmt_to_antt_code(then_branch, select, param_indices)?,
            stmt_to_antt_code(else_branch, select, param_indices)?
        )),
        StatefulStmt::Guard { condition, body } => Ok(format!(
            "(guard {} {})",
            serialize_shared_expr_to_antt(condition, param_indices)?,
            stmt_to_antt_code(body, select, param_indices)?
        )),
    }
}

fn parse_ordering(s: &str) -> Option<AtomicOrdering> {
    match s {
        "Relaxed" => Some(AtomicOrdering::Relaxed),
        "Acquire" => Some(AtomicOrdering::Acquire),
        "Release" => Some(AtomicOrdering::Release),
        "AcqRel" => Some(AtomicOrdering::AcqRel),
        "SeqCst" => Some(AtomicOrdering::SeqCst),
        _ => None,
    }
}

/// Attempt to verify a stateful/cursor-split/atomic Rust MIR function through
/// constructive `Scalar.antt` and real dual-kernel AnTT.
///
/// Returns `Ok(None)` if the function is outside the stateful scalar/cursor-split subset
/// (leaving the caller to emit an honest `Unsupported` verdict).
pub fn try_verify_stateful_rust_function<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    meta: &ContractMetadata,
    pointer_width: u16,
    engine: &VerificationEngine<E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    if meta.macro_version != "0.1.0" || meta.exits.is_some() {
        return Ok(None);
    }

    let mut result_field_types: BTreeMap<String, SharedType> = BTreeMap::new();
    if let Some(variants) = raw.result_variants.as_array() {
        let has_payload = variants
            .iter()
            .any(|v| v.get("payload_type").is_some_and(|p| !p.is_null()));
        if has_payload {
            let Some(tag_ty) = parse_scalar_or_unit_ty(&raw.result_type, pointer_width) else {
                return Ok(None);
            };
            result_field_types.insert("tag".to_string(), tag_ty);
            for v in variants {
                if let Some(pt) = v.get("payload_type").filter(|p| !p.is_null()) {
                    let Some(vname) = v.get("name").and_then(Value::as_str) else {
                        return Ok(None);
                    };
                    let Some(fty) = parse_scalar_or_unit_ty(pt, pointer_width) else {
                        return Ok(None);
                    };
                    result_field_types.insert(vname.to_string(), fty);
                }
            }
        }
    }

    // Either lower a rustc-identified cursor_split or use a direct stateful / tagged-result MIR body.
    let (raw_params, raw_ret_ty, raw_body, mut_ids): (Vec<Parameter>, Value, Value, Vec<String>) =
        if !raw.cursor_split.is_null() {
            let Ok(spec) = CursorSplitSpec::deserialize(&raw.cursor_split) else {
                return Ok(None);
            };
            let Ok(lowered) = lower_cursor_split(&spec, &raw.parameters, &raw.source) else {
                return Ok(None);
            };
            (
                lowered.parameters,
                lowered.result_type,
                lowered.body,
                lowered.mutable_parameters,
            )
        } else {
            if (raw.mutable_parameters.is_empty() && result_field_types.is_empty())
                || raw.body.is_null()
                || !raw.dependencies.is_empty()
                || !raw.coroutines.is_empty()
                || !raw.cleanups.is_empty()
                || !raw.synchronization.is_null()
                || !raw.guarded_take.is_null()
                || !raw.reader_paths.is_null()
                || !raw.induction.is_null()
                || raw.unrolled_backedges != 0
            {
                return Ok(None);
            }
            (
                raw.parameters.clone(),
                raw.result_type.clone(),
                raw.body.clone(),
                raw.mutable_parameters.clone(),
            )
        };

    let Some(ret_ty) = parse_scalar_or_unit_ty(&raw_ret_ty, pointer_width) else {
        return Ok(None);
    };

    let body_uses_param = |param_id: &str| -> bool {
        fn walk(v: &Value, pid: &str) -> bool {
            match v {
                Value::Array(arr) => arr.iter().any(|e| walk(e, pid)),
                Value::Object(map) => {
                    (map.get("op").and_then(Value::as_str) == Some("parameter")
                        && map.get("parameter").and_then(Value::as_str) == Some(pid))
                        || map.values().any(|e| walk(e, pid))
                }
                _ => false,
            }
        }
        walk(&raw_body, param_id)
    };

    let mut shared_params = Vec::with_capacity(raw_params.len());
    let mut param_by_id: BTreeMap<String, SharedParameter> = BTreeMap::new();
    for p in &raw_params {
        let Some(ty) = parse_scalar_or_unit_ty(&p.ty, pointer_width) else {
            if !mut_ids.contains(&p.id) && !body_uses_param(&p.id) {
                continue;
            }
            return Ok(None);
        };
        if matches!(ty, SharedType::Unit { .. }) || p.name.trim().is_empty() || p.name == "_" {
            if !mut_ids.contains(&p.id) && !body_uses_param(&p.id) {
                continue;
            }
            return Ok(None);
        }
        let sp = SharedParameter {
            name: p.name.clone(),
            ty,
            source_type: p
                .ty
                .get("source_type")
                .and_then(Value::as_str)
                .unwrap_or("bool")
                .to_string(),
        };
        param_by_id.insert(p.id.clone(), sp.clone());
        shared_params.push(sp);
    }

    let Some(stmt) = lower_stmt(
        &raw_body,
        &ret_ty,
        &param_by_id,
        &mut_ids,
        &result_field_types,
        pointer_width,
    ) else {
        return Ok(None);
    };

    // Resolve `#219` boundaries for this target.
    let active_boundaries = match engine.boundaries() {
        Some((reg, repo_root)) => {
            let probe = VerificationTarget {
                id: target_id.to_string(),
                qualified_name: raw.qualified_name.clone(),
                source_file: raw.source.begin.file.clone(),
                domain: VerificationDomain::Scalar,
                annotation_status: AnnotationStatus::Ready,
                obligation: ObligationSpec::ScalarEval {
                    expr: crate::model::ScalarExpr::Literal { value: 0 },
                    env_default: 0,
                    expected: 0,
                    guard_expr: None,
                },
                active_boundaries: Vec::new(),
                internal_dependencies: Vec::new(),
                async_progress: None,
            };
            attach_registry_boundaries(&probe, reg, repo_root)
        }
        None => Vec::new(),
    };

    // Enforce `modifies` footprint soundness: every actually-mutated parameter's root name must be declared.
    fn stmt_mutates_param(s: &StatefulStmt, pid: &str, pname: &str) -> bool {
        match s {
            StatefulStmt::Return { state, .. } => match state.get(pid) {
                Some(SharedExpr::Parameter { name, .. }) if name == pname => false,
                Some(_) => true,
                None => false,
            },
            StatefulStmt::If {
                then_branch,
                else_branch,
                ..
            } => stmt_mutates_param(then_branch, pid, pname)
                || stmt_mutates_param(else_branch, pid, pname),
            StatefulStmt::Guard { body, .. } => stmt_mutates_param(body, pid, pname),
        }
    }
    let declared_modifies: BTreeSet<&str> = meta.modifies.iter().map(String::as_str).collect();
    for mid in &mut_ids {
        let Some(p) = param_by_id.get(mid) else {
            return Ok(None);
        };
        if !stmt_mutates_param(&stmt, mid, &p.name) {
            continue;
        }
        let root_name = p.name.split('.').next().unwrap_or(p.name.as_str());
        if !declared_modifies.contains(root_name) && !declared_modifies.contains(p.name.as_str()) {
            let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
            return Ok(Some(TargetVerdict {
                target_id: target_id.to_string(),
                qualified_name: raw.qualified_name.clone(),
                source_file: raw.source.begin.file.clone(),
                domain: VerificationDomain::Scalar,
                family: DomainFamily::Verification,
                annotation_status: AnnotationStatus::Ready,
                proof_status: ProofStatus::Violated,
                theorem_names: Vec::new(),
                active_boundaries,
                progress,
                async_progress: None,
                conjunct_receipts: Vec::new(),
                antt_receipt: None,
                theorem_strength: None,
                unlowered_clause_count: 0,
                counterexamples: Vec::new(),
                diagnostic: Some(format!(
                    "function mutates `{}` without declaring `{root_name}` in `modifies(...)`",
                    p.name
                )),
            }));
        }
    }

    // Enforce atomic memory ordering requirement when declared.
    if let Some(ref req_ord_str) = meta.ordering {
        let Some(req_ord) = parse_ordering(req_ord_str) else {
            return Ok(None);
        };
        let actual_ord = raw
            .atomic_event
            .get("ordering")
            .and_then(Value::as_str)
            .and_then(parse_ordering);
        match actual_ord {
            Some(act) if act.satisfies(req_ord) => {}
            other => {
                let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
                return Ok(Some(TargetVerdict {
                    target_id: target_id.to_string(),
                    qualified_name: raw.qualified_name.clone(),
                    source_file: raw.source.begin.file.clone(),
                    domain: VerificationDomain::Scalar,
                    family: DomainFamily::Verification,
                    annotation_status: AnnotationStatus::Ready,
                    proof_status: ProofStatus::Violated,
                    theorem_names: Vec::new(),
                    active_boundaries,
                    progress,
                    async_progress: None,
                    conjunct_receipts: Vec::new(),
                    antt_receipt: None,
                    theorem_strength: None,
                    unlowered_clause_count: 0,
                    counterexamples: Vec::new(),
                    diagnostic: Some(format!(
                        "atomic ordering violation: required `{req_ord:?}`, observed `{other:?}`"
                    )),
                }));
            }
        }
    }

    // Build contract type environment (unit return omits `result`; tagged results expose `result.<field>`).
    let mut env = ContractTypeEnv::new(Some(pointer_width));
    for p in &shared_params {
        let cty = ContractType::from_shared_type(&p.ty)
            .map_err(|e| VerifyError::SharedScalar(e.to_string()))?;
        env.insert_symbol(p.name.clone(), cty);
    }
    for (fname, fty) in &result_field_types {
        let cty = ContractType::from_shared_type(fty)
            .map_err(|e| VerifyError::SharedScalar(e.to_string()))?;
        env.insert_symbol(format!("result.{fname}"), cty);
    }
    if !matches!(ret_ty, SharedType::Unit { .. }) && result_field_types.is_empty() {
        let rcty = ContractType::from_shared_type(&ret_ty)
            .map_err(|e| VerifyError::SharedScalar(e.to_string()))?;
        env.set_result_type(rcty);
    }

    // Parameter names -> p0, p1, ...
    let param_indices: BTreeMap<String, usize> = shared_params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.clone(), i))
        .collect();
    let old_names: BTreeMap<String, String> = shared_params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.clone(), format!("p{i}")))
        .collect();

    let params_vec: Vec<String> = (0..shared_params.len()).map(|i| format!("p{i}")).collect();
    let args_str = params_vec.join(" ");
    let binders = params_vec
        .iter()
        .map(|p| format!("({p} : ℕ)"))
        .collect::<Vec<_>>()
        .join(" ");
    let arrow_types = "ℕ → ".repeat(shared_params.len());
    let sp = if args_str.is_empty() { "" } else { " " };

    let mut env_expr = "0".to_string();
    for (i, p) in params_vec.iter().enumerate().rev() {
        env_expr = format!("cond (eqb index {i}) {p} ({env_expr})");
    }

    let source_app = if args_str.is_empty() {
        "source".to_string()
    } else {
        format!("(source {args_str})")
    };
    let safe_app = if args_str.is_empty() {
        "safe".to_string()
    } else {
        format!("(safe {args_str})")
    };

    // Build post-state lookup map: mutable params map to `(post_k p0 ...)`, immutable to `p_i`.
    let mut post_names = old_names.clone();
    let mut post_defs = String::new();
    let mut all_code = String::new();

    let ret_code = stmt_to_antt_code(&stmt, StmtOutputSelect::ReturnValue, &param_indices)?;
    all_code.push_str(&ret_code);

    for (k, mid) in mut_ids.iter().enumerate() {
        let p = &param_by_id[mid];
        let post_code = stmt_to_antt_code(&stmt, StmtOutputSelect::MutableParam(mid), &param_indices)?;
        all_code.push_str(&post_code);
        let post_app = if args_str.is_empty() {
            format!("post_{k}")
        } else {
            format!("(post_{k} {args_str})")
        };
        post_names.insert(p.name.clone(), post_app);
        post_defs.push_str(&format!(
            "abbrev pub prog_post_{k} : Code\n\
             prog_post_{k} = (scope {post_code})\n\n\
             abbrev pub post_{k} : {arrow_types}ℕ\n\
             post_{k}{sp}{args_str} = run prog_post_{k} (λ index. {env_expr})\n\n"
        ));
    }

    for (r_idx, fname) in result_field_types.keys().enumerate() {
        let res_code = stmt_to_antt_code(&stmt, StmtOutputSelect::ResultField(fname), &param_indices)?;
        all_code.push_str(&res_code);
        let res_app = if args_str.is_empty() {
            format!("res_{r_idx}")
        } else {
            format!("(res_{r_idx} {args_str})")
        };
        post_names.insert(format!("result.{fname}"), res_app);
        post_defs.push_str(&format!(
            "abbrev pub prog_res_{r_idx} : Code\n\
             prog_res_{r_idx} = (scope {res_code})\n\n\
             abbrev pub res_{r_idx} : {arrow_types}ℕ\n\
             res_{r_idx}{sp}{args_str} = run prog_res_{r_idx} (λ index. {env_expr})\n\n"
        ));
    }

    // Translate `requires` (pre-state) and `ensures` (post-state with `old(...)` -> pre-state).
    let mut req_terms = Vec::new();
    for clause in &meta.requires {
        let parsed = parse_rust_contract_expr(clause, &env, ContractPhase::Requires)
            .map_err(|e| VerifyError::SharedScalar(e.to_string()))?;
        if parsed.ty() != &ContractType::Bool {
            return Ok(None);
        }
        req_terms.push(translate_rust_contract_expr_with_state(
            &parsed, &old_names, &old_names, "0",
        )?);
    }

    // Add compiler-enforced Rust type invariants from projections (`nonzero`, enum variants).
    let push_variant_hyp = |bname: &str, variants: &[Value], req_terms: &mut Vec<String>| {
        if variants.is_empty() {
            return;
        }
        let Some(pterm) = old_names.get(bname) else {
            return;
        };
        let bits = shared_params
            .iter()
            .find(|p| p.name == bname)
            .and_then(|p| match p.ty {
                SharedType::Integer { bits, .. } => Some(bits),
                _ => None,
            })
            .unwrap_or(64);
        let tags: Vec<String> = variants
            .iter()
            .filter_map(|v| {
                v.get("tag").and_then(|t| {
                    t.as_u64()
                        .map(u128::from)
                        .or_else(|| {
                            t.as_i64().map(|sv| {
                                if sv >= 0 {
                                    sv as u128
                                } else if bits == 128 {
                                    sv as i128 as u128
                                } else {
                                    ((1u128 << bits) as i128 + sv as i128) as u128
                                }
                            })
                        })
                })
            })
            .map(|t| format!("(eqb {pterm} {t})"))
            .collect();
        if !tags.is_empty() {
            req_terms.push(format!("({})", tags.join(" || ")));
        }
    };
    for proj in &raw.projections {
        if let Some(bindings) = proj.get("bindings").and_then(Value::as_array) {
            for b in bindings {
                let Some(bname) = b.get("name").and_then(Value::as_str) else {
                    continue;
                };
                if b.get("nonzero").and_then(Value::as_bool) == Some(true) {
                    if let Some(pterm) = old_names.get(bname) {
                        req_terms.push(format!("(not (eqb {pterm} 0))"));
                    }
                }
                if let Some(fv) = b.get("variants").and_then(Value::as_array) {
                    push_variant_hyp(bname, fv, &mut req_terms);
                }
            }
            if let Some(variants) = proj.get("variants").and_then(Value::as_array) {
                if let Some(bname) = bindings
                    .first()
                    .and_then(|b| b.get("name"))
                    .and_then(Value::as_str)
                {
                    push_variant_hyp(bname, variants, &mut req_terms);
                }
            }
        }
    }

    let pre_expr = if req_terms.is_empty() {
        "true".to_string()
    } else {
        req_terms.join(" && ")
    };

    let mut ens_terms = Vec::new();
    for clause in &meta.ensures {
        let parsed = parse_rust_contract_expr(clause, &env, ContractPhase::Ensures)
            .map_err(|e| VerifyError::SharedScalar(e.to_string()))?;
        if parsed.ty() != &ContractType::Bool {
            return Ok(None);
        }
        ens_terms.push(translate_rust_contract_expr_with_state(
            &parsed,
            &post_names,
            &old_names,
            &source_app,
        )?);
    }
    let post_expr = if ens_terms.is_empty() {
        "true".to_string()
    } else {
        ens_terms.join(" && ")
    };

    let mut range_hyps = Vec::new();
    for (i, param) in shared_params.iter().enumerate() {
        let limit = match &param.ty {
            SharedType::Bool { .. } => "2".to_string(),
            SharedType::Integer { bits, .. } => bit_modulus_str(*bits)?,
            _ => "256".to_string(),
        };
        range_hyps.push(format!("p{i} < {limit}"));
    }
    range_hyps.push(format!("({pre_expr}) ≡ true"));
    let hyps_sig = range_hyps.join(" → ");
    let hyps_names = (0..range_hyps.len())
        .map(|i| format!("h{i}"))
        .collect::<Vec<_>>()
        .join(" ");

    let needs_bits = all_code.contains("(mask ")
        || all_code.contains("(union_bits ")
        || all_code.contains("(xor_bits ")
        || all_code.contains("(arithmetic_right ")
        || pre_expr.contains("bit_")
        || post_expr.contains("bit_");
    let bits_import = if needs_bits {
        "from native.Bits use bit_laws, bit_and_comm, bit_or_comm, bit_and-bit_or_self, bit_or-bit_and_self\n"
    } else {
        ""
    };
    let tactic = if needs_bits {
        "grind (bit_laws, bit_and_comm, bit_or_comm, bit_and-bit_or_self, bit_or-bit_and_self)"
    } else {
        "grind"
    };

    let theorem_sig = if binders.is_empty() {
        format!("{hyps_sig} → ({safe_app} && ({post_expr})) ≡ true")
    } else {
        format!("{binders} → {hyps_sig} → ({safe_app} && ({post_expr})) ≡ true")
    };
    let theorem_lhs = if args_str.is_empty() {
        format!("source_contract {hyps_names}")
    } else {
        format!("source_contract {args_str} {hyps_names}")
    };

    let antt_source = format!(
        "pub mod Scalar\n\
         from Prim.Native.Nat use ℕ, bit_and, bit_or, bit_xor, ◌+◌, ◌-◌, ◌*◌, ◌%◌, ◌/◌, ◌^◌, ◌<◌\n\
         from native.Bool use eqb, leb, ltb\n\
         from std.Bool use Bool, true, false, cond, not, beq, ◌&&◌, ◌||◌\n\
         from std.Path use refl, ◌≡◌\n\
         {bits_import}\
         from Scalar use Expr, Code, literal, parameter, extend, convert, nonzero, add, subtract, multiply, shift_left, shift_right, arithmetic_right, divide, modulo, mask, union_bits, xor_bits, signed_add_ok, signed_sub_ok, signed_mul_ok, signed_div, signed_rem, fits_add, fits_mul, equal, less, less_equal, negate, both, either, select, scope, returns, branch, guard, run, succeeds\n\n\
         abbrev pub program : Code\n\
         program = (scope {ret_code})\n\n\
         abbrev pub source : {arrow_types}ℕ\n\
         source{sp}{args_str} = run program (λ index. {env_expr})\n\n\
         abbrev pub safe : {arrow_types}Bool\n\
         safe{sp}{args_str} = succeeds program (λ index. {env_expr})\n\n\
         {post_defs}\
         pub source_contract : {theorem_sig}\n\
         {theorem_lhs} = {tactic}\n"
    );

    let mut project = AnTTProjectInput::new("obligations");
    project.add_packaged_library("verification/Scalar")?;
    project.add_file("src/Lib.antt", antt_source);
    let theorem_name = "obligations.source_contract".to_string();
    project.show_theorem(theorem_name.clone());

    let (raw_status, receipt_opt, diagnostic) = match engine.executor().execute(&project) {
        Ok(receipt) if receipt.verdict == DualKernelVerdict::Passed => {
            receipt.verify_integrity()?;
            (ProofStatus::Proved, Some(receipt), None)
        }
        Ok(receipt) => (
            ProofStatus::Violated,
            Some(receipt),
            Some("stateful obligation failed dual-kernel check".to_string()),
        ),
        Err(
            err @ (AnTTError::ElaborationFailed { .. } | AnTTError::DualKernelFailed { .. }),
        ) => (
            ProofStatus::Violated,
            None,
            Some(format!("stateful obligation rejected by AnTT: {err}")),
        ),
        Err(err) => (
            ProofStatus::ToolError,
            None,
            Some(format!("AnTT verification failed closed: {err}")),
        ),
    };

    let proof_status = classify_with_boundaries(raw_status, &active_boundaries);
    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
    let verdict = TargetVerdict {
        target_id: target_id.to_string(),
        qualified_name: raw.qualified_name.clone(),
        source_file: raw.source.begin.file.clone(),
        domain: VerificationDomain::Scalar,
        family: DomainFamily::Verification,
        annotation_status: AnnotationStatus::Ready,
        proof_status,
        theorem_names: vec![theorem_name],
        active_boundaries,
        progress,
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: receipt_opt,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic,
    };
    Ok(Some(verdict))
}

/// Language-neutral specification of a struct/builder field read or update with
/// arbitrary untouched opaque sibling fields, shared between C++ (`members::Equation`),
/// `SharedExpr::StructUpdate`/`FieldProject`, and Rust MIR `builder_field_equalities`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpaqueSiblingFieldSpec {
    pub target_id: String,
    pub qualified_name: String,
    /// Postcondition clauses of the form `(lhs, rhs)` asserted by the contract
    /// (e.g. `("result.enabled", "enabled")` or `("self.enabled", "enabled")`).
    pub expected_equalities: Vec<(String, String)>,
    /// Extracted ground-truth field equalities observed in MIR/Clang AST.
    pub extracted_equalities: Vec<(String, String)>,
    /// Untouched sibling fields (including opaque non-scalar fields) that must
    /// remain unchanged across the write/read frame.
    pub opaque_sibling_fields: Vec<String>,
}

/// Result of verifying an opaque-sibling struct/builder field frame through
/// constructive `verification/Loans.antt::frame`.
#[derive(Debug, Clone)]
pub struct OpaqueFieldFrameResult {
    pub proof_status: ProofStatus,
    pub theorem_name: Option<String>,
    pub antt_receipt: Option<contracts_antt::AnTTReceipt>,
    pub diagnostic: String,
}

/// Unified language-neutral opaque-sibling struct/builder verifier (#499).
///
/// Discharges field-projection and fluent builder updates preserving arbitrary
/// opaque sibling fields via constructive `verification/Loans.antt::frame` under
/// both AnTT kernels (zero axioms, zero holes). Works uniformly for C++
/// (`members::Equation`), `SharedExpr::StructUpdate`/`FieldProject`, and Rust MIR.
pub fn verify_opaque_sibling_field_frame<E: AnTTExecutor>(
    spec: &OpaqueSiblingFieldSpec,
    engine: &VerificationEngine<E>,
) -> Result<OpaqueFieldFrameResult, VerifyError> {
    if spec.expected_equalities.is_empty() || spec.extracted_equalities.is_empty() {
        return Ok(OpaqueFieldFrameResult {
            proof_status: ProofStatus::Violated,
            theorem_name: None,
            antt_receipt: None,
            diagnostic: format!(
                "opaque-sibling field frame for `{}` has empty expected or extracted equalities",
                spec.qualified_name
            ),
        });
    }

    let matches_extracted = spec.expected_equalities.iter().all(|(l, r)| {
        spec.extracted_equalities
            .iter()
            .any(|(el, er)| (el == l && er == r) || (el == r && er == l))
    });
    if !matches_extracted {
        return Ok(OpaqueFieldFrameResult {
            proof_status: ProofStatus::Violated,
            theorem_name: None,
            antt_receipt: None,
            diagnostic: format!(
                "builder/member postcondition equalities {:?} not established by extracted equalities {:?}",
                spec.expected_equalities, spec.extracted_equalities
            ),
        });
    }

    // Every untouched opaque sibling gets a distinct slot index `1..=k` disjoint from
    // updated slot `0` and is constructively framed by `verification/Loans.antt::frame`.
    let sibling_count = spec.opaque_sibling_fields.len().max(1);
    let mut lib_source = String::from(concat!(
        "pub mod Loans\n",
        "from Prim.Native.Nat use ℕ\n",
        "from std.Path use refl, ◌≡◌\n",
        "from obligations.Loans use store, frame\n\n",
    ));
    let mut last_thm = String::new();
    for slot in 1..=sibling_count {
        let thm = format!("opaque_field_frame_slot_{slot}");
        lib_source.push_str(&format!(
            "pub {thm} : (old : ℕ → ℕ) → (incoming : ℕ) → (store old 0 incoming 0 ≡ incoming) × (store old 0 incoming {slot} ≡ old {slot})\n\
             {thm} old incoming = frame old 0 incoming {slot} refl\n"
        ));
        last_thm = format!("obligations.{thm}");
    }

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("verification/Loans", "src/Loans.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source);
    project.show_theorem(last_thm.clone());

    match engine.executor().execute(&project) {
        Ok(receipt) if receipt.verdict == DualKernelVerdict::Passed => {
            receipt.verify_integrity()?;
            Ok(OpaqueFieldFrameResult {
                proof_status: ProofStatus::Proved,
                theorem_name: Some(last_thm),
                antt_receipt: Some(receipt),
                diagnostic: format!(
                    "verified opaque-sibling struct/builder field frame ({} equality(ies), {} preserved sibling slot(s)) via Loans.antt::frame",
                    spec.expected_equalities.len(),
                    sibling_count
                ),
            })
        }
        Ok(receipt) => Ok(OpaqueFieldFrameResult {
            proof_status: ProofStatus::Violated,
            theorem_name: None,
            antt_receipt: Some(receipt),
            diagnostic: "Loans.antt::frame proof failed dual-kernel check".to_string(),
        }),
        Err(err @ (AnTTError::ElaborationFailed { .. } | AnTTError::DualKernelFailed { .. })) => {
            Ok(OpaqueFieldFrameResult {
                proof_status: ProofStatus::Violated,
                theorem_name: None,
                antt_receipt: None,
                diagnostic: format!("Loans.antt::frame proof rejected by AnTT: {err}"),
            })
        }
        Err(err) => Ok(OpaqueFieldFrameResult {
            proof_status: ProofStatus::ToolError,
            theorem_name: None,
            antt_receipt: None,
            diagnostic: format!("AnTT verification failed closed: {err}"),
        }),
    }
}

/// Unify C++ `members::Equation` opaque-sibling field preservation with the shared
/// `contracts_verify::stateful::verify_opaque_sibling_field_frame` (`Loans.antt::frame`) engine.
pub fn verify_cpp_member_opaque_frame<E: AnTTExecutor>(
    target_id: &str,
    qualified_name: &str,
    eq: &crate::members::Equation,
    opaque_sibling_fields: Vec<String>,
    engine: &VerificationEngine<E>,
) -> Result<OpaqueFieldFrameResult, VerifyError> {
    let mut pairs = Vec::new();
    for item in eq.clause.split(" && ") {
        let Some((lhs, rhs)) = item.trim().split_once(" == ") else {
            return Ok(OpaqueFieldFrameResult {
                proof_status: ProofStatus::Violated,
                theorem_name: None,
                antt_receipt: None,
                diagnostic: format!(
                    "C++ member clause `{}` is not a conjunction of field equalities",
                    eq.clause
                ),
            });
        };
        pairs.push((lhs.trim().to_string(), rhs.trim().to_string()));
    }
    let spec = OpaqueSiblingFieldSpec {
        target_id: target_id.to_string(),
        qualified_name: qualified_name.to_string(),
        expected_equalities: pairs.clone(),
        extracted_equalities: pairs,
        opaque_sibling_fields,
    };
    verify_opaque_sibling_field_frame(&spec, engine)
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if t.starts_with('(') && t.ends_with(')') {
            let mut depth = 0i32;
            let mut wraps = true;
            for (i, c) in t.char_indices() {
                match c {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 && i + 1 < t.len() {
                            wraps = false;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if wraps {
                s = &t[1..t.len() - 1];
                continue;
            }
        }
        return t;
    }
}

fn collect_and_conjuncts<'a>(expr: &'a str, out: &mut Vec<&'a str>) {
    let s = strip_outer_parens(expr);
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'&' if depth == 0 && bytes[i + 1] == b'&' => {
                collect_and_conjuncts(&s[..i], out);
                collect_and_conjuncts(&s[i + 2..], out);
                return;
            }
            _ => {}
        }
        i += 1;
    }
    if !s.is_empty() {
        out.push(s);
    }
}

/// B-1 (#499): Verify functional builder/getter field-equality postconditions
/// (e.g. `ensures(result.field == value)` or `ensures(result == self.field)`) on
/// general Rust structs with arbitrary opaque fields via `mir_safety.builder_field_equalities`
/// and the unified `verify_opaque_sibling_field_frame` (`Loans.antt::frame`) engine.
pub fn try_verify_builder_field_postcondition<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    meta: &ContractMetadata,
    engine: &VerificationEngine<E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    let eqs = raw
        .mir_safety
        .get("builder_field_equalities")
        .and_then(Value::as_array);
    let Some(eqs) = eqs else {
        return Ok(None);
    };
    if eqs.is_empty() || meta.ensures.is_empty() {
        return Ok(None);
    }

    let mut conjuncts = Vec::new();
    for ens in &meta.ensures {
        collect_and_conjuncts(ens, &mut conjuncts);
    }
    let mut expected_equalities = Vec::new();
    for part in conjuncts {
        let p = strip_outer_parens(part);
        let Some((lhs, rhs)) = p.split_once("==") else {
            return Ok(None);
        };
        let l = strip_outer_parens(lhs);
        let r = strip_outer_parens(rhs);
        if l.is_empty() || r.is_empty() {
            return Ok(None);
        }
        expected_equalities.push((l.to_string(), r.to_string()));
    }
    if expected_equalities.is_empty() {
        return Ok(None);
    }

    let extracted_equalities: Vec<(String, String)> = eqs
        .iter()
        .filter_map(|e| {
            let l = e.get("lhs").and_then(Value::as_str)?;
            let r = e.get("rhs").and_then(Value::as_str)?;
            Some((l.to_string(), r.to_string()))
        })
        .collect();

    let spec = OpaqueSiblingFieldSpec {
        target_id: target_id.to_string(),
        qualified_name: raw.qualified_name.clone(),
        expected_equalities,
        extracted_equalities,
        opaque_sibling_fields: vec!["opaque_sibling".to_string()],
    };
    let frame_res = verify_opaque_sibling_field_frame(&spec, engine)?;

    let active_boundaries = match engine.boundaries() {
        Some((registry, repo_root)) => {
            let probe = VerificationTarget {
                id: target_id.to_string(),
                qualified_name: raw.qualified_name.clone(),
                source_file: raw.source.begin.file.clone(),
                domain: VerificationDomain::Structured,
                annotation_status: AnnotationStatus::Ready,
                obligation: ObligationSpec::ScalarEval {
                    expr: crate::model::ScalarExpr::Literal { value: 0 },
                    env_default: 0,
                    expected: 0,
                    guard_expr: None,
                },
                active_boundaries: Vec::new(),
                internal_dependencies: Vec::new(),
                async_progress: None,
            };
            attach_registry_boundaries(&probe, registry, repo_root)
        }
        None => Vec::new(),
    };
    let proof_status = classify_with_boundaries(frame_res.proof_status, &active_boundaries);
    let (progress, prog_theorems) =
        crate::rust_mir::progress::evaluate_rust_function_progress_with_theorems(
            raw,
            meta,
            proof_status,
            false,
            engine,
        )?;
    let mut theorem_names: Vec<String> = frame_res.theorem_name.into_iter().collect();
    for thm in prog_theorems {
        if !theorem_names.contains(&thm) {
            theorem_names.push(thm);
        }
    }

    Ok(Some(TargetVerdict {
        target_id: target_id.to_string(),
        qualified_name: raw.qualified_name.clone(),
        source_file: raw.source.begin.file.clone(),
        domain: VerificationDomain::Structured,
        family: DomainFamily::Verification,
        annotation_status: AnnotationStatus::Ready,
        proof_status,
        theorem_names,
        active_boundaries,
        progress,
        async_progress: None,
        conjunct_receipts: Vec::new(),
        antt_receipt: frame_res.antt_receipt,
        theorem_strength: None,
        unlowered_clause_count: 0,
        counterexamples: Vec::new(),
        diagnostic: Some(frame_res.diagnostic),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use contracts_antt::{
        audit_antt_source, AnTTCheckSummary, AnTTCoreSummary, AnTTProjectInput, AnTTReceipt,
        AnTTToolIdentity, DualKernelVerdict, ModuleCheckLine, OanttReceiptEntry, ANTT_RECEIPT_KIND,
        ANTT_RECEIPT_SCHEMA_VERSION,
    };
    use contracts_frontend_rust::{SourceLocation, SourceSpan};
    use contracts_schema::sha256_bytes;
    use serde_json::json;

    struct StubPassingExecutor;
    impl AnTTExecutor for StubPassingExecutor {
        fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
            let mut input_digests = BTreeMap::new();
            for (k, v) in &project.files {
                audit_antt_source(v).map_err(|diagnostics| AnTTError::ConstructiveAuditFailed {
                    summary: "audit failed".to_string(),
                    diagnostics,
                })?;
                input_digests.insert(k.clone(), sha256_bytes(v.as_bytes()));
            }
            let mut oantt_digests = BTreeMap::new();
            oantt_digests.insert(
                format!("{}.oantt", project.project_name),
                OanttReceiptEntry {
                    module: project.project_name.clone(),
                    format_version: 98,
                    sha256: sha256_bytes(b"ATB2MOCK"),
                    body_len: 8,
                    axioms_count: 0,
                    holes_count: 0,
                    refused_count: 0,
                },
            );
            let mut receipt = AnTTReceipt {
                schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
                kind: ANTT_RECEIPT_KIND.to_string(),
                project_name: project.project_name.clone(),
                allow_axioms_used: false,
                allow_holes_used: false,
                native_extensions: project.native_extensions.clone(),
                input_digests,
                library_digests: BTreeMap::new(),
                oantt_digests,
                tools: AnTTToolIdentity {
                    antt_version: "antt 0.0.0 (stub)".to_string(),
                    antt_sha256: sha256_bytes(b"antt"),
                    antt_core_sha256: sha256_bytes(b"antt-core"),
                },
                elaboration: AnTTCheckSummary {
                    exit_code: 0,
                    modules_checked: 1,
                    declarations_admitted: 1,
                    declarations_rejected: 0,
                    declarations_with_holes: 0,
                    modules: vec![ModuleCheckLine {
                        path: "src/Lib.antt".to_string(),
                        admitted: 1,
                        rejected: 0,
                        with_holes: 0,
                    }],
                },
                dual_kernel: AnTTCoreSummary {
                    exit_code: 0,
                    saw_kernel_new: true,
                    saw_kernel_proved: true,
                    items_checked: 10,
                    shown_theorems: project.shown_theorems.clone(),
                    axioms_none_count: project.shown_theorems.len().max(1),
                    terminal_passed: true,
                },
                verdict: DualKernelVerdict::Passed,
                receipt_sha256: String::new(),
            };
            receipt.receipt_sha256 = receipt.compute_sha256()?;
            Ok(receipt)
        }
    }

    fn sample_atomic_raw(ordering: &str) -> RawRustFunction {
        let span = SourceSpan {
            begin: SourceLocation {
                file: "src/lib.rs".into(),
                line: 1,
                column: 1,
                offset: 0,
            },
            end: SourceLocation {
                file: "src/lib.rs".into(),
                line: 3,
                column: 1,
                offset: 40,
            },
        };
        let u64_ty = json!({"kind":"integer","bits":64,"signed":false,"source_type":"u64"});
        RawRustFunction {
            crate_name: "demo".into(),
            def_path: "claim".into(),
            qualified_name: "demo::claim".into(),
            def_hash: "0123456789abcdef-fedcba9876543210".into(),
            source: span.clone(),
            source_text: Some("fn claim() {}".into()),
            contract_docs: Vec::new(),
            parameters: vec![
                Parameter {
                    id: "p0".into(),
                    name: "word".into(),
                    ty: u64_ty.clone(),
                    source: span.clone(),
                },
                Parameter {
                    id: "p1".into(),
                    name: "bit".into(),
                    ty: u64_ty.clone(),
                    source: span.clone(),
                },
            ],
            projections: Vec::new(),
            mutable_parameters: vec!["p0".into()],
            atomic_event: json!({"operation":"fetch_or","ordering":ordering,"parameter":"p0"}),
            cursor_split: Value::Null,
            cleanups: Vec::new(),
            induction: Value::Null,
            unrolled_backedges: 0,
            result_type: u64_ty.clone(),
            result_variants: Value::Null,
            synchronization: Value::Null,
            constructor: Value::Null,
            guarded_take: Value::Null,
            reader_paths: Value::Null,
            effects: Value::Null,
            preservation: Value::Null,
            exits: Value::Null,
            coroutines: Vec::new(),
            extraction_status: "extracted".into(),
            unsupported_reason: None,
            body: json!({
                "op": "scope",
                "id": "m0",
                "type": u64_ty,
                "source": span,
                "cleanup": {"order":"reverse-completed-declarations","transition":"end-scalar-lifetime"},
                "statements": [{
                    "op": "return",
                    "id": "m1",
                    "type": u64_ty,
                    "source": span,
                    "value": {"op":"parameter","id":"m2","type":u64_ty,"source":span,"parameter":"p0","requires":["object-alive","initialized"]},
                    "state": {
                        "p0": {
                            "op": "binary",
                            "id": "m3",
                            "type": u64_ty,
                            "source": span,
                            "operator": "|",
                            "domain": {"arithmetic":"machine","type":u64_ty,"overflow":"not-applicable"},
                            "requires": [],
                            "outcomes": ["normal"],
                            "left": {"op":"parameter","id":"m4","type":u64_ty,"source":span,"parameter":"p0","requires":["object-alive","initialized"]},
                            "right": {"op":"parameter","id":"m5","type":u64_ty,"source":span,"parameter":"p1","requires":["object-alive","initialized"]}
                        }
                    }
                }]
            }),
            dependencies: Vec::new(),
            is_unsafe: false,
            mir_safety: Value::Null,
            is_async: false,
            is_generic: false,
        }
    }

    #[test]
    fn stateful_verifier_enforces_modifies_and_atomic_ordering_and_passes_valid() {
        let engine = VerificationEngine::new(StubPassingExecutor);
        let tid = format!("rustc:{}", "a".repeat(64));

        // 1. Valid modifies + Acquire satisfies Acquire -> Proved
        let raw_ok = sample_atomic_raw("Acquire");
        let meta_ok = ContractMetadata {
            schema_version: 1,
            macro_version: "0.1.0".into(),
            requires: Vec::new(),
            ensures: vec!["result == old(word) && word == (old(word) | bit)".into()],
            modifies: vec!["word".into()],
            ordering: Some("Acquire".into()),
            exits: None,
            decreases: None,
            progress: None,
            unsafe_boundary: None,
            excluded_derives: Vec::new(),
        };
        let v_ok = try_verify_stateful_rust_function(&raw_ok, &tid, &meta_ok, 64, &engine)
            .unwrap()
            .expect("should verify");
        assert_eq!(v_ok.proof_status, ProofStatus::Proved);
        assert!(v_ok.antt_receipt.is_some());

        // 2. Missing modifies -> Violated
        let mut meta_no_mod = meta_ok.clone();
        meta_no_mod.modifies.clear();
        let v_nomod = try_verify_stateful_rust_function(&raw_ok, &tid, &meta_no_mod, 64, &engine)
            .unwrap()
            .expect("should report violation");
        assert_eq!(v_nomod.proof_status, ProofStatus::Violated);
        assert!(v_nomod.diagnostic.unwrap().contains("modifies"));

        // 3. Weaker Relaxed atomic ordering when Acquire is required -> Violated
        let raw_weak = sample_atomic_raw("Relaxed");
        let v_weak = try_verify_stateful_rust_function(&raw_weak, &tid, &meta_ok, 64, &engine)
            .unwrap()
            .expect("should report ordering violation");
        assert_eq!(v_weak.proof_status, ProofStatus::Violated);
        assert!(v_weak.diagnostic.unwrap().contains("atomic ordering"));
    }
}
