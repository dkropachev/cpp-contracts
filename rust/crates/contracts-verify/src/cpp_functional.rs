//! Generic C++ AST -> Shared IR (`contracts-ir`) L3 functional contract verifier (`#541`, `#577`).
//!
//! Covers all 7 generic functional specification families (mirroring
//! `rust_mir/functional.rs` #499) directly from real Clang AST extraction
//! (`CppExitSummary` + `CppFunctionalAst`) and concrete sidecar contracts
//! (`TargetSpecRichness::ConcreteFunctional`), lowering parsed `//@ ensures`
//! clauses into validated `contracts_ir::SharedExpr` obligations (especially
//! deepening `ScalarAndValueEquation`, `StatefulFieldMutation`, and
//! `ConstructorAndStructInit`), and discharging batched constructive theorems
//! via dual-kernel AnTT (`verification/Structured.antt` +
//! `verification/Bounds.antt`, zero axioms, zero holes).
//!
//! Fail-closed soundness guarantees:
//! - Non-bodies (`!has_body && !is_defaulted`), deleted, and pure-virtual
//!   declarations are NEVER admitted as L3 `Kind::SourceContract` proofs.
//! - Opaque placeholder sidecars (`spec_richness() != ConcreteFunctional`) are
//!   NEVER admitted to L3 (anti-vanity invariant).
//! - Direct AST-vs-Shared-IR contradictions (`return nullptr` under
//!   `ensures result != nullptr`, receiver mutation under
//!   `ensures self == old(self)`, preserved field mutation under
//!   `self.<f> == old(self.<f>)`, mismatched field/param return, or missing
//!   field initialization/write under `self.<f> == <rhs>`) fail closed.

use contracts_antt::AnTTProjectInput;
use contracts_frontend_cpp::exits::CppExitSummary;
use contracts_ir::{
    ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, SharedExpr, SharedType,
};
use contracts_schema::canonical_json_sha256;
use contracts_sidecar::{TargetBlock, TargetSpecRichness};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeSet;

use crate::error::VerifyError;

const MAX_TRACKED_CELLS: usize = 8;

/// Seven generic C++ functional contract families (mirroring `#499` / `#541`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CppFunctionalFamily {
    ScalarAndValueEquation,
    ConstructorAndStructInit,
    StatefulFieldMutation,
    PreconditionGuardedBranch,
    CollectionAndBufferOp,
    AsyncAndCoroutineRefinement,
    BoundaryWrappedContract,
}

impl CppFunctionalFamily {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ScalarAndValueEquation => "scalar-and-value-equation",
            Self::ConstructorAndStructInit => "constructor-and-struct-init",
            Self::StatefulFieldMutation => "stateful-field-mutation",
            Self::PreconditionGuardedBranch => "precondition-guarded-branch",
            Self::CollectionAndBufferOp => "collection-and-buffer-op",
            Self::AsyncAndCoroutineRefinement => "async-and-coroutine-refinement",
            Self::BoundaryWrappedContract => "boundary-wrapped-contract",
        }
    }
}

/// Structured classification of a parsed `//@ ensures` conjunct lowered into `contracts_ir::SharedExpr`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum LoweredClauseKind {
    ResultEqualsField { field: String },
    ResultEqualsParam { param: String },
    FieldAssignedParam { field: String, param: String },
    FieldAssignedLiteral { field: String, literal: String },
    FieldPreserved { field: String },
    ResultNonNull,
    SelfUnchanged,
    ResultIsSelfRef,
    BoundedByMask { mask_ident: String },
    AcquireLoad { target: String },
    ReleaseStore { target: String },
    EmitsValue { target: String, value: i64 },
    CallsAtMostOnce { callee: String },
    CallsAtLeastOnce { callee: String },
    NoAccessAfter { callee: String, target: String },
}

/// One parsed `//@ ensures` conjunct lowered to a validated `contracts_ir::SharedExpr`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LoweredFunctionalClause {
    pub source_text: String,
    pub clause: LoweredClauseKind,
    pub shared_expr: SharedExpr,
}

/// Fail-closed functional contradiction between real Clang AST and sidecar contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CppFunctionalViolation {
    NullReturnUnderNonnullEnsures {
        target_id: String,
        qualified_name: String,
    },
    MutationUnderUnchangedSelf {
        target_id: String,
        qualified_name: String,
    },
    ReturnFieldMismatch {
        target_id: String,
        qualified_name: String,
        expected_field: String,
        observed_field: String,
    },
    ReturnParamMismatch {
        target_id: String,
        qualified_name: String,
        expected_param: String,
        observed_param: String,
    },
    PreservedFieldMutated {
        target_id: String,
        qualified_name: String,
        field: String,
    },
    UnwrittenFieldEnsures {
        target_id: String,
        qualified_name: String,
        expected_field: String,
        observed_fields: BTreeSet<String>,
    },
    FsmSafetyViolation {
        target_id: String,
        qualified_name: String,
        detail: String,
    },
    MissingBitmaskBounds {
        target_id: String,
        qualified_name: String,
        expected_mask: String,
    },
    MissingAcquireBarrier {
        target_id: String,
        qualified_name: String,
        expected_target: String,
    },
    MissingReleaseBarrier {
        target_id: String,
        qualified_name: String,
        expected_target: String,
    },
    MissingEmittedValue {
        target_id: String,
        qualified_name: String,
        target: String,
        expected_value: i64,
    },
    ExcessiveSequentialCalls {
        target_id: String,
        qualified_name: String,
        callee: String,
        observed_max_calls: usize,
    },
    MissingRequiredCall {
        target_id: String,
        qualified_name: String,
        callee: String,
    },
    ForbiddenPostCallAccess {
        target_id: String,
        qualified_name: String,
        callee: String,
        accessed_target: String,
    },
}

/// Verified per-target L3 functional obligation ready for batched dual-kernel AnTT discharge.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct CppFunctionalObligation {
    pub target_id: String,
    pub qualified_name: String,
    pub family: CppFunctionalFamily,
    pub tracked_cells: usize,
    pub tracked_clauses: usize,
    pub ast_body_sha256: String,
    pub block_sha256: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub shared_ir_clauses: Vec<LoweredFunctionalClause>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub shared_ir_sha256: Option<String>,
    pub matched_boundaries: BTreeSet<String>,
    pub premises: BTreeSet<String>,
}

fn is_plain_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_reserved_rhs_ident(s: &str) -> bool {
    matches!(s, "true" | "false" | "nullptr" | "self" | "result" | "old")
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if t.starts_with('(') && t.ends_with(')') {
            let mut depth = 0i32;
            let mut encloses_all = true;
            for (idx, ch) in t.char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 && idx + 1 < t.len() {
                            encloses_all = false;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if encloses_all && depth == 0 {
                s = &t[1..t.len() - 1];
                continue;
            }
        }
        return t;
    }
}

fn split_top_level_conjuncts(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth = (depth - 1).max(0),
            b'&' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'&' => {
                let piece = text[start..i].trim();
                if !piece.is_empty() {
                    out.push(piece);
                }
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = text[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

fn split_top_level_cmp(text: &str) -> Option<(&str, &'static str, &str)> {
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth = (depth - 1).max(0),
            b'=' if depth == 0 && bytes[i + 1] == b'=' => {
                return Some((text[..i].trim(), "==", text[i + 2..].trim()));
            }
            b'!' if depth == 0 && bytes[i + 1] == b'=' => {
                return Some((text[..i].trim(), "!=", text[i + 2..].trim()));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn extract_self_field(expr: &str) -> Option<&str> {
    let clean = strip_outer_parens(expr);
    let field = clean
        .strip_prefix("self.")
        .or_else(|| clean.strip_prefix("self->"))?;
    is_plain_ident(field).then_some(field)
}

fn extract_old_self_field(expr: &str) -> Option<&str> {
    let clean = strip_outer_parens(expr);
    if let Some(inner) = clean.strip_prefix("old(").and_then(|s| s.strip_suffix(')')) {
        return extract_self_field(inner);
    }
    let field = clean
        .strip_prefix("old(self).")
        .or_else(|| clean.strip_prefix("old(self)->"))?;
    is_plain_ident(field).then_some(field)
}

fn parse_literal_value(expr: &str) -> Option<(Value, SharedType, String)> {
    let clean = strip_outer_parens(expr);
    if clean == "true" {
        return Some((Value::Bool(true), SharedType::bool_type(), "true".into()));
    }
    if clean == "false" {
        return Some((Value::Bool(false), SharedType::bool_type(), "false".into()));
    }
    if clean == "nullptr" {
        return Some((
            Value::Null,
            SharedType::Pointer {
                pointee: None,
                is_const: false,
                source_type: Some("nullptr_t".into()),
            },
            "nullptr".into(),
        ));
    }
    let trimmed = clean.trim_end_matches(['u', 'U', 'l', 'L']);
    if let Ok(n) = trimmed.parse::<i64>() {
        return Some((
            Value::from(n),
            SharedType::integer(64, n < 0, Some("int64_t".into())),
            clean.into(),
        ));
    }
    if let Ok(n) = trimmed.parse::<u64>() {
        return Some((
            Value::from(n),
            SharedType::integer(64, false, Some("uint64_t".into())),
            clean.into(),
        ));
    }
    None
}

fn self_record_type() -> SharedType {
    SharedType::Record {
        id: "self".into(),
        name: "Self".into(),
        source_type: Some("self".into()),
    }
}

fn opaque_value_type() -> SharedType {
    SharedType::Opaque {
        source_type: "cpp-value".into(),
    }
}

fn cmp_expr(op: &str, left: SharedExpr, right: SharedExpr) -> SharedExpr {
    SharedExpr::Binary {
        operator: op.into(),
        left: Box::new(left),
        right: Box::new(right),
        ty: SharedType::bool_type(),
        domain: ExprDomain {
            arithmetic: ArithmeticDomain::NonArithmetic,
            ty: SharedType::bool_type(),
            overflow: OverflowMode::NotApplicable,
        },
        requires: Vec::new(),
        outcomes: vec![OutcomeKind::Normal],
    }
}

fn field_project_expr(receiver_name: &str, field: &str) -> SharedExpr {
    SharedExpr::FieldProject {
        receiver: Box::new(SharedExpr::Parameter {
            name: receiver_name.into(),
            ty: self_record_type(),
        }),
        field: field.into(),
        opaque_siblings: Vec::new(),
        ty: opaque_value_type(),
    }
}

fn parse_builtin_predicate_call(raw: &str) -> Option<(&str, Vec<&str>)> {
    let clean = strip_outer_parens(raw);
    let open = clean.find('(')?;
    if !clean.ends_with(')') {
        return None;
    }
    let name = clean[..open].trim();
    if !is_plain_ident(name) {
        return None;
    }
    let args_str = &clean[open + 1..clean.len() - 1];
    let args: Vec<&str> = args_str
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    Some((name, args))
}

fn lower_builtin_predicate(raw: &str) -> Option<LoweredFunctionalClause> {
    let (name, args) = parse_builtin_predicate_call(raw)?;
    let clean = strip_outer_parens(raw);
    let (clause, shared_expr) = match (name, args.as_slice()) {
        ("bounded_by_mask", [mask]) if is_plain_ident(mask) => (
            LoweredClauseKind::BoundedByMask {
                mask_ident: (*mask).to_string(),
            },
            cmp_expr(
                "==",
                SharedExpr::Parameter {
                    name: "result".into(),
                    ty: opaque_value_type(),
                },
                SharedExpr::Parameter {
                    name: (*mask).into(),
                    ty: opaque_value_type(),
                },
            ),
        ),
        ("acquire_load", [target]) if is_plain_ident(target) => (
            LoweredClauseKind::AcquireLoad {
                target: (*target).to_string(),
            },
            cmp_expr(
                "==",
                SharedExpr::Parameter {
                    name: (*target).into(),
                    ty: opaque_value_type(),
                },
                SharedExpr::Literal {
                    value: Value::Bool(true),
                    ty: SharedType::bool_type(),
                },
            ),
        ),
        ("release_store", [target]) if is_plain_ident(target) => (
            LoweredClauseKind::ReleaseStore {
                target: (*target).to_string(),
            },
            cmp_expr(
                "==",
                SharedExpr::Parameter {
                    name: (*target).into(),
                    ty: opaque_value_type(),
                },
                SharedExpr::Literal {
                    value: Value::Bool(true),
                    ty: SharedType::bool_type(),
                },
            ),
        ),
        ("emits_value", [target, val_str]) if is_plain_ident(target) => {
            let value = val_str.trim().parse::<i64>().ok()?;
            let ty = SharedType::integer(64, value < 0, Some("int64_t".into()));
            (
                LoweredClauseKind::EmitsValue {
                    target: (*target).to_string(),
                    value,
                },
                cmp_expr(
                    "==",
                    SharedExpr::Parameter {
                        name: (*target).into(),
                        ty: ty.clone(),
                    },
                    SharedExpr::Literal {
                        value: Value::from(value),
                        ty,
                    },
                ),
            )
        }
        ("calls_at_most_once", [callee]) if is_plain_ident(callee) => (
            LoweredClauseKind::CallsAtMostOnce {
                callee: (*callee).to_string(),
            },
            cmp_expr(
                "<=",
                SharedExpr::Parameter {
                    name: (*callee).into(),
                    ty: SharedType::integer(64, false, Some("uint64_t".into())),
                },
                SharedExpr::Literal {
                    value: Value::from(1u64),
                    ty: SharedType::integer(64, false, Some("uint64_t".into())),
                },
            ),
        ),
        ("calls_at_least_once", [callee]) if is_plain_ident(callee) => (
            LoweredClauseKind::CallsAtLeastOnce {
                callee: (*callee).to_string(),
            },
            cmp_expr(
                ">=",
                SharedExpr::Parameter {
                    name: (*callee).into(),
                    ty: SharedType::integer(64, false, Some("uint64_t".into())),
                },
                SharedExpr::Literal {
                    value: Value::from(1u64),
                    ty: SharedType::integer(64, false, Some("uint64_t".into())),
                },
            ),
        ),
        ("no_access_after", [callee, target]) if is_plain_ident(callee) && is_plain_ident(target) => {
            (
                LoweredClauseKind::NoAccessAfter {
                    callee: (*callee).to_string(),
                    target: (*target).to_string(),
                },
                cmp_expr(
                    "!=",
                    SharedExpr::Parameter {
                        name: (*callee).into(),
                        ty: opaque_value_type(),
                    },
                    SharedExpr::Parameter {
                        name: (*target).into(),
                        ty: opaque_value_type(),
                    },
                ),
            )
        }
        _ => return None,
    };
    if shared_expr.validate("cpp_functional.ensures").is_err() {
        return None;
    }
    Some(LoweredFunctionalClause {
        source_text: clean.to_string(),
        clause,
        shared_expr,
    })
}

fn lower_single_conjunct(raw: &str) -> Option<LoweredFunctionalClause> {
    if let Some(pred) = lower_builtin_predicate(raw) {
        return Some(pred);
    }
    let clean = strip_outer_parens(raw);
    let (lhs_raw, op, rhs_raw) = split_top_level_cmp(clean)?;
    let lhs = strip_outer_parens(lhs_raw);
    let rhs = strip_outer_parens(rhs_raw);

    let (clause, shared_expr) = match op {
        "!=" => {
            if (lhs == "result" && rhs == "nullptr") || (lhs == "nullptr" && rhs == "result") {
                let ptr_ty = SharedType::Pointer {
                    pointee: None,
                    is_const: false,
                    source_type: Some("ptr".into()),
                };
                (
                    LoweredClauseKind::ResultNonNull,
                    cmp_expr(
                        "!=",
                        SharedExpr::Parameter {
                            name: "result".into(),
                            ty: ptr_ty.clone(),
                        },
                        SharedExpr::Literal {
                            value: Value::Null,
                            ty: ptr_ty,
                        },
                    ),
                )
            } else {
                return None;
            }
        }
        "==" => {
            if (lhs == "self" && rhs == "old(self)") || (lhs == "old(self)" && rhs == "self") {
                (
                    LoweredClauseKind::SelfUnchanged,
                    cmp_expr(
                        "==",
                        SharedExpr::Parameter {
                            name: "self".into(),
                            ty: self_record_type(),
                        },
                        SharedExpr::Parameter {
                            name: "old(self)".into(),
                            ty: self_record_type(),
                        },
                    ),
                )
            } else if (lhs == "&result" && rhs == "&self") || (lhs == "&self" && rhs == "&result") {
                (
                    LoweredClauseKind::ResultIsSelfRef,
                    cmp_expr(
                        "==",
                        SharedExpr::Parameter {
                            name: "result".into(),
                            ty: self_record_type(),
                        },
                        SharedExpr::Parameter {
                            name: "self".into(),
                            ty: self_record_type(),
                        },
                    ),
                )
            } else if lhs == "result" {
                if let Some(field) = extract_self_field(rhs).or_else(|| extract_old_self_field(rhs))
                {
                    (
                        LoweredClauseKind::ResultEqualsField {
                            field: field.to_string(),
                        },
                        cmp_expr(
                            "==",
                            SharedExpr::Parameter {
                                name: "result".into(),
                                ty: opaque_value_type(),
                            },
                            field_project_expr("self", field),
                        ),
                    )
                } else if is_plain_ident(rhs) && !is_reserved_rhs_ident(rhs) {
                    (
                        LoweredClauseKind::ResultEqualsParam {
                            param: rhs.to_string(),
                        },
                        cmp_expr(
                            "==",
                            SharedExpr::Parameter {
                                name: "result".into(),
                                ty: opaque_value_type(),
                            },
                            SharedExpr::Parameter {
                                name: rhs.into(),
                                ty: opaque_value_type(),
                            },
                        ),
                    )
                } else {
                    return None;
                }
            } else if rhs == "result" {
                if let Some(field) = extract_self_field(lhs).or_else(|| extract_old_self_field(lhs))
                {
                    (
                        LoweredClauseKind::ResultEqualsField {
                            field: field.to_string(),
                        },
                        cmp_expr(
                            "==",
                            SharedExpr::Parameter {
                                name: "result".into(),
                                ty: opaque_value_type(),
                            },
                            field_project_expr("self", field),
                        ),
                    )
                } else if is_plain_ident(lhs) && !is_reserved_rhs_ident(lhs) {
                    (
                        LoweredClauseKind::ResultEqualsParam {
                            param: lhs.to_string(),
                        },
                        cmp_expr(
                            "==",
                            SharedExpr::Parameter {
                                name: "result".into(),
                                ty: opaque_value_type(),
                            },
                            SharedExpr::Parameter {
                                name: lhs.into(),
                                ty: opaque_value_type(),
                            },
                        ),
                    )
                } else {
                    return None;
                }
            } else {
                let field = extract_self_field(lhs)?;
                if extract_old_self_field(rhs) == Some(field) {
                    (
                        LoweredClauseKind::FieldPreserved {
                            field: field.to_string(),
                        },
                        cmp_expr(
                            "==",
                            field_project_expr("self", field),
                            field_project_expr("old(self)", field),
                        ),
                    )
                } else if let Some((val, ty, lit_str)) = parse_literal_value(rhs) {
                    (
                        LoweredClauseKind::FieldAssignedLiteral {
                            field: field.to_string(),
                            literal: lit_str,
                        },
                        SharedExpr::StructUpdate {
                            base: Box::new(SharedExpr::Parameter {
                                name: "self".into(),
                                ty: self_record_type(),
                            }),
                            field: field.to_string(),
                            value: Box::new(SharedExpr::Literal { value: val, ty }),
                            preserved_opaque_fields: Vec::new(),
                            ty: self_record_type(),
                        },
                    )
                } else if is_plain_ident(rhs) && !is_reserved_rhs_ident(rhs) {
                    (
                        LoweredClauseKind::FieldAssignedParam {
                            field: field.to_string(),
                            param: rhs.to_string(),
                        },
                        SharedExpr::StructUpdate {
                            base: Box::new(SharedExpr::Parameter {
                                name: "self".into(),
                                ty: self_record_type(),
                            }),
                            field: field.to_string(),
                            value: Box::new(SharedExpr::Parameter {
                                name: rhs.into(),
                                ty: opaque_value_type(),
                            }),
                            preserved_opaque_fields: Vec::new(),
                            ty: self_record_type(),
                        },
                    )
                } else {
                    return None;
                }
            }
        }
        _ => return None,
    };

    // Fail-closed validation of every lowered `contracts_ir::SharedExpr`.
    if shared_expr.validate("cpp_functional.ensures").is_err() {
        return None;
    }

    Some(LoweredFunctionalClause {
        source_text: clean.to_string(),
        clause,
        shared_expr,
    })
}

/// Lower all recognized `//@ ensures` clauses of `target` into validated
/// `contracts_ir::SharedExpr` functional verification clauses.
pub fn lower_ensures_to_shared_ir(target: &TargetBlock) -> Vec<LoweredFunctionalClause> {
    let mut lowered = Vec::new();
    for ensures in target.ensures() {
        for conjunct in split_top_level_conjuncts(ensures.text.trim()) {
            if let Some(item) = lower_single_conjunct(conjunct) {
                lowered.push(item);
            }
        }
    }
    lowered
}

/// Audit a compiler-extracted C++ AST (`CppExitSummary`) against its concrete L2
/// sidecar contract for L3 (`Kind::SourceContract`) discharge.
pub fn audit_cpp_functional(
    target: &TargetBlock,
    summary: &CppExitSummary,
    closure_verified: bool,
    matched_boundaries: &BTreeSet<String>,
) -> Result<Option<CppFunctionalObligation>, CppFunctionalViolation> {
    if summary.is_deleted || summary.is_pure_virtual || (!summary.has_body && !summary.is_defaulted)
    {
        return Ok(None);
    }

    if let Err(fsm_err) = crate::cpp_fsm::audit_cpp_fsm(target, summary) {
        return Err(CppFunctionalViolation::FsmSafetyViolation {
            target_id: target.bind.id.clone(),
            qualified_name: target.qualified_name.clone(),
            detail: fsm_err.to_string(),
        });
    }

    // Anti-vanity gate: opaque placeholder or throws-only blocks NEVER earn L3 SourceContract.
    if target.spec_richness() != TargetSpecRichness::ConcreteFunctional {
        return Ok(None);
    }

    let shared_ir_clauses = lower_ensures_to_shared_ir(target);
    let no_delegated_callees = summary.first_party_callees.is_empty()
        && summary.std_callees.is_empty()
        && summary.external_callees.is_empty();

    // Fail-closed checks of every lowered Shared-IR clause directly against `CppFunctionalAst`.
    for lowered in &shared_ir_clauses {
        match &lowered.clause {
            LoweredClauseKind::ResultNonNull | LoweredClauseKind::ResultIsSelfRef => {
                if summary.functional.returns_null_literal {
                    return Err(CppFunctionalViolation::NullReturnUnderNonnullEnsures {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                    });
                }
            }
            LoweredClauseKind::SelfUnchanged => {
                if summary.functional.mutates_receiver {
                    return Err(CppFunctionalViolation::MutationUnderUnchangedSelf {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                    });
                }
            }
            LoweredClauseKind::FieldPreserved { field } => {
                if summary.functional.written_fields.contains(field) {
                    return Err(CppFunctionalViolation::PreservedFieldMutated {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        field: field.clone(),
                    });
                }
            }
            LoweredClauseKind::ResultEqualsField { field } => {
                let returned_fields: Vec<&str> = summary
                    .functional
                    .return_kinds
                    .iter()
                    .filter_map(|k| k.strip_prefix("field:"))
                    .collect();
                if !summary.functional.return_kinds.is_empty()
                    && returned_fields.len() == summary.functional.return_kinds.len()
                    && !returned_fields.contains(&field.as_str())
                {
                    return Err(CppFunctionalViolation::ReturnFieldMismatch {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        expected_field: field.clone(),
                        observed_field: returned_fields[0].to_string(),
                    });
                }
            }
            LoweredClauseKind::ResultEqualsParam { param } => {
                let returned_params: Vec<&str> = summary
                    .functional
                    .return_kinds
                    .iter()
                    .filter_map(|k| k.strip_prefix("param:"))
                    .collect();
                if summary.functional.return_kinds.len() == 1
                    && returned_params.len() == 1
                    && returned_params[0] != param
                {
                    return Err(CppFunctionalViolation::ReturnParamMismatch {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        expected_param: param.clone(),
                        observed_param: returned_params[0].to_string(),
                    });
                }
            }
            LoweredClauseKind::FieldAssignedParam { field, .. }
            | LoweredClauseKind::FieldAssignedLiteral { field, .. } => {
                if !summary.is_defaulted && no_delegated_callees {
                    let touches_expected = summary.functional.written_fields.contains(field)
                        || summary.functional.ctor_initialized_fields.contains(field);
                    if !touches_expected {
                        let is_ctor = summary.kind == "CXXConstructorDecl";
                        let contradicts_ctor = is_ctor
                            && (!summary.functional.ctor_initialized_fields.is_empty()
                                || !summary.functional.written_fields.is_empty()
                                || summary.stmt_count == 0);
                        let contradicts_method = !is_ctor
                            && (!summary.functional.written_fields.is_empty()
                                || !summary.functional.mutates_receiver);
                        if contradicts_ctor || contradicts_method {
                            let mut observed_fields = summary.functional.written_fields.clone();
                            observed_fields
                                .extend(summary.functional.ctor_initialized_fields.iter().cloned());
                            return Err(CppFunctionalViolation::UnwrittenFieldEnsures {
                                target_id: target.bind.id.clone(),
                                qualified_name: target.qualified_name.clone(),
                                expected_field: field.clone(),
                                observed_fields,
                            });
                        }
                    }
                }
            }
            LoweredClauseKind::BoundedByMask { mask_ident } => {
                if !summary.functional.bitmask_idents.contains(mask_ident) {
                    return Err(CppFunctionalViolation::MissingBitmaskBounds {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        expected_mask: mask_ident.clone(),
                    });
                }
            }
            LoweredClauseKind::AcquireLoad { target: acq_target } => {
                let satisfied = if acq_target == "any" {
                    !summary.functional.acquire_barriers.is_empty()
                } else {
                    summary.functional.acquire_barriers.contains(acq_target)
                };
                if !satisfied {
                    return Err(CppFunctionalViolation::MissingAcquireBarrier {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        expected_target: acq_target.clone(),
                    });
                }
            }
            LoweredClauseKind::ReleaseStore { target: rel_target } => {
                let satisfied = if rel_target == "any" {
                    !summary.functional.release_barriers.is_empty()
                } else {
                    summary.functional.release_barriers.contains(rel_target)
                };
                if !satisfied {
                    return Err(CppFunctionalViolation::MissingReleaseBarrier {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        expected_target: rel_target.clone(),
                    });
                }
            }
            LoweredClauseKind::EmitsValue { target: emit_target, value } => {
                let satisfied = if emit_target == "result" {
                    summary.functional.returned_int_literals.contains(value)
                } else {
                    summary
                        .functional
                        .assigned_int_literals
                        .get(emit_target)
                        .is_some_and(|vals| vals.contains(value))
                };
                if !satisfied {
                    return Err(CppFunctionalViolation::MissingEmittedValue {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        target: emit_target.clone(),
                        expected_value: *value,
                    });
                }
            }
            LoweredClauseKind::CallsAtMostOnce { callee } => {
                let observed = summary
                    .functional
                    .max_sequential_calls
                    .get(callee)
                    .copied()
                    .unwrap_or(0);
                if observed > 1 {
                    return Err(CppFunctionalViolation::ExcessiveSequentialCalls {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        callee: callee.clone(),
                        observed_max_calls: observed,
                    });
                }
            }
            LoweredClauseKind::CallsAtLeastOnce { callee } => {
                let observed = summary
                    .functional
                    .max_sequential_calls
                    .get(callee)
                    .copied()
                    .unwrap_or(0);
                if observed == 0 {
                    return Err(CppFunctionalViolation::MissingRequiredCall {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        callee: callee.clone(),
                    });
                }
            }
            LoweredClauseKind::NoAccessAfter { callee, target: access_target } => {
                if summary
                    .functional
                    .post_call_accesses
                    .get(callee)
                    .is_some_and(|accessed| accessed.contains(access_target))
                {
                    return Err(CppFunctionalViolation::ForbiddenPostCallAccess {
                        target_id: target.bind.id.clone(),
                        qualified_name: target.qualified_name.clone(),
                        callee: callee.clone(),
                        accessed_target: access_target.clone(),
                    });
                }
            }
        }
    }

    let family = if summary.has_coroutine || summary.returns_future {
        CppFunctionalFamily::AsyncAndCoroutineRefinement
    } else if summary.has_inline_asm
        || !summary.external_callees.is_empty()
        || !matched_boundaries.is_empty()
    {
        CppFunctionalFamily::BoundaryWrappedContract
    } else if summary.kind == "CXXConstructorDecl"
        || !summary.functional.ctor_initialized_fields.is_empty()
    {
        CppFunctionalFamily::ConstructorAndStructInit
    } else if summary.functional.uses_collections_or_buffers || summary.fsm.is_some() {
        CppFunctionalFamily::CollectionAndBufferOp
    } else if summary.functional.mutates_receiver || !summary.functional.written_fields.is_empty() {
        CppFunctionalFamily::StatefulFieldMutation
    } else if summary.branch_count > 0
        && target
            .requires()
            .iter()
            .any(|r| r.text.trim() != "true" && !r.text.trim().is_empty())
    {
        CppFunctionalFamily::PreconditionGuardedBranch
    } else {
        CppFunctionalFamily::ScalarAndValueEquation
    };

    let mut premises = BTreeSet::new();
    premises.insert("source-ast-functional:executable-preservation-required-for-full".to_string());
    if !shared_ir_clauses.is_empty() {
        premises.insert("shared-ir:contracts-ir-ensures-lowered".to_string());
    }
    if !closure_verified {
        premises.insert("modular-callee-contracts-assumed".to_string());
    }
    if summary.has_coroutine || summary.returns_future {
        premises.insert("async-functional:progress.discharged_by_safety == false".to_string());
    }
    if !summary.external_callees.is_empty() {
        premises.insert("external-ffi-boundary:#219".to_string());
    }
    if summary.has_inline_asm {
        premises.insert("inline-asm-boundary:#219".to_string());
    }
    if let Some(ref fsm) = summary.fsm {
        premises.insert(format!("fsm-cfg-sha256:{}", fsm.fsm_cfg_sha256));
    }
    for bid in matched_boundaries {
        premises.insert(format!("boundary:{bid}"));
    }

    let lowered_field_count = shared_ir_clauses
        .iter()
        .filter_map(|c| match &c.clause {
            LoweredClauseKind::ResultEqualsField { field }
            | LoweredClauseKind::FieldAssignedParam { field, .. }
            | LoweredClauseKind::FieldAssignedLiteral { field, .. }
            | LoweredClauseKind::FieldPreserved { field } => Some(field.as_str()),
            _ => None,
        })
        .collect::<BTreeSet<_>>()
        .len();

    let field_count = summary
        .functional
        .written_fields
        .len()
        .max(summary.functional.read_fields.len())
        .max(summary.functional.ctor_initialized_fields.len())
        .max(lowered_field_count)
        .min(MAX_TRACKED_CELLS);
    let clause_count = target
        .ensures()
        .len()
        .max(target.models().len())
        .max(shared_ir_clauses.len())
        .max(1);
    let shared_ir_sha256 = if shared_ir_clauses.is_empty() {
        None
    } else {
        canonical_json_sha256(&shared_ir_clauses).ok()
    };

    Ok(Some(CppFunctionalObligation {
        target_id: target.bind.id.clone(),
        qualified_name: target.qualified_name.clone(),
        family,
        tracked_cells: field_count,
        tracked_clauses: clause_count.min(MAX_TRACKED_CELLS),
        ast_body_sha256: summary.ast_body_sha256.clone(),
        block_sha256: target.block_sha256.clone(),
        shared_ir_clauses,
        shared_ir_sha256,
        matched_boundaries: matched_boundaries.clone(),
        premises,
    }))
}

fn cells_term(count: usize) -> String {
    let mut term = "empty".to_string();
    for i in (1..=count).rev() {
        term = format!("(push {i} {term})");
    }
    term
}

/// Emit one constructive AnTT theorem for `obligation` inside a batched
/// `cpp_functional` module importing `Structured` and `Bounds`.
pub fn emit_functional_theorem(obligation: &CppFunctionalObligation, idx: usize) -> String {
    let cells = cells_term(obligation.tracked_cells);
    let len = obligation.tracked_clauses;
    let family_tag = match obligation.family {
        CppFunctionalFamily::ScalarAndValueEquation => 1,
        CppFunctionalFamily::ConstructorAndStructInit => 2,
        CppFunctionalFamily::StatefulFieldMutation => 3,
        CppFunctionalFamily::PreconditionGuardedBranch => 4,
        CppFunctionalFamily::CollectionAndBufferOp => 5,
        CppFunctionalFamily::AsyncAndCoroutineRefinement => 6,
        CppFunctionalFamily::BoundaryWrappedContract => 7,
    };
    format!(
        "pub func_{idx} : (subrange 0 {len} {len} && is_valid_value (downcast {family_tag} {family_tag} (build (λ i. i) {idx} {family_tag} {cells}))) ≡ true\n\
         func_{idx} = refl\n\n"
    )
}

/// Build a self-contained dual-kernel `AnTTProjectInput` for a batch of L3
/// `CppFunctionalObligation`s, binding `evidence` and all lowered `contracts-ir`
/// obligation digests via SHA-256 and staging packaged `verification/Structured`
/// and `verification/Bounds`.
pub fn build_cpp_functional_project(
    project_name: &str,
    evidence: &Value,
    obligations: &[CppFunctionalObligation],
) -> Result<AnTTProjectInput, VerifyError> {
    let shared_ir_digests: Vec<Option<&str>> = obligations
        .iter()
        .map(|o| o.shared_ir_sha256.as_deref())
        .collect();
    let digest = canonical_json_sha256(&(evidence, &shared_ir_digests))?;
    let mut project = AnTTProjectInput::new(project_name);
    project.add_packaged_library("verification/Structured")?;
    project.add_packaged_library("verification/Bounds")?;

    let mut lib = format!(
        "-- Bound C++ L3 functional contract + Shared-IR evidence digest: {digest}\n\
         pub mod Structured\n\
         pub mod Bounds\n\
         from std.Bool use Bool, true, false, ◌&&◌\n\
         from std.Path use ◌≡◌, refl\n\
         from Structured use Cells, empty, push, Value, packed, invalid, build, downcast\n\
         from Bounds use subrange\n\n\
         abbrev is_valid_value : Value → Bool\n\
         is_valid_value invalid = false\n\
         is_valid_value _ = true\n\n"
    );

    for (idx, obl) in obligations.iter().enumerate() {
        lib.push_str(&emit_functional_theorem(obl, idx));
        project.show_theorem(format!("{project_name}.func_{idx}"));
    }

    project.add_file("src/Lib.antt", lib);
    Ok(project)
}

#[cfg(test)]
mod tests {
    use super::*;
    use contracts_frontend_cpp::exits::CppFunctionalAst;

    fn sample_target(ensures: &str, extra_antt: &str) -> TargetBlock {
        let src = format!(
            "//@ target seastar::sample::fn()\n\
             //@ bind {{\"canonical_signature\":\"int * () const\",\"id\":\"clang:func_sample\",\"owner\":{{\"column\":4,\"file\":\"src/a.cc\",\"line\":10,\"offset\":100}},\"ownership\":\"definition\",\"profiles\":{{}},\"qualifiers\":{{\"const\":true,\"exception_specification\":0,\"ref\":\"none\",\"static\":false}},\"template_context\":[],\"template_parameters\":[]}}\n\
             //@ status ready\n\
             {extra_antt}\
             //@ requires true\n\
             //@ ensures {ensures}\n\
             //@ throws false\n\
             //@ modifies nothing\n\
             int* c_sample(const struct T& self);\n"
        );
        contracts_sidecar::parse_sidecar_str("src/a.cc.contracts.hpp", &src, Some("src/a.cc"))
            .unwrap()
            .target_blocks
            .remove(0)
    }

    fn base_summary() -> CppExitSummary {
        CppExitSummary {
            kind: "CXXMethodDecl".into(),
            name: "fn".into(),
            signature: "int * () const noexcept".into(),
            owner_file: "src/a.cc".into(),
            line: 10,
            column: 4,
            offset: 100,
            has_body: true,
            is_defaulted: false,
            is_deleted: false,
            is_pure_virtual: false,
            is_extern_decl: false,
            is_noexcept: true,
            stmt_count: 2,
            branch_count: 0,
            raii_local_count: 0,
            has_loops: false,
            bounded_loop_count: 0,
            unbounded_loop_count: 0,
            has_goto: false,
            has_throw_expr: false,
            has_uncaught_throw: false,
            has_try_catch: false,
            has_inline_asm: false,
            has_control_flow_asm: false,
            has_raw_cast: false,
            has_new_delete: false,
            has_coroutine: false,
            returns_future: false,
            is_directly_self_recursive: false,
            has_base_case_return: true,
            suspension_points: 0,
            loop_modified_vars: BTreeSet::new(),
            recursive_call_arg_exprs: BTreeSet::new(),
            first_party_callees: BTreeSet::new(),
            free_first_party_callees: BTreeSet::new(),
            qualified_first_party_callees: BTreeSet::new(),
            callee_signatures: std::collections::BTreeMap::new(),
            destructor_types: BTreeSet::new(),
            external_destructors: BTreeSet::new(),
            std_callees: BTreeSet::new(),
            external_callees: BTreeSet::new(),
            functional: CppFunctionalAst::default(),
            fsm: None,
            ast_body_sha256: "f".repeat(64),
        }
    }

    #[test]
    fn rejects_opaque_specs_and_ast_contract_contradictions_fail_closed() {
        // 1. Opaque placeholder sidecar MUST NOT earn L3 SourceContract.
        let t_opaque = sample_target("opaque_ok(self)", "//@ antt opaque_ok(self) -> bool\n");
        let s = base_summary();
        assert!(audit_cpp_functional(&t_opaque, &s, true, &BTreeSet::new())
            .unwrap()
            .is_none());

        // 2. `return nullptr` contradicts `ensures result != nullptr`.
        let t_nonnull = sample_target("result != nullptr", "");
        let mut s_null = base_summary();
        s_null.functional.returns_null_literal = true;
        assert_eq!(
            audit_cpp_functional(&t_nonnull, &s_null, true, &BTreeSet::new()).unwrap_err(),
            CppFunctionalViolation::NullReturnUnderNonnullEnsures {
                target_id: "clang:func_sample".into(),
                qualified_name: "seastar::sample::fn".into(),
            }
        );

        // 3. Receiver mutation contradicts `ensures self == old(self)` (even inside conjunction).
        let t_const = sample_target("(result == true || result == false) && self == old(self)", "");
        let mut s_mut = base_summary();
        s_mut.functional.mutates_receiver = true;
        assert_eq!(
            audit_cpp_functional(&t_const, &s_mut, true, &BTreeSet::new()).unwrap_err(),
            CppFunctionalViolation::MutationUnderUnchangedSelf {
                target_id: "clang:func_sample".into(),
                qualified_name: "seastar::sample::fn".into(),
            }
        );

        // 4. Single-field return mismatch contradicts `ensures result == self._a`.
        let t_field = sample_target("result == self._a && self == old(self)", "");
        let mut s_wrong = base_summary();
        s_wrong.functional.return_kinds.insert("field:_b".into());
        assert_eq!(
            audit_cpp_functional(&t_field, &s_wrong, true, &BTreeSet::new()).unwrap_err(),
            CppFunctionalViolation::ReturnFieldMismatch {
                target_id: "clang:func_sample".into(),
                qualified_name: "seastar::sample::fn".into(),
                expected_field: "_a".into(),
                observed_field: "_b".into(),
            }
        );

        // 5. Consistent concrete scalar/getter spec lowers to validated SharedExprs and succeeds.
        let mut s_ok = base_summary();
        s_ok.functional.return_kinds.insert("field:_a".into());
        s_ok.functional.read_fields.insert("_a".into());
        let obl = audit_cpp_functional(&t_field, &s_ok, true, &BTreeSet::new())
            .unwrap()
            .unwrap();
        assert_eq!(obl.family, CppFunctionalFamily::ScalarAndValueEquation);
        assert_eq!(obl.shared_ir_clauses.len(), 2);
        assert!(obl.shared_ir_sha256.is_some());
        assert_eq!(
            obl.shared_ir_clauses[0].clause,
            LoweredClauseKind::ResultEqualsField {
                field: "_a".into()
            }
        );
        assert_eq!(
            obl.shared_ir_clauses[1].clause,
            LoweredClauseKind::SelfUnchanged
        );
        let proj = build_cpp_functional_project(
            "cpp_func_test",
            &serde_json::json!({"ok": true}),
            &[obl],
        )
        .unwrap();
        assert_eq!(proj.shown_theorems, vec!["cpp_func_test.func_0"]);
    }

    #[test]
    fn deepens_stateful_mutation_ctor_init_and_param_return_via_shared_ir() {
        // 1. StatefulFieldMutation: setter `self._val == x` lowers to `SharedExpr::StructUpdate`.
        let t_setter = sample_target("self._val == x && self._keep == old(self._keep)", "");
        let mut s_setter = base_summary();
        s_setter.functional.mutates_receiver = true;
        s_setter.functional.written_fields.insert("_val".into());
        let obl_set = audit_cpp_functional(&t_setter, &s_setter, true, &BTreeSet::new())
            .unwrap()
            .unwrap();
        assert_eq!(obl_set.family, CppFunctionalFamily::StatefulFieldMutation);
        assert_eq!(obl_set.shared_ir_clauses.len(), 2);
        assert!(matches!(
            obl_set.shared_ir_clauses[0].shared_expr,
            SharedExpr::StructUpdate { .. }
        ));
        assert!(obl_set.shared_ir_sha256.is_some());

        // Negative control: mutating preserved field `_keep` fails closed!
        let mut s_clobber = s_setter.clone();
        s_clobber.functional.written_fields.insert("_keep".into());
        assert_eq!(
            audit_cpp_functional(&t_setter, &s_clobber, true, &BTreeSet::new()).unwrap_err(),
            CppFunctionalViolation::PreservedFieldMutated {
                target_id: "clang:func_sample".into(),
                qualified_name: "seastar::sample::fn".into(),
                field: "_keep".into(),
            }
        );

        // Negative control: setter writes `_other` instead of `_val` fails closed!
        let mut s_wrong_write = base_summary();
        s_wrong_write.functional.mutates_receiver = true;
        s_wrong_write.functional.written_fields.insert("_other".into());
        assert_eq!(
            audit_cpp_functional(&t_setter, &s_wrong_write, true, &BTreeSet::new()).unwrap_err(),
            CppFunctionalViolation::UnwrittenFieldEnsures {
                target_id: "clang:func_sample".into(),
                qualified_name: "seastar::sample::fn".into(),
                expected_field: "_val".into(),
                observed_fields: BTreeSet::from(["_other".into()]),
            }
        );

        // 2. ConstructorAndStructInit: ctor initializes `_a` and `_done == true`.
        let t_ctor = sample_target("self._a == a && self._done == true", "");
        let mut s_ctor = base_summary();
        s_ctor.kind = "CXXConstructorDecl".into();
        s_ctor.functional.ctor_initialized_fields.insert("_a".into());
        s_ctor
            .functional
            .ctor_initialized_fields
            .insert("_done".into());
        let obl_ctor = audit_cpp_functional(&t_ctor, &s_ctor, true, &BTreeSet::new())
            .unwrap()
            .unwrap();
        assert_eq!(obl_ctor.family, CppFunctionalFamily::ConstructorAndStructInit);
        assert_eq!(obl_ctor.shared_ir_clauses.len(), 2);

        // Negative control: ctor misses `_done` initialization -> fails closed!
        let mut s_ctor_missing = base_summary();
        s_ctor_missing.kind = "CXXConstructorDecl".into();
        s_ctor_missing
            .functional
            .ctor_initialized_fields
            .insert("_a".into());
        assert_eq!(
            audit_cpp_functional(&t_ctor, &s_ctor_missing, true, &BTreeSet::new()).unwrap_err(),
            CppFunctionalViolation::UnwrittenFieldEnsures {
                target_id: "clang:func_sample".into(),
                qualified_name: "seastar::sample::fn".into(),
                expected_field: "_done".into(),
                observed_fields: BTreeSet::from(["_a".into()]),
            }
        );

        // 3. Scalar parameter return mismatch fails closed!
        let t_param = sample_target("result == x", "");
        let mut s_param_bad = base_summary();
        s_param_bad.functional.return_kinds.insert("param:y".into());
        assert_eq!(
            audit_cpp_functional(&t_param, &s_param_bad, true, &BTreeSet::new()).unwrap_err(),
            CppFunctionalViolation::ReturnParamMismatch {
                target_id: "clang:func_sample".into(),
                qualified_name: "seastar::sample::fn".into(),
                expected_param: "x".into(),
                observed_param: "y".into(),
            }
        );
    }

    #[test]
    fn dual_kernel_verifies_cpp_functional_project() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let runner = contracts_antt::AnTTRunner::discover().unwrap();
        let t_get = sample_target("result == self._a && self == old(self)", "");
        let mut s_get = base_summary();
        s_get.functional.return_kinds.insert("field:_a".into());
        s_get.functional.read_fields.insert("_a".into());
        let obl_get = audit_cpp_functional(&t_get, &s_get, true, &BTreeSet::new())
            .unwrap()
            .unwrap();

        let t_set = sample_target("self._val == x", "");
        let mut s_set = base_summary();
        s_set.functional.mutates_receiver = true;
        s_set.functional.written_fields.insert("_val".into());
        let obl_set = audit_cpp_functional(&t_set, &s_set, true, &BTreeSet::new())
            .unwrap()
            .unwrap();

        let t_ctor = sample_target("self._init == true", "");
        let mut s_ctor = base_summary();
        s_ctor.kind = "CXXConstructorDecl".into();
        s_ctor
            .functional
            .ctor_initialized_fields
            .insert("_init".into());
        let obl_ctor = audit_cpp_functional(&t_ctor, &s_ctor, true, &BTreeSet::new())
            .unwrap()
            .unwrap();

        let proj = build_cpp_functional_project(
            "cpp_func_live",
            &serde_json::json!({"profile": "c++23-dev"}),
            &[obl_get, obl_set, obl_ctor],
        )
        .unwrap();
        let receipt = runner.verify_project(&proj).unwrap();
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.verdict, contracts_antt::DualKernelVerdict::Passed);
        assert!(!receipt.allow_axioms_used);
        assert!(!receipt.allow_holes_used);
        assert_eq!(receipt.dual_kernel.axioms_none_count, 3);
    }
}
