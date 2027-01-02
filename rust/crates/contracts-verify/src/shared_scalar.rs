//! Shared cross-language scalar verification & dual-kernel AnTT/Rattle bridge.
//!
//! Consumes real extracted `SharedVerificationUnit`s from:
//! - C++ frontend (`contracts_frontend_cpp::cpp191::to_shared_verification_unit` + `IrFunction` + sidecar contracts)
//! - Rust frontend (`contracts_frontend_rust::shared_ir::SharedVerificationUnit` + `RustExtractionReport` + `#[contract]` clauses)
//!
//! Performs two independent traversals over every unit's body:
//! 1. `serialize_shared_expr_to_antt` -> constructive `Scalar.antt` `Expr`/`Code` terms
//! 2. `emit_shared_expr_to_rattle` -> executable Rattle `.rt` body
//!
//! Enforces fail-closed fresh before/after extraction integrity, concrete
//! counterexample extraction (via native evaluator or `execute_ir_function`),
//! `#219` boundary caps, and `progress.discharged_by_safety == false`.

pub mod expectation;
mod witness;

use contracts_antt::{AnTTProjectInput, AnTTReceipt};
use contracts_frontend_cpp::ir::{
    execute_ir_function, ExecOutcomeKind, IrFunction, MachineValue, ReferenceTrace,
};
use contracts_frontend_rust::{
    parse_rust_contract_expr, ArithmeticDomain, ContractBinaryOp, ContractDomain, ContractExpr,
    ContractPhase as RustContractPhase, ContractType, ContractTypeEnv, ContractUnaryOp,
    IntLiteralValue, OverflowMode, SharedExpr, SharedLanguage, SharedType,
    SharedVerificationUnit,
};
use contracts_schema::{
    canonical_json_sha256, AnnotationStatus, ProgressRecord, ProofStatus,
};
use contracts_sidecar::{
    parse_contract_expression, BinaryOp as CppBinaryOp, ContractPhase as CppContractPhase,
    ExprContext, ExprDomainMode, ExprType, TypedExpr, TypedExprKind, UnaryOp as CppUnaryOp,
};
use serde::{Deserialize, Serialize};
use std::borrow::Borrow;
use std::collections::BTreeMap;

use crate::classify::{build_progress_record, classify_with_boundaries};
use crate::engine::AnTTExecutor;
use crate::error::VerifyError;
use crate::model::{ActiveBoundary, VerificationDomain, VerificationTarget};

/// Concrete counterexample witness extracted when a contract fails.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScalarCounterexample {
    pub target_id: String,
    pub arguments: Vec<i128>,
    pub observed_result: Option<i128>,
    pub failed_clause: String,
    pub source: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ir_trace: Option<ReferenceTrace>,
}

/// Generated dual-traversal artifacts for a `SharedVerificationUnit`.
#[derive(Debug, Clone)]
pub struct SharedScalarArtifacts {
    pub target_id: String,
    pub qualified_name: String,
    pub language: SharedLanguage,
    pub unit_fingerprint: String,
    pub theorem_name: String,
    pub antt_program_term: String,
    pub antt_source: String,
    pub rattle_source: String,
    pub project: AnTTProjectInput,
}

/// Sealed source-level verification verdict for a `SharedVerificationUnit`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SharedVerificationVerdict {
    pub schema_version: u32,
    pub kind: String,
    pub guarantee_level: String,
    pub target_id: String,
    pub qualified_name: String,
    pub language: SharedLanguage,
    pub unit_fingerprint: String,
    pub annotation_status: AnnotationStatus,
    pub proof_status: ProofStatus,
    pub progress: ProgressRecord,
    pub active_boundaries: Vec<ActiveBoundary>,
    pub freshness_verified: bool,
    pub theorem_name: Option<String>,
    pub rattle_model_sha256: Option<String>,
    pub antt_receipt: Option<AnTTReceipt>,
    pub counterexample: Option<ScalarCounterexample>,
    pub diagnostic: Option<String>,
    pub verdict_sha256: String,
}

#[derive(Serialize)]
struct SharedVerdictPayload<'a> {
    active_boundaries: &'a [ActiveBoundary],
    annotation_status: AnnotationStatus,
    antt_receipt: &'a Option<AnTTReceipt>,
    counterexample: &'a Option<ScalarCounterexample>,
    diagnostic: &'a Option<String>,
    freshness_verified: bool,
    guarantee_level: &'a str,
    kind: &'a str,
    language: SharedLanguage,
    progress: &'a ProgressRecord,
    proof_status: ProofStatus,
    qualified_name: &'a str,
    rattle_model_sha256: &'a Option<String>,
    schema_version: u32,
    target_id: &'a str,
    theorem_name: &'a Option<String>,
    unit_fingerprint: &'a str,
}

impl SharedVerificationVerdict {
    pub fn compute_sha256(&self) -> Result<String, VerifyError> {
        Ok(canonical_json_sha256(&SharedVerdictPayload {
            active_boundaries: &self.active_boundaries,
            annotation_status: self.annotation_status,
            antt_receipt: &self.antt_receipt,
            counterexample: &self.counterexample,
            diagnostic: &self.diagnostic,
            freshness_verified: self.freshness_verified,
            guarantee_level: &self.guarantee_level,
            kind: &self.kind,
            language: self.language,
            progress: &self.progress,
            proof_status: self.proof_status,
            qualified_name: &self.qualified_name,
            rattle_model_sha256: &self.rattle_model_sha256,
            schema_version: self.schema_version,
            target_id: &self.target_id,
            theorem_name: &self.theorem_name,
            unit_fingerprint: &self.unit_fingerprint,
        })?)
    }

    pub fn verify_integrity(&self) -> Result<(), VerifyError> {
        if self.progress.discharged_by_safety {
            return Err(VerifyError::SafetyCannotDischargeProgress);
        }
        if self.guarantee_level != "source-level-only" {
            return Err(VerifyError::IntegrityViolation(
                "SharedVerificationVerdict guarantee_level must remain `source-level-only`"
                    .to_string(),
            ));
        }
        if self.annotation_status == AnnotationStatus::Pending
            && matches!(self.proof_status, ProofStatus::Proved | ProofStatus::Conditional)
        {
            return Err(VerifyError::PendingAnnotationPromotion {
                target: self.target_id.clone(),
                status: self.proof_status.to_string(),
            });
        }
        if self.proof_status == ProofStatus::Proved && !self.active_boundaries.is_empty() {
            return Err(VerifyError::BoundaryPromotionForbidden {
                target: self.target_id.clone(),
                count: self.active_boundaries.len(),
            });
        }
        let expected = self.compute_sha256()?;
        if self.verdict_sha256 != expected {
            return Err(VerifyError::IntegrityViolation(format!(
                "SharedVerificationVerdict sha256 mismatch: expected `{expected}`, got `{}`",
                self.verdict_sha256
            )));
        }
        Ok(())
    }
}

/// Check whether `ty` is a supported machine scalar integer (`8 | 16 | 32 | 64 | 128` bits).
pub fn is_machine_scalar(ty: &SharedType) -> bool {
    matches!(
        ty,
        SharedType::Integer {
            bits: 8 | 16 | 32 | 64 | 128,
            ..
        }
    )
}

pub(crate) fn bit_modulus_str(bits: u16) -> Result<String, VerifyError> {
    match bits {
        8 => Ok("256".to_string()),
        16 => Ok("65536".to_string()),
        32 => Ok("4294967296".to_string()),
        64 => Ok("18446744073709551616".to_string()),
        128 => Ok("340282366920938463463374607431768211456".to_string()),
        _ => Err(VerifyError::SharedScalar(format!(
            "unsupported scalar bit width {bits}"
        ))),
    }
}

fn sign_bit_str(bits: u16) -> Result<String, VerifyError> {
    match bits {
        8 => Ok("128".to_string()),
        16 => Ok("32768".to_string()),
        32 => Ok("2147483648".to_string()),
        64 => Ok("9223372036854775808".to_string()),
        128 => Ok("170141183460469231731687303715884105728".to_string()),
        _ => Err(VerifyError::SharedScalar(format!(
            "unsupported scalar bit width {bits}"
        ))),
    }
}

fn encode_machine_bits(val: i128, bits: u16, signed: bool) -> Result<u128, VerifyError> {
    if !matches!(bits, 8 | 16 | 32 | 64 | 128) {
        return Err(VerifyError::SharedScalar(format!(
            "unsupported scalar bit width {bits}"
        )));
    }
    if signed {
        let min = if bits == 128 {
            i128::MIN
        } else {
            -(1i128 << (bits - 1))
        };
        let max = if bits == 128 {
            i128::MAX
        } else {
            (1i128 << (bits - 1)) - 1
        };
        if val < min || val > max {
            return Err(VerifyError::SharedScalar(format!(
                "signed literal {val} out of range for i{bits}"
            )));
        }
        if bits == 128 {
            Ok(val as u128)
        } else {
            let mask = (1u128 << bits) - 1;
            Ok((val as u128) & mask)
        }
    } else {
        if val < 0 {
            return Err(VerifyError::SharedScalar(format!(
                "negative literal {val} out of range for u{bits}"
            )));
        }
        let uval = val as u128;
        let max = if bits == 128 {
            u128::MAX
        } else {
            (1u128 << bits) - 1
        };
        if uval > max {
            return Err(VerifyError::SharedScalar(format!(
                "unsigned literal {val} out of range for u{bits}"
            )));
        }
        Ok(uval)
    }
}

fn rattle_type(ty: &SharedType) -> Result<String, VerifyError> {
    match ty {
        SharedType::Integer {
            bits: b @ (8 | 16 | 32 | 64 | 128),
            ..
        } => Ok(format!("u{b}")),
        SharedType::Bool { .. } => Ok("bool".to_string()),
        other => Err(VerifyError::SharedScalar(format!(
            "Rattle scalar backend requires 8/16/32/64/128-bit integer or bool, got {other:?}"
        ))),
    }
}

fn boundary_rattle_type(ty: &SharedType) -> Result<String, VerifyError> {
    match ty {
        SharedType::Bool { .. } | SharedType::Unit { .. } => Ok("u8".to_string()),
        _ => rattle_type(ty),
    }
}

fn expr_type(expr: &SharedExpr) -> &SharedType {
    expr.ty()
}

/// Validate that a `SharedVerificationUnit` fits the checked shared scalar subset.
pub fn validate_shared_scalar_unit(unit: &SharedVerificationUnit) -> Result<(), VerifyError> {
    unit.validate()?;
    if unit.body.is_none() {
        return Err(VerifyError::Unsupported {
            target: unit.id.clone(),
            reason: "SharedVerificationUnit has no extracted scalar body".to_string(),
        });
    }
    let check_ty = |ty: &SharedType| -> bool {
        match unit.language {
            SharedLanguage::Rust => is_machine_scalar(ty) || matches!(ty, SharedType::Bool { .. }),
            SharedLanguage::Cpp => {
                matches!(
                    ty,
                    SharedType::Integer {
                        bits: 8 | 16 | 32 | 64 | 128,
                        signed: false,
                        ..
                    } | SharedType::Bool { .. }
                )
            }
        }
    };
    if !check_ty(&unit.return_type) {
        return Err(VerifyError::Unsupported {
            target: unit.id.clone(),
            reason: format!(
                "return type {:?} outside shared scalar subset for {:?}",
                unit.return_type, unit.language
            ),
        });
    }
    for param in &unit.parameters {
        if param.name.trim().is_empty() {
            return Err(VerifyError::Unsupported {
                target: unit.id.clone(),
                reason: "unnamed parameter needs explicit contract binding".to_string(),
            });
        }
        if !check_ty(&param.ty) {
            return Err(VerifyError::Unsupported {
                target: unit.id.clone(),
                reason: format!(
                    "parameter `{}` type {:?} outside shared scalar subset",
                    param.name, param.ty
                ),
            });
        }
    }
    Ok(())
}

/// Traversal 1: Serialize a `SharedExpr` into a constructive `Scalar.antt` `Expr` term.
pub fn serialize_shared_expr_to_antt(
    expr: &SharedExpr,
    param_indices: &BTreeMap<String, usize>,
) -> Result<String, VerifyError> {
    match expr {
        SharedExpr::Literal { value, ty } => match ty {
            SharedType::Bool { .. } => {
                let b = value.as_bool().ok_or_else(|| {
                    VerifyError::SharedScalar(format!("expected bool literal, got {value}"))
                })?;
                Ok(format!("(literal {})", if b { 1 } else { 0 }))
            }
            SharedType::Integer { bits, signed, .. } => {
                let n = value
                    .as_i64()
                    .map(i128::from)
                    .or_else(|| value.as_u64().map(i128::from))
                    .ok_or_else(|| {
                        VerifyError::SharedScalar(format!("expected integer literal, got {value}"))
                    })?;
                let encoded = encode_machine_bits(n, *bits, *signed)?;
                Ok(format!("(literal {encoded})"))
            }
            other => Err(VerifyError::SharedScalar(format!(
                "non-scalar literal type {other:?}"
            ))),
        },
        SharedExpr::Parameter { name, ty } => {
            let &idx = param_indices.get(name).ok_or_else(|| {
                VerifyError::SharedScalar(format!("unknown parameter `{name}` in body"))
            })?;
            let term = format!("(parameter {idx})");
            if matches!(ty, SharedType::Bool { .. }) {
                Ok(format!("(nonzero {term})"))
            } else {
                Ok(term)
            }
        }
        SharedExpr::Unary {
            operator,
            operand,
            ty,
        } => {
            let inner = serialize_shared_expr_to_antt(operand, param_indices)?;
            match operator.as_str() {
                "!" => Ok(format!("(negate {inner})")),
                "-" => match ty {
                    SharedType::Integer {
                        bits, signed: true, ..
                    } => Ok(format!(
                        "(subtract {} (literal 0) {inner})",
                        bit_modulus_str(*bits)?
                    )),
                    _ => Err(VerifyError::SharedScalar(format!(
                        "unary `-` requires signed integer type, got {ty:?}"
                    ))),
                },
                "+" => Ok(inner),
                other => Err(VerifyError::SharedScalar(format!(
                    "unsupported unary operator `{other}` in Scalar.antt"
                ))),
            }
        }
        SharedExpr::Binary {
            operator,
            left,
            right,
            ty,
            domain,
            requires,
            outcomes,
        } => {
            if outcomes.iter().any(|o| o.is_abnormal()) {
                return Err(VerifyError::SharedScalar(format!(
                    "operator `{operator}` with abnormal outcomes is outside scalar subset"
                )));
            }
            let div_rem_guarded = matches!(operator.as_str(), "/" | "%")
                && requires.len() == 1
                && requires[0] == "nonzero-divisor";
            if !requires.is_empty() && !div_rem_guarded {
                return Err(VerifyError::SharedScalar(format!(
                    "operator `{operator}` with undischarged guards ({requires:?}) is outside scalar subset"
                )));
            }
            let l = serialize_shared_expr_to_antt(left, param_indices)?;
            let r = serialize_shared_expr_to_antt(right, param_indices)?;
            match operator.as_str() {
                "+" | "-" | "*" => {
                    if domain.arithmetic != ArithmeticDomain::Machine
                        || domain.overflow != OverflowMode::Modulo2Bits
                    {
                        return Err(VerifyError::SharedScalar(format!(
                            "operator `{operator}` requires explicit modulo-2^bits wrapping overflow, got {:?}",
                            domain.overflow
                        )));
                    }
                    let SharedType::Integer { bits, .. } = ty else {
                        return Err(VerifyError::SharedScalar(format!(
                            "arithmetic operator `{operator}` requires integer type, got {ty:?}"
                        )));
                    };
                    let antt_op = match operator.as_str() {
                        "+" => "add",
                        "-" => "subtract",
                        "*" => "multiply",
                        _ => unreachable!(),
                    };
                    Ok(format!("({antt_op} {} {l} {r})", bit_modulus_str(*bits)?))
                }
                "/" | "%" => {
                    let SharedType::Integer { bits, signed, .. } = ty else {
                        return Err(VerifyError::SharedScalar(format!(
                            "operator `{operator}` requires integer type, got {ty:?}"
                        )));
                    };
                    if *signed {
                        let antt_op = if operator == "/" {
                            "signed_div"
                        } else {
                            "signed_rem"
                        };
                        Ok(format!("({antt_op} {} {l} {r})", bit_modulus_str(*bits)?))
                    } else {
                        let antt_op = if operator == "/" { "divide" } else { "modulo" };
                        Ok(format!("({antt_op} {l} {r})"))
                    }
                }
                "<<" | ">>" => {
                    let SharedType::Integer { bits, signed, .. } = ty else {
                        return Err(VerifyError::SharedScalar(format!(
                            "shift operator `{operator}` requires integer type"
                        )));
                    };
                    let antt_op = if operator == "<<" {
                        "shift_left"
                    } else if *signed {
                        "arithmetic_right"
                    } else {
                        "shift_right"
                    };
                    Ok(format!("({antt_op} {bits} {l} {r})"))
                }
                "&" => Ok(format!("(mask {l} {r})")),
                "|" => Ok(format!("(union_bits {l} {r})")),
                "^" => Ok(format!("(xor_bits {l} {r})")),
                "==" => Ok(format!("(equal {l} {r})")),
                "!=" => Ok(format!("(negate (equal {l} {r}))")),
                "<" | "<=" | ">" | ">=" => {
                    let (lhs, rhs) = match expr_type(left) {
                        SharedType::Integer {
                            bits, signed: true, ..
                        } => {
                            let sb = sign_bit_str(*bits)?;
                            (
                                format!("(xor_bits {l} (literal {sb}))"),
                                format!("(xor_bits {r} (literal {sb}))"),
                            )
                        }
                        _ => (l, r),
                    };
                    match operator.as_str() {
                        "<" => Ok(format!("(less {lhs} {rhs})")),
                        "<=" => Ok(format!("(less_equal {lhs} {rhs})")),
                        ">" => Ok(format!("(less {rhs} {lhs})")),
                        ">=" => Ok(format!("(less_equal {rhs} {lhs})")),
                        _ => unreachable!(),
                    }
                }
                "&&" => Ok(format!("(both {l} {r})")),
                "||" => Ok(format!("(either {l} {r})")),
                other => Err(VerifyError::SharedScalar(format!(
                    "unsupported binary operator `{other}` in Scalar.antt"
                ))),
            }
        }
        SharedExpr::Convert { rule, operand, ty } => {
            let inner = serialize_shared_expr_to_antt(operand, param_indices)?;
            if rule == "nonzero" && matches!(ty, SharedType::Bool { .. }) {
                return Ok(format!("(nonzero {inner})"));
            }
            if rule == "congruent-modulo-destination-width" {
                let SharedType::Integer {
                    bits: dst_bits, ..
                } = ty
                else {
                    return Err(VerifyError::SharedScalar(
                        "congruent-modulo-destination-width requires integer target".to_string(),
                    ));
                };
                if let SharedType::Integer {
                    bits: src_bits,
                    signed: src_signed,
                    ..
                } = expr_type(operand)
                {
                    if src_bits == dst_bits {
                        return Ok(inner);
                    }
                    if *src_signed && src_bits < dst_bits {
                        return Ok(format!(
                            "(extend {} {} {inner})",
                            bit_modulus_str(*src_bits)?,
                            bit_modulus_str(*dst_bits)?
                        ));
                    }
                }
                return Ok(format!("(convert {} {inner})", bit_modulus_str(*dst_bits)?));
            }
            Err(VerifyError::SharedScalar(format!(
                "conversion rule `{rule}` requires extended verification semantics"
            )))
        }
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => Ok(format!(
            "(select {} {} {})",
            serialize_shared_expr_to_antt(condition, param_indices)?,
            serialize_shared_expr_to_antt(then_expr, param_indices)?,
            serialize_shared_expr_to_antt(else_expr, param_indices)?
        )),
        SharedExpr::Fits {
            value, target_type, ..
        } => {
            let inner = serialize_shared_expr_to_antt(value, param_indices)?;
            match target_type {
                SharedType::Integer { bits, .. } => Ok(format!(
                    "(less {inner} (literal {}))",
                    bit_modulus_str(*bits)?
                )),
                _ => Err(VerifyError::SharedScalar(
                    "fits requires machine integer target type".to_string(),
                )),
            }
        }
        SharedExpr::BinaryFits {
            operator,
            left,
            right,
            machine_type,
            ..
        } => {
            let SharedType::Integer { bits, signed, .. } = machine_type else {
                return Err(VerifyError::SharedScalar(
                    "binary-fits requires machine integer type".to_string(),
                ));
            };
            let l = serialize_shared_expr_to_antt(left, param_indices)?;
            let r = serialize_shared_expr_to_antt(right, param_indices)?;
            let m = bit_modulus_str(*bits)?;
            match (operator.as_str(), *signed) {
                ("+", false) => Ok(format!("(fits_add {m} {l} {r})")),
                ("-", false) => Ok(format!("(less_equal {r} {l})")),
                ("*", false) => Ok(format!("(fits_mul {m} {l} {r})")),
                ("+", true) => Ok(format!("(signed_add_ok {m} {l} {r})")),
                ("-", true) => Ok(format!("(signed_sub_ok {m} {l} {r})")),
                ("*", true) => Ok(format!("(signed_mul_ok {m} {l} {r})")),
                _ => Err(VerifyError::SharedScalar(format!(
                    "unsupported binary-fits operator `{operator}`"
                ))),
            }
        }
        SharedExpr::Guard { .. } => Err(VerifyError::SharedScalar(
            "guard statement must be serialized through `Code` traversal".to_string(),
        )),
        SharedExpr::Call { target_id, .. } => Err(VerifyError::SharedScalar(format!(
            "unexpanded call `{target_id}` requires checked callee correspondence (no axioms)"
        ))),
        SharedExpr::FieldProject { .. }
        | SharedExpr::StructUpdate { .. }
        | SharedExpr::CursorSplit { .. }
        | SharedExpr::CollectionOp { .. }
        | SharedExpr::AsyncTransition { .. }
        | SharedExpr::Result { .. }
        | SharedExpr::Old { .. }
        | SharedExpr::Deref { .. }
        | SharedExpr::Index { .. }
        | SharedExpr::SliceLen { .. }
        | SharedExpr::SizeOf { .. }
        | SharedExpr::Implies { .. }
        | SharedExpr::Forall { .. }
        | SharedExpr::Exists { .. } => Err(VerifyError::SharedScalar(
            "non-scalar functional IR node must be discharged by `stateful` or `functional` verifier"
                .to_string(),
        )),
    }
}

fn contains_guard(expr: &SharedExpr) -> bool {
    match expr {
        SharedExpr::Guard { .. } => true,
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => contains_guard(condition) || contains_guard(then_expr) || contains_guard(else_expr),
        _ => false,
    }
}

fn serialize_shared_code_to_antt(
    expr: &SharedExpr,
    param_indices: &BTreeMap<String, usize>,
) -> Result<String, VerifyError> {
    if !contains_guard(expr) {
        return Ok(format!(
            "(returns {})",
            serialize_shared_expr_to_antt(expr, param_indices)?
        ));
    }
    match expr {
        SharedExpr::Guard {
            condition, body, ..
        } => Ok(format!(
            "(guard {} {})",
            serialize_shared_expr_to_antt(condition, param_indices)?,
            serialize_shared_code_to_antt(body, param_indices)?
        )),
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => Ok(format!(
            "(branch {} {} {})",
            serialize_shared_expr_to_antt(condition, param_indices)?,
            serialize_shared_code_to_antt(then_expr, param_indices)?,
            serialize_shared_code_to_antt(else_expr, param_indices)?
        )),
        other => Ok(format!(
            "(returns {})",
            serialize_shared_expr_to_antt(other, param_indices)?
        )),
    }
}

/// Traversal 2: Independently emit executable Rattle `.rt` expression directly from `SharedExpr`.
pub fn emit_shared_expr_to_rattle(
    expr: &SharedExpr,
    param_names: &BTreeMap<String, String>,
) -> Result<String, VerifyError> {
    match expr {
        SharedExpr::Literal { value, ty } => match ty {
            SharedType::Bool { .. } => {
                let b = value.as_bool().ok_or_else(|| {
                    VerifyError::SharedScalar(format!("expected bool literal, got {value}"))
                })?;
                Ok(if b { "true" } else { "false" }.to_string())
            }
            SharedType::Integer { bits, signed, .. } => {
                let n = value
                    .as_i64()
                    .map(i128::from)
                    .or_else(|| value.as_u64().map(i128::from))
                    .ok_or_else(|| {
                        VerifyError::SharedScalar(format!("expected integer literal, got {value}"))
                    })?;
                let encoded = encode_machine_bits(n, *bits, *signed)?;
                Ok(format!("{encoded}{}", rattle_type(ty)?))
            }
            other => Err(VerifyError::SharedScalar(format!(
                "non-scalar literal type {other:?}"
            ))),
        },
        SharedExpr::Parameter { name, ty } => {
            let p = param_names.get(name).ok_or_else(|| {
                VerifyError::SharedScalar(format!("unknown parameter `{name}` in Rattle emit"))
            })?;
            if matches!(ty, SharedType::Bool { .. }) {
                Ok(format!("({p} != 0u8)"))
            } else {
                Ok(p.clone())
            }
        }
        SharedExpr::Unary {
            operator,
            operand,
            ty,
        } => {
            let inner = emit_shared_expr_to_rattle(operand, param_names)?;
            match operator.as_str() {
                "!" => {
                    if matches!(expr_type(operand), SharedType::Bool { .. }) {
                        Ok(format!("(!{inner})"))
                    } else {
                        Ok(format!("({inner} == 0)"))
                    }
                }
                "-" => Ok(format!("0{}.wrapping_sub({inner})", rattle_type(ty)?)),
                "+" => Ok(inner),
                other => Err(VerifyError::SharedScalar(format!(
                    "no Rattle unary rule for `{other}`"
                ))),
            }
        }
        SharedExpr::Binary {
            operator,
            left,
            right,
            ty,
            domain,
            requires,
            outcomes,
        } => {
            let div_rem_guarded = matches!(operator.as_str(), "/" | "%")
                && requires.len() == 1
                && requires[0] == "nonzero-divisor";
            if outcomes.iter().any(|o| o.is_abnormal())
                || (!requires.is_empty() && !div_rem_guarded)
            {
                return Err(VerifyError::SharedScalar(format!(
                    "operator `{operator}` with abnormal outcomes is outside Rattle emit"
                )));
            }
            let l = emit_shared_expr_to_rattle(left, param_names)?;
            let r = emit_shared_expr_to_rattle(right, param_names)?;
            match operator.as_str() {
                "+" | "-" | "*" => {
                    if domain.overflow != OverflowMode::Modulo2Bits {
                        return Err(VerifyError::SharedScalar(format!(
                            "non-wrapping operator `{operator}` has no wrapping Rattle emit"
                        )));
                    }
                    let method = match operator.as_str() {
                        "+" => "wrapping_add",
                        "-" => "wrapping_sub",
                        "*" => "wrapping_mul",
                        _ => unreachable!(),
                    };
                    Ok(format!("({l}).{method}({r})"))
                }
                "/" | "%" => Ok(format!("({l} {operator} {r})")),
                "<<" | ">>" => {
                    let SharedType::Integer { bits, signed, .. } = ty else {
                        return Err(VerifyError::SharedScalar("shift requires integer type".into()));
                    };
                    let rty = rattle_type(expr_type(right))?;
                    let count = format!("({r} % {bits}{rty})");
                    if operator == ">>" && *signed {
                        let suffix = rattle_type(ty)?;
                        let sign = sign_bit_str(*bits)?;
                        let mask = if *bits == 128 {
                            u128::MAX.to_string()
                        } else {
                            ((1u128 << *bits) - 1).to_string()
                        };
                        Ok(format!(
                            "(if {l} < {sign}{suffix} {{ {l} >> {count} }} else {{ {mask}{suffix} ^ (({mask}{suffix} ^ {l}) >> {count}) }})"
                        ))
                    } else {
                        Ok(format!("({l} {operator} {count})"))
                    }
                }
                "<" | "<=" | ">" | ">=" => {
                    let (lhs, rhs) = match expr_type(left) {
                        SharedType::Integer {
                            bits, signed: true, ..
                        } => {
                            let suffix = rattle_type(expr_type(left))?;
                            let sb = sign_bit_str(*bits)?;
                            (format!("({l} ^ {sb}{suffix})"), format!("({r} ^ {sb}{suffix})"))
                        }
                        _ => (l, r),
                    };
                    Ok(format!("({lhs} {operator} {rhs})"))
                }
                "==" | "!=" | "&&" | "||" | "&" | "|" | "^" => Ok(format!("({l} {operator} {r})")),
                other => Err(VerifyError::SharedScalar(format!(
                    "no Rattle binary rule for `{other}`"
                ))),
            }
        }
        SharedExpr::Convert { rule, operand, ty } => {
            let inner = emit_shared_expr_to_rattle(operand, param_names)?;
            if rule == "nonzero" && matches!(ty, SharedType::Bool { .. }) {
                return Ok(format!("({inner} != 0)"));
            }
            if rule == "congruent-modulo-destination-width" {
                let dst_rt = rattle_type(ty)?;
                return Ok(format!("({inner} as {dst_rt})"));
            }
            Err(VerifyError::SharedScalar(format!(
                "no Rattle convert rule for `{rule}`"
            )))
        }
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => Ok(format!(
            "(if {} {{ {} }} else {{ {} }})",
            emit_shared_expr_to_rattle(condition, param_names)?,
            emit_shared_expr_to_rattle(then_expr, param_names)?,
            emit_shared_expr_to_rattle(else_expr, param_names)?
        )),
        SharedExpr::Fits {
            value, target_type, ..
        } => {
            let inner = emit_shared_expr_to_rattle(value, param_names)?;
            match target_type {
                SharedType::Integer { bits, .. } => {
                    let max = if *bits == 128 {
                        u128::MAX.to_string()
                    } else {
                        ((1u128 << *bits) - 1).to_string()
                    };
                    Ok(format!("({inner} <= {max})"))
                }
                _ => Err(VerifyError::SharedScalar(
                    "fits requires integer target type".into(),
                )),
            }
        }
        SharedExpr::BinaryFits {
            operator,
            left,
            right,
            ..
        } => {
            let l = emit_shared_expr_to_rattle(left, param_names)?;
            let r = emit_shared_expr_to_rattle(right, param_names)?;
            let method = match operator.as_str() {
                "+" => "checked_add",
                "-" => "checked_sub",
                "*" => "checked_mul",
                other => {
                    return Err(VerifyError::SharedScalar(format!(
                        "no Rattle binary-fits rule for `{other}`"
                    )))
                }
            };
            Ok(format!("({l}).{method}({r}).is_some()"))
        }
        SharedExpr::Guard {
            condition,
            body,
            ty,
        } => {
            let c = emit_shared_expr_to_rattle(condition, param_names)?;
            let b = emit_shared_expr_to_rattle(body, param_names)?;
            let fallback = if matches!(ty, SharedType::Bool { .. }) {
                "false".to_string()
            } else {
                format!("0{}", rattle_type(ty)?)
            };
            Ok(format!("(if {c} {{ {b} }} else {{ {fallback} }})"))
        }
        SharedExpr::Call { target_id, .. } => Err(VerifyError::SharedScalar(format!(
            "unexpanded call `{target_id}` cannot be emitted without callee proof"
        ))),
        SharedExpr::FieldProject { .. }
        | SharedExpr::StructUpdate { .. }
        | SharedExpr::CursorSplit { .. }
        | SharedExpr::CollectionOp { .. }
        | SharedExpr::AsyncTransition { .. }
        | SharedExpr::Result { .. }
        | SharedExpr::Old { .. }
        | SharedExpr::Deref { .. }
        | SharedExpr::Index { .. }
        | SharedExpr::SliceLen { .. }
        | SharedExpr::SizeOf { .. }
        | SharedExpr::Implies { .. }
        | SharedExpr::Forall { .. }
        | SharedExpr::Exists { .. } => Err(VerifyError::SharedScalar(
            "non-scalar functional IR node cannot be lowered to scalar Rattle expression"
                .to_string(),
        )),
    }
}

/// Emit a complete standalone Rattle `.rt` function module from a `SharedVerificationUnit`.
pub fn emit_rattle_module(unit: &SharedVerificationUnit) -> Result<String, VerifyError> {
    let body = unit.body.as_ref().ok_or_else(|| {
        VerifyError::SharedScalar("unit missing body for Rattle emission".to_string())
    })?;
    let param_names: BTreeMap<String, String> = unit
        .parameters
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.clone(), format!("p{i}")))
        .collect();
    let mut sig_params = Vec::with_capacity(unit.parameters.len());
    for (i, p) in unit.parameters.iter().enumerate() {
        sig_params.push(format!("p{i}: {}", boundary_rattle_type(&p.ty)?));
    }
    let ret_ty = boundary_rattle_type(&unit.return_type)?;
    let expr_code = emit_shared_expr_to_rattle(body, &param_names)?;
    let ret_stmt = if matches!(unit.return_type, SharedType::Bool { .. }) {
        format!("if {expr_code} {{ 1u8 }} else {{ 0u8 }}")
    } else {
        expr_code
    };
    Ok(format!(
        "// Auto-generated Rattle MIR model for `{}`\n\
         pub fn target({}) -> {} {{\n\
         \x20 return {};\n\
         }}\n",
        unit.qualified_name,
        sig_params.join(", "),
        ret_ty,
        ret_stmt
    ))
}

fn shared_type_to_cpp_expr_type(ty: &SharedType) -> ExprType {
    match ty {
        SharedType::Bool { .. } => ExprType::bool_type(),
        SharedType::Integer {
            bits,
            signed,
            source_type,
        } => ExprType::integer(*bits, *signed, source_type.clone()),
        SharedType::MathematicalInteger => ExprType::math_int(),
        SharedType::Void { .. } | SharedType::Unit { .. } => ExprType::Void,
        SharedType::Pointer { source_type, .. } | SharedType::Reference { source_type, .. } => {
            ExprType::Pointer {
                bits: 64,
                pointee: Box::new(ExprType::Void),
                cpp: source_type.clone(),
            }
        }
        SharedType::Record { id, name, .. } => ExprType::Record {
            id: id.clone(),
            cpp: Some(name.clone()),
        },
        SharedType::Collection { source_type, .. }
        | SharedType::Map { source_type, .. }
        | SharedType::Set { source_type, .. }
        | SharedType::ByteSeq { source_type, .. }
        | SharedType::AsyncState { source_type, .. } => ExprType::Symbolic {
            cpp: source_type.clone().unwrap_or_else(|| "functional".into()),
            reason: "functional shared type".to_string(),
        },
        SharedType::Opaque { source_type } => ExprType::Symbolic {
            cpp: source_type.clone(),
            reason: "opaque shared type".to_string(),
        },
    }
}

fn build_cpp_expr_context(unit: &SharedVerificationUnit, phase: CppContractPhase) -> ExprContext {
    let mut ctx = ExprContext {
        phase,
        ..ExprContext::default()
    };
    for p in &unit.parameters {
        ctx.symbols
            .insert(p.name.clone(), shared_type_to_cpp_expr_type(&p.ty));
    }
    if phase == CppContractPhase::Ensures {
        ctx.symbols.insert(
            "result".to_string(),
            shared_type_to_cpp_expr_type(&unit.return_type),
        );
    }
    ctx
}

fn cpp_signed_machine_bits(expr: &TypedExpr) -> Option<u16> {
    match &expr.kind {
        TypedExprKind::ToMath { value, .. } => cpp_signed_machine_bits(value),
        _ => match expr.ty {
            ExprType::Integer {
                bits, signed: true, ..
            } => Some(bits),
            _ => None,
        },
    }
}

fn translate_cpp_signed_operand_to_antt(
    expr: &TypedExpr,
    bits: u16,
    names: &BTreeMap<String, String>,
    result_term: &str,
) -> Result<String, VerifyError> {
    if let TypedExprKind::LiteralInt { value } = &expr.kind {
        let enc = encode_machine_bits(*value, bits, true)?;
        return Ok(enc.to_string());
    }
    translate_cpp_typed_expr_to_antt(expr, names, result_term)
}

fn translate_cpp_typed_expr_to_antt(
    expr: &TypedExpr,
    names: &BTreeMap<String, String>,
    result_term: &str,
) -> Result<String, VerifyError> {
    match &expr.kind {
        TypedExprKind::LiteralBool { value } => {
            Ok(if *value { "true" } else { "false" }.to_string())
        }
        TypedExprKind::LiteralInt { value } => {
            if *value < 0 {
                return Err(VerifyError::SharedScalar(format!(
                    "negative literal {value} requires signed mathematical normalization"
                )));
            }
            Ok(value.to_string())
        }
        TypedExprKind::Symbol { name } => {
            let term = if name == "result" {
                result_term.to_string()
            } else {
                names.get(name).cloned().ok_or_else(|| {
                    VerifyError::SharedScalar(format!("unknown contract symbol `{name}`"))
                })?
            };
            if expr.ty.is_bool() {
                Ok(format!("(not (eqb {term} 0))"))
            } else {
                Ok(term)
            }
        }
        TypedExprKind::ToMath { value, .. } => {
            translate_cpp_typed_expr_to_antt(value, names, result_term)
        }
        TypedExprKind::Unary { operator, value } => {
            let inner = translate_cpp_typed_expr_to_antt(value, names, result_term)?;
            match operator {
                CppUnaryOp::Not => Ok(format!("(not {inner})")),
                CppUnaryOp::Plus => Ok(inner),
                _ => Err(VerifyError::SharedScalar(format!(
                    "unsupported C++ contract unary operator `{operator:?}`"
                ))),
            }
        }
        TypedExprKind::Binary {
            operator,
            left,
            right,
            domain,
        } => {
            if matches!(
                operator,
                CppBinaryOp::Lt | CppBinaryOp::Le | CppBinaryOp::Gt | CppBinaryOp::Ge
            ) {
                if let Some(bits) =
                    cpp_signed_machine_bits(left).or_else(|| cpp_signed_machine_bits(right))
                {
                    let sb = sign_bit_str(bits)?;
                    let l_enc =
                        translate_cpp_signed_operand_to_antt(left, bits, names, result_term)?;
                    let r_enc =
                        translate_cpp_signed_operand_to_antt(right, bits, names, result_term)?;
                    let lhs = format!("(bit_xor {l_enc} {sb})");
                    let rhs = format!("(bit_xor {r_enc} {sb})");
                    return match operator {
                        CppBinaryOp::Lt => Ok(format!("(ltb {lhs} {rhs})")),
                        CppBinaryOp::Le => Ok(format!("(leb {lhs} {rhs})")),
                        CppBinaryOp::Gt => Ok(format!("(ltb {rhs} {lhs})")),
                        CppBinaryOp::Ge => Ok(format!("(leb {rhs} {lhs})")),
                        _ => unreachable!(),
                    };
                }
            }
            let l = translate_cpp_typed_expr_to_antt(left, names, result_term)?;
            let r = translate_cpp_typed_expr_to_antt(right, names, result_term)?;
            match operator {
                CppBinaryOp::Add => {
                    let base = format!("({l} + {r})");
                    if *domain == ExprDomainMode::Machine {
                        if let ExprType::Integer { bits, .. } = expr.ty {
                            return Ok(format!("({base} % {})", bit_modulus_str(bits)?));
                        }
                    }
                    Ok(base)
                }
                CppBinaryOp::Mul => {
                    let base = format!("({l} * {r})");
                    if *domain == ExprDomainMode::Machine {
                        if let ExprType::Integer { bits, .. } = expr.ty {
                            return Ok(format!("({base} % {})", bit_modulus_str(bits)?));
                        }
                    }
                    Ok(base)
                }
                CppBinaryOp::Sub => {
                    if *domain == ExprDomainMode::Machine {
                        if let ExprType::Integer { bits, .. } = expr.ty {
                            let m = bit_modulus_str(bits)?;
                            return Ok(format!("((({l} + {m}) - {r}) % {m})"));
                        }
                    }
                    Ok(format!("({l} - {r})"))
                }
                CppBinaryOp::Div => Ok(format!("({l} / {r})")),
                CppBinaryOp::Rem => Ok(format!("({l} % {r})")),
                CppBinaryOp::BitAnd => Ok(format!("(bit_and {l} {r})")),
                CppBinaryOp::BitOr => Ok(format!("(bit_or {l} {r})")),
                CppBinaryOp::BitXor => Ok(format!("(bit_xor {l} {r})")),
                CppBinaryOp::Eq => {
                    if left.ty.is_bool() {
                        Ok(format!("(beq {l} {r})"))
                    } else {
                        Ok(format!("(eqb {l} {r})"))
                    }
                }
                CppBinaryOp::Ne => {
                    if left.ty.is_bool() {
                        Ok(format!("(not (beq {l} {r}))"))
                    } else {
                        Ok(format!("(not (eqb {l} {r}))"))
                    }
                }
                CppBinaryOp::Lt => Ok(format!("(ltb {l} {r})")),
                CppBinaryOp::Le => Ok(format!("(leb {l} {r})")),
                CppBinaryOp::Gt => Ok(format!("(ltb {r} {l})")),
                CppBinaryOp::Ge => Ok(format!("(leb {r} {l})")),
                CppBinaryOp::And => Ok(format!("({l} && {r})")),
                CppBinaryOp::Or => Ok(format!("({l} || {r})")),
                CppBinaryOp::Implies => Ok(format!("((not {l}) || {r})")),
                CppBinaryOp::Shl | CppBinaryOp::Shr => {
                    let bits = match expr.ty {
                        ExprType::Integer { bits, .. } => bits,
                        _ => 32,
                    };
                    let scale = format!("(2 ^ ({r} % {bits}))");
                    if *operator == CppBinaryOp::Shl {
                        Ok(format!("(({l} * {scale}) % {})", bit_modulus_str(bits)?))
                    } else {
                        Ok(format!("({l} / {scale})"))
                    }
                }
            }
        }
        TypedExprKind::Conditional {
            condition,
            then_branch,
            else_branch,
        } => Ok(format!(
            "(cond {} {} {})",
            translate_cpp_typed_expr_to_antt(condition, names, result_term)?,
            translate_cpp_typed_expr_to_antt(then_branch, names, result_term)?,
            translate_cpp_typed_expr_to_antt(else_branch, names, result_term)?
        )),
        other => Err(VerifyError::SharedScalar(format!(
            "C++ contract node `{other:?}` outside shared scalar subset"
        ))),
    }
}

fn rust_signed_machine_bits(expr: &ContractExpr) -> Option<u16> {
    match expr {
        ContractExpr::Cast {
            kind: contracts_frontend_rust::ContractCastKind::ToMath,
            expr: inner,
            ..
        }
        | ContractExpr::Old { expr: inner, .. } => rust_signed_machine_bits(inner),
        _ => match expr.ty() {
            ContractType::Integer {
                bits, signed: true, ..
            } => Some(*bits),
            _ => None,
        },
    }
}

fn is_int_literal(expr: &ContractExpr) -> bool {
    matches!(expr, ContractExpr::IntLit { .. })
}

fn expr_needs_math_z(expr: &ContractExpr) -> bool {
    match expr {
        ContractExpr::BoolLit { .. } => false,
        ContractExpr::IntLit { value, .. } => matches!(value, IntLiteralValue::Signed(s) if *s < 0),
        ContractExpr::Symbol { ty, .. } => {
            matches!(ty, ContractType::Integer { signed: true, .. })
        }
        ContractExpr::Old { expr: inner, .. } | ContractExpr::Cast { expr: inner, .. } => {
            expr_needs_math_z(inner)
        }
        ContractExpr::Unary {
            operator, operand, ..
        } => matches!(operator, ContractUnaryOp::Neg) || expr_needs_math_z(operand),
        ContractExpr::Binary {
            operator,
            left,
            right,
            domain,
            ..
        } => {
            (*domain == ContractDomain::Mathematical && *operator == ContractBinaryOp::Sub)
                || expr_needs_math_z(left)
                || expr_needs_math_z(right)
        }
        ContractExpr::Conditional {
            then_branch,
            else_branch,
            ..
        } => expr_needs_math_z(then_branch) || expr_needs_math_z(else_branch),
        _ => false,
    }
}

fn antt_add_nat(a: String, b: String) -> String {
    if a == "0" {
        b
    } else if b == "0" {
        a
    } else {
        format!("({a} + {b})")
    }
}

fn antt_mul_nat(a: String, b: String) -> String {
    if a == "0" || b == "0" {
        "0".to_string()
    } else if a == "1" {
        b
    } else if b == "1" {
        a
    } else {
        format!("({a} * {b})")
    }
}

/// Represent a mathematical integer expression in `ℤ` as a `(pos, neg)` pair of
/// natural terms (`pos - neg`), avoiding truncated subtraction on `ℕ`.
fn translate_rust_math_z(
    expr: &ContractExpr,
    names: &BTreeMap<String, String>,
    old_names: &BTreeMap<String, String>,
    result_term: &str,
) -> Result<(String, String), VerifyError> {
    match expr {
        ContractExpr::IntLit { value, .. } => match value {
            IntLiteralValue::Unsigned(u) => Ok((u.to_string(), "0".to_string())),
            IntLiteralValue::Signed(s) => {
                if *s >= 0 {
                    Ok((s.to_string(), "0".to_string()))
                } else {
                    Ok(("0".to_string(), s.unsigned_abs().to_string()))
                }
            }
        },
        ContractExpr::Symbol { name, ty } => {
            let term = if name == "result" {
                result_term.to_string()
            } else {
                names.get(name).cloned().ok_or_else(|| {
                    VerifyError::SharedScalar(format!("unknown Rust contract symbol `{name}`"))
                })?
            };
            if let ContractType::Integer {
                bits, signed: true, ..
            } = ty
            {
                let sb = sign_bit_str(*bits)?;
                let m = bit_modulus_str(*bits)?;
                Ok((
                    format!("(cond (ltb {term} {sb}) {term} 0)"),
                    format!("(cond (ltb {term} {sb}) 0 ({m} - {term}))"),
                ))
            } else {
                Ok((term, "0".to_string()))
            }
        }
        ContractExpr::Old { expr: inner, .. } => {
            translate_rust_math_z(inner, old_names, old_names, result_term)
        }
        ContractExpr::Cast {
            kind: contracts_frontend_rust::ContractCastKind::ToMath,
            expr: inner,
            ..
        } => translate_rust_math_z(inner, names, old_names, result_term),
        ContractExpr::Cast { expr: inner, ty, .. } => {
            if let ContractType::Integer {
                bits, signed: true, ..
            } = ty
            {
                let term = translate_rust_contract_expr_with_state(
                    inner,
                    names,
                    old_names,
                    result_term,
                )?;
                let sb = sign_bit_str(*bits)?;
                let m = bit_modulus_str(*bits)?;
                Ok((
                    format!("(cond (ltb {term} {sb}) {term} 0)"),
                    format!("(cond (ltb {term} {sb}) 0 ({m} - {term}))"),
                ))
            } else {
                Ok((
                    translate_rust_contract_expr_with_state(inner, names, old_names, result_term)?,
                    "0".to_string(),
                ))
            }
        }
        ContractExpr::Unary {
            operator, operand, ..
        } => {
            let (p, n) = translate_rust_math_z(operand, names, old_names, result_term)?;
            match operator {
                ContractUnaryOp::Neg => Ok((n, p)),
                ContractUnaryOp::Plus => Ok((p, n)),
                _ => Err(VerifyError::SharedScalar(format!(
                    "unsupported Rust contract unary operator `{operator:?}` in signed math"
                ))),
            }
        }
        ContractExpr::Binary {
            operator,
            left,
            right,
            domain,
            ..
        } if *domain == ContractDomain::Mathematical
            && matches!(
                operator,
                ContractBinaryOp::Add | ContractBinaryOp::Sub | ContractBinaryOp::Mul
            ) =>
        {
            let (lp, ln) = translate_rust_math_z(left, names, old_names, result_term)?;
            let (rp, rn) = translate_rust_math_z(right, names, old_names, result_term)?;
            match operator {
                ContractBinaryOp::Add => Ok((antt_add_nat(lp, rp), antt_add_nat(ln, rn))),
                ContractBinaryOp::Sub => Ok((antt_add_nat(lp, rn), antt_add_nat(ln, rp))),
                ContractBinaryOp::Mul => {
                    let pos = antt_add_nat(
                        antt_mul_nat(lp.clone(), rp.clone()),
                        antt_mul_nat(ln.clone(), rn.clone()),
                    );
                    let neg = antt_add_nat(antt_mul_nat(lp, rn), antt_mul_nat(ln, rp));
                    Ok((pos, neg))
                }
                _ => unreachable!(),
            }
        }
        ContractExpr::Conditional {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            let c = translate_rust_contract_expr_with_state(
                condition,
                names,
                old_names,
                result_term,
            )?;
            let (tp, tn) = translate_rust_math_z(then_branch, names, old_names, result_term)?;
            let (ep, en) = translate_rust_math_z(else_branch, names, old_names, result_term)?;
            let pos = if tp == ep {
                tp
            } else {
                format!("(cond {c} {tp} {ep})")
            };
            let neg = if tn == en {
                tn
            } else {
                format!("(cond {c} {tn} {en})")
            };
            Ok((pos, neg))
        }
        other => {
            let term =
                translate_rust_contract_expr_with_state(other, names, old_names, result_term)?;
            if let ContractType::Integer {
                bits, signed: true, ..
            } = other.ty()
            {
                let sb = sign_bit_str(*bits)?;
                let m = bit_modulus_str(*bits)?;
                Ok((
                    format!("(cond (ltb {term} {sb}) {term} 0)"),
                    format!("(cond (ltb {term} {sb}) 0 ({m} - {term}))"),
                ))
            } else {
                Ok((term, "0".to_string()))
            }
        }
    }
}

fn translate_rust_signed_operand_to_antt(
    expr: &ContractExpr,
    bits: u16,
    names: &BTreeMap<String, String>,
    old_names: &BTreeMap<String, String>,
    result_term: &str,
) -> Result<String, VerifyError> {
    if let ContractExpr::IntLit { value, .. } = expr {
        let signed_val = match value {
            IntLiteralValue::Signed(s) => *s,
            IntLiteralValue::Unsigned(u) => i128::try_from(*u).map_err(|_| {
                VerifyError::SharedScalar(format!("literal {u} out of signed i{bits} range"))
            })?,
        };
        let enc = encode_machine_bits(signed_val, bits, true)?;
        return Ok(enc.to_string());
    }
    translate_rust_contract_expr_with_state(expr, names, old_names, result_term)
}

fn translate_rust_contract_expr_to_antt(
    expr: &ContractExpr,
    names: &BTreeMap<String, String>,
    result_term: &str,
) -> Result<String, VerifyError> {
    translate_rust_contract_expr_with_state(expr, names, names, result_term)
}

pub(crate) fn translate_rust_contract_expr_with_state(
    expr: &ContractExpr,
    names: &BTreeMap<String, String>,
    old_names: &BTreeMap<String, String>,
    result_term: &str,
) -> Result<String, VerifyError> {
    match expr {
        ContractExpr::BoolLit { value, .. } => Ok(if *value { "true" } else { "false" }.to_string()),
        ContractExpr::IntLit { value, ty } => match value {
            IntLiteralValue::Unsigned(u) => Ok(u.to_string()),
            IntLiteralValue::Signed(s) => {
                if let ContractType::Integer { bits, signed, .. } = ty {
                    let enc = encode_machine_bits(*s, *bits, *signed)?;
                    Ok(enc.to_string())
                } else if *s >= 0 {
                    Ok(s.to_string())
                } else {
                    Err(VerifyError::SharedScalar(format!(
                        "negative mathematical literal {s} requires signed normalization"
                    )))
                }
            }
        },
        ContractExpr::Symbol { name, ty } => {
            let term = if name == "result" {
                result_term.to_string()
            } else {
                names.get(name).cloned().ok_or_else(|| {
                    VerifyError::SharedScalar(format!("unknown Rust contract symbol `{name}`"))
                })?
            };
            if *ty == ContractType::Bool {
                Ok(format!("(not (eqb {term} 0))"))
            } else {
                Ok(term)
            }
        }
        ContractExpr::Old { expr: inner, .. } => {
            translate_rust_contract_expr_with_state(inner, old_names, old_names, result_term)
        }
        ContractExpr::Cast { expr: inner, .. } => {
            translate_rust_contract_expr_with_state(inner, names, old_names, result_term)
        }
        ContractExpr::Unary {
            operator, operand, ..
        } => {
            let inner =
                translate_rust_contract_expr_with_state(operand, names, old_names, result_term)?;
            match operator {
                ContractUnaryOp::Not => Ok(format!("(not {inner})")),
                ContractUnaryOp::Plus => Ok(inner),
                _ => Err(VerifyError::SharedScalar(format!(
                    "unsupported Rust contract unary operator `{operator:?}`"
                ))),
            }
        }
        ContractExpr::Binary {
            operator,
            left,
            right,
            domain,
            ty,
            ..
        } => {
            if matches!(
                operator,
                ContractBinaryOp::Eq
                    | ContractBinaryOp::Ne
                    | ContractBinaryOp::Lt
                    | ContractBinaryOp::Le
                    | ContractBinaryOp::Gt
                    | ContractBinaryOp::Ge
            ) && left.ty() != &ContractType::Bool
            {
                let l_bits = rust_signed_machine_bits(left);
                let r_bits = rust_signed_machine_bits(right);
                let simple_signed = match (l_bits, r_bits) {
                    (Some(b1), Some(b2)) if b1 == b2 => Some(b1),
                    (Some(b), None) if is_int_literal(right) => Some(b),
                    (None, Some(b)) if is_int_literal(left) => Some(b),
                    _ => None,
                };
                if let Some(bits) = simple_signed {
                    let l_enc = translate_rust_signed_operand_to_antt(
                        left,
                        bits,
                        names,
                        old_names,
                        result_term,
                    )?;
                    let r_enc = translate_rust_signed_operand_to_antt(
                        right,
                        bits,
                        names,
                        old_names,
                        result_term,
                    )?;
                    if matches!(operator, ContractBinaryOp::Eq | ContractBinaryOp::Ne) {
                        let eq_expr = format!("(eqb {l_enc} {r_enc})");
                        return Ok(if *operator == ContractBinaryOp::Eq {
                            eq_expr
                        } else {
                            format!("(not {eq_expr})")
                        });
                    }
                    let sb = sign_bit_str(bits)?;
                    let lhs = format!("(bit_xor {l_enc} {sb})");
                    let rhs = format!("(bit_xor {r_enc} {sb})");
                    return match operator {
                        ContractBinaryOp::Lt => Ok(format!("(ltb {lhs} {rhs})")),
                        ContractBinaryOp::Le => Ok(format!("(leb {lhs} {rhs})")),
                        ContractBinaryOp::Gt => Ok(format!("(ltb {rhs} {lhs})")),
                        ContractBinaryOp::Ge => Ok(format!("(leb {rhs} {lhs})")),
                        _ => unreachable!(),
                    };
                }
                if *domain == ContractDomain::Mathematical
                    && (expr_needs_math_z(left) || expr_needs_math_z(right))
                {
                    let (lp, ln) = translate_rust_math_z(left, names, old_names, result_term)?;
                    let (rp, rn) = translate_rust_math_z(right, names, old_names, result_term)?;
                    let lhs = antt_add_nat(lp, rn);
                    let rhs = antt_add_nat(rp, ln);
                    return match operator {
                        ContractBinaryOp::Eq => Ok(format!("(eqb {lhs} {rhs})")),
                        ContractBinaryOp::Ne => Ok(format!("(not (eqb {lhs} {rhs}))")),
                        ContractBinaryOp::Lt => Ok(format!("(ltb {lhs} {rhs})")),
                        ContractBinaryOp::Le => Ok(format!("(leb {lhs} {rhs})")),
                        ContractBinaryOp::Gt => Ok(format!("(ltb {rhs} {lhs})")),
                        ContractBinaryOp::Ge => Ok(format!("(leb {rhs} {lhs})")),
                        _ => unreachable!(),
                    };
                }
            }
            let l = translate_rust_contract_expr_with_state(left, names, old_names, result_term)?;
            let r = translate_rust_contract_expr_with_state(right, names, old_names, result_term)?;
            match operator {
                ContractBinaryOp::Add | ContractBinaryOp::WrappingAdd => {
                    let base = format!("({l} + {r})");
                    if *operator == ContractBinaryOp::WrappingAdd
                        || *domain == ContractDomain::Machine
                    {
                        if let ContractType::Integer { bits, .. } = ty {
                            return Ok(format!("({base} % {})", bit_modulus_str(*bits)?));
                        }
                    }
                    Ok(base)
                }
                ContractBinaryOp::Mul | ContractBinaryOp::WrappingMul => {
                    let base = format!("({l} * {r})");
                    if *operator == ContractBinaryOp::WrappingMul
                        || *domain == ContractDomain::Machine
                    {
                        if let ContractType::Integer { bits, .. } = ty {
                            return Ok(format!("({base} % {})", bit_modulus_str(*bits)?));
                        }
                    }
                    Ok(base)
                }
                ContractBinaryOp::Sub | ContractBinaryOp::WrappingSub => {
                    if *operator == ContractBinaryOp::WrappingSub
                        || *domain == ContractDomain::Machine
                    {
                        if let ContractType::Integer { bits, .. } = ty {
                            let m = bit_modulus_str(*bits)?;
                            return Ok(format!("((({l} + {m}) - {r}) % {m})"));
                        }
                    }
                    Ok(format!("({l} - {r})"))
                }
                ContractBinaryOp::Div => Ok(format!("({l} / {r})")),
                ContractBinaryOp::Rem => Ok(format!("({l} % {r})")),
                ContractBinaryOp::BitAnd => Ok(format!("(bit_and {l} {r})")),
                ContractBinaryOp::BitOr => Ok(format!("(bit_or {l} {r})")),
                ContractBinaryOp::BitXor => Ok(format!("(bit_xor {l} {r})")),
                ContractBinaryOp::Eq => {
                    if left.ty() == &ContractType::Bool {
                        Ok(format!("(beq {l} {r})"))
                    } else {
                        Ok(format!("(eqb {l} {r})"))
                    }
                }
                ContractBinaryOp::Ne => {
                    if left.ty() == &ContractType::Bool {
                        Ok(format!("(not (beq {l} {r}))"))
                    } else {
                        Ok(format!("(not (eqb {l} {r}))"))
                    }
                }
                ContractBinaryOp::Lt => Ok(format!("(ltb {l} {r})")),
                ContractBinaryOp::Le => Ok(format!("(leb {l} {r})")),
                ContractBinaryOp::Gt => Ok(format!("(ltb {r} {l})")),
                ContractBinaryOp::Ge => Ok(format!("(leb {r} {l})")),
                ContractBinaryOp::And => Ok(format!("({l} && {r})")),
                ContractBinaryOp::Or => Ok(format!("({l} || {r})")),
                ContractBinaryOp::Implies => Ok(format!("((not {l}) || {r})")),
                ContractBinaryOp::Shl | ContractBinaryOp::Shr => {
                    fn integer_bits(e: &ContractExpr) -> Option<u16> {
                        match e {
                            ContractExpr::Cast { expr: inner, .. }
                            | ContractExpr::Old { expr: inner, .. } => integer_bits(inner),
                            _ => match e.ty() {
                                ContractType::Integer { bits, .. } => Some(*bits),
                                _ => None,
                            },
                        }
                    }
                    let bits = match ty {
                        ContractType::Integer { bits, .. } => *bits,
                        _ => integer_bits(left).unwrap_or(64),
                    };
                    let scale = format!("(2 ^ ({r} % {bits}))");
                    if *operator == ContractBinaryOp::Shl {
                        Ok(format!("(({l} * {scale}) % {})", bit_modulus_str(bits)?))
                    } else {
                        Ok(format!("({l} / {scale})"))
                    }
                }
                other => Err(VerifyError::SharedScalar(format!(
                    "Rust contract binary operator `{other:?}` outside scalar AnTT subset"
                ))),
            }
        }
        ContractExpr::Conditional {
            condition,
            then_branch,
            else_branch,
            ..
        } => Ok(format!(
            "(cond {} {} {})",
            translate_rust_contract_expr_with_state(condition, names, old_names, result_term)?,
            translate_rust_contract_expr_with_state(then_branch, names, old_names, result_term)?,
            translate_rust_contract_expr_with_state(else_branch, names, old_names, result_term)?
        )),
        ContractExpr::Fits {
            target_type,
            expr: inner,
            ..
        } => {
            let val =
                translate_rust_contract_expr_with_state(inner, names, old_names, result_term)?;
            match target_type {
                ContractType::Integer { bits, .. } => {
                    Ok(format!("(ltb {val} {})", bit_modulus_str(*bits)?))
                }
                _ => Err(VerifyError::SharedScalar(
                    "fits target must be integer type".into(),
                )),
            }
        }
        other => Err(VerifyError::SharedScalar(format!(
            "Rust contract node `{other:?}` outside shared scalar subset"
        ))),
    }
}

/// Translate a single C++ or Rust contract clause string to AnTT boolean syntax.
pub fn translate_contract_clause_to_antt(
    unit: &SharedVerificationUnit,
    clause: &str,
    is_ensures: bool,
    names: &BTreeMap<String, String>,
    result_term: &str,
) -> Result<String, VerifyError> {
    match unit.language {
        SharedLanguage::Cpp => {
            let phase = if is_ensures {
                CppContractPhase::Ensures
            } else {
                CppContractPhase::Requires
            };
            let ctx = build_cpp_expr_context(unit, phase);
            let typed = parse_contract_expression(clause, &ctx)?;
            if !typed.ty.is_bool() {
                return Err(VerifyError::SharedScalar(format!(
                    "C++ contract clause `{clause}` must be boolean, got {}",
                    typed.ty.kind_name()
                )));
            }
            translate_cpp_typed_expr_to_antt(&typed, names, result_term)
        }
        SharedLanguage::Rust => {
            let phase = if is_ensures {
                RustContractPhase::Ensures
            } else {
                RustContractPhase::Requires
            };
            let env = ContractTypeEnv::from_shared_signature(
                &unit.parameters,
                &unit.return_type,
                Some(64),
            )?;
            let parsed = parse_rust_contract_expr(clause, &env, phase)?;
            if parsed.ty() != &ContractType::Bool {
                return Err(VerifyError::SharedScalar(format!(
                    "Rust contract clause `{clause}` must be boolean, got {:?}",
                    parsed.ty()
                )));
            }
            translate_rust_contract_expr_to_antt(&parsed, names, result_term)
        }
    }
}

pub(crate) fn check_scalar_receipt(
    receipt: &AnTTReceipt,
    project: &AnTTProjectInput,
) -> Result<(), VerifyError> {
    receipt.verify_integrity()?;
    if receipt.verdict == contracts_antt::DualKernelVerdict::Passed
        && (receipt.project_name != project.project_name
            || receipt.dual_kernel.shown_theorems != project.shown_theorems
            || project.files.iter().any(|(path, source)| {
                receipt.input_digests.get(path)
                    != Some(&contracts_schema::sha256_bytes(source.as_bytes()))
            }))
    {
        return Err(VerifyError::IntegrityViolation(
            "scalar receipt does not cover the generated files and theorems".into(),
        ));
    }
    Ok(())
}

/// Generate a complete dual-traversal `SharedScalarArtifacts` bundle (constructive
/// `Scalar.antt` project + independent Rattle `.rt` model) from a `SharedVerificationUnit`.
pub fn generate_shared_scalar_artifacts(
    unit: &SharedVerificationUnit,
) -> Result<SharedScalarArtifacts, VerifyError> {
    validate_shared_scalar_unit(unit)?;
    if unit.contract.annotation_status != AnnotationStatus::Ready {
        return Err(VerifyError::SharedScalar(
            "contract annotation_status is pending".to_string(),
        ));
    }
    let body = unit.body.as_ref().expect("validated body is Some");

    let param_indices: BTreeMap<String, usize> = unit
        .parameters
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.clone(), i))
        .collect();
    let names: BTreeMap<String, String> = unit
        .parameters
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.clone(), format!("p{i}")))
        .collect();

    let body_code_antt = serialize_shared_code_to_antt(body, &param_indices)?;
    let program_code = format!("(scope {body_code_antt})");
    let rattle_source = emit_rattle_module(unit)?;

    let params_vec: Vec<String> = (0..unit.parameters.len()).map(|i| format!("p{i}")).collect();
    let args_str = params_vec.join(" ");
    let binders = params_vec
        .iter()
        .map(|p| format!("({p} : ℕ)"))
        .collect::<Vec<_>>()
        .join(" ");
    let arrow_types = "ℕ → ".repeat(unit.parameters.len());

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

    let mut req_terms = Vec::new();
    for clause in &unit.contract.requires {
        req_terms.push(translate_contract_clause_to_antt(
            unit, clause, false, &names, "0",
        )?);
    }
    let pre_expr = if req_terms.is_empty() {
        "true".to_string()
    } else {
        req_terms.join(" && ")
    };

    let witness = witness::theorem(unit, &pre_expr, &args_str, &arrow_types)?;

    let mut ens_terms = Vec::new();
    for clause in &unit.contract.ensures {
        ens_terms.push(translate_contract_clause_to_antt(
            unit,
            clause,
            true,
            &names,
            &source_app,
        )?);
    }
    let post_expr = if ens_terms.is_empty() {
        "true".to_string()
    } else {
        ens_terms.join(" && ")
    };

    let mut range_hyps = Vec::new();
    for (i, param) in unit.parameters.iter().enumerate() {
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

    let needs_bits = body_code_antt.contains("(mask ")
        || body_code_antt.contains("(union_bits ")
        || body_code_antt.contains("(xor_bits ")
        || body_code_antt.contains("(arithmetic_right ")
        || pre_expr.contains("bit_")
        || post_expr.contains("bit_");
    let mut bit_widths: Vec<u16> = Vec::new();
    for param in &unit.parameters {
        if let SharedType::Integer { bits, .. } = param.ty {
            if !bit_widths.contains(&bits) {
                bit_widths.push(bits);
            }
        }
    }
    if let SharedType::Integer { bits, .. } = unit.return_type {
        if !bit_widths.contains(&bits) {
            bit_widths.push(bits);
        }
    }
    let has_bit_or = body_code_antt.contains("(union_bits ")
        || pre_expr.contains("bit_or")
        || post_expr.contains("bit_or");
    let has_bit_and = body_code_antt.contains("(mask ")
        || pre_expr.contains("bit_and")
        || post_expr.contains("bit_and");
    let has_bit_xor = body_code_antt.contains("(xor_bits ")
        || pre_expr.contains("bit_xor")
        || post_expr.contains("bit_xor");
    let bits_import = if needs_bits {
        if has_bit_or && has_bit_and && has_bit_xor {
            "from native.Bits use bit_laws, bit_and_comm, bit_or_comm, bit_and-bit_or_self, bit_or-bit_and_self, bit_and-bit_or_distrib_right, bit_xor-two-pow-sub-one, bit_and-bit_not-add\n"
        } else {
            "from native.Bits use bit_laws, bit_and_comm, bit_or_comm, bit_and-bit_or_self, bit_or-bit_and_self\n"
        }
    } else {
        ""
    };
    let tactic = if needs_bits {
        let mut laws = vec![
            "bit_laws".to_string(),
            "bit_and_comm".to_string(),
            "bit_or_comm".to_string(),
            "bit_and-bit_or_self".to_string(),
            "bit_or-bit_and_self".to_string(),
        ];
        if has_bit_or && has_bit_and && has_bit_xor {
            laws.push("bit_and-bit_or_distrib_right".to_string());
            for w in &bit_widths {
                laws.push(format!("bit_xor-two-pow-sub-one {w}"));
                laws.push(format!("bit_and-bit_not-add {w}"));
            }
        }
        format!("grind ({})", laws.join(", "))
    } else {
        "grind".to_string()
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
         program = {program_code}\n\n\
         abbrev pub source : {arrow_types}ℕ\n\
         source{sp}{args_str} = run program (λ index. {env_expr})\n\n\
         abbrev pub safe : {arrow_types}Bool\n\
         safe{sp}{args_str} = succeeds program (λ index. {env_expr})\n\n\
         {witness}pub source_contract : {theorem_sig}\n\
         {theorem_lhs} = {tactic}\n",
        sp = if args_str.is_empty() { "" } else { " " }
    );

    let mut project = AnTTProjectInput::new("obligations");
    project.add_packaged_library("verification/Scalar")?;
    project.add_file("src/Lib.antt", antt_source.clone());
    let theorem_name = "obligations.source_contract".to_string();
    project.show_theorem(theorem_name.clone());
    if !witness.is_empty() {
        project.show_theorem("obligations.precondition_witness");
    }

    Ok(SharedScalarArtifacts {
        target_id: unit.id.clone(),
        qualified_name: unit.qualified_name.clone(),
        language: unit.language,
        unit_fingerprint: unit.fingerprint.clone(),
        theorem_name,
        antt_program_term: program_code,
        antt_source,
        rattle_source,
        project,
    })
}

/// Evaluate a `SharedExpr` concretely under integer parameter assignments.
pub fn evaluate_shared_expr(
    expr: &SharedExpr,
    env: &BTreeMap<String, i128>,
) -> Result<i128, VerifyError> {
    let wrap_bits = |val: i128, ty: &SharedType| -> i128 {
        match ty {
            SharedType::Bool { .. } => i128::from(val != 0),
            SharedType::Integer { bits, signed, .. } => {
                if *bits == 128 {
                    val
                } else {
                    let modulus = 1i128 << *bits;
                    let rem = val.rem_euclid(modulus);
                    if *signed && rem >= (1i128 << (*bits - 1)) {
                        rem - modulus
                    } else {
                        rem
                    }
                }
            }
            _ => val,
        }
    };

    match expr {
        SharedExpr::Literal { value, .. } => {
            if let Some(b) = value.as_bool() {
                Ok(i128::from(b))
            } else if let Some(i) = value.as_i64() {
                Ok(i128::from(i))
            } else if let Some(u) = value.as_u64() {
                Ok(i128::from(u))
            } else {
                Err(VerifyError::SharedScalar(format!(
                    "cannot evaluate literal {value}"
                )))
            }
        }
        SharedExpr::Parameter { name, ty } => {
            let v = env.get(name).copied().ok_or_else(|| {
                VerifyError::SharedScalar(format!("missing argument for parameter `{name}`"))
            })?;
            Ok(wrap_bits(v, ty))
        }
        SharedExpr::Unary {
            operator,
            operand,
            ty,
        } => {
            let v = evaluate_shared_expr(operand, env)?;
            match operator.as_str() {
                "!" => Ok(i128::from(v == 0)),
                "-" => Ok(wrap_bits(v.wrapping_neg(), ty)),
                "+" => Ok(v),
                "~" => Ok(wrap_bits(!v, ty)),
                other => Err(VerifyError::SharedScalar(format!(
                    "cannot evaluate unary `{other}`"
                ))),
            }
        }
        SharedExpr::Binary {
            operator,
            left,
            right,
            ty,
            ..
        } => {
            let l = evaluate_shared_expr(left, env)?;
            let r = evaluate_shared_expr(right, env)?;
            let res = match operator.as_str() {
                "+" => wrap_bits(l.wrapping_add(r), ty),
                "-" => wrap_bits(l.wrapping_sub(r), ty),
                "*" => wrap_bits(l.wrapping_mul(r), ty),
                "/" => {
                    if r == 0 {
                        return Err(VerifyError::SharedScalar("division by zero".into()));
                    }
                    wrap_bits(l.checked_div(r).ok_or_else(clause_overflow)?, ty)
                }
                "%" => {
                    if r == 0 {
                        return Err(VerifyError::SharedScalar("remainder by zero".into()));
                    }
                    wrap_bits(l.checked_rem(r).ok_or_else(clause_overflow)?, ty)
                }
                "<<" => {
                    let bits = match ty {
                        SharedType::Integer { bits, .. } => u32::from(*bits),
                        _ => 32,
                    };
                    wrap_bits(l.wrapping_shl((r as u32) % bits), ty)
                }
                ">>" => {
                    let bits = match ty {
                        SharedType::Integer { bits, .. } => u32::from(*bits),
                        _ => 32,
                    };
                    wrap_bits(l.wrapping_shr((r as u32) % bits), ty)
                }
                "&" => wrap_bits(l & r, ty),
                "|" => wrap_bits(l | r, ty),
                "^" => wrap_bits(l ^ r, ty),
                "==" => i128::from(l == r),
                "!=" => i128::from(l != r),
                "<" => i128::from(l < r),
                "<=" => i128::from(l <= r),
                ">" => i128::from(l > r),
                ">=" => i128::from(l >= r),
                "&&" => i128::from(l != 0 && r != 0),
                "||" => i128::from(l != 0 || r != 0),
                other => {
                    return Err(VerifyError::SharedScalar(format!(
                        "cannot evaluate binary `{other}`"
                    )))
                }
            };
            Ok(res)
        }
        SharedExpr::Convert { rule, operand, ty } => {
            let v = evaluate_shared_expr(operand, env)?;
            if rule == "nonzero" {
                Ok(i128::from(v != 0))
            } else {
                Ok(wrap_bits(v, ty))
            }
        }
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => {
            if evaluate_shared_expr(condition, env)? != 0 {
                evaluate_shared_expr(then_expr, env)
            } else {
                evaluate_shared_expr(else_expr, env)
            }
        }
        SharedExpr::Fits {
            value, target_type, ..
        } => {
            let v = evaluate_shared_expr(value, env)?;
            match target_type {
                SharedType::Integer { bits, signed, .. } => {
                    Ok(i128::from(encode_machine_bits(v, *bits, *signed).is_ok()))
                }
                _ => Ok(0),
            }
        }
        SharedExpr::BinaryFits {
            operator,
            left,
            right,
            machine_type,
            ..
        } => {
            let l = evaluate_shared_expr(left, env)?;
            let r = evaluate_shared_expr(right, env)?;
            let val = match operator.as_str() {
                "+" => l.checked_add(r),
                "-" => l.checked_sub(r),
                "*" => l.checked_mul(r),
                _ => None,
            };
            let fits = match (val, machine_type) {
                (Some(v), SharedType::Integer { bits, signed, .. }) => {
                    encode_machine_bits(v, *bits, *signed).is_ok()
                }
                _ => false,
            };
            Ok(i128::from(fits))
        }
        SharedExpr::Guard {
            condition, body, ..
        } => {
            if evaluate_shared_expr(condition, env)? == 0 {
                return Err(VerifyError::SharedScalar("runtime panic guard failed".into()));
            }
            evaluate_shared_expr(body, env)
        }
        SharedExpr::Call { target_id, .. } => Err(VerifyError::SharedScalar(format!(
            "cannot evaluate unexpanded call `{target_id}`"
        ))),
        SharedExpr::FieldProject { .. }
        | SharedExpr::StructUpdate { .. }
        | SharedExpr::CursorSplit { .. }
        | SharedExpr::CollectionOp { .. }
        | SharedExpr::AsyncTransition { .. }
        | SharedExpr::Result { .. }
        | SharedExpr::Old { .. }
        | SharedExpr::Deref { .. }
        | SharedExpr::Index { .. }
        | SharedExpr::SliceLen { .. }
        | SharedExpr::SizeOf { .. }
        | SharedExpr::Implies { .. }
        | SharedExpr::Forall { .. }
        | SharedExpr::Exists { .. } => Err(VerifyError::SharedScalar(
            "cannot concretely evaluate non-scalar functional IR node in scalar evaluator"
                .to_string(),
        )),
    }
}

fn clause_overflow() -> VerifyError {
    VerifyError::SharedScalar("contract expression exceeds concrete evaluator range".into())
}

fn eval_cpp_typed_expr(expr: &TypedExpr, env: &BTreeMap<String, i128>) -> Result<i128, VerifyError> {
    match &expr.kind {
        TypedExprKind::LiteralBool { value } => Ok(i128::from(*value)),
        TypedExprKind::LiteralInt { value } => Ok(*value),
        TypedExprKind::Symbol { name } => env
            .get(name)
            .copied()
            .ok_or_else(|| VerifyError::SharedScalar(format!("missing symbol `{name}`"))),
        TypedExprKind::ToMath { value, .. } => eval_cpp_typed_expr(value, env),
        TypedExprKind::Unary { operator, value } => {
            let v = eval_cpp_typed_expr(value, env)?;
            match operator {
                CppUnaryOp::Not => Ok(i128::from(v == 0)),
                CppUnaryOp::Neg => v.checked_neg().ok_or_else(clause_overflow),
                CppUnaryOp::Plus => Ok(v),
                CppUnaryOp::BitNot => Ok(!v),
            }
        }
        TypedExprKind::Binary {
            operator,
            left,
            right,
            domain,
        } => {
            let l = eval_cpp_typed_expr(left, env)?;
            let r = eval_cpp_typed_expr(right, env)?;
            let wrap = |v: i128| -> i128 {
                if *domain == ExprDomainMode::Machine {
                    if let ExprType::Integer {
                        bits,
                        signed: false,
                        ..
                    } = expr.ty
                    {
                        if bits < 128 {
                            return v.rem_euclid(1i128 << bits);
                        }
                    }
                }
                v
            };
            Ok(match operator {
                CppBinaryOp::Add => wrap(l.checked_add(r).ok_or_else(clause_overflow)?),
                CppBinaryOp::Sub => wrap(l.checked_sub(r).ok_or_else(clause_overflow)?),
                CppBinaryOp::Mul => wrap(l.checked_mul(r).ok_or_else(clause_overflow)?),
                CppBinaryOp::Div => {
                    if r == 0 {
                        return Err(VerifyError::SharedScalar("clause div by zero".into()));
                    }
                    l.checked_div(r).ok_or_else(clause_overflow)?
                }
                CppBinaryOp::Rem => {
                    if r == 0 {
                        return Err(VerifyError::SharedScalar("clause rem by zero".into()));
                    }
                    l.checked_rem(r).ok_or_else(clause_overflow)?
                }
                CppBinaryOp::BitAnd => l & r,
                CppBinaryOp::BitOr => l | r,
                CppBinaryOp::BitXor => l ^ r,
                CppBinaryOp::Shl => wrap(l.wrapping_shl(r as u32)),
                CppBinaryOp::Shr => l.wrapping_shr(r as u32),
                CppBinaryOp::Eq => i128::from(l == r),
                CppBinaryOp::Ne => i128::from(l != r),
                CppBinaryOp::Lt => i128::from(l < r),
                CppBinaryOp::Le => i128::from(l <= r),
                CppBinaryOp::Gt => i128::from(l > r),
                CppBinaryOp::Ge => i128::from(l >= r),
                CppBinaryOp::And => i128::from(l != 0 && r != 0),
                CppBinaryOp::Or => i128::from(l != 0 || r != 0),
                CppBinaryOp::Implies => i128::from(l == 0 || r != 0),
            })
        }
        TypedExprKind::Conditional {
            condition,
            then_branch,
            else_branch,
        } => {
            if eval_cpp_typed_expr(condition, env)? != 0 {
                eval_cpp_typed_expr(then_branch, env)
            } else {
                eval_cpp_typed_expr(else_branch, env)
            }
        }
        _ => Err(VerifyError::SharedScalar(
            "unsupported C++ contract expression in concrete evaluator".into(),
        )),
    }
}

fn eval_rust_contract_expr(
    expr: &ContractExpr,
    env: &BTreeMap<String, i128>,
) -> Result<i128, VerifyError> {
    match expr {
        ContractExpr::BoolLit { value, .. } => Ok(i128::from(*value)),
        ContractExpr::IntLit { value, .. } => match value {
            IntLiteralValue::Signed(v) => Ok(*v),
            IntLiteralValue::Unsigned(v) => Ok(*v as i128),
        },
        ContractExpr::Symbol { name, .. } => env
            .get(name)
            .copied()
            .ok_or_else(|| VerifyError::SharedScalar(format!("missing symbol `{name}`"))),
        ContractExpr::Old { expr: inner, .. } => eval_rust_contract_expr(inner, env),
        ContractExpr::Cast {
            kind,
            expr: inner,
            ty,
        } => {
            let v = eval_rust_contract_expr(inner, env)?;
            if matches!(
                kind,
                contracts_frontend_rust::ContractCastKind::As
                    | contracts_frontend_rust::ContractCastKind::CastUnsigned
                    | contracts_frontend_rust::ContractCastKind::CastSigned
                    | contracts_frontend_rust::ContractCastKind::ToMachine
            ) {
                if let ContractType::Integer { bits, signed, .. } = ty {
                    if *bits < 128 {
                        let modulus = 1i128 << *bits;
                        let rem = v.rem_euclid(modulus);
                        return Ok(if *signed && rem >= (1i128 << (*bits - 1)) {
                            rem - modulus
                        } else {
                            rem
                        });
                    }
                }
            }
            Ok(v)
        }
        ContractExpr::Unary {
            operator, operand, ..
        } => {
            let v = eval_rust_contract_expr(operand, env)?;
            Ok(match operator {
                ContractUnaryOp::Not => i128::from(v == 0),
                ContractUnaryOp::Neg => v.checked_neg().ok_or_else(clause_overflow)?,
                ContractUnaryOp::Plus => v,
                ContractUnaryOp::BitNot => !v,
            })
        }
        ContractExpr::Binary {
            operator,
            left,
            right,
            domain,
            ty,
            ..
        } => {
            let l = eval_rust_contract_expr(left, env)?;
            let r = eval_rust_contract_expr(right, env)?;
            let wrap = |v: i128| -> i128 {
                if *domain == ContractDomain::Machine
                    || matches!(
                        operator,
                        ContractBinaryOp::WrappingAdd
                            | ContractBinaryOp::WrappingSub
                            | ContractBinaryOp::WrappingMul
                    )
                {
                    if let ContractType::Integer { bits, signed, .. } = ty {
                        if *bits < 128 {
                            let m = 1i128 << *bits;
                            let rem = v.rem_euclid(m);
                            return if *signed && rem >= (1i128 << (*bits - 1)) {
                                rem - m
                            } else {
                                rem
                            };
                        }
                    }
                }
                v
            };
            Ok(match operator {
                ContractBinaryOp::Add | ContractBinaryOp::WrappingAdd => {
                    wrap(l.checked_add(r).ok_or_else(clause_overflow)?)
                }
                ContractBinaryOp::Sub | ContractBinaryOp::WrappingSub => {
                    wrap(l.checked_sub(r).ok_or_else(clause_overflow)?)
                }
                ContractBinaryOp::Mul | ContractBinaryOp::WrappingMul => {
                    wrap(l.checked_mul(r).ok_or_else(clause_overflow)?)
                }
                ContractBinaryOp::Div => {
                    if r == 0 {
                        return Err(VerifyError::SharedScalar("div by zero".into()));
                    }
                    l.checked_div(r).ok_or_else(clause_overflow)?
                }
                ContractBinaryOp::Rem => {
                    if r == 0 {
                        return Err(VerifyError::SharedScalar("rem by zero".into()));
                    }
                    l.checked_rem(r).ok_or_else(clause_overflow)?
                }
                ContractBinaryOp::BitAnd => l & r,
                ContractBinaryOp::BitOr => l | r,
                ContractBinaryOp::BitXor => l ^ r,
                ContractBinaryOp::Shl => wrap(l.wrapping_shl(r as u32)),
                ContractBinaryOp::Shr => l.wrapping_shr(r as u32),
                ContractBinaryOp::Eq => i128::from(l == r),
                ContractBinaryOp::Ne => i128::from(l != r),
                ContractBinaryOp::Lt => i128::from(l < r),
                ContractBinaryOp::Le => i128::from(l <= r),
                ContractBinaryOp::Gt => i128::from(l > r),
                ContractBinaryOp::Ge => i128::from(l >= r),
                ContractBinaryOp::And => i128::from(l != 0 && r != 0),
                ContractBinaryOp::Or => i128::from(l != 0 || r != 0),
                ContractBinaryOp::Implies => i128::from(l == 0 || r != 0),
                _ => {
                    return Err(VerifyError::SharedScalar(format!(
                        "unsupported operator `{operator:?}` in concrete evaluator"
                    )))
                }
            })
        }
        ContractExpr::Conditional {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            if eval_rust_contract_expr(condition, env)? != 0 {
                eval_rust_contract_expr(then_branch, env)
            } else {
                eval_rust_contract_expr(else_branch, env)
            }
        }
        ContractExpr::Fits {
            target_type,
            expr: inner,
            ..
        } => {
            let v = eval_rust_contract_expr(inner, env)?;
            match target_type {
                ContractType::Integer { bits, signed, .. } => {
                    Ok(i128::from(encode_machine_bits(v, *bits, *signed).is_ok()))
                }
                _ => Ok(0),
            }
        }
        _ => Err(VerifyError::SharedScalar(
            "unsupported Rust contract node in concrete evaluator".into(),
        )),
    }
}

enum Predicate {
    Cpp(TypedExpr),
    Rust(ContractExpr),
}

impl Predicate {
    fn parse(unit: &SharedVerificationUnit, text: &str, post: bool) -> Result<Self, VerifyError> {
        Ok(match unit.language {
            SharedLanguage::Cpp => {
                let phase = if post {
                    CppContractPhase::Ensures
                } else {
                    CppContractPhase::Requires
                };
                Self::Cpp(parse_contract_expression(
                    text,
                    &build_cpp_expr_context(unit, phase),
                )?)
            }
            SharedLanguage::Rust => {
                let phase = if post {
                    RustContractPhase::Ensures
                } else {
                    RustContractPhase::Requires
                };
                let env = ContractTypeEnv::from_shared_signature(
                    &unit.parameters,
                    &unit.return_type,
                    Some(64),
                )?;
                Self::Rust(parse_rust_contract_expr(text, &env, phase)?)
            }
        })
    }

    fn evaluate(&self, env: &BTreeMap<String, i128>) -> Result<bool, VerifyError> {
        let value = match self {
            Self::Cpp(expr) => eval_cpp_typed_expr(expr, env),
            Self::Rust(expr) => eval_rust_contract_expr(expr, env),
        }?;
        Ok(value != 0)
    }
}

/// Evaluate a contract clause (requires or ensures) concretely under `env`.
pub fn evaluate_contract_clause(
    unit: &SharedVerificationUnit,
    clause: &str,
    is_ensures: bool,
    env: &BTreeMap<String, i128>,
) -> Result<bool, VerifyError> {
    Predicate::parse(unit, clause, is_ensures)?.evaluate(env)
}

pub(crate) fn candidate_values_for_type(ty: &SharedType) -> Vec<i128> {
    match ty {
        SharedType::Bool { .. } => vec![0, 1],
        SharedType::Integer { bits, signed, .. } => {
            let mut vals = vec![0, 1, 2, 7, 10, 42];
            if *signed {
                let max = if *bits == 128 {
                    i128::MAX
                } else {
                    (1i128 << (*bits - 1)) - 1
                };
                let min = if *bits == 128 {
                    i128::MIN
                } else {
                    -(1i128 << (*bits - 1))
                };
                vals.extend([-1, -2, max, max - 1, min]);
            } else {
                let max = if *bits == 128 {
                    i64::MAX as i128
                } else {
                    (1i128 << *bits) - 1
                };
                vals.extend([max, max - 1]);
            }
            vals
        }
        _ => vec![0, 1],
    }
}

/// Deterministic bounded concrete counterexample search over boundary & small values.
///
/// If an optional `ir_functions` slice is provided for C++ units, executes the
/// concrete witness through `contracts_frontend_cpp::ir::execute_ir_function` as well!
pub fn find_scalar_counterexample(
    unit: &SharedVerificationUnit,
    ir_functions: Option<&[IrFunction]>,
) -> Result<Option<ScalarCounterexample>, VerifyError> {
    let Some(ref body) = unit.body else {
        return Ok(None);
    };
    // Reuse typed clauses and input hints across bounded samples.
    let pre = unit
        .contract
        .requires
        .iter()
        .map(|s| Predicate::parse(unit, s, false))
        .collect::<Result<Vec<_>, _>>()?;
    let domains = witness::domains(unit, &pre);
    let post = unit
        .contract
        .ensures
        .iter()
        .map(|s| Predicate::parse(unit, s, true))
        .collect::<Result<Vec<_>, _>>()?;
    let mut env = BTreeMap::new();
    for index in 0..512 {
        let mut n = index;
        let mut args = vec![0; domains.len()];
        for (i, domain) in domains.iter().enumerate().rev() {
            args[i] = domain[n % domain.len()];
            n /= domain.len();
            env.insert(unit.parameters[i].name.clone(), args[i]);
        }
        if n != 0 {
            break;
        }
        if !pre.iter().all(|p| p.evaluate(&env).unwrap_or(false)) {
            continue;
        }

        let observed = match evaluate_shared_expr(body, &env) {
            Ok(v) => v,
            Err(err) => {
                return Ok(Some(ScalarCounterexample {
                    target_id: unit.id.clone(),
                    arguments: args,
                    observed_result: None,
                    failed_clause: format!("body evaluation failed: {err}"),
                    source: "native-scalar-evaluator".to_string(),
                    ir_trace: None,
                }));
            }
        };
        env.insert("result".to_string(), observed);

        for (ens, predicate) in unit.contract.ensures.iter().zip(&post) {
            if !predicate.evaluate(&env)? {
                let ir_trace = if let Some(fns) = ir_functions {
                    let margs: Vec<MachineValue> = unit
                        .parameters
                        .iter()
                        .zip(&args)
                        .map(|(p, &v)| match p.ty {
                            SharedType::Bool { .. } => MachineValue::Bool { value: v != 0 },
                            _ => MachineValue::Int { value: v },
                        })
                        .collect();
                    execute_ir_function(fns, &unit.id, margs, "c++23", 1024, None).ok()
                } else {
                    None
                };
                return Ok(Some(ScalarCounterexample {
                    target_id: unit.id.clone(),
                    arguments: args,
                    observed_result: Some(observed),
                    failed_clause: ens.clone(),
                    source: if ir_trace.is_some() {
                        "cpp-ir-machine+native-evaluator".to_string()
                    } else {
                        "native-scalar-evaluator".to_string()
                    },
                    ir_trace,
                }));
            }
        }
    }

    Ok(None)
}

/// Extract a concrete C++ IR execution counterexample directly using `execute_ir_function`.
pub fn extract_cpp_ir_counterexample(
    ir_functions: &[IrFunction],
    function_id: &str,
    arguments: Vec<MachineValue>,
    dialect: &str,
) -> Result<ReferenceTrace, VerifyError> {
    let trace = execute_ir_function(ir_functions, function_id, arguments, dialect, 4096, None)?;
    if trace.proof_status != ProofStatus::Unproved {
        return Err(VerifyError::IntegrityViolation(
            "reference IR execution trace must remain ProofStatus::Unproved".to_string(),
        ));
    }
    Ok(trace)
}

/// Build a `VerificationTarget` backed by a real extracted `SharedVerificationUnit`.
pub fn target_from_shared_unit(
    unit: SharedVerificationUnit,
    active_boundaries: Vec<ActiveBoundary>,
) -> VerificationTarget {
    VerificationTarget {
        id: unit.id.clone(),
        qualified_name: unit.qualified_name.clone(),
        source_file: unit.source.begin.file.clone(),
        domain: VerificationDomain::Scalar,
        annotation_status: unit.contract.annotation_status,
        obligation: crate::model::ObligationSpec::SharedScalarUnit {
            unit: Box::new(unit),
        },
        active_boundaries,
        internal_dependencies: Vec::new(),
        async_progress: None,
    }
}

/// Execute fresh shared source-level verification for a C++ or Rust `SharedVerificationUnit`.
///
/// Calls `extract_fn` BEFORE and AFTER proof execution to fail closed on any
/// source, contract, or fingerprint drift during verification!
pub fn verify_shared_unit_fresh<F, E>(
    extract_fn: F,
    executor: &E,
    active_boundaries: Vec<ActiveBoundary>,
    ir_functions: Option<&[IrFunction]>,
) -> Result<SharedVerificationVerdict, VerifyError>
where
    F: FnMut() -> Result<SharedVerificationUnit, VerifyError>,
    E: AnTTExecutor,
{
    verify_shared_snapshots(
        extract_fn,
        executor,
        |_| Ok(active_boundaries),
        ir_functions,
    )
}

/// Live extractors return independent owned snapshots. For an already extracted
/// immutable unit, borrow the same unit at both validation points.
pub(crate) fn verify_shared_snapshots<U: Borrow<SharedVerificationUnit>, E: AnTTExecutor>(
    mut extract_fn: impl FnMut() -> Result<U, VerifyError>,
    executor: &E,
    boundaries_for: impl FnOnce(&SharedVerificationUnit) -> Result<Vec<ActiveBoundary>, VerifyError>,
    ir_functions: Option<&[IrFunction]>,
) -> Result<SharedVerificationVerdict, VerifyError> {
    let before = extract_fn()?;
    let unit_before = before.borrow();
    unit_before.validate()?;
    let active_boundaries = boundaries_for(unit_before)?;
    let fp_before = unit_before.fingerprint.clone();

    // Pending annotations NEVER enter the prover and stay `Unproved`.
    if unit_before.contract.annotation_status == AnnotationStatus::Pending {
        let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
        let mut verdict = SharedVerificationVerdict {
            schema_version: 1,
            kind: "shared-scalar-verification-verdict".to_string(),
            guarantee_level: "source-level-only".to_string(),
            target_id: unit_before.id.clone(),
            qualified_name: unit_before.qualified_name.clone(),
            language: unit_before.language,
            unit_fingerprint: fp_before,
            annotation_status: AnnotationStatus::Pending,
            proof_status: ProofStatus::Unproved,
            progress,
            active_boundaries,
            freshness_verified: true,
            theorem_name: None,
            rattle_model_sha256: None,
            antt_receipt: None,
            counterexample: None,
            diagnostic: Some(
                "annotation_status is pending; readiness is distinct from proof outcomes"
                    .to_string(),
            ),
            verdict_sha256: String::new(),
        };
        verdict.verdict_sha256 = verdict.compute_sha256()?;
        verdict.verify_integrity()?;
        return Ok(verdict);
    }

    let artifacts = match generate_shared_scalar_artifacts(unit_before) {
        Ok(a) => a,
        Err(VerifyError::Unsupported { reason, .. }) | Err(VerifyError::SharedScalar(reason)) => {
            let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;
            let mut verdict = SharedVerificationVerdict {
                schema_version: 1,
                kind: "shared-scalar-verification-verdict".to_string(),
                guarantee_level: "source-level-only".to_string(),
                target_id: unit_before.id.clone(),
                qualified_name: unit_before.qualified_name.clone(),
                language: unit_before.language,
                unit_fingerprint: fp_before,
                annotation_status: unit_before.contract.annotation_status,
                proof_status: ProofStatus::Unsupported,
                progress,
                active_boundaries,
                freshness_verified: true,
                theorem_name: None,
                rattle_model_sha256: None,
                antt_receipt: None,
                counterexample: None,
                diagnostic: Some(reason),
                verdict_sha256: String::new(),
            };
            verdict.verdict_sha256 = verdict.compute_sha256()?;
            verdict.verify_integrity()?;
            return Ok(verdict);
        }
        Err(err) => return Err(err),
    };

    let rattle_sha = contracts_schema::sha256_bytes(artifacts.rattle_source.as_bytes());
    let mut boundaries = active_boundaries;
    for assumption in &unit_before.contract.assumptions {
        boundaries.push(ActiveBoundary {
            boundary_id: format!("unit-assumption:{}", assumption),
            category: "unit-external-assumption".to_string(),
            reason: "declared external assumption on SharedVerificationUnit".to_string(),
            assumption_text: assumption.clone(),
        });
    }

    // Run concrete counterexample pre-check alongside dual-kernel AnTT so broken contracts
    // always produce concrete counterexample evidence (even under mock executors).
    let concrete_ce = find_scalar_counterexample(unit_before, ir_functions)?;

    let (raw_status, receipt_opt, mut diagnostic) = if let Some(ref ce) = concrete_ce {
        (
            ProofStatus::Violated,
            None,
            Some(format!(
                "concrete counterexample refutes `{}` at args {:?}",
                ce.failed_clause, ce.arguments
            )),
        )
    } else {
        match executor.execute(&artifacts.project) {
            Ok(receipt) => {
                check_scalar_receipt(&receipt, &artifacts.project)?;
                match receipt.verdict {
                    contracts_antt::DualKernelVerdict::Passed => {
                        (ProofStatus::Proved, Some(receipt), None)
                    }
                    contracts_antt::DualKernelVerdict::Rejected => (
                        ProofStatus::Violated,
                        Some(receipt),
                        Some("dual-kernel AnTT rejected scalar obligation".to_string()),
                    ),
                    contracts_antt::DualKernelVerdict::ToolError => (
                        ProofStatus::ToolError,
                        Some(receipt),
                        Some("dual-kernel AnTT reported tool-error".to_string()),
                    ),
                }
            }
            Err(contracts_antt::AnTTError::ElaborationFailed {
                exit_code: Some(1),
                reason,
                stdout,
                stderr,
            })
            | Err(contracts_antt::AnTTError::DualKernelFailed {
                exit_code: Some(1),
                reason,
                stdout,
                stderr,
            }) => {
                let detail = if !stderr.trim().is_empty() {
                    stderr.trim()
                } else {
                    stdout.trim()
                };
                let snippet: String = detail.chars().take(400).collect();
                (
                    ProofStatus::Violated,
                    None,
                    Some(if snippet.is_empty() {
                        format!("scalar obligation rejected by AnTT: {reason}")
                    } else {
                        format!("scalar obligation rejected by AnTT: {reason} ({snippet})")
                    }),
                )
            }
            Err(err) => (
                ProofStatus::ToolError,
                None,
                Some(format!("AnTT verification failed closed: {err}")),
            ),
        }
    };

    // Fresh post-verification re-extraction integrity check!
    let after = extract_fn()?;
    let unit_after = after.borrow();
    unit_after.validate()?;
    if unit_after.fingerprint != fp_before
        || unit_after.source_sha256 != unit_before.source_sha256
        || unit_after.contract != unit_before.contract
    {
        return Err(VerifyError::IntegrityViolation(format!(
            "freshness violation for `{}`: input unit changed during verification (before={}, after={})",
            unit_before.id, fp_before, unit_after.fingerprint
        )));
    }

    // Check if an IR trace encountered UB/Terminate/Erroneous on the witness.
    if let Some(ref ce) = concrete_ce {
        if let Some(ref tr) = ce.ir_trace {
            if matches!(
                tr.outcome.kind,
                ExecOutcomeKind::Undefined
                    | ExecOutcomeKind::Erroneous
                    | ExecOutcomeKind::Terminate
            ) {
                diagnostic = Some(format!(
                    "IR reference machine observed {:?} on counterexample args {:?}",
                    tr.outcome.kind, ce.arguments
                ));
            }
        }
    }

    let proof_status = classify_with_boundaries(raw_status, &boundaries);
    let progress = build_progress_record(ProofStatus::Unproved, Vec::new())?;

    let mut verdict = SharedVerificationVerdict {
        schema_version: 1,
        kind: "shared-scalar-verification-verdict".to_string(),
        guarantee_level: "source-level-only".to_string(),
        target_id: unit_before.id.clone(),
        qualified_name: unit_before.qualified_name.clone(),
        language: unit_before.language,
        unit_fingerprint: fp_before,
        annotation_status: unit_before.contract.annotation_status,
        proof_status,
        progress,
        active_boundaries: boundaries,
        freshness_verified: true,
        theorem_name: Some(artifacts.theorem_name),
        rattle_model_sha256: Some(rattle_sha),
        antt_receipt: receipt_opt,
        counterexample: concrete_ce,
        diagnostic,
        verdict_sha256: String::new(),
    };
    verdict.verdict_sha256 = verdict.compute_sha256()?;
    verdict.verify_integrity()?;
    Ok(verdict)
}
