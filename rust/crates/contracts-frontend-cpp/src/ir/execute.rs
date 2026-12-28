//! Bounded concrete reference `Machine` interpreter for scalar C++ IR v1.
//!
//! Never a proof backend (`proof_status` is strictly `ProofStatus::Unproved`).
//! Models exact C++23 vs C++26 scalar semantics:
//! - Storage reservation, object lifetime begin/end, storage release, and reverse-order scope cleanup
//! - Signed integer overflow UB vs unsigned modulo-2^bits wrapping
//! - Division/remainder by zero and `INT_MIN / -1` UB
//! - Shift count out-of-range UB
//! - Automatic uninitialized scalar reads: `Undefined` in C++23 vs `Erroneous` in C++26
//! - Heap `new`/`delete`, injectable `std::bad_alloc`, throwing `new` initializer rollback,
//!   use-after-delete, double-delete, scope-escape dangling deref, invalid pointer value read (`Incomplete`)
//! - Exception throw/catch propagation and `noexcept` escape -> `Terminate`
//! - Bounded step count and recursion depth.

use contracts_schema::ProofStatus;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

use crate::error::CppFrontendError;
use crate::ir::schema::{
    validate_ir_function, ExtractionStatus, IrExpr, IrFunction, IrPlace, IrSourceSpan, IrStmt,
    IrType,
};

const MAX_CALL_DEPTH: usize = 128;

/// Runtime concrete value manipulated by the scalar IR `Machine`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum MachineValue {
    Int { value: i128 },
    Bool { value: bool },
    Pointer { object: String },
    Null,
    Void,
}

impl MachineValue {
    pub fn as_int(&self) -> Result<i128, CppFrontendError> {
        match self {
            Self::Int { value } => Ok(*value),
            Self::Bool { value } => Ok(if *value { 1 } else { 0 }),
            _ => Err(CppFrontendError::Ir(format!(
                "expected integral MachineValue, got {self:?}"
            ))),
        }
    }
}

/// Concrete execution outcome kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ExecOutcomeKind {
    Normal,
    Exception,
    Undefined,
    Erroneous,
    Terminate,
    Incomplete,
    Unproved,
}

/// Terminal outcome of concrete scalar IR execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecutionOutcome {
    pub kind: ExecOutcomeKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub value: Option<MachineValue>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exception_type: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub node_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<IrSourceSpan>,
}

/// Single runtime transition event in the execution trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TraceEvent {
    pub event: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub node: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub object: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub storage: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub value: Option<MachineValue>,
}

/// Simulated heap / automatic / parameter storage cell.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HeapObject {
    #[serde(rename = "type")]
    pub ty: IrType,
    pub value: Option<MachineValue>,
    pub initialized: bool,
    pub alive: bool,
    pub storage_alive: bool,
    pub storage: String,
}

/// Complete concrete reference trace returned by `execute_ir_function`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReferenceTrace {
    pub kind: String,
    pub proof_status: ProofStatus,
    pub dialect: String,
    pub function: String,
    pub ir_fingerprint: String,
    pub outcome: ExecutionOutcome,
    pub trace: Vec<TraceEvent>,
    pub heap: BTreeMap<String, HeapObject>,
}

#[derive(Debug, Clone)]
struct ExceptionPayload {
    value: Option<MachineValue>,
    exception_type: Option<IrType>,
    external_cpp: Option<String>,
    node_id: String,
    source: IrSourceSpan,
}

#[derive(Debug, Clone)]
enum Signal {
    Return {
        value: Option<MachineValue>,
        node_id: String,
    },
    Break,
    Continue,
    Exception(Box<ExceptionPayload>),
    Abrupt(Box<ExecutionOutcome>),
}

/// Concrete scalar IR virtual machine.
pub struct Machine<'a> {
    functions: BTreeMap<&'a str, &'a IrFunction>,
    remaining_steps: i64,
    heap: BTreeMap<String, HeapObject>,
    trace: Vec<TraceEvent>,
    allocations: usize,
    allocation_failure_at: Option<usize>,
    env: BTreeMap<String, String>,
    scopes: Vec<Vec<(String, String)>>,
    dialect: String,
    call_depth: usize,
}

impl<'a> Machine<'a> {
    pub fn new(
        functions: &'a [IrFunction],
        step_limit: usize,
        allocation_failure_at: Option<usize>,
        dialect: impl Into<String>,
    ) -> Self {
        let map = functions.iter().map(|f| (f.id.as_str(), f)).collect();
        Self {
            functions: map,
            remaining_steps: step_limit as i64,
            heap: BTreeMap::new(),
            trace: Vec::new(),
            allocations: 0,
            allocation_failure_at,
            env: BTreeMap::new(),
            scopes: Vec::new(),
            dialect: dialect.into(),
            call_depth: 0,
        }
    }

    fn emit(&mut self, event: &str, node: Option<&str>, object: Option<String>, storage: Option<&str>, target: Option<&str>, value: Option<MachineValue>) {
        self.trace.push(TraceEvent {
            event: event.to_string(),
            node: node.map(str::to_string),
            object,
            storage: storage.map(str::to_string),
            target: target.map(str::to_string),
            value,
        });
    }

    fn tick(&mut self, node_id: &str, source: &IrSourceSpan) -> Result<(), Signal> {
        self.remaining_steps -= 1;
        if self.remaining_steps < 0 {
            return Err(Signal::Abrupt(Box::new(ExecutionOutcome {
                kind: ExecOutcomeKind::Unproved,
                value: None,
                reason: Some("reference execution step bound exhausted".to_string()),
                exception_type: None,
                node_id: Some(node_id.to_string()),
                source: Some(source.clone()),
            })));
        }
        Ok(())
    }

    fn undefined(node_id: &str, source: &IrSourceSpan, reason: &str) -> Signal {
        Signal::Abrupt(Box::new(ExecutionOutcome {
            kind: ExecOutcomeKind::Undefined,
            value: None,
            reason: Some(reason.to_string()),
            exception_type: None,
            node_id: Some(node_id.to_string()),
            source: Some(source.clone()),
        }))
    }

    fn reserve(&mut self, ty: &IrType, storage: &str, node_id: Option<&str>) -> String {
        let oid = format!("o{}", self.heap.len());
        self.heap.insert(
            oid.clone(),
            HeapObject {
                ty: ty.clone(),
                value: None,
                initialized: false,
                alive: false,
                storage_alive: true,
                storage: storage.to_string(),
            },
        );
        self.emit(
            "reserve-storage",
            node_id,
            Some(oid.clone()),
            Some(storage),
            None,
            None,
        );
        oid
    }

    fn begin_lifetime(
        &mut self,
        oid: &str,
        value: Option<MachineValue>,
        initialized: bool,
        node_id: Option<&str>,
    ) {
        if let Some(obj) = self.heap.get_mut(oid) {
            obj.alive = true;
            obj.value = value.clone();
            obj.initialized = initialized;
        }
        self.emit(
            "begin-lifetime",
            node_id,
            Some(oid.to_string()),
            None,
            None,
            value,
        );
    }

    fn fresh(
        &mut self,
        ty: &IrType,
        value: Option<MachineValue>,
        initialized: bool,
        storage: &str,
        node_id: Option<&str>,
    ) -> String {
        let oid = self.reserve(ty, storage, node_id);
        self.begin_lifetime(&oid, value, initialized, node_id);
        oid
    }

    fn end_lifetime(&mut self, oid: &str, node_id: Option<&str>) {
        if let Some(obj) = self.heap.get_mut(oid) {
            obj.alive = false;
        }
        self.emit("end-lifetime", node_id, Some(oid.to_string()), None, None, None);
    }

    fn release_storage(&mut self, oid: &str, node_id: Option<&str>) {
        if let Some(obj) = self.heap.get_mut(oid) {
            obj.storage_alive = false;
        }
        self.emit(
            "release-storage",
            node_id,
            Some(oid.to_string()),
            None,
            None,
            None,
        );
    }

    fn check_pointer_value(
        &self,
        val: &MachineValue,
        node_id: &str,
        source: &IrSourceSpan,
    ) -> Result<(), Signal> {
        if let MachineValue::Pointer { object } = val {
            if !self
                .heap
                .get(object)
                .is_some_and(|obj| obj.storage_alive)
            {
                return Err(Signal::Abrupt(Box::new(ExecutionOutcome {
                    kind: ExecOutcomeKind::Incomplete,
                    value: None,
                    reason: Some(
                        "invalid pointer value use is implementation-defined".to_string(),
                    ),
                    exception_type: None,
                    node_id: Some(node_id.to_string()),
                    source: Some(source.clone()),
                })));
            }
        }
        Ok(())
    }

    fn truth(
        &self,
        val: &MachineValue,
        node_id: &str,
        source: &IrSourceSpan,
    ) -> Result<bool, Signal> {
        self.check_pointer_value(val, node_id, source)?;
        Ok(match val {
            MachineValue::Bool { value } => *value,
            MachineValue::Int { value } => *value != 0,
            MachineValue::Pointer { .. } => true,
            MachineValue::Null | MachineValue::Void => false,
        })
    }

    fn check_object(
        &self,
        oid: &str,
        expected_ty: Option<&IrType>,
        require_lifetime: bool,
        node_id: &str,
        source: &IrSourceSpan,
    ) -> Result<&HeapObject, Signal> {
        let Some(obj) = self.heap.get(oid) else {
            return Err(Self::undefined(node_id, source, "null or invalid pointer"));
        };
        if !obj.storage_alive || (require_lifetime && !obj.alive) {
            return Err(Self::undefined(
                node_id,
                source,
                "access outside object lifetime",
            ));
        }
        if let Some(ety) = expected_ty {
            if !obj.ty.compatible_with(ety) {
                return Err(Self::undefined(
                    node_id,
                    source,
                    "type-incompatible object access",
                ));
            }
        }
        Ok(obj)
    }

    fn load(
        &mut self,
        oid: &str,
        expected_ty: &IrType,
        node_id: &str,
        source: &IrSourceSpan,
    ) -> Result<MachineValue, Signal> {
        let obj = self.check_object(oid, Some(expected_ty), true, node_id, source)?;
        if !obj.initialized {
            if self.dialect == "c++26" && obj.storage == "automatic" {
                return Err(Signal::Abrupt(Box::new(ExecutionOutcome {
                    kind: ExecOutcomeKind::Erroneous,
                    value: None,
                    reason: Some(
                        "read of erroneous uninitialized automatic scalar".to_string(),
                    ),
                    exception_type: None,
                    node_id: Some(node_id.to_string()),
                    source: Some(source.clone()),
                })));
            }
            return Err(Self::undefined(
                node_id,
                source,
                "read of indeterminate scalar",
            ));
        }
        let val = obj
            .value
            .clone()
            .unwrap_or(MachineValue::Void);
        self.emit(
            "load",
            Some(node_id),
            Some(oid.to_string()),
            None,
            None,
            Some(val.clone()),
        );
        Ok(val)
    }

    fn store(
        &mut self,
        oid: &str,
        value: MachineValue,
        expected_ty: &IrType,
        node_id: &str,
        source: &IrSourceSpan,
    ) -> Result<(), Signal> {
        let _ = self.check_object(oid, Some(expected_ty), true, node_id, source)?;
        if let Some(obj) = self.heap.get_mut(oid) {
            obj.value = Some(value.clone());
            obj.initialized = true;
        }
        self.emit(
            "store",
            Some(node_id),
            Some(oid.to_string()),
            None,
            None,
            Some(value),
        );
        Ok(())
    }

    /// Normalize an integer value into `ty`'s machine representation, raising UB on signed overflow when requested.
    pub fn normalize_integral(
        value: i128,
        ty: &IrType,
        check_overflow: bool,
    ) -> Result<MachineValue, &'static str> {
        match ty {
            IrType::Bool { .. } => Ok(MachineValue::Bool { value: value != 0 }),
            IrType::Integer { bits, signed, .. } => {
                let b = *bits as u32;
                let modulus = 1i128 << b;
                let half = 1i128 << (b - 1);
                if check_overflow && *signed && (value < -half || value > half - 1) {
                    return Err("signed arithmetic overflow");
                }
                let wrapped = value.rem_euclid(modulus);
                let result = if *signed && wrapped >= half {
                    wrapped - modulus
                } else {
                    wrapped
                };
                Ok(MachineValue::Int { value: result })
            }
            _ => Err("expected integral type"),
        }
    }

    fn eval_binary(
        &self,
        operator: &str,
        left: MachineValue,
        right: MachineValue,
        operand_ty: &IrType,
        node_id: &str,
        source: &IrSourceSpan,
    ) -> Result<MachineValue, Signal> {
        if matches!(operator, "==" | "!=" | "<" | "<=" | ">" | ">=") {
            self.check_pointer_value(&left, node_id, source)?;
            self.check_pointer_value(&right, node_id, source)?;
            let res = match (left, right) {
                (MachineValue::Pointer { object: a }, MachineValue::Pointer { object: b }) => {
                    match operator {
                        "==" => a == b,
                        "!=" => a != b,
                        _ => {
                            return Err(Self::undefined(
                                node_id,
                                source,
                                "unsupported pointer ordering",
                            ))
                        }
                    }
                }
                (MachineValue::Null, MachineValue::Null) => operator == "==",
                (MachineValue::Pointer { .. }, MachineValue::Null)
                | (MachineValue::Null, MachineValue::Pointer { .. }) => operator == "!=",
                (l, r) => {
                    let li = l.as_int().map_err(|_| {
                        Self::undefined(node_id, source, "non-integral comparison operand")
                    })?;
                    let ri = r.as_int().map_err(|_| {
                        Self::undefined(node_id, source, "non-integral comparison operand")
                    })?;
                    match operator {
                        "==" => li == ri,
                        "!=" => li != ri,
                        "<" => li < ri,
                        "<=" => li <= ri,
                        ">" => li > ri,
                        ">=" => li >= ri,
                        _ => unreachable!(),
                    }
                }
            };
            return Ok(MachineValue::Bool { value: res });
        }

        let li = left
            .as_int()
            .map_err(|_| Self::undefined(node_id, source, "non-integral binary LHS"))?;
        let ri = right
            .as_int()
            .map_err(|_| Self::undefined(node_id, source, "non-integral binary RHS"))?;

        let raw = match operator {
            "+" => li.checked_add(ri).unwrap_or(i128::MAX),
            "-" => li.checked_sub(ri).unwrap_or(i128::MIN),
            "*" => li.checked_mul(ri).unwrap_or(i128::MAX),
            "&" => li & ri,
            "|" => li | ri,
            "^" => li ^ ri,
            "/" | "%" => {
                if ri == 0 {
                    return Err(Self::undefined(node_id, source, "division by zero"));
                }
                if let IrType::Integer {
                    bits, signed: true, ..
                } = operand_ty
                {
                    let min_val = -(1i128 << (*bits as u32 - 1));
                    if li == min_val && ri == -1 {
                        return Err(Self::undefined(
                            node_id,
                            source,
                            "signed minimum divided by minus one",
                        ));
                    }
                }
                if operator == "/" {
                    li / ri
                } else {
                    li % ri
                }
            }
            "<<" | ">>" => {
                let bits = match operand_ty {
                    IrType::Integer { bits, .. } => *bits as i128,
                    _ => 32,
                };
                if ri < 0 || ri >= bits {
                    return Err(Self::undefined(
                        node_id,
                        source,
                        "shift count outside promoted left width",
                    ));
                }
                let shift = ri as u32;
                if operator == "<<" {
                    li.wrapping_shl(shift)
                } else {
                    li >> shift
                }
            }
            _ => {
                return Err(Self::undefined(
                    node_id,
                    source,
                    "unsupported binary operator",
                ))
            }
        };

        let check_overflow = matches!(operator, "+" | "-" | "*");
        Self::normalize_integral(raw, operand_ty, check_overflow)
            .map_err(|msg| Self::undefined(node_id, source, msg))
    }

    fn eval_place(&mut self, place: &IrPlace) -> Result<String, Signal> {
        self.tick(place.id(), place.source())?;
        match place {
            IrPlace::Variable {
                id,
                source,
                variable,
                ..
            } => self.env.get(variable).cloned().ok_or_else(|| {
                Self::undefined(id, source, "reference before declaration lifetime")
            }),
            IrPlace::Deref {
                id,
                source,
                ty,
                pointer,
                ..
            } => {
                let ptr_val = self.eval_expr(pointer)?;
                match ptr_val {
                    MachineValue::Pointer { object } => {
                        let _ = self.check_object(&object, Some(ty), false, id, source)?;
                        Ok(object)
                    }
                    _ => Err(Self::undefined(id, source, "null or invalid pointer")),
                }
            }
        }
    }

    fn eval_expr(&mut self, expr: &IrExpr) -> Result<MachineValue, Signal> {
        self.tick(expr.id(), expr.source())?;
        match expr {
            IrExpr::Literal { ty, value, .. } => Ok(match (ty, value) {
                (IrType::Null, None) => MachineValue::Null,
                (IrType::Bool { .. }, Some(v)) => MachineValue::Bool { value: *v != 0 },
                (IrType::Integer { .. }, Some(v)) => MachineValue::Int { value: *v },
                _ => MachineValue::Void,
            }),
            IrExpr::Load {
                id,
                source,
                ty,
                place,
                ..
            } => {
                let oid = self.eval_place(place)?;
                self.load(&oid, ty, id, source)
            }
            IrExpr::Address { place, .. } => {
                let oid = self.eval_place(place)?;
                Ok(MachineValue::Pointer { object: oid })
            }
            IrExpr::Discard {
                place, expression, ..
            } => {
                if let Some(p) = place {
                    let _ = self.eval_place(p)?;
                } else if let Some(e) = expression {
                    let _ = self.eval_expr(e)?;
                }
                Ok(MachineValue::Void)
            }
            IrExpr::Convert {
                id,
                source,
                ty,
                value,
                rule,
            } => {
                let v = self.eval_expr(value)?;
                match rule.as_str() {
                    "nonzero" | "nonnull" => {
                        let b = self.truth(&v, id, source)?;
                        Ok(MachineValue::Bool { value: b })
                    }
                    "null-pointer" => Ok(MachineValue::Null),
                    _ => {
                        let iv = v.as_int().map_err(|_| {
                            Self::undefined(id, source, "non-integral convert operand")
                        })?;
                        Self::normalize_integral(iv, ty, false)
                            .map_err(|msg| Self::undefined(id, source, msg))
                    }
                }
            }
            IrExpr::Unary {
                id,
                source,
                ty,
                operator,
                operand,
                ..
            } => {
                let v = self.eval_expr(operand)?;
                match operator.as_str() {
                    "!" => {
                        let b = self.truth(&v, id, source)?;
                        Ok(MachineValue::Bool { value: !b })
                    }
                    "+" if matches!(ty, IrType::Pointer { .. }) => {
                        self.check_pointer_value(&v, id, source)?;
                        Ok(v)
                    }
                    "+" | "-" | "~" => {
                        let iv = v.as_int().map_err(|_| {
                            Self::undefined(id, source, "non-integral unary operand")
                        })?;
                        let res = match operator.as_str() {
                            "+" => iv,
                            "-" => -iv,
                            "~" => !iv,
                            _ => unreachable!(),
                        };
                        Self::normalize_integral(res, ty, operator == "-")
                            .map_err(|msg| Self::undefined(id, source, msg))
                    }
                    _ => Err(Self::undefined(id, source, "unsupported unary operator")),
                }
            }
            IrExpr::Binary {
                id,
                source,
                operator,
                left,
                right,
                ..
            } => {
                let lv = self.eval_expr(left)?;
                if operator == "&&" && !self.truth(&lv, id, source)? {
                    return Ok(MachineValue::Bool { value: false });
                }
                if operator == "||" && self.truth(&lv, id, source)? {
                    return Ok(MachineValue::Bool { value: true });
                }
                let rv = self.eval_expr(right)?;
                if operator == "&&" || operator == "||" {
                    return Ok(MachineValue::Bool {
                        value: self.truth(&rv, id, source)?,
                    });
                }
                if operator == "," {
                    return Ok(rv);
                }
                self.eval_binary(operator, lv, rv, left.ty(), id, source)
            }
            IrExpr::Assign {
                id,
                source,
                place,
                value,
                operator,
                ..
            } => {
                // C++17+: evaluate RHS before LHS!
                let mut val = self.eval_expr(value)?;
                let oid = self.eval_place(place)?;
                if operator != "=" {
                    let cur = self.load(&oid, place.ty(), id, source)?;
                    let bin_op = &operator[..operator.len() - 1];
                    val = self.eval_binary(bin_op, cur, val, place.ty(), id, source)?;
                }
                self.store(&oid, val.clone(), place.ty(), id, source)?;
                Ok(val)
            }
            IrExpr::Conditional {
                id,
                source,
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                let cond = self.eval_expr(condition)?;
                if self.truth(&cond, id, source)? {
                    self.eval_expr(then_expr)
                } else {
                    self.eval_expr(else_expr)
                }
            }
            IrExpr::Call {
                id,
                source,
                target,
                arguments,
                ..
            } => {
                let mut args = Vec::with_capacity(arguments.len());
                for a in arguments {
                    args.push(self.eval_expr(a)?);
                }
                self.invoke_function(target, args, Some((id.as_str(), source)))
            }
            IrExpr::Allocate {
                id,
                source,
                initializer,
                allocated_type,
                ..
            } => {
                self.allocations += 1;
                if self.allocation_failure_at == Some(self.allocations) {
                    return Err(Signal::Exception(Box::new(ExceptionPayload {
                        value: None,
                        exception_type: None,
                        external_cpp: Some("std::bad_alloc".to_string()),
                        node_id: id.clone(),
                        source: source.clone(),
                    })));
                }
                let oid = self.reserve(allocated_type, "scalar-new", Some(id));
                let init_val = if let Some(init_expr) = initializer {
                    match self.eval_expr(init_expr) {
                        Ok(v) => Some(v),
                        Err(sig) => {
                            if matches!(sig, Signal::Exception(_)) {
                                self.release_storage(&oid, Some(id));
                                self.emit("deallocate", Some(id), Some(oid), None, None, None);
                            }
                            return Err(sig);
                        }
                    }
                } else {
                    None
                };
                self.begin_lifetime(&oid, init_val, initializer.is_some(), Some(id));
                Ok(MachineValue::Pointer { object: oid })
            }
            IrExpr::Deallocate {
                id,
                source,
                pointer,
                ..
            } => {
                let ptr_val = self.eval_expr(pointer)?;
                if let MachineValue::Pointer { object } = ptr_val {
                    let obj = self.check_object(&object, None, true, id, source)?;
                    if obj.storage != "scalar-new" {
                        return Err(Self::undefined(id, source, "delete of non-new object"));
                    }
                    self.end_lifetime(&object, Some(id));
                    self.release_storage(&object, Some(id));
                    self.emit("deallocate", Some(id), Some(object), None, None, None);
                }
                Ok(MachineValue::Void)
            }
            IrExpr::Throw {
                id,
                source,
                value,
                exception_type,
                ..
            } => {
                let val = self.eval_expr(value)?;
                self.emit("throw", Some(id), None, None, None, Some(val.clone()));
                Err(Signal::Exception(Box::new(ExceptionPayload {
                    value: Some(val),
                    exception_type: Some(exception_type.clone()),
                    external_cpp: None,
                    node_id: id.clone(),
                    source: source.clone(),
                })))
            }
        }
    }

    fn eval_stmt(&mut self, stmt: &IrStmt) -> Result<(), Signal> {
        match stmt {
            IrStmt::DeclGroup { declarations } => {
                for d in declarations {
                    self.eval_stmt(d)?;
                }
                Ok(())
            }
            IrStmt::Scope {
                id,
                source,
                statements,
                ..
            } => {
                self.tick(id, source)?;
                self.scopes.push(Vec::new());
                let mut outcome = Ok(());
                for s in statements {
                    if let Err(sig) = self.eval_stmt(s) {
                        outcome = Err(sig);
                        break;
                    }
                }
                let do_cleanup = match &outcome {
                    Ok(()) => true,
                    Err(
                        Signal::Return { .. }
                        | Signal::Break
                        | Signal::Continue
                        | Signal::Exception(_),
                    ) => true,
                    Err(Signal::Abrupt(_)) => false,
                };
                if let Some(objects) = self.scopes.pop() {
                    if do_cleanup {
                        for (var_id, oid) in objects.into_iter().rev() {
                            self.end_lifetime(&oid, Some(id));
                            self.release_storage(&oid, Some(id));
                            self.env.remove(&var_id);
                        }
                    }
                }
                outcome
            }
            IrStmt::Declare {
                id,
                source,
                variable,
                initializer,
                ..
            } => {
                self.tick(id, source)?;
                let oid = self.reserve(&variable.ty, "automatic", Some(id));
                self.env.insert(variable.id.clone(), oid.clone());
                let init_val = if let Some(init_expr) = initializer {
                    match self.eval_expr(init_expr) {
                        Ok(v) => Some(v),
                        Err(sig) => {
                            if matches!(sig, Signal::Exception(_)) {
                                self.release_storage(&oid, Some(id));
                            }
                            self.env.remove(&variable.id);
                            return Err(sig);
                        }
                    }
                } else {
                    None
                };
                self.begin_lifetime(&oid, init_val, initializer.is_some(), Some(id));
                if let Some(scope) = self.scopes.last_mut() {
                    scope.push((variable.id.clone(), oid));
                }
                Ok(())
            }
            IrStmt::Evaluate {
                id,
                source,
                expression,
                ..
            } => {
                self.tick(id, source)?;
                let _ = self.eval_expr(expression)?;
                Ok(())
            }
            IrStmt::If {
                id,
                source,
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.tick(id, source)?;
                let c = self.eval_expr(condition)?;
                if self.truth(&c, id, source)? {
                    self.eval_stmt(then_branch)
                } else if let Some(el) = else_branch {
                    self.eval_stmt(el)
                } else {
                    Ok(())
                }
            }
            IrStmt::While {
                id,
                source,
                condition,
                body,
                ..
            } => {
                self.tick(id, source)?;
                loop {
                    let c = self.eval_expr(condition)?;
                    if !self.truth(&c, id, source)? {
                        break;
                    }
                    match self.eval_stmt(body) {
                        Ok(()) | Err(Signal::Continue) => {}
                        Err(Signal::Break) => break,
                        Err(other) => return Err(other),
                    }
                }
                Ok(())
            }
            IrStmt::Return {
                id,
                source,
                value,
                ..
            } => {
                self.tick(id, source)?;
                let val = if let Some(expr) = value {
                    Some(self.eval_expr(expr)?)
                } else {
                    None
                };
                Err(Signal::Return {
                    value: val,
                    node_id: id.clone(),
                })
            }
            IrStmt::Break { id, source, .. } => {
                self.tick(id, source)?;
                Err(Signal::Break)
            }
            IrStmt::Continue { id, source, .. } => {
                self.tick(id, source)?;
                Err(Signal::Continue)
            }
            IrStmt::Try {
                id,
                source,
                body,
                handlers,
                ..
            } => {
                self.tick(id, source)?;
                match self.eval_stmt(body) {
                    Ok(()) => Ok(()),
                    Err(Signal::Exception(exc)) => {
                        for h in handlers {
                            let matches_handler = match (&h.exception_type, &exc.exception_type) {
                                (None, _) => true, // catch (...)
                                (Some(ht), Some(et)) => ht.compatible_with(et),
                                _ => false,
                            };
                            if !matches_handler {
                                continue;
                            }
                            let caught_var = if let Some(ref var) = h.variable {
                                let oid = self.fresh(
                                    &var.ty,
                                    exc.value.clone(),
                                    true,
                                    "exception-parameter",
                                    Some(&h.id),
                                );
                                self.env.insert(var.id.clone(), oid.clone());
                                Some((var.id.clone(), oid))
                            } else {
                                None
                            };
                            self.emit("catch", Some(&h.id), None, None, None, exc.value.clone());
                            let res = self.eval_stmt(&h.body);
                            let cleanup = !matches!(res, Err(Signal::Abrupt(_)));
                            if let (Some((vid, oid)), true) = (caught_var, cleanup) {
                                self.end_lifetime(&oid, Some(&h.id));
                                self.release_storage(&oid, Some(&h.id));
                                self.env.remove(&vid);
                            }
                            return res;
                        }
                        Err(Signal::Exception(exc))
                    }
                    Err(other) => Err(other),
                }
            }
            IrStmt::Nop { id, source, .. } => {
                self.tick(id, source)?;
                Ok(())
            }
        }
    }

    fn invoke_function(
        &mut self,
        target_id: &str,
        arguments: Vec<MachineValue>,
        call_site: Option<(&str, &IrSourceSpan)>,
    ) -> Result<MachineValue, Signal> {
        let Some(&func) = self.functions.get(target_id) else {
            return Err(Signal::Abrupt(Box::new(ExecutionOutcome {
                kind: ExecOutcomeKind::Incomplete,
                value: None,
                reason: Some("callee has no complete extracted dependency closure".to_string()),
                exception_type: None,
                node_id: call_site.map(|(id, _)| id.to_string()),
                source: call_site.map(|(_, s)| s.clone()),
            })));
        };
        if func.closure_status != ExtractionStatus::Extracted
            || func.extraction_status != ExtractionStatus::Extracted
        {
            return Err(Signal::Abrupt(Box::new(ExecutionOutcome {
                kind: ExecOutcomeKind::Incomplete,
                value: None,
                reason: Some("callee has no complete extracted dependency closure".to_string()),
                exception_type: None,
                node_id: call_site.map(|(id, _)| id.to_string()),
                source: call_site.map(|(_, s)| s.clone()),
            })));
        }
        if self.call_depth >= MAX_CALL_DEPTH {
            return Err(Signal::Abrupt(Box::new(ExecutionOutcome {
                kind: ExecOutcomeKind::Unproved,
                value: None,
                reason: Some("reference executor stack bound exhausted".to_string()),
                exception_type: None,
                node_id: call_site.map(|(id, _)| id.to_string()),
                source: call_site.map(|(_, s)| s.clone()),
            })));
        }
        let body = func.body.as_ref().ok_or_else(|| {
            Signal::Abrupt(Box::new(ExecutionOutcome {
                kind: ExecOutcomeKind::Incomplete,
                value: None,
                reason: Some("callee body missing".to_string()),
                exception_type: None,
                node_id: call_site.map(|(id, _)| id.to_string()),
                source: call_site.map(|(_, s)| s.clone()),
            }))
        })?;

        self.call_depth += 1;
        let prev_env = std::mem::take(&mut self.env);
        let prev_scopes = std::mem::replace(&mut self.scopes, vec![Vec::new()]);
        self.emit(
            "call",
            call_site.map(|(id, _)| id),
            None,
            None,
            Some(target_id),
            None,
        );

        for (param, val) in func.parameters.iter().zip(arguments) {
            let oid = self.fresh(
                &param.ty,
                Some(val),
                true,
                "parameter",
                call_site.map(|(id, _)| id),
            );
            self.env.insert(param.id.clone(), oid.clone());
            self.scopes[0].push((param.id.clone(), oid));
        }

        let exec_res = match self.eval_stmt(body) {
            Ok(()) => {
                if func.result_type != IrType::Void {
                    let (nid, src) = match body {
                        IrStmt::Scope { id, source, .. } => (id.as_str(), source.clone()),
                        _ => (
                            func.id.as_str(),
                            IrSourceSpan::point("<unknown>", 1, 1, 0),
                        ),
                    };
                    Err(Self::undefined(
                        nid,
                        &src,
                        "non-void function reached end without returning",
                    ))
                } else {
                    Ok(MachineValue::Void)
                }
            }
            Err(Signal::Return {
                value, node_id, ..
            }) => {
                let ret_val = value.unwrap_or(MachineValue::Void);
                self.emit("return", Some(&node_id), None, None, None, Some(ret_val.clone()));
                Ok(ret_val)
            }
            Err(Signal::Exception(exc)) => {
                if func.noexcept {
                    let ExceptionPayload {
                        exception_type,
                        external_cpp,
                        node_id,
                        source,
                        ..
                    } = *exc;
                    Err(Signal::Abrupt(Box::new(ExecutionOutcome {
                        kind: ExecOutcomeKind::Terminate,
                        value: None,
                        reason: Some("exception escaped noexcept function".to_string()),
                        exception_type: external_cpp
                            .or_else(|| exception_type.map(|t| format!("{t:?}"))),
                        node_id: Some(node_id),
                        source: Some(source),
                    })))
                } else {
                    Err(Signal::Exception(exc))
                }
            }
            Err(other) => Err(other),
        };

        let do_cleanup = !matches!(exec_res, Err(Signal::Abrupt(_)));
        if do_cleanup {
            if let Some(params) = self.scopes.first() {
                let to_clean: Vec<String> = params.iter().map(|(_, oid)| oid.clone()).rev().collect();
                for oid in to_clean {
                    self.end_lifetime(&oid, call_site.map(|(id, _)| id));
                    self.release_storage(&oid, call_site.map(|(id, _)| id));
                }
            }
        }
        self.env = prev_env;
        self.scopes = prev_scopes;
        self.call_depth -= 1;
        exec_res
    }
}

/// Execute one concrete bounded trace of `function_id` within `functions`.
///
/// Validates all IR functions, checks entry argument domains fail-closed, runs
/// the scalar `Machine`, and returns a `ReferenceTrace` with `proof_status == Unproved`.
pub fn execute_ir_function(
    functions: &[IrFunction],
    function_id: &str,
    arguments: Vec<MachineValue>,
    dialect: &str,
    step_limit: usize,
    allocation_failure_at: Option<usize>,
) -> Result<ReferenceTrace, CppFrontendError> {
    if step_limit == 0 || allocation_failure_at == Some(0) {
        return Err(CppFrontendError::Ir(
            "invalid execution step_limit or allocation_failure_at index".to_string(),
        ));
    }
    for f in functions {
        validate_ir_function(f)?;
    }
    let func = functions
        .iter()
        .find(|f| f.id == function_id)
        .ok_or_else(|| {
            CppFrontendError::Ir(format!("unknown canonical function identity `{function_id}`"))
        })?;

    if func.extraction_status == ExtractionStatus::Extracted {
        if arguments.len() != func.parameters.len() {
            return Err(CppFrontendError::Ir(format!(
                "incorrect argument count: expected {}, got {}",
                func.parameters.len(),
                arguments.len()
            )));
        }
        for (param, val) in func.parameters.iter().zip(&arguments) {
            match (&param.ty, val) {
                (IrType::Integer { .. }, MachineValue::Int { value }) => {
                    let norm = Machine::normalize_integral(*value, &param.ty, true)
                        .map_err(|e| CppFrontendError::Ir(format!("entry argument: {e}")))?;
                    if norm != *val {
                        return Err(CppFrontendError::Ir(
                            "entry argument outside its machine domain".to_string(),
                        ));
                    }
                }
                (IrType::Bool { .. }, MachineValue::Bool { .. }) => {}
                (IrType::Pointer { .. }, MachineValue::Null)
                | (IrType::Null, MachineValue::Null) => {}
                (IrType::Pointer { .. }, _) => {
                    return Err(CppFrontendError::Ir(
                        "entry pointers require an explicit external-memory model (only null supported)".to_string(),
                    ));
                }
                _ => {
                    return Err(CppFrontendError::Ir(format!(
                        "entry argument {val:?} outside parameter domain {:?}",
                        param.ty
                    )));
                }
            }
        }
    }

    let mut machine = Machine::new(functions, step_limit, allocation_failure_at, dialect);
    let outcome = match machine.invoke_function(function_id, arguments, None) {
        Ok(val) => ExecutionOutcome {
            kind: ExecOutcomeKind::Normal,
            value: Some(val),
            reason: None,
            exception_type: None,
            node_id: None,
            source: None,
        },
        Err(Signal::Abrupt(out)) => *out,
        Err(Signal::Exception(exc)) => {
            let ExceptionPayload {
                value,
                exception_type,
                external_cpp,
                node_id,
                source,
            } = *exc;
            ExecutionOutcome {
                kind: ExecOutcomeKind::Exception,
                value,
                reason: Some("uncaught exception".to_string()),
                exception_type: external_cpp.or_else(|| exception_type.map(|t| format!("{t:?}"))),
                node_id: Some(node_id),
                source: Some(source),
            }
        }
        Err(Signal::Return { .. } | Signal::Break | Signal::Continue) => ExecutionOutcome {
            kind: ExecOutcomeKind::Undefined,
            value: None,
            reason: Some("unexpected control transfer escaped function".to_string()),
            exception_type: None,
            node_id: None,
            source: None,
        },
    };

    Ok(ReferenceTrace {
        kind: "reference-trace".to_string(),
        proof_status: ProofStatus::Unproved,
        dialect: dialect.to_string(),
        function: function_id.to_string(),
        ir_fingerprint: func.ir_fingerprint.clone(),
        outcome,
        trace: machine.trace,
        heap: machine.heap,
    })
}
