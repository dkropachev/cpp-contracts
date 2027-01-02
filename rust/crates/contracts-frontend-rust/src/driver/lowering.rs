//! A deliberately small, total translation for pure, scalar MIR bodies.
//! Unsupported cases retain their entire compiler record in the report.

use super::receipt::{observation_file, ContractMetadata, RawRustFunction, Translation};
use crate::{
    ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, RustFrontendError as Error,
    SharedContract, SharedExpr, SharedLanguage, SharedParameter, SharedType,
    SharedVerificationUnit, SHARED_IR_SCHEMA_VERSION, SHARED_IR_SEMANTICS,
};
use contracts_schema::AnnotationStatus;
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, Error>;

fn malformed(label: &str) -> Error {
    Error::Driver(format!("invalid typed MIR {label}"))
}

fn fields(node: &Value, required: &str) -> Result<()> {
    let mut keys = required.split_ascii_whitespace();
    if node
        .as_object()
        .is_none_or(|map| map.len() != keys.clone().count() || !keys.all(|k| map.contains_key(k)))
    {
        return Err(malformed(required));
    }
    Ok(())
}

/// None means a real driver type that shared scalar IR cannot model.
pub(super) fn ty(raw: &Value, width: u16) -> Result<Option<SharedType>> {
    let kind = raw["kind"].as_str().ok_or_else(|| malformed("type"))?;
    match kind {
        "bool" => fields(raw, "kind signed bits")?,
        "integer" => {
            fields(raw, "kind signed bits source_type")?;
            let prefix = if raw["signed"] == true { "i" } else { "u" };
            let bits = raw["bits"].as_u64().ok_or_else(|| malformed("bits"))?;
            if raw["source_type"] != format!("{prefix}{bits}")
                && !(bits == u64::from(width) && raw["source_type"] == format!("{prefix}size"))
            {
                return Err(malformed("integer source type"));
            }
        }
        "unit" | "reference" | "pointer" | "record" | "opaque" => {
            fields(raw, "kind source_type")?;
            if raw["source_type"]
                .as_str()
                .is_none_or(|s| s.trim().is_empty())
                || (kind == "unit" && raw["source_type"] != "()")
            {
                return Err(malformed("source type"));
            }
            return Ok(None);
        }
        _ => return Err(malformed("type kind")),
    }
    let ty = SharedType::deserialize(raw)?;
    ty.validate(false, "rustc type")?;
    Ok(Some(ty))
}

fn literal_fits(value: &Value, ty: &SharedType) -> bool {
    match ty {
        SharedType::Bool { .. } => value.is_boolean(),
        SharedType::Integer {
            bits, signed: true, ..
        } => value
            .as_number()
            .and_then(|n| n.as_i128())
            .is_some_and(|n| {
                *bits == 128 || {
                    let limit = 1i128 << (bits - 1);
                    (-limit..limit).contains(&n)
                }
            }),
        SharedType::Integer {
            bits,
            signed: false,
            ..
        } => value
            .as_number()
            .and_then(|n| n.as_u128())
            .is_some_and(|n| *bits == 128 || n < (1u128 << bits)),
        _ => false,
    }
}

fn integer(t: &SharedType) -> bool {
    matches!(t, SharedType::Integer { .. })
}

fn contract(
    annotation: Option<&ContractMetadata>,
    params: &[SharedParameter],
    result: &SharedType,
    width: u16,
) -> Option<SharedContract> {
    let mut contract = SharedContract::pending_unproved();
    if let Some(meta) = annotation {
        if meta.macro_version != "0.1.0"
            || meta.ordering.is_some()
            || meta.exits.is_some()
            || !meta.modifies.is_empty()
            || !meta
                .requires
                .iter()
                .all(|c| super::clauses::predicate(c, params, None, width))
            || !meta
                .ensures
                .iter()
                .all(|c| super::clauses::predicate(c, params, Some(result), width))
        {
            return None;
        }
        contract.annotation_status = AnnotationStatus::Ready;
        contract.requires.clone_from(&meta.requires);
        contract.ensures.clone_from(&meta.ensures);
    }
    Some(contract)
}

fn substitute_shared_params(
    expr: &SharedExpr,
    subs: &BTreeMap<String, SharedExpr>,
) -> SharedExpr {
    match expr {
        SharedExpr::Literal { .. } => expr.clone(),
        SharedExpr::Parameter { name, .. } => subs
            .get(name)
            .cloned()
            .unwrap_or_else(|| expr.clone()),
        SharedExpr::Unary {
            operator,
            operand,
            ty,
        } => SharedExpr::Unary {
            operator: operator.clone(),
            operand: Box::new(substitute_shared_params(operand, subs)),
            ty: ty.clone(),
        },
        SharedExpr::Binary {
            operator,
            left,
            right,
            ty,
            domain,
            requires,
            outcomes,
        } => SharedExpr::Binary {
            operator: operator.clone(),
            left: Box::new(substitute_shared_params(left, subs)),
            right: Box::new(substitute_shared_params(right, subs)),
            ty: ty.clone(),
            domain: domain.clone(),
            requires: requires.clone(),
            outcomes: outcomes.clone(),
        },
        SharedExpr::Convert { rule, operand, ty } => SharedExpr::Convert {
            rule: rule.clone(),
            operand: Box::new(substitute_shared_params(operand, subs)),
            ty: ty.clone(),
        },
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ty,
        } => SharedExpr::Conditional {
            condition: Box::new(substitute_shared_params(condition, subs)),
            then_expr: Box::new(substitute_shared_params(then_expr, subs)),
            else_expr: Box::new(substitute_shared_params(else_expr, subs)),
            ty: ty.clone(),
        },
        SharedExpr::Fits {
            value,
            target_type,
            ty,
        } => SharedExpr::Fits {
            value: Box::new(substitute_shared_params(value, subs)),
            target_type: target_type.clone(),
            ty: ty.clone(),
        },
        SharedExpr::BinaryFits {
            operator,
            left,
            right,
            machine_type,
            ty,
        } => SharedExpr::BinaryFits {
            operator: operator.clone(),
            left: Box::new(substitute_shared_params(left, subs)),
            right: Box::new(substitute_shared_params(right, subs)),
            machine_type: machine_type.clone(),
            ty: ty.clone(),
        },
        SharedExpr::Guard {
            condition,
            body,
            ty,
        } => SharedExpr::Guard {
            condition: Box::new(substitute_shared_params(condition, subs)),
            body: Box::new(substitute_shared_params(body, subs)),
            ty: ty.clone(),
        },
        SharedExpr::Call {
            target_id,
            args,
            ty,
            may_throw,
        } => SharedExpr::Call {
            target_id: target_id.clone(),
            args: args
                .iter()
                .map(|a| substitute_shared_params(a, subs))
                .collect(),
            ty: ty.clone(),
            may_throw: *may_throw,
        },
        SharedExpr::FieldProject {
            receiver,
            field,
            opaque_siblings,
            ty,
        } => SharedExpr::FieldProject {
            receiver: Box::new(substitute_shared_params(receiver, subs)),
            field: field.clone(),
            opaque_siblings: opaque_siblings.clone(),
            ty: ty.clone(),
        },
        SharedExpr::StructUpdate {
            base,
            field,
            value,
            preserved_opaque_fields,
            ty,
        } => SharedExpr::StructUpdate {
            base: Box::new(substitute_shared_params(base, subs)),
            field: field.clone(),
            value: Box::new(substitute_shared_params(value, subs)),
            preserved_opaque_fields: preserved_opaque_fields.clone(),
            ty: ty.clone(),
        },
        SharedExpr::CursorSplit { buffer, offset, ty } => SharedExpr::CursorSplit {
            buffer: Box::new(substitute_shared_params(buffer, subs)),
            offset: Box::new(substitute_shared_params(offset, subs)),
            ty: ty.clone(),
        },
        SharedExpr::CollectionOp {
            op_name,
            receiver,
            args,
            ty,
        } => SharedExpr::CollectionOp {
            op_name: op_name.clone(),
            receiver: Box::new(substitute_shared_params(receiver, subs)),
            args: args
                .iter()
                .map(|a| substitute_shared_params(a, subs))
                .collect(),
            ty: ty.clone(),
        },
        SharedExpr::AsyncTransition {
            from_state,
            to_state,
            guard,
            ty,
        } => SharedExpr::AsyncTransition {
            from_state: from_state.clone(),
            to_state: to_state.clone(),
            guard: guard
                .as_ref()
                .map(|g| Box::new(substitute_shared_params(g, subs))),
            ty: ty.clone(),
        },
        SharedExpr::Result { ty } => SharedExpr::Result { ty: ty.clone() },
        SharedExpr::Old { expr, ty } => SharedExpr::Old {
            expr: Box::new(substitute_shared_params(expr, subs)),
            ty: ty.clone(),
        },
        SharedExpr::Deref { pointer, ty } => SharedExpr::Deref {
            pointer: Box::new(substitute_shared_params(pointer, subs)),
            ty: ty.clone(),
        },
        SharedExpr::Index { base, index, ty } => SharedExpr::Index {
            base: Box::new(substitute_shared_params(base, subs)),
            index: Box::new(substitute_shared_params(index, subs)),
            ty: ty.clone(),
        },
        SharedExpr::SliceLen { expr, ty } => SharedExpr::SliceLen {
            expr: Box::new(substitute_shared_params(expr, subs)),
            ty: ty.clone(),
        },
        SharedExpr::SizeOf { target_type, ty } => SharedExpr::SizeOf {
            target_type: target_type.clone(),
            ty: ty.clone(),
        },
        SharedExpr::Implies {
            antecedent,
            consequent,
            ty,
        } => SharedExpr::Implies {
            antecedent: Box::new(substitute_shared_params(antecedent, subs)),
            consequent: Box::new(substitute_shared_params(consequent, subs)),
            ty: ty.clone(),
        },
        SharedExpr::Forall {
            var,
            var_type,
            lower,
            upper,
            inclusive,
            body,
            ty,
        } => {
            let mut inner_subs = subs.clone();
            inner_subs.remove(var);
            SharedExpr::Forall {
                var: var.clone(),
                var_type: var_type.clone(),
                lower: Box::new(substitute_shared_params(lower, subs)),
                upper: Box::new(substitute_shared_params(upper, subs)),
                inclusive: *inclusive,
                body: Box::new(substitute_shared_params(body, &inner_subs)),
                ty: ty.clone(),
            }
        }
        SharedExpr::Exists {
            var,
            var_type,
            lower,
            upper,
            inclusive,
            body,
            ty,
        } => {
            let mut inner_subs = subs.clone();
            inner_subs.remove(var);
            SharedExpr::Exists {
                var: var.clone(),
                var_type: var_type.clone(),
                lower: Box::new(substitute_shared_params(lower, subs)),
                upper: Box::new(substitute_shared_params(upper, subs)),
                inclusive: *inclusive,
                body: Box::new(substitute_shared_params(body, &inner_subs)),
                ty: ty.clone(),
            }
        }
    }
}

fn shared_expr_has_guard(expr: &SharedExpr) -> bool {
    match expr {
        SharedExpr::Guard { .. } => true,
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => {
            shared_expr_has_guard(condition)
                || shared_expr_has_guard(then_expr)
                || shared_expr_has_guard(else_expr)
        }
        _ => false,
    }
}

fn shared_expr_type(expr: &SharedExpr) -> &SharedType {
    expr.ty()
}

struct Body<'a> {
    width: u16,
    parameters: BTreeMap<&'a str, &'a SharedParameter>,
    pure_callees: &'a BTreeMap<&'a str, &'a SharedVerificationUnit>,
    slots: BTreeMap<String, SharedExpr>,
    has_invokes: bool,
    next: usize,
    budget: usize,
}

impl Body<'_> {
    fn node(&mut self, n: &Value, expected: &SharedType) -> Result<()> {
        if self.budget == 0 {
            return Err(malformed("node budget exceeded"));
        }
        self.budget -= 1;
        if ty(&n["type"], self.width)?.as_ref() != Some(expected) {
            return Err(malformed("node result type"));
        }
        if self.has_invokes {
            let id_num = n["id"]
                .as_str()
                .and_then(|s| s.strip_prefix('m'))
                .and_then(|s| s.parse::<usize>().ok())
                .ok_or_else(|| malformed("node identity"))?;
            if id_num < self.next {
                return Err(malformed("non-monotonic node identity"));
            }
            self.next = id_num + 1;
        } else {
            if n["id"] != format!("m{}", self.next) {
                return Err(malformed("node identity"));
            }
            self.next += 1;
        }
        observation_file(&n["source"])?;
        Ok(())
    }

    fn bind_inlined_call(
        &mut self,
        inlined: SharedExpr,
        slot: &str,
        then_node: &Value,
        result: &SharedType,
    ) -> Result<SharedExpr> {
        if !shared_expr_has_guard(&inlined) {
            let prev = self.slots.insert(slot.to_string(), inlined);
            let out = self.stmt(then_node, result);
            match prev {
                Some(old) => {
                    self.slots.insert(slot.to_string(), old);
                }
                None => {
                    self.slots.remove(slot);
                }
            }
            return out;
        }
        match inlined {
            SharedExpr::Guard {
                condition, body, ..
            } => {
                let bound = self.bind_inlined_call(*body, slot, then_node, result)?;
                Ok(SharedExpr::Guard {
                    condition,
                    body: Box::new(bound),
                    ty: result.clone(),
                })
            }
            SharedExpr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                let saved_next = self.next;
                let t = self.bind_inlined_call(*then_expr, slot, then_node, result)?;
                self.next = saved_next;
                let e = self.bind_inlined_call(*else_expr, slot, then_node, result)?;
                Ok(SharedExpr::Conditional {
                    condition,
                    then_expr: Box::new(t),
                    else_expr: Box::new(e),
                    ty: result.clone(),
                })
            }
            other => {
                let prev = self.slots.insert(slot.to_string(), other);
                let out = self.stmt(then_node, result);
                match prev {
                    Some(old) => {
                        self.slots.insert(slot.to_string(), old);
                    }
                    None => {
                        self.slots.remove(slot);
                    }
                }
                out
            }
        }
    }

    fn stmt(&mut self, n: &Value, result: &SharedType) -> Result<SharedExpr> {
        if n["op"].as_str() == Some("invoke") {
            fields(n, "op callee slot arguments source type then")?;
            observation_file(&n["source"])?;
            let callee_hash = n["callee"]
                .as_str()
                .ok_or_else(|| malformed("invoke callee"))?;
            let slot = n["slot"]
                .as_str()
                .ok_or_else(|| malformed("invoke slot"))?;
            let invoke_ty =
                ty(&n["type"], self.width)?.ok_or_else(|| malformed("invoke return type"))?;
            let callee = self
                .pure_callees
                .get(callee_hash)
                .ok_or_else(|| malformed("unresolved pure local callee"))?;
            if callee.return_type != invoke_ty {
                return Err(malformed("invoke return type mismatch"));
            }
            let raw_args = n["arguments"]
                .as_array()
                .ok_or_else(|| malformed("invoke arguments"))?;
            if raw_args.len() != callee.parameters.len() {
                return Err(malformed("invoke argument count mismatch"));
            }
            let mut subs = BTreeMap::new();
            for (arg_val, param) in raw_args.iter().zip(&callee.parameters) {
                let lowered = self.expr(arg_val, &param.ty)?;
                subs.insert(param.name.clone(), lowered);
            }
            let callee_body = callee
                .body
                .as_ref()
                .ok_or_else(|| malformed("pure callee missing body"))?;
            let inlined = substitute_shared_params(callee_body, &subs);
            return self.bind_inlined_call(inlined, slot, &n["then"], result);
        }
        self.node(n, result)?;
        match n["op"].as_str() {
            Some("scope") => {
                fields(n, "op id source type cleanup statements")?;
                let statements = n["statements"]
                    .as_array()
                    .ok_or_else(|| malformed("scope"))?;
                if statements.len() != 1
                    || n["cleanup"]
                        != json!({"order":"reverse-completed-declarations","transition":"end-scalar-lifetime"})
                {
                    return Err(malformed("scope"));
                }
                self.stmt(&statements[0], result)
            }
            Some("return") => {
                fields(n, "op id source type value")?;
                self.expr(&n["value"], result)
            }
            Some("if") => {
                fields(n, "op id source type condition then else")?;
                let condition = Box::new(self.expr(&n["condition"], &SharedType::bool_type())?);
                // The driver numbers the JSON tree in lexicographic field order.
                let else_expr = Box::new(self.stmt(&n["else"], result)?);
                let then_expr = Box::new(self.stmt(&n["then"], result)?);
                Ok(SharedExpr::Conditional {
                    condition,
                    then_expr,
                    else_expr,
                    ty: result.clone(),
                })
            }
            Some("assert") => {
                fields(n, "op id source type condition failure then")?;
                if n["failure"] != "panic" {
                    return Err(malformed("assert failure kind"));
                }
                // Lexicographic field order: "condition" precedes "then".
                let condition = Box::new(self.expr(&n["condition"], &SharedType::bool_type())?);
                let body = Box::new(self.stmt(&n["then"], result)?);
                Ok(SharedExpr::Guard {
                    condition,
                    body,
                    ty: result.clone(),
                })
            }
            _ => Err(malformed("statement")),
        }
    }

    fn expr(&mut self, n: &Value, expected: &SharedType) -> Result<SharedExpr> {
        if n["op"].as_str() == Some("call-result") {
            fields(n, "op slot type")?;
            let slot = n["slot"]
                .as_str()
                .ok_or_else(|| malformed("call-result slot"))?;
            if ty(&n["type"], self.width)?.as_ref() != Some(expected) {
                return Err(malformed("call-result type"));
            }
            let bound = self
                .slots
                .get(slot)
                .ok_or_else(|| malformed("unbound call-result slot"))?;
            if shared_expr_type(bound) != expected {
                return Err(malformed("call-result bound type mismatch"));
            }
            return Ok(bound.clone());
        }
        self.node(n, expected)?;
        let output = expected.clone();
        let op = n["op"].as_str().ok_or_else(|| malformed("expression"))?;
        match op {
            "literal" => {
                fields(n, "op id source type value")?;
                if !literal_fits(&n["value"], expected) {
                    return Err(malformed("literal"));
                }
                Ok(SharedExpr::Literal {
                    value: n["value"].clone(),
                    ty: output,
                })
            }
            "parameter" => {
                fields(n, "op id source type parameter requires")?;
                let p = n["parameter"]
                    .as_str()
                    .and_then(|s| self.parameters.get(s))
                    .ok_or_else(|| malformed("parameter binding"))?;
                if &p.ty != expected || n["requires"] != json!(["object-alive", "initialized"]) {
                    return Err(malformed("parameter type or requirements"));
                }
                Ok(SharedExpr::Parameter {
                    name: p.name.clone(),
                    ty: output,
                })
            }
            "convert" => {
                fields(n, "op id source type value rule outcomes requires")?;
                let source = ty(&n["value"]["type"], self.width)?
                    .ok_or_else(|| malformed("conversion source"))?;
                if !integer(expected)
                    || !integer(&source)
                    || n["rule"] != "congruent-modulo-destination-width"
                    || n["outcomes"] != json!(["normal"])
                    || n["requires"] != json!([])
                {
                    return Err(malformed("conversion"));
                }
                Ok(SharedExpr::Convert {
                    rule: "congruent-modulo-destination-width".into(),
                    operand: Box::new(self.expr(&n["value"], &source)?),
                    ty: output,
                })
            }
            "unary" => {
                fields(
                    n,
                    "op id source type operator operand domain outcomes requires",
                )?;
                let op_str = n["operator"]
                    .as_str()
                    .ok_or_else(|| malformed("unary operator"))?;
                if n["outcomes"] != json!(["normal"]) || n["requires"] != json!([]) {
                    return Err(malformed("unary outcomes/requires"));
                }
                match op_str {
                    "!" => {
                        if expected != &SharedType::bool_type()
                            || n["domain"]
                                != json!({"arithmetic":"non-arithmetic","type":output,"overflow":"not-applicable"})
                        {
                            return Err(malformed("boolean negation"));
                        }
                    }
                    "-" => {
                        if !matches!(expected, SharedType::Integer { signed: true, .. })
                            || n["domain"]
                                != json!({"arithmetic":"machine","type":output,"overflow":"modulo-2^bits"})
                        {
                            return Err(malformed("signed integer negation"));
                        }
                    }
                    _ => return Err(malformed("unary operator")),
                }
                Ok(SharedExpr::Unary {
                    operator: op_str.into(),
                    operand: Box::new(self.expr(&n["operand"], expected)?),
                    ty: output,
                })
            }
            "fits" => {
                fields(n, "op id source type machine operator left right")?;
                if expected != &SharedType::bool_type() {
                    return Err(malformed("fits result type"));
                }
                let machine_type = ty(&n["machine"], self.width)?
                    .ok_or_else(|| malformed("fits machine type"))?;
                if !integer(&machine_type) {
                    return Err(malformed("fits machine integer type"));
                }
                let op_str = n["operator"]
                    .as_str()
                    .ok_or_else(|| malformed("fits operator"))?;
                if !matches!(op_str, "+" | "-" | "*") {
                    return Err(malformed("fits arithmetic operator"));
                }
                // Lexicographic field order: "left" precedes "right".
                let left = Box::new(self.expr(&n["left"], &machine_type)?);
                let right = Box::new(self.expr(&n["right"], &machine_type)?);
                Ok(SharedExpr::BinaryFits {
                    operator: op_str.into(),
                    left,
                    right,
                    machine_type,
                    ty: output,
                })
            }
            "conditional" => {
                fields(n, "op id source type condition then else")?;
                // Lexicographic field order in BTreeMap numbering: condition < else < then.
                let condition = Box::new(self.expr(&n["condition"], &SharedType::bool_type())?);
                let else_expr = Box::new(self.expr(&n["else"], expected)?);
                let then_expr = Box::new(self.expr(&n["then"], expected)?);
                Ok(SharedExpr::Conditional {
                    condition,
                    then_expr,
                    else_expr,
                    ty: output,
                })
            }
            "binary" => self.binary(n, output),
            _ => Err(malformed("expression operator")),
        }
    }

    fn binary(&mut self, n: &Value, output: SharedType) -> Result<SharedExpr> {
        fields(
            n,
            "op id source type operator left right domain outcomes requires",
        )?;
        let domain = ExprDomain::deserialize(&n["domain"])?;
        let operator = n["operator"]
            .as_str()
            .ok_or_else(|| malformed("binary operator"))?;
        let arg =
            |key: &str| ty(&n[key]["type"], self.width)?.ok_or_else(|| malformed("binary operand"));
        let left = arg("left")?;
        let right = arg("right")?;
        let same = left == right;
        let int = integer(&left) && left == output;
        let boolean = output == SharedType::bool_type();
        let (arithmetic, overflow, expected_requires) = match operator {
            "+" | "-" | "*" if int && same => (
                ArithmeticDomain::Machine,
                OverflowMode::Modulo2Bits,
                json!([]),
            ),
            "/" | "%" if int && same => (
                ArithmeticDomain::Machine,
                OverflowMode::NotApplicable,
                json!(["nonzero-divisor"]),
            ),
            "&" | "|" | "^" if int && same => (
                ArithmeticDomain::Machine,
                OverflowMode::NotApplicable,
                json!([]),
            ),
            "<<" | ">>" if int && integer(&right) => (
                ArithmeticDomain::Machine,
                OverflowMode::MaskedShift,
                json!([]),
            ),
            "==" | "!=" | "<" | ">" | "<=" | ">=" if boolean && same => (
                ArithmeticDomain::NonArithmetic,
                OverflowMode::NotApplicable,
                json!([]),
            ),
            "&&" if boolean && same && left == output => (
                ArithmeticDomain::NonArithmetic,
                OverflowMode::NotApplicable,
                json!([]),
            ),
            _ => return Err(malformed("binary operation")),
        };
        if domain.arithmetic != arithmetic
            || domain.overflow != overflow
            || domain.ty != output
            || n["outcomes"] != json!(["normal"])
            || n["requires"] != expected_requires
        {
            return Err(malformed("binary semantics"));
        }
        let reqs: Vec<String> = expected_requires
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|v| v.as_str().map(ToString::to_string))
            .collect();
        Ok(SharedExpr::Binary {
            operator: operator.into(),
            left: Box::new(self.expr(&n["left"], &left)?),
            right: Box::new(self.expr(&n["right"], &right)?),
            ty: output,
            domain,
            requires: reqs,
            outcomes: vec![OutcomeKind::Normal],
        })
    }
}

fn unsupported(message: &str) -> Translation {
    Translation::Unsupported {
        reason: message.into(),
    }
}

fn has_invoke_node(n: &Value) -> bool {
    match n {
        Value::Array(a) => a.iter().any(has_invoke_node),
        Value::Object(m) => {
            matches!(n["op"].as_str(), Some("invoke" | "call-result"))
                || m.values().any(has_invoke_node)
        }
        _ => false,
    }
}

fn body_uses_param(n: &Value, param_id: &str) -> bool {
    match n {
        Value::Array(a) => a.iter().any(|v| body_uses_param(v, param_id)),
        Value::Object(m) => {
            (n["op"].as_str() == Some("parameter") && n["parameter"].as_str() == Some(param_id))
                || m.values().any(|v| body_uses_param(v, param_id))
        }
        _ => false,
    }
}

fn projections_are_readonly(projections: &[Value]) -> bool {
    projections
        .iter()
        .all(|p| p.get("exclusive").and_then(Value::as_bool) == Some(false))
}

pub(super) fn needs_separate_verification() -> Translation {
    unsupported("control flow, dependencies or state need separate verification")
}

/// Only unresolved dependencies can benefit from another pass. Return None
/// for these so their diagnostic is built once if lowering never succeeds.
#[allow(clippy::too_many_arguments)]
pub(super) fn translate(
    f: &RawRustFunction,
    id: &str,
    source_sha256: Option<&str>,
    annotation: Option<&ContractMetadata>,
    profile: &str,
    receipt: &str,
    width: u16,
    pure_callees: &BTreeMap<&str, &SharedVerificationUnit>,
) -> Result<Option<Translation>> {
    if let Some(reason) = &f.unsupported_reason {
        return Ok(Some(unsupported(reason)));
    }
    let Some(source_sha256) = source_sha256 else {
        return Ok(Some(unsupported("missing compiler source text")));
    };
    for dependency in &f.dependencies {
        if dependency.kind != "internal" {
            return Ok(Some(needs_separate_verification()));
        }
        if !pure_callees.contains_key(dependency.def_hash.as_str()) {
            return Ok(None);
        }
    }
    let has_tagged_result = f
        .result_variants
        .as_array()
        .is_some_and(|arr| arr.iter().any(|v| v.get("payload_type").is_some_and(|p| !p.is_null())));
    let pure_scalar_shape = f.mutable_parameters.is_empty()
        && !has_tagged_result
        && projections_are_readonly(&f.projections)
        && f.cleanups.is_empty()
        && f.atomic_event.is_null()
        && f.cursor_split.is_null()
        && f.synchronization.is_null()
        && f.guarded_take.is_null()
        && f.reader_paths.is_null()
        && f.coroutines.is_empty()
        && f.induction.is_null()
        && f.unrolled_backedges == 0
        && !f.body.is_null();
    if !pure_scalar_shape {
        return Ok(Some(needs_separate_verification()));
    }
    let Some(return_type) = ty(&f.result_type, width)? else {
        return Ok(Some(unsupported("non-scalar result")));
    };
    let mut parameters = Vec::new();
    let mut param_ids: Vec<&str> = Vec::new();
    for p in &f.parameters {
        let Some(ty) = ty(&p.ty, width)? else {
            if !body_uses_param(&f.body, &p.id) {
                continue;
            }
            return Ok(Some(unsupported("non-scalar parameter")));
        };
        if p.name.is_empty()
            || matches!(p.name.as_str(), "_" | "result")
            || parameters
                .iter()
                .any(|other: &SharedParameter| other.name == p.name)
        {
            if !body_uses_param(&f.body, &p.id) {
                continue;
            }
            return Ok(Some(unsupported("missing or ambiguous parameter name")));
        }
        let source_type = p.ty["source_type"].as_str().unwrap_or("bool").into();
        param_ids.push(p.id.as_str());
        parameters.push(SharedParameter {
            name: p.name.clone(),
            ty,
            source_type,
        });
    }
    let has_invokes = has_invoke_node(&f.body);
    let mut body = Body {
        width,
        parameters: param_ids
            .into_iter()
            .zip(&parameters)
            .collect(),
        pure_callees,
        slots: BTreeMap::new(),
        has_invokes,
        next: 0,
        budget: 4096,
    };
    let expr = body.stmt(&f.body, &return_type)?;
    let Some(mut contract) = contract(annotation, &parameters, &return_type, width) else {
        return Ok(Some(unsupported("unresolved contract annotation")));
    };
    if annotation.is_some() {
        let push_variant_inv = |name: &str, variants: &[Value], requires: &mut Vec<String>| {
            if variants.is_empty() || !parameters.iter().any(|p| p.name == name) {
                return;
            }
            let tags: Vec<i128> = variants
                .iter()
                .filter_map(|v| {
                    v.get("tag").and_then(|t| {
                        t.as_i64()
                            .map(i128::from)
                            .or_else(|| t.as_u64().map(i128::from))
                    })
                })
                .collect();
            if tags.is_empty() {
                return;
            }
            let min_t = *tags.iter().min().unwrap();
            let max_t = *tags.iter().max().unwrap();
            let span_len = max_t.checked_sub(min_t).and_then(|d| d.checked_add(1));
            let contiguous = span_len == Some(tags.len() as i128)
                && tags
                    .iter()
                    .copied()
                    .collect::<std::collections::BTreeSet<_>>()
                    .len()
                    == tags.len();
            let inv = if contiguous {
                format!("({name} >= {min_t} && {name} <= {max_t})")
            } else {
                let disj: Vec<String> = tags.iter().map(|t| format!("{name} == {t}")).collect();
                format!("({})", disj.join(" || "))
            };
            if !requires.contains(&inv) {
                requires.push(inv);
            }
        };
        for proj in &f.projections {
            if let Some(bindings) = proj.get("bindings").and_then(Value::as_array) {
                for b in bindings {
                    if let Some(name) = b.get("name").and_then(Value::as_str) {
                        if b.get("nonzero").and_then(Value::as_bool) == Some(true)
                            && parameters.iter().any(|p| p.name == name)
                        {
                            let inv = format!("{name} != 0");
                            if !contract.requires.contains(&inv) {
                                contract.requires.push(inv);
                            }
                        }
                        if let Some(fv) = b.get("variants").and_then(Value::as_array) {
                            push_variant_inv(name, fv, &mut contract.requires);
                        }
                    }
                }
                if let Some(variants) = proj.get("variants").and_then(Value::as_array) {
                    if let Some(name) = bindings
                        .first()
                        .and_then(|b| b.get("name"))
                        .and_then(Value::as_str)
                    {
                        push_variant_inv(name, variants, &mut contract.requires);
                    }
                }
            }
        }
    }
    let unit = SharedVerificationUnit {
        schema_version: SHARED_IR_SCHEMA_VERSION,
        semantics: SHARED_IR_SEMANTICS.into(),
        language: SharedLanguage::Rust,
        id: id.into(),
        qualified_name: f.qualified_name.clone(),
        profile: profile.into(),
        source: f.source.clone(),
        source_sha256: source_sha256.into(),
        parameters,
        return_type,
        body: Some(expr),
        contract,
        lifetime_extensions: BTreeMap::from([
            ("rustc_receipt_sha256".into(), json!(receipt)),
            ("rustc_def_hash".into(), json!(f.def_hash)),
        ]),
        fingerprint: String::new(),
    }
    .seal()?;
    Ok(Some(Translation::Shared {
        unit: Box::new(unit),
    }))
}

/// Lower a fully instantiated, call-free scalar body against the source
/// definition's actual contract. Forwarding maps contain one-based caller
/// argument positions in the order of the callee's specialized MIR parameters.
pub fn specialized_unit(
    report: &super::RustExtractionReport,
    def: &super::RustDefinition,
    model: &Value,
    forwarded: Option<&[Value]>,
    identity: &str,
) -> Result<Option<SharedVerificationUnit>> {
    let raw = &report.extraction.functions[def.function_index];
    let (Some(source), Some(meta)) = (&def.source_sha256, &def.annotation) else {
        return Ok(None);
    };
    if raw.is_unsafe
        || raw.is_async
        || !raw.projections.is_empty()
        || !meta.requires.is_empty()
        || meta.ensures.is_empty()
        || meta.progress.is_some()
        || meta.decreases.is_some()
        || meta.unsafe_boundary.is_some()
        || !meta.excluded_derives.is_empty()
    {
        return Ok(None);
    }
    let width = report.extraction.pointer_width;
    let Some(return_type) = ty(&model["result_type"], width)? else {
        return Ok(None);
    };
    let args = model["parameters"]
        .as_array()
        .ok_or_else(|| malformed("specialized parameters"))?;
    if forwarded.is_some_and(|map| map.len() != args.len()) {
        return Err(malformed("specialization forwarding map"));
    }
    let mut parameters = Vec::<SharedParameter>::new();
    let mut ids = Vec::new();
    for (i, arg) in args.iter().enumerate() {
        let id = arg["id"]
            .as_str()
            .ok_or_else(|| malformed("specialized argument"))?;
        let pos = match forwarded {
            Some(map) => map[i].as_u64().and_then(|n| usize::try_from(n).ok()),
            None => id.strip_prefix("arg").and_then(|n| n.parse::<usize>().ok()),
        };
        let Some(p) = pos
            .and_then(|n| n.checked_sub(1))
            .and_then(|n| raw.parameters.get(n))
        else {
            return Err(malformed("specialized argument position"));
        };
        if p.name.is_empty()
            || matches!(p.name.as_str(), "_" | "result")
            || ids.contains(&id)
            || parameters.iter().any(|other| other.name == p.name)
        {
            return Ok(None);
        }
        let Some(ty) = ty(&arg["type"], width)? else {
            return Ok(None);
        };
        ids.push(id);
        parameters.push(SharedParameter {
            name: p.name.clone(),
            ty,
            source_type: arg["type"]["source_type"].as_str().unwrap_or("bool").into(),
        });
    }
    let Some(contract) = contract(Some(meta), &parameters, &return_type, width) else {
        return Ok(None);
    };
    let mut body = Body {
        width,
        parameters: ids.into_iter().zip(&parameters).collect(),
        pure_callees: &BTreeMap::new(),
        slots: BTreeMap::new(),
        has_invokes: false,
        next: 0,
        budget: 4096,
    };
    let expr = body.stmt(&model["body"], &return_type)?;
    Ok(Some(
        SharedVerificationUnit {
            schema_version: SHARED_IR_SCHEMA_VERSION,
            semantics: SHARED_IR_SEMANTICS.into(),
            language: SharedLanguage::Rust,
            // Preserve source-level boundary selectors, even for inlined bodies.
            id: def.id.clone(),
            qualified_name: raw.qualified_name.clone(),
            profile: report.profile.clone(),
            source: raw.source.clone(),
            source_sha256: source.clone(),
            parameters,
            return_type,
            body: Some(expr),
            contract,
            lifetime_extensions: BTreeMap::from([
                ("rustc_specialization_sha256".into(), json!(identity)),
                ("rustc_def_hash".into(), json!(raw.def_hash)),
            ]),
            fingerprint: String::new(),
        }
        .seal()?,
    ))
}
