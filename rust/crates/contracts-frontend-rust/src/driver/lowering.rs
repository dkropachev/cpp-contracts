//! A deliberately small, total translation for pure, scalar MIR bodies.
//! Unsupported cases retain their entire compiler record in the report.

use super::receipt::{span, ContractMetadata, RawRustFunction, Translation};
use crate::{
    ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, RustFrontendError as Error,
    SharedContract, SharedExpr, SharedLanguage, SharedParameter, SharedType,
    SharedVerificationUnit, SourceSpan, SHARED_IR_SCHEMA_VERSION, SHARED_IR_SEMANTICS,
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

struct Body<'a> {
    width: u16,
    parameters: BTreeMap<&'a str, &'a SharedParameter>,
    next: usize,
}

impl Body<'_> {
    fn node(&mut self, n: &Value, expected: &SharedType) -> Result<()> {
        if n["id"] != format!("m{}", self.next)
            || ty(&n["type"], self.width)?.as_ref() != Some(expected)
        {
            return Err(malformed("node identity or result type"));
        }
        self.next += 1;
        span(&SourceSpan::deserialize(&n["source"])?)?;
        Ok(())
    }

    fn stmt(&mut self, n: &Value, result: &SharedType) -> Result<SharedExpr> {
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
            _ => Err(malformed("statement")),
        }
    }

    fn expr(&mut self, n: &Value, expected: &SharedType) -> Result<SharedExpr> {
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
                if n["operator"] != "!"
                    || expected != &SharedType::bool_type()
                    || n["outcomes"] != json!(["normal"])
                    || n["requires"] != json!([])
                    || n["domain"]
                        != json!({"arithmetic":"non-arithmetic","type":output,"overflow":"not-applicable"})
                {
                    return Err(malformed("boolean negation"));
                }
                Ok(SharedExpr::Unary {
                    operator: "!".into(),
                    operand: Box::new(self.expr(&n["operand"], expected)?),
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
        let (arithmetic, overflow) = match operator {
            "+" | "-" | "*" if int && same => {
                (ArithmeticDomain::Machine, OverflowMode::Modulo2Bits)
            }
            "&" | "|" | "^" if int && same => {
                (ArithmeticDomain::Machine, OverflowMode::NotApplicable)
            }
            "<<" | ">>" if int && integer(&right) => {
                (ArithmeticDomain::Machine, OverflowMode::MaskedShift)
            }
            "==" | "!=" | "<" | ">" | "<=" | ">=" if boolean && same => {
                (ArithmeticDomain::NonArithmetic, OverflowMode::NotApplicable)
            }
            "&&" if boolean && same && left == output => {
                (ArithmeticDomain::NonArithmetic, OverflowMode::NotApplicable)
            }
            _ => return Err(malformed("binary operation")),
        };
        if domain.arithmetic != arithmetic
            || domain.overflow != overflow
            || domain.ty != output
            || n["outcomes"] != json!(["normal"])
            || n["requires"] != json!([])
        {
            return Err(malformed("binary semantics"));
        }
        Ok(SharedExpr::Binary {
            operator: operator.into(),
            left: Box::new(self.expr(&n["left"], &left)?),
            right: Box::new(self.expr(&n["right"], &right)?),
            ty: output,
            domain,
            requires: vec![],
            outcomes: vec![OutcomeKind::Normal],
        })
    }
}

fn unsupported(message: &str) -> Translation {
    Translation::Unsupported {
        reason: message.into(),
    }
}

fn requires_transfer(n: &Value) -> bool {
    match n {
        Value::Array(a) => a.iter().any(requires_transfer),
        Value::Object(m) => {
            matches!(
                n["op"].as_str(),
                Some("assert" | "invoke" | "fits" | "call-result")
            ) || matches!(n["operator"].as_str(), Some("/" | "%"))
                || (n["op"] == "unary" && n["operator"] == "-")
                || m.values().any(requires_transfer)
        }
        _ => false,
    }
}

pub(super) fn translate(
    f: &RawRustFunction,
    id: &str,
    source_sha256: Option<&str>,
    annotation: Option<&ContractMetadata>,
    profile: &str,
    receipt: &str,
    width: u16,
) -> Result<Translation> {
    if let Some(reason) = &f.unsupported_reason {
        return Ok(unsupported(reason));
    }
    let Some(source_sha256) = source_sha256 else {
        return Ok(unsupported("missing compiler source text"));
    };
    if !f.dependencies.is_empty()
        || !f.coroutines.is_empty()
        || !f.projections.is_empty()
        || !f.mutable_parameters.is_empty()
        || !f.cleanups.is_empty()
        || !f.atomic_event.is_null()
        || !f.cursor_split.is_null()
        || !f.synchronization.is_null()
        || !f.guarded_take.is_null()
        || !f.reader_paths.is_null()
        || !f.constructor.is_null()
        || !f.effects.is_null()
        || !f.result_variants.is_null()
        || !f.induction.is_null()
        || f.unrolled_backedges != 0
        || requires_transfer(&f.body)
    {
        return Ok(unsupported(
            "control flow, dependencies or state need separate verification",
        ));
    }
    let Some(return_type) = ty(&f.result_type, width)? else {
        return Ok(unsupported("non-scalar result"));
    };
    let mut parameters = Vec::new();
    for p in &f.parameters {
        let Some(ty) = ty(&p.ty, width)? else {
            return Ok(unsupported("non-scalar parameter"));
        };
        if p.name.is_empty()
            || matches!(p.name.as_str(), "_" | "result")
            || parameters
                .iter()
                .any(|other: &SharedParameter| other.name == p.name)
        {
            return Ok(unsupported("missing or ambiguous parameter name"));
        }
        let source_type = p.ty["source_type"].as_str().unwrap_or("bool").into();
        parameters.push(SharedParameter {
            name: p.name.clone(),
            ty,
            source_type,
        });
    }
    let mut body = Body {
        width,
        next: 0,
        parameters: f
            .parameters
            .iter()
            .zip(&parameters)
            .map(|(p, t)| (p.id.as_str(), t))
            .collect(),
    };
    let expr = body.stmt(&f.body, &return_type)?;
    let Some(contract) = contract(annotation, &parameters, &return_type, width) else {
        return Ok(unsupported("unresolved contract annotation"));
    };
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
    Ok(Translation::Shared {
        unit: Box::new(unit),
    })
}
