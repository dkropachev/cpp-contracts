//! Whole-value transfers from typed MIR. For enum construction resolve the
//! requested variant independently of the MIR aggregate.
use super::*;
use crate::vc::{ConcreteCounterexample, ConcreteValue, VcKind};

enum Claim<'a> {
    Unit(&'a str),
    Variant(&'a str),
    Copy,
    Record {
        reference: &'a str,
        number: &'a str,
        value: u64,
    },
}

pub(super) fn plan(
    raw: &RawRustFunction,
    target: &str,
    meta: &ContractMetadata,
    clause: &str,
) -> Option<structured::Plan> {
    let claim = if let Some(name) = clause
        .strip_prefix("(result==variant(")
        .and_then(|s| s.strip_suffix(",arg0))"))
    {
        Claim::Variant(name)
    } else if let Some(name) = clause
        .strip_prefix("(result==variant(")
        .and_then(|s| s.strip_suffix("))"))
    {
        Claim::Unit(name)
    } else if let Some((reference, rhs)) = clause
        .strip_prefix("(same_ref(result.")
        .and_then(|s| s.strip_suffix("))"))
        .and_then(|s| s.split_once(",arg0)&&(result."))
    {
        let (number, value) = rhs.split_once("==")?;
        Claim::Record {
            reference,
            number,
            value: value.parse().ok()?,
        }
    } else if clause == "(result==copy_of(arg0))" {
        Claim::Copy
    } else {
        return None;
    };
    let mut witness = None;
    if raw.is_async
        || raw.is_unsafe
        // The source parameter list can contain several scalar projections
        // of the same MIR argument. Only the MIR arity is authoritative.
        || (matches!(claim, Claim::Variant(_)) && raw.parameters.is_empty())
        || !super::super::source::primitive_leaf(raw)
        || !raw.mutable_parameters.is_empty()
        || raw.mir_safety["has_unsafe_block"] != false
        || !meta.requires.is_empty()
        || !meta.modifies.is_empty()
        || meta.exits.is_some()
        || meta.ordering.is_some()
        || meta.unsafe_boundary.is_some()
        || meta.progress.is_some()
        || meta.decreases.is_some()
        || !meta.excluded_derives.is_empty()
    {
        return None;
    }
    let facts = &raw.mir_safety["functional_facts"];
    let (fact, kind, equation) = match claim {
        Claim::Unit(requested) => {
            let fact = &facts["unit_return"];
            let variants = fact["variants"].as_array()?;
            let actual = usize::try_from(fact["index"].as_u64()?).ok()?;
            let expected = variants.iter().position(|v| v["name"] == requested)?;
            if fact["enum"].as_str()?.is_empty() || fact["statement"] != 0 {
                return None;
            }
            let tag = |i: usize| {
                let v = variants.get(i)?;
                if v["fields"] != 0 {
                    return None;
                }
                v["tag"].as_str()?.parse::<u64>().ok()
            };
            let (observed, required) = (tag(actual)?, tag(expected)?);
            // The only statement constructs the result without reading any
            // argument. Record the mismatched constructor directly so a
            // rejected proof's timing output cannot change the replay.
            if actual != expected {
                witness = Some(ConcreteCounterexample {
                    vc_id: format!("{target}/variant"),
                    vc_kind: VcKind::Postcondition,
                    inputs: Default::default(),
                    field_inputs: Default::default(),
                    intermediate_bindings: [
                        ("result.tag".into(), ConcreteValue::int(i128::from(observed))),
                    ].into(),
                    cfg_path: vec![contracts_ir::BlockId(0)],
                    violated_clause: meta.ensures[0].clone(),
                    source_span: Some(raw.source.clone()),
                    explanation: format!(
                        "bb0 expected {requested} (tag {required}), returned {} (tag {observed}) without reading any input",
                        variants[actual]["name"].as_str()?,
                    ),
                });
            }
            (
                fact,
                structured::Kind::Variant,
                format!("build env {actual} {observed} empty ≡ packed {expected} {required} empty"),
            )
        }
        Claim::Variant(requested) => {
            let fact = &facts["payload_constructor"];
            let (variants, tags, actual, local) = extract(fact)?;
            let expected = variants.iter().position(|v| v == requested)?;
            let actual_tag = tags[actual];
            let expected_tag = tags[expected];
            if actual != expected && fact["unsigned_input"] == true {
                witness = Some(ConcreteCounterexample {
                    vc_id: format!("{target}/variant"),
                    vc_kind: VcKind::Postcondition,
                    inputs: [("arg0".into(), ConcreteValue::int(1))].into(),
                    field_inputs: Default::default(),
                    intermediate_bindings: [
                        ("result.tag".into(), ConcreteValue::int(i128::from(actual_tag))),
                        ("result.payload".into(), ConcreteValue::int(1)),
                    ].into(),
                    cfg_path: vec![contracts_ir::BlockId(0)],
                    violated_clause: meta.ensures[0].clone(),
                    source_span: Some(raw.source.clone()),
                    explanation: format!(
                        "bb0 expected variant {requested} (tag {expected_tag}), observed {} (tag {actual_tag}), payload 1",
                        variants[actual],
                    ),
                });
            }
            (
                fact,
                structured::Kind::Variant,
                format!("build env {actual} {actual_tag} (push {local} empty) ≡ packed {expected} {expected_tag} (push (env 1) empty)"),
            )
        }
        Claim::Record {
            reference,
            number,
            value,
        } => {
            let fact = &facts["borrowed_record"];
            let fields = fact["fields"].as_array()?;
            let r = fields.iter().position(|f| f == reference)?;
            let n = fields.iter().position(|f| f == number)?;
            let (Some(i), Some(j), Some(literal)) = (
                fact["borrow_field"].as_u64(),
                fact["literal_field"].as_u64(),
                fact["value"].as_u64(),
            ) else {
                return None;
            };
            if fields.len() != 2
                || r == n
                || i == j
                || i >= 2
                || j >= 2
                || fact["input_local"] != 1
                || !fact["definition"].as_str().is_some_and(|id| !id.is_empty())
            {
                return None;
            }
            let local = &fact["input_local"];
            (
                fact,
                structured::Kind::BorrowedRecord,
                format!("pair {i} (borrowed (env {local})) {j} (integer {literal}) ≡ pair {r} (borrowed (env 1)) {n} (integer {value})"),
            )
        }
        Claim::Copy => {
            let fact = &facts["shared_copy"];
            if fact["argument_count"] != 1
                || fact["input_local"] != 1
                || !fact["referent"].as_str().is_some_and(|ty| !ty.is_empty())
            {
                return None;
            }
            // The environment maps reference locals to their entire
            // referents. A token has no field or arithmetic operations.
            let local = &fact["input_local"];
            (
                fact,
                structured::Kind::SharedCopy,
                format!("gather env (push {local} empty) ≡ push (env 1) empty"),
            )
        }
    };
    if fact["block"] != 0
        || fact["statement"].as_u64().is_none()
        || raw.mir_safety["block_count"] != 1
    {
        return None;
    }
    Some(structured::Plan {
        kind,
        observation: fact.clone(),
        equation,
        witness,
        premises: vec![],
    })
}

fn extract(fact: &Value) -> Option<(&[Value], Vec<u64>, usize, u64)> {
    let variants = fact["variants"].as_array()?;
    let tags = fact["tags"]
        .as_array()?
        .iter()
        .map(|v| v.as_str()?.parse::<u64>().ok())
        .collect::<Option<Vec<_>>>()?;
    let actual = usize::try_from(fact["index"].as_u64()?).ok()?;
    let local = fact["input_local"].as_u64()?;
    if fact["enum"].as_str()?.is_empty()
        || tags.len() != variants.len()
        || actual >= tags.len()
        || fact["argument_count"] != 1
        || local != 1
        || variants.iter().any(|v| !v.is_string())
    {
        return None;
    }
    Some((variants, tags, actual, local))
}
