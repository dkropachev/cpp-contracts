//! The ordinary member equation may cover a subset of initializers.
//! A complete constructor also needs proof that nothing was skipped.
use super::{children, one, primary::Parent, scalar, ty, Initial, Member, TargetBlock, Value};
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Debug, Serialize)]
pub struct CompleteConstructor {
    target_id: String,
    block_sha256: String,
    receiver: String,
    fields: BTreeMap<String, String>,
    #[serde(skip)]
    member: Member,
}

impl CompleteConstructor {
    pub fn matches(&self, t: &TargetBlock, member: &Member) -> bool {
        self.target_id == t.bind.id
            && self.block_sha256 == t.block_sha256
            && self.member == *member
            && t.qualified_name
                .rsplit_once("::")
                .is_some_and(|(r, _)| r == self.receiver)
    }

    pub(super) fn check(
        parent: Parent<'_>,
        t: &TargetBlock,
        ctor: &Value,
        member: &Member,
    ) -> Option<Self> {
        let Parent::Record(record) = parent else {
            return None;
        };
        let Member::Constructor { parameters, fields } = member else {
            return None;
        };
        let (receiver, name) = t.qualified_name.rsplit_once("::")?;
        if record["name"] != name
            || receiver.rsplit("::").next()? != name
            || record["definitionData"]
                .as_object()?
                .get("isPolymorphic")
                .is_some_and(|v| v == true)
            || record.get("bases").is_some()
            || ctor["kind"] != "CXXConstructorDecl"
            || ctor["name"] != name
            || ctor["isImplicit"] == true
            || ctor["variadic"] == true
            || !t.bind.template_context.is_empty()
            || !t.bind.template_parameters.is_empty()
        {
            return None;
        }
        let mut declared = BTreeMap::new();
        for d in children(record).iter().filter(|v| v["kind"] == "FieldDecl") {
            let key = d["name"].as_str()?;
            if key.is_empty()
                || d["id"].as_str()?.is_empty()
                || d["isBitfield"] == true
                || d["isImplicit"] == true
                || d["mutable"] == true
                // A default initializer is inactive when Clang supplies an
                // explicit initializer below. CXXDefaultInitExpr itself
                // never passes the independence check.
                || children(d).iter().any(|c| c["kind"] != "FullComment" &&
                    (d["hasInClassInitializer"] != true || c["kind"].as_str().is_none_or(|k|k.ends_with("Attr"))))
                || declared.insert(key, d).is_some()
            {
                return None;
            }
        }
        let parts: Vec<_> = children(ctor)
            .iter()
            .filter(|v| v["kind"] != "FullComment" && v["kind"] != "DeprecatedAttr")
            .collect();
        let (body, prefix) = parts.split_last()?;
        if body["kind"] != "CompoundStmt"
            || !children(body).is_empty()
            || fields.len() != declared.len()
            || prefix.len() != parameters.len() + fields.len()
        {
            return None;
        }
        let (params, initializers) = prefix.split_at(parameters.len());
        let mut spellings = Vec::new();
        let mut canonical = Vec::new();
        for (p, name) in params.iter().zip(parameters) {
            if p["kind"] != "ParmVarDecl"
                || p["name"] != *name
                || name.is_empty()
                || p["id"].as_str()?.is_empty()
                || !children(p).is_empty()
            {
                return None;
            }
            spellings.push(p["type"]["qualType"].as_str()?);
            canonical.push(ty(p)?);
        }
        let suffix = match t.bind.qualifiers.exception_specification {
            0 => "",
            4 => " noexcept",
            _ => return None,
        };
        if ctor["type"]["qualType"] != format!("void ({}){suffix}", spellings.join(", ")) {
            return None;
        }
        let signature = t
            .bind
            .canonical_signature
            .strip_prefix("void (")?
            .strip_suffix(&format!("){suffix}"))?;
        let types: Vec<_> = if signature.is_empty() {
            vec![]
        } else {
            signature.split(", ").collect()
        };
        if types.len() != canonical.len()
            || types
                .iter()
                .zip(canonical)
                .any(|(bound, actual)| !parameter_type(actual, bound))
        {
            return None;
        }
        let mut types = BTreeMap::new();
        for init in initializers {
            let field = &init["anyInit"];
            let key = field["name"].as_str()?;
            let d = declared.remove(key)?;
            let field_ty = ty(d)?;
            if init["kind"] != "CXXCtorInitializer"
                || field["kind"] != "FieldDecl"
                || field["id"] != d["id"]
                || ty(field)? != field_ty
                || !independent(one(init)?, field_ty, fields.get(key)?, params)?
            {
                return None;
            }
            types.insert(key.to_owned(), field_ty.to_owned());
        }
        Some(Self {
            target_id: t.bind.id.clone(),
            block_sha256: t.block_sha256.clone(),
            receiver: receiver.to_owned(),
            fields: types,
            member: member.clone(),
        })
    }
}

fn parameter_type(actual: &str, bound: &str) -> bool {
    if scalar(actual) {
        return actual == bound;
    }
    let Some(a) = actual.strip_suffix(" &") else {
        return false;
    };
    let Some(b) = bound.strip_suffix(" &") else {
        return false;
    };
    let a_name = a.trim_start_matches("const ");
    let b_name = b.trim_start_matches("const ");
    a.starts_with("const ") == b.starts_with("const ")
        && !a_name.is_empty()
        && !b_name.is_empty()
        && [a_name, b_name].iter().all(|n| {
            n.bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b':'))
        })
        && (a_name == b_name || b_name.ends_with(&format!("::{a_name}")))
}

// Reordering independent writes in the equation is sound only when the
// initializer has no effects and cannot observe a previously written slot.
fn independent(expr: &Value, field: &str, value: &Initial, params: &[&Value]) -> Option<bool> {
    if ty(expr)? != field {
        return None;
    }
    Some(match value {
        Initial::Zero if scalar(field) && field != "bool" => {
            let literal =
                if expr["kind"] == "ImplicitCastExpr" && expr["castKind"] == "IntegralCast" {
                    one(expr)?
                } else {
                    expr
                };
            literal["kind"] == "IntegerLiteral"
                && literal["value"] == "0"
                && children(literal).is_empty()
        }
        Initial::Bool(b) => {
            field == "bool"
                && expr["kind"] == "CXXBoolLiteralExpr"
                && expr["value"] == *b
                && children(expr).is_empty()
        }
        Initial::Parameter(i) | Initial::AddressOfParameter(i) => {
            let p = params.get(*i)?;
            let load = one(expr)?;
            let direct = match value {
                Initial::Parameter(_) => {
                    scalar(field)
                        && ty(p)? == field
                        && expr["kind"] == "ImplicitCastExpr"
                        && expr["castKind"] == "LValueToRValue"
                }
                _ => {
                    field
                        .strip_suffix(" *")
                        .is_some_and(|obj| ty(p).and_then(|s| s.strip_suffix(" &")) == Some(obj))
                        && expr["kind"] == "UnaryOperator"
                        && expr["opcode"] == "&"
                }
            };
            direct
                && load["kind"] == "DeclRefExpr"
                && load["referencedDecl"]["kind"] == "ParmVarDecl"
                && load["referencedDecl"]["id"] == p["id"]
                && children(load).is_empty()
        }
        _ => false,
    })
}
