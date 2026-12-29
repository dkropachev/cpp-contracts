//! Resolve the operation in the primary definition itself.
//! No sample instantiation can establish this property.
use super::{children, one, scalar, strip_template_args, ty, Member, Read, TargetBlock, Value};
use serde::Serialize;

#[derive(Clone, Copy)]
pub(super) enum Parent<'a> {
    Other,
    Record(&'a Value),
    Template(&'a Value),
    Primary(&'a Value),
    Nested(&'a Value, &'a Value),
}

impl<'a> Parent<'a> {
    pub(super) fn descend(self, node: &'a Value) -> Self {
        match (self, node["kind"].as_str()) {
            (_, Some("ClassTemplateDecl")) => Self::Template(node),
            (Self::Template(template), Some("CXXRecordDecl"))
                if node["completeDefinition"] == true
                    && node["tagUsed"] != "union"
                    && node["name"] == template["name"] =>
            {
                Self::Primary(node)
            }
            (Self::Primary(outer), Some("CXXRecordDecl"))
                if node["completeDefinition"] == true
                    && node["tagUsed"] != "union"
                    && node["isImplicit"] != true =>
            {
                Self::Nested(outer, node)
            }
            (Self::Other, Some("CXXRecordDecl")) | (Self::Record(_), Some("CXXRecordDecl"))
                if node["completeDefinition"] == true
                    && node["tagUsed"] != "union"
                    && node["isImplicit"] != true =>
            {
                Self::Record(node)
            }
            _ => Self::Other,
        }
    }
}

/// Constructed only after resolving the direct field declaration in the
/// primary record. Process-local AST IDs are compared but never serialized.
#[derive(Debug, Serialize)]
pub struct PrimaryRead {
    target_id: String,
    block_sha256: String,
    receiver: String,
    field: String,
    field_type: String,
    result_type: String,
    comparison: Option<String>,
}

impl PrimaryRead {
    pub fn matches(&self, block: &TargetBlock, member: &Member) -> bool {
        self.target_id == block.bind.id
            && self.block_sha256 == block.block_sha256
            && block
                .qualified_name
                .rsplit_once("::")
                .is_some_and(|(owner, _)| owner == self.receiver)
            && block
                .bind
                .canonical_signature
                .split_once(" ()")
                .is_some_and(|(ret, _)| ret == self.result_type)
            && match (member, &self.comparison) {
                (Member::Getter(Read::Field(field)), None) => field == &self.field,
                (Member::Getter(Read::CompareZero { field, op }), Some(expected)) => {
                    field == &self.field && op == expected
                }
                _ => false,
            }
    }

    pub(super) fn check(
        parent: Parent<'_>,
        block: &TargetBlock,
        method: &Value,
        member: &Member,
    ) -> Option<Self> {
        let Parent::Primary(record) = parent else {
            return None;
        };
        let [context] = block.bind.template_context.as_slice() else {
            return None;
        };
        let (receiver, name) = block.qualified_name.rsplit_once("::")?;
        let (result_type, suffix) = block.bind.canonical_signature.split_once(" ()")?;
        if context["kind"] != "ClassTemplate"
            || context["name"] != record["name"]
            || record["name"] != receiver.rsplit("::").next()?
            || !block.bind.template_parameters.is_empty()
            || !block.bind.qualifiers.is_const
            || !scalar(result_type)
            || !matches!(suffix, " const" | " const noexcept")
            || method["name"] != name
            || method["mangledName"].is_string()
            || method["storageClass"] == "static"
            || method["virtual"] == true
            || !matches!(
                method["kind"].as_str(),
                Some("CXXMethodDecl" | "CXXConversionDecl")
            )
        {
            return None;
        }
        let mut parts = children(method)
            .iter()
            .filter(|c| c["kind"] != "FullComment");
        let body = parts.next()?;
        if parts.next().is_some() || body["kind"] != "CompoundStmt" {
            return None;
        }
        let ret = one(body)?;
        let expr = one(ret)?;
        if ret["kind"] != "ReturnStmt"
            || ty(expr)? != result_type
            || method["type"]["qualType"]
                != format!("{} (){suffix}", expr["type"]["qualType"].as_str()?)
        {
            return None;
        }
        let (field, load, comparison) = match member {
            Member::Getter(Read::Field(field)) => (field, expr, None),
            Member::Getter(Read::CompareZero { field, op })
                if matches!(op.as_str(), "==" | "!=") =>
            {
                let [left, right] = children(expr) else {
                    return None;
                };
                if expr["kind"] != "BinaryOperator"
                    || expr["opcode"] != *op
                    || result_type != "bool"
                    || !matches!(
                        ty(left)?,
                        "int" | "unsigned int" | "long" | "unsigned long" | "unsigned long long"
                    )
                    || ty(right)? != ty(left)?
                {
                    return None;
                }
                let zero =
                    if right["kind"] == "ImplicitCastExpr" && right["castKind"] == "IntegralCast" {
                        one(right)?
                    } else {
                        right
                    };
                if zero["kind"] != "IntegerLiteral"
                    || zero["value"] != "0"
                    || !children(zero).is_empty()
                {
                    return None;
                }
                (field, left, Some(op.clone()))
            }
            _ => return None,
        };
        let access = one(load)?;
        let this = one(access)?;
        let field_type = ty(load)?;
        let mut fields = children(record)
            .iter()
            .filter(|v| v["kind"] == "FieldDecl" && v["name"] == *field);
        let declaration = fields.next()?;
        if fields.next().is_some()
            || declaration["id"].as_str()?.is_empty()
            || access["referencedMemberDecl"] != declaration["id"]
            || declaration["isBitfield"] == true
            || declaration["mutable"] == true
            || !scalar(field_type)
            || ty(declaration)? != field_type
            || load["kind"] != "ImplicitCastExpr"
            || load["castKind"] != "LValueToRValue"
            || access["kind"] != "MemberExpr"
            || access["name"] != *field
            || access["isArrow"] != true
            || access["valueCategory"] != "lvalue"
            || ty(access)? != format!("const {field_type}")
            || this["kind"] != "CXXThisExpr"
            || !children(this).is_empty()
            || strip_template_args(ty(this)?.strip_prefix("const ")?.strip_suffix(" *")?)?
                != receiver
        {
            return None;
        }
        Some(Self {
            target_id: block.bind.id.clone(),
            block_sha256: block.block_sha256.clone(),
            receiver: receiver.into(),
            field: field.clone(),
            field_type: field_type.into(),
            result_type: result_type.into(),
            comparison,
        })
    }
}

pub(super) enum Operation {
    Read(PrimaryRead),
    Empty(PrimaryEmpty),
}

impl Operation {
    pub(super) fn check(
        parent: Parent<'_>,
        block: &TargetBlock,
        method: &Value,
        member: &Member,
    ) -> Option<Self> {
        match member {
            Member::NoOp => PrimaryEmpty::check(parent, block, method).map(Self::Empty),
            _ => PrimaryRead::check(parent, block, method, member).map(Self::Read),
        }
    }
}

/// An empty method is independent of substitution. Observed fields must
/// belong to this exact record, even for a nested non-template class.
#[derive(Debug, Serialize)]
pub struct PrimaryEmpty {
    target_id: String,
    block_sha256: String,
    receiver: String,
    fields: Vec<String>,
}

impl PrimaryEmpty {
    fn check(parent: Parent<'_>, block: &TargetBlock, method: &Value) -> Option<Self> {
        let (receiver, name) = block.qualified_name.rsplit_once("::")?;
        let (outer, record, owner) = match parent {
            Parent::Primary(record) => (record, record, receiver),
            Parent::Nested(outer, record) => (outer, record, receiver.rsplit_once("::")?.0),
            _ => return None,
        };
        let [context] = block.bind.template_context.as_slice() else {
            return None;
        };
        let q = &block.bind.qualifiers;
        let signature = match (q.is_const, q.exception_specification) {
            (true, 4) => "void () const noexcept",
            (false, 4) => "void () noexcept",
            (true, 0) => "void () const",
            (false, 0) => "void ()",
            _ => return None,
        };
        if context["kind"] != "ClassTemplate"
            || context["name"] != outer["name"]
            || outer["name"] != owner.rsplit("::").next()?
            || record["name"] != receiver.rsplit("::").next()?
            || q.is_static
            || q.ref_qualifier != "none"
            || !block.bind.template_parameters.is_empty()
            || block.bind.canonical_signature != signature
            || method["type"]["qualType"] != signature
            || method["kind"] != "CXXMethodDecl"
            || method["name"] != name
            || method["mangledName"].is_string()
            || method["storageClass"] == "static"
            || method["virtual"] == true
            || method["isImplicit"] == true
        {
            return None;
        }
        let mut parts = children(method)
            .iter()
            .filter(|c| c["kind"] != "FullComment");
        let body = parts.next()?;
        if parts.next().is_some() || body["kind"] != "CompoundStmt" || !children(body).is_empty() {
            return None;
        }
        let fields = children(record)
            .iter()
            .filter(|c| c["kind"] == "FieldDecl" && c["isImplicit"] != true)
            .filter_map(|c| c["name"].as_str().map(str::to_owned))
            .collect();
        Some(Self {
            target_id: block.bind.id.clone(),
            block_sha256: block.block_sha256.clone(),
            receiver: receiver.into(),
            fields,
        })
    }

    pub fn matches(&self, block: &TargetBlock, fields: &[String]) -> bool {
        self.target_id == block.bind.id
            && self.block_sha256 == block.block_sha256
            && block
                .qualified_name
                .rsplit_once("::")
                .is_some_and(|(receiver, _)| receiver == self.receiver)
            && fields
                .iter()
                .all(|name| self.fields.iter().filter(|f| *f == name).count() == 1)
    }
}
