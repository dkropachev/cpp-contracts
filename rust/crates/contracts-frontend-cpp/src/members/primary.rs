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
    Outer(&'a str),
    Nested(&'a str, &'a Value),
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
                outer["name"]
                    .as_str()
                    .map_or(Self::Other, |owner| Self::Nested(owner, node))
            }
            (Self::Outer(owner), Some("CXXRecordDecl")) => Self::Nested(owner, node),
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
    #[serde(skip_serializing_if = "Option::is_none")]
    pointee_type: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    canonicalization: Option<super::dispatch::Canonicalization>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    // Keep the inventory's expressions intact. Only pointer and reference
    // reads need an independent canonical cursor and token comparison.
    template_constraints: Vec<Value>,
}

fn signature(sig: &str) -> Option<(&str, &str)> {
    let (result, suffix) = sig.split_once("()")?;
    Some((result.trim_end(), suffix))
}

// Accept a single pointer to a fixed type. The native cursor must also
// confirm the canonical result. A dependent type such as T* has no fixed
// canonical name and a sample instantiation cannot supply it.
fn fixed_pointer(result: &str) -> bool {
    result.strip_suffix(" *").is_some_and(|p| {
        p.split("::").all(|part| {
            !part.is_empty() && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        })
    })
}

fn primary_record<'a>(
    parent: Parent<'a>,
    block: &TargetBlock,
    receiver: &str,
) -> Option<&'a Value> {
    let (outer, record, owner) = match parent {
        Parent::Primary(record) => (record["name"].as_str()?, record, receiver),
        Parent::Nested(outer, record) => (outer, record, receiver.rsplit_once("::")?.0),
        _ => return None,
    };
    let [context] = block.bind.template_context.as_slice() else {
        return None;
    };
    (context["kind"] == "ClassTemplate"
        && context["name"] == outer
        && outer == owner.rsplit("::").next()?
        && record["name"] == receiver.rsplit("::").next()?
        && record["completeDefinition"] == true
        && record["tagUsed"] != "union"
        && record["isImplicit"] != true)
        .then_some(record)
}

impl PrimaryRead {
    pub fn matches(&self, block: &TargetBlock, member: &Member) -> bool {
        self.target_id == block.bind.id
            && matches!(block.bind.template_context.as_slice(), [context]
                if context["constraints"].as_array() == Some(&self.template_constraints))
            && self.block_sha256 == block.block_sha256
            && block
                .qualified_name
                .rsplit_once("::")
                .is_some_and(|(owner, _)| owner == self.receiver)
            && signature(&block.bind.canonical_signature)
                .is_some_and(|(ret, _)| ret == self.result_type)
            && match (member, &self.comparison) {
                (Member::Getter(Read::Field(field)), None) => {
                    !self.result_type.ends_with(" &") && field == &self.field
                }
                (Member::Getter(Read::RefField(field) | Read::DerefField(field)), None) => {
                    self.pointee_type.is_some()
                        == matches!(member, Member::Getter(Read::DerefField(_)))
                        && self.result_type.ends_with(" &")
                        && self.canonicalization.is_some()
                        && field == &self.field
                }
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
        let (receiver, name) = block.qualified_name.rsplit_once("::")?;
        let record = primary_record(parent, block, receiver)?;
        let (result_type, suffix) = signature(&block.bind.canonical_signature)?;
        let pointer = fixed_pointer(result_type);
        let reference = result_type.ends_with(" &");
        let is_const = block.bind.qualifiers.is_const;
        let direct_scalar = scalar(result_type) && matches!(member, Member::Getter(Read::Field(_)));
        if (!direct_scalar && matches!(parent, Parent::Nested(..)))
            || !block.bind.template_parameters.is_empty()
            || !(pointer || reference || (is_const && scalar(result_type)))
            || !matches!(
                (is_const, suffix),
                (true, " const" | " const noexcept") | (false, "" | " noexcept")
            )
            || method["isImplicit"] == true
            || method["name"] != name
            || method["mangledName"].is_string()
            || method["storageClass"] == "static"
            || (!pointer && !direct_scalar && method["virtual"] == true)
            || method["pure"] == true
            || !matches!(
                method["kind"].as_str(),
                Some("CXXMethodDecl" | "CXXConversionDecl")
            )
        {
            return None;
        }
        let mut parts = children(method)
            .iter()
            // This proves only the selected definition. Override and final
            // annotations add no operations to that body.
            .filter(|c| {
                c["kind"] != "FullComment"
                    && !((pointer || direct_scalar)
                        && matches!(c["kind"].as_str(), Some("OverrideAttr" | "FinalAttr")))
            });
        let body = parts.next()?;
        if parts.next().is_some() || body["kind"] != "CompoundStmt" {
            return None;
        }
        let ret = one(body)?;
        let expr = one(ret)?;
        if ret["kind"] != "ReturnStmt"
            || (pointer && (!fixed_pointer(ty(expr)?) || method["kind"] != "CXXMethodDecl"))
            || (!pointer
                && !reference
                && (ty(expr)? != result_type
                    || method["type"]["qualType"]
                        != format!("{} (){suffix}", expr["type"]["qualType"].as_str()?)))
        {
            return None;
        }
        let indirect = matches!(member, Member::Getter(Read::DerefField(_)));
        let (field, load, comparison) = match member {
            Member::Getter(Read::DerefField(field)) if reference => {
                if expr["kind"] != "UnaryOperator"
                    || expr["opcode"] != "*"
                    || expr["valueCategory"] != "lvalue"
                {
                    return None;
                }
                (field, one(expr)?, None)
            }
            Member::Getter(Read::Field(field)) if !reference => (field, expr, None),
            Member::Getter(Read::RefField(field)) if reference => (field, expr, None),
            Member::Getter(Read::CompareZero { field, op })
                if !reference && matches!(op.as_str(), "==" | "!=") =>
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
        let access = if reference && !indirect {
            expr
        } else {
            one(load)?
        };
        let this = one(access)?;
        let mut fields = children(record)
            .iter()
            .filter(|v| v["kind"] == "FieldDecl" && v["name"] == *field);
        let declaration = fields.next()?;
        let field_type = ty(declaration)?;
        // A scalar lvalue-to-rvalue conversion drops top-level const.
        // Preserve the declaration type in the receipt and still require
        // the exact const-qualified lvalue on the resolved member access.
        let value_type = if direct_scalar {
            field_type.strip_prefix("const ").unwrap_or(field_type)
        } else {
            field_type
        };
        let mut pointee_type = None;
        if indirect {
            // The pointer must come from the same declared field. Only a
            // qualification conversion on the reference result is harmless.
            let pointee = field_type.strip_suffix(" *")?;
            let method_type = method["type"]["qualType"].as_str()?;
            if pointee.contains(['*', '&'])
                || pointee.contains("volatile")
                || pointee == "void"
                || result_type.contains("volatile")
                || ty(expr)? != pointee
                || ty(load)? != field_type
                || load["kind"] != "ImplicitCastExpr"
                || load["castKind"] != "LValueToRValue"
                || load["valueCategory"] != "prvalue"
                || !(method_type == format!("{pointee} &(){suffix}")
                    || method_type == format!("const {pointee} &(){suffix}"))
            {
                return None;
            }
            pointee_type = Some(pointee.to_owned());
        } else if reference {
            // The primary AST must return the lvalue itself. A conversion
            // or temporary may depend on a specialization. Also require a
            // native cursor to confirm this exact reference signature.
            let spelling = declaration["type"]["qualType"].as_str()?;
            let cv = if is_const { "const " } else { "" };
            if method["kind"] != "CXXMethodDecl"
                || method["type"]["qualType"] != format!("{cv}{spelling} &(){suffix}")
                || result_type.starts_with("const ") != is_const
                || result_type
                    .trim_start_matches("const ")
                    .starts_with("type-parameter-")
                || result_type.contains("volatile")
                || result_type.contains('*')
                || field_type.contains(['&', '*'])
                || field_type.contains("volatile")
                || expr["type"]["qualType"] != format!("{cv}{spelling}")
            {
                return None;
            }
        } else if (!pointer && !scalar(value_type))
            || ty(load)? != value_type
            || load["kind"] != "ImplicitCastExpr"
            || load["castKind"] != "LValueToRValue"
        {
            return None;
        }
        let mutable = declaration["mutable"] == true;
        let access_type = match (is_const && !mutable, pointer || indirect) {
            (false, _) => field_type.to_owned(),
            (true, true) => format!("{field_type}const"),
            (true, false) => format!("const {value_type}"),
        };
        let receiver_type = ty(this)?.strip_suffix(" *")?;
        let receiver_type = if is_const {
            receiver_type.strip_prefix("const ")?
        } else {
            receiver_type
        };
        if fields.next().is_some()
            || declaration["id"].as_str()?.is_empty()
            || access["referencedMemberDecl"] != declaration["id"]
            || declaration["isBitfield"] == true
            || (mutable && !indirect)
            || access["kind"] != "MemberExpr"
            || access["name"] != *field
            || access["isArrow"] != true
            || access["valueCategory"] != "lvalue"
            || ty(access)? != access_type
            || this["kind"] != "CXXThisExpr"
            || !children(this).is_empty()
            || strip_template_args(receiver_type)? != receiver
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
            pointee_type,
            canonicalization: None,
            template_constraints: Vec::new(),
        })
    }
}

pub(super) struct CanonicalReadCandidate {
    read: PrimaryRead,
    name: String,
    spelling: String,
    signature: String,
    context_usr: String,
    pub(super) file: String,
    line: usize,
    column: u64,
    offset: u64,
}

impl CanonicalReadCandidate {
    pub(super) fn resolve(
        mut self,
        f: &crate::libclang::ExtractedFunction,
        library: &str,
    ) -> Option<PrimaryRead> {
        let [context] = f.template_context.as_slice() else {
            return None;
        };
        if context.kind != "ClassTemplate"
            || context.usr.is_empty()
            || context.usr != self.context_usr
            || serde_json::to_value(&context.constraints)
                .ok()?
                .as_array()?
                != &self.read.template_constraints
            || f.qualified_name != self.name
            || f.usr.is_empty()
            || f.ownership != "definition"
            || f.qualifiers.is_pure_virtual
            || f.qualifiers.is_static
            || !f.parameters.is_empty()
            || !f.template_parameters.is_empty()
            || !f.template_args.is_empty()
            || f.signature != self.spelling
            || f.canonical_signature != self.signature
            || f.canonical_result_type != self.read.result_type
            || f.owner != f.spelling_location
            || f.owner.file != self.file
            || f.owner.line as usize != self.line
            || u64::from(f.owner.column) != self.column
            || u64::from(f.owner.offset) != self.offset
        {
            return None;
        }
        self.read.canonicalization = Some(super::dispatch::Canonicalization {
            spelling: self.spelling,
            usr: f.usr.clone(),
            libclang_sha256: library.into(),
        });
        Some(self.read)
    }
}

pub(super) enum Operation {
    Canonical(Box<CanonicalReadCandidate>),
    Read(PrimaryRead),
    Empty(PrimaryEmpty),
    Boolean(PrimaryBoolean),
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
            Member::Getter(
                read @ (Read::Constant { is_bool: true, .. }
                | Read::Predicate(_)
                | Read::CompareNullPtr { .. }),
            ) => PrimaryBoolean::check(parent, block, method, read).map(Self::Boolean),
            _ => {
                let mut read = PrimaryRead::check(parent, block, method, member)?;
                read.template_constraints = block.bind.template_context[0]["constraints"]
                    .as_array()?
                    .clone();
                if !fixed_pointer(&read.result_type) && !read.result_type.ends_with(" &") {
                    return Some(Self::Read(read));
                }
                let owner = &block.bind.owner;
                Some(Self::Canonical(Box::new(CanonicalReadCandidate {
                    read,
                    name: block.qualified_name.clone(),
                    spelling: method["type"]["qualType"].as_str()?.into(),
                    signature: block.bind.canonical_signature.clone(),
                    context_usr: block.bind.template_context[0]["usr"].as_str()?.into(),
                    file: owner.file.clone(),
                    line: owner.line,
                    column: owner.column?,
                    offset: owner.offset?,
                })))
            }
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

// The same owner, signature and body checks apply to parameterless
// methods in primary templates and their direct nested classes.
fn primary_body<'a>(
    parent: Parent<'a>,
    block: &TargetBlock,
    method: &'a Value,
    result: &str,
) -> Option<(&'a Value, &'a Value)> {
    let (receiver, name) = block.qualified_name.rsplit_once("::")?;
    let record = primary_record(parent, block, receiver)?;
    let q = &block.bind.qualifiers;
    let suffix = match (q.is_const, q.exception_specification) {
        (true, 4) => " const noexcept",
        (false, 4) => " noexcept",
        (true, 0) => " const",
        (false, 0) => "",
        _ => return None,
    };
    let signature = format!("{result} (){suffix}");
    if q.is_static
        || q.ref_qualifier != "none"
        || !block.bind.template_parameters.is_empty()
        || block.bind.canonical_signature != signature
        || method["type"]["qualType"] != signature
        || !(method["kind"] == "CXXMethodDecl"
            || (result == "bool"
                && name == "operator bool"
                && method["kind"] == "CXXConversionDecl"))
        || method["name"] != name
        || method["mangledName"].is_string()
        || method["storageClass"] == "static"
        || method["pure"] == true
        || method["isImplicit"] == true
    {
        return None;
    }
    // Dispatch remains a separate obligation. Neither override nor
    // final adds a statement to the selected implementation.
    let mut parts = children(method).iter().filter(|c| {
        !matches!(
            c["kind"].as_str(),
            Some("FullComment" | "FinalAttr" | "OverrideAttr")
        )
    });
    let body = parts.next()?;
    if parts.next().is_some() || body["kind"] != "CompoundStmt" {
        return None;
    }
    Some((record, body))
}

/// A Boolean expression proved independent of template substitutions.
#[derive(Debug, Serialize)]
pub struct PrimaryBoolean {
    target_id: String,
    block_sha256: String,
    receiver: String,
    expression: Read,
    #[serde(skip_serializing_if = "Option::is_none")]
    pointer_test: Option<PointerTest>,
}

#[derive(Debug, Serialize)]
struct PointerTest {
    field_type: String,
    mutable: bool,
    expression_kind: String,
}

// A dependent pointer comparison can appear as an unresolved operator
// call. With a declared raw pointer and a nullptr literal neither operand
// is a class or enumeration, so substitution cannot select an overload.
fn pointer_test(
    record: &Value,
    receiver: &str,
    name: &str,
    nonnull: bool,
    expr: &Value,
) -> Option<PointerTest> {
    let mut fields = children(record)
        .iter()
        .filter(|d| d["kind"] == "FieldDecl" && d["name"] == name);
    let field = fields.next()?;
    let pointer = ty(field)?;
    if fields.next().is_some()
        || !fixed_pointer(pointer)
        || pointer.contains("volatile")
        || field["id"].as_str()?.is_empty()
        || field["isBitfield"] == true
        || field["isImplicit"] == true
    {
        return None;
    }
    let access = match expr["kind"].as_str()? {
        "ImplicitCastExpr"
            if nonnull && expr["castKind"] == "PointerToBoolean" && ty(expr)? == "bool" =>
        {
            let load = one(expr)?;
            if load["kind"] != "ImplicitCastExpr"
                || load["castKind"] != "LValueToRValue"
                || ty(load)? != pointer
            {
                return None;
            }
            one(load)?
        }
        "BinaryOperator" | "CXXOperatorCallExpr" if ty(expr)? == "<dependent type>" => {
            let op = if nonnull { "!=" } else { "==" };
            let (access, null) = match children(expr) {
                [access, null] if expr["kind"] == "BinaryOperator" && expr["opcode"] == op => {
                    (access, null)
                }
                [callee, access, null]
                    if expr["kind"] == "CXXOperatorCallExpr"
                        && callee["kind"] == "UnresolvedLookupExpr"
                        && callee["name"] == format!("operator{op}")
                        && children(callee).is_empty() =>
                {
                    (access, null)
                }
                _ => return None,
            };
            if null["kind"] != "CXXNullPtrLiteralExpr"
                || ty(null)? != "std::nullptr_t"
                || !children(null).is_empty()
            {
                return None;
            }
            access
        }
        "MemberExpr" if nonnull => expr,
        _ => return None,
    };
    let this = one(access)?;
    let cv = if field["mutable"] == true {
        ""
    } else {
        "const"
    };
    (access["kind"] == "MemberExpr"
        && access["name"] == name
        && access["isArrow"] == true
        && access["valueCategory"] == "lvalue"
        && access["referencedMemberDecl"] == field["id"]
        && ty(access)? == format!("{pointer}{cv}")
        && this["kind"] == "CXXThisExpr"
        && children(this).is_empty()
        && strip_template_args(ty(this)?.strip_prefix("const ")?.strip_suffix(" *")?)? == receiver)
        .then_some(PointerTest {
            field_type: pointer.into(),
            mutable: field["mutable"] == true,
            expression_kind: expr["kind"].as_str()?.into(),
        })
}

impl PrimaryBoolean {
    fn check(parent: Parent<'_>, block: &TargetBlock, method: &Value, read: &Read) -> Option<Self> {
        use super::Predicate;
        let (record, body) = primary_body(parent, block, method, "bool")?;
        let receiver = block.qualified_name.rsplit_once("::")?.0;
        let ret = one(body)?;
        let expr = one(ret)?;
        if ret["kind"] != "ReturnStmt"
            || (!matches!(read, Read::CompareNullPtr { .. }) && ty(expr)? != "bool")
        {
            return None;
        }
        let mut test = None;
        match read {
            Read::CompareNullPtr { field, is_not_null } if block.bind.qualifiers.is_const => {
                test = Some(pointer_test(record, receiver, field, *is_not_null, expr)?);
            }
            Read::Constant {
                value,
                is_bool: true,
            } => {
                if expr["kind"] != "CXXBoolLiteralExpr"
                    || !children(expr).is_empty()
                    || u128::from(expr["value"].as_bool()?) != *value
                {
                    return None;
                }
            }
            Read::Predicate(Predicate::Not(operand)) => {
                let Predicate::Field(name) = operand.as_ref() else {
                    return None;
                };
                let load = one(expr)?;
                let access = one(load)?;
                let this = one(access)?;
                let mut fields = children(record)
                    .iter()
                    .filter(|node| node["kind"] == "FieldDecl" && node["name"] == *name);
                let field = fields.next()?;
                if fields.next().is_some()
                    || !block.bind.qualifiers.is_const
                    || field["mutable"] == true
                    || field["isBitfield"] == true
                    || field["type"]["qualType"] != "bool"
                    || field["id"].as_str()?.is_empty()
                    || field["id"] != access["referencedMemberDecl"]
                    || expr["kind"] != "UnaryOperator"
                    || expr["opcode"] != "!"
                    || load["kind"] != "ImplicitCastExpr"
                    || load["castKind"] != "LValueToRValue"
                    || ty(load)? != "bool"
                    || access["kind"] != "MemberExpr"
                    || access["name"] != *name
                    || access["isArrow"] != true
                    || access["valueCategory"] != "lvalue"
                    || ty(access)? != "const bool"
                    || this["kind"] != "CXXThisExpr"
                    || !children(this).is_empty()
                    || strip_template_args(ty(this)?.strip_prefix("const ")?.strip_suffix(" *")?)?
                        != receiver
                {
                    return None;
                }
            }
            _ => return None,
        }
        Some(Self {
            target_id: block.bind.id.clone(),
            block_sha256: block.block_sha256.clone(),
            receiver: receiver.into(),
            expression: read.clone(),
            pointer_test: test,
        })
    }

    pub fn matches(&self, block: &TargetBlock, member: &Member) -> bool {
        self.target_id == block.bind.id
            && self.block_sha256 == block.block_sha256
            && block
                .qualified_name
                .rsplit_once("::")
                .is_some_and(|(name, _)| name == self.receiver)
            && matches!(member, Member::Getter(read) if *read == self.expression)
    }
}

impl PrimaryEmpty {
    fn check(parent: Parent<'_>, block: &TargetBlock, method: &Value) -> Option<Self> {
        let (record, body) = primary_body(parent, block, method, "void")?;
        let receiver = block.qualified_name.rsplit_once("::")?.0;
        if !children(body).is_empty() {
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

// An out-of-line nested record is a separate JSON root. Never join
// declarations on names alone, even when both records use the same header.
#[derive(Default)]
pub(super) struct Forwards(std::collections::BTreeMap<String, Option<Forward>>);

struct Forward {
    context: String,
    owner: String,
    nested: String,
}

impl Forwards {
    pub(super) fn index(&mut self, decl: &Value) {
        // Clang's namespace filter can emit a complete namespace as
        // one JSON root. Never descend through a specialization.
        if decl["kind"] == "NamespaceDecl" {
            for item in children(decl) {
                self.index(item);
            }
            return;
        }
        if decl["kind"] != "ClassTemplateDecl" {
            return;
        }
        for record in children(decl) {
            if !matches!(Parent::Template(decl).descend(record), Parent::Primary(_)) {
                continue;
            }
            let (Some(context), Some(owner)) = (record["id"].as_str(), record["name"].as_str())
            else {
                continue;
            };
            for item in children(record) {
                if item["kind"] != "CXXRecordDecl"
                    || item["isImplicit"] == true
                    || item["completeDefinition"] == true
                    || item["tagUsed"] == "union"
                {
                    continue;
                }
                let (Some(id), Some(nested)) = (item["id"].as_str(), item["name"].as_str()) else {
                    continue;
                };
                self.0
                    .entry(id.to_owned())
                    .and_modify(|slot| *slot = None)
                    .or_insert_with(|| {
                        Some(Forward {
                            context: context.into(),
                            owner: owner.into(),
                            nested: nested.into(),
                        })
                    });
            }
        }
    }

    pub(super) fn owner(&self, decl: &Value) -> Option<String> {
        if decl["kind"] != "CXXRecordDecl"
            || decl["completeDefinition"] != true
            || decl["isImplicit"] == true
            || decl["tagUsed"] == "union"
        {
            return None;
        }
        let forward = self.0.get(decl["previousDecl"].as_str()?)?.as_ref()?;
        (decl["parentDeclContextId"] == forward.context && decl["name"] == forward.nested)
            .then(|| forward.owner.clone())
    }
}
