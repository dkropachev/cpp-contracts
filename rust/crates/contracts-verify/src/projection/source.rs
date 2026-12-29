use super::{Projection, Spec};
use contracts_sidecar::TargetBlock;
use serde_json::Value;
use std::path::Path;

fn children(v: &Value) -> &[Value] {
    v["inner"].as_array().map(Vec::as_slice).unwrap_or_default()
}
fn only<'a>(v: &'a Value, kind: &str) -> Option<&'a Value> {
    let [child] = children(v) else { return None };
    (child["kind"] == kind).then_some(child)
}
fn unique<'a>(mut it: impl Iterator<Item = &'a Value>) -> Option<&'a Value> {
    let first = it.next()?;
    it.next().is_none().then_some(first)
}
fn ty(n: &Value) -> Option<&str> {
    n["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| n["type"]["qualType"].as_str())
}

/// The filter emits a stream of namespace definitions. Match the receiver
/// declaration, definition, both references to the same pointer, the field
/// declaration and the enumerator in this one AST.
pub fn extract(spec: &Spec, t: &TargetBlock, path: &Path, ast: &[u8]) -> Option<Projection> {
    let (receiver, method) = t.qualified_name.rsplit_once("::")?;
    let (ns, class) = receiver.rsplit_once("::")?;
    let (scope, record) = spec.pointee.rsplit_once("::")?;
    let result = t.bind.canonical_signature.strip_suffix(" () const")?;
    let owner = &t.bind.owner;
    let [decl] = t.antt_decls.as_slice() else {
        return None;
    };
    if ns != scope
        || !t.is_pure
        || t.clauses.len() != 4
        || t.status != contracts_schema::AnnotationStatus::Ready
        || t.bind.ownership.as_deref() != Some("definition")
        || t.bind.qualifiers.is_static
        || !t.bind.qualifiers.is_const
        || !t.bind.template_context.is_empty()
        || !t.bind.template_parameters.is_empty()
        || decl.name != spec.relation
        || decl.params != ["self", "result"]
        || decl.return_type != "bool"
        || !matches!(t.requires().as_slice(),[c] if c.text=="true")
        || !matches!(t.throws().as_slice(),[c] if c.text=="false")
        || !matches!(t.modifies().as_slice(),[c] if c.text=="nothing")
        || !matches!(t.ensures().as_slice(),[c] if c.text==format!("{}(self, result)",spec.relation))
    {
        return None;
    }
    let roots = serde_json::Deserializer::from_slice(ast)
        .into_iter::<Value>()
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    let tail = ns.rsplit("::").next()?;
    let namespaces = || {
        roots
            .iter()
            .filter(|n| n["kind"] == "NamespaceDecl" && n["name"] == tail)
    };
    let items = || namespaces().flat_map(children);
    let rec = |name: &str| {
        unique(items().filter(|d| {
            d["kind"] == "CXXRecordDecl" && d["completeDefinition"] == true && d["name"] == name
        }))
    };
    let cls = rec(class)?;
    let inner = rec(record)?;
    let ptr = unique(
        children(cls)
            .iter()
            .filter(|n| n["kind"] == "FieldDecl" && n["name"] == spec.pointer),
    )?;
    let field = unique(
        children(inner)
            .iter()
            .filter(|n| n["kind"] == "FieldDecl" && n["name"] == spec.field),
    )?;
    if ty(ptr)? != format!("std::unique_ptr<{}>", spec.pointee)
        || ty(field)? != "unsigned char"
        || field["isBitfield"] != true
        || only(field, "ConstantExpr")?["value"]
            .as_str()?
            .parse::<u32>()
            .ok()?
            != spec.width
    {
        return None;
    }
    let definition = unique(
        namespaces()
            .filter(|n| n["loc"]["file"] == path.to_str().unwrap_or_default())
            .flat_map(children)
            .filter(|n| {
                n["kind"] == "CXXMethodDecl"
                    && n["name"] == method
                    && n["parentDeclContextId"] == cls["id"]
                    && n["loc"]["offset"] == owner.offset.unwrap_or(u64::MAX)
                    && n["loc"]["line"] == owner.line
                    && n["loc"]["col"] == owner.column.unwrap_or(u64::MAX)
            }),
    )?;
    let previous = unique(
        children(cls)
            .iter()
            .filter(|n| n["id"] == definition["previousDecl"] && n["kind"] == "CXXMethodDecl"),
    )?;
    if previous["mangledName"] != definition["mangledName"]
        || previous["virtual"] == true
        || previous["storageClass"] == "static"
        || !children(previous).is_empty()
    {
        return None;
    }
    let symbol = definition["mangledName"].as_str()?;
    let branch = only(only(definition, "CompoundStmt")?, "IfStmt")?;
    let [condition, yes, no] = children(branch) else {
        return None;
    };
    let ptr_use = |v: &Value| -> Option<()> {
        let this = only(v, "CXXThisExpr")?;
        (v["kind"] == "MemberExpr"
            && v["referencedMemberDecl"] == ptr["id"]
            && v["isArrow"] == true
            && ty(this)? == format!("const {receiver} *")
            && ty(v)? == format!("const {}", ty(ptr)?))
        .then_some(())
    };
    let test = only(only(condition, "CXXMemberCallExpr")?, "MemberExpr")?;
    if condition["kind"] != "ImplicitCastExpr"
        || condition["castKind"] != "UserDefinedConversion"
        || test["name"] != "operator bool"
        || condition["conversionFunc"]["id"] != test["referencedMemberDecl"]
        || ty(&condition["conversionFunc"])? != "bool () const noexcept"
    {
        return None;
    }
    ptr_use(only(test, "MemberExpr")?)?;
    if yes["kind"] != "CompoundStmt" || no["kind"] != "CompoundStmt" {
        return None;
    }
    let cast = only(only(yes, "ReturnStmt")?, "CXXFunctionalCastExpr")?;
    let read = only(cast, "ImplicitCastExpr")?;
    let member = only(read, "MemberExpr")?;
    if cast["castKind"] != "IntegralCast"
        || ty(cast)? != result.rsplit("::").next()?
        || read["castKind"] != "LValueToRValue"
        || member["referencedMemberDecl"] != field["id"]
        || member["isArrow"] != true
    {
        return None;
    }
    let [arrow, base] = children(only(member, "CXXOperatorCallExpr")?) else {
        return None;
    };
    ptr_use(base)?;
    let op = only(arrow, "DeclRefExpr")?;
    if arrow["kind"] != "ImplicitCastExpr"
        || arrow["castKind"] != "FunctionToPointerDecay"
        || op["referencedDecl"]["name"] != "operator->"
        || ty(op)? != "pointer () const noexcept"
    {
        return None;
    }
    let absent = only(only(no, "ReturnStmt")?, "DeclRefExpr")?;
    let constant = unique(
        items()
            .filter(|n| n["kind"] == "EnumDecl")
            .flat_map(children)
            .filter(|c| {
                c["kind"] == "EnumConstantDecl" && c["id"] == absent["referencedDecl"]["id"]
            }),
    )?;
    if ty(constant)? != result
        || only(only(constant, "ImplicitCastExpr")?, "ConstantExpr")?["value"]
            .as_str()?
            .parse::<u8>()
            .ok()?
            != spec.absent
    {
        return None;
    }
    Some(Projection {
        symbol: symbol.into(),
        receiver: receiver.into(),
        pointer: spec.pointer.clone(),
        pointee: spec.pointee.clone(),
        field: spec.field.clone(),
        width: spec.width,
        absent: spec.absent,
    })
}

/// Match an out-of-line getter with its declaration and the field in the
/// same record. Clang spells aliases on method types but desugars the read.
pub(super) fn scalar(
    getter: &super::Getter,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::Field> {
    let (receiver, method) = t.qualified_name.rsplit_once("::")?;
    let class = receiver.rsplit("::").next()?;
    if t.status != contracts_schema::AnnotationStatus::Ready
        || !t.bind.qualifiers.is_const
        || !crate::members::pure_projection(t, &getter.field)
    {
        return None;
    }
    let boolean = match t.bind.canonical_signature.as_str() {
        "bool () const" => true,
        "unsigned long () const" | "unsigned long long () const" => false,
        _ => return None,
    };
    let owner = &t.bind.owner;
    let definition = unique(roots.iter().filter(|n| {
        n["kind"] == "CXXMethodDecl"
            && n["name"] == method
            && n["loc"]["file"] == path.to_str().unwrap_or_default()
            && n["loc"]["line"] == owner.line
            && n["loc"]["col"].as_u64() == owner.column
            && n["loc"]["offset"].as_u64() == owner.offset
    }))?;
    let record = unique(roots.iter().filter(|n| {
        n["kind"] == "CXXRecordDecl"
            && n["name"] == class
            && n["completeDefinition"] == true
            && n["id"] == definition["parentDeclContextId"]
    }))?;
    if owner.column.is_none() || owner.offset.is_none() || record["tagUsed"] == "union" {
        return None;
    }
    let prev = unique(children(record).iter().filter(|d| {
        d["kind"] == "CXXMethodDecl" && d["id"] == definition["previousDecl"] && d["name"] == method
    }))?;
    let field = unique(
        children(record)
            .iter()
            .filter(|d| d["kind"] == "FieldDecl" && d["name"] == getter.field),
    )?;
    let symbol = definition["mangledName"].as_str()?;
    let read = only(
        only(only(definition, "CompoundStmt")?, "ReturnStmt")?,
        "ImplicitCastExpr",
    )?;
    let member = only(read, "MemberExpr")?;
    let this = only(member, "CXXThisExpr")?;
    let spelling = field["type"]["qualType"].as_str()?;
    if prev["mangledName"] != symbol
        || prev["virtual"] == true
        || prev["storageClass"] == "static"
        || children(prev).iter().any(|n| n["kind"] != "FullComment")
        || prev["type"] != definition["type"]
        || field["isBitfield"] == true
        || field["mutable"] == true
        || ty(definition)? != format!("{spelling} () const")
        || format!("{} () const", ty(field)?) != t.bind.canonical_signature
        || read["castKind"] != "LValueToRValue"
        || ty(read)? != ty(field)?
        || member["referencedMemberDecl"] != field["id"]
        || member["isArrow"] != true
        || member["name"] != getter.field
        || ty(member)? != format!("const {}", ty(field)?)
        || ty(this)? != format!("const {receiver} *")
    {
        return None;
    }
    Some(contracts_exec::scalar_projection::Field {
        symbol: symbol.into(),
        receiver: receiver.into(),
        name: getter.field.clone(),
        spelling: spelling.into(),
        boolean,
    })
}
