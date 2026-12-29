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
    let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(ast).ok()?).ok()?;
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

fn setter<'a>(
    t: &TargetBlock,
    field: &str,
    definition: &'a Value,
    decl: &Value,
    scalar: &str,
) -> Option<&'a Value> {
    let q = &t.bind.qualifiers;
    let [receiver, arg] = t.stub.params.as_slice() else {
        return None;
    };
    let mut parts = children(definition)
        .iter()
        .filter(|n| n["kind"] != "FullComment");
    let param = parts.next()?;
    let body = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    let prev = unique(children(decl).iter().filter(|n| n["kind"] != "FullComment"))?;
    let name = param["name"].as_str()?;
    if param["kind"] != "ParmVarDecl"
        || prev["kind"] != "ParmVarDecl"
        || ty(param)? != scalar
        || ty(prev)? != scalar
        || !children(prev).is_empty()
        || !children(param).is_empty()
        || body["kind"] != "CompoundStmt"
        || t.bind.ownership.as_deref() != Some("definition")
        || !t.bind.template_context.is_empty()
        || !t.bind.template_parameters.is_empty()
        || t.is_pure
        || !t.antt_decls.is_empty()
        || q.ref_qualifier != "none"
        || q.is_const
        || q.is_static
        || t.stub.return_type != "void"
        || receiver.name != "self"
        || receiver.is_const
        || !receiver.is_ref
        || arg.name != name
        || arg.is_ref
        || matches!(name, "self" | "result" | "exception")
        || t.clauses.len() != 4
        || !matches!(t.requires().as_slice(),[c] if c.text=="true")
        || !matches!(t.throws().as_slice(),[c] if c.text=="false")
        || !matches!(t.modifies().as_slice(),[c] if c.text==format!("self.{field}"))
        || !matches!(t.ensures().as_slice(),[c] if c.text==format!("self.{field} == {name}"))
    {
        return None;
    }
    let set = only(body, "BinaryOperator")?;
    let [member, read] = children(set) else {
        return None;
    };
    let reference = only(read, "DeclRefExpr")?;
    if set["opcode"] != "="
        || ty(set)? != scalar
        || member["kind"] != "MemberExpr"
        || read["kind"] != "ImplicitCastExpr"
        || read["castKind"] != "LValueToRValue"
        || ty(read)? != scalar
        || reference["referencedDecl"]["id"] != param["id"]
        || reference["referencedDecl"]["kind"] != "ParmVarDecl"
    {
        return None;
    }
    Some(member)
}

/// Bind a single field read or write to its declaration in the same record.
pub(super) fn scalar(
    spec: &super::Method,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::Field> {
    let (receiver, method) = t.qualified_name.rsplit_once("::")?;
    let class = receiver.rsplit("::").next()?;
    if t.status != contracts_schema::AnnotationStatus::Ready {
        return None;
    }
    let sig = &t.bind.canonical_signature;
    let (ret, suffix, write) = if let Some(set) = sig.strip_prefix("void (") {
        let (param, suffix) = set.split_once(')')?;
        if !matches!(
            (t.bind.qualifiers.exception_specification, suffix),
            (0, "") | (4, " noexcept")
        ) {
            return None;
        }
        (param, suffix, true)
    } else {
        if !crate::members::read_contract(t, &spec.field, spec.guard.as_deref()) {
            return None;
        }
        let (ret, suffix) = sig.split_once(" ()")?;
        (ret, suffix, false)
    };
    let (bits, signed) = match ret {
        "bool" | "unsigned char" => (8, false),
        "signed char" | "char" => (8, true),
        "unsigned short" => (16, false),
        "short" => (16, true),
        "unsigned int" => (32, false),
        "int" => (32, true),
        "unsigned long" | "unsigned long long" => (64, false),
        "long" | "long long" => (64, true),
        _ => return None,
    };
    let boolean = ret == "bool";
    let owner = &t.bind.owner;
    let record = unique(roots.iter().filter(|n| {
        n["kind"] == "CXXRecordDecl" && n["name"] == class && n["completeDefinition"] == true
    }))?;
    if owner.column.is_none() || owner.offset.is_none() || record["tagUsed"] == "union" {
        return None;
    }
    let path = path.to_str()?;
    let matches = |n: &Value| {
        n["kind"] == "CXXMethodDecl"
            && n["name"] == method
            && n["loc"]["line"] == owner.line
            && n["loc"]["col"].as_u64() == owner.column
            && n["loc"]["offset"].as_u64() == owner.offset
    };
    // The class filter emits out-of-line methods as independent AST roots.
    // In-class methods must be in the translation unit itself.
    let outside = roots.iter().filter(|n| {
        matches(n) && n["loc"]["file"] == path && n["parentDeclContextId"] == record["id"]
    });
    let inside = children(record).iter().filter(|n| {
        matches(n)
            && record["loc"]["file"] == path
            && n["loc"]["file"].as_str().is_none_or(|file| file == path)
    });
    let definition = unique(outside.chain(inside))?;
    let inline = definition.get("parentDeclContextId").is_none();
    let decl = if !inline {
        let prev = unique(children(record).iter().filter(|d| {
            d["kind"] == "CXXMethodDecl"
                && d["id"] == definition["previousDecl"]
                && d["name"] == method
        }))?;
        if !write && children(prev).iter().any(|n| n["kind"] != "FullComment") {
            return None;
        }
        prev
    } else {
        definition
    };
    let field = unique(
        children(record)
            .iter()
            .filter(|d| d["kind"] == "FieldDecl" && d["name"] == spec.field),
    )?;
    let symbol = definition["mangledName"].as_str()?;
    let spelling = field["type"]["qualType"].as_str()?;
    let member = if write {
        if spec.guard.is_some() || inline || ty(definition)? != format!("void ({spelling}){suffix}")
        {
            return None;
        }
        setter(t, &spec.field, definition, decl, ret)?
    } else {
        let body = unique(
            children(definition)
                .iter()
                .filter(|n| n["kind"] != "FullComment"),
        )?;
        let read = only(only(body, "ReturnStmt")?, "ImplicitCastExpr")?;
        if body["kind"] != "CompoundStmt"
            || ty(definition)? != format!("{spelling} (){suffix}")
            || read["castKind"] != "LValueToRValue"
            || ty(read)? != ty(field)?
        {
            return None;
        }
        only(read, "MemberExpr")?
    };
    let this = only(member, "CXXThisExpr")?;
    let cv = if t.bind.qualifiers.is_const {
        "const "
    } else {
        ""
    };
    if decl["mangledName"] != symbol
        || decl["virtual"] == true
        || decl["storageClass"] == "static"
        || decl["isImplicit"] == true
        || decl["type"] != definition["type"]
        || field["isBitfield"] == true
        || field["mutable"] == true
        || ty(field)? != ret
        || member["referencedMemberDecl"] != field["id"]
        || member["isArrow"] != true
        || member["name"] != spec.field
        || ty(member)? != format!("{cv}{}", ty(field)?)
        || ty(this)? != format!("{cv}{receiver} *")
    {
        return None;
    }
    Some(contracts_exec::scalar_projection::Field {
        symbol: symbol.into(),
        receiver: receiver.into(),
        name: spec.field.clone(),
        spelling: spelling.into(),
        boolean,
        bits,
        signed,
        inline,
        write,
    })
}
