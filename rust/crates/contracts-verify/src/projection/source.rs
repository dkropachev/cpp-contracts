use super::{DirectProjection, DirectSpec, NullableSpec, Projection};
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
pub fn extract(
    spec: &NullableSpec,
    t: &TargetBlock,
    path: &Path,
    ast: &[u8],
) -> Option<Projection> {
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

fn scalar_width_and_bool(ret_ty: &str) -> Option<(u32, bool)> {
    match ret_ty {
        "bool" => Some((8, true)),
        "unsigned char" | "signed char" | "char" => Some((8, false)),
        "unsigned short" | "short" => Some((16, false)),
        "unsigned int" | "int" => Some((32, false)),
        "unsigned long" | "long" | "unsigned long long" | "long long" => Some((64, false)),
        _ => None,
    }
}

fn parse_ast_roots(ast: &[u8]) -> Option<Vec<Value>> {
    const MAX_NESTING: usize = 256;
    let mut depth = 0usize;
    let mut peak = 0usize;
    let mut quoted = false;
    let mut escaped = false;
    for &byte in ast {
        match byte {
            _ if escaped => escaped = false,
            b'\\' if quoted => escaped = true,
            b'"' => quoted = !quoted,
            _ if quoted => (),
            b'{' | b'[' => {
                depth += 1;
                if depth > MAX_NESTING {
                    return None;
                }
                peak = peak.max(depth);
            }
            b'}' | b']' => {
                depth = depth.checked_sub(1)?;
            }
            _ => (),
        }
    }
    if depth != 0 {
        return None;
    }
    let parse = || -> Option<Vec<Value>> {
        let mut de = serde_json::Deserializer::from_slice(ast);
        de.disable_recursion_limit();
        de.into_iter::<Value>().collect::<Result<Vec<_>, _>>().ok()
    };
    if peak < 100 {
        return parse();
    }
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, parse)
            .ok()?
            .join()
            .ok()?
    })
}

pub fn extract_direct(
    spec: &DirectSpec,
    t: &TargetBlock,
    path: &Path,
    ast: &[u8],
) -> Option<DirectProjection> {
    let (receiver, method) = t.qualified_name.rsplit_once("::")?;
    let (_, class) = receiver.rsplit_once("::")?;
    let (result_ty, suffix) = t.bind.canonical_signature.split_once(" ()")?;
    let (bits, is_bool) = scalar_width_and_bool(result_ty)?;
    if bits != spec.bits {
        return None;
    }
    let q = &t.bind.qualifiers;
    let sig_ok = matches!(
        (q.is_const, q.exception_specification, suffix),
        (false, 0, "")
            | (true, 0, " const")
            | (false, 4, " noexcept")
            | (true, 4, " const noexcept")
    );
    let owner = &t.bind.owner;
    if !sig_ok
        || !t.is_pure
        || t.clauses.len() != 4
        || !t.antt_decls.is_empty()
        || t.status != contracts_schema::AnnotationStatus::Ready
        || t.bind.ownership.as_deref() != Some("definition")
        || q.is_static
        || q.ref_qualifier != "none"
        || !t.bind.template_context.is_empty()
        || !t.bind.template_parameters.is_empty()
        || !matches!(t.requires().as_slice(), [c] if c.text == "true")
        || !matches!(t.throws().as_slice(), [c] if c.text == "false")
        || !matches!(t.modifies().as_slice(), [c] if c.text == "nothing")
        || !matches!(t.ensures().as_slice(), [c] if c.text == format!("result == self.{}", spec.field))
    {
        return None;
    }
    let roots = parse_ast_roots(ast)?;
    let cls = unique(roots.iter().filter(|d| {
        d["kind"] == "CXXRecordDecl"
            && d["completeDefinition"] == true
            && d["name"] == class
            && d["tagUsed"] != "union"
    }))?;
    let field = unique(
        children(cls)
            .iter()
            .filter(|n| n["kind"] == "FieldDecl" && n["name"] == spec.field),
    )?;
    if field["isBitfield"] == true
        || ty(field)?.contains("volatile")
        || ty(field)?.trim_start_matches("const ") != result_ty
    {
        return None;
    }
    let path_str = path.to_str().unwrap_or_default();
    let matches_loc = |n: &Value| {
        n["kind"] == "CXXMethodDecl"
            && n["name"] == method
            && n["loc"]["offset"] == owner.offset.unwrap_or(u64::MAX)
            && n["loc"]["line"] == owner.line
            && n["loc"]["col"] == owner.column.unwrap_or(u64::MAX)
    };
    let out_of_line = unique(roots.iter().filter(|n| {
        n["loc"]["file"] == path_str && matches_loc(n) && n["parentDeclContextId"] == cls["id"]
    }));
    let definition = if let Some(def) = out_of_line {
        let previous = unique(
            children(cls)
                .iter()
                .filter(|n| n["id"] == def["previousDecl"] && n["kind"] == "CXXMethodDecl"),
        )?;
        if previous["mangledName"] != def["mangledName"]
            || previous["virtual"] == true
            || previous["storageClass"] == "static"
            || children(previous)
                .iter()
                .any(|c| c["kind"] != "FullComment")
        {
            return None;
        }
        def
    } else {
        if cls["loc"]["file"].as_str() != Some(path_str) {
            return None;
        }
        let inline_def = unique(children(cls).iter().filter(|n| matches_loc(n)))?;
        if inline_def["virtual"] == true
            || inline_def["isImplicit"] == true
            || inline_def["storageClass"] == "static"
        {
            return None;
        }
        inline_def
    };
    let symbol = definition["mangledName"].as_str()?;
    if symbol.is_empty() {
        return None;
    }
    let body_nodes: Vec<_> = children(definition)
        .iter()
        .filter(|c| c["kind"] != "FullComment")
        .collect();
    let [body] = body_nodes.as_slice() else {
        return None;
    };
    if body["kind"] != "CompoundStmt" {
        return None;
    }
    let ret = only(body, "ReturnStmt")?;
    let load = only(ret, "ImplicitCastExpr")?;
    if load["castKind"] != "LValueToRValue" || ty(load)? != result_ty {
        return None;
    }
    let member = only(load, "MemberExpr")?;
    let this = only(member, "CXXThisExpr")?;
    let expected_this = if q.is_const {
        format!("const {receiver} *")
    } else {
        format!("{receiver} *")
    };
    if member["referencedMemberDecl"] != field["id"]
        || member["isArrow"] != true
        || ty(member)?.contains("volatile")
        || ty(member)?.trim_start_matches("const ") != result_ty
        || ty(this)? != expected_this
    {
        return None;
    }
    Some(DirectProjection {
        symbol: symbol.into(),
        receiver: receiver.into(),
        field: spec.field.clone(),
        bits,
        is_bool,
    })
}
