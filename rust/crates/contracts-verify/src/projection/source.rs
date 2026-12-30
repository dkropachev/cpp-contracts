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

/// Bind a method to its declaration in the same record.
struct Definition<'a> {
    record: &'a Value,
    definition: &'a Value,
    decl: &'a Value,
    inline: bool,
}

fn resolve<'a>(t: &TargetBlock, path: &Path, roots: &'a [Value]) -> Option<Definition<'a>> {
    let (receiver, method) = t.qualified_name.rsplit_once("::")?;
    let class = receiver.rsplit("::").next()?;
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
    // In-class methods must be in their bound source file, including a header.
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
        if !t.bind.canonical_signature.starts_with("void (")
            && children(prev).iter().any(|n| !method_annotation(n))
        {
            return None;
        }
        prev
    } else {
        definition
    };
    Some(Definition {
        record,
        definition,
        decl,
        inline,
    })
}

// Only the selected implementation is proved. Virtual dispatch and thunks
// require separate call-site evidence. Attributes that can affect evaluation
// or code generation are not ignored.
fn method_annotation(n: &Value) -> bool {
    matches!(
        n["kind"].as_str(),
        Some("FullComment" | "OverrideAttr" | "FinalAttr")
    )
}
fn read_body(definition: &Value) -> Option<&Value> {
    let body = unique(
        children(definition)
            .iter()
            .filter(|n| !method_annotation(n)),
    )?;
    (body["kind"] == "CompoundStmt").then_some(body)
}

pub(super) fn pair(
    spec: &super::PairSpec,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<(
    contracts_exec::scalar_projection::pair::Pair,
    contracts_frontend_cpp::members::Predicate,
    String,
)> {
    use contracts_frontend_cpp::members::{lower, Member, Read};
    let Definition {
        record,
        definition,
        inline,
        ..
    } = resolve(t, path, roots)?;
    let (receiver, _) = t.qualified_name.rsplit_once("::")?;
    let signature = &t.bind.canonical_signature;
    if !inline
        || t.status != contracts_schema::AnnotationStatus::Ready
        || !signature.starts_with("bool ()")
        || ty(definition)? != signature
        || definition["storageClass"] == "static"
        || definition["isImplicit"] == true
        || spec.fields[0] == spec.fields[1]
    {
        return None;
    }
    let mut fields = Vec::new();
    for name in &spec.fields {
        let field = unique(
            children(record)
                .iter()
                .filter(|d| d["kind"] == "FieldDecl" && d["name"] == *name),
        )?;
        if ty(field)? != "bool" || field["isBitfield"] == true || field["mutable"] == true {
            return None;
        }
        fields.push((name.as_str(), field["id"].as_str()?));
    }
    // Do not infer receiver identity from spelling. Check each actual
    // member reference in the same AST against its direct declaration.
    fn direct(n: &Value, fields: &[(&str, &str)], this_ty: &str) -> bool {
        if n["kind"] == "MemberExpr" {
            return fields
                .iter()
                .any(|&(name, id)| n["name"] == name && n["referencedMemberDecl"] == id)
                && n["isArrow"] == true
                && only(n, "CXXThisExpr").and_then(ty) == Some(this_ty);
        }
        children(n).iter().all(|c| direct(c, fields, this_ty))
    }
    let cv = if t.bind.qualifiers.is_const {
        "const "
    } else {
        ""
    };
    if !direct(
        read_body(definition)?,
        &fields,
        &format!("{cv}{receiver} *"),
    ) {
        return None;
    }
    let Member::Getter(Read::Predicate(predicate)) = lower(t, definition)? else {
        return None;
    };
    let ensures = t.ensures();
    let [post] = ensures.as_slice() else {
        return None;
    };
    if !crate::members::getter_contract(t, &post.text, None) {
        return None;
    }
    Some((
        contracts_exec::scalar_projection::pair::Pair {
            receiver: receiver.to_owned(),
            symbol: definition["mangledName"].as_str()?.to_owned(),
            fields: spec.fields.clone(),
            table: spec.truth_table,
        },
        predicate,
        post.text.clone(),
    ))
}

fn method_symbol(t: &TargetBlock, definition: &Value) -> Option<String> {
    // An empty or constant method has no CXXThisExpr to identify its receiver. Match the entire
    // Itanium name, since Clang's AST dump filter also matches substrings.
    let mut symbol = if t.bind.qualifiers.is_const {
        "_ZNK"
    } else {
        "_ZN"
    }
    .to_owned();
    for name in t.qualified_name.split("::") {
        let name = if name == "(anonymous)" {
            "_GLOBAL__N_1"
        } else {
            name
        };
        if name.is_empty() || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') {
            return None;
        }
        symbol.push_str(&format!("{}{name}", name.len()));
    }
    symbol.push_str("Ev");
    if definition["mangledName"] != symbol {
        return None;
    }
    Some(symbol)
}

fn free_definition<'a>(t: &TargetBlock, path: &Path, roots: &'a [Value]) -> Option<&'a Value> {
    let owner = &t.bind.owner;
    let (_, name) = t.qualified_name.rsplit_once("::")?;
    owner.column?;
    owner.offset?;
    let file = path.to_str()?;
    let decl = unique(roots.iter().filter(|n| {
        n["kind"] == "FunctionDecl"
            && n["name"] == name
            && n["loc"]["file"] == file
            && n["loc"]["line"] == owner.line
            && n["loc"]["col"].as_u64() == owner.column
            && n["loc"]["offset"].as_u64() == owner.offset
    }))?;
    if decl.get("storageClass").is_some()
        || decl["inline"] == true
        || decl["isImplicit"] == true
        || decl["variadic"] == true
    {
        return None;
    }
    Some(decl)
}

pub(super) fn arguments(
    spec: &super::arguments::Spec,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::arguments::Function> {
    use contracts_exec::scalar_projection::arguments::{Function, Parameter};
    use contracts_frontend_cpp::members::Member;
    let q = &t.bind.qualifiers;
    let owner = &t.bind.owner;
    let definition = if q.is_static {
        let d = resolve(t, path, roots)?;
        if !d.inline || d.definition["storageClass"] != "static" {
            return None;
        }
        d.definition
    } else {
        free_definition(t, path, roots)?
    };
    let suffix = match q.exception_specification {
        0 => "",
        4 => " noexcept",
        _ => return None,
    };
    if t.status != contracts_schema::AnnotationStatus::Ready
        || owner.column.is_none()
        || owner.offset.is_none()
        || q.is_const
        || definition["isImplicit"] == true
        || definition["variadic"] == true
        || t.stub.return_type != "void"
        || !t.antt_decls.is_empty()
        || t.stub.params.len() != spec.preserves_arguments.len()
    {
        return None;
    }
    let params: Vec<_> = t
        .bind
        .canonical_signature
        .strip_suffix(suffix)?
        .strip_prefix("void (")?
        .strip_suffix(')')?
        .split(", ")
        .collect();
    let parts: Vec<_> = children(definition)
        .iter()
        .filter(|v| v["kind"] != "FullComment")
        .collect();
    let (body, nodes) = parts.split_last()?;
    if body["kind"] != "CompoundStmt"
        || !children(body).is_empty()
        || nodes.len() != params.len()
        || nodes.len() != t.stub.params.len()
    {
        return None;
    }
    let mut parameters = Vec::new();
    let mut types = Vec::new();
    for (i, (n, canonical)) in nodes.iter().zip(params).enumerate() {
        let arg = &spec.preserves_arguments[i];
        let spelling = n["type"]["qualType"].as_str()?;
        let raw = spelling.strip_prefix("const ").unwrap_or(spelling);
        let qualified = canonical.strip_prefix("const ").unwrap_or(canonical);
        let inferred = format!("arg{i}");
        if n["kind"] != "ParmVarDecl"
            || !children(n).is_empty()
            || n.get("init").is_some()
            || n["name"].as_str().unwrap_or(&inferred) != arg
            || matches!(arg.as_str(), "self" | "result" | "exception")
            || t.stub.params[i].name != *arg
            || canonical.starts_with("const ") != spelling.starts_with("const ")
            || !(qualified == raw || qualified.ends_with(&format!("::{raw}")))
        {
            return None;
        }
        parameters.push(Parameter {
            name: arg.clone(),
            ty: canonical.to_owned(),
        });
        types.push(spelling);
    }
    let symbol = super::arguments::symbol(&t.qualified_name, &parameters)?;
    let post = parameters
        .iter()
        .map(|p| format!("{} == old({})", p.name, p.name))
        .collect::<Vec<_>>()
        .join(" && ");
    let eq = crate::members::equation(&Member::NoOp, &post)?;
    if definition["mangledName"] != symbol
        || definition["type"]["qualType"] != format!("void ({}){suffix}", types.join(", "))
        || !matches!(t.ensures().as_slice(), [c] if c.text == post)
        || !crate::members::pure_source_contract(t, &Member::NoOp, &eq)
    {
        return None;
    }
    Some(Function {
        symbol,
        static_method: q.is_static,
        parameters,
    })
}

pub(super) fn empty(
    spec: &super::EmptySpec,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::Empty> {
    use contracts_exec::scalar_projection::arguments::Parameter;
    use contracts_frontend_cpp::members::Member;
    let Definition {
        record,
        definition,
        inline,
        decl,
    } = resolve(t, path, roots)?;
    let (receiver, _) = t.qualified_name.rsplit_once("::")?;
    let q = &t.bind.qualifiers;
    let signature = t.bind.canonical_signature.as_str();
    if t.status != contracts_schema::AnnotationStatus::Ready
        || q.is_static
        || definition["storageClass"] == "static"
        || decl["storageClass"] == "static"
        || definition["isImplicit"] == true
        || decl["mangledName"] != definition["mangledName"]
        || ty(decl)? != ty(definition)?
    {
        return None;
    }
    let preserves = &spec.preserves;
    let clauses = t.ensures();
    let post = match clauses.as_slice() {
        posts if spec.entry_conditions.is_empty() && inline && !posts.is_empty() => {
            posts.iter().map(|p| p.text.as_str()).collect::<Vec<_>>().join(" && ")
        },
        [_, post]
            if !spec.entry_conditions.is_empty()
                && !t.antt_decls.is_empty()
                && t.requires()
                    .iter()
                    .map(|c| &c.text)
                    .eq(&spec.entry_conditions) =>
        {
            post.text.clone()
        }
        _ => return None,
    };
    let eq = crate::members::equation(&Member::NoOp, &post)?;
    if !crate::members::pure_source_contract(t, &Member::NoOp, &eq) || &eq.fields != preserves {
        return None;
    }
    let nodes: Vec<_> = children(definition)
        .iter()
        .filter(|n| !method_annotation(n))
        .collect();
    let (body, params) = nodes.split_last()?;
    if body["kind"] != "CompoundStmt" || !children(body).is_empty() {
        return None;
    }
    let (symbol, parameter) = match params {
        [] => {
            if ty(definition)? != signature
                || (!inline && !children(decl).iter().all(method_annotation))
                || !matches!(
                    (q.is_const, q.exception_specification, signature),
                    (false, 0, "void ()")
                        | (true, 0, "void () const")
                        | (false, 4, "void () noexcept")
                        | (true, 4, "void () const noexcept")
                )
            {
                return None;
            }
            (method_symbol(t, definition)?, None)
        }
        [arg] if !inline && !spec.entry_conditions.is_empty() => {
            let [prev] = children(decl) else {
                return None;
            };
            let (canonical, suffix) = signature.strip_prefix("void (")?.split_once(')')?;
            let spelling = ty(arg)?;
            let name = arg["name"].as_str()?;
            let parameter = Parameter {
                name: name.to_owned(),
                ty: canonical.to_owned(),
            };
            let symbol =
                super::arguments::symbol(&t.qualified_name, std::slice::from_ref(&parameter))?;
            if !canonical.ends_with(" &")
                || canonical.contains("const ")
                || !(canonical == spelling || canonical.ends_with(&format!("::{spelling}")))
                || !super::arguments::ident(name)
                || name != t.stub.params.get(1)?.name
                || [*arg, prev].iter().any(|n| {
                    n["kind"] != "ParmVarDecl" || n.get("init").is_some() || !children(n).is_empty()
                })
                || ty(prev)? != spelling
                || ty(definition)? != format!("void ({spelling}){suffix}")
                || definition["mangledName"] != symbol
            {
                return None;
            }
            (symbol, Some(parameter))
        }
        _ => return None,
    };
    // The empty frame equation is valid for all slots. Require each
    // named slot to be a real direct member of this class nonetheless.
    for name in preserves {
        let field = unique(
            children(record)
                .iter()
                .filter(|d| d["kind"] == "FieldDecl" && d["name"] == *name),
        )?;
        if ty(field)?.contains("volatile")
            || ty(field)?.contains('&')
            || field["isBitfield"] == true
        {
            return None;
        }
    }
    Some(contracts_exec::scalar_projection::Empty {
        symbol,
        parameter,
        inline,
        entry_conditions: spec.entry_conditions.clone(),
        receiver: receiver.to_owned(),
        preserves: preserves.to_owned(),
    })
}

pub(super) fn constant(
    expected: bool,
    guards: &[String],
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::Constant> {
    let Definition {
        definition, inline, ..
    } = resolve(t, path, roots)?;
    let (receiver, _) = t.qualified_name.rsplit_once("::")?;
    let signature = &t.bind.canonical_signature;
    let post = match (expected, t.ensures().as_slice()) {
        (false, [p]) if p.text == "!result" => "!result",
        (true, [p]) if p.text == "result" => "result",
        (false, _) => "result == false",
        (true, _) => "result == true",
    };
    if !inline
        || t.status != contracts_schema::AnnotationStatus::Ready
        || !signature.starts_with("bool ()")
        || ty(definition)? != signature
        || definition["storageClass"] == "static"
        || definition["isImplicit"] == true
        || !crate::members::bool_constant_contract(
            t, post, &guards.iter().map(String::as_str).collect::<Vec<_>>(),
        )
    {
        return None;
    }
    let literal = only(
        only(read_body(definition)?, "ReturnStmt")?,
        "CXXBoolLiteralExpr",
    )?;
    if literal["value"] != expected || ty(literal)? != "bool" || !children(literal).is_empty() {
        return None;
    }
    let symbol = method_symbol(t, definition)?;
    Some(contracts_exec::scalar_projection::Constant {
        symbol,
        receiver: receiver.to_owned(),
        value: expected,
    })
}

// Clang's JSON can omit qualification of both the result and the field.
// Check their resolved type in the exact preprocessed translation unit.
// Only simple identifiers may enter the generated, unevaluated assertions.
pub(super) fn stored(
    spec: &super::Method,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
    layout: &str,
    checks: &mut String,
) -> Option<contracts_exec::scalar_projection::Field> {
    use contracts_exec::scalar_projection::{word_layout, Field};
    let result = spec.value_type.as_deref()?;
    let pointer = result.ends_with(" *");
    let is_const = t.bind.qualifiers.is_const;
    let cv = if is_const { "const " } else { "" };
    let name = result.strip_suffix(" *").unwrap_or(result);
    let (receiver, method) = t.qualified_name.rsplit_once("::")?;
    let valid = |s: &str| {
        !s.is_empty()
            && !s.as_bytes()[0].is_ascii_digit()
            && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    };
    if !name.split("::").all(valid)
        || !receiver.split("::").all(valid)
        || !valid(method)
        || !valid(&spec.field)
        || t.status != contracts_schema::AnnotationStatus::Ready
        || (!pointer && !is_const)
        || (pointer
            && !matches!(t.stub.params.as_slice(), [p]
            if p.name == "self" && p.is_ref && p.is_const == is_const))
    {
        return None;
    }
    let separator = if pointer { "" } else { " " };
    let suffix = t
        .bind
        .canonical_signature
        .strip_prefix(result)?
        .strip_prefix(separator)?
        .strip_prefix("()")?;
    if !crate::members::pure_getter(
        t,
        &format!("result == self.{}", spec.field),
        spec.guard.as_deref(),
        suffix,
    ) {
        return None;
    }
    let Definition {
        record,
        definition,
        decl,
        inline,
    } = resolve(t, path, roots)?;
    let symbol = method_symbol(t, definition)?;
    let field = unique(
        children(record)
            .iter()
            .filter(|n| n["kind"] == "FieldDecl" && n["name"] == spec.field),
    )?;
    let spelled = field["type"]["qualType"].as_str()?;
    let short = result.rsplit("::").next()?;
    if (inline && !pointer)
        || decl["mangledName"] != symbol
        || decl["type"] != definition["type"]
        || (!pointer && decl["virtual"] == true)
        || decl["pure"] == true
        || decl["storageClass"] == "static"
        || decl["isImplicit"] == true
        || definition["isImplicit"] == true
        || field["isBitfield"] == true
        || field["mutable"] == true
        || (spelled != result && spelled != short)
        || definition["type"]["qualType"] != format!("{spelled}{separator}(){suffix}")
    {
        return None;
    }
    let stmt = only(read_body(definition)?, "ReturnStmt")?;
    let (member, spelling, bits, member_ty) = if pointer {
        let read = only(stmt, "ImplicitCastExpr")?;
        if read["castKind"] != "LValueToRValue" || read["type"]["qualType"] != spelled {
            return None;
        }
        (
            only(read, "MemberExpr")?,
            spelled.to_owned(),
            64,
            if is_const {
                format!("{spelled}const")
            } else {
                spelled.to_owned()
            },
        )
    } else {
        let copy = only(stmt, "CXXConstructExpr")?;
        if copy["type"]["qualType"] != spelled
            || copy["constructionKind"] != "complete"
            || copy["ctorType"]["qualType"] != format!("void (const {spelled} &) noexcept")
        {
            return None;
        }
        let (spelling, bits) = word_layout(layout, result).ok()?;
        (
            only(copy, "MemberExpr")?,
            spelling,
            bits,
            format!("const {spelled}"),
        )
    };
    let this = only(member, "CXXThisExpr")?;
    if member["referencedMemberDecl"] != field["id"]
        || field["id"].as_str()?.is_empty()
        || member["name"] != spec.field
        || member["isArrow"] != true
        || member["type"]["qualType"] != member_ty
        || ty(this)? != format!("{cv}{receiver} *")
    {
        return None;
    }
    checks.push_str(&format!(
        "\nstatic_assert(__is_same(decltype((({cv}::{receiver}*)nullptr)->{method}()), ::{result}));\n"
    ));
    if !pointer {
        checks.push_str(&format!(
            "static_assert(__is_trivially_constructible(::{name}, const ::{name} &));\n\
             static_assert(__is_trivially_destructible(::{name}));\n\
             static_assert(__is_trivially_copyable(::{name}));\n\
             static_assert(__is_standard_layout(::{name}));\n\
             static_assert(__has_unique_object_representations(::{name}));\n\
             static_assert(sizeof(::{name}) == {});\n",
            bits / 8
        ));
    }
    Some(Field {
        symbol,
        receiver: receiver.to_owned(),
        name: spec.field.clone(),
        spelling,
        value_type: Some(result.to_owned()),
        nested_record: None,
        boolean: false,
        bits,
        signed: false,
        inline,
        local_file: None,
        write: false,
    })
}

// Clang spells a function-local record without any enclosing scopes in
// both the this expression and the layout dump. Require the entire local
// name, including the enclosing no-argument function, in the Itanium ABI.
pub(super) fn local_method(name: &str, is_const: bool) -> Option<(&str, String)> {
    let (receiver, method) = name.rsplit_once("::")?;
    let (function, record) = receiver.rsplit_once("::")?;
    let encode = |name: &str| {
        (!name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
            .then(|| format!("{}{name}", name.len()))
    };
    let mut symbol = String::from("_ZZ");
    if function.contains("::") {
        symbol.push('N');
        for part in function.split("::") {
            symbol.push_str(&encode(part)?);
        }
        symbol.push('E');
    } else {
        symbol.push_str(&encode(function)?);
    }
    symbol.push_str("vEN");
    if is_const {
        symbol.push('K');
    }
    symbol.push_str(&encode(record)?);
    symbol.push_str(&encode(method)?);
    symbol.push_str("Ev");
    Some((record, symbol))
}

// Check the exact widening cast and both non-volatile lvalues. The
// layout check independently resolves both direct members and rejects
// bitfields and union storage.
fn nested_unsigned(
    spec: &super::Method,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::Field> {
    let (outer, inner) = spec.field.split_once('.')?;
    let (receiver, _) = t.qualified_name.rsplit_once("::")?;
    let (ret, suffix) = t.bind.canonical_signature.split_once(" ()")?;
    let post = format!("result == self.{}", spec.field);
    if !matches!(ret, "unsigned long" | "unsigned long long")
        || !t.bind.qualifiers.is_const
        || !crate::members::getter_contract(t, &post, spec.guard.as_deref())
    {
        return None;
    }
    let Definition {
        record,
        definition,
        inline,
        ..
    } = resolve(t, path, roots)?;
    let field = unique(
        children(record)
            .iter()
            .filter(|n| n["kind"] == "FieldDecl" && n["name"] == outer),
    )?;
    let record_type = ty(field)?;
    let qualified = if record_type.contains("::") {
        record_type.to_owned()
    } else {
        format!("{}::{record_type}", receiver.rsplit_once("::")?.0)
    };
    let cast = only(
        only(read_body(definition)?, "ReturnStmt")?,
        "ImplicitCastExpr",
    )?;
    let load = only(cast, "ImplicitCastExpr")?;
    let leaf = only(load, "MemberExpr")?;
    let base = only(leaf, "MemberExpr")?;
    let this = only(base, "CXXThisExpr")?;
    let spelled = cast["type"]["qualType"].as_str()?;
    if !inline
        || definition["storageClass"] == "static"
        || definition["isImplicit"] == true
        || ty(definition)? != format!("{spelled} (){suffix}")
        || cast["castKind"] != "IntegralCast"
        || ty(cast)? != ret
        || load["castKind"] != "LValueToRValue"
        || ty(load)? != "unsigned int"
        || leaf["isArrow"] != false
        || leaf["name"] != inner
        || ty(leaf)? != "const unsigned int"
        || leaf["referencedMemberDecl"].as_str()?.is_empty()
        || field["mutable"] == true
        || field["isBitfield"] == true
        || base["isArrow"] != true
        || base["name"] != outer
        || base["referencedMemberDecl"].as_str()? != field["id"].as_str()?
        || ty(base)? != format!("const {record_type}")
        || ty(this)? != format!("const {receiver} *")
    {
        return None;
    }
    Some(contracts_exec::scalar_projection::Field {
        name: spec.field.clone(),
        receiver: receiver.to_owned(),
        symbol: method_symbol(t, definition)?,
        spelling: "unsigned int".into(),
        nested_record: Some(qualified),
        value_type: None,
        local_file: None,
        bits: 32,
        inline,
        signed: false,
        boolean: false,
        write: false,
    })
}

pub(super) fn scalar(
    spec: &super::Method,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
    function_local: bool,
) -> Option<contracts_exec::scalar_projection::Field> {
    let (receiver, _) = t.qualified_name.rsplit_once("::")?;
    if t.status != contracts_schema::AnnotationStatus::Ready {
        return None;
    }
    if spec.field.contains('.') && !function_local {
        return nested_unsigned(spec, t, path, roots);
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
    let Definition {
        record,
        definition,
        decl,
        inline,
    } = resolve(t, path, roots)?;
    let local_file = if function_local || receiver.split("::").any(|s| s == "(anonymous)") {
        if !inline || write {
            return None;
        }
        if !function_local {
            method_symbol(t, definition)?;
        }
        Some(path.file_name()?.to_str()?.to_owned())
    } else {
        None
    };
    let receiver = if function_local {
        let (record, symbol) = local_method(&t.qualified_name, t.bind.qualifiers.is_const)?;
        if definition["mangledName"] != symbol {
            return None;
        }
        record.to_owned()
    } else {
        receiver.replace("(anonymous)::", "(anonymous namespace)::")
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
        let body = read_body(definition)?;
        let read = only(only(body, "ReturnStmt")?, "ImplicitCastExpr")?;
        let result_spelling = spelling.strip_prefix("const ").unwrap_or(spelling);
        if ty(definition)? != format!("{result_spelling} (){suffix}")
            || read["castKind"] != "LValueToRValue"
            || ty(read)? != ret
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
    let field_cv = if !write && ty(field)? == format!("const {ret}") {
        "const "
    } else {
        ""
    };
    let member_cv = if cv.is_empty() { field_cv } else { cv };
    if decl["mangledName"] != symbol
        || (decl["virtual"] == true && (write || !inline))
        || decl["storageClass"] == "static"
        || decl["isImplicit"] == true
        || decl["type"] != definition["type"]
        || field["isBitfield"] == true
        || field["mutable"] == true
        || ty(field)? != format!("{field_cv}{ret}")
        || member["referencedMemberDecl"] != field["id"]
        || member["isArrow"] != true
        || member["name"] != spec.field
        || ty(member)? != format!("{member_cv}{ret}")
        || ty(this)? != format!("{cv}{receiver} *")
    {
        return None;
    }
    Some(contracts_exec::scalar_projection::Field {
        symbol: symbol.into(),
        receiver,
        local_file,
        name: spec.field.clone(),
        spelling: spelling.into(),
        value_type: None,
        nested_record: None,
        boolean,
        bits,
        signed,
        inline,
        write,
    })
}

fn parameter_reference(
    name: &str,
    parameter: &str,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::reference::Reference> {
    use contracts_exec::scalar_projection::{arguments::Parameter, reference::Reference};
    use contracts_frontend_cpp::members::{Member, Read};
    let q = &t.bind.qualifiers;
    let suffix = match q.exception_specification {
        0 => "",
        4 => " noexcept",
        _ => return None,
    };
    let (result, input) = t
        .bind
        .canonical_signature
        .strip_suffix(suffix)?
        .strip_suffix(')')?
        .split_once(" &(")?;
    let cv = if input.starts_with("const ") {
        "const "
    } else {
        ""
    };
    let receiver = input.strip_prefix(cv)?.strip_suffix(" &")?;
    let referent = result.strip_prefix(cv)?;
    let [stub] = t.stub.params.as_slice() else {
        return None;
    };
    if !super::arguments::ident(name)
        || !super::arguments::ident(parameter)
        || matches!(parameter, "self" | "result" | "exception")
        || stub.name != parameter
        || t.stub.return_type == "void"
        || t.status != contracts_schema::AnnotationStatus::Ready
        || q.is_static
        || q.is_const
        || !t.is_pure
        || referent.is_empty()
        || referent.contains(['*', '&', '[', ']', '(', ')'])
        || referent.starts_with("const ")
        || referent.contains("volatile")
    {
        return None;
    }
    let definition = free_definition(t, path, roots)?;
    let [arg, body] = children(definition) else {
        return None;
    };
    let member = only(only(body, "ReturnStmt")?, "MemberExpr")?;
    let base = only(member, "DeclRefExpr")?;
    let decl = &base["referencedDecl"];
    let spelling = member["type"]["qualType"].as_str()?.strip_prefix(cv)?;
    let input_spelling = arg["type"]["qualType"].as_str()?;
    let record = input_spelling.strip_prefix(cv)?.strip_suffix(" &")?;
    if (record != receiver && Some(record) != receiver.rsplit("::").next())
        || arg["kind"] != "ParmVarDecl"
        || arg["name"] != parameter
        || !children(arg).is_empty()
        || arg["id"].as_str()?.is_empty()
        || decl["id"] != arg["id"]
        || decl["kind"] != "ParmVarDecl"
        || decl["name"] != parameter
        || decl["type"] != arg["type"]
        || base["valueCategory"] != "lvalue"
        || !children(base).is_empty()
        || base["type"]["qualType"] != format!("{cv}{record}")
        || body["kind"] != "CompoundStmt"
        || member["name"] != name
        || member["valueCategory"] != "lvalue"
        || member["isArrow"] != false
        || member["referencedMemberDecl"].as_str()?.is_empty()
        || ty(member)? != result
        || definition["type"]["qualType"] != format!("{cv}{spelling} &({input_spelling}){suffix}")
    {
        return None;
    }
    let read = Member::Getter(Read::ParamField {
        param: parameter.into(),
        field: name.into(),
    });
    let eq = crate::members::equation(&read, &format!("result == {parameter}.{name}"))?;
    if !crate::members::pure_source_contract(t, &read, &eq) {
        return None;
    }
    let param = Parameter {
        name: parameter.into(),
        ty: input.into(),
    };
    let symbol = super::arguments::symbol(&t.qualified_name, std::slice::from_ref(&param))?;
    if definition["mangledName"] != symbol {
        return None;
    }
    Some(Reference {
        symbol,
        receiver: receiver.into(),
        name: name.into(),
        referent: referent.into(),
        spelling: spelling.into(),
        inline: false,
        parameter: Some(param),
        anonymous_union: None,
        local_file: None,
    })
}

// Clang represents an anonymous union member with two MemberExprs.
// Match the implicit storage field and its union declaration by source
// offset, then require the exact selected leaf and built-in address-of.
fn union_address(
    spec: &super::reference::Spec,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::reference::Reference> {
    let name = &spec.reference;
    let (receiver, _) = t.qualified_name.rsplit_once("::")?;
    let suffix = t.bind.canonical_signature.strip_prefix("const void *()")?;
    if spec.function_local
        || spec.parameter.is_some()
        || !t.bind.qualifiers.is_const
        || t.status != contracts_schema::AnnotationStatus::Ready
        || !matches!(t.stub.params.as_slice(), [p] if p.name=="self" && p.is_const && p.is_ref)
        || !crate::members::pure_getter(
            t,
            &format!("result == &self.{name}"),
            spec.guard.as_deref(),
            suffix,
        )
    {
        return None;
    }
    let Definition {
        record,
        definition,
        decl,
        inline,
    } = resolve(t, path, roots)?;
    let symbol = method_symbol(t, definition)?;
    let cast = only(
        only(read_body(definition)?, "ReturnStmt")?,
        "ImplicitCastExpr",
    )?;
    let address = only(cast, "UnaryOperator")?;
    let member = only(address, "MemberExpr")?;
    let storage = only(member, "MemberExpr")?;
    let this = only(storage, "CXXThisExpr")?;
    if inline
        || decl["type"] != definition["type"]
        || decl["mangledName"] != symbol
        || decl["virtual"] == true
        || decl["storageClass"] == "static"
        || ty(definition)? != t.bind.canonical_signature
        || cast["castKind"] != "BitCast"
        || ty(cast)? != "const void *"
        || address["opcode"] != "&"
        || address["valueCategory"] != "prvalue"
        || member["isArrow"] != false
        || member["name"] != *name
        || member["valueCategory"] != "lvalue"
        || storage["isArrow"] != true
        || storage["name"] != ""
        || storage["valueCategory"] != "lvalue"
        || ty(this)? != format!("const {receiver} *")
    {
        return None;
    }
    let base = unique(children(record).iter().filter(|n| {
        n["kind"] == "FieldDecl"
            && n["id"] == storage["referencedMemberDecl"]
            && n["isImplicit"] == true
    }))?;
    let offset = base["loc"]["offset"].as_u64()?;
    let union = unique(children(record).iter().filter(|n| {
        n["kind"] == "CXXRecordDecl"
            && n["tagUsed"] == "union"
            && n["completeDefinition"] == true
            && n["name"].is_null()
            && n["loc"]["offset"] == offset
    }))?;
    let field = unique(
        children(union)
            .iter()
            .filter(|n| n["kind"] == "FieldDecl" && n["name"] == *name),
    )?;
    let spelling = field["type"]["qualType"].as_str()?;
    let referent = spelling.strip_prefix("::").unwrap_or(spelling);
    let origin = ty(base)?
        .strip_prefix(&format!("{receiver}::(anonymous union at "))?
        .strip_suffix(')')?;
    let line = union["loc"]["line"].as_u64()?;
    let col = union["loc"]["col"].as_u64()?;
    if origin != format!("{}:{line}:{col}", record["loc"]["file"].as_str()?)
        || origin.contains(['\r', '\n'])
        || base["id"].as_str()?.is_empty()
        || field["id"].as_str()?.is_empty()
        || field["id"] != member["referencedMemberDecl"]
        || field["isBitfield"] == true
        || field["mutable"] == true
        || referent.is_empty()
        || referent.contains(['*', '&', '[', ']', '(', ')'])
        || referent.contains("volatile")
        || ty(storage)? != format!("const {}", ty(base)?)
        || member["type"]["qualType"] != format!("const {spelling}")
        || address["type"]["qualType"] != format!("const {spelling} *")
    {
        return None;
    }
    Some(contracts_exec::scalar_projection::reference::Reference {
        symbol,
        receiver: receiver.into(),
        name: name.clone(),
        referent: referent.into(),
        spelling: spelling.into(),
        inline,
        local_file: None,
        parameter: None,
        anonymous_union: Some(format!("{receiver}::(anonymous at {origin})")),
    })
}

/// Bind a direct reference return without stripping conversions. A reference
/// member, adjusted base, temporary or second receiver is a different operation.
pub(super) fn reference(
    spec: &super::reference::Spec,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::reference::Reference> {
    if spec.union_address {
        return union_address(spec, t, path, roots);
    }
    let name = spec.reference.as_str();
    if let Some(parameter) = &spec.parameter {
        if spec.function_local || spec.guard.is_some() {
            return None;
        }
        return parameter_reference(name, parameter, t, path, roots);
    }
    let Definition {
        record,
        definition,
        decl,
        inline,
    } = resolve(t, path, roots)?;
    let (receiver, _) = t.qualified_name.rsplit_once("::")?;
    let (ret, suffix) = t.bind.canonical_signature.split_once(" &()")?;
    let cv = if t.bind.qualifiers.is_const {
        "const "
    } else {
        ""
    };
    let referent = ret.strip_prefix(cv)?;
    if t.status != contracts_schema::AnnotationStatus::Ready
        || !crate::members::reference_contract(t, name, suffix, spec.guard.as_deref())
        || referent.is_empty()
        || referent.contains(['*', '&', '[', ']', '(', ')'])
        || referent.starts_with("const ")
        || referent.contains("volatile")
        || decl["storageClass"] == "static"
        || decl["isImplicit"] == true
        || decl["type"] != definition["type"]
        || (!inline && decl["virtual"] == true)
    {
        return None;
    }
    let field = unique(
        children(record)
            .iter()
            .filter(|n| n["kind"] == "FieldDecl" && n["name"] == name),
    )?;
    let field_id = field["id"].as_str().filter(|s| !s.is_empty())?;
    let spelling = field["type"]["qualType"].as_str()?;
    let field_ty = ty(field)?;
    let (receiver, symbol, local_file) = if spec.function_local {
        if !inline || !t.bind.qualifiers.is_const {
            return None;
        }
        let (record, symbol) = local_method(&t.qualified_name, true)?;
        (record, symbol, Some(path.file_name()?.to_str()?.to_owned()))
    } else {
        (receiver, method_symbol(t, definition)?, None)
    };
    let member = only(only(read_body(definition)?, "ReturnStmt")?, "MemberExpr")?;
    let this = only(member, "CXXThisExpr")?;
    // A nested record name may be unqualified in the AST. Its fully
    // qualified type must also match the exact direct layout row.
    if (field_ty != referent && !referent.ends_with(&format!("::{field_ty}")))
        || ty(definition)? != format!("{cv}{spelling} &(){suffix}")
        || decl["mangledName"] != symbol
        || field["isBitfield"] == true
        || field["mutable"] == true
        || children(field).iter().any(|n| {
            matches!(
                n["kind"].as_str(),
                Some("NoUniqueAddressAttr" | "PackedAttr" | "AlignedAttr")
            )
        })
        || member["valueCategory"] != "lvalue"
        || member["name"] != name
        || member["referencedMemberDecl"] != field_id
        || member["isArrow"] != true
        || ty(member)? != format!("{cv}{field_ty}")
        || ty(this)? != format!("{cv}{receiver} *")
    {
        return None;
    }
    Some(contracts_exec::scalar_projection::reference::Reference {
        symbol,
        receiver: receiver.to_owned(),
        name: name.to_owned(),
        referent: referent.to_owned(),
        anonymous_union: None,
        parameter: None,
        local_file,
        spelling: spelling.to_owned(),
        inline,
    })
}

pub(super) fn inline_read<'a>(
    t: &'a TargetBlock,
    path: &'a Path,
    unit: &'a Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::inline::Read<'a>> {
    let d = resolve(t, path, roots)?;
    method_symbol(t, d.definition)?;
    let read = only(
        only(read_body(d.definition)?, "ReturnStmt")?,
        "ImplicitCastExpr",
    )?;
    let pos = &read["range"]["begin"];
    let offset = usize::try_from(pos["offset"].as_u64()?).ok()?;
    let bytes = contracts_schema::read_regular_bytes(path).ok()?;
    let prefix = bytes.get(..offset)?;
    let line = 1 + prefix.iter().filter(|c| **c == b'\n').count() as u64;
    let column = 1 + prefix.rsplit(|c| *c == b'\n').next()?.len() as u64;
    if pos["col"] != column || pos["line"].as_u64().is_some_and(|n| n != line) {
        return None;
    }
    Some(contracts_exec::scalar_projection::inline::Read {
        source: path,
        unit,
        method: t.qualified_name.rsplit_once("::")?.1,
        line,
        column,
    })
}

pub(super) fn guard_field(name: &str, t: &TargetBlock, path: &Path, roots: &[Value]) -> Option<()> {
    let d = resolve(t, path, roots)?;
    let field = unique(
        children(d.record)
            .iter()
            .filter(|n| n["kind"] == "FieldDecl" && n["name"] == name),
    )?;
    (ty(field)? == "bool" && field["mutable"] != true && field["isBitfield"] != true).then_some(())
}

pub(super) fn pointer(
    rule: &super::pointer::Spec,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::pointer::Method> {
    use contracts_exec::scalar_projection::pointer::{Method, Returned};
    use contracts_frontend_cpp::members::{lower, Member, Read};
    let Definition {
        definition,
        decl,
        inline,
        ..
    } = resolve(t, path, roots)?;
    let (receiver, _) = t.qualified_name.rsplit_once("::")?;
    if t.status != contracts_schema::AnnotationStatus::Ready
        || decl["storageClass"] == "static"
        || definition["isImplicit"] == true
        || !t.bind.canonical_signature.contains(" *()")
    {
        return None;
    }
    let cast = only(
        only(read_body(definition)?, "ReturnStmt")?,
        "ImplicitCastExpr",
    )?;
    let (read, post) = match &rule.pointer_return {
        Returned::Null => {
            if cast["castKind"] != "NullToPointer"
                || !children(only(cast, "CXXNullPtrLiteralExpr")?).is_empty()
            {
                return None;
            }
            (Read::NullPtr, "result == nullptr")
        }
        Returned::Literal(text) => {
            let lit = only(cast, "StringLiteral")?;
            if cast["castKind"] != "ArrayToPointerDecay"
                || ty(cast)? != "const char *"
                || ty(lit)? != format!("const char[{}]", text.len() + 1)
                || !children(lit).is_empty()
                || lit["value"] != serde_json::to_string(text).ok()?
            {
                return None;
            }
            (Read::NonNullStringLiteral, "result != nullptr")
        }
    };
    let member = Member::Getter(read);
    let eq = crate::members::equation(&member, post)?;
    if lower(t, definition)? != member || !crate::members::pure_source_contract(t, &member, &eq) {
        return None;
    }
    Some(Method {
        symbol: method_symbol(t, definition)?,
        receiver: receiver.to_owned(),
        inline,
        value: rule.pointer_return.clone(),
    })
}

pub(super) fn unsigned(
    spec: &super::UnsignedSpec,
    debug: bool,
    t: &TargetBlock,
    path: &Path,
    roots: &[Value],
) -> Option<contracts_exec::scalar_projection::unsigned::Literal> {
    use contracts_exec::scalar_projection::unsigned::Entry;
    use contracts_frontend_cpp::members::{Member, Read};
    let expected = spec.unsigned_constant;
    let q = &t.bind.qualifiers;
    let (definition, entry) = if let Some(name) = &spec.receiver {
        let d = resolve(t, path, roots)?;
        if q.is_static
            || !d.inline
            || d.definition["storageClass"] == "static"
            || t.qualified_name.rsplit_once("::")?.0 != name
            || !t.antt_decls.iter().map(|decl| &decl.name).eq(&spec.guards)
        {
            return None;
        }
        (d.definition, Entry::Method(name.clone()))
    } else if q.is_static {
        let d = resolve(t, path, roots)?;
        if !debug
            || !d.inline
            || d.definition["storageClass"] != "static"
            || d.definition["constexpr"] != true
        {
            return None;
        }
        (d.definition, Entry::StaticDebug)
    } else {
        let function = free_definition(t, path, roots)?;
        let entry = match (debug, function["constexpr"] == true) {
            (true, true) => Entry::InlineDebug,
            (true, false) => Entry::FunctionDebug,
            (false, false) => Entry::FunctionOptimized,
            (false, true) => return None,
        };
        (function, entry)
    };
    let suffix = match (q.is_const, q.exception_specification) {
        (false, 0) => "",
        (false, 4) => " noexcept",
        (true, 0) if spec.receiver.is_some() => " const",
        (true, 4) if spec.receiver.is_some() => " const noexcept",
        _ => return None,
    };
    if definition["isImplicit"] == true || t.status != contracts_schema::AnnotationStatus::Ready {
        return None;
    }
    let cast = only(
        only(read_body(definition)?, "ReturnStmt")?,
        "ImplicitCastExpr",
    )?;
    let literal = only(cast, "IntegerLiteral")?;
    let result = ty(cast)?;
    let spelling = cast["type"]["qualType"].as_str()?;
    // Resolve aliases through the return conversion, then compare the
    // declared spelling and the canonical signature independently.
    if cast["castKind"] != "IntegralCast"
        || ty(literal)? != "int"
        || literal["value"].as_str()?.parse::<u8>().ok()? != expected
        || !children(literal).is_empty()
        || ty(definition)? != format!("{spelling} (){suffix}")
        || t.bind.canonical_signature != format!("{result} (){suffix}")
    {
        return None;
    }
    let member = Member::Getter(Read::Constant {
        is_bool: false,
        value: expected.into(),
    });
    let eq = crate::members::equation(&member, &format!("result == {expected}"))?;
    if !crate::members::pure_source_contract(t, &member, &eq) {
        return None;
    }
    Some(contracts_exec::scalar_projection::unsigned::Literal {
        entry,
        symbol: method_symbol(t, definition)?,
        result: result.into(),
        value: expected,
    })
}
