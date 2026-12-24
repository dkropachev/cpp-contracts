"""Source-bound scope for a direct getter on a fresh automatic object.

A separate component from general borrowed entry. The restricted syntax
identifies the allocation and the only use of the local. Subobject effects
and unsupported destructor bodies require explicit, separately reviewed models.
"""

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from .algebra import cell, code, expr, lit, seq, write
from .borrowed_capture import BorrowedCapture
from .member import _tree, capture_members, lower_member, require


def capture_automatic_getter(clang, tu, context, caller, *, guarded_cleanup=False):
    """Capture T local; return local.get(); and its selected definitions."""
    c = clang
    cap = BorrowedCapture(c, tu, context)

    def children(node, *kinds, types=False):
        items = c.children(node)
        if types:
            items = [n for n in items if c.kind(n) not in {"NamespaceRef", "TypeRef", "TemplateRef"}]
        require(tuple(map(c.kind, items)) == kinds, "unexpected children of " + c.kind(node))
        return items

    def definition(node, kind):
        ref = c.getCursorDefinition(c.getCursorReferenced(node))
        require(c.kind(ref) == kind and c.isCursorDefinition(ref) and cap.usr(ref),
                "expected a defined " + kind)
        return ref

    require(c.kind(caller) == "FunctionDecl" and c.isCursorDefinition(caller)
            and cap.signature(caller) in {"unsigned long () noexcept", "unsigned int () noexcept"},
            "expected a nullary noexcept unsigned caller")
    body, = children(caller, "CompoundStmt", types=True)
    declaration, result = children(body, "DeclStmt", "ReturnStmt")
    local, = children(declaration, "VarDecl")
    require(c.Cursor_getStorageClass(local) == 1 and not c.getCursorTLSKind(local)
            and cap.usr(local), "expected automatic storage")
    init, = children(local, "CallExpr", types=True)
    children(init)
    constructor = definition(init, "CXXConstructor")
    owner = c.getCursorSemanticParent(constructor)
    require(cap.signature(owner) == cap.signature(local) == cap.signature(init)
            and cap.signature(constructor) == "void () noexcept", "expected direct default construction")
    block, = children(constructor, "CompoundStmt")
    children(block)

    call, = children(result, "CallExpr")
    method = definition(call, "CXXMethod")
    reference, = children(call, "MemberRefExpr")
    conversion, = children(reference, "UnexposedExpr")
    use, = children(conversion, "DeclRefExpr")
    children(use)
    require(cap.usr(c.getCursorSemanticParent(method)) == cap.usr(owner)
            and cap.usr(c.getCursorReferenced(reference)) == cap.usr(method)
            and cap.usr(c.getCursorReferenced(use)) == cap.usr(local)
            and cap.signature(use) == cap.signature(local)
            and cap.signature(conversion) == "const " + cap.signature(local)
            and cap.signature(method) == cap.signature(call) + " () const noexcept"
            and cap.signature(caller) == cap.signature(call) + " () noexcept",
            "getter must read this exact local by const reference")
    group = capture_members(c, tu, context, owner, [cap.usr(method)])
    # The only admissible getter reads one direct scalar, without other effects.
    getter_body, = children(method, "CompoundStmt", types=True)
    returned, = children(getter_body, "ReturnStmt")
    load, = children(returned, "UnexposedExpr")
    access, = children(load, "MemberRefExpr")
    children(access)
    field = cap.usr(c.getCursorReferenced(access))
    require(field in group["layout"]["fields"] and cap.signature(load) == cap.signature(call)
            and cap.signature(access) == "const " + cap.signature(load), "expected direct field load")

    fields, destructors = [], []
    for child in c.children(owner):
        if c.kind(child) == "CXXDestructor":
            destructors.append(child)
        if c.kind(child) != "FieldDecl":
            continue
        item = cap._declaration(child)
        if cap.usr(child) == field:
            initial, = children(child, "UnexposedExpr", types=True)
            literal, = children(initial, "IntegerLiteral")
            require(cap.signature(initial) == cap.signature(load) and cap.signature(literal) == "int",
                    "expected a nonnegative int converted to the field type")
            item["initial"] = c.integer(literal)
        else:
            children(child, types=True)
            ty = c.getCanonicalType(c.getCursorType(child))
            require(c.kind(c.getTypeDeclaration(ty)) in {"ClassDecl", "StructDecl"}
                    and not any(group["layout"]["fields"][cap.usr(child)]["qualifiers"].values()),
                    "expected an unqualified default-initialized record")
        fields.append(item)
    require(len(destructors) == 1 and cap.signature(destructors[0]) == "void () noexcept"
            and c.isCursorDefinition(destructors[0]), "expected an explicit noexcept destructor")
    cleanup, = children(destructors[0], "CompoundStmt")
    scope = dict(caller=cap._declaration(caller), caller_id=canonical_identity(c, caller, context)[0],
                 local=cap._declaration(local), constructor=cap._declaration(constructor),
                 call=cap._source(call), getter=cap.usr(method), field=field, fields=fields,
                 destructor=cap._declaration(destructors[0]), cleanup=_tree(cap, cleanup),
                 receiver=group)
    if guarded_cleanup:
        # A complete automatic object has a statically known destructor. No
        # delete expression, base-class receiver or indirect call is admitted.
        _, call = children(cleanup, "DoStmt", "CallExpr")
        helper = definition(call, "CXXMethod")
        require(cap.usr(c.getCursorSemanticParent(helper)) == cap.usr(owner)
                and cap.signature(helper) == "void () const noexcept",
                "expected a direct const cleanup helper")
        helpers = capture_members(c, tu, context, owner, [cap.usr(helper)])
        require(helpers["layout"] == group["layout"], "different cleanup receiver")
        scope["guarded_cleanup"] = dict(
            destructor_id=canonical_identity(c, destructors[0], context)[0],
            helper=cap.usr(helper), definition=helpers["methods"][cap.usr(helper)])
    return scope


def _guarded_cleanup(scope, address):
    """Lower the successful path of a single zero check and an empty call.

    The excluded branch may have arbitrary effects. Require that it is not
    taken, without assigning any semantics to its body or its callees.
    """
    def operands(node, *kinds):
        require(tuple(child["kind"] for child in node["children"]) == kinds,
                "unsupported destructor operands in " + node["kind"])
        return node["children"]

    def only(node, kind):
        return operands(node, kind)[0]

    captured = scope["guarded_cleanup"]
    layout = scope["receiver"]["layout"]
    destructor = scope["destructor"]
    require(destructor["parent_usr"] == layout["identity"]["usr"]
            and layout["virtual_destructor"] in (None, destructor["usr"]),
            "different complete-object destructor")
    loop, call = operands(scope["cleanup"], "DoStmt", "CallExpr")
    body, repeat = operands(loop, "CompoundStmt", "UnexposedExpr")
    zero = only(repeat, "IntegerLiteral")
    require(repeat["type"] == "bool" and zero["type"] == "int" and zero["value"] == 0,
            "expected a single cleanup iteration")
    branch = only(body, "IfStmt")
    require(len(branch["children"]) == 2, "expected a guard without an else branch")
    failure, _ = branch["children"]
    require(failure["kind"] == "UnaryOperator" and failure["operator"] == "!"
            and failure["type"] == "bool", "expected a negated cleanup guard")
    condition = only(only(failure, "ParenExpr"), "BinaryOperator")
    check, message = operands(condition, "UnaryOperator", "UnexposedExpr")
    require(condition["operator"] == "&&" and condition["type"] == "bool"
            and check["operator"] == "!" and check["type"] == "bool", "expected a zero guard")
    boolean = only(check, "UnexposedExpr")
    load = only(boolean, "UnexposedExpr")
    field = only(load, "MemberRefExpr")
    scalar = layout["fields"][scope["field"]]
    require(boolean["type"] == "bool" and load["type"] == field["type"] == scalar["type"]
            and field["usr"] == scope["field"] and not field["children"],
            "guard must read the getter field on this object")
    # Array-to-pointer conversion of a string literal gives a non-null pointer.
    pointer = only(message, "UnexposedExpr")
    literal = only(pointer, "StringLiteral")
    require(message["type"] == "bool" and pointer["type"] == "const char *"
            and literal["type"].startswith("const char[") and not literal["children"],
            "expected a string literal guard message")
    ref = only(call, "MemberRefExpr")
    helper = captured["definition"]
    require(ref["usr"] == call["usr"] == captured["helper"] and not ref["children"]
            and call["callee_type"] == "void () const noexcept" and helper["result"] == "void"
            and helper["body"]["kind"] == "CompoundStmt" and not helper["body"]["children"],
            "expected an empty cleanup helper on this object")
    return code("require", expr("negate", cell(address)))


def lower_automatic_getter(scope, *, reviewed_digest, summaries=None):
    """Generate scope phases in execution order. Input 0 is the executing shard.

    Cells 4..7 hold phase, scalar initialization, owning shard and storage.
    An enclosing proof must establish the owner equality at the actual call.
    """
    require(digest(scope) == reviewed_digest, "unreviewed automatic scope")
    group = scope["receiver"]
    method = lower_member(group, scope["getter"], reviewed_digest=digest(group))
    field = group["layout"]["fields"][scope["field"]]
    address = 8 + field["offset"]
    require(not method["assumptions"] and method["program"] == code("finish", 1, cell(address), lit(0)),
            "getter is not a direct scalar read")
    assumptions = []

    def effect(item, role):
        key = digest(dict(declaration=item, role=role))
        rule = (summaries or {}).get(key)
        require(rule and rule.role == role and rule.description.strip(), "unmodeled " + role + ": " + key)
        assumptions.append(dict(declaration=item["usr"], role=role, key=key, description=rule.description))
        return rule.term

    begin = [write(7, lit(1)), write(4, lit(1)), write(5, lit(0)), write(6, expr("input", 0))]
    for item in scope["fields"]:
        if item["usr"] == scope["field"]:
            require(0 <= item["initial"] < 1 << (field["size"] * 8), "initializer outside field domain")
            begin.extend([write(address, lit(item["initial"])), write(5, lit(1))])
        else:
            begin.append(effect(item, "construct-field"))
    construct = seq(*begin, write(4, lit(2)))
    end = [write(4, lit(3))]
    if "guarded_cleanup" in scope:
        key = digest(dict(declaration=scope["destructor"], role="destructor-body"))
        require(key not in (summaries or {}), "ambiguous destructor-body rule")
        end.append(_guarded_cleanup(scope, address))
    elif scope["cleanup"]["children"]:
        end.append(effect(scope["destructor"], "destructor-body"))
    for item in reversed(scope["fields"]):
        end.append(write(5, lit(0)) if item["usr"] == scope["field"] else effect(item, "destroy-field"))
    destroy = seq(*end, write(4, lit(4)), write(7, lit(0)))
    getter = method["program"]
    return dict(id=scope["caller_id"], target=method["id"], construct=construct, getter=getter,
                destroy=destroy, program=seq(construct, code("cleanup", getter, destroy)),
                assumptions=assumptions, source_acceptance=False, status="unproved")
