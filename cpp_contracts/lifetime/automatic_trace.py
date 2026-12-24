"""Capture consecutive calls on one complete automatic receiver in a live TU.

These are syntax and binding observations. Callee effects, hidden aliases and
the values stored in thread-local storage require separate justification.
"""

from cpp_contracts.inventory import canonical_identity
from .borrowed_capture import BorrowedCapture
from .member import _tree, capture_members, require


def _parts(c, node, *kinds, types=False):
    items = c.children(node)
    if types:
        items = [n for n in items if c.kind(n) not in {"NamespaceRef", "TypeRef", "TemplateRef"}]
    require(tuple(map(c.kind, items)) == kinds, "unexpected children of " + c.kind(node))
    return items


def _defined(cap, site, kind):
    c = cap.c
    target = c.getCursorDefinition(c.getCursorReferenced(site))
    require(c.kind(target) == kind and c.isCursorDefinition(target) and cap.usr(target),
            "missing definition of " + kind)
    return target


def _symbol(c, decl):
    name = c.string(c.Cursor_getMangling(decl))
    require(name, "missing compiler symbol")
    return name


def _site(cap, statement, owner, local):
    c = cap.c
    result = None
    call = statement
    if c.kind(statement) == "DeclStmt":
        result, = _parts(c, statement, "VarDecl")
        init = c.children(result)
        require(len(init) == 1, "expected one direct initializer")
        call = init[0]
        while c.kind(call) == "UnexposedExpr":
            child = c.children(call)
            require(len(child) == 1 and cap.signature(call) == cap.signature(child[0]),
                    "unexpected result conversion")
            call = child[0]
        require(cap.signature(result) in {cap.signature(call), "const " + cap.signature(call)},
                "different result type")
    require(c.kind(call) == "CallExpr", "expected a direct call")
    method = _defined(cap, call, "CXXMethod")
    reference, = _parts(c, call, "MemberRefExpr")
    if c.CXXMethod_isConst(method):
        cast, = _parts(c, reference, "UnexposedExpr")
        require(cap.signature(cast) == "const " + cap.signature(local), "expected const receiver")
        use, = _parts(c, cast, "DeclRefExpr")
    else:
        use, = _parts(c, reference, "DeclRefExpr")
    _parts(c, use)
    require(cap.usr(c.getCursorSemanticParent(method)) == cap.usr(owner)
            and cap.usr(c.getCursorReferenced(reference)) == cap.usr(method)
            and cap.usr(c.getCursorReferenced(use)) == cap.usr(local)
            and cap.signature(use) == cap.signature(local)
            and cap.signature(method) == cap.signature(call) + (
                " () const noexcept" if c.CXXMethod_isConst(method) else " () noexcept"),
            "expected a direct call on this local")
    return dict(usr=cap.usr(method), symbol=_symbol(c, method), source=cap._source(call),
                result=None if result is None else cap._declaration(result))


def capture_automatic_trace(c, tu, context, caller, local):
    """Select a top-level local and all its explicit uses in one contiguous block."""
    require(not tu.diagnostics(), "invalid translation unit")
    cap = BorrowedCapture(c, tu, context)
    require(c.kind(caller) == "FunctionDecl" and c.isCursorDefinition(caller)
            and cap.signature(caller) == "unsigned int () noexcept", "expected unsigned noexcept caller")
    body, = _parts(c, caller, "CompoundStmt", types=True)
    statements = c.children(body)
    require(c.kind(local) == "VarDecl" and cap.usr(local) and c.Cursor_getStorageClass(local) == 1
            and not c.getCursorTLSKind(local), "expected an automatic variable")

    def mentions(n):
        return (cap.usr(c.getCursorReferenced(n)) == cap.usr(local)
                or any(mentions(child) for child in c.children(n)))

    indices = [i for i, n in enumerate(statements) if mentions(n)]
    require(len(indices) >= 2 and indices == list(range(indices[0], indices[-1] + 1)),
            "expected contiguous uses of a local")
    start = indices[0]
    require(all(c.kind(n) == "DeclStmt" for n in statements[:start])
            and c.kind(statements[start]) == "DeclStmt", "unexpected control flow before construction")
    selected, = _parts(c, statements[start], "VarDecl")
    require(cap.usr(selected) == cap.usr(local), "different local declaration")
    init, = _parts(c, selected, "CallExpr", types=True)
    _parts(c, init)
    ctor = _defined(cap, init, "CXXConstructor")
    owner = c.getCursorSemanticParent(ctor)
    require(cap.signature(owner) == cap.signature(selected) == cap.signature(init)
            and cap.signature(ctor) == "void () noexcept", "expected default construction")
    dtors = [n for n in c.children(owner) if c.kind(n) == "CXXDestructor"]
    require(len(dtors) == 1 and c.isCursorDefinition(dtors[0])
            and cap.signature(dtors[0]) == "void () noexcept", "expected one defined noexcept destructor")
    calls = [_site(cap, statements[i], owner, selected) for i in indices[1:]]
    group = capture_members(c, tu, context, owner, {site["usr"] for site in calls})
    return dict(caller=cap._declaration(caller), caller_id=canonical_identity(c, caller, context)[0],
                symbol=_symbol(c, caller), body=_tree(cap, body), start=start,
                local=cap._declaration(selected), constructor=cap._declaration(ctor),
                destructor=cap._declaration(dtors[0]), calls=calls, receiver=group,
                status="unproved", source_acceptance=False)


def capture_thread_slot(c, tu, context, reader):
    """Resolve a direct unsigned read through a nullary TLS address helper."""
    require(not tu.diagnostics(), "invalid translation unit")
    cap = BorrowedCapture(c, tu, context)
    require(c.kind(reader) == "FunctionDecl" and c.isCursorDefinition(reader)
            and cap.signature(reader) == "unsigned int () noexcept", "expected unsigned reader")
    body, = _parts(c, reader, "CompoundStmt", types=True)
    returned, = _parts(c, body, "ReturnStmt")
    load, = _parts(c, returned, "UnexposedExpr")
    deref, = _parts(c, load, "UnaryOperator")
    call, = _parts(c, deref, "CallExpr")
    decay, = _parts(c, call, "UnexposedExpr")
    reference, = _parts(c, decay, "DeclRefExpr")
    helper = _defined(cap, call, "FunctionDecl")
    require(c.operator(deref, "Unary") == "*" and cap.signature(deref) == "unsigned int"
            and cap.signature(helper) == "unsigned int *() noexcept"
            and cap.usr(c.getCursorReferenced(reference)) == cap.usr(helper), "different pointer helper")
    block, = _parts(c, helper, "CompoundStmt", types=True)
    declaration, address = _parts(c, block, "DeclStmt", "ReturnStmt")
    slot, = _parts(c, declaration, "VarDecl")
    _parts(c, slot, types=True)
    pointer, = _parts(c, address, "UnaryOperator")
    use, = _parts(c, pointer, "DeclRefExpr")
    _parts(c, use)
    require(c.operator(pointer, "Unary") == "&" and c.Cursor_getStorageClass(slot) == 3
            and c.getCursorTLSKind(slot) and cap.signature(slot) == "unsigned int"
            and cap.usr(slot) and cap.usr(c.getCursorReferenced(use)) == cap.usr(slot),
            "expected address of the static thread-local unsigned variable")
    return dict(reader=cap._declaration(reader), symbol=_symbol(c, reader), read=_tree(cap, returned),
                helper=cap._declaration(helper), address=_tree(cap, address),
                slot=cap._declaration(slot), tls_kind=c.getCursorTLSKind(slot),
                status="unproved", source_acceptance=False)
