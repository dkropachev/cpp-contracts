"""C++23 construction-order evidence for an embedded object's base pointer.

Use Clang's typed JSON tree because libclang's implicit casts do not retain
the conversion path. Resolve declarations inside one dump. Process-local
Clang IDs never become part of the persisted observation.
"""

import json

from cpp_contracts.inventory.extract import digest
from .algebra import cell, code, equal, lit, seq, write
from .member import require


def _walk(n):
    yield n
    for child in n.get("inner", []):
        yield from _walk(child)


def _only(values, message):
    require(len(values) == 1, message)
    return values[0]


def _child(node, kind):
    item = _only(node.get("inner", []), "expected one operand")
    require(item["kind"] == kind, "expected " + kind)
    return item


def _type(node):
    ty = node["type"]
    return ty.get("desugaredQualType", ty["qualType"])


def _range(node):
    begin, end = (node["range"][side] for side in ("begin", "end"))
    require("offset" in begin and "offset" in end and end.get("tokLen", 0) > 0, "macro or missing source range")
    return [begin["offset"], end["offset"] + end["tokLen"]]


def definition(text, symbol):
    """Find one instantiated definition in concatenated filtered AST dumps."""
    parser = json.JSONDecoder()
    matches = []
    pos = 0
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
            continue
        root, pos = parser.raw_decode(text, pos)
        for n in _walk(root):
            if n.get("mangledName") == symbol and any(c.get("kind") == "CompoundStmt" for c in n.get("inner", [])):
                matches.append(n)
    return _only(matches, "missing or ambiguous instantiated definition")


def _member_address(address, field):
    require(address.get("opcode") == "&" and address["kind"] == "UnaryOperator", "expected address of member")
    member = _child(address, "MemberExpr")
    require(member["isArrow"] and member["name"] == field and member.get("referencedMemberDecl"),
            "different member address")
    _child(member, "CXXThisExpr")
    return member


def _base_cast(cast, field):
    require(cast["kind"] == "ImplicitCastExpr" and cast.get("castKind") == "DerivedToBase"
            and _type(cast).endswith(" *"), "expected derived-to-base pointer conversion")
    path = _only(cast.get("path", []), "expected a direct base")
    require(path.get("name") and not path.get("isVirtual"), "expected a named nonvirtual base")
    member = _member_address(_child(cast, "UnaryOperator"), field)
    return member, dict(field=field, member_type=_type(member), base=path["name"],
                        pointer_type=_type(cast), conversion=_range(cast))


def _binding(method, facts):
    data = dict(symbol=method["mangledName"], extent=_range(method), **facts)
    require(all(data["extent"][0] <= p < data["extent"][1] for p in (data["conversion"][0],
            data["conversion"][1] - 1)), "conversion outside selected definition")
    return dict(**data, fingerprint=digest(data), source_acceptance=False, outcome="unproved")


def _this_reference(lhs):
    require(lhs["kind"] == "MemberExpr" and lhs["isArrow"], "expected member on this")
    receiver = _only(lhs["inner"], "different pointer receiver")
    if receiver["kind"] == "ImplicitCastExpr":
        require(receiver["castKind"] == "UncheckedDerivedToBase", "unexpected receiver adjustment")
        receiver = _child(receiver, "CXXThisExpr")
    require(receiver["kind"] == "CXXThisExpr", "foreign pointer receiver")


def constructor_order(method, field):
    """Compare an immediate upcast argument with the member's initialization.

    Clang lists CXXCtorInitializer nodes in semantic order. Only accept a
    direct argument to a nonvirtual base constructor, or a direct assignment
    or member call in the body after construction. An arbitrary descendant could be in a
    branch, an unevaluated expression or a lambda.
    """
    require(method["kind"] == "CXXConstructorDecl", "expected constructor")
    initializers = [n for n in method["inner"] if n["kind"] == "CXXCtorInitializer"]
    body = _only([n for n in method["inner"] if n["kind"] == "CompoundStmt"], "missing constructor body")
    member_index, declared = _only([(i, n["anyInit"]) for i, n in enumerate(initializers)
                                    if n.get("anyInit", {}).get("name") == field], "missing member initializer")
    init = _child(initializers[member_index], "CXXConstructExpr")
    require(declared["kind"] == "FieldDecl" and init["constructionKind"] == "complete"
            and _type(init) == _type(declared), "different member constructor")
    uses = [n for n in _walk(method) if n.get("kind") == "MemberExpr" and
            n.get("referencedMemberDecl") == declared["id"] and n.get("inner", [{}])[0].get("kind") == "CXXThisExpr"]
    use = _only(uses, "expected exactly one explicit use of this member")
    cast = _only([n for n in _walk(method) if n.get("castKind") == "DerivedToBase"
                  and any(child is use for child in _walk(n))], "expected one member upcast")
    member, facts = _base_cast(cast, field)
    require(member is use and _type(member) == _type(declared), "different member declaration")
    sites = []
    callee = None
    for index, initializer in enumerate(initializers):
        if "baseInit" not in initializer:
            continue
        base = _child(initializer, "CXXConstructExpr")
        if any(arg is cast for arg in base.get("inner", [])):
            require(base["constructionKind"] == "non-virtual base" and index < member_index,
                    "unexpected base initialization order")
            sites.append((index, "base-argument"))
    for statement in body.get("inner", []):
        if (statement["kind"] == "BinaryOperator" and statement.get("opcode") == "="
                and len(statement["inner"]) == 2 and statement["inner"][1] is cast):
            require(statement["inner"][0]["kind"] == "MemberExpr" and body["inner"] == [statement],
                    "expected a single direct member assignment")
            _this_reference(statement["inner"][0])
            sites.append((len(initializers), "body-assignment"))
        if statement["kind"] == "CXXMemberCallExpr" and statement["inner"][-1] is cast:
            require(body["inner"] == [statement], "unexpected body effects")
            function = statement["inner"][0]
            _this_reference(function)
            callee = function["name"]
            sites.append((len(initializers), "body-call"))
    index, site = _only(sites, "unsupported conversion context")
    return _binding(method, dict(**facts, member_index=member_index, conversion_index=index, site=site, callee=callee,
                                 member_constructor=init["ctorType"]["qualType"],
                                 before_member_construction=index < member_index))


def replacement_order(method, field, slot):
    """Distinguish saved pointers across placement from assignment then binding."""
    require(method["kind"] == "CXXMethodDecl", "expected member function")
    body = _only([n for n in method["inner"] if n["kind"] == "CompoundStmt"], "missing method body")
    branch = _child(body, "IfStmt")
    require(len(branch["inner"]) == 2 and branch["inner"][1]["kind"] == "CompoundStmt",
            "expected a guarded replacement")
    statements = branch["inner"][1].get("inner", [])
    require(len(statements) == 2, "different replacement block")
    assigned = statements[0]["kind"] == "CXXOperatorCallExpr"
    store, operation = reversed(statements) if assigned else statements
    require(store["kind"] == "BinaryOperator" and store["opcode"] == "=" and
            len(store["inner"]) == 2, "expected saved base pointer")
    lhs, cast = store["inner"]
    member, facts = _base_cast(cast, field)
    _this_reference(lhs)
    require(lhs["name"] == slot and _type(lhs) == facts["pointer_type"], "different pointer slot")
    if assigned:
        require(len(operation["inner"]) == 3, "different assignment arguments")
        fn, dest, source = operation["inner"]
        ref = _child(fn, "DeclRefExpr")["referencedDecl"]
        _this_reference(dest)
        require(ref["kind"] == "CXXMethodDecl" and ref["name"] == "operator="
                and dest["referencedMemberDecl"] == member["referencedMemberDecl"]
                and source["kind"] == "CallExpr" and source["valueCategory"] == "xvalue"
                and len(source["inner"]) == 2, "different member assignment")
        move, value = source["inner"]
        require(_child(move, "DeclRefExpr")["referencedDecl"]["name"] == "move"
                and value["kind"] == "MemberExpr" and not value["isArrow"]
                and value["referencedMemberDecl"] == member["referencedMemberDecl"]
                and _child(value, "DeclRefExpr")["referencedDecl"]["kind"] == "ParmVarDecl",
                "different moved member")
        return _binding(method, dict(**facts, slot=slot, store=_range(store), assignment=_range(operation),
                                     site="assign-before-save"))
    placement = operation
    require(placement["kind"] == "CXXNewExpr" and placement.get("isPlacement")
            and not placement.get("isArray") and len(placement["inner"]) == 2
            and placement["operatorNewDecl"]["name"] == "operator new"
            and _type(placement["operatorNewDecl"]) == "void *(std::size_t, void *) noexcept",
            "different placement operation")
    ctor, dest = placement["inner"]
    require(ctor["kind"] == "CXXConstructExpr" and ctor["constructionKind"] == "complete"
            and _type(ctor) == _type(member) and dest["kind"] == "ImplicitCastExpr" and dest["castKind"] == "BitCast"
            and _type(dest) == "void *", "different placement type")
    placed = _member_address(_child(dest, "UnaryOperator"), field)
    require(placed["referencedMemberDecl"] == member["referencedMemberDecl"], "different placement member")
    return _binding(method, dict(**facts, slot=slot, store=_range(store), placement=_range(placement),
                                 site="save-before-replacement"))


def check_order(observation, *, reviewed_digest):
    """Emit a local obligation. Status 4 stops before an unsupported base use.

    Cell 4 tracks whether the member has been constructed. Cells 5 and 6
    hold the current and saved base subobject identities for one replacement.
    The replacement test concerns a subsequent downcast without rebinding.
    """
    require(digest(observation) == reviewed_digest, "unreviewed lifetime order")
    data = {k: v for k, v in observation.items() if k not in {"fingerprint", "source_acceptance", "outcome"}}
    require(data and digest(data) == observation["fingerprint"] and observation["source_acceptance"] is False
            and observation["outcome"] == "unproved", "different lifetime observation")
    if data["site"] == "save-before-replacement":
        return seq(write(5, lit(1)), write(6, cell(5)), write(5, lit(2)),
                   code("require", equal(cell(6), cell(5))))
    if data["site"] == "assign-before-save":
        return seq(write(5, lit(1)), write(6, cell(5)), code("require", equal(cell(6), cell(5))))
    early = data["conversion_index"] < data["member_index"]
    require(data["site"] in ({"base-argument"} if early else {"body-assignment", "body-call"})
            and early == data["before_member_construction"], "inconsistent construction order")
    begin = write(4, lit(1))
    upcast = code("require", equal(cell(4), lit(1)))
    return seq(write(4, lit(0)), *((upcast, begin) if early else (begin, upcast)))
