"""One nonvirtual Boolean test guarding a discarded unsigned increment."""

from typing import NamedTuple

from cpp_contracts.inventory.clang import Cursor

from .conversion_path import BOOL, OPERATION, validate_node
from .member import require


class ConditionalIncrement(NamedTuple):
    cast: Cursor
    call: Cursor
    reference: Cursor
    receiver: Cursor
    field: Cursor


def capture_update(cap, method):
    """Return the actual initializer and update cursors for normal IR lowering."""
    c = cap.c

    def children(node, *expected):
        parts = c.children(node)
        require(tuple(c.kind(n) for n in parts) == expected, "different conditional increment body")
        return parts

    def one(node, kind):
        return children(node, kind)[0]

    def local(node, variable):
        use = one(node, "DeclRefExpr")
        children(use)
        require(cap.signature(node) == cap.signature(use) == "bool" and cap.usr(variable)
                and cap.usr(c.getCursorReferenced(use)) == cap.usr(variable), "different local Boolean")

    block = one(method, "CompoundStmt")
    declaration, branch, result = children(block, "DeclStmt", "IfStmt", "ReturnStmt")
    variable = one(declaration, "VarDecl")
    require(cap.signature(variable) == "bool" and c.Cursor_getStorageClass(variable) == 1
            and not c.getCursorTLSKind(variable), "expected one automatic Boolean")
    negate = one(variable, "UnaryOperator")
    require(c.operator(negate, "Unary") == "!" and cap.signature(negate) == "bool", "expected Boolean negation")
    cast = one(negate, "UnexposedExpr")
    call = one(cast, "CallExpr")
    ref = one(call, "MemberRefExpr")
    adjustment = one(ref, "UnexposedExpr")
    receiver = one(adjustment, "MemberRefExpr")
    children(receiver)
    require(cap.signature(adjustment) == "const " + cap.signature(receiver)
            and cap.usr(c.getCursorReferenced(adjustment)) == cap.usr(c.getCursorReferenced(receiver)),
            "different conversion object")
    condition, then = children(branch, "UnexposedExpr", "CompoundStmt")
    local(condition, variable)
    update = one(then, "UnaryOperator")
    member = one(update, "MemberRefExpr")
    children(member)
    field = c.getCursorReferenced(member)
    require(c.getCursorUnaryOperatorKind(update) == 3 and c.operator(update, "Unary") == "++"
            and c.kind(field) == "FieldDecl" and cap.signature(field) == cap.signature(member) == "unsigned long"
            and cap.usr(c.getCursorSemanticParent(field)) == cap.usr(c.getCursorSemanticParent(method)),
            "expected an unsigned prefix increment on this")
    returned = one(result, "UnexposedExpr")
    nodes = c.children(returned)
    if len(nodes) == 1 and c.kind(nodes[0]) == "UnexposedExpr":
        require(cap.signature(returned) == "bool", "unexpected result conversion")
        returned = nodes[0]
    local(returned, variable)
    return ConditionalIncrement(cast, call, ref, receiver, field)


def validate_body(body, function, record):
    """The nonconst projection can only appear in its complete guarded update."""
    def local(node):
        return (node["op"] == "load" and node["type"] == BOOL and node["place"]["op"] == "variable"
                and node["place"]["variable"] == variable["id"] and node["place"]["type"] == BOOL)

    def count(node):
        return (node["op"] == "field" and node["name"] == field["name"] and node["type"] == field["type"]
                and node["receiver"]["op"] == "record-reference" and node["receiver"]["type"] == record
                and node["receiver"]["variable"] == function["parameters"][0]["id"])

    require(body["op"] == "scope" and len(body["statements"]) == 3, "unexpected update scope")
    declaration, branch, result = body["statements"]
    require(type(declaration) is list and len(declaration) == 1 and declaration[0]["op"] == "declare"
            and declaration[0]["variable"]["type"] == BOOL, "missing automatic Boolean")
    variable = declaration[0]["variable"]
    initial = declaration[0]["initializer"]
    require(initial and initial["op"] == "unary" and initial["operator"] == "!" and initial["type"] == BOOL
            and initial["operand"]["op"] == OPERATION, "different update test")
    validate_node(initial["operand"], function=function)
    require(initial["operand"]["source"] == record["borrowed_update"]["call_source"],
            "different conversion call site")
    require(branch["op"] == "if" and branch["else"] is None and local(branch["condition"])
            and result["op"] == "return" and result["value"] and local(result["value"]),
            "different update guard or return")
    block = branch["then"]
    require(block["op"] == "scope" and len(block["statements"]) == 1, "different increment scope")
    statement, = block["statements"]
    require(statement["op"] == "evaluate" and statement["expression"]["op"] == "discard"
            and statement["expression"]["place"] is None,
            "expected a discarded increment")
    field, = record["fields"]
    update = statement["expression"]["expression"]
    require(update and update["op"] == "assign" and update["operator"] == "=" and count(update["place"]),
            "different increment destination")
    value = update["value"]
    require(value["op"] == "binary" and value["operator"] == "+" and value["left"]["op"] == "load"
            and count(value["left"]["place"]) and value["right"]["op"] == "literal"
            and type(value["right"]["value"]) is int and value["right"]["value"] == 1
            and field["type"] == value["type"] == update["type"] == value["left"]["type"] == value["right"]["type"],
            "different unsigned increment")


def contains_getter(receiver, selected):
    """Allow the exact counter or the same conversion path on the update's alias."""
    from .schema import validate_type
    if "borrowed_update" not in receiver or "borrowed_getter" not in selected:
        return False
    validate_type(receiver)
    validate_type(selected)
    update = receiver["borrowed_update"]
    getter = selected["borrowed_getter"]
    if update["layout"] != getter["layout"] or update["destructor"] != getter["destructor"]:
        return False
    if "conversion" not in getter:
        return receiver["fields"] == selected["fields"]
    test, read = update["conversion"], getter["conversion"]
    return test["path"] == read["path"] and test["definitions"][1:] == read["definitions"][1:]
