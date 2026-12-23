"""Restricted component semantics for nonvirtual calls on borrowed C++ objects.

The caller owns an already constructed complete object. Its other subobjects
and virtual dispatch state are framed. This API deliberately cannot produce
a verification verdict, a complete record type or a destructor invocation.
"""

from dataclasses import dataclass

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError
from .algebra import cell, code, expr, lit, seq, write
from .borrowed_capture import BorrowedCapture


def require(condition, message):
    if not condition:
        raise IRError(message)


def capture_members(clang, tu, context, owner, targets):
    """Capture a complete class and selected parameterless definitions in one TU.

    Use IRClang for operator identities. Macro children can share an expansion
    location, so keep the complete typed tree and pin the enclosing definition.
    """
    c = clang
    cap = BorrowedCapture(c, tu, context)
    record = cap.records[cap.record(owner)]
    layout = {key: record[key] for key in ("identity", "size_bytes", "align_bytes")}
    require(layout["size_bytes"] > 0 and layout["align_bytes"] > 0, "incomplete object layout")
    layout.update(fields={}, virtual_destructor=None)
    methods = {}

    def tree(node):
        kind = c.kind(node)
        ref = c.getCursorReferenced(node)
        if kind == "VarDecl":
            require(c.Cursor_getStorageClass(node) == 1 and not c.getCursorTLSKind(node),
                    "expected a local variable with automatic storage")
        row = dict(kind=kind, type=cap.signature(node), children=[tree(a) for a in c.children(node)])
        if kind in {"BinaryOperator", "UnaryOperator"}:
            row["operator"] = c.operator(node, kind.removesuffix("Operator"))
            if kind == "UnaryOperator":
                row["opcode"] = c.getCursorUnaryOperatorKind(node)
        if kind in {"MemberRefExpr", "DeclRefExpr", "CallExpr", "VarDecl"}:
            row["usr"] = cap.usr(ref)
            require(row["usr"], "unresolved reference in member")
            if kind == "CallExpr":
                require(c.kind(ref) not in {"CXXMethod", "CXXConversion"} or not c.CXXMethod_isVirtual(ref),
                        "virtual call needs a dynamic dispatch rule")
                row["callee_type"] = cap.signature(ref)
        if kind in {"StringLiteral", "IntegerLiteral"}:
            row["value"] = c.string(c.getCursorSpelling(node)) if kind == "StringLiteral" else c.integer(node)
        return row

    for child in c.children(owner):
        kind = c.kind(child)
        require(kind != "C++ base class specifier", "base subobject receiver is unsupported")
        if kind == "FieldDecl":
            field = cap._declaration(child)
            require(field["usr"] and not field["bit_field"] and field["offset_bits"] % 8 == 0,
                    "missing or non-byte field layout")
            offset, size = field["offset_bits"] // 8, field["size_bytes"]
            require(0 <= offset and 0 < size <= layout["size_bytes"] - offset, "field outside receiver")
            require(all(offset + size <= other["offset"] or other["offset"] + other["size"] <= offset
                        for other in layout["fields"].values()), "overlapping field layout")
            cap._field(child, field)
            layout["fields"][field["usr"]] = dict(offset=offset, size=size,
                type=field["canonical_signature"], qualifiers=record["fields"][-1]["declared_CV_mutable"])
        if kind == "CXXDestructor" and c.CXXMethod_isVirtual(child):
            layout["virtual_destructor"] = cap.usr(child)
        if kind != "CXXMethod" or cap.usr(child) not in targets:
            continue
        require(not c.CXXMethod_isVirtual(child) and not c.CXXMethod_isStatic(child)
                and c.isCursorDefinition(child) and not c.isFunctionTypeVariadic(c.getCursorType(child))
                and c.Cursor_getNumArguments(child) == 0 and cap.signature(child).endswith(" noexcept"),
                "expected a defined nonvirtual nullary noexcept member")
        children = c.children(child)
        require(all(c.kind(a) in {"TypeRef", "TemplateRef", "NamespaceRef", "CompoundStmt"}
                    for a in children), "unsupported member declaration")
        bodies = [a for a in children if c.kind(a) == "CompoundStmt"]
        require(len(bodies) == 1 and cap.usr(child) not in methods, "missing or duplicate member body")
        result = c.getCanonicalType(c.getCursorResultType(child))
        methods[cap.usr(child)] = dict(
            id=canonical_identity(c, child, context)[0], source=cap._source(child),
            body=tree(bodies[0]), result=c.string(c.getTypeSpelling(result)))
    require(methods.keys() == set(targets) and methods, "incomplete member selection")
    return dict(layout=layout, methods=methods)


@dataclass(frozen=True)
class Summary:
    """An explicit model premise for a reviewed call or macro expansion."""
    description: str
    term: tuple
    role: str  # expression, statement or return


def lower_member(projection, usr, *, reviewed_digest, summaries=None, getters=None):
    """Lower a reviewed method into Lifetime.Code. No implicit call intrinsics.

    Receiver cells use 8 plus the byte offset. Cells 0..3 are control and
    4..7 are private scratch. A load denotes a live initialized field. Call
    effects remain conditional even if their generated equations check.
    """
    require(digest(projection) == reviewed_digest, "unreviewed member projection")
    require(usr in projection["methods"], "method is absent from receiver")
    local_slot = 4
    method = projection["methods"][usr]
    fields = projection["layout"]["fields"]
    assumptions, variables = [], {}
    summaries = summaries or {}
    getters = getters or {}
    reads = []

    def summary(node, role):
        key = digest(node)
        rule = summaries.get(key)
        require(rule and rule.role == role and rule.description.strip(), "unmodeled member effect: " + key)
        assumptions.append(dict(subtree_sha256=key, role=role, description=rule.description))
        return rule.term

    def one(node):
        require(len(node["children"]) == 1, "expected one operand")
        return node["children"][0]

    def scalar(node):
        require(node["kind"] == "MemberRefExpr" and not node["children"], "expected an implicit field")
        field = fields.get(node["usr"])
        require(field and not any(field["qualifiers"].values())
                and (field["type"], field["size"]) in {("unsigned long", 8), ("unsigned int", 4), ("bool", 1)}
                and node["type"] in (field["type"], "const " + field["type"]), "unsupported field read")
        return 8 + field["offset"], field["size"]

    def value(node):
        kind = node["kind"]
        if kind == "MemberRefExpr":
            return cell(scalar(node)[0])
        if kind == "DeclRefExpr":
            require(node["usr"] in variables and node["type"] == "bool", "unbound local read")
            return cell(variables[node["usr"]])
        if kind in {"UnexposedExpr", "CXXFunctionalCastExpr", "ParenExpr"}:
            child = one(node)
            if node["type"] == "bool" and child["type"] in ("unsigned int", "unsigned long"):
                return expr("nonzero", value(child))
            require(child["type"].removeprefix("const ") == node["type"], "unsupported implicit conversion")
            return value(child)
        if kind == "UnaryOperator" and node["operator"] == "!":
            return expr("negate", value(one(node)))
        if kind == "BinaryOperator" and node["operator"] == "&&":
            left, right = node["children"]
            # Expressions have no writes. Preserve short circuit selection.
            return expr("select", value(left), value(right), lit(0))
        if kind == "CallExpr":
            if node["usr"] in getters:
                getter = getters[node["usr"]]
                require(type(getter) is InlineGetter and digest(node) not in summaries,
                        "ambiguous or invalid inline getter rule")
                term, receipt = getter.lower(projection["layout"], method, node)
                reads.append(receipt)
                return term
            return summary(node, "expression")
        raise IRError("unsupported member expression " + kind)

    def statement(node, nested=False):
        kind = node["kind"]
        if kind == "DeclStmt" and not nested:
            var = one(node)
            require(not variables and var["kind"] == "VarDecl" and var["type"] == "bool",
                    "expected one automatic bool")
            initial = value(one(var))
            variables[var["usr"]] = local_slot
            return write(local_slot, initial)
        if kind == "UnaryOperator" and node["opcode"] in {3, 4}:
            operand = one(node)
            address, width = scalar(operand)
            require(width in (4, 8) and not operand["type"].startswith("const "), "invalid unsigned update")
            op = "add" if node["opcode"] == 3 else "subtract"
            return write(address, expr(op, 1 << (8 * width), cell(address), lit(1)))
        if kind == "IfStmt":
            require(len(node["children"]) == 2, "expected a single guarded block")
            guard, block = node["children"]
            require(block["kind"] == "CompoundStmt", "missing guarded scope")
            return code("branch", value(guard), seq(*(statement(s, True) for s in block["children"])), code("skip"))
        if kind == "ReturnStmt":
            result = one(node)
            require(result["type"] == method["result"], "different return type")
            if method["result"] not in {"unsigned long", "unsigned int", "bool"}:
                return summary(node, "return")
            return code("finish", 1, value(result), lit(0))
        if kind in {"DoStmt", "UnexposedExpr", "CallExpr"}:
            return summary(node, "statement")
        raise IRError("unsupported member statement " + kind)

    body = method["body"]
    require(body["kind"] == "CompoundStmt", "missing member scope")
    steps = [statement(node) for node in body["children"]]
    if method["result"] == "void":
        steps.append(code("finish", 1, lit(0), lit(0)))
    else:
        require(steps and body["children"][-1]["kind"] == "ReturnStmt", "missing member result")
    return dict(id=method["id"], program=seq(*steps), assumptions=assumptions, inline_reads=reads,
                receiver="live complete object, initialized fields, exclusive access, no lifetime transition",
                source_acceptance=False, status="unproved")


@dataclass(frozen=True)
class InlineGetter:
    """Clang bodies and independent review pins for a const subobject call.

    Keep the observations until lowering. A precomputed address, a cached
    success flag or a replacement Expr cannot stand in for the getter body.
    """
    records: dict
    buffers: dict
    selection: dict

    def lower(self, layout, caller, call):
        from .borrowed_paths import observe_borrowed_getter

        def operand(node):
            require(len(node["children"]) == 1, "expected one getter receiver")
            return node["children"][0]

        resolved = observe_borrowed_getter(self.records, self.buffers, **self.selection)
        method = resolved["method"]
        scalar = resolved["scalar"]
        require(resolved["size_bytes"] == {"bool": 1, "unsigned long": 8}[scalar]
                and call["type"] == scalar and call["usr"] == method["usr"]
                and call["callee_type"] == method["canonical_signature"],
                "different inline getter type or definition")
        function = operand(call)
        require(function["kind"] == "MemberRefExpr" and function["usr"] == method["usr"],
                "getter call does not reference the selected definition")
        receiver = operand(function)
        record = self.records[resolved["receiver"]]
        ty = record["identity"]["cpp"]
        require(receiver["type"] == "const " + ty, "getter receiver qualification differs")
        if receiver["kind"] == "UnexposedExpr":
            receiver = operand(receiver)
        require(receiver["kind"] == "MemberRefExpr" and not receiver["children"]
                and receiver["type"] in (ty, "const " + ty), "expected direct subobject receiver")
        field = layout["fields"].get(receiver["usr"])
        require(field and field["type"] == ty and not any(field["qualifiers"].values())
                and field["size"] == record["size_bytes"], "different inline getter subobject")
        owners = [r for r in self.records.values() if r["identity"] == layout["identity"]]
        require(len(owners) == 1 and owners[0]["size_bytes"] == layout["size_bytes"]
                and owners[0]["align_bytes"] == layout["align_bytes"], "different enclosing object")
        declaration = owners[0]["declaration"]["source_slice"]
        source = caller["source"]["source_slice"]
        require(declaration["buffer"] == source["buffer"]
                and declaration["buffer_sha256"] == source["buffer_sha256"]
                and declaration["begin_offset"] <= source["begin_offset"]
                and source["end_offset"] <= declaration["end_offset"], "different enclosing definition")
        edges = [f for f in owners[0]["fields"] if f["usr"] == receiver["usr"]]
        require(len(edges) == 1 and edges[0]["record"] == resolved["receiver"]
                and edges[0]["parent_usr"] == layout["identity"]["usr"]
                and edges[0]["canonical_signature"] == ty and edges[0]["bit_field"] is False
                and edges[0]["offset_bits"] == 8 * field["offset"]
                and edges[0]["size_bytes"] == field["size"]
                and edges[0]["declared_CV_mutable"] == field["qualifiers"],
                "unresolved subobject declaration")
        # Retain the individual nonvirtual base and field adjustments in Code.
        offsets = [field["offset"], *(step["edge"]["offset_bits"] // 8 for step in resolved["edges"])]
        require(8 + sum(offsets) < 2**64, "getter address exceeds logical word")
        address = lit(8)
        for offset in offsets:
            address = expr("add", 2**64, address, lit(offset))
        receipt = dict(callee=method["canonical_inventory_id"], field=receiver["usr"],
                       call_digest=digest(call), records_digest=self.selection["reviewed_digest"],
                       bodies=list(self.selection["reviewed_body_digests"]), offsets=offsets,
                       terminal=resolved["edges"][-1]["edge"]["usr"], scalar=scalar)
        return cell(address), receipt
