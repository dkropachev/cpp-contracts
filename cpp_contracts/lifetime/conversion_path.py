"""Trace a Boolean conversion and its inherited getter on a borrowed member.

This is a conditional projection. Each record on the selected path has its
own entry state. No destructor, base-as-field or inactive union is synthesized.
"""

from hashlib import sha256

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError, _source

from .borrowed_capture import BorrowedCapture, _Visitor
from .member import require

OPERATION = "borrowed-conversion-read"
BOOL = dict(kind="bool", bits=1, signed=False)


def capture(c, tu, context, method, *, update=None):
    cap = BorrowedCapture(c, tu, context)

    def chain(parent, *kinds):
        nodes = []
        for kind in kinds:
            children = c.children(parent)
            require(len(children) == 1 and c.kind(children[0]) == kind, "different conversion expression")
            parent = children[0]
            nodes.append(parent)
        require(not c.children(parent), "unexpected conversion operand")
        return nodes

    def callee(call, reference, kind):
        decl = c.getCursorReferenced(call)
        definition = c.getCursorDefinition(decl)
        require(c.kind(definition) == kind and cap.usr(definition)
                and cap.usr(definition) == cap.usr(decl) == cap.usr(c.getCursorReferenced(reference)),
                "missing conversion definition")
        return definition

    def parent(node):
        return c.getCursorSemanticParent(node)

    def record_of(field):
        return c.getTypeDeclaration(c.getCanonicalType(c.getCursorType(field)))

    def field(node, prefix="const "):
        decl = c.getCursorReferenced(node)
        require(c.kind(decl) == "FieldDecl" and cap.signature(node) == prefix + cap.signature(decl),
                "different field qualification")
        return decl

    if update is None:
        _, _, _, cast, call, ref, receiver = chain(method, "CompoundStmt", "ReturnStmt",
            "CXXFunctionalCastExpr", "UnexposedExpr", "CallExpr", "MemberRefExpr", "MemberRefExpr")
    else:
        cast, call, ref, receiver, _ = update
    conversion = callee(call, ref, "CXXConversion")
    outer = field(receiver, "const " if update is None else "")
    require(cap.signature(cast) == "bool" and cap.usr(parent(outer)) == cap.usr(parent(method))
            and cap.usr(record_of(outer)) == cap.usr(parent(conversion)), "different conversion receiver")
    _, _, invoke, helper_ref, adjustment, this = chain(conversion, "CompoundStmt", "ReturnStmt",
        "CallExpr", "MemberRefExpr", "UnexposedExpr", "CXXThisExpr")
    helper = callee(invoke, helper_ref, "CXXMethod")
    require(cap.signature(this) == "const " + cap.signature(parent(conversion)) + " *"
            and cap.signature(adjustment) == "const " + cap.signature(parent(helper)) + " *",
            "different implicit base receiver")
    _, _, load, flag, base, inner = chain(helper, "CompoundStmt", "ReturnStmt", "UnexposedExpr",
        "MemberRefExpr", "UnexposedExpr", "MemberRefExpr")
    payload, terminal = field(inner), field(flag)
    require(cap.usr(parent(payload)) == cap.usr(parent(helper)) and cap.signature(terminal) == "bool"
            and cap.signature(load) == "bool" and cap.signature(base) == "const " + cap.signature(parent(terminal))
            and cap.usr(c.getCursorReferenced(base)) == cap.usr(payload), "different terminal field path")

    definitions = []
    for function in (method, conversion, helper):
        const = function is not method or update is None
        signature = "bool () const noexcept" if const else "bool () noexcept"
        require(cap.signature(function) == signature and bool(c.CXXMethod_isConst(function)) == const
                and not c.CXXMethod_isVirtual(function) and not c.CXXMethod_isStatic(function)
                and c.isCursorDefinition(function), "unsupported conversion method")
        cap.method(function)
        header, body = next(reversed(cap.bodies.values()))
        definitions.append(dict(id=header["owner"]["canonical_inventory_id"], owner=cap.record(parent(function)),
                                source=context.extent(c, function), sha256=digest([header, body])))

    path = []

    def add(owner, edge, kind):
        record = cap.records[cap.record(owner)]
        target = cap.records[edge["record"]] if edge["record"] is not None else None
        path.append(dict(kind=kind, owner=record["identity"], extent=record["size_bytes"],
                         target=target["identity"] if target else None,
                         usr=edge["usr"] if kind == "field" else target["identity"]["usr"],
                         offset_bits=edge["offset_bits"], size=target["size_bytes"] if target else edge["size_bytes"],
                         source=edge["extent"], sha256=digest(edge)))

    def member(decl, child):
        owner = parent(decl)
        fields = [e for e in cap.records[cap.record(owner)]["fields"] if e["usr"] == cap.usr(decl)]
        require(len(fields) == 1, "missing conversion field declaration")
        edge, = fields
        require(not edge["bit_field"] and not any(edge["declared_CV_mutable"].values())
                and edge["record"] == (cap.record(child) if child is not None else None)
                and not any(c.kind(a).endswith("Attr") for a in c.children(decl)),
                "unsupported conversion field")
        add(owner, edge, "field")

    def inherit(owner, target):
        subobject = cap.base(owner, cap.signature(target))
        require(cap.usr(subobject) == cap.usr(target), "different base specialization")
        edges = cap.records[cap.record(owner)]["bases"]
        require(len(edges) == 1, "repeated conversion base owner")
        edge, = edges
        add(owner, edge, "base")

    member(outer, parent(conversion))
    inherit(parent(conversion), parent(helper))
    member(payload, record_of(payload))
    current = record_of(payload)
    # Only follow a single unambiguous nonvirtual chain inside the payload.
    while cap.usr(current) != cap.usr(parent(terminal)):
        bases = []
        c.visitCXXBaseClasses(c.getCursorType(current), _Visitor(lambda b, _: bases.append(b) or 1), None)
        require(len(bases) == 1 and len(path) < 16, "ambiguous or deep conversion base path")
        target = record_of(bases[0])
        inherit(current, target)
        current = target
    member(terminal, None)
    return dict(definitions=definitions, path=path, address=8 + sum(e["offset_bits"] // 8 for e in path))


def _identity(item):
    return (isinstance(item, dict) and set(item) == {"cpp", "id", "usr"}
            and all(isinstance(v, str) and v for v in item.values())
            and sha256((item["usr"] + "|" + item["cpp"]).encode()).hexdigest() == item["id"])


def _hash(value):
    return isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def validate(read, layout, target):
    """Recheck the recorded shape and all offsets before allocating logical cells."""
    try:
        require(isinstance(read, dict) and set(read) == {"definitions", "path", "address"}, "invalid conversion capture")
        path, methods = read["path"], read["definitions"]
        require(type(path) is list and 5 <= len(path) <= 17
                and [e["kind"] for e in path] == ["field", "base", "field"] + ["base"] * (len(path) - 4) + ["field"]
                and type(methods) is list and len(methods) == 3 and methods[0]["id"] == target
                and len({d["id"] for d in methods}) == 3, "invalid conversion shape")
        for method, edge in zip(methods, path[:3], strict=True):
            _source(method["source"])
            require(set(method) == {"source", "id", "owner", "sha256"}
                    and method["id"].startswith("clang:") and method["owner"] == edge["owner"]["id"]
                    and _hash(method["sha256"]), "different conversion target")
        identity, size = layout["identity"], layout["size_bytes"]
        visited = set()
        offset = 0
        for i, edge in enumerate(path):
            _source(edge["source"])
            bits, width = edge["offset_bits"], edge["size"]
            require(set(edge) == {"kind", "owner", "extent", "target", "usr", "offset_bits", "size", "source", "sha256"}
                    and _identity(identity) and edge["owner"] == identity and identity["id"] not in visited
                    and type(edge["extent"]) is int and edge["extent"] == size
                    and type(bits) is int and bits >= 0 and bits % 8 == 0
                    and type(width) is int and 0 < width <= size - bits // 8
                    and isinstance(edge["usr"], str) and edge["usr"] and _hash(edge["sha256"]), "different conversion subobject")
            visited.add(identity["id"])
            identity, size = edge["target"], width
            offset += bits // 8
            if i + 1 < len(path):
                require(_identity(identity)
                        and (edge["kind"] == "field" or edge["usr"] == identity["usr"]),
                        "different conversion base")
        first = path[0]
        require(layout["fields"][first["usr"]] == dict(offset=first["offset_bits"] // 8,
                size=first["size"], type=first["target"]["cpp"],
                qualifiers=dict(const=False, volatile=False, mutable=False))
                and identity is None and size == 1 and type(read["address"]) is int and read["address"] == 8 + offset,
                "different conversion field or address")
    except (KeyError, TypeError, IndexError, AttributeError) as error:
        raise IRError("incomplete conversion projection") from error


def validate_node(node, *, function, **_):
    params = function["parameters"]
    require(len(params) == 1 and params[0]["type"]["kind"] == "reference"
            and node["variable"] == params[0]["id"] and node["type"] == function["result_type"] == BOOL,
            "invalid conversion receiver")
    record = params[0]["type"]["referent"]
    view = record.get("borrowed_getter", record.get("borrowed_update", {}))
    require("conversion" in view and node["projection"] == view["fingerprint"]
            and view["target"] == function["id"] and view["conversion"]["definitions"][0]["source"] == params[0]["source"],
            "unbound conversion read")


def objects(view):
    """Each selected base and field has its own four-cell lifetime block."""
    path = []
    for edge in view["conversion"]["path"]:
        step = dict(kind=edge["kind"], record_type_id=edge["owner"]["id"], record_usr=edge["owner"]["usr"],
                    usr=edge["usr"], offset_bits=edge["offset_bits"], source=edge["source"])
        path = [*path, step]
        if edge["target"] is not None:
            yield dict(kind="record", path=path, type=dict(kind="borrowed-subobject", **edge["target"]))
        else:
            yield dict(kind="scalar", path=path, type=dict(BOOL))


def allocate(record, node, fresh):
    """Allocate distinct logical locations even for zero-offset bases."""
    view = record.type.get("borrowed_getter", record.type.get("borrowed_update", {}))
    if "conversion" not in view:
        return
    parent = record
    slots = []
    for item in objects(view):
        parent = fresh(item["type"], node, parent=parent, projection_step=item["path"][-1])
        slots.append(parent)
    record.projected = tuple(slots)
