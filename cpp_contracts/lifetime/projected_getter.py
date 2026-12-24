"""Borrow selected paths of a complete polymorphic object for a getter or guarded update."""

from cpp_contracts.contracts import canonical_record_identity
from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError

from .boundary import declared_field
from .getter_mir import capture_read
from .member import capture_members, require


def project(lowerer, method):
    """Return None for ordinary records. The general record rules stay unchanged."""
    c = lowerer.clang
    if (c.kind(method) != "CXXMethod"
            or c.CXXMethod_isVirtual(method) or c.Cursor_getNumArguments(method)
            or not c.isCursorDefinition(method)):
        return None
    owner = c.getCursorSemanticParent(method)
    members = c.children(owner)
    destructors = [m for m in members if c.kind(m) == "CXXDestructor" and c.CXXMethod_isVirtual(m)]
    if not destructors:
        return None
    usr = c.string(c.getCursorUSR(method))
    try:
        require(len(destructors) == 1 and not c.CXXMethod_isDeleted(destructors[0]),
                "requires one nondeleted virtual destructor")
        require(not any(c.kind(m).endswith("Attr") for m in members), "unsupported record attribute")
        result_type = c.getCanonicalType(c.getCursorResultType(method))
        require(c.string(c.getTypeSpelling(result_type)) in {"bool", "unsigned long"},
                "expected a supported scalar result")
        observed = capture_members(c, lowerer.tu, lowerer.source, owner, {usr})
        target = observed["methods"][usr]
        layout = observed["layout"]
        identity = canonical_record_identity(c, c.getCursorType(owner), lowerer.source)
        destructor = canonical_identity(c, destructors[0], lowerer.source)[0]
        require(layout["identity"] == identity and target["id"] == lowerer.entry["id"],
                "different method or receiver")
        data = dict(target=target["id"], layout=layout, destructor=destructor)
        key = "borrowed_getter"
        if target["result"] == "bool":
            from .conversion_path import capture
            from .borrowed_capture import BorrowedCapture
            from .projected_update import capture_update
            update = None
            if not c.CXXMethod_isConst(method):
                key = "borrowed_update"
                update = capture_update(BorrowedCapture(c, lowerer.tu, lowerer.source), method)
            data["conversion"] = capture(c, lowerer.tu, lowerer.source, method, update=update)
            if update is None:
                record = dict(kind="record", **identity, fields=[], destructor=destructor,
                              borrowed_getter=dict(**data, fingerprint=digest(data)))
                validate_record(record)
                return record
            field_usr = c.string(c.getCursorUSR(update.field))
            data["call_source"] = lowerer.source.extent(c, update.call)
        else:
            read = capture_read(c, lowerer.tu, lowerer.source, method)
            field_usr = read["field"]["usr"]
            require(target["id"] == read["id"] and target["source"] == read["source"]
                    and read["owner"] == identity["usr"] and field_usr in layout["fields"]
                    and 8 + layout["fields"][field_usr]["offset"] == read["address"],
                    "different method, receiver or field address")
            data["read_sha256"] = digest(read)
        selected = [m for m in members if c.kind(m) == "FieldDecl" and c.string(c.getCursorUSR(m)) == field_usr]
        require(len(selected) == 1, "missing receiver field declaration")
        field = selected[0]
        lowerer.default_member_initializer(field)
        facts = declared_field(c, field)
        require(all(v is False for v in facts.values()),
                "expected ordinary unsigned field")
        descriptor = dict(name=c.string(c.getCursorSpelling(field)), usr=field_usr,
                          source=lowerer.source.extent(c, field), type=lowerer.type(c.getCursorType(field), field))
        data.update(field=field_usr, declaration_sha256=digest(descriptor))
        record = dict(kind="record", **identity, fields=[descriptor], destructor=destructor)
        record[key] = dict(**data, fingerprint=digest(data))
        validate_record(record)
        lowerer.entry_declared_fields = {(identity["id"], descriptor["usr"]): facts}
        return record
    except IRError as error:
        lowerer.fail(method, "unsupported borrowed member: " + str(error))


def validate_record(record):
    update = "borrowed_update" in record
    view = record["borrowed_update" if update else "borrowed_getter"]
    conversion = isinstance(view, dict) and "conversion" in view
    keys = {"target", "layout", "destructor", "fingerprint"}
    if update:
        keys.update({"conversion", "call_source", "field", "declaration_sha256"})
    else:
        keys.update({"conversion"} if conversion else {"field", "read_sha256", "declaration_sha256"})
    require(isinstance(view, dict) and set(view) == keys
            and isinstance(view["target"], str) and view["target"].startswith("clang:")
            and view["fingerprint"] == digest({k: v for k, v in view.items() if k != "fingerprint"})
            and view["destructor"] == record["destructor"] and len(record["fields"]) == (0 if conversion and not update else 1),
            "invalid borrowed member binding")
    layout = view["layout"]
    require(isinstance(layout, dict) and layout.get("identity") == {k: record[k] for k in ("id", "usr", "cpp")}
            and type(layout.get("size_bytes")) is int and layout["size_bytes"] > 0
            and type(layout.get("align_bytes")) is int and layout["align_bytes"] > 0
            and isinstance(layout.get("virtual_destructor"), str) and layout["virtual_destructor"]
            and isinstance(layout.get("fields"), dict), "invalid borrowed getter layout")
    spans = []
    for field in layout["fields"].values():
        require(isinstance(field, dict) and type(field.get("offset")) is int and type(field.get("size")) is int,
                "missing borrowed field extent")
        begin, end = field["offset"], field["offset"] + field["size"]
        require(0 <= begin < end <= layout["size_bytes"] and all(end <= a or begin >= b for a, b in spans),
                "invalid or overlapping borrowed field extent")
        spans.append((begin, end))
    if conversion:
        from .conversion_path import validate
        validate(view["conversion"], layout, view["target"])
        if not update:
            return
        from cpp_contracts.ir.schema import _source
        _source(view["call_source"])
        require(view["field"] != view["conversion"]["path"][0]["usr"], "overlapping update and test")
    else:
        require(isinstance(view["read_sha256"], str) and len(view["read_sha256"]) == 64, "missing read hash")
    selected, = record["fields"]
    field = layout["fields"].get(selected["usr"])
    scalar = selected["type"]
    require(view["field"] == selected["usr"] and view["declaration_sha256"] == digest(selected)
            and field is not None
            and field.get("qualifiers") == dict(const=False, volatile=False, mutable=False)
            and field.get("type") == "unsigned long" and field["size"] == 8
            and scalar == dict(kind="integer", cpp=field["type"], bits=8 * field["size"], signed=False),
            "different borrowed getter field")


def validate_use(function, record):
    """Never treat a projection as a by-value, constructed or callable receiver."""
    params = function["parameters"]
    view = record.get("borrowed_getter", record.get("borrowed_update"))
    require(function["id"] == view["target"] and len(params) == 1
            and params[0]["type"] == dict(kind="reference", referent=record, category="lvalue")
            and function["body"]["op"] == "borrowed-entry-boundary", "projected getter escaped its receiver")
    body = function["body"]["body"]
    if "borrowed_update" in record:
        from .projected_update import validate_body
        validate_body(body, function, record)
        return
    require(body["op"] == "scope" and len(body["statements"]) == 1, "unexpected projected getter body")
    result = body["statements"][0]
    if result["op"] == "full-expression":
        result = result["body"]
    if "conversion" in record["borrowed_getter"]:
        from .conversion_path import OPERATION, validate_node
        require(result["op"] == "return" and result["value"] and result["value"]["op"] == OPERATION,
                "unexpected conversion return")
        validate_node(result["value"], function=function)
        return
    require(result["op"] == "return" and result["value"] and result["value"]["op"] == "load",
            "unexpected projected getter return")
    load = result["value"]
    place = load["place"]
    field, = record["fields"]
    require(place["op"] == "field" and place["name"] == field["name"]
            and place["receiver"]["op"] == "record-reference" and place["receiver"]["type"] == record
            and place["receiver"]["variable"] == params[0]["id"]
            and load["type"] == field["type"] == place["type"] == function["result_type"],
            "unexpected projected getter read")
