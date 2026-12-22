"""Join observed field and nonvirtual base paths without issuing lifetime evidence."""

from copy import deepcopy
import hashlib

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError


def _check(condition, message):
    if not condition:
        raise IRError(message)


def _one(rows, predicate):
    matches = [row for row in rows if predicate(row)]
    _check(len(matches) == 1, "missing or ambiguous borrowed path edge")
    return matches[0]


def _source(node, buffers):
    piece = node["source_slice"]
    _check(piece["status"] == "captured", "missing declaration source")
    name = piece["buffer"]
    data = buffers[name]
    begin, end = piece["begin_offset"], piece["end_offset"]
    _check(type(begin) is int and type(end) is int and 0 <= begin < end <= len(data),
           "invalid declaration extent")
    for side, offset in (("begin", begin), ("end", end)):
        point = node["extent"][side]
        _check(point["file"] == name and point["offset"] == offset, "declaration extent changed")
    _check(hashlib.sha256(data).hexdigest() == piece["buffer_sha256"]
           and data[begin:end].decode("utf-8") == piece["text"]
           and hashlib.sha256(data[begin:end]).hexdigest() == piece["bytes_sha256"],
           "borrowed declaration buffer changed")


def _record(records, key, buffers):
    record = records[key]
    identity, declaration = record["identity"], record["declaration"]
    actual = hashlib.sha256((identity["usr"] + "|" + identity["cpp"]).encode()).hexdigest()
    _check(key == identity["id"] == actual and identity["usr"] and identity["cpp"]
           and identity["usr"] == declaration["usr"], "borrowed record identity mismatch")
    _check(record["status"] == "observed-declaration" and declaration["is_definition"] is True
           and declaration["kind"] in {"ClassDecl", "StructDecl"}
           and declaration["body_origin"] != "template-pattern", "incomplete or unsupported borrowed record")
    _source(declaration, buffers)
    return record


def _resolve(records, buffers, receiver, method_id, path):
    key = receiver
    record = _record(records, key, buffers)
    method = _one(record["methods"], lambda m: m["canonical_inventory_id"] == method_id)
    _check(method_id and method["kind"] in {"CXXMethod", "CXXConversion"}
           and method["parent_usr"] == record["identity"]["usr"]
           and method["virtual"] is False and method["declared_method_static"] is False
           and method["body_origin"] != "template-pattern", "unsupported borrowed method")
    _source(method, buffers)
    _check(isinstance(path, (list, tuple)) and path and len(path) <= len(records), "empty or cyclic borrowed path")
    visited, edges = set(), []
    for index, (kind, target) in enumerate(path):
        _check(key not in visited and target, "invalid borrowed path")
        visited.add(key)
        identity = record["identity"]
        if kind == "base":
            edge = _one(record["bases"], lambda b: b["record"] == target)
            _check(edge["numeric_kind"] == 44 and edge["virtual"] is False and
                   type(edge["access"]) is int and edge["access"] in (1, 2, 3),
                   "unresolved or virtual base path")
        elif kind == "field":
            edge = _one(record["fields"], lambda f: f["usr"] == target)
            cv = edge["declared_CV_mutable"]
            _check(edge["kind"] == "FieldDecl" and edge["parent_usr"] == identity["usr"]
                   and set(cv) == {"const", "volatile", "mutable"}
                   and all(type(v) is bool for v in cv.values()), "unresolved field declaration")
        else:
            raise IRError("unknown borrowed path operation")
        _source(edge, buffers)
        edges.append({"owner": identity, "kind": kind, "edge": edge})
        if index + 1 < len(path):
            key = edge["record"]
            _check(key is not None, "cannot traverse a missing subobject")
            record = _record(records, key, buffers)
            _check(edge["canonical_signature"] == record["identity"]["cpp"],
                   "subobject canonical type differs")
        else:
            _check(kind == "field" and edge["record"] is None, "expected a terminal field")
    return deepcopy({"receiver": receiver, "method": method, "edges": edges, "outcome": "unproved",
                     "source_acceptance": False, "language_entry": "unresolved",
                     "pending": ["call-site selection and access rights", "subobject and alias provenance",
                                 "storage, lifetime and initialization", "runtime CV and owner shard",
                                 "source and emitted whole-store correspondence"]})


def observe_borrowed_path(records, buffers, *, receiver, method_id, path, reviewed_digest):
    """Match an explicit sequence of (base, record ID) and (field, USR) edges.

    Supply the original parsed buffers and an independently reviewed digest of
    the record map. A result describes declarations only. In particular a
    terminal field with no record link has no inferred scalar or union semantics.
    """
    try:
        _check(digest(records) == reviewed_digest, "unreviewed borrowed declarations")
        result = _resolve(records, buffers, receiver, method_id, path)
        _check(digest(records) == reviewed_digest, "borrowed declarations changed")
        return {**result, "records_digest": reviewed_digest}
    except IRError:
        raise
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise IRError("incomplete borrowed declaration evidence") from error


def _body_member(container, nodes, occurrence_id):
    """Consume the observer's preorder forest, preserving repeated metadata."""
    name = container["id"]
    count = container["native_root_children"]
    _check(isinstance(name, str) and name.startswith("capi-body/")
           and name.removeprefix("capi-body/").isascii() and name.removeprefix("capi-body/").isdigit()
           and container["metadata_hash_is_occurrence_identity"] is False, "invalid body container")
    _check(type(nodes) is list and type(count) is int and 0 < count <= len(nodes) <= 50000,
           "invalid body node count")
    pending = [([index], None) for index in reversed(range(count))]
    bodies = []
    selected = None
    for index, node in enumerate(nodes):
        _check(pending, "extra body occurrence")
        path, parent = pending.pop()
        key = name + "/" + ".".join(map(str, path))
        children = node["native_child_count"]
        _check(type(children) is int and 0 <= children <= len(nodes) - index - 1 - len(pending),
               "invalid native child count")
        _check(node["occurrence_id"] == key and node["parent_occurrence"] == parent
               and node["occurrence_path"] == path and all(type(i) is int for i in node["occurrence_path"])
               and node["child_occurrences"] == [f"{key}.{i}" for i in range(children)],
               "body child identity or order differs")
        if parent is None and node["kind"] in {"CompoundStmt", "CXXTryStmt"}:
            bodies.append(path[0])
        if key == occurrence_id:
            selected = node
        pending.extend((path + [i], key) for i in reversed(range(children)))
    _check(not pending and len(bodies) == 1 and selected is not None
           and selected["occurrence_path"][0] == bodies[0] and selected["kind"] == "MemberRefExpr"
           and selected["native_child_count"] == 0,
           "missing or ambiguous member in method body")
    return selected


def _field_declaration(edge):
    return {k: v for k, v in edge.items() if k not in {"declared_CV_mutable", "initializer_nodes", "record"}}


def _in_method(node, method, buffers):
    _source(node, buffers)
    extent = node["source_slice"]
    owner = method["source_slice"]
    _check(extent["buffer"] == owner["buffer"] and owner["begin_offset"] <= extent["begin_offset"]
           and extent["end_offset"] <= owner["end_offset"], "member outside method source")


def observe_borrowed_member(records, buffers, *, receiver, method_id, path, reviewed_digest,
                            container, callable_record, occurrence_id, reviewed_body_digest):
    """Join a specific source occurrence to the first field of a declaration path.

    A body digest covers the ordered pair [container, callable_record]. This
    requires an inline definition and a direct field as the first edge. The
    remaining edges describe declarations only, including private bases.
    """
    try:
        body = [container, callable_record]
        _check(digest(body) == reviewed_body_digest, "unreviewed method body")
        result = observe_borrowed_path(records, buffers, receiver=receiver, method_id=method_id,
                                       path=path, reviewed_digest=reviewed_digest)
        method = {k: v for k, v in result["method"].items() if k != "virtual"}
        _check(callable_record["status"] == "observed-native-definition" and method["is_definition"] is True
               and method["usr"] and method["observation_id"] and digest(method) == digest(container["owner"])
               == digest(callable_record["definition"]) == digest(callable_record["declaration"]),
               "method definition differs from borrowed receiver")
        member = _body_member(container, callable_record["nodes"], occurrence_id)
        _in_method(member, method, buffers)
        first = result["edges"][0]
        _check(first["kind"] == "field", "expected a direct field on the receiver")
        field = _field_declaration(first["edge"])
        _check(digest(member["referenced"]) == digest(field) and field["observation_id"], "member refers to a different field")
        occurrence = deepcopy(member)
        _check(digest(body) == reviewed_body_digest, "method body changed")
        return {**result, "member_occurrence": occurrence, "body_digest": reviewed_body_digest}
    except IRError:
        raise
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise IRError("incomplete borrowed member evidence") from error


def observe_borrowed_chain(records, buffers, *, receiver, method_id, path, reviewed_digest,
                           container, callable_record, field_occurrences, reviewed_body_digest):
    """Bind every field in a single nested member expression, in receiver order.

    Nonvirtual base steps are declaration edges. Single-child UnexposedExpr
    wrappers must reference the same input field. No cast kind, implicit
    receiver value or access permission is inferred from these wrappers.
    """
    try:
        _check(type(field_occurrences) in (tuple, list) and field_occurrences, "missing field occurrences")
        result = observe_borrowed_member(records, buffers, receiver=receiver, method_id=method_id,
                                         path=path, reviewed_digest=reviewed_digest, container=container,
                                         callable_record=callable_record, occurrence_id=field_occurrences[0],
                                         reviewed_body_digest=reviewed_body_digest)
        fields = [item["edge"] for item in result["edges"] if item["kind"] == "field"]
        _check(len(fields) == len(field_occurrences), "field count differs from declaration path")
        nodes = {node["occurrence_id"]: node for node in callable_record["nodes"]}
        current = result["member_occurrence"]
        members = [current]
        wrappers = []
        for target, field in zip(field_occurrences[1:], fields[1:], strict=True):
            source = current["referenced"]
            parent = nodes[current["parent_occurrence"]]
            while parent["kind"] == "UnexposedExpr":
                _check(parent["native_child_count"] == 1 and digest(parent["referenced"]) == digest(source),
                       "unresolved intermediate member expression")
                _in_method(parent, result["method"], buffers)
                wrappers.append(deepcopy(parent))
                parent = nodes[parent["parent_occurrence"]]
            _check(parent["kind"] == "MemberRefExpr" and parent["occurrence_id"] == target
                   and parent["native_child_count"] == 1, "selected member is not the next parent")
            _in_method(parent, result["method"], buffers)
            inner, outer = current["source_slice"], parent["source_slice"]
            _check(inner["buffer"] == outer["buffer"] and outer["begin_offset"] <= inner["begin_offset"]
                   and inner["end_offset"] < outer["end_offset"], "member source ranges are not nested")
            expected = _field_declaration(field)
            _check(expected["observation_id"] and digest(parent["referenced"]) == digest(expected),
                   "nested field declaration differs")
            current = deepcopy(parent)
            members.append(current)
        _check(digest([container, callable_record]) == reviewed_body_digest, "method body changed")
        return {**result, "field_occurrences": members, "intermediate_expressions": wrappers}
    except IRError:
        raise
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise IRError("incomplete member chain evidence") from error
