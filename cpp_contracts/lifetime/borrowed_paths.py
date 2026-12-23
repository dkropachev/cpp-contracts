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


def _method(record, method_id, buffers):
    method = _one(record["methods"], lambda m: m["canonical_inventory_id"] == method_id)
    _check(method_id and method["kind"] in {"CXXMethod", "CXXConversion"}
           and method["parent_usr"] == record["identity"]["usr"]
           and method["virtual"] is False and method["declared_method_static"] is False
           and method["body_origin"] != "template-pattern", "unsupported borrowed method")
    _source(method, buffers)
    return method


def _resolve(records, buffers, receiver, method_id, path):
    key = receiver
    record = _record(records, key, buffers)
    method = _method(record, method_id, buffers)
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


def _body_node(container, nodes, occurrence_id):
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
           and selected["occurrence_path"][0] == bodies[0],
           "missing or ambiguous occurrence in method body")
    return selected


def _field_declaration(edge):
    return {k: v for k, v in edge.items() if k not in {"declared_CV_mutable", "initializer_nodes", "record"}}


def _in_method(node, method, buffers):
    _source(node, buffers)
    extent = node["source_slice"]
    owner = method["source_slice"]
    _check(extent["buffer"] == owner["buffer"] and owner["begin_offset"] <= extent["begin_offset"]
           and extent["end_offset"] <= owner["end_offset"], "member outside method source")


def _definition(method, container, callable_record):
    definition = {k: v for k, v in method.items() if k != "virtual"}
    _check(callable_record["status"] == "observed-native-definition" and definition["is_definition"] is True
           and definition["usr"] and definition["observation_id"] and digest(definition) == digest(container["owner"])
           == digest(callable_record["definition"]) == digest(callable_record["declaration"]),
           "method definition differs from borrowed receiver")
    return definition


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
        method = _definition(result["method"], container, callable_record)
        member = _body_node(container, callable_record["nodes"], occurrence_id)
        _check(member["kind"] == "MemberRefExpr" and member["native_child_count"] == 0,
               "expected a leaf member reference")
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


def _receiver_call(container, body, occurrence, edge, callee, buffers):
    """Resolve one no-argument call on a field or a nonvirtual base of this."""
    owner = container["owner"]
    nodes = {node["occurrence_id"]: node for node in body["nodes"]}
    call = _body_node(container, body["nodes"], occurrence)

    def child(node):
        _check(node["native_child_count"] == 1, "expected one receiver child")
        item = nodes[node["child_occurrences"][0]]
        _in_method(item, owner, buffers)
        inner, outer = item["source_slice"], node["source_slice"]
        _check(outer["begin_offset"] <= inner["begin_offset"] and inner["end_offset"] <= outer["end_offset"],
               "receiver outside enclosing expression")
        return item

    _in_method(call, owner, buffers)
    _check(call["kind"] == "CallExpr", "expected member call")
    function = child(call)
    _check(function["kind"] == "MemberRefExpr", "expected bound member function")
    for node in (call, function):
        _check(node["referenced_observation"] == callee["observation_id"]
               and digest(node["referenced"]) == digest(callee), "borrowed call target differs")
    target = child(function)
    receiver = child(target) if target["kind"] == "UnexposedExpr" else target
    _check(receiver["native_child_count"] == 0 and callee["declared_method_const"] is True,
           "expected leaf receiver for a const method")
    expected_type = "const " + edge["edge"]["canonical_signature"]
    if edge["kind"] == "field":
        field = _field_declaration(edge["edge"])
        _check(receiver["kind"] == "MemberRefExpr" and field["observation_id"]
               and digest(receiver["referenced"]) == digest(field) == digest(target["referenced"])
               and target["canonical_signature"] == expected_type
               and receiver["canonical_signature"] in (field["canonical_signature"], expected_type),
               "borrowed call receiver field differs")
    else:
        _check(target["kind"] == "UnexposedExpr" and receiver["kind"] == "CXXThisExpr"
               and receiver["canonical_signature"] == "const " + edge["owner"]["cpp"] + " *"
               and target["canonical_signature"] == expected_type + " *"
               and owner["declared_method_const"] is True, "borrowed base receiver differs")
    return deepcopy({"call": call, "function": function, "target": target, "receiver": receiver})


def observe_borrowed_calls(records, buffers, *, receiver, path, reviewed_digest, bodies,
                           reviewed_body_digests, call_occurrences, field_occurrences):
    """Follow explicitly selected inline calls and a terminal field expression.

    Supply ordered (container, callable record) pairs and an independent pin
    for each. Each call consumes one path edge. The last body must contain the
    field chain for all remaining edges. This describes syntax only.
    """
    try:
        count = len(call_occurrences)
        _check(0 < count < len(path) and len(bodies) == len(reviewed_body_digests) == count + 1,
               "wrong number of borrowed call bodies")
        _check(len({c["id"] for c, _ in bodies}) == len(bodies), "duplicate body container")
        result = observe_borrowed_path(records, buffers, receiver=receiver, path=path,
                                       method_id=bodies[0][0]["owner"]["canonical_inventory_id"],
                                       reviewed_digest=reviewed_digest)
        methods = []
        for index, ((container, body), pin) in enumerate(zip(bodies, reviewed_body_digests, strict=True)):
            _check(digest([container, body]) == pin, "unreviewed borrowed call body")
            key = result["edges"][index]["owner"]["id"]
            method = _method(records[key], container["owner"]["canonical_inventory_id"], buffers)
            methods.append(_definition(method, container, body))
        calls = [_receiver_call(*bodies[i], occurrence, result["edges"][i], methods[i + 1], buffers)
                 for i, occurrence in enumerate(call_occurrences)]
        container, body = bodies[-1]
        terminal = observe_borrowed_chain(
            records, buffers, receiver=result["edges"][count]["owner"]["id"],
            method_id=methods[-1]["canonical_inventory_id"], path=path[count:],
            reviewed_digest=reviewed_digest, container=container, callable_record=body,
            field_occurrences=field_occurrences, reviewed_body_digest=reviewed_body_digests[-1])
        _check([digest([c, b]) for c, b in bodies] == list(reviewed_body_digests), "borrowed call bodies changed")
        return {**result, "body_digests": list(reviewed_body_digests), "calls": calls, "terminal": terminal}
    except IRError:
        raise
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise IRError("incomplete borrowed call evidence") from error


def observe_borrowed_getter(records, buffers, *, receiver, path, bodies, reviewed_digest,
                            reviewed_body_digests, call_occurrences, field_occurrences, scalar):
    """Require the selected path to supply the sole return in each const body.

    Supports no-argument scalar getters, including an explicit bool conversion.
    The result is a declaration-relative layout observation only. In particular,
    an in-bounds offset says nothing about whether a subobject is active.
    """
    try:
        _check(scalar in {"bool", "unsigned long"} and len(bodies) == len(call_occurrences) + 1
               == len(reviewed_body_digests), "unsupported getter chain")
        common = dict(receiver=receiver, path=path, reviewed_digest=reviewed_digest,
                      field_occurrences=field_occurrences)
        if call_occurrences:
            result = observe_borrowed_calls(records, buffers, **common, bodies=bodies,
                                            reviewed_body_digests=reviewed_body_digests,
                                            call_occurrences=call_occurrences)
        else:
            container, body = bodies[0]
            result = observe_borrowed_chain(records, buffers, **common, container=container,
                                            method_id=container["owner"]["canonical_inventory_id"],
                                            callable_record=body, reviewed_body_digest=reviewed_body_digests[0])
        selections = [*call_occurrences, field_occurrences[-1]]
        for (container, body), selected in zip(bodies, selections, strict=True):
            method = container["owner"]
            _check(method["declared_method_const"] is True and
                   method["canonical_signature"] == scalar + " () const noexcept", "wrong getter type")
            nodes = {n["occurrence_id"]: n for n in body["nodes"]}
            expr = nodes[selected]
            _check(expr["canonical_signature"] in (scalar, "const " + scalar), "wrong returned scalar")
            parent = nodes[expr["parent_occurrence"]]
            if parent["kind"] == "UnexposedExpr":
                _in_method(parent, method, buffers)
                _check(parent["native_child_count"] == 1 and parent["canonical_signature"] == scalar
                       and digest(parent["referenced"]) == digest(expr["referenced"]), "redirected scalar read")
                parent = nodes[parent["parent_occurrence"]]
            if parent["kind"] == "CXXFunctionalCastExpr":
                _in_method(parent, method, buffers)
                _check(parent["native_child_count"] == 1 and parent["canonical_signature"] == scalar == "bool"
                       and expr["kind"] == "CallExpr" and expr["referenced"]["kind"] == "CXXConversion",
                       "unsupported getter cast")
                parent = nodes[parent["parent_occurrence"]]
            _check(parent["kind"] == "ReturnStmt" and parent["native_child_count"] == 1,
                   "selected expression is not returned directly")
            block = nodes[parent["parent_occurrence"]]
            _check(block["kind"] == "CompoundStmt" and block["parent_occurrence"] is None
                   and block["native_child_count"] == 1, "expected a single return statement")
            _in_method(parent, method, buffers)
            _in_method(block, method, buffers)

        offset = 0
        for step in result["edges"]:
            edge = step["edge"]
            bits = edge["offset_bits"]
            size = records[step["owner"]["id"]]["size_bytes"]
            _check(type(size) is int and type(bits) is int and 0 <= bits < 8 * size and bits % 8 == 0,
                   "invalid borrowed subobject offset")
            if step["kind"] == "field":
                width = edge["size_bytes"]
                _check(type(width) is int and 0 < width <= size - bits // 8 and edge["bit_field"] is False
                       and not any(edge["declared_CV_mutable"].values()), "unsupported getter field")
            offset += bits // 8
        _check(edge["canonical_signature"] == scalar and offset + width <= records[receiver]["size_bytes"],
               "terminal scalar or complete object layout differs")
        return {**result, "offset_bytes": offset, "size_bytes": width, "scalar": scalar}
    except IRError:
        raise
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise IRError("incomplete borrowed getter evidence") from error
