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
