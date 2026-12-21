"""Opt-in compiler-instantiated lifecycle bodies, never synthetic CAPI cursors."""

import copy
import ctypes as C
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re

import cpp_contracts.contracts as contracts_package
from cpp_contracts.contracts import canonical_record_identity
from cpp_contracts.inventory import canonical_identity, selected_definition_cursors
from cpp_contracts.inventory.clang import Cursor, Type
from cpp_contracts.inventory.extract import digest, _definition_selection

from . import native
from .identity import implementation_identity
from .schema import IRError


@dataclass(frozen=True)
class NativeLifecycleDefinition:
    """Stable descriptor, sealed raw observation and genuine live owner CType.

    owner_type is valid only within the original TU lifetime. It supplies field
    and type facts, not a destructor cursor or an alternative implementation.
    capture_receipt retains the complete shared native capture separately from
    semantic IR, including its ephemeral raw addresses and observation hashes.
    """

    descriptor: dict
    owner_type: Type
    capture_receipt: dict


_FieldVisitor = C.CFUNCTYPE(C.c_uint, Cursor, C.c_void_p)
_POINTER = re.compile(r"0x[0-9a-fA-F]+\Z")
_NODE_KINDS = frozenset({
    "CompoundStmt", "IfStmt", "UnaryOperator", "BinaryOperator", "ImplicitCastExpr",
    "MemberExpr", "CXXThisExpr", "CXXOperatorCallExpr", "DeclRefExpr", "CallExpr",
    "CXXMemberCallExpr", "ParenExpr", "CXXBoolLiteralExpr", "IntegerLiteral",
    "ReturnStmt", "NullStmt", "CXXStaticCastExpr", "CXXFunctionalCastExpr",
    "CXXNullPtrLiteralExpr", "ConditionalOperator", "CXXThrowExpr",
})


def lifecycle_producer_identity():
    """Bind the public record-identity dependency as well as all IR sources."""
    value = {"core": implementation_identity(), "record_identity": [
        {"module": "cpp_contracts.contracts", "sha256": hashlib.sha256(Path(contracts_package.__file__).read_bytes()).hexdigest()},
        {"module": "cpp_contracts.contracts.source",
         "sha256": hashlib.sha256(Path(canonical_record_identity.__code__.co_filename).read_bytes()).hexdigest()}]}
    value["fingerprint"] = digest(value)
    return value


def lifecycle_selection(owners):
    """Validate explicit existing callable IDs; an empty selection does no work."""
    try:
        return _definition_selection(owners)
    except ValueError as error:
        raise IRError(str(error)) from error


def _fields(clang, type_, source):
    clang._bind("Type_visitFields", C.c_uint, Type, _FieldVisitor, C.c_void_p)
    result = []

    @_FieldVisitor
    def visit(cursor, _):
        type_ = clang.getCursorType(cursor)
        result.append({"usr": clang.string(clang.getCursorUSR(cursor)),
                       "name": clang.string(clang.getCursorSpelling(cursor)),
                       "type": {"qualType": clang.string(clang.getTypeSpelling(type_)),
                                "desugaredQualType": clang.string(clang.getTypeSpelling(clang.getCanonicalType(type_)))},
                       "location": source.location(clang.location(clang.getCursorLocation(cursor))),
                       "spelling_location": source.location(clang.location(clang.getCursorLocation(cursor), spelling=True)),
                       "source": source.extent(clang, cursor)})
        return 1

    clang.Type_visitFields(type_, visit, None)
    return result


def _index(capture):
    nodes, parents = {}, {}

    def walk(node, parent=None):
        if not isinstance(node, dict):
            return
        if "id" in node and "kind" in node:
            identifier = node["id"]
            # Clang can serialize an existing declaration again under another
            # native edge. Keep every occurrence; uniqueness is required only
            # for the concrete owner/body actually admitted below.
            nodes.setdefault(identifier, []).append(node)
            parents.setdefault(identifier, []).append(parent)
            parent = node
        for child in node.get("inner", []):
            walk(child, parent)

    walk(capture["ast"])
    return nodes, parents


def validate_lifecycle_descriptor(value):
    """Validate the sealed descriptor before an extension admits its body."""
    fields = {"schema_version", "kind", "id", "source_id", "source_usr", "owner", "native_kind",
              "mangling", "native_name", "noexcept", "type", "source", "pattern", "is_native_definition",
              "capi_cursor_available", "body_origin", "body", "body_source", "fields", "callees",
              "unsupported_kinds", "unresolved_references", "source_context",
              "capture_input_fingerprint", "producer", "proof_status", "fingerprint",
              "definition_buffer"}
    if (not isinstance(value, dict) or set(value) != fields or value.get("kind") != "native-lifecycle-definition"
            or type(value.get("schema_version")) is not int or value.get("schema_version") != 2
            or value.get("is_native_definition") is not True
            or value.get("capi_cursor_available") is not False
            or value.get("body_origin") != "original-TU-compiler-instantiation"
            or value.get("fingerprint") != digest({key: item for key, item in value.items() if key != "fingerprint"})):
        raise IRError("invalid native lifecycle definition evidence")
    if (not all(isinstance(value[key], dict) for key in ("owner", "pattern", "type", "source_context", "producer", "definition_buffer"))
            or not all(isinstance(value[key], str) and value[key] for key in (
                "source_id", "source_usr", "mangling", "native_name", "capture_input_fingerprint"))
            or not isinstance(value["fields"], list) or not isinstance(value["callees"], list)
            or not re.fullmatch(r"[0-9a-f]{64}", value["capture_input_fingerprint"])
            or not isinstance(value["producer"].get("fingerprint"), str)
            or value["producer"]["fingerprint"] != digest({key: item for key, item in value["producer"].items()
                                                          if key != "fingerprint"})
            or not isinstance(value["producer"].get("core"), dict)
            or value.get("proof_status") != "unproved"):
        raise IRError("invalid native lifecycle descriptor metadata")
    if (not re.fullmatch(r"clang:[0-9a-f]{64}", value["source_id"])
            or any(not isinstance(value["owner"].get(key), str) or not value["owner"][key]
                   for key in ("id", "usr", "cpp", "selected_method_id", "selected_method_usr"))
            or value["definition_buffer"].get("path") != value["pattern"].get("source", {}).get("begin", {}).get("file")
            or not isinstance(value["definition_buffer"].get("sha256"), str)
            or not re.fullmatch(r"[0-9a-f]{64}", value["definition_buffer"]["sha256"])):
        raise IRError("native lifecycle source/record/buffer identity is incomplete")
    identity = {"source_id": value.get("source_id"), "source_usr": value.get("source_usr"),
                "record_usr": value.get("owner", {}).get("usr"),
                "kind": value.get("native_kind"), "mangling": value.get("mangling"), "type": value.get("type")}
    if (value.get("id") != "native-lifecycle:" + digest(identity)
            or value.get("native_kind") != "CXXDestructorDecl"
            or value.get("pattern", {}).get("id") != value.get("source_id")
            or value.get("pattern", {}).get("usr") != value.get("source_usr")
            or value.get("pattern", {}).get("relation") != "TemplateInstantiationPattern"
            or type(value.get("noexcept")) is not bool
            or not isinstance(value.get("body"), dict) or value["body"].get("kind") != "CompoundStmt"
            or not isinstance(value.get("unsupported_kinds"), list)
            or not isinstance(value.get("unresolved_references"), list)):
        raise IRError("native lifecycle identity or body evidence differs")
    return value


def validate_lifecycle_capture_receipt(value, *, descriptor):
    """Validate a separate raw observation seal against its stable descriptor.

    This detects corruption and cross-context attachment, not authenticity. The
    producer establishes correspondence with the guarded original capture.
    """
    validate_lifecycle_descriptor(descriptor)
    fields = {"schema_version", "kind", "definitions", "capture", "producer_fingerprint", "fingerprint"}
    if (not isinstance(value, dict) or set(value) != fields
            or type(value.get("schema_version")) is not int or value["schema_version"] != 1
            or value.get("kind") != "native-lifecycle-capture-receipt"
            or value.get("fingerprint") != digest({key: item for key, item in value.items() if key != "fingerprint"})
            or not isinstance(value.get("definitions"), list) or not value["definitions"]
            or not isinstance(value.get("capture"), dict)):
        raise IRError("invalid native lifecycle capture receipt or descriptor binding")
    bindings, capture = value["definitions"], value["capture"]
    if (any(not isinstance(item, dict) or set(item) != {"id", "fingerprint"}
            or not isinstance(item.get("id"), str) or not re.fullmatch(r"native-lifecycle:[0-9a-f]{64}", item["id"])
            or not isinstance(item.get("fingerprint"), str) or not re.fullmatch(r"[0-9a-f]{64}", item["fingerprint"])
            for item in bindings)
            or len({item["id"] for item in bindings}) != len(bindings)
            or bindings != sorted(bindings, key=lambda item: item["id"])
            or {"id": descriptor["id"], "fingerprint": descriptor["fingerprint"]} not in bindings
            or capture.get("kind") != "native-ast-capture" or capture.get("schema_version") != 1
            or capture.get("proof_status") != "unproved"
            or capture.get("fingerprint") != digest({key: item for key, item in capture.items() if key != "fingerprint"})
            or capture.get("input_fingerprint") != descriptor["capture_input_fingerprint"]
            or capture.get("source_context") != descriptor["source_context"]
            or capture.get("implementation") != descriptor["producer"]["core"]
            or not isinstance(capture.get("raw_sha256"), str) or not re.fullmatch(r"[0-9a-f]{64}", capture["raw_sha256"])
            or not isinstance(capture.get("ast"), dict) or capture["ast"].get("kind") != "TranslationUnitDecl"
            or not isinstance(capture.get("vfs"), dict) or capture["vfs"].get("fallthrough") is not False
            or value["producer_fingerprint"] != descriptor["producer"]["fingerprint"]):
        raise IRError("invalid native lifecycle capture receipt or descriptor binding")
    return value


def _span(node, locations):
    location = locations.get((node.get("id"), node.get("kind")))
    if not location:
        raise IRError("native lifecycle node has no captured source range")
    value = copy.deepcopy(location["range"])
    # Native ordinary locations share the same underlying point for spelling
    # and expansion. deepcopy preserves that alias; each coordinate needs its
    # own endpoint before adding the final token length exactly once.
    value["end"] = {key: dict(point) if isinstance(point, dict) else point
                    for key, point in value["end"].items()}
    raw = node.get("range", {}).get("end", {})
    for key in ("spelling", "expansion"):
        endpoint = value.get("end", {}).get(key)
        token = raw.get(key + "Loc", raw)
        if endpoint is None or type(token.get("tokLen")) is not int:
            raise IRError("native lifecycle node has an incomplete source range")
        endpoint["offset"] += token["tokLen"]
    if any(value.get("begin", {}).get(key) is None for key in ("spelling", "expansion")):
        raise IRError("native lifecycle node has an incomplete source range")
    return value


def _primary(clang, tu, source, record_cursor, patterns, locations):
    # The compiler's explicit instantiation-pattern edge establishes ownership.
    # Source anchors/type then join its original CAPI declaration. No generic
    # body or textual member lookup supplies the instantiated implementation.
    template = clang.getSpecializedCursorTemplate(record_cursor)
    if clang.kind(template) not in {"ClassTemplate", "ClassTemplatePartialSpecialization"}:
        raise IRError("native lifecycle owner has no authoritative source template")
    candidates = [child for child in clang.children(template) if clang.kind(child) == "CXXDestructor"]
    declarations = native._declarations(clang, tu, source, [(cursor, {}) for cursor in candidates])
    joins = native._joins(patterns, list(locations.values()), declarations)
    matches = [join for join in joins if join["status"] == "joined"]
    if len(matches) != 1:
        raise IRError("native lifecycle instantiation pattern has no unique original CAPI declaration join")
    identifier = matches[0]["target_id"]
    source_candidates = [cursor for cursor in candidates if canonical_identity(clang, cursor, source)[0] == identifier]
    if len(source_candidates) != 1:
        raise IRError("native lifecycle source pattern is ambiguous")
    cursor = source_candidates[0]
    if not clang.isCursorDefinition(cursor) or clang.CXXMethod_isDefaulted(cursor) or clang.CXXMethod_isDeleted(cursor):
        raise IRError("native lifecycle source pattern is not an explicit user definition")
    return {"id": identifier, "usr": canonical_identity(clang, cursor, source)[1],
            "source": source.extent(clang, cursor), "relation": "TemplateInstantiationPattern"}


def _body(body, locations, declarations, fields):
    """Preserve native structure while replacing ephemeral handles with joins."""
    local, unsupported, unresolved, references = {}, set(), [], {}

    def number(node, path="body"):
        if not isinstance(node, dict):
            return
        if "id" in node and "kind" in node:
            local[node["id"]] = path
        for index, child in enumerate(node.get("inner", [])):
            number(child, path + "/" + str(index))

    number(body)

    def reference(identifier):
        if identifier in local:
            return {"local_node": local[identifier]}
        if identifier in declarations:
            record = declarations[identifier]
            references[record["id"]] = record
            return {"declaration": copy.deepcopy(record)}
        if identifier in fields:
            return {"field": copy.deepcopy(fields[identifier])}
        unresolved.append("unjoined native declaration reference")
        return {"unsupported_reference": "unjoined native declaration"}

    def normalize(value, field=None):
        if isinstance(value, list):
            return [normalize(item, field) for item in value]
        if isinstance(value, dict):
            result = {}
            for key, child in value.items():
                if key == "id" and isinstance(child, str) and _POINTER.fullmatch(child):
                    result[key] = reference(child)
                elif key in {"range", "loc"} and "kind" in value and "id" in value:
                    result[key] = (_span(value, locations) if key == "range" else
                                   copy.deepcopy(locations.get((value["id"], value["kind"]), {}).get("location")))
                else:
                    result[key] = normalize(child, key)
            if "kind" in value and value.get("id") in local and value["kind"] not in _NODE_KINDS:
                unsupported.add(value["kind"])
            return result
        if isinstance(value, str) and field != "value" and _POINTER.fullmatch(value):
            return reference(value)
        return value

    normalized = normalize(body)
    return normalized, sorted(unsupported), sorted(set(unresolved)), sorted(references.values(), key=lambda item: item["id"])


def capture_lifecycle_definitions(clang, tu, source, source_context, *, owners, expected=None):
    """Return actual native user-destructor definitions for explicit concrete owners.

    This establishes record/body ownership only. C++ automatic cleanup scheduling
    and native-body semantics belong to an independently versioned extension.
    No native frontend runs when owners is empty. Unknown or ambiguous ownership
    fails; unsupported body kinds/references remain explicit in the descriptor.
    """
    lifecycle_selection(owners)
    if not owners:
        return []
    if not isinstance(source_context, dict):
        raise IRError("native lifecycle definitions require verified source context")
    selected = tuple(source_context.get("selected_definitions", []))
    supporting = dict((record["id"], (cursor, record)) for cursor, record in
                      selected_definition_cursors(clang, tu, source, selected))
    if not set(owners) <= set(supporting):
        raise IRError("native lifecycle owners must be explicitly selected concrete definitions")
    producer = lifecycle_producer_identity()
    native._context(clang, tu, source, source_context)
    native._snapshot(clang, tu, source, source_context["dependencies"], 64 * 1024 * 1024)
    capture = native.capture_native_ast(clang, tu, source, source_context)
    if capture.get("fingerprint") != digest({key: value for key, value in capture.items() if key != "fingerprint"}):
        raise IRError("native lifecycle capture fingerprint mismatch")
    if capture["source_context"] != source_context or capture["vfs"]["fallthrough"] is not False:
        raise IRError("native lifecycle capture context differs")
    if capture["implementation"] != producer["core"]:
        raise IRError("native lifecycle producer differs from the frozen capture implementation")
    nodes, parents = _index(capture)
    locations = {(item["json_id"], item["kind"]): item for item in capture["source_locations"]}
    joins = {item["json_id"]: item["target_id"] for item in capture["declaration_joins"] if item["status"] == "joined"}
    declaration_records = {item["id"]: item for item in capture["declarations"]}
    references = {identifier: declaration_records[target] for identifier, target in joins.items()}
    definitions = {}
    for owner in owners:
        cursor, selected_record = supporting[owner]
        if clang.kind(cursor) not in {"CXXConstructor", "CXXMethod", "CXXConversion"}:
            raise IRError("native lifecycle owner must be a concrete constructor or method")
        record_cursor = clang.getCursorSemanticParent(cursor)
        if clang.kind(record_cursor) not in {"StructDecl", "ClassDecl"}:
            raise IRError("native lifecycle owner has no concrete CAPI record")
        owner_type = clang.getCursorType(record_cursor)
        record_identity = canonical_record_identity(clang, owner_type, source)
        records = {}
        for key, target in joins.items():
            if target != owner:
                continue
            for node, parent in zip(nodes.get(key, []), parents.get(key, [])):
                if (not parent or parent.get("kind") != "ClassTemplateSpecializationDecl"
                        or not parent.get("completeDefinition")):
                    continue
                previous = records.setdefault(parent["id"], parent)
                if previous != parent:
                    raise IRError("native lifecycle concrete owner has conflicting native occurrences")
        if len(records) != 1:
            raise IRError("native lifecycle owner needs a unique concrete canonical declaration join")
        record = next(iter(records.values()))
        if not record or record.get("kind") != "ClassTemplateSpecializationDecl" or not record.get("completeDefinition"):
            raise IRError("native lifecycle owner needs an actual complete specialization parent")
        data = record.get("definitionData", {})
        if record.get("bases") or data.get("isPolymorphic") or record.get("tagUsed") == "union":
            raise IRError("native lifecycle bases, virtual members or unions require separate rules")
        destructors = [item for item in record.get("inner", []) if item.get("kind") == "CXXDestructorDecl"]
        if len(destructors) != 1:
            raise IRError("native lifecycle prospective or multiple destructors are unsupported")
        destructor = destructors[0]
        if (destructor.get("isImplicit") or destructor.get("explicitlyDefaulted") or destructor.get("isDeleted")
                or destructor.get("virtual") or not destructor.get("mangledName")):
            raise IRError("native lifecycle requires one explicit nonvirtual user destructor")
        prototypes = {"void ()": False, "void () noexcept": True, "void () noexcept(false)": False}
        prototype = destructor.get("type", {}).get("qualType")
        if prototype not in prototypes:
            raise IRError("native lifecycle destructor prototype is outside the pinned void/no-argument format")
        bodies = [item for item in destructor.get("inner", []) if item.get("kind") == "CompoundStmt"]
        if len(bodies) != 1 or len(destructor.get("inner", [])) != 1:
            raise IRError("native lifecycle destructor needs one complete user body and no unhandled children")
        patterns = nodes.get(destructor.get("TemplateInstantiationPattern"), [])
        if not patterns or any(pattern.get("kind") != "CXXDestructorDecl" for pattern in patterns):
            raise IRError("native lifecycle destructor has no exact native instantiation-pattern edge")
        primary = _primary(clang, tu, source, record_cursor, patterns, locations)
        fields = _fields(clang, owner_type, source)
        native_fields = [item for item in record.get("inner", []) if item.get("kind") == "FieldDecl"]
        if len(fields) != len(native_fields):
            raise IRError("native lifecycle actual field sets differ")
        field_joins = {}
        for field, node in zip(fields, native_fields):
            actual = locations.get((node["id"], node["kind"]), {}).get("location")
            wanted = {key: {part: field[key + "_location" if key == "spelling" else "location"][part]
                            for part in ("file", "offset")} for key in ("spelling", "expansion")}
            if (not field["usr"] or actual != wanted or field["name"] != node.get("name")
                    or not set(field["type"].values()).intersection(node.get("type", {}).values())
                    or node.get("isBitfield") or node.get("isMutable")):
                raise IRError("native lifecycle field has no exact actual CAPI declaration/type join")
            field_joins[node["id"]] = field
        body, unknown, unresolved, callees = _body(bodies[0], locations, references, field_joins)
        identity = {"source_id": primary["id"], "source_usr": primary["usr"], "record_usr": record_identity["usr"],
                    "kind": destructor["kind"], "mangling": destructor["mangledName"], "type": destructor.get("type")}
        descriptor = {"schema_version": 2, "kind": "native-lifecycle-definition",
                      "id": "native-lifecycle:" + digest(identity), "source_id": primary["id"], "source_usr": primary["usr"],
                      "owner": {**record_identity, "selected_method_id": owner,
                                "selected_method_usr": selected_record["selected_usr"]},
                      "native_kind": destructor["kind"], "mangling": destructor["mangledName"],
                      "native_name": destructor.get("name"), "noexcept": prototypes[prototype],
                      "type": copy.deepcopy(destructor["type"]), "source": _span(destructor, locations),
                      "pattern": primary, "is_native_definition": True, "capi_cursor_available": False,
                      "body_origin": "original-TU-compiler-instantiation", "body": body,
                      "body_source": _span(bodies[0], locations), "fields": fields, "callees": callees,
                      "definition_buffer": {"path": primary["source"]["begin"]["file"], "sha256": hashlib.sha256(
                          clang.file_contents(tu.handle, source.absolute(primary["source"]["begin"]["file"]))).hexdigest()},
                      "unsupported_kinds": unknown, "unresolved_references": unresolved,
                      "source_context": copy.deepcopy(source_context),
                      "capture_input_fingerprint": capture["input_fingerprint"],
                      "producer": producer, "proof_status": "unproved"}
        descriptor["fingerprint"] = digest(descriptor)
        validate_lifecycle_descriptor(descriptor)
        identifier = descriptor["id"]
        if identifier in definitions and definitions[identifier][0] != descriptor:
            raise IRError("native lifecycle selected owners conflict for one definition")
        definitions[identifier] = descriptor, owner_type
    native._context(clang, tu, source, source_context)
    native._snapshot(clang, tu, source, source_context["dependencies"], 64 * 1024 * 1024)
    if any(source.absolute(path).read_bytes() != data for path, data in getattr(tu, "native_role_availability", {}).items()):
        raise IRError("native lifecycle driver-only dependency changed")
    if lifecycle_producer_identity() != producer:
        raise IRError("native lifecycle producer changed during capture")
    descriptors = [definitions[key][0] for key in sorted(definitions)]
    if expected is not None:
        if not isinstance(expected, list):
            raise IRError("native lifecycle historical evidence must be a descriptor list")
        for item in expected:
            validate_lifecycle_descriptor(item)
        if descriptors != expected:
            raise IRError("native lifecycle historical definition evidence differs")
    receipt = {"schema_version": 1, "kind": "native-lifecycle-capture-receipt",
               "definitions": [{"id": item["id"], "fingerprint": item["fingerprint"]} for item in descriptors],
               "capture": copy.deepcopy(capture), "producer_fingerprint": producer["fingerprint"]}
    receipt["fingerprint"] = digest(receipt)
    for descriptor in descriptors:
        validate_lifecycle_capture_receipt(receipt, descriptor=descriptor)
    return [NativeLifecycleDefinition(*definitions[key], receipt) for key in sorted(definitions)]
