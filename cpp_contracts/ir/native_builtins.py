"""Opt-in selected compiler-builtin call facts; never callable body definitions."""

import copy
import ctypes as C
from dataclasses import dataclass
from functools import wraps
import hashlib
import json
import posixpath
from pathlib import Path
import re

from cpp_contracts.inventory import (canonical_identity, capture_query, function_cursors,
                                     selected_definition_cursors)
from cpp_contracts.inventory import native_roles
from cpp_contracts.inventory.clang import Type
from cpp_contracts.inventory.extract import _definition_selection, digest

from . import native
from .identity import implementation_identity
from .native_lifecycle import _span
from .schema import IRError


_TABLE = Path(__file__).with_name("native_builtins_v1.json")
_TABLE_SHA256 = "5cfdb0694d27d1268842d5aa172c430b0ec2b28f0453edbc50f427181b6e33c9"
_MATCH = 'match callExpr(callee(functionDecl(hasAttr("attr::Builtin")).bind("callee"))).bind("call")'
QUERIES = ("set bind-root false", "set traversal AsIs", "set output diag", _MATCH,
           "set output dump", _MATCH)
_POINTER = r"0x[0-9a-fA-F]+"
_TREE = re.compile(r"(?P<prefix>[ |`-]*)(?P<kind>[A-Za-z][A-Za-z0-9_]*)\b(?P<rest>.*)\Z")
_BUILTIN = re.compile(r"(?:\|-|`-)BuiltinAttr " + _POINTER + r" <<invalid sloc>> Implicit ([0-9]+)\Z")


def _checked_metadata(function):
    @wraps(function)
    def checked(*args, **kwargs):
        try:
            return function(*args, **kwargs)
        except (KeyError, TypeError, AttributeError, IndexError) as error:
            raise IRError("malformed native builtin evidence metadata") from error
    return checked


@dataclass(frozen=True)
class NativeBuiltinCall:
    """Stable plain descriptor and a separately sealed complete observation."""

    descriptor: dict
    capture_receipt: dict


def producer_identity():
    """Identify the installed producer, pinned table and native transport."""
    data = _TABLE.read_bytes()
    if hashlib.sha256(data).hexdigest() != _TABLE_SHA256:
        raise IRError("native builtin pinned table bytes differ")
    table = json.loads(data)
    value = {"core": implementation_identity(),
             "table": {"sha256": _TABLE_SHA256, "document": table},
             "transport": {"id": "selected-builtin-calls-v1", "queries": list(QUERIES),
                           "format": "clang22-builtin-call-diagnostic-and-dump-v1"}}
    value["fingerprint"] = digest(value)
    return value


def _seal(value):
    value["fingerprint"] = digest(value)
    return value


def _sealed(value):
    try:
        return isinstance(value, dict) and value.get("fingerprint") == digest(
            {key: item for key, item in value.items() if key != "fingerprint"})
    except (TypeError, ValueError, RecursionError):
        return False


def _point(location):
    return {key: location[key] for key in ("file", "offset")}


def _range(clang, cursor, source):
    extent = clang.getCursorExtent(cursor)
    return {edge: {mode: _point(source.location(clang.location(getter(extent), spelling=mode == "spelling")))
                   for mode in ("spelling", "expansion")}
            for edge, getter in (("begin", clang.getRangeStart), ("end", clang.getRangeEnd))}


def _current_inputs(source, dependencies):
    # The shared native replay can truthfully retain a historical original-TU
    # snapshot after disk changes. This opt-in current-call binding additionally
    # requires those original bytes to remain current, including cache hits.
    remaining = 64 * 1024 * 1024
    for item in dependencies:
        try:
            with source.absolute(item["path"]).open("rb") as stream:
                data = stream.read(remaining + 1)
        except OSError as error:
            raise IRError("native builtin current source dependency is unavailable") from error
        remaining -= len(data)
        if remaining < 0 or hashlib.sha256(data).hexdigest() != item["sha256"]:
            raise IRError("native builtin current source bytes differ from the original parsed snapshot")


def _type(clang, type_):
    canonical = clang.getCanonicalType(type_)
    result = {"kind": canonical.kind, "cpp": clang.string(clang.getTypeSpelling(canonical)),
              "spelling": clang.string(clang.getTypeSpelling(type_)),
              "declaration_usr": clang.string(clang.getCursorUSR(clang.getTypeDeclaration(canonical)))}
    if canonical.kind in {103, 104}:
        clang._bind("isConstQualifiedType", C.c_uint, Type)
        pointee = clang.getCanonicalType(clang.getPointeeType(canonical))
        result["pointee"] = {"kind": pointee.kind, "cpp": clang.string(clang.getTypeSpelling(pointee)),
                             "declaration_usr": clang.string(clang.getCursorUSR(clang.getTypeDeclaration(pointee))),
                             "const": bool(clang.isConstQualifiedType(pointee)),
                             "volatile": bool(clang.isVolatileQualifiedType(pointee))}
    return result


def _declaration(clang, cursor, source):
    identifier, usr, _ = canonical_identity(clang, cursor, source)
    return {"source_id": identifier, "source_usr": usr,
            "selected_usr": clang.string(clang.getCursorUSR(cursor)), "kind": clang.kind(cursor),
            "name": clang.string(clang.getCursorSpelling(cursor)),
            "mangling": clang.string(clang.Cursor_getMangling(cursor)),
            "signature": clang.string(clang.getTypeSpelling(clang.getCursorType(cursor))),
            "canonical_signature": clang.string(clang.getTypeSpelling(clang.getCanonicalType(clang.getCursorType(cursor)))),
            "source": _range(clang, cursor, source),
            "begin_location": source.location(clang.location(clang.getRangeStart(clang.getCursorExtent(cursor)))),
            "location": source.location(clang.location(clang.getCursorLocation(cursor))),
            "spelling_location": source.location(clang.location(clang.getCursorLocation(cursor), spelling=True)),
            "storage_class": int(clang.Cursor_getStorageClass(cursor)),
            "variadic": bool(clang.isFunctionTypeVariadic(clang.getCursorType(cursor))),
            "exception_specification": int(clang.getCursorExceptionSpecificationType(cursor)),
            "is_definition": bool(clang.isCursorDefinition(cursor))}


def _calls(clang, tu, source, targets, supporting):
    result, visited = [], set()
    for owner, _ in [*function_cursors(clang, tu, source), *supporting]:
        owner_record = _declaration(clang, owner, source)
        pending = [owner]
        while pending:
            node = pending.pop()
            key = (node.kind, node.xdata, *node.data)
            if key in visited:
                continue
            visited.add(key)
            if len(visited) > 200000:
                raise IRError("native builtin reference closure exceeds its node bound")
            if clang.kind(node) == "CallExpr":
                referenced = clang.getCursorReferenced(node)
                if clang.kind(referenced) == "FunctionDecl":
                    callee = _declaration(clang, referenced, source)
                    if callee["source_id"] in targets:
                        parameters = [child for child in clang.children(referenced) if clang.kind(child) == "ParmDecl"]
                        arguments = [clang.Cursor_getArgument(node, index)
                                     for index in range(clang.Cursor_getNumArguments(node))]
                        result.append({"cursor": node, "callee_cursor": referenced, "owner_cursor": owner,
                                       "owner": owner_record, "callee": callee,
                                       "source": _range(clang, node, source),
                                       "result": _type(clang, clang.getCursorResultType(referenced)),
                                       "parameters": [_type(clang, clang.getCursorType(parameter)) for parameter in parameters],
                                       "arguments": [{"source": _range(clang, argument, source),
                                                      "type": _type(clang, clang.getCursorType(argument))} for argument in arguments],
                                       "storage_class": int(clang.Cursor_getStorageClass(referenced)),
                                       "variadic": bool(clang.isFunctionTypeVariadic(clang.getCursorType(referenced))),
                                       "parameter_cursors": parameters, "argument_cursors": arguments})
            pending.extend(child for child in clang.children(node)
                           if clang.kind(child) not in {"macro definition", "macro expansion", "inclusion directive"})
    if set(targets) != {item["callee"]["source_id"] for item in result}:
        raise IRError("native builtin targets are not referenced by the selected original source closure")
    return result


def _transport(raw, capture):
    """Parse pinned native transport metadata, not C++ source syntax."""
    try:
        diagnostic, dumps = native_roles._sections(raw.decode(), expected_sections=2)
        if len(diagnostic) != len(dumps):
            raise IRError("native builtin diagnostic/dump counts differ")
        kinds = {"NestedNameSpecifier", "TemplateArgument"}
        def collect(value):
            if isinstance(value, dict):
                if isinstance(value.get("kind"), str):
                    kinds.add(value["kind"])
                for child in value.values():
                    collect(child)
            elif isinstance(value, list):
                for child in value:
                    collect(child)
        collect(capture["ast"])
        # Native text uses bare-reference names for these actual declarations.
        kinds.update(kind[:-4] for kind in tuple(kinds) if kind.endswith("Decl"))
        records = []
        for notes, lines in zip(diagnostic, dumps):
            bindings = native_roles._diagnostic(notes, ("call", "callee"))
            trees, active = {}, None
            for line in lines:
                if not line:
                    continue
                label = re.fullmatch(r'Binding for "(call|callee)":', line)
                if label:
                    active = label[1]
                    if active in trees:
                        raise IRError("native builtin dump repeats a binding")
                    trees[active] = []
                elif (active is None or not _TREE.fullmatch(line)
                      or _TREE.fullmatch(line)["kind"] not in kinds):
                    raise IRError("native builtin dump has an unknown metadata line")
                else:
                    trees[active].append(line)
            if set(trees) != {"call", "callee"} or any(not lines for lines in trees.values()):
                raise IRError("native builtin dump misses its bound trees")
            if not re.match(r"CallExpr " + _POINTER + r" ", trees["call"][0]):
                raise IRError("native builtin bound call is not a CallExpr")
            declaration = re.match(r"FunctionDecl (" + _POINTER + r") ", trees["callee"][0])
            if not declaration:
                raise IRError("native builtin bound callee is not a FunctionDecl")
            records.append({"bindings": bindings, "trees": trees, "callee_pointer": declaration[1]})
        return records
    except (native_roles.NativeRoleError, UnicodeError) as error:
        raise IRError(str(error)) from error


def _text_join(records, call, source):
    def point(location):
        return (str(source.absolute(location["file"])), location["line"], location["column"])
    matches = []
    for record in records:
        binding, trees = record["bindings"], record["trees"]
        # Native diagnostic call anchors are token-start locations. Compare
        # native file/line/column against the original CAPI cursor location.
        original = call["call_location"]
        if tuple(binding["call"][0]) != point(original):
            continue
        if not any(" '" + signature + "'" in trees["callee"][0]
                   for signature in (call["callee"]["signature"], call["callee"]["canonical_signature"])):
            continue
        if not any(tuple(location) == point(call["callee"][key])
                   for key in ("location", "spelling_location", "begin_location") for location in binding["callee"]):
            raise IRError("native builtin text callee source differs")
        if not any(re.search(r"\bFunction " + re.escape(record["callee_pointer"]) + r" ", line)
                   for line in trees["call"]):
            raise IRError("native builtin text call/callee endpoint differs")
        direct = [line for line in trees["callee"][1:] if line.startswith(("|-", "`-"))]
        kinds = [_TREE.fullmatch(line)["kind"] for line in direct]
        allowed = {"TemplateArgument", "ParmVarDecl", "WarnUnusedResultAttr", "AlwaysInlineAttr",
                   "BuiltinAttr", "NoThrowAttr", "ConstAttr"}
        if (not set(kinds) <= allowed or kinds.count("BuiltinAttr") != 1
                or kinds.count("ParmVarDecl") != 1):
            raise IRError("native builtin callee has unsupported children or attributes")
        identifiers = [_BUILTIN.fullmatch(line) for line in direct if "BuiltinAttr" in line]
        if len(identifiers) != 1 or not identifiers[0]:
            raise IRError("native builtin numeric attribute transport differs")
        if sum("<BuiltinFnToFnPtr>" in line for line in trees["call"]) != 1:
            raise IRError("native builtin call lacks its native builtin function conversion")
        matches.append(int(identifiers[0][1]))
    if len(matches) != 1 or matches != [998]:
        raise IRError("native builtin call has no unique pinned numeric builtin identity")


def _json_join(capture, call, clang, tu, source):
    nodes, locations = native._locations(capture["ast"], source, {
        str(source.absolute(item["path"])): clang.file_contents(tu.handle, source.absolute(item["path"]))
        for item in capture["source_context"]["dependencies"]})
    # Use the established native/CAPI declaration join, including actual
    # instantiation type and mangling, independently for callee and owner.
    def joined(cursor):
        records = native._declarations(clang, tu, source, [(cursor, {})])
        identifier = canonical_identity(clang, cursor, source)[0]
        mangling = clang.string(clang.Cursor_getMangling(cursor))
        joins = {item["json_id"] for item in native._joins(nodes, locations, records)
                 if item["status"] == "joined" and item["target_id"] == identifier}
        result = {node["id"]: node for node in nodes if node.get("id") in joins
                  and node.get("mangledName") == mangling and "loc" in node}
        if len(result) != 1 or not mangling:
            raise IRError("native builtin declaration has no unique concrete CAPI/JSON join")
        return next(iter(result.values()))
    callee, owner = joined(call["callee_cursor"]), joined(call["owner_cursor"])
    return _json_call(capture, call, callee, owner, locations)


def _json_call(capture, call, callee, owner, locations):
    if (callee.get("kind") != "FunctionDecl" or any(child.get("kind") in {"CompoundStmt", "CXXTryStmt"}
                                                   for child in callee.get("inner", []))):
        raise IRError("native builtin initial adapter requires a bodyless concrete FunctionDecl")
    allowed = {"TemplateArgument", "ParmVarDecl", "WarnUnusedResultAttr", "AlwaysInlineAttr",
               "BuiltinAttr", "NoThrowAttr", "ConstAttr"}
    children = callee.get("inner", [])
    if (any(child.get("kind") not in allowed for child in children)
            or sum(child.get("kind") == "BuiltinAttr" and child.get("implicit") is True for child in children) != 1):
        raise IRError("native builtin JSON declaration has unsupported attributes")
    for parameter in [child for child in children if child.get("kind") == "ParmVarDecl"]:
        if any(child.get("kind") != "LifetimeBoundAttr" for child in parameter.get("inner", [])):
            raise IRError("native builtin parameter has unsupported attributes or a default argument")
    location_index = {(item["json_id"], item["kind"]): item for item in locations}
    found = []
    def walk(node, enclosing=None):
        if not isinstance(node, dict):
            return
        if node.get("kind") in {"FunctionDecl", "CXXMethodDecl", "CXXConstructorDecl", "CXXDestructorDecl"}:
            enclosing = node.get("id")
        if node.get("kind") == "CallExpr" and enclosing == owner["id"]:
            if _span(node, location_index) == call["source"]:
                children = node.get("inner", [])
                if (len(children) != 2 or children[0].get("kind") != "ImplicitCastExpr"
                        or children[0].get("castKind") != "BuiltinFnToFnPtr"):
                    raise IRError("native builtin JSON call shape differs")
                refs = [item for item in children[0].get("inner", []) if item.get("kind") == "DeclRefExpr"]
                if len(refs) != 1 or refs[0].get("referencedDecl", {}).get("id") != callee["id"]:
                    raise IRError("native builtin JSON selected callee differs")
                argument = children[1]
                argument_type = argument.get("type", {})
                original_type = call["arguments"][0]["type"]
                # JSON can retain a context-relative qualType without a
                # desugaredQualType. Bind that exact spelling from the same
                # CAPI expression; its canonical identity is checked with live
                # equalTypes, never derived by qualifying or trimming text.
                argument_type_matches = (
                    argument_type.get("qualType") in {original_type["spelling"], original_type["cpp"]}
                    and argument_type.get("desugaredQualType", original_type["cpp"]) == original_type["cpp"])
                if (_span(argument, location_index) != call["arguments"][0]["source"]
                        or node.get("valueCategory") != "xvalue"
                        or not set(node.get("type", {}).values()).intersection({call["result"]["pointee"]["cpp"]})
                        or not argument_type_matches):
                    raise IRError("native builtin JSON argument/type/reference result differs")
                found.append({"kind": node["kind"], "type": {key: node["type"][key] for key in ("qualType", "desugaredQualType")
                                                                 if key in node["type"]},
                              "value_category": node["valueCategory"],
                              "argument_value_category": argument.get("valueCategory")})
        for child in node.get("inner", []):
            walk(child, enclosing)
    walk(capture["ast"])
    if len(found) != 1:
        raise IRError("native builtin call has no unique selected-owner CAPI/JSON occurrence")
    return found[0]


def _receipt_call(capture, descriptor):
    """Recheck normalized facts against the separately retained raw document."""
    nodes = []
    def collect(node):
        if not isinstance(node, dict):
            return
        nodes.append(node)
        for child in node.get("inner", []):
            collect(child)
    collect(capture["ast"])
    locations = capture.get("source_locations", [])
    points = {(item["json_id"], item["kind"]): item["location"] for item in locations}
    def joined(record):
        point = {"spelling": _point(record["spelling_location"]), "expansion": _point(record["location"])}
        matches = {node["id"]: node for node in nodes if node.get("mangledName") == record["mangling"]
                   and node.get("name") == record["name"]
                   and points.get((node.get("id"), node.get("kind"))) == point
                   and set(node.get("type", {}).values()).intersection({record["signature"], record["canonical_signature"]})}
        if len(matches) != 1:
            raise IRError("native builtin receipt declaration join differs")
        return next(iter(matches.values()))
    return _json_call(capture, descriptor, joined(descriptor["callee"]), joined(descriptor["owner"]), locations)


@_checked_metadata
def validate_builtin_call_descriptor(value):
    """Validate factual bindings; this grants no callable or builtin semantics."""
    fields = {"schema_version", "kind", "id", "builtin", "callee", "owner", "source", "arguments", "result",
              "parameters", "native_call", "call_location", "body_claim", "source_context", "capture_input_fingerprint",
              "query_input_fingerprint", "producer", "proof_status", "fingerprint"}
    if (not isinstance(value, dict) or set(value) != fields or not _sealed(value)
            or type(value.get("schema_version")) is not int or value["schema_version"] != 1
            or value.get("kind") != "native-builtin-call" or value.get("body_claim") != "none"
            or value.get("proof_status") != "unproved" or value.get("producer") != producer_identity()):
        raise IRError("invalid native builtin call descriptor or producer/table identity")
    if (any(not isinstance(value[key], dict) for key in ("callee", "owner", "result", "source", "source_context", "native_call", "call_location"))
            or any(not isinstance(value.get(key), str) or not re.fullmatch(r"[0-9a-f]{64}", value[key])
                   for key in ("capture_input_fingerprint", "query_input_fingerprint"))
            or not isinstance(value["source_context"].get("arguments"), list)
            or not isinstance(value["source_context"].get("dependencies"), list)
            or not isinstance(value["source_context"].get("toolchain"), dict)):
        raise IRError("native builtin observing context or typed metadata differs")
    if (value.get("builtin") != {"id": 998, "symbol": "BImove"}
            or not isinstance(value.get("callee"), dict) or not isinstance(value.get("owner"), dict)
            or not isinstance(value.get("arguments"), list) or len(value["arguments"]) != 1
            or not isinstance(value.get("parameters"), list) or len(value["parameters"]) != 1
            or value.get("result", {}).get("kind") != 104
            or value["parameters"][0].get("kind") not in {103, 104}
            or value["parameters"][0].get("pointee") != value["result"].get("pointee")
            or value["arguments"][0].get("type", {}).get("cpp") != value["result"].get("pointee", {}).get("cpp")
            or value["arguments"][0].get("type", {}).get("declaration_usr") != value["result"].get("pointee", {}).get("declaration_usr")
            or not isinstance(value["arguments"][0].get("type", {}).get("spelling"), str)
            or not value["arguments"][0]["type"]["spelling"]
            or value.get("native_call", {}).get("value_category") != "xvalue"
            or value["callee"].get("kind") != "FunctionDecl"
            or value["callee"].get("storage_class") != 1 or value["callee"].get("variadic") is not False
            or value["callee"].get("exception_specification") not in {1, 4, 9}
            or value["callee"].get("is_definition") is not False
            or any(not isinstance(value["callee"].get(key), str) or not value["callee"][key]
                   for key in ("selected_usr", "source_id", "source_usr", "mangling", "canonical_signature"))):
        raise IRError("native builtin declaration or reference signature differs")
    pointee = value["result"]["pointee"]
    if (not isinstance(pointee.get("declaration_usr"), str)
            or (pointee.get("kind") in {105, 106} and not pointee["declaration_usr"])):
        raise IRError("native builtin record/enum has no genuine canonical declaration USR")
    tools = value["source_context"]["toolchain"]
    pinned = value["producer"]["table"]["document"]["compiler"]
    if (tools.get("driver_executable", {}).get("sha256") != pinned["driver_sha256"]
            or tools.get("libclang_library", {}).get("sha256") != pinned["libclang_sha256"]
            or tools.get("native_role_backend", {}).get("executable", {}).get("sha256") != pinned["query_sha256"]
            or not {pinned["frontend_sha256"], pinned["llvm_sha256"]} <= {
                item.get("sha256") for item in tools.get("native_role_backend", {}).get("libraries", [])}):
        raise IRError("native builtin compiler/table binding differs")
    if value["callee"]["canonical_signature"] != value["result"]["cpp"] + "(" + value["parameters"][0]["cpp"] + ") noexcept":
        raise IRError("native builtin canonical reference signature differs")
    identity = {key: value[key] for key in ("callee", "owner", "source")}
    if value["id"] != "native-builtin-call:" + digest(identity):
        raise IRError("native builtin call identity differs")
    return value


@_checked_metadata
def validate_builtin_capture_receipt(value, *, descriptor):
    """Check full separately retained JSON/query documents and descriptor seal."""
    validate_builtin_call_descriptor(descriptor)
    if (not isinstance(value, dict) or set(value) != {"schema_version", "kind", "calls", "capture", "query", "fingerprint"}
            or value.get("kind") != "native-builtin-capture-receipt" or value.get("schema_version") != 1
            or not _sealed(value) or not isinstance(value.get("capture"), dict)
            or not _sealed(value["capture"]) or not isinstance(value.get("query"), dict)):
        raise IRError("invalid native builtin full capture receipt")
    capture, query = value["capture"], value["query"]
    try:
        native_roles._check_query_result({"raw_output": query["raw_output"].encode(), "receipt": query["receipt"]})
    except (KeyError, AttributeError, native_roles.NativeRoleError) as error:
        raise IRError("invalid native builtin raw query receipt") from error
    query_inputs = {key: item for key, item in query["receipt"].items() if key not in {"fingerprint", "raw_output_sha256"}}
    if (value["calls"] != sorted(value["calls"], key=lambda item: item["id"])
            or len({item["id"] for item in value["calls"]}) != len(value["calls"])
            or {"id": descriptor["id"], "fingerprint": descriptor["fingerprint"]} not in value["calls"]
            or capture.get("input_fingerprint") != descriptor["capture_input_fingerprint"]
            or capture.get("source_context") != descriptor["source_context"]
            or capture.get("implementation") != descriptor["producer"]["core"]
            or capture.get("ast", {}).get("kind") != "TranslationUnitDecl"
            or capture.get("vfs", {}).get("fallthrough") is not False
            or digest(query_inputs) != descriptor["query_input_fingerprint"]):
        raise IRError("native builtin receipt context or descriptor binding differs")
    context, receipt = descriptor["source_context"], query["receipt"]
    if (receipt["arguments"] != context["arguments"] or receipt["working_directory"] != context["working_directory"]
            or receipt["source"] != context["translation_unit"]
            or receipt["dependencies"] != sorted(context["dependencies"], key=lambda item: item["path"])
            or receipt["toolchain"] != {"driver": context["toolchain"]["driver_executable"],
                                        "libclang": context["toolchain"]["libclang_library"]}
            or receipt["backend_fingerprint"] != digest(context["toolchain"]["native_role_backend"])
            or receipt["transport"]["queries"] != descriptor["producer"]["transport"]["queries"]
            or receipt["transport"]["id"] != descriptor["producer"]["transport"]["id"]
            or receipt["preprocessing"] != capture["preprocessing"]
            or receipt["driver_only_dependencies"] != capture["driver_only_dependencies"]):
        raise IRError("native builtin JSON/query observing contexts differ")
    class ReceiptPaths:
        def absolute(self, path):
            return posixpath.normpath(posixpath.join(receipt["source_root"], path))
    _text_join(_transport(query["raw_output"].encode(), capture), descriptor, ReceiptPaths())
    if _receipt_call(capture, descriptor) != descriptor["native_call"]:
        raise IRError("native builtin receipt typed call evidence differs")
    return value


def capture_builtin_calls(clang, tu, source, source_context, *, selected_targets, native_capture=None, expected=None):
    """Observe exact selected original calls, with no body or semantics admission.

    Empty selection runs no native frontend. Results are cached only on the
    original live TU; each access rechecks source/tool/producer freshness. A
    supplied native_capture must equal that TU's guarded cached JSON capture.
    Raw receipt documents stay separate from stable semantic descriptors.
    """
    try:
        _definition_selection(selected_targets)
    except ValueError as error:
        raise IRError(str(error)) from error
    if not selected_targets:
        return []
    producer = producer_identity()
    native._context(clang, tu, source, source_context)
    native._snapshot(clang, tu, source, source_context["dependencies"], 64 * 1024 * 1024)
    _current_inputs(source, source_context["dependencies"])
    compiler = producer["table"]["document"]["compiler"]
    tools = source_context["toolchain"]
    if (tools["driver_executable"]["sha256"] != compiler["driver_sha256"]
            or tools["libclang_library"]["sha256"] != compiler["libclang_sha256"]
            or tools["native_role_backend"]["executable"]["sha256"] != compiler["query_sha256"]
            or not {compiler["frontend_sha256"], compiler["llvm_sha256"]} <= {
                item["sha256"] for item in tools["native_role_backend"]["libraries"]}):
        raise IRError("native builtin identity requires the exact pinned compiler/table")
    supporting = selected_definition_cursors(clang, tu, source, tuple(source_context.get("selected_definitions", [])))
    capture = native.capture_native_ast(clang, tu, source, source_context, timeout=120)
    if native_capture is not None and native_capture != capture:
        raise IRError("native builtin supplied capture differs from the original guarded TU")
    key = digest({"targets": list(selected_targets), "input": capture["input_fingerprint"], "producer": producer})
    cached = getattr(tu, "_ir_builtin_calls", {}).get(key)
    if cached is None:
        calls = _calls(clang, tu, source, selected_targets, supporting)
        query = capture_query(clang, tu, source, queries=QUERIES, transport_id="selected-builtin-calls-v1", timeout=120)
        records = _transport(query["raw_output"], capture)
        descriptors = []
        query_inputs = {k: v for k, v in query["receipt"].items() if k not in {"fingerprint", "raw_output_sha256"}}
        for call in calls:
            if (call["storage_class"] != 1 or call["variadic"] or len(call["arguments"]) != 1
                    or len(call["parameters"]) != 1 or call["callee"]["is_definition"]
                    or call["result"]["kind"] != 104 or call["parameters"][0]["kind"] not in {103, 104}
                    or call["result"].get("pointee") != call["parameters"][0].get("pointee")):
                raise IRError("native builtin requires one nonvariadic free reference argument and no body")
            clang._bind("equalTypes", C.c_uint, Type, Type)
            result_pointee = clang.getCanonicalType(clang.getPointeeType(clang.getCursorResultType(call["callee_cursor"])))
            parameter_pointee = clang.getCanonicalType(clang.getPointeeType(clang.getCursorType(call["parameter_cursors"][0])))
            if not clang.equalTypes(result_pointee, parameter_pointee):
                raise IRError("native builtin actual canonical pointee types differ")
            argument_type = clang.getCanonicalType(clang.getCursorType(call["argument_cursors"][0]))
            if not clang.equalTypes(result_pointee, argument_type):
                raise IRError("native builtin actual canonical argument type differs")
            call["call_location"] = source.location(clang.location(clang.getCursorLocation(call["cursor"])))
            _text_join(records, call, source)
            facts = _json_join(capture, call, clang, tu, source)
            descriptor = {"schema_version": 1, "kind": "native-builtin-call", "builtin": {"id": 998, "symbol": "BImove"},
                          **{name: copy.deepcopy(call[name]) for name in ("callee", "owner", "source", "arguments", "parameters", "result", "call_location")},
                          "native_call": facts, "body_claim": "none", "source_context": copy.deepcopy(source_context),
                          "capture_input_fingerprint": capture["input_fingerprint"], "query_input_fingerprint": digest(query_inputs),
                          "producer": producer, "proof_status": "unproved"}
            descriptor["id"] = "native-builtin-call:" + digest({name: descriptor[name] for name in ("callee", "owner", "source")})
            _seal(descriptor)
            validate_builtin_call_descriptor(descriptor)
            descriptors.append(descriptor)
        descriptors.sort(key=lambda item: item["id"])
        if len({item["id"] for item in descriptors}) != len(descriptors):
            raise IRError("native builtin source occurrences have ambiguous concrete identity")
        receipt = _seal({"schema_version": 1, "kind": "native-builtin-capture-receipt",
                         "calls": [{"id": item["id"], "fingerprint": item["fingerprint"]} for item in descriptors],
                         "capture": copy.deepcopy(capture), "query": {"raw_output": query["raw_output"].decode(), "receipt": query["receipt"]}})
        cached = [NativeBuiltinCall(item, receipt) for item in descriptors]
        if not hasattr(tu, "_ir_builtin_calls"):
            tu._ir_builtin_calls = {}
        tu._ir_builtin_calls[key] = copy.deepcopy(cached)
    native._context(clang, tu, source, source_context)
    native._snapshot(clang, tu, source, source_context["dependencies"], 64 * 1024 * 1024)
    _current_inputs(source, [*source_context["dependencies"], *capture["driver_only_dependencies"]])
    if producer_identity() != producer:
        raise IRError("native builtin producer/table changed during capture")
    for item in cached:
        validate_builtin_capture_receipt(item.capture_receipt, descriptor=item.descriptor)
    if expected is not None and [item.descriptor for item in cached] != expected:
        raise IRError("native builtin historical call evidence differs")
    return copy.deepcopy(cached)
