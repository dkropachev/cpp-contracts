"""Supplemental Clang JSON evidence replayed from a live TU's frozen buffers.

This adapter does not interpret C++ or establish source/IR correspondence. JSON
pointer IDs remain local to one dump. Only uniquely matched original libclang
declarations receive the inventory's existing canonical callable identity.
"""

import copy
from contextlib import contextmanager
from functools import wraps
import hashlib
import json

from cpp_contracts.inventory import canonical_identity, driver_identity, function_cursors, selected_definition_cursors, InventoryError
from cpp_contracts.inventory import native_replay as _replay
from cpp_contracts.inventory.native_roles import NativeRoleError, backend_identity
from cpp_contracts.inventory.extract import digest

from .schema import IRError
from .identity import implementation_identity


def _hash(data):
    return hashlib.sha256(data).hexdigest()


def _context(clang, tu, source, context):
    if not tu.handle or tu.handle.value not in clang._unit_epochs:
        raise IRError("native AST capture requires the original live translation unit")
    if (not isinstance(context, dict) or not isinstance(context.get("arguments"), list)
            or not all(isinstance(argument, str) for argument in context["arguments"])
            or not isinstance(context.get("translation_unit"), str) or not isinstance(context.get("profile_id"), str)
            or not isinstance(context.get("dependencies"), list) or not isinstance(context.get("toolchain"), dict)
            or not isinstance(context.get("profile_input_fingerprint"), str)
            or not isinstance(context.get("native_roles"), dict)):
        raise IRError("native AST capture needs verified active source context and toolchain receipts")
    arguments = context["arguments"]
    _arguments(arguments)
    filename = source.root / context["translation_unit"]
    if (tuple(arguments) != getattr(tu, "source_arguments", None)
            or source.absolute(filename) != source.absolute(getattr(tu, "source_path", ""))
            or context.get("context") != context["translation_unit"] + "#" + digest(arguments)[:16]
            or context.get("working_directory") != str(source.working_directory)
            or [argument for argument in arguments if argument.startswith("-working-directory=")]
                != ["-working-directory=" + context["working_directory"]]):
        raise IRError("native AST capture context differs from the original parse")
    toolchain = context["toolchain"]
    driver = toolchain.get("driver_executable")
    library = toolchain.get("libclang_library")
    try:
        role_backend = backend_identity()
    except NativeRoleError as error:
        raise IRError(str(error)) from error
    if (not isinstance(driver, dict) or set(driver) != {"path", "sha256"}
            or not isinstance(library, dict) or set(library) != {"path", "sha256"}
            or any(not isinstance(value, str) or not value for value in [*driver.values(), *library.values()])
            or driver_identity(driver["path"]) != driver or clang.library_identity() != library
            or role_backend != toolchain.get("native_role_backend")
            or clang.string(clang.getClangVersion()) != toolchain.get("libclang")):
        raise IRError("native AST capture compiler/library identity differs from verified inventory")
    if "22.1.8" not in toolchain["libclang"].split():
        raise IRError("native AST source-location format requires the pinned Clang 22.1.8")
    actual_roles = getattr(tu, "native_role_receipt", {"status": "not-needed; no role-sensitive declarations"})
    if actual_roles != context["native_roles"]:
        raise IRError("native AST original TU role receipt differs from verified inventory")
    return filename, arguments, toolchain


def _adapt_replay(function):
    @wraps(function)
    def adapted(*arguments, **options):
        try:
            return function(*arguments, **options)
        except _replay.NativeReplayError as error:
            raise IRError(str(error)) from error
    return adapted


_run = _adapt_replay(_replay._run)
_snapshot = _adapt_replay(_replay._snapshot)
_preprocessing = _adapt_replay(_replay._preprocessing)
_arguments = _adapt_replay(_replay._arguments)
_dependency_paths = _adapt_replay(_replay._dependency_paths)


@contextmanager
def _frozen_overlay(*arguments, **options):
    try:
        with _replay.frozen_overlay(*arguments, **options) as frozen:
            yield frozen
    except _replay.NativeReplayError as error:
        raise IRError(str(error)) from error


def _declarations(clang, tu, source, supporting=()):
    result, identities = [], {}
    for cursor, _is_lambda in [*function_cursors(clang, tu, source), *((cursor, False) for cursor, _ in supporting)]:
        identity, usr, _ = canonical_identity(clang, cursor, source)
        canonical = clang.getCanonicalCursor(cursor)
        key = (canonical.kind, canonical.xdata, *canonical.data)
        if identity in identities and identities[identity] != key:
            raise IRError("native AST has ambiguous original canonical source identities")
        identities[identity] = key
        location = clang.getCursorLocation(cursor)
        type_ = clang.getCursorType(cursor)
        result.append({"id": identity, "usr": usr, "name": clang.string(clang.getCursorSpelling(cursor)),
                       "kind": clang.kind(cursor), "location": source.location(clang.location(location)),
                       "spelling_location": source.location(clang.location(location, spelling=True)),
                       "signature": clang.string(clang.getTypeSpelling(type_)),
                       "canonical_signature": clang.string(clang.getTypeSpelling(clang.getCanonicalType(type_))),
                       "mangling": clang.string(clang.Cursor_getMangling(cursor)),
                       "is_definition": bool(clang.isCursorDefinition(cursor)),
                       "defaulted": bool(clang.CXXMethod_isDefaulted(cursor)),
                       "deleted": bool(clang.CXXMethod_isDeleted(cursor)),
                       "children": [clang.kind(child) for child in clang.children(cursor)]})
    return result


def _locations(ast, source, buffers):
    """Expand Clang JSON's stream-global source-file elision without guessing.

    JSONNodeDumper::writeBareSourceLocation in the pinned Clang source updates
    LastLocFilename for physical locations, not for includedFrom stack entries.
    Preserve JSON insertion order, including spelling before expansion locations.
    """
    locations, nodes, state = {}, [], {"file": None}

    def walk(value):
        if isinstance(value, list):
            for child in value:
                walk(child)
        elif isinstance(value, dict):
            if "offset" in value and "tokLen" in value:
                if "file" in value:
                    state["file"] = value["file"]
                filename = state["file"]
                location = {"file": source.path(filename) if filename and not filename.startswith("<") else filename,
                            "offset": value["offset"]}
                if filename and not filename.startswith("<"):
                    absolute = str(source.absolute(filename))
                    if absolute not in buffers or type(value["offset"]) is not int or not 0 <= value["offset"] <= len(buffers[absolute]):
                        raise IRError("native AST source location is outside the frozen parsed buffers")
                locations[id(value)] = location
            if isinstance(value.get("kind"), str) and isinstance(value.get("id"), str):
                nodes.append(value)
            for key, child in value.items():
                if key != "includedFrom":
                    walk(child)

    walk(ast)

    def resolve(value):
        if not isinstance(value, dict):
            return None
        if "spellingLoc" in value or "expansionLoc" in value:
            return {"spelling": locations.get(id(value.get("spellingLoc"))),
                    "expansion": locations.get(id(value.get("expansionLoc")))}
        location = locations.get(id(value))
        return {"spelling": location, "expansion": location} if location else None

    resolved = []
    for node in nodes:
        if "loc" in node or "range" in node:
            range_ = node.get("range", {})
            resolved.append({"json_id": node["id"], "kind": node["kind"], "location": resolve(node.get("loc")),
                             "range": {"begin": resolve(range_.get("begin")), "end": resolve(range_.get("end"))}})
    return nodes, resolved


def _joins(nodes, locations, declarations):
    by_location = {(item["json_id"], item["kind"]): item["location"] for item in locations if item["location"]}
    kinds = {"FunctionDecl": {"FunctionDecl", "FunctionTemplate"}, "CXXMethodDecl": {"CXXMethod", "FunctionTemplate"},
             "CXXConstructorDecl": {"CXXConstructor", "FunctionTemplate"}, "CXXDestructorDecl": {"CXXDestructor"},
             "CXXConversionDecl": {"CXXConversion"}}
    joins = {}
    for node in nodes:
        if node["kind"] not in kinds or "loc" not in node:
            continue
        location = by_location.get((node["id"], node["kind"]))
        matches = []
        for declaration in declarations:
            native = {"spelling": {key: declaration["spelling_location"][key] for key in ("file", "offset")},
                      "expansion": {key: declaration["location"][key] for key in ("file", "offset")}}
            types = {node.get("type", {}).get("qualType"), node.get("type", {}).get("desugaredQualType")} - {None}
            if (location == native and declaration["kind"] in kinds[node["kind"]]
                    and node.get("name") == declaration["name"]
                    and types.intersection({declaration["signature"], declaration["canonical_signature"]})
                    and (not node.get("mangledName") or not declaration["mangling"] or node["mangledName"] == declaration["mangling"])):
                matches.append(declaration)
        identities = {item["id"] for item in matches}
        if len(identities) > 1:
            raise IRError("native AST has an ambiguous canonical source declaration/location/type join")
        joined = {"json_id": node["id"], "kind": node["kind"], "location": location,
                  "status": "joined" if len(identities) == 1 else "unresolved"}
        if len(identities) == 1:
            joined["target_id"] = next(iter(identities))
        else:
            joined["reason"] = "no unique original source declaration/location/type match"
        if node["id"] in joins and joins[node["id"]] != joined:
            raise IRError("native AST has ambiguous declaration identity evidence")
        joins[node["id"]] = joined
    return sorted(joins.values(), key=lambda item: item["json_id"])


def capture_native_ast(clang, tu, source, source_context, *, timeout=60, max_buffer_bytes=64 * 1024 * 1024,
                       max_output_bytes=128 * 1024 * 1024, selected_definitions=None):
    """Capture raw source evidence during an original IRClang TU's lifetime.

    Every original semantic argument is retained. Added flags only select a VFS,
    syntax/JSON output and a uniquely owned dependency output. Unknown read
    closure, changed preprocessing branches or unavailable receipts fail closed.
    This is trusted frontend replay, never a C++/IR preservation theorem.
    """
    if (type(timeout) not in {int, float} or not 0 < timeout <= 300
            or type(max_buffer_bytes) is not int or max_buffer_bytes < 1
            or type(max_output_bytes) is not int or max_output_bytes < 1):
        raise IRError("invalid native AST capture bounds")
    context = copy.deepcopy(source_context)
    filename, arguments, toolchain = _context(clang, tu, source, context)
    configured = context.get("selected_definitions", [])
    if selected_definitions is None:
        selected_definitions = tuple(configured) if isinstance(configured, list) else configured
    try:
        supporting = selected_definition_cursors(clang, tu, source, selected_definitions)
    except InventoryError as error:
        raise IRError(str(error)) from error
    if "selected_definitions" in context and list(selected_definitions) != configured:
        raise IRError("native AST supporting selection differs from the extraction context")
    implementation = implementation_identity()
    selection = [record for _, record in supporting]
    input_fingerprint = digest({"context": context, "implementation": implementation["fingerprint"],
                                "selected_definitions": selection})
    cache_key = digest({"input": input_fingerprint, "buffer_bound": max_buffer_bytes, "output_bound": max_output_bytes})
    cached = getattr(tu, "_ir_native_captures", {}).get(cache_key)
    if cached is not None:
        return copy.deepcopy(cached)
    buffers = _snapshot(clang, tu, source, context["dependencies"], max_buffer_bytes)
    preprocessing = _preprocessing(clang, tu, source)
    declarations = _declarations(clang, tu, source, supporting)
    availability = getattr(tu, "native_role_availability", {})
    frozen_buffers = {**buffers, **{str(source.absolute(path)): data for path, data in availability.items()}}
    driver = toolchain["driver_executable"]
    directory = context["working_directory"]
    version, _ = _run([driver["path"], "--version"], directory=directory, timeout=timeout, limit=16384)
    resources, _ = _run([driver["path"], "-print-resource-dir"], directory=directory, timeout=timeout, limit=16384)
    if (version.decode().splitlines()[0] != toolchain["driver"] or resources.decode().strip() != toolchain["resource_directory"]
            or "-resource-dir=" + toolchain["resource_directory"] not in arguments):
        raise IRError("native AST capture driver/resource configuration changed")
    with _frozen_overlay(clang, tu, source, filename, arguments, context["dependencies"],
                         buffers, preprocessing, max_buffer_bytes, availability=availability) as (root, overlay, mappings):
        dependency_output = root / "dependencies.d"
        added = ["-ivfsoverlay", str(overlay), "-fsyntax-only", "-Xclang", "-ast-dump=json",
                 "-MD", "-MF", str(dependency_output), "-MT", "cpp-contracts-native-ast"]
        raw, diagnostic = _run([driver["path"], *arguments, *added, str(filename)], directory=directory,
                               timeout=timeout, limit=max_output_bytes)
        if not dependency_output.is_file() or dependency_output.stat().st_size > max_buffer_bytes:
            raise IRError("native AST driver dependency evidence is missing or exceeds its bound")
        dependencies = {str(source.absolute(path)) for path in _dependency_paths(dependency_output.read_text())}
        if dependencies != set(frozen_buffers):
            raise IRError("native AST driver dependency closure differs from the original parsed buffers")
        try:
            ast = json.loads(raw)
        except (ValueError, UnicodeError, RecursionError) as error:
            raise IRError("native AST driver did not produce one complete JSON document") from error
        if not isinstance(ast, dict) or ast.get("kind") != "TranslationUnitDecl":
            raise IRError("native AST capture needs a complete translation-unit JSON dump")
        nodes, locations = _locations(ast, source, buffers)
        joins = _joins(nodes, locations, declarations)
        joined = {item["target_id"] for item in joins if item["status"] == "joined"}
        required = {item["id"] for item in declarations if item["is_definition"] and not item["defaulted"]
                    and not item["deleted"]}
        required.update(item["id"] for item in selection)
        if not required <= joined:
            raise IRError("native AST source declarations differ in location/type from the original parsed definitions")
    # Recheck original buffers and compiler files after every replay operation.
    _context(clang, tu, source, context)
    _snapshot(clang, tu, source, context["dependencies"], max_buffer_bytes)
    if any(source.absolute(path).read_bytes() != data for path, data in availability.items()):
        raise IRError("native AST driver-only dependency changed during capture")
    result = {"kind": "native-ast-capture", "schema_version": 1, "proof_status": "unproved",
              "source_context": context, "preprocessing": preprocessing, "declarations": declarations,
              "supporting_definitions": selection,
              "ast": ast, "source_locations": locations, "declaration_joins": joins,
              "driver_only_dependencies": getattr(tu, "native_role_receipt", {}).get("driver_only_dependencies", []),
              "driver_diagnostic": diagnostic, "raw_sha256": _hash(raw),
              "capture_flags": added, "vfs": {"fallthrough": False, "use_external_names": False,
                  "files": [{"virtual_path": virtual, "parsed_path": source.path(physical), "sha256": _hash(frozen_buffers[physical])}
                            for virtual, physical in sorted(mappings.items())]},
              "implementation": implementation, "input_fingerprint": input_fingerprint,
              "trusted_components": ["pinned compiler/runtime environment", "libclang parsed buffers and preprocessing record",
                                     "Clang driver JSON/dependency output", "source declaration/location/type join"]}
    result["fingerprint"] = digest(result)
    if not hasattr(tu, "_ir_native_captures"):
        tu._ir_native_captures = {}
    tu._ir_native_captures[cache_key] = copy.deepcopy(result)
    return result
