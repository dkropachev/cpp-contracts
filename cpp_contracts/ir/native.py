"""Supplemental Clang JSON evidence replayed from a live TU's frozen buffers.

This adapter does not interpret C++ or establish source/IR correspondence. JSON
pointer IDs remain local to one dump. Only uniquely matched original libclang
declarations receive the inventory's existing canonical callable identity.
"""

import copy
import hashlib
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import tempfile
import time

from cpp_contracts.inventory import canonical_identity, driver_identity, function_cursors
from cpp_contracts.inventory.extract import digest

from .schema import IRError
from .identity import implementation_identity


def _hash(data):
    return hashlib.sha256(data).hexdigest()


def _run(arguments, *, directory, timeout, limit):
    """Bound both output streams and kill the entire owned process group."""
    process = subprocess.Popen(arguments, cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               start_new_session=True)
    streams = {process.stdout: bytearray(), process.stderr: bytearray()}
    deadline = time.monotonic() + timeout
    try:
        with selectors.DefaultSelector() as selector:
            for stream in streams:
                selector.register(stream, selectors.EVENT_READ)
            while selector.get_map():
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise IRError("native AST capture exceeded its execution bound")
                for key, _ in selector.select(min(remaining, 1)):
                    chunk = os.read(key.fd, 65536)
                    if not chunk:
                        selector.unregister(key.fileobj)
                        continue
                    streams[key.fileobj].extend(chunk)
                    bound = limit if key.fileobj is process.stdout else 65536
                    if len(streams[key.fileobj]) > bound:
                        raise IRError("native AST capture exceeded its output bound")
            try:
                code = process.wait(timeout=max(0.001, deadline - time.monotonic()))
            except subprocess.TimeoutExpired as error:
                raise IRError("native AST capture exceeded its execution bound") from error
        output, diagnostic = bytes(streams[process.stdout]), bytes(streams[process.stderr])
        if code:
            raise IRError("native AST capture driver failed: " + diagnostic.decode("utf-8", errors="replace")[:2000])
        return output, diagnostic.decode("utf-8", errors="replace")
    finally:
        # The group also covers a child surviving after its parent's pipes close.
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()
        process.stdout.close()
        process.stderr.close()


def _snapshot(clang, tu, source, expected, limit):
    buffers, receipt, total = {}, [], 0
    for filename in tu.includes():
        path = source.path(filename)
        data = clang.file_contents(tu.handle, filename)
        total += len(data)
        if total > limit:
            raise IRError("native AST capture exceeded its parsed-buffer bound")
        absolute = str(source.absolute(filename))
        if any(character in absolute for character in "\n\r\0"):
            raise IRError("native AST capture cannot represent this file path")
        if absolute in buffers and buffers[absolute] != data:
            raise IRError("native AST capture has conflicting parsed-file aliases")
        buffers[absolute] = data
        receipt.append({"path": path, "sha256": _hash(data)})
    receipt.sort(key=lambda item: item["path"])
    if receipt != expected:
        raise IRError("native AST capture parsed buffers differ from the active inventory snapshot")
    return buffers


def _preprocessing(clang, tu, source):
    branches = [{side: source.location(location) for side, location in extent.items()}
                for extent in clang.skipped_ranges(tu)]
    expansions = []
    for cursor in clang.children(clang.getTranslationUnitCursor(tu.handle)):
        if clang.kind(cursor) == "macro expansion":
            name = clang.string(clang.getCursorSpelling(cursor))
            if name in {"__DATE__", "__TIME__", "__TIMESTAMP__"}:
                raise IRError("native AST capture cannot replay active volatile preprocessing builtin " + name)
            expansions.append({"name": name, "location": source.location(clang.location(clang.getCursorLocation(cursor)))})
    # has_include/has_embed are conditional-directive operators. Changing their
    # result changes skipped ranges; embedded file reads must also be present in
    # the driver's dependency closure. No arbitrary filesystem-probe equivalence
    # follows from this observation.
    return {"skipped_ranges": branches, "macro_expansions": expansions}


def _arguments(arguments):
    prohibited = ("-fmodules", "-fmodule-", "-include-pch", "-ivfsoverlay", "-vfsoverlay", "-fplugin", "--config",
                  "-save-temps", "--save-temps", "-ftime-trace", "-fprofile", "-serialize-diagnostics",
                  "-fopenmp", "-fsycl", "--cuda", "--hip", "-fembed", "-fthinlto", "-fpass-plugin")
    exact = {"-Xclang", "-Xpreprocessor", "-cc1", "-cc1as", "-###", "--help", "--version", "-load", "-plugin",
             "-add-plugin", "-o", "-MF", "-MT", "-MQ", "-MJ", "-M", "-MM", "-MD", "-MMD", "-c", "-S", "-E"}
    if any(argument in exact or argument.startswith(prohibited) or argument.startswith("@") for argument in arguments):
        raise IRError("native AST capture needs plain, expanded syntax-only compilation arguments")


def _context(clang, tu, source, context):
    if not tu.handle or tu.handle.value not in clang._unit_epochs:
        raise IRError("native AST capture requires the original live translation unit")
    if (not isinstance(context, dict) or not isinstance(context.get("arguments"), list)
            or not all(isinstance(argument, str) for argument in context["arguments"])
            or not isinstance(context.get("translation_unit"), str) or not isinstance(context.get("profile_id"), str)
            or not isinstance(context.get("dependencies"), list) or not isinstance(context.get("toolchain"), dict)
            or not isinstance(context.get("profile_input_fingerprint"), str)):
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
    if (not isinstance(driver, dict) or set(driver) != {"path", "sha256"}
            or not isinstance(library, dict) or set(library) != {"path", "sha256"}
            or any(not isinstance(value, str) or not value for value in [*driver.values(), *library.values()])
            or driver_identity(driver["path"]) != driver or clang.library_identity() != library
            or clang.string(clang.getClangVersion()) != toolchain.get("libclang")):
        raise IRError("native AST capture compiler/library identity differs from verified inventory")
    if "22.1.8" not in toolchain["libclang"].split():
        raise IRError("native AST source-location format requires the pinned Clang 22.1.8")
    return filename, arguments, toolchain


def _dependency_paths(content):
    prefix = "cpp-contracts-native-ast:"
    if not content.startswith(prefix):
        raise IRError("native AST capture has no complete driver dependency output")
    # Clang emits GNU Make escaping, not shell syntax. The target is our fixed
    # literal; continuation, escaped whitespace/hash and doubled dollars are data.
    value = content[len(prefix):].replace("\\\n", "")
    paths, current, index = [], [], 0
    while index < len(value):
        character = value[index]
        if character == "\\":
            index += 1
            if index == len(value):
                raise IRError("native AST capture has malformed dependency escaping")
            current.append(value[index])
        elif character == "$" and index + 1 < len(value) and value[index + 1] == "$":
            current.append("$")
            index += 1
        elif character.isspace():
            if current:
                paths.append("".join(current))
                current = []
        else:
            current.append(character)
        index += 1
    if current:
        paths.append("".join(current))
    return paths


def _declarations(clang, tu, source):
    result, identities = [], {}
    for cursor, _is_lambda in function_cursors(clang, tu, source):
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
                       max_output_bytes=128 * 1024 * 1024):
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
    implementation = implementation_identity()
    input_fingerprint = digest({"context": context, "implementation": implementation["fingerprint"]})
    cache_key = digest({"input": input_fingerprint, "buffer_bound": max_buffer_bytes, "output_bound": max_output_bytes})
    cached = getattr(tu, "_ir_native_captures", {}).get(cache_key)
    if cached is not None:
        return copy.deepcopy(cached)
    buffers = _snapshot(clang, tu, source, context["dependencies"], max_buffer_bytes)
    preprocessing = _preprocessing(clang, tu, source)
    declarations = _declarations(clang, tu, source)
    driver = toolchain["driver_executable"]
    directory = context["working_directory"]
    version, _ = _run([driver["path"], "--version"], directory=directory, timeout=timeout, limit=16384)
    resources, _ = _run([driver["path"], "-print-resource-dir"], directory=directory, timeout=timeout, limit=16384)
    if (version.decode().splitlines()[0] != toolchain["driver"] or resources.decode().strip() != toolchain["resource_directory"]
            or "-resource-dir=" + toolchain["resource_directory"] not in arguments):
        raise IRError("native AST capture driver/resource configuration changed")
    with tempfile.TemporaryDirectory(prefix="cpp-contracts-native-ast-") as temporary:
        root = Path(temporary)
        mappings = {}
        for filename_ in tu.includes():
            physical = str(source.absolute(filename_))
            # GCC's standard include search can retain /lib symlink plus ..
            # components. Freeze every spelling already observed by this TU,
            # as well as its lexical and physical forms; never add a new file.
            for virtual in {filename_, os.path.abspath(filename_), physical}:
                previous = mappings.setdefault(virtual, physical)
                if previous != physical:
                    raise IRError("native AST capture has ambiguous virtual-file aliases")
        backing_files = {}
        for index, (virtual, data) in enumerate(sorted(buffers.items())):
            backing = root / ("buffer-" + str(index))
            backing.write_bytes(data)
            backing.chmod(0o400)
            backing_files[virtual] = str(backing)
        entries = [{"type": "file", "name": virtual, "external-contents": backing_files[physical]}
                   for virtual, physical in sorted(mappings.items())]
        overlay = root / "overlay.json"
        overlay.write_text(json.dumps({"version": 0, "case-sensitive": True, "use-external-names": False,
                                       "fallthrough": False, "roots": entries}))
        replay_arguments = [*arguments, "-ivfsoverlay", str(overlay)]
        with clang.parse(filename, replay_arguments) as replay:
            diagnostics = [item["message"] for item in replay.diagnostics() if item["severity"] >= 3]
            if diagnostics:
                raise IRError("native AST frozen replay was rejected by libclang: " + "; ".join(diagnostics)[:2000])
            if (_snapshot(clang, replay, source, context["dependencies"], max_buffer_bytes) != buffers
                    or _preprocessing(clang, replay, source) != preprocessing):
                raise IRError("native AST frozen replay changed preprocessing branches or parsed buffers")
        dependency_output = root / "dependencies.d"
        added = ["-ivfsoverlay", str(overlay), "-fsyntax-only", "-Xclang", "-ast-dump=json",
                 "-MD", "-MF", str(dependency_output), "-MT", "cpp-contracts-native-ast"]
        raw, diagnostic = _run([driver["path"], *arguments, *added, str(filename)], directory=directory,
                               timeout=timeout, limit=max_output_bytes)
        if not dependency_output.is_file() or dependency_output.stat().st_size > max_buffer_bytes:
            raise IRError("native AST driver dependency evidence is missing or exceeds its bound")
        dependencies = {str(source.absolute(path)) for path in _dependency_paths(dependency_output.read_text())}
        if dependencies != set(buffers):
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
                    and not item["deleted"] and item["kind"] != "FunctionTemplate"}
        if not required <= joined:
            raise IRError("native AST source declarations differ in location/type from the original parsed definitions")
    # Recheck original buffers and compiler files after every replay operation.
    _context(clang, tu, source, context)
    _snapshot(clang, tu, source, context["dependencies"], max_buffer_bytes)
    result = {"kind": "native-ast-capture", "schema_version": 1, "proof_status": "unproved",
              "source_context": context, "preprocessing": preprocessing, "declarations": declarations,
              "ast": ast, "source_locations": locations, "declaration_joins": joins,
              "driver_diagnostic": diagnostic, "raw_sha256": _hash(raw),
              "capture_flags": added, "vfs": {"fallthrough": False, "use_external_names": False,
                  "files": [{"virtual_path": virtual, "parsed_path": source.path(physical), "sha256": _hash(buffers[physical])}
                            for virtual, physical in sorted(mappings.items())]},
              "implementation": implementation, "input_fingerprint": input_fingerprint,
              "trusted_components": ["pinned compiler/runtime environment", "libclang parsed buffers and preprocessing record",
                                     "Clang driver JSON/dependency output", "source declaration/location/type join"]}
    result["fingerprint"] = digest(result)
    if not hasattr(tu, "_ir_native_captures"):
        tu._ir_native_captures = {}
    tu._ir_native_captures[cache_key] = copy.deepcopy(result)
    return result
