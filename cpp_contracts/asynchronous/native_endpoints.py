"""Selected constructor edges from the shared frozen native query transaction.

Only Clang chooses the callee. This parser reads the pinned diagnostic/dump
transport and joins exact source anchors to original canonical declarations and
one retained JSON observation. Pointer identities never cross observations.
"""

import base64
import copy
import hashlib
import json
import os
from pathlib import Path
import re

from cpp_contracts.inventory import canonical_identity, function_cursors, selected_definition_cursors
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError

TRANSPORT_ID = "async-selected-constructors-v1"
_MATCHER = ('match cxxConstructExpr(hasAncestor(functionDecl(isExpansionInMainFile()).bind("owner")),'
            'hasDeclaration(cxxConstructorDecl().bind("callee"))).bind("expression")')
QUERIES = ("set bind-root false", "set traversal AsIs", "set output diag", _MATCHER,
           "set output dump", _MATCHER)
_KINDS = {"FunctionDecl": "FunctionDecl", "CXXMethodDecl": "CXXMethod",
          "CXXConstructorDecl": "CXXConstructor", "CXXDestructorDecl": "CXXDestructor",
          "CXXConversionDecl": "CXXConversion"}


class EndpointError(IRError):
    """Missing, ambiguous or stale native selected-declaration evidence."""


def queries_for(native, source_root):
    """Observe source roots and exact selected-file envelopes, not guessed callees."""
    names = {Path(record["definition_buffer"]["path"]).name for record in native.get("supporting_definitions", [])}
    if not names:
        return QUERIES
    # Clang may retain a relative include-search spelling instead of its VFS
    # canonical path. This filename envelope only limits observation. Exact
    # original source/type/canonical joins and complete JSON coverage admit it.
    def literal(name):
        if any(character in name for character in "\\[]\n\r"):
            raise EndpointError("selected filename needs an explicit native regex transport")
        return ''.join('[' + c + ']' if c in '.+*?^$(){}|' else c for c in name)
    envelope = ','.join(['isExpansionInMainFile()', *("isExpansionInFileMatching(" + json.dumps("(^|/)" + literal(name) + "$") + ")" for name in sorted(names))])
    matcher = 'match cxxConstructExpr(hasAncestor(functionDecl(anyOf(' + envelope + ')).bind("owner")),hasDeclaration(cxxConstructorDecl().bind("callee"))).bind("expression")'
    return (*QUERIES[:3], matcher, QUERIES[4], matcher)


def implementation_identity():
    value = {"module": __name__, "protocol_version": 1,
             "sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             "transport_id": TRANSPORT_ID, "queries": list(QUERIES)}
    return {**value, "fingerprint": digest(value)}


def _sections(raw):
    if not isinstance(raw, bytes):
        raise EndpointError("native endpoint output must be raw bytes")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        raise EndpointError("native endpoint output is not UTF-8") from error
    if any(ord(c) < 32 and c not in "\n\t" or ord(c) == 127 for c in text):
        raise EndpointError("native endpoint output contains unsupported controls")
    sections, records, current = [], [], None
    for line in text.splitlines():
        match = re.fullmatch(r"Match #([1-9][0-9]*):", line)
        summary = re.fullmatch(r"([0-9]+) match(?:es)?\.", line)
        if match:
            if current is not None:
                records.append(current)
            if int(match[1]) != len(records) + 1:
                raise EndpointError("native endpoint match numbering differs")
            current = []
        elif summary:
            if current is not None:
                records.append(current)
            if int(summary[1]) != len(records):
                raise EndpointError("native endpoint result section is incomplete")
            sections.append(records)
            records, current = [], None
        elif current is not None:
            current.append(line)
        elif line:
            raise EndpointError("unexpected native endpoint output outside a match")
    if current is not None or records or len(sections) != 2 or len(sections[0]) != len(sections[1]):
        raise EndpointError("native endpoint needs matching complete diagnostic and dump sections")
    return sections


def _diagnostics(lines):
    bindings = {}
    for line in lines:
        if not line:
            continue
        match = re.fullmatch(r'(/[^\n]+):([1-9][0-9]*):([1-9][0-9]*): note: "([a-z]+)" binds here', line)
        if match is None or match[4] not in {"owner", "callee", "expression"} or match[4] in bindings:
            # Macro expansion notes need an explicit source-stack transport;
            # never collapse those frames to one convenient source position.
            raise EndpointError("native endpoint diagnostic/source stack is unsupported or ambiguous")
        bindings[match[4]] = (match[1], int(match[2]), int(match[3]))
    if set(bindings) != {"owner", "callee", "expression"}:
        raise EndpointError("native endpoint diagnostic binding is missing")
    return bindings


def _headers(lines):
    result, active = {}, None
    for line in lines:
        match = re.fullmatch(r'Binding for "([a-z]+)":', line)
        if match:
            active = match[1]
            if active not in {"owner", "callee", "expression"} or active in result:
                raise EndpointError("native endpoint dump binding is unexpected or duplicated")
            result[active] = None
        elif active is not None and result[active] is None:
            if not line:
                raise EndpointError("native endpoint dump has no root header")
            result[active] = line
        elif line and active is None:
            raise EndpointError("native endpoint dump has output before its binding")
    if set(result) != {"owner", "callee", "expression"} or any(v is None for v in result.values()):
        raise EndpointError("native endpoint dump is incomplete")
    parsed = {}
    for label, header in result.items():
        match = re.fullmatch(r"([A-Za-z][A-Za-z0-9]*) (0x[0-9a-f]+) (.+)", header)
        if match is None:
            raise EndpointError("native endpoint root header is unsupported")
        types = re.findall(r"'([^'\n]*)'", match[3])
        if not types:
            raise EndpointError("native endpoint header has no native type spelling")
        parsed[label] = {"kind": match[1], "local_id": match[2], "header": header, "types": types}
    if parsed["callee"]["kind"] != "CXXConstructorDecl" or parsed["owner"]["kind"] not in _KINDS:
        raise EndpointError("native endpoint selected declaration has the wrong kind")
    if parsed["expression"]["kind"] not in {"CXXConstructExpr", "CXXTemporaryObjectExpr"}:
        raise EndpointError("native endpoint expression has the wrong kind")
    return parsed


class _Buffers:
    def __init__(self, source_root, working_directory, buffers, aliases=None):
        self.root, self.directory = Path(source_root), Path(working_directory)
        self.buffers = buffers
        self.aliases = aliases or {}

    def path(self, filename):
        path = Path(filename)
        if not path.is_absolute():
            path = self.directory / path
        # Paths were normalized by SourceContext before serialization. No
        # filesystem resolution or fresh file reads participate in this join.
        path = Path(os.path.normpath(path))
        if str(path) in self.aliases:
            return self.aliases[str(path)]
        try:
            return path.relative_to(self.root).as_posix()
        except ValueError:
            return path.as_posix()

    def point(self, point):
        filename, line, column = point
        path = self.path(filename)
        if path not in self.buffers:
            raise EndpointError("native endpoint source anchor is outside frozen parsed buffers")
        data = self.buffers[path]
        lines = data.splitlines(keepends=True)
        if not 1 <= line <= len(lines) or not 1 <= column <= len(lines[line - 1]) + 1:
            raise EndpointError("native endpoint source anchor exceeds its parsed buffer")
        return {"file": path, "offset": sum(map(len, lines[:line - 1])) + column - 1}


def _range(header, buffers):
    # Pinned native AST dump location notation, never a source-language parser.
    match = re.search(r"<(/[^<>\n]+):([1-9][0-9]*):([1-9][0-9]*)(?:, (?:col:([1-9][0-9]*)|line:([1-9][0-9]*):([1-9][0-9]*)|(/[^<>\n]+):([1-9][0-9]*):([1-9][0-9]*)))?>", header)
    if match is None:
        raise EndpointError("native endpoint expression range is not a concrete nonmacro source range")
    first = (match[1], int(match[2]), int(match[3]))
    last = ((match[1], int(match[2]), int(match[4])) if match[4] else
            (match[1], int(match[5]), int(match[6])) if match[5] else
            (match[7], int(match[8]), int(match[9])) if match[7] else first)
    begin, end = buffers.point(first), buffers.point(last)
    if begin["file"] != end["file"] or begin["offset"] > end["offset"]:
        raise EndpointError("native endpoint expression range is inconsistent")
    return {"begin": begin, "end": end}


def _nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.get("inner", []):
            yield from _nodes(child)


def _join_decl(header, anchor, declarations):
    kind = _KINDS[header["kind"]]
    matching = {item["id"] for item in declarations if item["kind"] in {kind, "FunctionTemplate"}
                and {key: item["extent"]["begin"][key] for key in ("file", "offset")} == anchor
                and set(header["types"]).intersection({item["signature"], item["canonical_signature"]})}
    if len(matching) > 1:
        raise EndpointError("native endpoint declaration has an ambiguous canonical source join")
    return next(iter(matching), None)


def join_output(raw, native, declarations, buffers, *, complete=False):
    """Join two observations using source/canonical anchors, never pointer IDs."""
    diag, dumps = _sections(raw)
    locations = {}
    for item in native["source_locations"]:
        key = (item["json_id"], item["kind"])
        if key in locations and locations[key] != item:
            raise EndpointError("native JSON has inconsistent repeated source locations")
        locations[key] = item
    joined = {}
    for item in native["declaration_joins"]:
        if item["status"] == "joined":
            if item["json_id"] in joined and joined[item["json_id"]] != item["target_id"]:
                raise EndpointError("native JSON has conflicting canonical declaration joins")
            joined[item["json_id"]] = item["target_id"]
    functions = {}
    for node in _nodes(native["ast"]):
        if node.get("kind") in _KINDS and node.get("id") in joined and "inner" in node:
            functions.setdefault(joined[node["id"]], []).append(node)
    rows, ignored, query_ids, json_ids = [], [], {}, {}
    for diagnostic, dump in zip(diag, dumps):
        headers = _headers(dump)
        owner_notes = [match for line in diagnostic if (match := re.fullmatch(
            r'(/[^\n]+):([1-9][0-9]*):([1-9][0-9]*): note: "owner" binds here', line))]
        if len(owner_notes) != 1:
            raise EndpointError("native endpoint owner diagnostic is missing or ambiguous")
        note = owner_notes[0]
        owner_anchor = buffers.point((note[1], int(note[2]), int(note[3])))
        owner = _join_decl(headers["owner"], owner_anchor, declarations)
        if owner is None:
            if not complete:
                raise EndpointError("native endpoint owner has no original canonical declaration")
            ignored.append({"owner": owner_anchor, "kind": headers["owner"]["kind"],
                            "types": headers["owner"]["types"], "status": "outside-explicit-declaration-index"})
            continue
        anchors = {label: buffers.point(point) for label, point in _diagnostics(diagnostic).items()}
        span = _range(headers["expression"]["header"], buffers)
        if span["begin"] != anchors["expression"]:
            raise EndpointError("native endpoint diagnostic and expression range differ")
        candidates = set()
        for function in functions.get(owner, []):
            for node in _nodes(function):
                if node.get("kind") != headers["expression"]["kind"]:
                    continue
                location = locations.get((node["id"], node["kind"]), {}).get("range", {})
                if all(location.get(side) == {"spelling": point, "expansion": point} for side, point in span.items()) and set(headers["expression"]["types"]).intersection(
                        {node.get("type", {}).get("qualType"), node.get("type", {}).get("desugaredQualType")}):
                    candidates.add(node["id"])
        if len(candidates) != 1:
            raise EndpointError("native endpoint expression has no unique owner/source/range/type JSON join")
        json_id = candidates.pop()
        callee = _join_decl(headers["callee"], anchors["callee"], declarations)
        row = {"owner_id": owner, "json_id": json_id, "expression_kind": headers["expression"]["kind"],
               "range": span, "constructor": callee, "status": "joined" if callee else "unresolved",
               "selected_declaration": {"kind": headers["callee"]["kind"], "source": anchors["callee"],
                                        "types": headers["callee"]["types"]}}
        # One query-local node can recur under OpaqueValueExpr; two distinct
        # query-local nodes collapsed onto one JSON object are ambiguous.
        query_id = headers["expression"]["local_id"]
        if query_id in query_ids and query_ids[query_id] != row:
            raise EndpointError("one native endpoint expression has conflicting selected edges")
        if json_id in json_ids and json_ids[json_id] != query_id:
            raise EndpointError("distinct native expressions collapse onto one source/JSON anchor")
        if query_id not in query_ids:
            rows.append(row)
        query_ids[query_id], json_ids[json_id] = row, query_id
    if complete:
        required = {node["id"] for owners in functions.values() for owner in owners for node in _nodes(owner)
                    if node.get("kind") in {"CXXConstructExpr", "CXXTemporaryObjectExpr"}}
        if required != set(json_ids):
            raise EndpointError("native endpoint selected-body constructor coverage differs: " + str(len(required - set(json_ids))) + " missing")
    result = {"raw_matches": len(diag), "endpoints": rows}
    if complete:
        result["ignored_owner_matches"] = ignored
    return result


def _declarations(clang, tu, source, native):
    originals = native["declarations"]
    result = []
    supporting = selected_definition_cursors(clang, tu, source, tuple(native["source_context"].get("selected_definitions", [])))
    if [record for _, record in supporting] != native.get("supporting_definitions", []):
        raise EndpointError("native endpoint supporting definition selection changed")
    for cursor, _ in [*function_cursors(clang, tu, source), *((cursor, False) for cursor, _ in supporting)]:
        identifier = canonical_identity(clang, cursor, source)[0]
        type_ = clang.getCursorType(cursor)
        observed = {"id": identifier, "kind": clang.kind(cursor),
                    "location": source.location(clang.location(clang.getCursorLocation(cursor))),
                    "signature": clang.string(clang.getTypeSpelling(type_)),
                    "canonical_signature": clang.string(clang.getTypeSpelling(clang.getCanonicalType(type_))),
                    "defaulted": bool(clang.CXXMethod_isDefaulted(cursor)),
                    "deleted": bool(clang.CXXMethod_isDeleted(cursor))}
        matches = [item for item in originals if all(item.get(key) == value for key, value in observed.items())]
        if not matches or any(item != matches[0] for item in matches):
            raise EndpointError("native endpoint original canonical declaration index changed")
        result.append({**matches[0], "extent": source.extent(clang, cursor)})
    if {row["id"] for row in result} != {row["id"] for row in originals}:
        raise EndpointError("native endpoint original canonical declaration coverage changed")
    return result


def _binding(result, native, source_root):
    receipt = result["receipt"]
    context = native["source_context"]
    if (receipt["source_root"] != str(source_root) or receipt["working_directory"] != context["working_directory"]
            or receipt["source"] != context["translation_unit"] or receipt["arguments"] != context["arguments"]
            or receipt["dependencies"] != context["dependencies"] or receipt["preprocessing"] != native["preprocessing"]
            or receipt["backend_fingerprint"] != digest(context["toolchain"]["native_role_backend"])
            or receipt["toolchain"] != {"driver": context["toolchain"]["driver_executable"],
                                         "libclang": context["toolchain"]["libclang_library"]}
            or receipt["transport"]["id"] != TRANSPORT_ID or receipt["transport"]["queries"] != list(queries_for(native, source_root))
            or receipt["transport"]["caller"]["module"] != __name__
            or receipt["transport"]["caller"]["implementation"] != {"path": str(Path(__file__).resolve()), "sha256": implementation_identity()["sha256"]}
            or receipt["raw_output_sha256"] != hashlib.sha256(result["raw_output"]).hexdigest()
            or digest({k: v for k, v in receipt.items() if k != "fingerprint"}) != receipt["fingerprint"]):
        raise EndpointError("native endpoint query differs from its exact source/context/tool/transport binding")


def capture_endpoints(clang, tu, source, native, *, timeout=60, max_bytes=128 * 1024 * 1024, expected=None):
    """Capture actual selected constructor edges while the original TU lives."""
    from cpp_contracts.inventory import capture_query
    from cpp_contracts.ir.identity import implementation_identity as core_identity
    if (native.get("kind") != "native-ast-capture" or type(native.get("schema_version")) is not int
            or native["schema_version"] != 1 or native.get("implementation") != core_identity()):
        raise EndpointError("native endpoint JSON is not a current installed native capture")
    if digest({k: v for k, v in native.items() if k != "fingerprint"}) != native.get("fingerprint"):
        raise EndpointError("native endpoint JSON capture fingerprint differs")
    result = capture_query(clang, tu, source, queries=queries_for(native, source.root), transport_id=TRANSPORT_ID,
                           timeout=timeout, max_bytes=max_bytes, expected=expected)
    _binding(result, native, source.root)
    original = _declarations(clang, tu, source, native)
    frozen = {}
    for filename in tu.includes():
        path, data = source.path(filename), clang.file_contents(tu.handle, filename)
        if path in frozen and frozen[path] != data:
            raise EndpointError("native endpoint has conflicting original parsed-buffer aliases")
        frozen[path] = data
    if sorted(({"path": p, "sha256": hashlib.sha256(data).hexdigest()} for p, data in frozen.items()), key=lambda row: row["path"]) != native["source_context"]["dependencies"]:
        raise EndpointError("native endpoint parsed buffers differ from the JSON source context")
    aliases = {}
    query_files = {row["virtual_path"]: row for row in result["receipt"]["vfs"]["files"]}
    for row in native["vfs"]["files"]:
        if query_files.get(row["virtual_path"]) != row:
            raise EndpointError("native endpoint query and JSON use different parsed-file aliases")
        previous = aliases.setdefault(row["virtual_path"], row["parsed_path"])
        if previous != row["parsed_path"]:
            raise EndpointError("native endpoint has ambiguous frozen-file aliases")
    try:
        joined = join_output(result["raw_output"], native, original,
                             _Buffers(str(source.root), str(source.working_directory), frozen, aliases), complete=True)
    except EndpointError as error:
        error.transaction = result
        raise
    value = {"kind": "async-native-endpoints", "schema_version": 1, "proof_status": "unproved",
             "native_capture": native["fingerprint"], "implementation": implementation_identity(),
             "source_context": copy.deepcopy(native["source_context"]),
             "query": {"raw_base64": base64.b64encode(result["raw_output"]).decode("ascii"), "receipt": result["receipt"]},
             "declarations": original,
             "parsed_buffers": [{"path":path,"sha256":hashlib.sha256(data).hexdigest(),
                 "base64":base64.b64encode(data).decode("ascii")} for path,data in sorted(frozen.items())], **joined}
    return {**value, "fingerprint": digest(value)}


def validate_endpoints(native, endpoints):
    """Recheck the retained transport, frozen buffers and every canonical join."""
    from .evidence import validate_native
    validate_native(native)
    if (not isinstance(endpoints,dict) or set(endpoints)!={'kind','schema_version','proof_status',
            'native_capture','implementation','source_context','query','declarations','parsed_buffers',
            'raw_matches','endpoints','ignored_owner_matches','fingerprint'}
            or endpoints['kind']!='async-native-endpoints' or type(endpoints['schema_version'])is not int or endpoints['schema_version']!=1
            or endpoints['proof_status']!='unproved' or endpoints['implementation']!=implementation_identity()
            or endpoints['native_capture']!=native['fingerprint']
            or endpoints['source_context']!=native['source_context']
            or endpoints['fingerprint']!=digest({k:v for k,v in endpoints.items()if k!='fingerprint'})):
        raise EndpointError('retained selected endpoint packet is incomplete or stale')
    try:
        raw=base64.b64decode(endpoints['query']['raw_base64'],validate=True)
        receipt=endpoints['query']['receipt']
        _binding({'raw_output':raw,'receipt':receipt},native,Path(receipt['source_root']))
        buffers={}
        for row in endpoints['parsed_buffers']:
            if set(row)!={'path','sha256','base64'} or row['path']in buffers:
                raise EndpointError('selected endpoint frozen buffer is duplicated or malformed')
            data=base64.b64decode(row['base64'],validate=True)
            if hashlib.sha256(data).hexdigest()!=row['sha256']:
                raise EndpointError('selected endpoint frozen buffer digest differs')
            buffers[row['path']]=data
        if sorted([{'path':path,'sha256':hashlib.sha256(data).hexdigest()}for path,data in buffers.items()],
                  key=lambda row:row['path'])!=native['source_context']['dependencies']:
            raise EndpointError('selected endpoint retained parsed closure differs')
        originals=[{k:v for k,v in row.items()if k!='extent'}for row in endpoints['declarations']]
        if sorted(originals,key=digest)!=sorted(native['declarations'],key=digest):
            raise EndpointError('selected endpoint original canonical declarations differ')
        aliases={row['virtual_path']:row['parsed_path']for row in native['vfs']['files']}
        joined=join_output(raw,native,endpoints['declarations'],
            _Buffers(receipt['source_root'],receipt['working_directory'],buffers,aliases),complete=True)
        if any(endpoints[key]!=value for key,value in joined.items()):
            raise EndpointError('retained selected endpoint joins differ from the complete raw query')
    except (ValueError,KeyError,TypeError) as error:
        raise EndpointError('retained selected endpoint encoding is invalid') from error
    return endpoints
