"""Capture actual libclang coroutine AST evidence during the shared source parse.

This is inspectable source evidence, not a coroutine semantics or certificate.
No cursor or translation-unit-owned object escapes the parse lifetime.
"""

import base64
import copy
import hashlib

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import FUNCTION_KINDS, digest
from cpp_contracts.contracts import canonical_record_identity
from .frames import frame_plan


def coroutine_body(clang, cursor):
    """Recognize Clang's expanded body, without parsing source tokens.

    libclang 22 exposes CoroutineBodyStmt as UnexposedStmt. Its first child is
    the user CompoundStmt; the remaining children contain synthesized promise,
    suspension, allocation and return operations. Ordinary UnexposedStmt nodes
    are not accepted as evidence of a coroutine merely because of their name.
    """
    for child in clang.children(cursor):
        if clang.kind(child) != "UnexposedStmt":
            continue
        children = clang.children(child)
        if children and clang.kind(children[0]) == "CompoundStmt":
            # These are compiler builtins referenced by the *actual AST*, not
            # matches against a source-level task/awaiter/promise class name.
            builtins = set()
            pending = list(children[1:])
            while pending:
                node = pending.pop()
                if clang.kind(node) == "CallExpr":
                    target = clang.getCursorReferenced(node)
                    builtins.add(clang.string(clang.getCursorSpelling(target)))
                pending.extend(clang.children(node))
            if {"__builtin_coro_size", "__builtin_coro_frame"} <= builtins:
                return child
    return None


def snapshot(clang, tu, source, entry, cursor, body, source_context=None):
    pending_callees = {}
    definitions = {}
    definition_files = set()

    def callee(target):
        identifier = canonical_identity(clang, target, source)[0]
        if identifier not in definitions:
            pending_callees.setdefault(identifier, target)
        return identifier

    def record(type_):
        canonical = clang.getCanonicalType(type_)
        if canonical.kind != 105:
            return None
        declaration = clang.getTypeDeclaration(canonical)
        definition = clang.getCursorDefinition(declaration)
        if clang.kind(definition) not in {"InvalidFile", "NoDeclFound"}:
            declaration = definition
        result = {**canonical_record_identity(clang, canonical, source),
                  "source": source.extent(clang, declaration), "destructor": None,
                  "destructor_status": "not-exposed; no trivial-cleanup rule inferred"}
        for child in clang.children(declaration):
            if clang.kind(child) == "CXXDestructor":
                result["destructor"] = callee(child)
                result["destructor_status"] = "explicit" if not clang.CXXMethod_isDefaulted(child) else "defaulted"
        return result

    def node(value):
        kind = clang.kind(value)
        result = {"kind": kind, "source": source.extent(clang, value),
                  "spelling": clang.string(clang.getCursorSpelling(value)),
                  "type": clang.string(clang.getTypeSpelling(clang.getCursorType(value))),
                  "children": [node(child) for child in clang.children(value)]}
        if kind == "CallExpr":
            target = clang.getCursorReferenced(value)
            if clang.kind(target) in FUNCTION_KINDS:
                result["callee"] = callee(target)
                result["callee_usr"] = source.normalize(clang.string(clang.getCursorUSR(target)))
                result["callee_kind"] = clang.kind(target)
            else:
                result["callee"] = None
                result["callee_status"] = "unresolved AST call target: " + clang.kind(target)
        if kind in {"VarDecl", "ParmDecl", "DeclRefExpr", "CallExpr"}:
            storage_type = record(clang.getCursorType(value))
            if storage_type is not None:
                result["record"] = storage_type
        if kind == "DeclRefExpr":
            target = clang.getCursorReferenced(value)
            result["referenced_declaration"] = {"kind": clang.kind(target),
                "usr": source.normalize(clang.string(clang.getCursorUSR(target))),
                "source": source.extent(clang, target)}
        return result

    filename = clang.location(clang.getCursorLocation(cursor))["file"]
    buffer = clang.file_contents(tu.handle, filename)
    ast = node(body)
    while pending_callees:
        identifier, target = pending_callees.popitem()
        if identifier in definitions:
            continue
        definition = clang.getCursorDefinition(target)
        available = clang.kind(definition) in FUNCTION_KINDS and bool(clang.isCursorDefinition(definition))
        # Register before walking a body, including recursive/cyclic call graphs.
        definitions[identifier] = {"id": identifier, "kind": clang.kind(target),
            "spelling": clang.string(clang.getCursorSpelling(target)),
            "source": source.extent(clang, target),
            "status": "definition-captured" if available else "definition-unavailable"}
        if available:
            definition_file = clang.location(clang.getCursorLocation(definition))["file"]
            if definition_file:
                definition_files.add(definition_file)
            definitions[identifier]["ast"] = node(definition)
    callee_buffers = []
    for path in sorted(definition_files):
        contents = clang.file_contents(tu.handle, path)
        callee_buffers.append({"path": source.path(path), "sha256": hashlib.sha256(contents).hexdigest(),
                               "bytes_base64": base64.b64encode(contents).decode("ascii")})
    result = {"function": entry["id"], "source_fingerprint": entry["source_fingerprint"],
              "dependency_fingerprint": entry["dependency_fingerprint"],
              "compilation_context": ({"status": "captured", **copy.deepcopy(source_context)} if source_context is not None
                                      else {"status": "active-context-not-exposed-by-shared-lowerer",
                                            "merged_observing_contexts": sorted(entry["translation_units"])}),
              "source_buffer": {"path": source.path(filename),
                                "sha256": hashlib.sha256(buffer).hexdigest(),
                                "bytes_base64": base64.b64encode(buffer).decode("ascii")},
              "ast": ast, "callees": sorted(definitions.values(), key=lambda item: item["id"]),
              "callee_source_buffers": callee_buffers, "status": "unsupported",
              "reason": "actual coroutine AST captured; frame/suspension semantics not yet checked"}
    result["frame_plan"] = frame_plan(result)
    result["fingerprint"] = digest(result)
    return result
