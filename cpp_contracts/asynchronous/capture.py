"""Capture actual libclang coroutine AST evidence during the shared source parse.

This is inspectable source evidence, not a coroutine semantics or certificate.
No cursor or translation-unit-owned object escapes the parse lifetime.
"""

import base64
import copy
import hashlib

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import FUNCTION_KINDS, digest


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
    def node(value):
        kind = clang.kind(value)
        result = {"kind": kind, "source": source.extent(clang, value),
                  "spelling": clang.string(clang.getCursorSpelling(value)),
                  "type": clang.string(clang.getTypeSpelling(clang.getCursorType(value))),
                  "children": [node(child) for child in clang.children(value)]}
        if kind == "CallExpr":
            target = clang.getCursorReferenced(value)
            if clang.kind(target) in FUNCTION_KINDS:
                result["callee"] = canonical_identity(clang, target, source)[0]
                result["callee_usr"] = source.normalize(clang.string(clang.getCursorUSR(target)))
            else:
                result["callee"] = None
                result["callee_status"] = "unresolved AST call target: " + clang.kind(target)
        return result

    filename = clang.location(clang.getCursorLocation(cursor))["file"]
    buffer = clang.file_contents(tu.handle, filename)
    result = {"function": entry["id"], "source_fingerprint": entry["source_fingerprint"],
              "dependency_fingerprint": entry["dependency_fingerprint"],
              "compilation_context": ({"status": "captured", **copy.deepcopy(source_context)} if source_context is not None
                                      else {"status": "active-context-not-exposed-by-shared-lowerer",
                                            "merged_observing_contexts": sorted(entry["translation_units"])}),
              "source_buffer": {"path": source.path(filename),
                                "sha256": hashlib.sha256(buffer).hexdigest(),
                                "bytes_base64": base64.b64encode(buffer).decode("ascii")},
              "ast": node(body), "status": "unsupported",
              "reason": "actual coroutine AST captured; frame/suspension semantics not yet checked"}
    result["fingerprint"] = digest(result)
    return result
