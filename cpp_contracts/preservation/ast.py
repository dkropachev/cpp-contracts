"""Retain actual Clang AST observations, independently of the IR Lowerer.

Only low-level libclang bindings are shared. No verification IR node is consulted
when constructing this tree. Parser/type-checker correctness remains trusted.
"""

import base64
import hashlib
from pathlib import Path

from cpp_contracts.inventory import SourceContext, canonical_identity, function_cursors, inventory
from cpp_contracts.ir.clang import IRClang


def _type(clang, type_):
    type_ = clang.getCanonicalType(type_)
    # Layout of dependent/pseudo/record/function types is outside the model;
    # asking libclang for it can crash on valid bound-member expressions.
    size = clang.Type_getSizeOf(type_) if type_.kind in {*range(3, 21), 101} else None
    result = {"clang_kind": type_.kind, "spelling": clang.string(clang.getTypeSpelling(type_)),
              "bytes": size, "volatile": bool(clang.isVolatileQualifiedType(type_))}
    if type_.kind == 101:
        result["pointee"] = _type(clang, clang.getPointeeType(type_))
    return result


def _tree(clang, source, cursor):
    kind = clang.kind(cursor)
    node = {"kind": kind, "source": source.extent(clang, cursor),
            "type": _type(clang, clang.getCursorType(cursor)),
            "tokens": clang.token_spellings(cursor),
            "children": [_tree(clang, source, child) for child in clang.children(cursor)]}
    if kind in {"BinaryOperator", "UnaryOperator", "CompoundAssignOperator"}:
        node["operator"] = clang.operator(cursor, "Unary" if kind == "UnaryOperator" else "Binary")
    if kind in {"IntegerLiteral", "CXXBoolLiteralExpr"}:
        node["literal"] = clang.integer(cursor)
    if kind in {"ParmDecl", "VarDecl", "DeclRefExpr"}:
        target = clang.getCursorReferenced(cursor) if kind == "DeclRefExpr" else cursor
        node["declaration"] = source.location(clang.location(clang.getCursorLocation(target)))
        node["declaration_kind"] = clang.kind(target)
    return node


def capture(source_root, compilation_database, profiles, toolchain_lock, **options):
    """Fresh inventory and reparse with exact parsed-buffer evidence retained.

    Definitions observed under different contexts are retained separately. The
    semantic checker must check each; no first-observation selection is allowed.
    """
    source_root = Path(source_root).resolve()
    options.pop("extension", None)  # AST observation never invokes the IR extension Lowerer.
    inputs = inventory(source_root, compilation_database, profiles, toolchain_lock, **options)
    clang = IRClang(options.get("library"))
    output = {"schema_version": 1, "kind": "clang-ast-observations", "inventory": inputs, "profiles": []}
    for profile in inputs["profiles"]:
        result = {"id": profile["id"], "status": profile["status"], "observations": []}
        output["profiles"].append(result)
        if profile["status"] != "inventoried":
            continue
        entries = {entry["id"]: entry for entry in profile["functions"]}
        for evidence in profile["translation_units"]:
            if evidence["status"] != "parsed":
                continue
            directories = [arg.split("=", 1)[1] for arg in evidence["arguments"] if arg.startswith("-working-directory=")]
            if len(directories) != 1:
                raise ValueError("inventory context lacks a unique working directory")
            source = SourceContext(source_root, options.get("include_prefixes", (".",)), directories[0], options.get("exclude_prefixes", ()))
            with clang.parse(source_root / evidence["file"], evidence["arguments"]) as tu:
                if any(item["severity"] >= 3 for item in tu.diagnostics()):
                    raise ValueError("Clang rejected AST observation reparse")
                buffers = [{"path": source.path(path), "base64": base64.b64encode(clang.file_contents(tu.handle, path)).decode("ascii")}
                           for path in tu.includes()]
                dependencies = sorted(({"path": item["path"], "sha256": hashlib.sha256(base64.b64decode(item["base64"])).hexdigest()}
                                       for item in buffers), key=lambda item: item["path"])
                if dependencies != evidence["dependencies"]:
                    raise ValueError("parsed buffers changed after inventory")
                for cursor, is_lambda in function_cursors(clang, tu, source):
                    identity, _, _ = canonical_identity(clang, cursor, source)
                    if identity not in entries or not clang.isCursorDefinition(cursor):
                        continue
                    result["observations"].append({"target_id": identity, "context": evidence["context"],
                        "arguments": evidence["arguments"], "parsed_buffers": buffers, "is_lambda": is_lambda,
                        "result_type": _type(clang, clang.getCursorResultType(cursor)),
                        "noexcept": clang.getCursorExceptionSpecificationType(cursor) in {1, 4, 9},
                        "tree": _tree(clang, source, cursor)})
    return output
