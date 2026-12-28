"""Retain actual Clang AST observations, independently of the IR Lowerer.

Only low-level libclang bindings are shared. No verification IR node is consulted
when constructing this tree. Parser/type-checker correctness remains trusted.
"""

import base64
import copy
import ctypes as C
import hashlib
from pathlib import Path

from cpp_contracts.inventory import SourceContext, canonical_identity, function_cursors, inventory
from cpp_contracts.inventory.extract import FUNCTION_KINDS
from cpp_contracts.contracts import canonical_record_identity
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.inventory.clang import Cursor


def _type(clang, type_, source=None, records=None):
    type_ = clang.getCanonicalType(type_)
    # Layout of dependent/pseudo/record/function types is outside the model;
    # asking libclang for it can crash on valid bound-member expressions.
    size = clang.Type_getSizeOf(type_) if type_.kind in {*range(3, 21), 101} else None
    result = {"clang_kind": type_.kind, "spelling": clang.string(clang.getTypeSpelling(type_)),
              "bytes": size, "volatile": bool(clang.isVolatileQualifiedType(type_))}
    if type_.kind == 101:
        result["pointee"] = _type(clang, clang.getPointeeType(type_), source, records)
    if type_.kind in {103, 104}:
        result["referent"] = _type(clang, clang.getPointeeType(type_), source, records)
    if type_.kind == 105 and source is not None:
        result["record"] = canonical_record_identity(clang, type_, source)
        if records is not None:
            _record(clang, source, type_, records)
    return result


def _record(clang, source, type_, records):
    identity = canonical_record_identity(clang, type_, source)
    if identity["id"] in records:
        return
    declaration = clang.getTypeDeclaration(clang.getCanonicalType(type_))
    definition = clang.getCursorDefinition(declaration)
    if clang.kind(definition) not in {"InvalidFile", "NoDeclFound"}:
        declaration = definition
    record = {**identity, "kind": clang.kind(declaration), "source": source.extent(clang, declaration),
              "fields": [], "members": [], "other_declarations": []}
    records[identity["id"]] = record
    for child in clang.children(declaration):
        kind = clang.kind(child)
        if kind == "FieldDecl":
            record["fields"].append(_tree(clang, source, child, records))
        elif kind in FUNCTION_KINDS:
            record["members"].append({"target_id": canonical_identity(clang, child, source)[0],
                "kind": kind, "source": source.extent(clang, child),
                "virtual": bool(clang.CXXMethod_isVirtual(child)) if kind in {"CXXMethod", "CXXDestructor"} else False,
                "defaulted": bool(clang.CXXMethod_isDefaulted(child)), "deleted": bool(clang.CXXMethod_isDeleted(child))})
        else:
            record["other_declarations"].append({"kind": kind, "source": source.extent(clang, child)})


def _tree(clang, source, cursor, records=None, memo=None):
    # Children and indexed arguments can expose the same cursor. Keep the
    # complete native cursor bytes local to this root in the live translation unit.
    if memo is None:
        memo = {}
    key = bytes(cursor)
    if key in memo:
        return memo[key]
    kind = clang.kind(cursor)
    node = {"kind": kind, "source": source.extent(clang, cursor),
            "type": _type(clang, clang.getCursorType(cursor), source, records),
            "tokens": clang.token_spellings(cursor),
            "children": [_tree(clang, source, child, records, memo) for child in clang.children(cursor)]}
    if kind in {"BinaryOperator", "UnaryOperator", "CompoundAssignOperator"}:
        node["operator"] = clang.operator(cursor, "Unary" if kind == "UnaryOperator" else "Binary")
    if kind in {"IntegerLiteral", "CXXBoolLiteralExpr"}:
        node["literal"] = clang.integer(cursor)
    if kind == "FieldDecl":
        node["bit_field"] = bool(clang.Cursor_isBitField(cursor))
    if kind == "VarDecl":
        node["storage_class"] = clang.Cursor_getStorageClass(cursor)
        node["tls_kind"] = clang.getCursorTLSKind(cursor)
    if kind in {"ParmDecl", "VarDecl", "FieldDecl", "DeclRefExpr", "MemberRef", "MemberRefExpr"}:
        target = clang.getCursorReferenced(cursor) if kind in {"DeclRefExpr", "MemberRef", "MemberRefExpr"} else cursor
        node["declaration"] = source.location(clang.location(clang.getCursorLocation(target)))
        node["declaration_kind"] = clang.kind(target)
        node["declaration_usr"] = source.normalize(clang.string(clang.getCursorUSR(target)))
        node["declaration_name"] = clang.string(clang.getCursorSpelling(target))
    if kind == "CallExpr":
        target = clang.getCursorReferenced(cursor)
        node["callee_kind"] = clang.kind(target)
        node["callee"] = canonical_identity(clang, target, source)[0] if node["callee_kind"] in FUNCTION_KINDS else None
        count = clang.Cursor_getNumArguments(cursor)
        node["arguments"] = [_tree(clang, source, clang.Cursor_getArgument(cursor, i), records, memo)
                             for i in range(count)] if count >= 0 else None
    memo[key] = node
    return node


def _with_closure(observations, records, profile_id, target):
    definitions = {o["target_id"]: o for o in observations}
    if len(definitions) != len(observations):
        raise ValueError("duplicate actual callable definitions in an AST context")
    # Select roots only after checking the whole context. Every definition
    # remains available to calls, field initializers and implicit destructors.
    if target is not None:
        observations = [o for o in observations if (profile_id, o["target_id"]) == target]
    def walk(node):
        yield node
        for child in node["children"]:
            yield from walk(child)
    for observation in observations:
        selected, selected_records, pending = {}, {}, [observation["target_id"]]
        def visit_type(type_):
            for key in ("pointee", "referent"):
                if key in type_:
                    visit_type(type_[key])
            if "record" in type_:
                visit_record(type_["record"]["id"])
        def visit_record(identity):
            if identity in selected_records:
                return
            record = records[identity]
            selected_records[identity] = record
            pending.extend(member["target_id"] for member in record["members"] if member["kind"] == "CXXDestructor")
            for field in record["fields"]:
                for node in walk(field):
                    visit_type(node["type"])
                    if node.get("callee"):
                        pending.append(node["callee"])
        while pending:
            identity = pending.pop()
            if identity in selected or identity not in definitions:
                continue
            definition = definitions[identity]
            selected[identity] = {k: v for k, v in definition.items() if k not in {"definitions", "records", "parsed_buffers"}}
            if definition.get("record_owner"):
                visit_record(definition["record_owner"])
            for node in walk(definition["tree"]):
                if node.get("callee"):
                    pending.append(node["callee"])
                visit_type(node["type"])
        observation["definitions"], observation["records"] = selected, selected_records
    return observations


def capture(source_root, compilation_database, profiles, toolchain_lock, *, builtin_targets=(), builtin_receipts=None, **options):
    """Fresh inventory and reparse with exact parsed-buffer evidence retained.

    Definitions observed under different contexts are retained separately. The
    semantic checker must check each; no first-observation selection is allowed.
    Treat the result as read-only. A call's children and arguments can share nodes.
    """
    return _capture(None, source_root, compilation_database, profiles, toolchain_lock,
                    builtin_targets=builtin_targets, builtin_receipts=builtin_receipts, **options)


def _capture(target, /, source_root, compilation_database, profiles, toolchain_lock, *,
             builtin_targets=(), builtin_receipts=None, **options):
    source_root = Path(source_root).resolve()
    if type(builtin_targets) is not tuple:
        raise ValueError("independent source builtin targets must be an explicit tuple")
    if builtin_targets:
        # Raw receipts are bound to descriptors across all source observations.
        target = None
        from cpp_contracts.lifetime.builtin import targets
        targets(builtin_targets)
        if type(builtin_receipts) is not list or builtin_receipts:
            raise ValueError("independent builtin AST capture needs an initially empty full receipt sink")
    options.pop("extension", None)  # AST observation never invokes the IR extension Lowerer.
    inputs = inventory(source_root, compilation_database, profiles, toolchain_lock, **options)
    clang = IRClang(options.get("library"))
    clang._bind("CXXMethod_isVirtual", C.c_uint, Cursor)
    clang._bind("Cursor_isBitField", C.c_uint, Cursor)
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
            source.native_role_backend = inputs["toolchain"]["native_role_backend"]
            with clang.parse(source_root / evidence["file"], evidence["arguments"]) as tu:
                if any(item["severity"] >= 3 for item in tu.diagnostics()):
                    raise ValueError("Clang rejected AST observation reparse")
                buffers = [{"path": source.path(path), "contents": clang.file_contents(tu.handle, path)}
                           for path in tu.includes()]
                dependencies = sorted(({"path": item["path"], "sha256": hashlib.sha256(item["contents"]).hexdigest()}
                                       for item in buffers), key=lambda item: item["path"])
                if dependencies != evidence["dependencies"]:
                    raise ValueError("parsed buffers changed after inventory")
                native_calls = []
                if builtin_targets:
                    from cpp_contracts.inventory import native_roles
                    from cpp_contracts.ir import capture_builtin_calls, validate_builtin_capture_receipt
                    if evidence.get("native_roles", {}).get("kind") == "native-associated-roles":
                        tu._native_role_facts = native_roles.capture(clang, tu, source)
                    if getattr(tu, "native_role_receipt", {"status": "not-needed; no role-sensitive declarations"}) != evidence["native_roles"]:
                        raise ValueError("independent AST source-role evidence differs from original inventory")
                    context = {"profile_id": profile["id"], "context": evidence["context"],
                        "translation_unit": evidence["file"], "working_directory": directories[0],
                        "arguments": list(evidence["arguments"]), "dependencies": copy.deepcopy(evidence["dependencies"]),
                        "native_roles": copy.deepcopy(evidence["native_roles"]), "toolchain": copy.deepcopy(inputs["toolchain"]),
                        "profile_input_fingerprint": profile["input_fingerprint"],
                        "source_revision": inputs["source_revision"], "source_dirty": inputs["source_dirty"]}
                    # Factual public producer on THIS original live source TU.
                    # No Lowerer, V, or lifetime semantic reifier supplies it.
                    native_calls = capture_builtin_calls(clang, tu, source, context, selected_targets=builtin_targets)
                    retained = set()
                    for call in native_calls:
                        validate_builtin_capture_receipt(call.capture_receipt, descriptor=call.descriptor)
                        if call.capture_receipt["fingerprint"] not in retained:
                            builtin_receipts.append(copy.deepcopy(call.capture_receipt))
                            retained.add(call.capture_receipt["fingerprint"])
                context_observations, records = [], {}
                for cursor, is_lambda in function_cursors(clang, tu, source):
                    identity, _, _ = canonical_identity(clang, cursor, source)
                    if identity not in entries or not clang.isCursorDefinition(cursor):
                        continue
                    parent = clang.getCursorSemanticParent(cursor)
                    owner = _type(clang, clang.getCursorType(parent), source, records).get("record") if clang.kind(parent) in {"StructDecl", "ClassDecl"} else None
                    context_observations.append({"target_id": identity, "context": evidence["context"],
                        "arguments": evidence["arguments"], "parsed_buffers": buffers, "is_lambda": is_lambda,
                        "result_type": _type(clang, clang.getCursorResultType(cursor), source, records),
                        "noexcept": clang.getCursorExceptionSpecificationType(cursor) in {1, 4, 9},
                        "record_owner": owner["id"] if owner else None,
                        "tree": _tree(clang, source, cursor, records)})
                    if builtin_targets:
                        context_observations[-1].update(native_builtin_targets=list(builtin_targets),
                            native_builtin_calls=[copy.deepcopy(call.descriptor) for call in native_calls
                                                  if call.descriptor["owner"]["source_id"] == identity])
                roots = _with_closure(context_observations, records, profile["id"], target)
                if not roots:
                    buffers.clear()
                    continue
                # Encode the same bytes we checked, once per retained context.
                for item in buffers:
                    item["base64"] = base64.b64encode(item.pop("contents")).decode("ascii")
                result["observations"].extend(roots)
    return output
