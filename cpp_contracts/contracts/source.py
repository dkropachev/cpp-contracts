"""Recover specification types from the original AST, including private fields."""

import ctypes as C
import hashlib
from pathlib import Path
import re

from cpp_contracts.inventory import SourceContext, canonical_identity, driver_identity, function_cursors
from cpp_contracts.inventory.clang import Clang, String, Type


FUNCTIONS = {"FunctionDecl", "CXXMethod", "CXXConstructor", "CXXDestructor", "CXXConversion", "FunctionTemplate"}
RECORDS = {"StructDecl", "ClassDecl", "UnionDecl", "ClassTemplate", "ClassTemplatePartialSpecialization"}


class SourceError(ValueError):
    pass


def canonical_record_identity(clang, type_, source):
    """Return the existing contract record ID, canonical declaration USR and C++ spelling.

    The type and its declaration must belong to a live translation unit. Aliases
    and top-level cv qualifiers denote the same record; specializations retain
    their canonical declaration identity and spelling. Non-records are rejected.
    """
    type_ = clang.getCanonicalType(type_)
    declaration = clang.getTypeDeclaration(type_)
    definition = clang.getCursorDefinition(declaration)
    if clang.kind(definition) not in {"InvalidFile", "NoDeclFound"}:
        declaration = definition
    if clang.kind(declaration) not in RECORDS:
        raise SourceError("canonical record identity requires an original record type")
    spelling = re.sub(r"^(?:(?:const|volatile)\s+)+", "", source.normalize(clang.string(clang.getTypeSpelling(type_))))
    usr = source.normalize(clang.string(clang.getCursorUSR(declaration)))
    return {"id": hashlib.sha256((usr + "|" + spelling).encode()).hexdigest(), "usr": usr, "cpp": spelling}


def source_types(report, library=None):
    """Return Python values only; no cursor/type outlives its owning TU."""
    root = Path(report["source_root"]).resolve()
    clang = Clang(library)
    if clang.string(clang.getClangVersion()) != report["toolchain"]["libclang"]:
        raise SourceError("libclang differs from inventoried toolchain")
    def check_toolchain():
        if (driver_identity() != report["toolchain"].get("driver_executable") or
                clang.library_identity() != report["toolchain"].get("libclang_library")):
            raise SourceError("Clang driver or loaded-library file differs from inventory; regenerate inventory")
    check_toolchain()
    clang._bind("getTypeKindSpelling", String, C.c_uint)
    clang._bind("getPointeeType", Type, Type)
    clang._bind("getArrayElementType", Type, Type)
    clang._bind("getArraySize", C.c_longlong, Type)
    clang._bind("Type_getSizeOf", C.c_longlong, Type)
    clang._bind("isConstQualifiedType", C.c_uint, Type)
    records, functions, scalar_types, readonly_types = {}, {}, {}, set()
    source = SourceContext(root, report["scope"]["include_prefixes"], exclude_prefixes=report["scope"].get("exclude_prefixes", ()))

    def remember_scalar(type_):
        spelling = re.sub(r"^(?:(?:const|volatile)\s+)+", "", type_["cpp"])
        unqualified = {**type_, "cpp": spelling}
        if spelling in scalar_types and scalar_types[spelling] != unqualified:
            raise SourceError("inconsistent original scalar type across translation units: " + spelling)
        scalar_types[spelling] = unqualified
        return type_

    def type_data(type_):
        type_ = clang.getCanonicalType(type_)
        kind = clang.string(clang.getTypeKindSpelling(type_.kind))
        cpp = source.normalize(clang.string(clang.getTypeSpelling(type_)))
        if clang.isConstQualifiedType(type_):
            readonly_types.add(cpp)
        if kind == "Void":
            return {"kind": "void"}
        if kind == "Bool":
            return remember_scalar({"kind": "bool", "bits": 1, "signed": False, "cpp": cpp})
        if kind in {"Char_S", "SChar", "Short", "Int", "Long", "LongLong", "Int128",
                    "Char_U", "UChar", "UShort", "UInt", "ULong", "ULongLong", "UInt128", "WChar", "Char16", "Char32"}:
            size = clang.Type_getSizeOf(type_)
            if size <= 0:
                raise SourceError(f"unknown integer width: {cpp}")
            return remember_scalar({"kind": "integer", "bits": size * 8,
                                    "signed": kind in {"Char_S", "SChar", "Short", "Int", "Long", "LongLong", "Int128", "WChar"}, "cpp": cpp})
        if kind in {"LValueReference", "RValueReference"}:
            return type_data(clang.getPointeeType(type_))
        if kind == "Pointer":
            return {"kind": "pointer", "bits": clang.Type_getSizeOf(type_) * 8, "pointee": type_data(clang.getPointeeType(type_)), "cpp": cpp}
        if kind in {"ConstantArray", "IncompleteArray"}:
            return {"kind": "array", "pointee": type_data(clang.getArrayElementType(type_)), "size": clang.getArraySize(type_), "cpp": cpp}
        if kind == "Record":
            identity = canonical_record_identity(clang, type_, source)
            identifier = identity["id"]
            declaration = clang.getTypeDeclaration(type_)
            definition = clang.getCursorDefinition(declaration)
            if clang.kind(definition) not in {"InvalidFile", "NoDeclFound"}:
                declaration = definition
            if identifier not in records:
                records[identifier] = {**identity, "fields": {}, "methods": {},
                                       "location": source.location(clang.location(clang.getCursorLocation(declaration)))}
                for child in ([] if source.exclusion(clang.location(clang.getCursorLocation(declaration))["file"]) else clang.children(declaration)):
                    if clang.kind(child) == "FieldDecl":
                        name = clang.string(clang.getCursorSpelling(child))
                        records[identifier]["fields"][name] = type_data(clang.getCursorType(child))
            return {"kind": "record", "id": identifier, "cpp": cpp}
        return {"kind": "symbolic", "cpp": cpp, "reason": "dependent or unsupported original C++ type"}

    def visit(cursor, entries, *, only_records=False):
        location = clang.getCursorLocation(cursor)
        if clang.Location_isInSystemHeader(location):
            return
        kind = clang.kind(cursor)
        if kind in RECORDS and not source.exclusion(clang.location(location)["file"]) and clang.isCursorDefinition(cursor):
            type_data(clang.getCursorType(cursor))
        if kind == "CXXThrowExpr" and not source.exclusion(clang.location(location)["file"]):
            # Native operand types include C++ conversions before throwing.
            # Rethrow has no operand and supplies no new exception type.
            for operand in clang.children(cursor):
                type_data(clang.getCursorType(operand))
        if not only_records and kind in FUNCTIONS and not source.exclusion(clang.location(location)["file"]):
            identifier, _, _ = canonical_identity(clang, cursor, source)
            if identifier in entries:
                entry = entries[identifier]
                parameters = [type_data(clang.getCursorType(c)) for c in clang.children(cursor) if clang.kind(c) == "ParmDecl"]
                result_type = clang.getCanonicalType(clang.getCursorResultType(cursor))
                result = type_data(result_type)
                result_category = "lvalue" if clang.string(clang.getTypeKindSpelling(result_type.kind)) == "LValueReference" else "rvalue"
                symbols = dict(zip(parameter_names(entry["parameters"]), parameters))
                if result["kind"] != "void":
                    symbols["result"] = result
                parent = clang.getCursorSemanticParent(cursor)
                self_type = None
                if clang.kind(parent) in RECORDS and not entry["qualifiers"]["static"]:
                    self_type = type_data(clang.getCursorType(parent))
                    symbols["self"] = self_type
                    if entry["qualifiers"]["const"]:
                        symbols["self"] = {**self_type, "cpp": "const " + self_type.get("cpp", "self")}
                        readonly_types.add(symbols["self"]["cpp"])
                data = {"symbols": symbols, "parameters": parameters, "result": result, "self": self_type,
                        "source": entry["owner"], "loops": []}
                # Definition names and body own the contract, even after an
                # earlier declaration was visited in this translation unit.
                if identifier not in functions or clang.isCursorDefinition(cursor):
                    functions[identifier] = data
                if self_type and self_type["kind"] == "record":
                    method = {"target_id": identifier, "parameters": parameters, "result": result,
                              "result_category": result_category, "qualifiers": entry["qualifiers"], "pure": False}
                    methods = records[self_type["id"]]["methods"].setdefault(clang.string(clang.getCursorSpelling(cursor)), [])
                    if not any(m["target_id"] == identifier for m in methods):
                        methods.append(method)
                def loops(child):
                    if child is not cursor and clang.kind(child) in FUNCTIONS | {"LambdaExpr"}:
                        return
                    if clang.kind(child) in {"ForStmt", "WhileStmt", "DoStmt", "CXXForRangeStmt"}:
                        data["loops"].append(source.location(clang.location(clang.getCursorLocation(child))))
                    for nested in clang.children(child):
                        loops(nested)
                loops(cursor)
        if only_records:
            for child in clang.children(cursor):
                if clang.kind(child) not in {"macro definition", "macro expansion", "inclusion directive"}:
                    visit(child, entries, only_records=True)

    results = {}
    for profile in report["profiles"]:
        if profile["status"] != "inventoried":
            continue
        functions, records, scalar_types, readonly_types = {}, {}, {}, set()
        entries = {entry["id"]: entry for entry in profile["functions"]}
        for command in profile["translation_units"]:
            if command["status"] != "parsed":
                continue
            source.constraint_cache.clear()
            with clang.parse(root / command["file"], command["arguments"]) as tu:
                if any(d["severity"] >= 3 for d in tu.diagnostics()):
                    raise SourceError("original source no longer parses; regenerate inventory")
                if {source.path(path) for path in tu.includes()} != {d["path"] for d in command["dependencies"]}:
                    raise SourceError("stale inventory include closure; regenerate inventory")
                for dependency in command["dependencies"]:
                    content = clang.file_contents(tu.handle, root / dependency["path"])
                    if hashlib.sha256(content).hexdigest() != dependency["sha256"]:
                        raise SourceError(f"stale inventory input: {dependency['path']}")
                visit(clang.getTranslationUnitCursor(tu.handle), entries, only_records=True)
                for cursor, _ in function_cursors(clang, tu, source):
                    visit(cursor, entries)
        missing = entries.keys() - functions.keys()
        if missing:
            raise SourceError("original AST binding missing: " + ", ".join(sorted(missing)))
        results[profile["id"]] = {"functions": functions, "records": records, "scalar_types": scalar_types,
                                 "readonly_types": sorted(readonly_types), "source_root": str(root)}
    check_toolchain()
    return results


def parameter_names(parameters):
    """Preserve valid source names and allocate collision-free synthetic names."""
    reserved = {"self", "result", "exception"}
    original = {p["name"] for p in parameters if p["name"] and p["name"] not in reserved}
    result = []
    for index, parameter in enumerate(parameters):
        name = parameter["name"]
        if not name or name in reserved:
            name = f"arg{index}" + ("_" + name if name else "")
            while name in original or name in result or name in reserved:
                name += "_"
        result.append(name)
    return result
