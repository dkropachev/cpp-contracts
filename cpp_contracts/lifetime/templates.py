"""Clang-instantiated class and function templates with canonical specialization receipts.

Every concrete instantiation binds its primary template identity, ordered
concrete template arguments, source locations/extents, parsed buffer digest,
and source/receipt fingerprints. Mutating any argument, template identity,
location, or source fingerprint fails closed.
"""

import copy
import ctypes as C
import hashlib

from cpp_contracts.contracts import canonical_record_identity
from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.clang import Cursor, Type
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError, _source

OPERATION = "template-specialization-boundary"
RECEIPT_SCHEMA_VERSION = 1
RECEIPT_KIND = "template-specialization-receipt"
SPECIALIZATION_KINDS = frozenset({
    "class-template-specialization",
    "function-template-specialization",
    "class-template-member-specialization",
})

# Matches CXTemplateArgumentKind in clang-c/Index.h (Clang 22.1.8).
CX_TEMPLATE_ARG_KINDS = {
    0: "null",
    1: "type",
    2: "declaration",
    3: "nullptr",
    4: "integral",
    5: "template",
    6: "template-expansion",
    7: "expression",
    8: "pack",
    9: "invalid",
}

SUPPORTED_ARG_KINDS = frozenset({"type", "integral", "nullptr"})


def _is_sha256(value):
    return isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def _bind_template_api(clang):
    bindings = (
        ("Cursor_getNumTemplateArguments", C.c_int, (Cursor,)),
        ("Cursor_getTemplateArgumentKind", C.c_int, (Cursor, C.c_uint)),
        ("Cursor_getTemplateArgumentType", Type, (Cursor, C.c_uint)),
        ("Cursor_getTemplateArgumentValue", C.c_longlong, (Cursor, C.c_uint)),
        ("Cursor_getTemplateArgumentUnsignedValue", C.c_ulonglong, (Cursor, C.c_uint)),
        ("Type_getNumTemplateArguments", C.c_int, (Type,)),
        ("Type_getTemplateArgumentAsType", Type, (Type, C.c_uint)),
        ("Type_getSizeOf", C.c_longlong, (Type,)),
        ("Type_getAlignOf", C.c_longlong, (Type,)),
        ("Cursor_getMangling", clang.getCursorSpelling.restype, (Cursor,)),
    )
    for name, restype, argtypes in bindings:
        if not hasattr(clang, name):
            clang._bind(name, restype, *argtypes)


def _qualified_name(clang, cursor):
    parts = []
    current = cursor
    while True:
        kind = clang.kind(current)
        if kind in {"TranslationUnit", "InvalidFile", "NoDeclFound", ""}:
            break
        spelling = clang.string(clang.getCursorSpelling(current))
        if spelling:
            parts.append(spelling)
        parent = clang.getCursorSemanticParent(current)
        if (parent.kind, parent.xdata, *parent.data) == (current.kind, current.xdata, *current.data):
            break
        current = parent
    return "::".join(reversed(parts))


def _describe_type_argument(clang, type_, index):
    canonical = clang.getCanonicalType(type_)
    spelling = clang.string(clang.getTypeSpelling(canonical))
    if not spelling:
        raise IRError(f"template type argument {index} has no canonical spelling")
    decl = clang.getTypeDeclaration(canonical)
    decl_kind = clang.kind(decl)
    decl_usr = clang.string(clang.getCursorUSR(decl)) if decl_kind not in {"NoDeclFound", "InvalidFile", ""} else ""
    size = clang.Type_getSizeOf(canonical)
    align = clang.Type_getAlignOf(canonical)
    return {
        "index": index,
        "kind": "type",
        "canonical_type": spelling,
        "type_kind": int(canonical.kind),
        "declaration_usr": decl_usr or None,
        "size_bytes": int(size) if size >= 0 else None,
        "align_bytes": int(align) if align >= 0 else None,
    }


def extract_template_arguments(clang, cursor):
    """Extract ordered concrete template arguments from a Clang specialization cursor."""
    _bind_template_api(clang)
    count = clang.Cursor_getNumTemplateArguments(cursor)
    if count >= 0:
        arguments = []
        for index in range(count):
            raw_kind = clang.Cursor_getTemplateArgumentKind(cursor, index)
            kind = CX_TEMPLATE_ARG_KINDS.get(raw_kind, "invalid")
            if kind in {"invalid", "null", "expression", "template-expansion", "declaration", "template", "pack"}:
                raise IRError(f"unsupported template argument kind {kind!r} at index {index}")
            if kind == "type":
                arg_type = clang.Cursor_getTemplateArgumentType(cursor, index)
                arguments.append(_describe_type_argument(clang, arg_type, index))
            elif kind == "integral":
                arg_type = clang.getCanonicalType(clang.Cursor_getTemplateArgumentType(cursor, index))
                spelling = clang.string(clang.getTypeSpelling(arg_type))
                unsigned_kinds = {3, 4, 5, 6, 7, 8, 9, 10, 11}
                signed = arg_type.kind not in unsigned_kinds
                val = (int(clang.Cursor_getTemplateArgumentValue(cursor, index)) if signed
                       else int(clang.Cursor_getTemplateArgumentUnsignedValue(cursor, index)))
                arguments.append({
                    "index": index,
                    "kind": "integral",
                    "canonical_type": spelling or "integral",
                    "signed": signed,
                    "value": val,
                })
            elif kind == "nullptr":
                arguments.append({"index": index, "kind": "nullptr", "canonical_type": "std::nullptr_t", "value": None})
            else:
                raise IRError(f"unsupported template argument kind {kind!r} at index {index}")
        return arguments

    # Fallback for class template specializations where libclang exposes args via CXType.
    cursor_type = clang.getCanonicalType(clang.getCursorType(cursor))
    type_count = clang.Type_getNumTemplateArguments(cursor_type)
    if type_count > 0:
        arguments = []
        for index in range(type_count):
            arg_type = clang.Type_getTemplateArgumentAsType(cursor_type, index)
            if arg_type.kind == 0:
                raise IRError(f"non-type class template argument at index {index} is unavailable through CXType")
            arguments.append(_describe_type_argument(clang, arg_type, index))
        return arguments
    return []


def _buffer_digest(clang, tu, source, location):
    file_path = location["file"]
    raw = clang.file_contents(tu.handle, source.absolute(file_path))
    return {"path": file_path, "sha256": hashlib.sha256(raw).hexdigest()}


def _primary_template_info(clang, template_cursor, source):
    usr = clang.string(clang.getCursorUSR(template_cursor))
    if not usr:
        raise IRError("primary template cursor lacks canonical USR")
    kind = clang.kind(template_cursor)
    if kind == "FunctionTemplate":
        canonical_id = canonical_identity(clang, template_cursor, source)[0]
    else:
        canonical_id = "template:" + hashlib.sha256((usr + "|" + _qualified_name(clang, template_cursor)).encode()).hexdigest()
    return {
        "id": canonical_id,
        "usr": usr,
        "qualified_name": _qualified_name(clang, template_cursor),
        "kind": kind,
        "location": source.location(clang.location(clang.getCursorLocation(template_cursor))),
        "extent": source.extent(clang, template_cursor),
    }


def build_specialization_receipt(*, specialization_kind, canonical_id, specialization_usr, qualified_name,
                                 primary_template, arguments, location, extent, buffer,
                                 owner_specialization=None):
    """Construct and seal a canonical template specialization receipt."""
    if specialization_kind not in SPECIALIZATION_KINDS:
        raise IRError("invalid template specialization kind")
    source_payload = {
        "specialization_kind": specialization_kind,
        "canonical_id": canonical_id,
        "specialization_usr": specialization_usr,
        "qualified_name": qualified_name,
        "primary_template": copy.deepcopy(primary_template),
        "owner_specialization": copy.deepcopy(owner_specialization),
        "arguments": copy.deepcopy(arguments),
        "location": copy.deepcopy(location),
        "extent": copy.deepcopy(extent),
        "buffer": copy.deepcopy(buffer),
    }
    source_fingerprint = digest(source_payload)
    body = {
        "schema_version": RECEIPT_SCHEMA_VERSION,
        "kind": RECEIPT_KIND,
        **source_payload,
        "source_fingerprint": source_fingerprint,
    }
    receipt = {**body, "receipt_fingerprint": digest(body)}
    validate_specialization_receipt(receipt)
    return receipt


def _validate_argument(arg, expected_index):
    if not isinstance(arg, dict) or arg.get("index") != expected_index:
        raise IRError("template argument missing or out-of-order index")
    kind = arg.get("kind")
    if kind not in SUPPORTED_ARG_KINDS:
        raise IRError(f"unsupported template argument kind: {kind!r}")
    if kind == "type":
        keys = {"index", "kind", "canonical_type", "type_kind", "declaration_usr", "size_bytes", "align_bytes"}
        if (set(arg) != keys or not isinstance(arg["canonical_type"], str) or not arg["canonical_type"]
                or type(arg["type_kind"]) is not int or arg["type_kind"] <= 0):
            raise IRError("invalid type template argument descriptor")
        if arg["declaration_usr"] is not None and (not isinstance(arg["declaration_usr"], str) or not arg["declaration_usr"]):
            raise IRError("invalid type template argument declaration USR")
        for dim in ("size_bytes", "align_bytes"):
            if arg[dim] is not None and (type(arg[dim]) is not int or arg[dim] < 0):
                raise IRError("invalid type template argument layout dimension")
    elif kind == "integral":
        keys = {"index", "kind", "canonical_type", "signed", "value"}
        if (set(arg) != keys or not isinstance(arg["canonical_type"], str) or not arg["canonical_type"]
                or type(arg["signed"]) is not bool or type(arg["value"]) is not int):
            raise IRError("invalid integral template argument descriptor")
        if not arg["signed"] and arg["value"] < 0:
            raise IRError("unsigned integral template argument cannot be negative")
    elif kind == "nullptr":
        if set(arg) != {"index", "kind", "canonical_type", "value"} or arg["value"] is not None:
            raise IRError("invalid nullptr template argument descriptor")
    else:
        raise IRError(f"unsupported template argument kind: {kind!r}")


def _validate_primary(primary):
    keys = {"id", "usr", "qualified_name", "kind", "location", "extent"}
    if (not isinstance(primary, dict) or set(primary) != keys
            or any(not isinstance(primary[k], str) or not primary[k] for k in ("id", "usr", "qualified_name", "kind"))):
        raise IRError("invalid primary template descriptor")
    _source({"begin": primary["location"], "end": primary["location"]})
    _source(primary["extent"])


def _validate_owner_specialization(owner):
    keys = {"id", "usr", "cpp", "primary_template_usr", "arguments", "location", "extent"}
    if (not isinstance(owner, dict) or set(owner) != keys
            or any(not isinstance(owner[k], str) or not owner[k] for k in ("id", "usr", "cpp", "primary_template_usr"))
            or not isinstance(owner["arguments"], list) or not owner["arguments"]):
        raise IRError("invalid owner class template specialization descriptor")
    for idx, arg in enumerate(owner["arguments"]):
        _validate_argument(arg, idx)
    _source({"begin": owner["location"], "end": owner["location"]})
    _source(owner["extent"])


def validate_specialization_receipt(receipt, *, expected_arguments=None, expected_source_fingerprint=None,
                                    expected_template_usr=None, expected_canonical_id=None):
    """Fail closed on any structural, argument, location, or fingerprint drift."""
    keys = {
        "schema_version", "kind", "specialization_kind", "canonical_id",
        "specialization_usr", "qualified_name", "primary_template",
        "owner_specialization", "arguments", "location", "extent", "buffer",
        "source_fingerprint", "receipt_fingerprint",
    }
    if (not isinstance(receipt, dict) or set(receipt) != keys
            or type(receipt["schema_version"]) is not int
            or receipt["schema_version"] != RECEIPT_SCHEMA_VERSION
            or receipt["kind"] != RECEIPT_KIND
            or receipt["specialization_kind"] not in SPECIALIZATION_KINDS):
        raise IRError("invalid template specialization receipt envelope")
    for key in ("canonical_id", "specialization_usr", "qualified_name"):
        if not isinstance(receipt[key], str) or not receipt[key]:
            raise IRError("template specialization receipt missing canonical identity")
    _validate_primary(receipt["primary_template"])
    _source({"begin": receipt["location"], "end": receipt["location"]})
    _source(receipt["extent"])
    buf = receipt["buffer"]
    if (not isinstance(buf, dict) or set(buf) != {"path", "sha256"}
            or not isinstance(buf["path"], str) or not buf["path"]
            or buf["path"] != receipt["location"]["file"]
            or not _is_sha256(buf["sha256"])):
        raise IRError("template specialization receipt buffer digest is invalid or unbound")
    if not isinstance(receipt["arguments"], list):
        raise IRError("template specialization arguments must be a list")
    for idx, arg in enumerate(receipt["arguments"]):
        _validate_argument(arg, idx)
    if receipt["specialization_kind"] == "class-template-member-specialization":
        if receipt["owner_specialization"] is None:
            raise IRError("class template member specialization requires owner specialization")
        _validate_owner_specialization(receipt["owner_specialization"])
        if receipt["primary_template"]["kind"] == "FunctionTemplate" and not receipt["arguments"]:
            raise IRError("member function template specialization requires concrete arguments")
    else:
        if receipt["owner_specialization"] is not None:
            raise IRError("non-member specialization must not carry owner specialization")
        if not receipt["arguments"]:
            raise IRError("template specialization requires concrete arguments")

    source_payload = {k: receipt[k] for k in (
        "specialization_kind", "canonical_id", "specialization_usr", "qualified_name",
        "primary_template", "owner_specialization", "arguments", "location", "extent", "buffer")}
    expected_src_fp = digest(source_payload)
    if not _is_sha256(receipt["source_fingerprint"]) or receipt["source_fingerprint"] != expected_src_fp:
        raise IRError("template specialization receipt source fingerprint mismatch")
    body = {k: v for k, v in receipt.items() if k != "receipt_fingerprint"}
    expected_rcpt_fp = digest(body)
    if not _is_sha256(receipt["receipt_fingerprint"]) or receipt["receipt_fingerprint"] != expected_rcpt_fp:
        raise IRError("template specialization receipt seal mismatch")

    if expected_canonical_id is not None and receipt["canonical_id"] != expected_canonical_id:
        raise IRError("template specialization receipt canonical ID differs from expected target")
    if expected_template_usr is not None and receipt["primary_template"]["usr"] != expected_template_usr:
        raise IRError("template specialization receipt primary template USR mismatch")
    if expected_source_fingerprint is not None and receipt["source_fingerprint"] != expected_source_fingerprint:
        raise IRError("template specialization receipt source fingerprint differs from expected")
    if expected_arguments is not None and receipt["arguments"] != expected_arguments:
        raise IRError("template specialization receipt arguments differ from expected instantiation")
    return receipt


def capture_specialization_receipt(clang, tu, source, cursor):
    """Capture a canonical specialization receipt from a live Clang specialization cursor."""
    _bind_template_api(clang)
    kind = clang.kind(cursor)
    spec_usr = clang.string(clang.getCursorUSR(cursor))
    if not spec_usr:
        raise IRError("template specialization cursor lacks USR")
    location = source.location(clang.location(clang.getCursorLocation(cursor)))
    extent = source.extent(clang, cursor)
    buffer = _buffer_digest(clang, tu, source, location)

    if kind in {"StructDecl", "ClassDecl", "ClassTemplatePartialSpecialization"}:
        template = clang.getSpecializedCursorTemplate(cursor)
        if clang.kind(template) not in {"ClassTemplate", "ClassTemplatePartialSpecialization"}:
            raise IRError("record cursor is not a Clang class template specialization")
        identity = canonical_record_identity(clang, clang.getCursorType(cursor), source)
        arguments = extract_template_arguments(clang, cursor)
        if not arguments:
            raise IRError("class template specialization yielded no concrete arguments")
        return build_specialization_receipt(
            specialization_kind="class-template-specialization",
            canonical_id=identity["id"],
            specialization_usr=spec_usr,
            qualified_name=_qualified_name(clang, cursor),
            primary_template=_primary_template_info(clang, template, source),
            arguments=arguments,
            location=location,
            extent=extent,
            buffer=buffer,
        )

    if kind in {"FunctionDecl", "CXXMethod", "CXXConstructor", "CXXDestructor", "CXXConversion"}:
        canonical_id = canonical_identity(clang, cursor, source)[0]
        template = clang.getSpecializedCursorTemplate(cursor)
        template_kind = clang.kind(template)
        parent = clang.getCursorSemanticParent(cursor)
        parent_template = (clang.getSpecializedCursorTemplate(parent)
                           if clang.kind(parent) in {"StructDecl", "ClassDecl"} else None)
        is_member_of_class_template = (parent_template is not None
                                       and clang.kind(parent_template) in {"ClassTemplate", "ClassTemplatePartialSpecialization"})

        if is_member_of_class_template:
            owner_identity = canonical_record_identity(clang, clang.getCursorType(parent), source)
            owner_args = extract_template_arguments(clang, parent)
            if not owner_args:
                raise IRError("owner class template specialization yielded no concrete arguments")
            owner_spec = {
                "id": owner_identity["id"],
                "usr": owner_identity["usr"],
                "cpp": owner_identity["cpp"],
                "primary_template_usr": clang.string(clang.getCursorUSR(parent_template)),
                "arguments": owner_args,
                "location": source.location(clang.location(clang.getCursorLocation(parent))),
                "extent": source.extent(clang, parent),
            }
            method_args = extract_template_arguments(clang, cursor) if template_kind == "FunctionTemplate" else []
            if template_kind == "FunctionTemplate" and not method_args:
                raise IRError("member function template specialization yielded no concrete arguments")
            primary = _primary_template_info(clang, template if template_kind not in {"InvalidFile", "NoDeclFound", ""} else parent_template, source)
            return build_specialization_receipt(
                specialization_kind="class-template-member-specialization",
                canonical_id=canonical_id,
                specialization_usr=spec_usr,
                qualified_name=_qualified_name(clang, cursor),
                primary_template=primary,
                owner_specialization=owner_spec,
                arguments=method_args,
                location=location,
                extent=extent,
                buffer=buffer,
            )

        if template_kind == "FunctionTemplate":
            arguments = extract_template_arguments(clang, cursor)
            if not arguments:
                raise IRError("function template specialization yielded no concrete arguments")
            return build_specialization_receipt(
                specialization_kind="function-template-specialization",
                canonical_id=canonical_id,
                specialization_usr=spec_usr,
                qualified_name=_qualified_name(clang, cursor),
                primary_template=_primary_template_info(clang, template, source),
                arguments=arguments,
                location=location,
                extent=extent,
                buffer=buffer,
            )
    raise IRError(f"cursor kind {kind!r} is not a concrete template specialization")


def capture_template_specializations(clang, tu, source):
    """Walk a live Clang TU and capture canonical receipts for concrete template instantiations.

    Discovers both instantiated class templates (via StructDecl/ClassDecl and
    instantiated record types referenced by variables/calls/parameters) and
    instantiated function templates / class-template members.
    """
    _bind_template_api(clang)
    receipts = {}

    seen_types = set()

    def record_type(type_):
        canonical = clang.getCanonicalType(type_)
        if canonical.kind in {101, 103, 104}:
            record_type(clang.getPointeeType(canonical))
            return
        if canonical.kind != 105:
            return
        decl = clang.getTypeDeclaration(canonical)
        defn = clang.getCursorDefinition(decl)
        if clang.kind(defn) not in {"InvalidFile", "NoDeclFound"}:
            decl = defn
        if clang.kind(decl) not in {"StructDecl", "ClassDecl"}:
            return
        decl_usr = clang.string(clang.getCursorUSR(decl))
        if decl_usr in seen_types:
            return
        seen_types.add(decl_usr)
        tmpl = clang.getSpecializedCursorTemplate(decl)
        if clang.kind(tmpl) in {"ClassTemplate", "ClassTemplatePartialSpecialization"}:
            loc = source.location(clang.location(clang.getCursorLocation(decl)))
            if not source.exclusion(loc["file"]):
                rcpt = capture_specialization_receipt(clang, tu, source, decl)
                receipts.setdefault(rcpt["specialization_usr"], rcpt)
            # Also visit concrete instantiated member methods/ctors/dtors of this class specialization.
            for child in clang.children(decl):
                ckind = clang.kind(child)
                if ckind in {"CXXMethod", "CXXConstructor", "CXXDestructor", "CXXConversion"}:
                    cdefn = clang.getCursorDefinition(child)
                    target = cdefn if clang.kind(cdefn) not in {"InvalidFile", "NoDeclFound"} else child
                    if clang.isCursorDefinition(target):
                        cloc = source.location(clang.location(clang.getCursorLocation(target)))
                        if not source.exclusion(cloc["file"]):
                            rcpt = capture_specialization_receipt(clang, tu, source, target)
                            receipts.setdefault(rcpt["specialization_usr"], rcpt)
        # Recurse into instantiated fields (catches nested specializations such as future_state<T> inside future<T>).
        from .traits import fields as instantiated_fields
        for field in instantiated_fields(clang, canonical):
            record_type(clang.getCursorType(field))

    def visit(cursor):
        kind = clang.kind(cursor)
        loc = source.location(clang.location(clang.getCursorLocation(cursor)))
        in_scope = bool(loc["file"]) and not source.exclusion(loc["file"])
        if kind in {"VarDecl", "ParmDecl", "FieldDecl", "CallExpr", "MemberRefExpr", "DeclRefExpr"}:
            record_type(clang.getCursorType(cursor))
        if kind == "CallExpr":
            ref = clang.getCursorReferenced(cursor)
            rkind = clang.kind(ref)
            if rkind in {"FunctionDecl", "CXXMethod", "CXXConstructor", "CXXDestructor", "CXXConversion"}:
                defn = clang.getCursorDefinition(ref)
                target = defn if clang.kind(defn) not in {"InvalidFile", "NoDeclFound"} else ref
                rloc = source.location(clang.location(clang.getCursorLocation(target)))
                if rloc["file"] and not source.exclusion(rloc["file"]):
                    tmpl = clang.getSpecializedCursorTemplate(target)
                    parent = clang.getCursorSemanticParent(target)
                    ptmpl = (clang.getSpecializedCursorTemplate(parent)
                             if clang.kind(parent) in {"StructDecl", "ClassDecl"} else None)
                    if (clang.kind(tmpl) == "FunctionTemplate"
                            or (ptmpl is not None and clang.kind(ptmpl) in {"ClassTemplate", "ClassTemplatePartialSpecialization"})):
                        if clang.kind(tmpl) == "FunctionTemplate" and clang.Cursor_getNumTemplateArguments(target) < 0:
                            # libclang does not expose template arguments on CXXMethod member-template specializations;
                            # skip during TU scan rather than manufacturing empty args (capture_specialization_receipt fails closed).
                            pass
                        else:
                            rcpt = capture_specialization_receipt(clang, tu, source, target)
                            receipts.setdefault(rcpt["specialization_usr"], rcpt)
        if in_scope and kind in {"StructDecl", "ClassDecl"}:
            tmpl = clang.getSpecializedCursorTemplate(cursor)
            if clang.kind(tmpl) in {"ClassTemplate", "ClassTemplatePartialSpecialization"}:
                rcpt = capture_specialization_receipt(clang, tu, source, cursor)
                receipts.setdefault(rcpt["specialization_usr"], rcpt)
        if in_scope and kind in {"FunctionDecl", "CXXMethod", "CXXConstructor", "CXXDestructor", "CXXConversion"}:
            tmpl = clang.getSpecializedCursorTemplate(cursor)
            if clang.kind(tmpl) == "FunctionTemplate" and clang.isCursorDefinition(cursor):
                rcpt = capture_specialization_receipt(clang, tu, source, cursor)
                receipts.setdefault(rcpt["specialization_usr"], rcpt)
        for child in clang.children(cursor):
            visit(child)

    visit(clang.getTranslationUnitCursor(tu.handle))
    return sorted(receipts.values(), key=lambda r: (r["qualified_name"], r["specialization_usr"]))


def validate_node(node, *, function=None, **_):
    """Validate a template-specialization-boundary IR node."""
    receipt = node.get("receipt")
    validate_specialization_receipt(receipt)
    if function is not None:
        if receipt["canonical_id"] != function["id"]:
            raise IRError("template specialization boundary canonical ID differs from owning function")
        if receipt["specialization_usr"] != function.get("selected_definition", {}).get("selected_usr", function["usr"]):
            raise IRError("template specialization boundary USR differs from owning function")
    return receipt
