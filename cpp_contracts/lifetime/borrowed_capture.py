"""Capture selected inline definitions and their field paths in a live Clang TU.

This is deliberately a projection. Records contain only the referenced fields,
selected methods and requested bases. It is not an inventory or an entry proof.
"""

import ctypes as C
from hashlib import sha256
from pathlib import Path

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.clang import Cursor, Type
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError


_Visitor = C.CFUNCTYPE(C.c_uint, Cursor, C.c_void_p)


class BorrowedCapture:
    def __init__(self, clang, tu, context):
        self.c, self.tu, self.context = clang, tu, context
        self.records, self.bodies, self.buffers = {}, {}, {}
        self._hashes = {}
        clang._bind("visitCXXBaseClasses", C.c_uint, Type, _Visitor, C.c_void_p)
        clang._bind("getOffsetOfBase", C.c_longlong, Cursor, Cursor)
        clang._bind("Cursor_getOffsetOfField", C.c_longlong, Cursor)
        clang._bind("Type_getSizeOf", C.c_longlong, Type)
        clang._bind("Type_getAlignOf", C.c_longlong, Type)
        for name in ("isVirtualBase", "CXXMethod_isVirtual", "CXXField_isMutable",
                     "Cursor_isBitField", "getCursorUnaryOperatorKind"):
            clang._bind(name, C.c_uint, Cursor)
        for name in ("isConstQualifiedType", "isVolatileQualifiedType"):
            clang._bind(name, C.c_uint, Type)

    def usr(self, node):
        return self.c.string(self.c.getCursorUSR(node))

    def signature(self, node):
        c = self.c
        return c.string(c.getTypeSpelling(c.getCanonicalType(c.getCursorType(node))))

    def _source(self, node):
        c = self.c
        extent = c.getCursorExtent(node)
        start, end = [c.location(f(extent)) for f in (c.getRangeStart, c.getRangeEnd)]
        path, i, j = start["file"], start["offset"], end["offset"]
        if not path or path != end["file"] or not i < j:
            raise IRError("missing contiguous borrowed source")
        if path not in self.buffers:
            data = c.file_contents(self.tu.handle, path)
            if data != Path(path).read_bytes():
                raise IRError("parsed borrowed buffer differs from file")
            self.buffers[path] = data
            self._hashes[path] = sha256(data).hexdigest()
        part = self.buffers[path][i:j]
        return dict(kind=c.kind(node), canonical_signature=self.signature(node),
                    extent=dict(begin=start, end=end),
                    source_slice=dict(status="captured", buffer=path, text=part.decode(),
                                      begin_offset=i, end_offset=j, buffer_sha256=self._hashes[path],
                                      bytes_sha256=sha256(part).hexdigest()))

    def _declaration(self, node):
        c = self.c
        row = dict(self._source(node), usr=self.usr(node),
                   parent_usr=self.usr(c.getCursorSemanticParent(node)),
                   is_definition=bool(c.isCursorDefinition(node)), body_origin="native-cursor")
        if row["kind"] in {"CXXMethod", "CXXConversion"}:
            row.update(canonical_inventory_id=canonical_identity(c, node, self.context)[0],
                       declared_method_static=bool(c.CXXMethod_isStatic(node)),
                       declared_method_const=bool(c.CXXMethod_isConst(node)))
        elif row["kind"] == "FieldDecl":
            row.update(offset_bits=c.Cursor_getOffsetOfField(node),
                       size_bytes=c.Type_getSizeOf(c.getCursorType(node)),
                       bit_field=bool(c.Cursor_isBitField(node)))
        return dict(row, observation_id=digest(row))

    def record(self, node):
        c = self.c
        usr, cpp = self.usr(node), self.signature(node)
        if not usr or c.kind(node) not in {"ClassDecl", "StructDecl"} or not c.isCursorDefinition(node):
            raise IRError("expected a complete borrowed record specialization")
        key = sha256((usr + "|" + cpp).encode()).hexdigest()
        if key not in self.records:
            self.records[key] = dict(identity=dict(usr=usr, cpp=cpp, id=key),
                                     declaration=self._declaration(node), status="observed-declaration",
                                     size_bytes=c.Type_getSizeOf(c.getCursorType(node)),
                                     align_bytes=c.Type_getAlignOf(c.getCursorType(node)),
                                     methods=[], fields=[], bases=[])
        return key

    def base(self, parent, signature):
        """Select exactly one direct nonvirtual base, including instantiated bases."""
        c = self.c
        bases = []
        c.visitCXXBaseClasses(c.getCursorType(parent), _Visitor(lambda b, _: bases.append(b) or 1), None)
        matches = [b for b in bases if self.signature(b) == signature]
        if len(matches) != 1 or c.isVirtualBase(matches[0]):
            raise IRError("missing, ambiguous or virtual borrowed base")
        base = matches[0]
        decl = c.getTypeDeclaration(c.getCanonicalType(c.getCursorType(base)))
        row = dict(self._source(base), numeric_kind=base.kind, access=c.getCXXAccessSpecifier(base),
                   virtual=False, record=self.record(decl), offset_bits=c.getOffsetOfBase(parent, base))
        edges = self.records[self.record(parent)]["bases"]
        if row not in edges:
            edges.append(row)
        return decl

    def _field(self, node, declaration):
        c = self.c
        ty = c.getCanonicalType(c.getCursorType(node))
        target = c.getTypeDeclaration(ty)
        record = self.record(target) if c.kind(target) in {"ClassDecl", "StructDecl"} else None
        qualifiers = {"const": bool(c.isConstQualifiedType(ty)), "volatile": bool(c.isVolatileQualifiedType(ty)),
                      "mutable": bool(c.CXXField_isMutable(node))}
        parent = self.record(c.getCursorSemanticParent(node))
        row = dict(declaration, declared_CV_mutable=qualifiers, record=record)
        if row not in self.records[parent]["fields"]:
            self.records[parent]["fields"].append(row)

    def method(self, node):
        c = self.c
        owner = self._declaration(node)
        if owner["kind"] not in {"CXXMethod", "CXXConversion"} or not owner["is_definition"]:
            raise IRError("missing borrowed definition")
        parent = self.record(c.getCursorSemanticParent(node))
        method_id = owner["canonical_inventory_id"]
        if method_id in self.bodies:
            raise IRError("duplicate borrowed method")
        self.records[parent]["methods"].append(dict(owner, virtual=bool(c.CXXMethod_isVirtual(node))))
        roots = c.children(node)
        name = "capi-body/" + str(len(self.bodies))
        container = dict(id=name, owner=owner, native_root_children=len(roots),
                         metadata_hash_is_occurrence_identity=False)
        nodes = []

        def visit(item, path, previous):
            children = c.children(item)
            key = name + "/" + ".".join(map(str, path))
            row = dict(self._source(item), occurrence_path=path, occurrence_id=key,
                       parent_occurrence=previous, native_child_count=len(children),
                       child_occurrences=[f"{key}.{i}" for i in range(len(children))])
            ref = c.getCursorReferenced(item)
            if c.kind(ref) in {"FieldDecl", "CXXMethod", "CXXConversion", "VarDecl"}:
                decl = self._declaration(ref)
                row.update(referenced=decl, referenced_observation=decl["observation_id"])
                if c.kind(ref) == "FieldDecl":
                    self._field(ref, decl)
            if row["kind"] == "UnaryOperator":
                row["operator_kind"] = c.getCursorUnaryOperatorKind(item)
            nodes.append(row)
            for index, child in enumerate(children):
                visit(child, path + [index], key)

        for index, root in enumerate(roots):
            visit(root, [index], None)
        self.bodies[method_id] = (container, dict(status="observed-native-definition",
                                                 declaration=owner, definition=owner, nodes=nodes))
        return parent
