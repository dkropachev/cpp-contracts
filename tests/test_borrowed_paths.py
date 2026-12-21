"""Structural checks only. The fixture is not native source evidence."""
from copy import deepcopy
import hashlib
import unittest

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime.borrowed_paths import observe_borrowed_path


def node(kind, **values):
    content = b"declaration"
    checksum = hashlib.sha256(content).hexdigest()
    return dict(kind=kind, body_origin="native-ordinary-or-unclassified",
                extent={"begin": {"file": "file", "offset": 0}, "end": {"file": "file", "offset": len(content)}},
                source_slice=dict(status="captured", buffer="file", text=content.decode(),
                                  begin_offset=0, end_offset=len(content),
                                  buffer_sha256=checksum, bytes_sha256=checksum), **values)


def record(name):
    usr = "usr:" + name
    key = hashlib.sha256((usr + "|" + name).encode()).hexdigest()
    return key, dict(identity=dict(usr=usr, cpp=name, id=key), status="observed-declaration",
                     declaration=node("ClassDecl", is_definition=True, usr=usr),
                     methods=[], fields=[], bases=[])


class BorrowedPaths(unittest.TestCase):
    def setUp(self):
        receiver, derived = record("Owner")
        base, parent = record("Base")
        self.method = node("CXXMethod", parent_usr="usr:Owner", canonical_inventory_id="clang:read",
                           declared_method_static=False, virtual=False)
        derived["methods"].append(self.method)
        self.edge = node("C++ base class specifier", record=base, numeric_kind=44, access=1,
                         virtual=False, canonical_signature="Base")
        derived["bases"].append(self.edge)
        self.field = node("FieldDecl", usr="field", parent_usr="usr:Base", record=None,
                          declared_CV_mutable={"const": True, "volatile": False, "mutable": False})
        parent["fields"].append(self.field)
        self.records = {receiver: derived, base: parent}
        self.options = dict(receiver=receiver, method_id="clang:read", path=[("base", base), ("field", "field")])
        self.buffers = {"file": b"declaration"}

    def observe(self):
        return observe_borrowed_path(self.records, self.buffers, reviewed_digest=digest(self.records), **self.options)

    def test_declared_path_only(self):
        result = self.observe()
        self.assertEqual([e["kind"] for e in result["edges"]], ["base", "field"])
        self.assertEqual(result["language_entry"], "unresolved")
        self.assertFalse(result["source_acceptance"])
        self.field["usr"] = "edited"
        self.assertEqual(result["edges"][-1]["edge"]["usr"], "field")

    def test_rebound_and_unsupported(self):
        for obj, key, value in [(self.method, "virtual", True), (self.method, "kind", "CXXDestructor"),
                                (self.method, "body_origin", "template-pattern"),
                                (self.edge, "virtual", True), (self.edge, "numeric_kind", 43),
                                (self.edge, "canonical_signature", "Different"),
                                (self.field, "parent_usr", "usr:Owner"),
                                (self.field["declared_CV_mutable"], "const", None),
                                (self.field["source_slice"], "text", "invented")]:
            old = obj[key]
            obj[key] = value
            with self.subTest(key=key), self.assertRaises(IRError):
                self.observe()
            obj[key] = old

    def test_ambiguous_or_union(self):
        owner, parent = self.records.values()
        owner["bases"].append(deepcopy(self.edge))
        with self.assertRaises(IRError):
            self.observe()
        owner["bases"].pop()
        parent["declaration"]["kind"] = "UnionDecl"
        with self.assertRaises(IRError):
            self.observe()

    def test_buffer_or_record_change(self):
        pin = digest(self.records)
        self.buffers["file"] += b"changed outside"
        with self.assertRaises(IRError):
            self.observe()
        self.buffers["file"] = b"declaration"
        self.field["declared_CV_mutable"]["const"] = False
        with self.assertRaises(IRError):
            observe_borrowed_path(self.records, self.buffers, reviewed_digest=pin, **self.options)
