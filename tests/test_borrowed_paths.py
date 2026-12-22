"""Structural checks only. The fixture is not native source evidence."""
from copy import deepcopy
import hashlib
import unittest

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime.borrowed_paths import observe_borrowed_member, observe_borrowed_path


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


class BorrowedMembers(unittest.TestCase):
    def setUp(self):
        receiver, owner = record("Owner")
        method = node("CXXMethod", parent_usr="usr:Owner", canonical_inventory_id="clang:read",
                      declared_method_static=False, usr="usr:read", is_definition=True, observation_id="method")
        owner["methods"].append(dict(method, virtual=False))
        field = node("FieldDecl", usr="field", parent_usr="usr:Owner", observation_id="field")
        owner["fields"].append(dict(field, record=None, initializer_nodes=[],
                                    declared_CV_mutable={"const": False, "volatile": False, "mutable": False}))
        self.records = {receiver: owner}
        self.container = dict(id="capi-body/1", owner=deepcopy(method), native_root_children=2,
                              metadata_hash_is_occurrence_identity=False)
        root = "capi-body/1/1"
        self.nodes = [
            node("TypeRef", occurrence_path=[0], occurrence_id="capi-body/1/0", parent_occurrence=None,
                 native_child_count=0, child_occurrences=[]),
            node("CompoundStmt", occurrence_path=[1], occurrence_id=root, parent_occurrence=None,
                 native_child_count=2, child_occurrences=[root + ".0", root + ".1"]),
            *[node("MemberRefExpr", occurrence_path=[1, i], occurrence_id=f"{root}.{i}", parent_occurrence=root,
                   native_child_count=0, child_occurrences=[], observation_id="same", referenced=deepcopy(field))
              for i in range(2)]]
        self.call = dict(status="observed-native-definition", definition=deepcopy(method),
                         declaration=deepcopy(method), nodes=self.nodes)
        self.options = dict(receiver=receiver, method_id="clang:read", path=[("field", "field")],
                            reviewed_digest=digest(self.records), occurrence_id=root + ".1")

    def observe(self, pin=None):
        return observe_borrowed_member(self.records, {"file": b"declaration"}, **self.options,
                                       container=self.container, callable_record=self.call,
                                       reviewed_body_digest=pin or digest([self.container, self.call]))

    def test_repeated_metadata_selects_exact_occurrence(self):
        actual = self.observe()
        self.assertEqual(actual["member_occurrence"]["occurrence_path"], [1, 1])
        self.assertFalse(actual["source_acceptance"])
        self.assertEqual(actual["outcome"], "unproved")
        self.nodes[-1]["referenced"]["usr"] = "changed"
        self.assertEqual(actual["member_occurrence"]["referenced"]["usr"], "field")

    def test_rejects_changed_body_and_invalid_links_even_when_repinned(self):
        for row, key, value in [(self.container, "native_root_children", 3),
                                (self.container["owner"], "usr", "another"),
                                (self.call["definition"], "is_definition", 1),
                                (self.call, "status", "unavailable"),
                                (self.nodes[1], "child_occurrences", []),
                                (self.nodes[-1], "occurrence_path", [1, True]),
                                (self.nodes[-1], "parent_occurrence", None),
                                (self.nodes[-1], "native_child_count", 1),
                                (self.nodes[-1]["referenced"], "usr", "other"),
                                (self.nodes[-1]["source_slice"], "text", "invented")]:
            pin = digest([self.container, self.call])
            old = row[key]
            row[key] = value
            with self.subTest(key=key):
                with self.assertRaises(IRError):
                    self.observe(pin)
                with self.assertRaises(IRError):
                    self.observe()
            row[key] = old

    def test_rejects_non_body_or_missing_selection(self):
        for selection in ("capi-body/1/0", "capi-body/1/1", "capi-body/1/1.2", "same"):
            self.options["occurrence_id"] = selection
            with self.assertRaises(IRError):
                self.observe()

    def test_rejects_reordered_or_incomplete_forest(self):
        self.nodes[-2:] = reversed(self.nodes[-2:])
        with self.assertRaises(IRError):
            self.observe()
        self.nodes[-2:] = reversed(self.nodes[-2:])
        self.nodes.pop()
        with self.assertRaises(IRError):
            self.observe()

    def test_member_with_receiver_expression_is_out_of_scope(self):
        member = self.nodes[-1]
        member["native_child_count"] = 1
        child_id = member["occurrence_id"] + ".0"
        member["child_occurrences"] = [child_id]
        self.nodes.append(node("DeclRefExpr", occurrence_path=[1, 1, 0], occurrence_id=child_id,
                               parent_occurrence=member["occurrence_id"], native_child_count=0,
                               child_occurrences=[]))
        with self.assertRaises(IRError):
            self.observe()
