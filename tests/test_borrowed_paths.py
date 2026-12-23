"""Structural checks only. The fixture is not native source evidence."""
from copy import deepcopy
import hashlib
import unittest

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime.borrowed_paths import (observe_borrowed_calls, observe_borrowed_chain,
                                                  observe_borrowed_member, observe_borrowed_path)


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


class BorrowedChain(unittest.TestCase):
    def setUp(self):
        fixture = BorrowedMembers()
        fixture.setUp()
        self.records = fixture.records
        child, nested = record("Child")
        self.records[child] = nested
        first = self.records[fixture.options["receiver"]]["fields"][0]
        first.update(record=child, canonical_signature="Child")
        terminal = deepcopy(first)
        terminal.update(usr="nested", parent_usr="usr:Child", record=None,
                        canonical_signature="bool", observation_id="nested")
        nested["fields"].append(terminal)
        self.options = fixture.options.copy()
        del self.options["occurrence_id"]
        self.options.update(reviewed_digest=digest(self.records), path=[("field", "field"), ("field", "nested")],
                            container=fixture.container, callable_record=fixture.call)
        outer, middle, inner = ["capi-body/1/1.0" + ".0" * i for i in range(3)]
        self.options["field_occurrences"] = [inner, outer]
        nodes = fixture.nodes
        nodes[1].update(native_child_count=1, child_occurrences=[outer])
        nodes[2].update(native_child_count=1, child_occurrences=[middle],
                        referenced={k: v for k, v in terminal.items() if k not in
                                    {"record", "declared_CV_mutable", "initializer_nodes"}})
        nodes[3].update(kind="UnexposedExpr", occurrence_id=middle, parent_occurrence=outer,
                        occurrence_path=[1, 0, 0], child_occurrences=[inner], native_child_count=1)
        nodes[3]["referenced"]["canonical_signature"] = "Child"
        nodes.append(deepcopy(nodes[3]))
        nodes[4].update(kind="MemberRefExpr", occurrence_id=inner, parent_occurrence=middle,
                        occurrence_path=[1, 0, 0, 0], child_occurrences=[], native_child_count=0)
        for item in nodes[3:]:
            item["source_slice"].update(end_offset=4, text="decl", bytes_sha256=hashlib.sha256(b"decl").hexdigest())
            item["extent"]["end"]["offset"] = 4
        self.nodes = nodes

    def observe(self):
        pin = digest([self.options["container"], self.options["callable_record"]])
        return observe_borrowed_chain(self.records, {"file": b"declaration"}, reviewed_body_digest=pin, **self.options)

    def test_exact_chain(self):
        result = self.observe()
        self.assertEqual([item["referenced"]["usr"] for item in result["field_occurrences"]], ["field", "nested"])
        self.assertEqual(len(result["intermediate_expressions"]), 1)
        self.assertFalse(result["source_acceptance"])
        self.assertEqual(result["outcome"], "unproved")

    def test_refuses_unrelated_parent_and_mismatched_wrapper(self):
        for index in (2, 3, 4):
            item = self.nodes[index]["referenced"]
            old = item["usr"]
            item["usr"] = "other"
            with self.subTest(index=index), self.assertRaises(IRError):
                self.observe()
            item["usr"] = old

    def test_refuses_omitted_or_wrong_field(self):
        inner, outer = self.options["field_occurrences"]
        for values in ([], [inner], [outer, inner], [inner, inner], [inner, outer, outer]):
            self.options["field_occurrences"] = values
            with self.subTest(values=values), self.assertRaises(IRError):
                self.observe()

    def test_refuses_unrelated_expression_and_equal_span(self):
        self.nodes[3]["kind"] = "CallExpr"
        with self.assertRaises(IRError):
            self.observe()
        self.nodes[3]["kind"] = "UnexposedExpr"
        for key in ("source_slice", "extent"):
            self.nodes[2][key] = deepcopy(self.nodes[4][key])
        with self.assertRaises(IRError):
            self.observe()


class BorrowedCalls(unittest.TestCase):
    def setUp(self):
        fixture = BorrowedMembers()
        fixture.setUp()
        self.records = fixture.records
        owner = fixture.options["receiver"]
        callee = fixture.container["owner"]
        for method in (callee, fixture.call["definition"], fixture.call["declaration"],
                       self.records[owner]["methods"][0]):
            method["declared_method_const"] = True

        receiver, parent = record("Parent")
        self.records[receiver] = parent
        caller = node("CXXMethod", parent_usr="usr:Parent", canonical_inventory_id="clang:parent",
                      declared_method_static=False, declared_method_const=True,
                      is_definition=True, usr="usr:parent", observation_id="parent")
        parent["methods"].append(dict(caller, virtual=False))
        field = node("FieldDecl", usr="child", parent_usr="usr:Parent", observation_id="child",
                     canonical_signature="Owner")
        parent["fields"].append(dict(field, initializer_nodes=[], record=owner,
                                     declared_CV_mutable={"const": False, "volatile": False, "mutable": False}))
        self.container = dict(id="capi-body/2", owner=caller, native_root_children=1,
                              metadata_hash_is_occurrence_identity=False)
        self.nodes = []
        for i, kind in enumerate(["CompoundStmt", "CallExpr", "MemberRefExpr", "UnexposedExpr", "MemberRefExpr"]):
            key = "capi-body/2/0" + ".0" * i
            self.nodes.append(node(kind, occurrence_id=key, occurrence_path=[0] * (i + 1),
                                   parent_occurrence=key[:-2] if i else None,
                                   native_child_count=int(i < 4), child_occurrences=[key + ".0"] if i < 4 else []))
        for n in self.nodes[1:3]:
            n.update(referenced=deepcopy(callee), referenced_observation="method")
        self.nodes[3].update(referenced=deepcopy(field), canonical_signature="const Owner")
        self.nodes[4].update(referenced=deepcopy(field), canonical_signature="Owner")
        body = dict(status="observed-native-definition", declaration=caller, definition=caller, nodes=self.nodes)
        self.bodies = [(self.container, body), (fixture.container, fixture.call)]
        self.args = dict(receiver=receiver, path=[("field", "child"), ("field", "field")],
                         bodies=self.bodies, call_occurrences=["capi-body/2/0.0"],
                         field_occurrences=[fixture.options["occurrence_id"]])

    def observe(self, pins=None):
        return observe_borrowed_calls(self.records, {"file": b"declaration"}, **self.args,
                                      reviewed_digest=digest(self.records),
                                      reviewed_body_digests=pins or list(map(digest, self.bodies)))

    def test_field_receiver(self):
        result = self.observe()
        self.assertEqual(result["calls"][0]["receiver"]["referenced"]["usr"], "child")
        self.assertEqual(result["terminal"]["field_occurrences"][0]["referenced"]["usr"], "field")
        self.assertFalse(result["source_acceptance"])
        self.assertEqual(result["outcome"], "unproved")

    def test_base_receiver(self):
        parent = self.records[self.args["receiver"]]
        base = parent["fields"][0]["record"]
        parent["bases"].append(node("C++ base class specifier", record=base, numeric_kind=44, access=3,
                                    virtual=False, canonical_signature="Owner"))
        self.args["path"][0] = ("base", base)
        for n in self.nodes[3:]:
            del n["referenced"]
        self.nodes[3]["canonical_signature"] = "const Owner *"
        self.nodes[4].update(kind="CXXThisExpr", canonical_signature="const Parent *")
        self.assertEqual(self.observe()["language_entry"], "unresolved")
        self.nodes[4]["canonical_signature"] = "const Other *"
        with self.assertRaises(IRError):
            self.observe()

    def test_mutated_links_even_with_new_pins(self):
        for i, key in [(1, "referenced_observation"), (2, "referenced_observation"),
                       (3, "canonical_signature"), (4, "canonical_signature")]:
            old = self.nodes[i][key]
            self.nodes[i][key] = "changed"
            with self.subTest(i=i), self.assertRaises(IRError):
                self.observe()
            self.nodes[i][key] = old

    def test_wrong_selection_and_body_pin(self):
        with self.assertRaises(IRError):
            self.observe(["old", digest(self.bodies[1])])
        self.args["call_occurrences"] = ["capi-body/2/0.0.0"]
        with self.assertRaises(IRError):
            self.observe()


class BorrowedGetter(unittest.TestCase):
    def setUp(self):
        fixture = BorrowedMembers()
        fixture.setUp()
        self.records = fixture.records
        self.receiver = fixture.options["receiver"]
        self.body = fixture.container, fixture.call
        owner = self.records[self.receiver]
        owner["size_bytes"] = 16
        for method in (owner["methods"][0], fixture.container["owner"], fixture.call["definition"],
                       fixture.call["declaration"]):
            method.update(declared_method_const=True, canonical_signature="unsigned long () const noexcept")
        field = owner["fields"][0]
        field.update(offset_bits=64, size_bytes=8, bit_field=False, canonical_signature="unsigned long")
        self.nodes = fixture.nodes
        _, block, ret, expr = self.nodes
        block.update(native_child_count=1, child_occurrences=[ret["occurrence_id"]])
        ret.update(kind="ReturnStmt", native_child_count=1, child_occurrences=[ret["occurrence_id"] + ".0"])
        del ret["referenced"]
        expr.update(occurrence_id=ret["occurrence_id"] + ".0", parent_occurrence=ret["occurrence_id"],
                    occurrence_path=[1, 0, 0], canonical_signature="const unsigned long")
        expr["referenced"].update(offset_bits=64, size_bytes=8, bit_field=False, canonical_signature="unsigned long")

    def observe(self):
        from cpp_contracts.lifetime.borrowed_paths import observe_borrowed_getter
        return observe_borrowed_getter(
            self.records, {"file": b"declaration"}, receiver=self.receiver, path=[("field", "field")],
            bodies=[self.body], reviewed_digest=digest(self.records), reviewed_body_digests=[digest(self.body)],
            call_occurrences=[], field_occurrences=[self.nodes[-1]["occurrence_id"]], scalar="unsigned long")

    def test_returned_scalar(self):
        result = self.observe()
        self.assertEqual((result["offset_bytes"], result["size_bytes"]), (8, 8))
        self.assertFalse(result["source_acceptance"])

    def test_rejects_redirected_getter_even_if_repinned(self):
        for item, key, value in [(self.nodes[2], "kind", "UnaryOperator"),
                                 (self.nodes[3]["referenced"], "usr", "decoy"),
                                 (self.nodes[3], "canonical_signature", "bool"),
                                 (self.records[self.receiver], "size_bytes", 15)]:
            old = item[key]
            item[key] = value
            with self.subTest(key=key), self.assertRaises(IRError):
                self.observe()
            item[key] = old
