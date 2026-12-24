"""Real Clang extraction of an isolated read on a polymorphic complete object."""

import copy
import json
import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime import extract_lifetime
from cpp_contracts.lifetime.admissibility import SIDECAR, analyze, require_source_entry
from cpp_contracts.lifetime.algebra import Reify, Unsupported
from cpp_contracts.lifetime.projected_getter import validate_use
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.schema import validate_type

ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))

SOURCE = """
struct Other { unsigned data; ~Other() {} };
struct Owner {
    unsigned long count;
    Other optional;
    mutable unsigned long cache;
    virtual ~Owner() {}
    unsigned long read() const noexcept { return count; }
    virtual unsigned long dispatch() const noexcept { return count; }
    unsigned long indirect() const noexcept { return dispatch(); }
    unsigned long nested() const noexcept { return optional.data; }
    unsigned long update() noexcept { return ++count; }
    unsigned long cast() const noexcept { return static_cast<unsigned>(count); }
    unsigned long cached() const noexcept { return cache; }
    unsigned long effects() const noexcept { ++cache; return count; }
    unsigned long another(const Owner& other) const noexcept { return other.count; }
    unsigned long throwing() const { return count; }
};
struct Derived : Owner {
    unsigned long direct;
    ~Derived() override {}
    unsigned long derived() const noexcept { return direct; }
};
unsigned long own() { Owner o{}; return o.read(); }
"""


class ProjectedGetterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        root = Path(temp.name)
        (root / "src").mkdir()
        (root / "src/unit.cc").write_text(SOURCE)
        database = root / "compile_commands.json"
        database.write_text(json.dumps([dict(directory=str(root), file="src/unit.cc",
                                             arguments=["clang++", "-c", "src/unit.cc"])]))
        cls.report = extract_lifetime(root, database, ENVIRONMENT / "profiles.json",
                                      ENVIRONMENT / "toolchain.lock.json", include_prefixes=["src"],
                                      selected_profiles=["c++23-dev"])
        cls.profile = next(p for p in cls.report["profiles"] if p["id"] == "c++23-dev")
        cls.functions = {f["qualified_name"]: f for f in cls.profile["functions"]}
        cls.read = cls.functions["Owner::read"]

    def test_only_the_direct_field_is_imported(self):
        self.assertEqual(self.read["closure_status"], "extracted", self.read["unsupported"])
        model = Reify(self.report, self.profile["id"], self.read["id"])
        target = Emit(self.report, self.profile["id"], self.read["id"], {})
        self.assertEqual(model.inputs, target.inputs)
        self.assertIn("pub fn verified", target.render())
        self.assertEqual(len(model.entry_layout["fields"]), 1)
        receiver = self.read["parameters"][0]["type"]["referent"]
        self.assertEqual(receiver["fields"][0]["name"], "count")
        self.assertEqual(len(receiver["borrowed_getter"]["layout"]["fields"]), 3)
        entry = analyze(self.read, model.entry_layout, model.inputs)
        self.assertFalse(entry["source_acceptance"])
        self.assertIn("complete-object-field-projection", [x["kind"] for x in entry["unresolved_obligations"]])

    def test_borrowed_entry_refuses_source_acceptance(self):
        model = Reify(self.report, self.profile["id"], self.read["id"])
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaisesRegex(Unsupported, "borrowed source entry"):
                require_source_entry(model, {"target_id": self.read["id"], "predicates": {}}, directory)
            receipt = json.loads((Path(directory) / SIDECAR).read_text())
        self.assertFalse(receipt["source_acceptance"])
        self.assertEqual(receipt["language_entry_status"], "unresolved")

    def test_unsupported_uses_stay_out(self):
        for name in ("dispatch", "indirect", "nested", "update", "cast", "cached", "effects", "another",
                     "throwing", "~Owner", "Derived::derived", "own"):
            with self.subTest(name=name):
                key = name if name in ("Derived::derived", "own") else "Owner::" + name
                self.assertEqual(self.functions[key]["extraction_status"], "unsupported")

    def test_projection_cannot_be_rebound_or_embedded(self):
        record = copy.deepcopy(self.read["parameters"][0]["type"]["referent"])
        with self.assertRaises(IRError):
            validate_use(dict(self.read, id="other"), record)
        with self.assertRaises(IRError):
            validate_type(record, ("owner",))
        record["borrowed_getter"]["layout"]["size_bytes"] += 1
        with self.assertRaises(IRError):
            validate_type(record)
