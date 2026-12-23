"""Clang-derived unsigned updates, checked against the emitted target interpreter."""

import json
from pathlib import Path
import shutil
import tempfile
import unittest

from cpp_contracts.ir.schema import IRError, walk_nodes
from cpp_contracts.reports import overview
from cpp_contracts.lifetime import execute as execute_source, extract_lifetime
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.boundary import extract
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.target import execute, parse_program


class BorrowedUpdates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name) / "source"
        shutil.copytree(Path(__file__).parent / "fixtures/lifetime-borrowed", root)
        database = root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(root), "file": "src/cases.cc",
                                         "arguments": ["clang++", "-c", "src/cases.cc"]}]))
        environment = Path(__file__).resolve().parents[1] / "environment"
        cls.report = extract_lifetime(root, database, environment / "profiles.json",
                                      environment / "toolchain.lock.json", include_prefixes=["src"],
                                      selected_profiles=["c++23-dev"])
        cls.functions = {row["qualified_name"]: row for row in cls.report["profiles"][0]["functions"]}

    def check_update(self, name, field, width, delta):
        function = self.functions[name]
        self.assertEqual(function["closure_status"], "extracted", function["unsupported"])
        self.assertEqual(extract(function)["external_caller"], "unresolved")
        assignment, = (n for n in walk_nodes(function["body"]) if n["op"] == "assign")
        self.assertEqual(assignment["domain"]["overflow"], "modulo-2^bits")
        self.assertEqual(assignment["value"]["operator"], "+" if delta == 1 else "-")
        self.assertEqual(assignment["value"]["left"]["place"]["name"], field)
        self.assertEqual(assignment["place"]["name"], field)
        args = self.report, "c++23-dev", function["id"], {"types": [], "contracts": []}
        model, target = Reify(*args), Emit(*args)
        self.assertEqual(model.origins, target.origins)
        self.assertEqual(model.inputs, target.inputs)
        self.assertFalse(model.entry_analysis["source_acceptance"])
        receiver, = target.entry_bindings.values()
        cell = receiver.fields[field].address
        untouched = receiver.fields["untouched"].address
        _, _, program, _, _ = parse_program(target.render(), ())
        modulus = 1 << width
        for old in (0, 1, modulus - 2, modulus - 1):
            for allowed in ((False, True) if delta == 1 else (True,)):
                state = {}
                for index, item in enumerate(target.inputs):
                    kind = item["kind"]
                    if kind == "entry-value":
                        value = ("num", old if item["path"][-1]["name"] == field else 17)
                    elif kind == "source-parameter":
                        value = ("bool", allowed)
                    elif kind in {"entry-lifetime", "entry-storage", "entry-initialized"}:
                        value = ("bool", True)
                    else:
                        value = ("num", 2 if kind == "entry-state" else 0)
                    state[f"p{index}"] = value
                expected = (old + delta) % modulus if allowed else old
                for address, value in ((0, 1), (1, expected), (cell, expected), (untouched, 17)):
                    with self.subTest(old=old, allowed=allowed, address=address):
                        state["cell_index"] = ("num", address)
                        self.assertEqual(execute(program, state, {})["$result"], ("num", value))

    def test_only_current_reports_admit_borrowed_entries(self):
        self.assertEqual(overview(self.report)["schema_version"], 6)
        for version in (4, 5):
            with self.subTest(version=version), self.assertRaises(IRError):
                overview(dict(self.report, schema_version=version,
                              semantics=f"cpp-contracts.record-lifetime-cpp23.v{version}"))

    def test_conditional_unsigned_increment(self):
        self.check_update("borrowed_entry::Counter::advance", "value", 32, 1)
        self.check_update("Accounting::increment", "count", 64, 1)

    def test_internal_receiver_uses_live_caller_storage(self):
        caller = self.functions["update_count"]
        method = self.functions["Accounting::increment"]
        self.assertEqual(caller["closure_status"], "extracted", caller["unsupported"])
        self.assertEqual(extract(method)["external_caller"], "unresolved")
        for old in (0, 1, 2**64 - 1):
            for allowed in (0, 1):
                with self.subTest(old=old, allowed=allowed):
                    result = execute_source(self.report, "c++23-dev", caller["id"], [old, allowed])
                    self.assertEqual(result["outcome"], {"kind": "normal", "value": (old + allowed) % 2**64})
        with self.assertRaisesRegex(IRError, "external-memory model"):
            execute_source(self.report, "c++23-dev", method["id"], [0, 1])

    def test_discarded_post_decrement(self):
        self.check_update("Accounting::decrement", "count", 64, -1)

    def test_consumed_result_explicit_receiver_and_promotions_stay_unsupported(self):
        for name in ("Accounting::consumed", "Accounting::other", "Small::increment"):
            with self.subTest(name=name):
                self.assertEqual(self.functions[name]["extraction_status"], "unsupported")
