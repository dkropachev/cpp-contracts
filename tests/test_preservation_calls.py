"""Actual-source canonical callee preservation, including repeated calls."""
import copy
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.inventory import inventory
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.preservation.check import AnTTTools, assess_stateful
from cpp_contracts.preservation.state import generate_state

ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))
RATTLE_SOURCE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/opt/rattle/rattle/build/cargo/release/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "requires actual pinned AnTT and both kernels")
class CallPreservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.directory = Path(retained).resolve() / "calls"
            cls.directory.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.temporary.cleanup)
            cls.directory = Path(cls.temporary.name)
        cls.root = cls.directory / "source"
        cls.root.mkdir()
        shutil.copyfile(Path(__file__).parent / "fixtures/preservation/src/calls.cc", cls.root / "calls.cc")
        database = cls.root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(cls.root), "file": "calls.cc", "arguments": ["clang++", "-c", "calls.cc"]}]))
        cls.inputs = cls.root, database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json"
        cls.options = {"selected_profiles": ["c++23-dev"]}
        inv = inventory(*cls.inputs, **cls.options)
        scaffold(inv)
        for function in inv["profiles"][0]["functions"]:
            path = cls.root / (function["owner"]["file"] + ".contracts.hpp")
            path.write_text(path.read_text().replace("//@ status pending\n" + stub(function)[0],
                "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws true\n//@ modifies nothing\n" + stub(function)[0]))
        cls.tools = AnTTTools(RATTLE_SOURCE.parent / "antt", ANTT, CORE)
        cls.report = assess_stateful(*cls.inputs, cls.directory / "assessment", cls.tools, **cls.options)
        cls.ir = json.loads((cls.directory / "assessment/input-ir.json").read_text())
        cls.ast = json.loads((cls.directory / "assessment/input-ast.json").read_text())
        cls.contracts = json.loads((cls.directory / "assessment/input-contracts.json").read_text())

    def test_actual_callee_relations_and_repeated_storage_contexts(self):
        results = {f["qualified_name"].split("::")[-1]: f for f in self.report["profiles"][0]["functions"]}
        self.assertEqual(self.report["outcome"], "unproved")
        self.assertEqual(results["write_value"]["outcome"], "unsupported")
        for name, result in results.items():
            if name == "write_value":
                continue
            with self.subTest(name=name):
                self.assertEqual(result["outcome"], "unproved", result)
                self.assertTrue(result["relations"], result)
                self.assertTrue(all(r["status"] == "checked" for r in result["relations"]),
                                [(r["status"], r["checks"]) for r in result["relations"]])
        repeated = Path(results["repeated"]["relations"][0]["project"])
        data = json.loads((repeated / "inputs.json").read_text())
        parameters = [pair for pair in data["object_relation"] if pair["kind"] == "callee-parameter"]
        self.assertEqual(len(parameters), 2)
        self.assertEqual(parameters[0]["source"], parameters[1]["source"])
        self.assertNotEqual(parameters[0]["call_context"], parameters[1]["call_context"])
        self.assertNotEqual(parameters[0]["ir"], parameters[1]["ir"])
        self.assertNotEqual(data["source_ast_program"][0], data["ir_program"][0])

    def test_wrong_internal_body_and_argument_translation_reject(self):
        for mutation, root_name in (("callee-body", "invoke"), ("arguments", "argument_order")):
            with self.subTest(mutation=mutation):
                ir = copy.deepcopy(self.ir)
                profile = ir["profiles"][0]
                function = next(f for f in profile["functions"] if f["qualified_name"].endswith("::" + root_name))
                if mutation == "callee-body":
                    callee = next(f for f in profile["functions"] if f["qualified_name"].endswith("::bump"))
                    literal = next(n for n in walk_nodes(callee["body"]) if n["op"] == "literal")
                    literal["value"] = 2
                else:
                    call = next(n for n in walk_nodes(function["body"]) if n["op"] == "call")
                    call["arguments"].reverse()
                observation = next(o for o in self.ast["profiles"][0]["observations"] if o["target_id"] == function["id"])
                contract = next(c for c in self.contracts["contracts"] if c["target_id"] == function["id"])
                project = self.directory / ("wrong-" + mutation)
                generate_state(observation, ir, profile, function, contract, self.contracts, project, self.tools.antt_root)
                checked = self.tools.check(project)
                (project / "receipt.json").write_text(json.dumps(checked, indent=2))
                self.assertEqual(checked["status"], "unproved", checked)
                self.assertEqual(checked["checks"]["elaboration"]["exit_code"], 1)
                self.assertIn("NoProofFound", (project / "antt.log").read_text())
