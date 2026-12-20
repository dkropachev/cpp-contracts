"""Independent original-source RAII relations with real checkers.

Reuse the dependency's actual published fixture and its unchanged typed source
contracts. No native execution of its deliberately invalid negative bodies.
"""
import copy
import json
import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.preservation.check import AnTTTools, assess_stateful, require_current_inputs
from cpp_contracts.preservation.state import generate_state
from cpp_contracts.preservation.strategy import StateCorrespondenceStrategy
from cpp_contracts.verification import ProofTools
from test_lifetime_components import prepare_source, POSITIVE

RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/opt/rattle/rattle/build/cargo/release/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "requires actual pinned AnTT and both kernels")
class RecordPreservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.directory = Path(retained).resolve() / "records"
            cls.directory.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.temporary.cleanup)
            cls.directory = Path(cls.temporary.name)
        cls.inputs, cls.options = prepare_source(cls.directory / "source")
        cls.tools = AnTTTools(RATTLE.parent / "antt", ANTT, CORE)
        cls.report = assess_stateful(*cls.inputs, cls.directory / "assessment", cls.tools, **cls.options)
        cls.ir = json.loads((cls.directory / "assessment/input-ir.json").read_text())
        cls.ast = json.loads((cls.directory / "assessment/input-ast.json").read_text())
        cls.contracts = json.loads((cls.directory / "assessment/input-contracts.json").read_text())
        cls.functions = {f["qualified_name"].split("::")[-1]: f for f in cls.ir["profiles"][0]["functions"]}

    def test_original_fifteen_and_zero_argument_relations_with_full_environment_domain(self):
        results = {f["qualified_name"].split("::")[-1]: f for f in self.report["profiles"][0]["functions"]}
        self.assertEqual(self.report["outcome"], "unproved")
        self.assertEqual(len(POSITIVE), 16)
        for name in POSITIVE:
            with self.subTest(name=name):
                result = results[name]
                self.assertEqual(result["outcome"], "unproved", result.get("reason"))
                self.assertTrue(result["relations"])
                for relation in result["relations"]:
                    self.assertEqual(relation["status"], "checked", relation["checks"])
                    self.assertIn("axioms: none", Path(relation["checks"]["both_kernels"]["log"]).read_text())
                    statement = (Path(relation["project"]) / "src/Lib.antt").read_text().split("ast_to_ir :", 1)[1].splitlines()[0]
                    self.assertNotIn(" < 2 →", statement)
        # The additional loop remains explicitly pending, never silently omitted.
        self.assertEqual(results["loop_cleanup"]["outcome"], "unsupported")
        self.assertTrue(require_current_inputs(self.report, *self.inputs, self.tools, **self.options))
        transfer = Path(results["transfer"]["relations"][0]["project"])
        data = json.loads((transfer / "inputs.json").read_text())
        records = [pair for pair in data["object_relation"] if pair["kind"] == "record"]
        self.assertEqual(len(records), 2)
        self.assertTrue(all(pair["ast"] != pair["ir"] for pair in data["object_relation"]))
        self.assertIn("11", (transfer / "src/Lib.antt").read_text())

    def test_wrong_destructor_move_field_and_unwind_translations_reject(self):
        for mutation, name in (("destructor", "normal"), ("move", "transfer"),
                               ("field", "default_observe"), ("noexcept", "destructor_exception")):
            with self.subTest(mutation=mutation):
                ir = copy.deepcopy(self.ir)
                profile = ir["profiles"][0]
                functions = {f["id"]: f for f in profile["functions"]}
                function = functions[self.functions[name]["id"]]
                if mutation == "destructor":
                    destructor = next(f for f in functions.values() if f["qualified_name"].endswith("::Owner::~Owner"))
                    literal = next(n for n in walk_nodes(destructor["body"]) if n["op"] == "literal" and n["value"] == 1)
                    literal["value"] = 2
                elif mutation == "move":
                    construct = next(n for n in walk_nodes(function["body"]) if n["op"] == "construct" and n["variable"]["name"] == "second")
                    constructor = functions[construct["invocation"]["target"]]
                    statement = next(statement for statement in constructor["body"]["statements"]
                                     if any(n["op"] == "assign" and n["place"].get("name") == "resource"
                                            for n in walk_nodes(statement)))
                    kept = {key: statement[key] for key in ("id", "source", "type")}
                    statement.clear(); statement.update(kept, op="nop")
                elif mutation == "field":
                    construct = next(n for n in walk_nodes(function["body"]) if n["op"] == "construct")
                    constructor = functions[construct["invocation"]["target"]]
                    initializer = next(n for n in walk_nodes(constructor["body"]) if n["op"] == "initialize-field" and n["field"]["name"] == "first")
                    initializer["field"]["name"] = "second"
                else:
                    destructor = next(f for f in functions.values() if f["qualified_name"].endswith("::ThrowingCleanup::~ThrowingCleanup"))
                    destructor["noexcept"] = True
                observation = next(o for o in self.ast["profiles"][0]["observations"] if o["target_id"] == function["id"])
                contract = next(c for c in self.contracts["contracts"] if c["target_id"] == function["id"])
                project = self.directory / ("wrong-" + mutation)
                generate_state(observation, ir, profile, function, contract, self.contracts, project, self.tools.antt_root)
                checked = self.tools.check(project)
                (project / "receipt.json").write_text(json.dumps(checked, indent=2))
                self.assertEqual(checked["status"], "unproved", checked)
                self.assertEqual(checked["checks"]["elaboration"]["exit_code"], 1)
                self.assertIn("NoProofFound", (project / "antt.log").read_text())

    def test_shared_public_source_and_full_generation_bind_the_ast_obligation(self):
        strategy = StateCorrespondenceStrategy(*self.inputs, **self.options)
        function = self.functions["normal"]
        contract = next(c for c in self.contracts["contracts"] if c["target_id"] == function["id"])
        args = self.ir, "c++23-dev", function["id"], contract, self.contracts
        project = self.directory / "shared-normal"
        manifest = strategy.generate_source_contracts(*args, project, RATTLE, self.tools.antt_root)
        tools = ProofTools(RATTLE, ANTT, CORE, Path("/usr/local/bin/bazel"), timeout=120)
        result = tools.check(project, manifest=manifest, proof_scope="source-contracts")
        (project / "receipt.json").write_text(json.dumps(result, indent=2))
        self.assertEqual(result["checks"]["kernel:obligations.ast_to_ir_context_0"]["status"], "checked")
        theorem = (project / "antt/src/Lib.antt").read_text().split("ast_to_ir_context_0 :", 1)[1].splitlines()[0]
        self.assertIn("(source p0 p1)", theorem)
        self.assertNotIn("p1 < 2", theorem)
        full = self.directory / "pending-full-normal"
        full_manifest = strategy.generate(*args, full, RATTLE, self.tools.antt_root)
        self.assertIn("obligations.ast_to_ir_context_0", full_manifest.source_contracts)
        self.assertIn("cpp_contracts_checked.source_form", full_manifest.source_contracts)
        self.assertIn("specs.source", (full / "src/main.rt").read_text())
        self.assertFalse((full / "result.json").exists())
