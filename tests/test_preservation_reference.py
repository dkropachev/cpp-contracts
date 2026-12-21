"""Original reference-helper bodies precede actual moves and exceptional cleanup."""
import copy
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest

from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.preservation.check import AnTTTools, assess_stateful, require_current_inputs
from cpp_contracts.preservation.state import generate_state
from cpp_contracts.verification.check import file_hash
from test_lifetime_components import prepare_source


RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/opt/rattle/rattle/build/cargo/release/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
POSITIVE = ("ordinary", "effects", "subobject_effects", "exceptional")


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "actual pinned AnTT and both kernels required")
class ReferencePreservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.directory = Path(retained).resolve() / "references"
            cls.directory.mkdir(parents=True, exist_ok=False)
        else:
            temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(temporary.cleanup)
            cls.directory = Path(temporary.name)
        # Consume the dependency's published ORIGINAL C++ fixture, unchanged.
        cls.fixture = Path(__file__).parent / "fixtures/lifetime-reference"
        cls.inputs, cls.options = prepare_source(cls.directory / "source", fixtures=cls.fixture,
            postconditions={name: "result == 1" for name in POSITIVE})
        cls.tools = AnTTTools(RATTLE.parent / "antt", ANTT, CORE, timeout=120)
        cls.report = assess_stateful(*cls.inputs, cls.directory / "assessment", cls.tools, **cls.options)
        cls.ir = json.loads((cls.directory / "assessment/input-ir.json").read_text())
        cls.ast = json.loads((cls.directory / "assessment/input-ast.json").read_text())
        cls.contracts = json.loads((cls.directory / "assessment/input-contracts.json").read_text())
        cls.functions = {function["qualified_name"].split("::")[-1]: function
                         for function in cls.ir["profiles"][0]["functions"]}

    def test_original_helper_effects_moves_and_unwind_have_universal_relations(self):
        results = {function["qualified_name"].split("::")[-1]: function
                   for function in self.report["profiles"][0]["functions"]}
        self.assertEqual(self.report["outcome"], "unproved")
        self.assertEqual((self.inputs[0] / "src/cases.cc").read_bytes(), (self.fixture / "src/cases.cc").read_bytes())
        self.assertEqual({function["target_id"] for function in self.report["profiles"][0]["functions"]},
                         {function["id"] for function in self.ir["profiles"][0]["functions"]})
        for name in POSITIVE:
            with self.subTest(name=name):
                result = results[name]
                self.assertEqual(result["outcome"], "unproved", result)
                self.assertTrue(result["relations"], result)
                for relation in result["relations"]:
                    self.assertEqual(relation["status"], "checked", relation)
                    project = Path(relation["project"])
                    statement = (project / "src/Lib.antt").read_text().split("ast_to_ir :", 1)[1].splitlines()[0]
                    self.assertIn("p0 < 4294967296", statement)
                    self.assertNotIn("p1 <", statement)
                    self.assertIn("axioms: none", Path(relation["checks"]["both_kernels"]["log"]).read_text())
                    encoded = json.loads((project / "inputs.json").read_text())
                    helper = {"ordinary": "relay", "effects": "changed", "subobject_effects": "changed",
                              "exceptional": "throwing"}[name]
                    self.assertTrue(any(call["functions"][-1] == self.functions[helper]["id"]
                                        for call in encoded["source_calls"]))
        # Neither a missing selected template body nor a dangling result becomes
        # an assumed identity helper or a successful preservation claim.
        self.assertNotEqual(results["standard"]["outcome"], "unproved")
        self.assertEqual(results["unsupported_dangling"]["outcome"], "unsupported")
        self.assertTrue(require_current_inputs(self.report, *self.inputs, self.tools, **self.options))

    def test_wrong_helper_effect_alias_and_exception_translations_reject(self):
        for mutation, root in (("effect", "effects"), ("alias", "ordinary"), ("exception", "exceptional")):
            with self.subTest(mutation=mutation):
                bad = copy.deepcopy(self.ir)
                profile = bad["profiles"][0]
                functions = {function["id"]: function for function in profile["functions"]}
                function = functions[self.functions[root]["id"]]
                if mutation == "effect":
                    helper = functions[self.functions["changed"]["id"]]
                    next(node for node in walk_nodes(helper["body"])
                         if node["op"] == "literal" and node["value"] == 1)["value"] = 2
                elif mutation == "exception":
                    helper = functions[self.functions["throwing"]["id"]]
                    next(node for node in walk_nodes(helper["body"])
                         if node["op"] == "literal" and node["value"] == 17)["value"] = 19
                else:
                    construction = next(node for node in walk_nodes(function["body"])
                        if node["op"] == "construct" and any(child["op"] == "record-alias-call"
                            for child in walk_nodes(node["invocation"])))
                    invocation = next(node for node in walk_nodes(construction["invocation"])
                                      if node["op"] == "record-alias-call")["invocation"]
                    invocation["arguments"][0]["variable"] = construction["variable"]["id"]
                observation = next(observation for observation in self.ast["profiles"][0]["observations"]
                                   if observation["target_id"] == function["id"])
                contract = next(contract for contract in self.contracts["contracts"]
                                if contract["target_id"] == function["id"])
                project = self.directory / ("wrong-" + mutation)
                generate_state(observation, bad, profile, function, contract, self.contracts, project, self.tools.antt_root)
                checked = self.tools.check(project)
                (project / "receipt.json").write_text(json.dumps(checked, indent=2))
                self.assertEqual(checked["status"], "unproved", checked)
                self.assertTrue(any(reason in (project / "antt.log").read_text()
                                    for reason in ("NoProofFound", "TacticRefused")))
                # A solver refusal is not semantic counterevidence. Instantiate
                # the SAME full source/V relation at zero machine/environment
                # inputs and check its false value with both kernels.
                prefix, theorem = (project / "src/Lib.antt").read_text().split("ast_to_ir :", 1)
                claim = theorem.splitlines()[0].rsplit("→", 1)[1].strip()
                self.assertTrue(claim.endswith(" ≡ true"))
                claim = re.sub(r"\bp[0-9]+\b", "0", claim.removesuffix(" ≡ true"))
                witness = self.directory / ("counterexample-" + mutation)
                (witness / "src").mkdir(parents=True)
                for module in ("AstState.antt", "Lifetime.antt", "ProofLemmas.antt"):
                    shutil.copyfile(project / "src" / module, witness / "src" / module)
                shutil.copyfile(project / "antt-project.json", witness / "antt-project.json")
                evidence = json.loads((project / "inputs.json").read_text())
                parameters = [item for item in evidence["ir_choices"] if item["kind"] == "source-parameter"]
                self.assertEqual(len(parameters), 1)
                self.assertEqual(parameters[0]["type"]["bits"], 32)
                self.assertTrue(all(predicate["op"] == "literal" and predicate["value"] is True
                    for predicate in evidence["source_contract"]["predicates"]["requires"]))
                evidence.update(required_theorems=["preservation.source_input_valid", "preservation.source_requires",
                                                  "preservation.translation_differs"],
                                concrete_inputs=[0] * len(evidence["ir_choices"]),
                                rejected_relation_project=str(project),
                                rejected_relation_inputs=checked["generated_inputs"],
                                rejected_goal_sha256=file_hash(project / "src/Lib.antt"))
                (witness / "inputs.json").write_text(json.dumps(evidence, indent=2))
                (witness / "src/Lib.antt").write_text(prefix
                    + "source_input_valid : 0 < 4294967296\nsource_input_valid = grind\n"
                    + "source_requires : true ≡ true\nsource_requires = refl\n"
                    + "translation_differs : " + claim + " ≡ false\ntranslation_differs = refl\n")
                actual = self.tools.check(witness)
                (witness / "receipt.json").write_text(json.dumps(actual, indent=2))
                self.assertEqual(actual["status"], "checked", actual)
                self.assertIn("axioms: none", (witness / "antt-core.log").read_text())
