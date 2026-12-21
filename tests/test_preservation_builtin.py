"""Independent original-source builtin facts and complete-state preservation."""
import copy
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest

from cpp_contracts.inventory import inventory
from cpp_contracts.ir import IRError
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.preservation.builtin import ASSUMPTION, source_model, validate_receipts
from cpp_contracts.preservation.check import AnTTTools, assess_stateful, require_current_inputs
from cpp_contracts.preservation.state import generate_state
from cpp_contracts.preservation.strategy import StateCorrespondenceStrategy
from cpp_contracts.preservation.loop_strategy import LoopCorrespondenceStrategy
from cpp_contracts.verification.check import VerificationError, file_hash
from test_lifetime_components import prepare_source

RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/opt/rattle/rattle/build/cargo/release/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
POSITIVE = ("ordinary", "effects", "exceptional")


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "actual pinned AnTT and both kernels required")
class BuiltinPreservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.directory = Path(retained).resolve() / "builtins"
            cls.directory.mkdir(parents=True, exist_ok=False)
        else:
            temporary = tempfile.TemporaryDirectory(); cls.addClassCleanup(temporary.cleanup)
            cls.directory = Path(temporary.name)
        cls.fixture = Path(__file__).parent / "fixtures/lifetime-builtin"
        cls.inputs, cls.options = prepare_source(cls.directory / "source", fixtures=cls.fixture,
            postconditions={name: "result == 1" for name in POSITIVE})
        original = inventory(*cls.inputs, **cls.options)
        cls.targets = tuple(sorted({ref["id"] for function in original["profiles"][0]["functions"]
                                    for ref in function["references"] if ref.get("external")}))
        assert len(cls.targets) == 1
        cls.tools = AnTTTools(RATTLE.parent / "antt", ANTT, CORE, timeout=120)
        cls.report = assess_stateful(*cls.inputs, cls.directory / "assessment", cls.tools,
                                    builtin_targets=cls.targets, **cls.options)
        cls.ir = json.loads((cls.directory / "assessment/input-ir.json").read_text())
        cls.ast = json.loads((cls.directory / "assessment/input-ast.json").read_text())
        cls.contracts = json.loads((cls.directory / "assessment/input-contracts.json").read_text())
        cls.functions = {function["qualified_name"].split("::")[-1]: function
                         for function in cls.ir["profiles"][0]["functions"]}

    def test_actual_primitive_preserves_argument_effects_and_unwind(self):
        self.assertEqual(self.report["outcome"], "unproved")
        self.assertIn(ASSUMPTION, self.report["external_assumptions"])
        self.assertEqual((self.inputs[0] / "src/cases.cc").read_bytes(), (self.fixture / "src/cases.cc").read_bytes())
        self.assertEqual({f["target_id"] for f in self.report["profiles"][0]["functions"]},
                         {f["id"] for f in self.ir["profiles"][0]["functions"]})
        for name in POSITIVE:
            result = next(f for f in self.report["profiles"][0]["functions"] if f["target_id"] == self.functions[name]["id"])
            with self.subTest(name=name):
                self.assertEqual(result["outcome"], "unproved", result)
                self.assertTrue(result["relations"], result)
                for relation in result["relations"]:
                    self.assertEqual(relation["status"], "checked", relation)
                    project = Path(relation["project"])
                    metadata = json.loads((project / "inputs.json").read_text())
                    self.assertEqual(len(metadata["source_builtin_calls"]), 1)
                    self.assertEqual(len(metadata["builtin_relation"]), 1)
                    fact = metadata["source_builtin_calls"][0]["descriptor"]
                    self.assertEqual(fact["builtin"], {"id": 998, "symbol": "BImove"})
                    self.assertEqual(fact["body_claim"], "none")
                    statement = (project / "src/Lib.antt").read_text().split("ast_to_ir :", 1)[1].splitlines()[0]
                    self.assertIn("p0 < 4294967296", statement)
                    self.assertNotIn("p1 <", statement)
                    self.assertIn("axioms: none", Path(relation["checks"]["both_kernels"]["log"]).read_text())
        self.assertTrue(require_current_inputs(self.report, *self.inputs, self.tools, builtin_targets=self.targets, **self.options))
        validate_receipts(self.report["native_builtin_evidence"], self.ast)

    def test_default_refusal_native_fact_mutation_and_raw_receipt_freshness(self):
        default = assess_stateful(*self.inputs, self.directory / "default", self.tools, **self.options)
        for name in POSITIVE:
            result = next(f for f in default["profiles"][0]["functions"] if f["target_id"] == self.functions[name]["id"])
            self.assertEqual(result["outcome"], "incomplete", result)
            self.assertFalse(result["relations"])
        for mutation in ("builtin", "context"):
            observation = copy.deepcopy(next(o for o in self.ast["profiles"][0]["observations"]
                if o["target_id"] == self.functions["ordinary"]["id"]))
            root = observation["definitions"][observation["target_id"]]
            fact = root["native_builtin_calls"][0]
            if mutation == "builtin": fact["builtin"]["id"] = 997
            else: fact["source_context"]["context"] += "-wrong"
            with self.subTest(mutation=mutation), self.assertRaises(IRError): source_model(observation)
        entry = self.report["native_builtin_evidence"]
        path = Path(entry["file"]); original = path.read_bytes()
        try:
            path.write_bytes(original + b"mutated")
            with self.assertRaises(VerificationError): validate_receipts(entry, self.ast)
        finally:
            path.write_bytes(original)
        validate_receipts(entry, self.ast)
        with self.assertRaises(VerificationError):
            require_current_inputs(self.report, *self.inputs, self.tools, **self.options)
        strategy = StateCorrespondenceStrategy(*self.inputs, builtin_targets=self.targets, **self.options)
        self.assertIn(ASSUMPTION, strategy.external_assumptions)
        self.assertNotEqual(strategy.identity(), StateCorrespondenceStrategy(*self.inputs, **self.options).identity())
        self.assertIn("restricted-cpp-ast-loop-model-v1",
                      LoopCorrespondenceStrategy(*self.inputs, loop_bounds={}, **self.options).external_assumptions)
        with self.assertRaises(ValueError):
            LoopCorrespondenceStrategy(*self.inputs, loop_bounds={}, builtin_targets=self.targets, **self.options)

    def test_wrong_argument_effect_move_and_exception_have_full_state_witnesses(self):
        for mutation, name in (("effect", "effects"), ("move", "ordinary"), ("exception", "exceptional")):
            with self.subTest(mutation=mutation):
                bad = copy.deepcopy(self.ir); profile = bad["profiles"][0]
                functions = {f["id"]: f for f in profile["functions"]}
                function = functions[self.functions[name]["id"]]
                if mutation == "effect":
                    # Keep every actual call, argument, descriptor and context;
                    # mistranslate the effect inside the evaluated argument.
                    helper = functions[self.functions["changed"]["id"]]
                    next(n for n in walk_nodes(helper["body"]) if n["op"] == "literal" and n["value"] == 1)["value"] = 2
                elif mutation == "move":
                    constructor = next(f for f in profile["functions"] if f["qualified_name"].endswith("::Ticket::Ticket")
                        and any(n["op"] == "assign" for n in walk_nodes(f["body"])))
                    assignment = next(n for n in walk_nodes(constructor["body"]) if n["op"] == "assign")
                    next(n for n in walk_nodes(assignment["value"]) if n["op"] == "literal" and n["value"] == 0)["value"] = 1
                else:
                    helper = functions[self.functions["throwing"]["id"]]
                    next(n for n in walk_nodes(helper["body"]) if n["op"] == "literal" and n["value"] == 17)["value"] = 19
                observation = next(o for o in self.ast["profiles"][0]["observations"] if o["target_id"] == function["id"])
                contract = next(c for c in self.contracts["contracts"] if c["target_id"] == function["id"])
                project = self.directory / ("wrong-" + mutation)
                generate_state(observation, bad, profile, function, contract, self.contracts, project, self.tools.antt_root)
                rejected = self.tools.check(project)
                (project / "receipt.json").write_text(json.dumps(rejected, indent=2))
                self.assertEqual(rejected["status"], "unproved", rejected)
                self.assertTrue(any(reason in (project / "antt.log").read_text()
                                    for reason in ("NoProofFound", "TacticRefused")))
                prefix, theorem = (project / "src/Lib.antt").read_text().split("ast_to_ir :", 1)
                claim = theorem.splitlines()[0].rsplit("→", 1)[1].strip()
                self.assertTrue(claim.endswith(" ≡ true"))
                claim = re.sub(r"\bp[0-9]+\b", "0", claim.removesuffix(" ≡ true"))
                witness = self.directory / ("counterexample-" + mutation); (witness / "src").mkdir(parents=True)
                for module in ("AstState.antt", "Lifetime.antt", "ProofLemmas.antt"):
                    shutil.copyfile(project / "src" / module, witness / "src" / module)
                shutil.copyfile(project / "antt-project.json", witness / "antt-project.json")
                metadata = json.loads((project / "inputs.json").read_text())
                self.assertEqual([item["type"]["bits"] for item in metadata["ir_choices"] if item["kind"] == "source-parameter"], [32])
                self.assertTrue(all(p["op"] == "literal" and p["value"] is True for p in contract["predicates"]["requires"]))
                metadata.update(required_theorems=["preservation.source_input_valid", "preservation.source_requires", "preservation.translation_differs"],
                    concrete_inputs=[0] * len(metadata["ir_choices"]), rejected_relation_project=str(project),
                    rejected_relation_inputs=rejected["generated_inputs"], rejected_goal_sha256=file_hash(project / "src/Lib.antt"))
                (witness / "inputs.json").write_text(json.dumps(metadata, indent=2))
                (witness / "src/Lib.antt").write_text(prefix + "source_input_valid : 0 < 4294967296\nsource_input_valid = grind\n"
                    + "source_requires : true ≡ true\nsource_requires = refl\ntranslation_differs : " + claim + " ≡ false\ntranslation_differs = refl\n")
                checked = self.tools.check(witness); (witness / "receipt.json").write_text(json.dumps(checked, indent=2))
                self.assertEqual(checked["status"], "checked", checked)
                for check in checked["checks"].values():
                    if "--kernel" in check["command"]: self.assertIn("axioms: none", Path(check["log"]).read_text())
