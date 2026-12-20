"""Actual-source AST/IR state correspondence with both real AnTT kernels."""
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
from cpp_contracts.lifetime import extension
from cpp_contracts.preservation.check import AnTTTools, assess_stateful, require_current_inputs
from cpp_contracts.preservation.state import generate_state
from cpp_contracts.preservation.strategy import StateCorrespondenceStrategy
from cpp_contracts.verification import ProofTools, assess_source_contracts
from cpp_contracts.verification.generate import Unsupported as BackendUnsupported
from cpp_contracts.verification.check import VerificationError, source_inputs

ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))
RATTLE_SOURCE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
POSITIVE = {"parameter_assignment", "local_assignment", "heap_roundtrip", "heap_branch", "escaping", "caught", "nonthrowing", "heap_catch", "heap_wide", "catch_any"}


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "requires actual pinned AnTT and both kernels")
class StatePreservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.directory = Path(retained).resolve() / "state"
            cls.directory.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.temporary.cleanup)
            cls.directory = Path(cls.temporary.name)
        cls.root = cls.directory / "source"
        cls.root.mkdir()
        shutil.copyfile(Path(__file__).parent / "fixtures/preservation/src/state.cc", cls.root / "state.cc")
        cls.database = cls.root / "compile_commands.json"
        cls.database.write_text(json.dumps([{"directory": str(cls.root), "file": "state.cc", "arguments": ["clang++", "-c", "state.cc"]}]))
        cls.inputs = (cls.root, cls.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
        cls.options = {"selected_profiles": ["c++23-dev"]}
        original = inventory(*cls.inputs, **cls.options)
        if original["profiles"][0]["status"] != "inventoried":
            raise AssertionError(original)
        scaffold(original)
        for function in original["profiles"][0]["functions"]:
            path = cls.root / (function["owner"]["file"] + ".contracts.hpp")
            path.write_text(path.read_text().replace("//@ status pending\n" + stub(function)[0],
                "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws true\n//@ modifies nothing\n" + stub(function)[0]))
        cls.tools = AnTTTools(RATTLE_SOURCE.parent / "antt", ANTT, CORE)
        cls.assessment = cls.directory / "assessment"
        cls.report = assess_stateful(*cls.inputs, cls.assessment, cls.tools, **cls.options)
        cls.ir = json.loads((cls.assessment / "input-ir.json").read_text())
        cls.ast = json.loads((cls.assessment / "input-ast.json").read_text())
        cls.contracts = json.loads((cls.assessment / "input-contracts.json").read_text())
        cls.results = {f["qualified_name"].split("::")[-1]: f for p in cls.report["profiles"] for f in p["functions"]}

    def test_universal_state_heap_and_exception_relations_checked_without_mir_promotion(self):
        self.assertEqual(self.report["outcome"], "unproved")
        self.assertIn("IR-to-Rattle-MIR checked relation", self.report["required_pending"])
        self.assertIn("cxx-scalar-exception-unwinding-v1", self.report["external_assumptions"])
        self.assertEqual(set(self.results), POSITIVE)
        for name, item in self.results.items():
            with self.subTest(name=name):
                self.assertEqual(item["outcome"], "unproved")
                self.assertTrue(item["relations"])
                for relation in item["relations"]:
                    self.assertEqual(relation["status"], "checked", relation)
                    self.assertEqual(relation["checks"]["both_kernels"]["exit_code"], 0)
                    self.assertIn("axioms: none", Path(relation["checks"]["both_kernels"]["log"]).read_text())
        self.assertTrue(require_current_inputs(self.report, *self.inputs, self.tools, **self.options))
        heap = self.results["heap_roundtrip"]["relations"][0]
        encoding = json.loads((Path(heap["project"]) / "inputs.json").read_text())
        pairs = encoding["object_relation"]
        self.assertTrue(any(p["kind"] == "allocation" for p in pairs))
        self.assertTrue(all(p["ast"] != p["ir"] for p in pairs))
        self.assertEqual({i["kind"] for i in encoding["source_choices"]}, {"source-parameter", "allocation-failure"})
        self.assertEqual(encoding["source_ast_program"][0], "followed_by")
        self.assertEqual(encoding["ir_program"][0], "sequence")
        exceptional = json.loads((Path(self.results["heap_catch"]["relations"][0]["project"]) / "inputs.json").read_text())
        self.assertEqual({i["kind"] for i in exceptional["source_choices"]},
                         {"source-parameter", "allocation-failure", "exception-storage-failure"})

    def test_wrong_cleanup_payload_and_noexcept_translation_fail_actual_relation(self):
        for mutation, name in (("cleanup", "heap_roundtrip"), ("payload", "escaping"), ("noexcept", "nonthrowing")):
            with self.subTest(mutation=mutation):
                ir = copy.deepcopy(self.ir)
                profile = ir["profiles"][0]
                function = next(f for f in profile["functions"] if f["qualified_name"].split("::")[-1] == name)
                observation = next(o for o in self.ast["profiles"][0]["observations"] if o["target_id"] == function["id"])
                contract = next(c for c in self.contracts["contracts"] if c["target_id"] == function["id"])
                if mutation == "cleanup":
                    node = next(n for n in walk_nodes(function["body"]) if n["op"] == "deallocate")
                    kept = {key: node[key] for key in ("id", "source")}
                    node.clear()
                    node.update(kept, op="literal", type={"kind": "integer", "bits": 32, "signed": False, "cpp": "unsigned int"}, value=0)
                elif mutation == "payload":
                    throw = next(n for n in walk_nodes(function["body"]) if n["op"] == "throw")
                    value = throw["value"]
                    throw["value"] = {key: value[key] for key in ("id", "source", "type")}
                    throw["value"].update(op="literal", value=0)
                else:
                    function["noexcept"] = False
                project = self.directory / ("wrong-" + mutation)
                generate_state(observation, ir, profile, function, contract, self.contracts, project, self.tools.antt_root)
                checked = self.tools.check(project)
                (project / "receipt.json").write_text(json.dumps(checked, indent=2))
                self.assertEqual(checked["status"], "unproved", checked)
                self.assertEqual(checked["checks"]["elaboration"]["exit_code"], 1)

    def test_shared_source_operand_is_checked_and_full_mir_route_stays_gated(self):
        strategy = StateCorrespondenceStrategy(*self.inputs, **self.options)
        tools = ProofTools(RATTLE_SOURCE, ANTT, CORE, Path("/not-used-by-source-assessment"), timeout=120)
        report = assess_source_contracts(*self.inputs, self.directory / "shared-source", tools,
                                         strategy=strategy, **self.options)
        self.assertEqual(report["status"], "unproved")
        self.assertIn("restricted-cpp-ast-state-model-v4", report["external_assumptions"])
        for item in report["profiles"][0]["functions"]:
            self.assertEqual(item["outcome"], "unproved")
            self.assertEqual(item["checks"]["source_contract_kernel"]["status"], "checked")
            self.assertEqual(item["checks"]["kernel:obligations.ast_to_ir_context_0"]["status"], "checked")
            self.assertEqual(item["checks"]["ir_to_rattle_mir"]["status"], "unproved")
        function = next(f for f in self.ir["profiles"][0]["functions"] if f["qualified_name"].endswith("::escaping"))
        contract = next(c for c in self.contracts["contracts"] if c["target_id"] == function["id"])
        arguments = (self.ir, "c++23-dev", function["id"], contract, self.contracts)
        full_project = self.directory / "pending-mir"
        full_manifest = strategy.generate(*arguments, full_project, RATTLE_SOURCE, self.tools.antt_root)
        self.assertIn("obligations.ast_to_ir_context_0", full_manifest.source_contracts)
        self.assertIn("specification/src/ActualAst0.antt", full_manifest.files)
        self.assertIn("specs.source", (full_project / "src/main.rt").read_text())
        self.assertFalse((full_project / "result.json").exists())
        project = self.directory / "wrong-shared-source"
        manifest = strategy.generate_source_contracts(*arguments, project, RATTLE_SOURCE, self.tools.antt_root)
        theorem = (project / "antt/src/Lib.antt").read_text()
        self.assertIn("(source p0 p1)", theorem)
        self.assertNotIn("ir_result", theorem)
        # Changing the actual shared IR input breaks the AST relation even
        # though the permissive true/true source contract alone still holds.
        specification = project / "specification/src/Lib.antt"
        text = specification.read_text()
        self.assertIn("(input 0)", text)
        specification.write_text(text.replace("(input 0)", "(literal 0)", 1))
        checked = tools.check(project, manifest=manifest, proof_scope="source-contracts")
        (project / "receipt.json").write_text(json.dumps(checked, indent=2))
        self.assertEqual(checked["outcome"], "unproved")
        self.assertEqual(checked["checks"]["source_contract"]["exit_code"], 1)
        self.assertIn("ast_to_ir_context_0", (project / "antt.log").read_text())

    def test_wrong_postcondition_observable_parameter_value_fails_relation(self):
        ir = copy.deepcopy(self.ir)
        profile = ir["profiles"][0]
        function = next(f for f in profile["functions"] if f["qualified_name"].endswith("::parameter_assignment"))
        observation = next(o for o in self.ast["profiles"][0]["observations"] if o["target_id"] == function["id"])
        contract = next(c for c in self.contracts["contracts"] if c["target_id"] == function["id"])
        assignment = next(n for n in walk_nodes(function["body"]) if n["op"] == "assign")
        self.assertEqual(assignment["value"]["value"], 1)
        assignment["value"]["value"] = 2
        project = self.directory / "wrong-parameter-poststate"
        generate_state(observation, ir, profile, function, contract, self.contracts, project, self.tools.antt_root)
        checked = self.tools.check(project)
        (project / "receipt.json").write_text(json.dumps(checked, indent=2))
        self.assertEqual(checked["status"], "unproved", checked)
        self.assertEqual(checked["checks"]["elaboration"]["exit_code"], 1)

        # The installed contract model observes the retained parameter value.
        # A deliberately false actual sidecar can hold for the wrong IR, but
        # its source-only proof must not replace the AST correspondence.
        sidecar = self.root / "state.cc.contracts.hpp"
        original = sidecar.read_text()
        blocks = original.split("\n\n")
        matches = [i for i, block in enumerate(blocks) if "//@ target preservation_state::parameter_assignment(" in block]
        self.assertEqual(len(matches), 1)
        blocks[matches[0]] = blocks[matches[0]].replace("//@ ensures true", "//@ ensures x == 2")
        try:
            sidecar.write_text("\n\n".join(blocks))
            changed_ir, contracts, joined = source_inputs(*self.inputs, extension=extension(), **self.options)
            function = next(f for f in changed_ir["profiles"][0]["functions"] if f["qualified_name"].endswith("::parameter_assignment"))
            next(n for n in walk_nodes(function["body"]) if n["op"] == "assign")["value"]["value"] = 2
            contract = joined["c++23-dev", function["id"]]
            strategy = StateCorrespondenceStrategy(*self.inputs, **self.options)
            tools = ProofTools(RATTLE_SOURCE, ANTT, CORE, Path("/not-used"), timeout=120)
            arguments = (changed_ir, "c++23-dev", function["id"], contract, contracts)
            project = self.directory / "wrong-parameter-contract-only"
            manifest = strategy.delegate.generate_source_contracts(*arguments, project, RATTLE_SOURCE, self.tools.antt_root)
            receipt = tools.check(project, manifest=manifest, proof_scope="source-contracts")
            (project / "receipt.json").write_text(json.dumps(receipt, indent=2))
            self.assertEqual(receipt["checks"]["source_contract_kernel"]["status"], "checked", receipt)
            project = self.directory / "wrong-parameter-shared-source"
            manifest = strategy.generate_source_contracts(*arguments, project, RATTLE_SOURCE, self.tools.antt_root)
            receipt = tools.check(project, manifest=manifest, proof_scope="source-contracts")
            (project / "receipt.json").write_text(json.dumps(receipt, indent=2))
            self.assertEqual(receipt["checks"]["source_contract"]["exit_code"], 1, receipt)
            self.assertIn("ast_to_ir_context_0", (project / "antt.log").read_text())
        finally:
            sidecar.write_text(original)

    def test_state_model_and_actual_source_changes_invalidate_component_inputs(self):
        source = self.root / "state.cc"
        original = source.read_text()
        source.write_text(original.replace("y + 1u", "y + 2u"))
        try:
            with self.assertRaises(VerificationError):
                require_current_inputs(self.report, *self.inputs, self.tools, **self.options)
        finally:
            source.write_text(original)
        model = Path(self.results["heap_roundtrip"]["relations"][0]["project"]) / "src/AstState.antt"
        original = model.read_text()
        model.write_text(original.replace("set_outcome next 3", "set_outcome next 2"))
        try:
            with self.assertRaises(VerificationError):
                require_current_inputs(self.report, *self.inputs, self.tools, **self.options)
        finally:
            model.write_text(original)
