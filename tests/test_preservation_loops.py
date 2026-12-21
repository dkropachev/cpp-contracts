"""Actual original while preservation, invariant induction and unbounded traces."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import extension
from cpp_contracts.preservation.ast import capture
from cpp_contracts.preservation.check import AnTTTools, assess_loops, require_current_inputs
from cpp_contracts.preservation.loop_generate import generate_loop
from cpp_contracts.preservation.loop_strategy import LoopCorrespondenceStrategy
from cpp_contracts.verification import ProofTools
from cpp_contracts.verification.check import VerificationError, source_inputs
from test_lifetime_components import prepare_source, POSITIVE

RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/opt/rattle/rattle/build/cargo/release/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "requires actual pinned AnTT and both kernels")
class LoopPreservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.directory = Path(retained).resolve() / "loops"
            cls.directory.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.temporary.cleanup)
            cls.directory = Path(cls.temporary.name)
        cls.inputs, cls.options = prepare_source(cls.directory / "source")
        cls.ir, cls.contracts, joined = source_inputs(*cls.inputs, extension=extension(), **cls.options)
        cls.profile = cls.ir["profiles"][0]
        cls.function = next(f for f in cls.profile["functions"] if f["qualified_name"] == "lifetime_fixture::loop_cleanup")
        cls.loop = next(n for n in walk_nodes(cls.function["body"]) if n["op"] == "while")
        cls.contract = joined["c++23-dev", cls.function["id"]]
        cls.bounds = {cls.loop["id"]: 2}
        cls.tools = AnTTTools(RATTLE.parent / "antt", ANTT, CORE)
        cls.report = assess_loops(*cls.inputs, cls.directory / "assessment", cls.tools,
                                 loop_bounds=cls.bounds, source_bound=2, **cls.options)
        cls.ast = json.loads((cls.directory / "assessment/input-ast.json").read_text())
        cls.observation = next(o for o in cls.ast["profiles"][0]["observations"] if o["target_id"] == cls.function["id"])

    def test_all_original_representatives_and_actual_unbounded_loop_relation(self):
        results = {f["qualified_name"].split("::")[-1]: f for f in self.report["profiles"][0]["functions"]}
        self.assertEqual(self.report["outcome"], "unproved")
        for name in (*POSITIVE, "loop_cleanup"):
            with self.subTest(name=name):
                self.assertTrue(results[name]["relations"])
                self.assertTrue(all(r["status"] == "checked" for r in results[name]["relations"]), results[name].get("reason"))
        relation = results["loop_cleanup"]["relations"][0]
        self.assertEqual(len(relation["checks"]), 10)  # elaboration plus nine named kernel roots
        for name, check in relation["checks"].items():
            if name != "elaboration":
                self.assertEqual(check["exit_code"], 0)
                self.assertIn("axioms: none", Path(check["log"]).read_text())
        project = Path(relation["project"])
        data = json.loads((project / "inputs.json").read_text())
        self.assertEqual(data["source_loops"][0]["source"], self.loop["source"])
        self.assertEqual(data["ir_loops"][0]["node"], self.loop["id"])
        self.assertEqual(data["source_loops"][0]["call_context"], {"functions": [self.function["id"]], "sites": [None]})
        self.assertEqual(data["source_loops"][0]["typed_invariants"], self.contract["predicates"]["loop-invariant"])
        declarations = (project / "src/LoopRelations.antt").read_text()
        self.assertIn("(inputs memory : ℕ → ℕ)", declarations)
        self.assertIn("pub source_trace", declarations)
        self.assertIn("pub target_trace", declarations)
        self.assertNotIn("p1 < 2", declarations)
        self.assertTrue(require_current_inputs(self.report, *self.inputs, self.tools,
                                              loop_bounds=self.bounds, source_bound=2, **self.options))
        with self.assertRaisesRegex(VerificationError, "configuration"):
            require_current_inputs(self.report, *self.inputs, self.tools,
                                   loop_bounds={self.loop["id"]: 1}, source_bound=2, **self.options)

    def test_equal_insufficient_bounds_and_wrong_translation_reject(self):
        for name in ("equal-cutoffs", "wrong-body"):
            with self.subTest(name=name):
                ir = copy.deepcopy(self.ir)
                profile = ir["profiles"][0]
                function = next(f for f in profile["functions"] if f["id"] == self.function["id"])
                bound = 1 if name == "equal-cutoffs" else 2
                if name == "wrong-body":
                    loop = next(n for n in walk_nodes(function["body"]) if n["op"] == "while")
                    literal = next(n for n in walk_nodes(loop["body"]) if n["op"] == "literal" and n["value"] == 1)
                    literal["value"] = 3
                project = self.directory / name
                generate_loop(self.observation, ir, profile, function, self.contract, self.contracts, project,
                              self.tools.antt_root, bound=bound, loop_bounds={self.loop["id"]: bound})
                checked = self.tools.check(project)
                (project / "receipt.json").write_text(json.dumps(checked, indent=2))
                self.assertEqual(checked["status"], "unproved")
                self.assertEqual(checked["checks"]["elaboration"]["exit_code"], 1)
                log = (project / "antt.log").read_text()
                self.assertIn("NoProofFound", log)
                if name == "equal-cutoffs":
                    self.assertIn("source_no_cutoff", log)

    def test_actual_false_source_backedge_invariant_rejects(self):
        inputs, options = prepare_source(self.directory / "false-invariant-source")
        sidecar = inputs[0] / "src/cases.cc.contracts.hpp"
        original = sidecar.read_text()
        self.assertEqual(original.count("loop-invariant 0 : value <= 2"), 1)
        sidecar.write_text(original.replace("loop-invariant 0 : value <= 2", "loop-invariant 0 : value < 2"))
        for command in (["git", "-C", str(inputs[0]), "add", "."], ["git", "-C", str(inputs[0]),
                "-c", "user.name=Loop invariant fixture", "-c", "user.email=loop@example.invalid",
                "-c", "commit.gpgsign=false", "commit", "-qm", "Record actual false source invariant"]):
            subprocess.run(command, check=True, capture_output=True, timeout=60)
        ir, contracts, joined = source_inputs(*inputs, extension=extension(), **options)
        ast = capture(*inputs, **options)
        profile = ir["profiles"][0]
        function = next(f for f in profile["functions"] if f["qualified_name"] == "lifetime_fixture::loop_cleanup")
        observation = next(o for o in ast["profiles"][0]["observations"] if o["target_id"] == function["id"])
        loop = next(n for n in walk_nodes(function["body"]) if n["op"] == "while")
        project = self.directory / "false-invariant"
        generate_loop(observation, ir, profile, function, joined[profile["id"], function["id"]], contracts,
                      project, self.tools.antt_root, loop_bounds={loop["id"]: 2})
        checked = self.tools.check(project)
        (project / "receipt.json").write_text(json.dumps(checked, indent=2))
        self.assertEqual(checked["status"], "unproved")
        log = (project / "antt.log").read_text()
        self.assertIn("invariant_backedge", log)
        self.assertIn("NoProofFound", log)

    def test_shared_public_source_has_all_loop_roots_and_mir_remains_pending(self):
        strategy = LoopCorrespondenceStrategy(*self.inputs, loop_bounds=self.bounds, **self.options)
        project = self.directory / "shared-source"
        args = self.ir, self.profile["id"], self.function["id"], self.contract, self.contracts
        manifest = strategy.generate_source_contracts(*args, project, RATTLE, self.tools.antt_root)
        self.assertIn("obligations.ast_to_ir_context_0", manifest.source_contracts)
        self.assertIn("obligations.LoopRelations0.source_trace", manifest.source_contracts)
        self.assertIn("obligations.LoopRelations0.invariant_backedge", manifest.source_contracts)
        tools = ProofTools(RATTLE, ANTT, CORE, Path("/usr/local/bin/bazel"), timeout=120)
        checked = tools.check(project, manifest=manifest, proof_scope="source-contracts")
        (project / "receipt.json").write_text(json.dumps(checked, indent=2))
        for name, item in checked["checks"].items():
            self.assertEqual(item["status"], "unproved" if name == "ir_to_rattle_mir" else "checked", item)
