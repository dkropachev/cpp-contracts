"""Actual source/operand checks and semantic/context mismatch rejection."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.inventory import inventory
from cpp_contracts.preservation.check import AnTTTools
from cpp_contracts.preservation.operand import assess_scalar_operand, require_current_scalar_operand_inputs
from cpp_contracts.verification import ProofTools
from cpp_contracts.verification.check import VerificationError, provenance, source_inputs
from cpp_contracts.verification.strategy import ScalarStrategy


RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/opt/rattle/rattle/build/cargo/release/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "actual pinned AnTT and both kernels required")
class ScalarOperandTests(unittest.TestCase):
    def setUp(self):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            self.root = Path(retained).resolve() / self._testMethodName
            self.root.mkdir(parents=True, exist_ok=False)
        else:
            temporary = tempfile.TemporaryDirectory()
            self.addCleanup(temporary.cleanup)
            self.root = Path(temporary.name)
        self.source = self.root / "source"
        self.source.mkdir()
        (self.source / "observable.cc").write_text("unsigned observable(unsigned x) { return x + 1u; }\n")
        self.database = self.source / "compile_commands.json"
        self.database.write_text(json.dumps([{"directory": str(self.source), "file": "observable.cc",
            "arguments": ["clang++", "-c", "observable.cc"]}]))
        self.inputs = self.source, self.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json"
        self.options = {"selected_profiles": ["c++23-dev"], "include_prefixes": ["."]}
        inv = inventory(*self.inputs, **self.options)
        scaffold(inv)
        function, = inv["profiles"][0]["functions"]
        sidecar = self.source / "observable.cc.contracts.hpp"
        sidecar.write_text(sidecar.read_text().replace("//@ status pending\n" + stub(function)[0],
            "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing\n" + stub(function)[0]))
        for command in (["git", "init", "-q", str(self.source)], ["git", "-C", str(self.source), "add", "."],
                ["git", "-C", str(self.source), "-c", "user.name=Source operand test", "-c", "user.email=operand@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "-qm", "Retain original source context"]):
            subprocess.run(command, check=True, capture_output=True, timeout=60)
        ir, contracts, joined = source_inputs(*self.inputs, **self.options)
        self.function, = ir["profiles"][0]["functions"]
        self.contract = joined["c++23-dev", self.function["id"]]
        self.tools = AnTTTools(RATTLE.parent / "antt", ANTT, CORE)
        strategy = ScalarStrategy()
        project = self.root / "original"
        strategy.generate(ir, "c++23-dev", self.function["id"], self.contract, contracts, project, RATTLE, self.tools.antt_root)
        original_ir = self.root / "original-ir.json"
        original_ir.write_text(json.dumps(ir, indent=2))
        identity = ProofTools(RATTLE, ANTT, CORE, Path("/usr/local/bin/bazel")).identity(
            json.loads(self.inputs[-1].read_text()), proof_scope="source-contracts")
        binding = provenance(ir, ir["profiles"][0], self.function, self.contract, contracts, identity, strategy=strategy)
        original_binding = project / "binding.json"
        original_binding.write_text(json.dumps(binding, indent=2))
        self.join_options = {"operand_directory": project / "specs", "operand_namespace": "Rattle.checked.specs",
            "original_ir": original_ir, "original_binding": original_binding,
            "profile_id": "c++23-dev", "target_id": self.function["id"]}

    def test_actual_imported_operand_and_every_kernel_root(self):
        report = assess_scalar_operand(*self.inputs, self.root / "assessment", self.tools, **self.join_options, **self.options)
        self.assertEqual(report["outcome"], "unproved")
        self.assertEqual(len(report["source_assessment"]["profiles"][0]["functions"]), 1)
        for relation in report["relations"]:
            self.assertEqual(relation["status"], "checked", relation)
            self.assertEqual(len(relation["checks"]), 4)
            for name, check in relation["checks"].items():
                self.assertEqual(check["exit_code"], 0)
                if name != "elaboration":
                    self.assertIn("axioms: none", Path(check["log"]).read_text())
            lib = (Path(relation["project"]) / "src/Lib.antt").read_text()
            self.assertIn("ast_to_operand : (p0 : ℕ) → p0 < 4294967296", lib)
            self.assertIn("≡ actual_operand_source p0", lib)
        self.assertTrue(require_current_scalar_operand_inputs(report, *self.inputs, self.tools, **self.options))
        imported = Path(report["relations"][0]["imported_package"]) / "src/checked/specs/Lib.antt"
        original = imported.read_bytes()
        try:
            imported.write_bytes(original.replace(b"(literal 1)", b"(literal 2)"))
            with self.assertRaisesRegex(VerificationError, "stale"):
                require_current_scalar_operand_inputs(report, *self.inputs, self.tools, **self.options)
        finally:
            imported.write_bytes(original)
        self.assertTrue(require_current_scalar_operand_inputs(report, *self.inputs, self.tools, **self.options))

    def test_wrong_actual_leaf_fails_semantic_relation(self):
        wrong = self.root / "wrong-operand"
        shutil.copytree(self.join_options["operand_directory"], wrong)
        lib = wrong / "Lib.antt"
        self.assertEqual(lib.read_text().count("(literal 1)"), 1)
        lib.write_text(lib.read_text().replace("(literal 1)", "(literal 2)"))
        options = {**self.join_options, "operand_directory": wrong}
        report = assess_scalar_operand(*self.inputs, self.root / "assessment", self.tools, **options, **self.options)
        self.assertEqual(report["outcome"], "unproved")
        for relation in report["relations"]:
            self.assertEqual(relation["status"], "unproved")
            log = Path(relation["checks"]["elaboration"]["log"]).read_text()
            self.assertIn("TypeMismatch", log)
            self.assertIn("(p0 + 2)", log)
            self.assertNotIn("Parse:", log)

    def test_changed_observing_command_rejects_original_context(self):
        before, before_contracts, _ = source_inputs(*self.inputs, **self.options)
        command = json.loads(self.database.read_text())
        command[0]["arguments"].insert(1, "-DSOURCE_OPERAND_CONTEXT=1")
        self.database.write_text(json.dumps(command))
        # Refresh this test's adjacent binding through the actual inventory;
        # predicates and source body stay identical. A stale-sidecar lint error
        # must not substitute for checking the original operand context.
        sidecar = self.source / "observable.cc.contracts.hpp"
        sidecar.unlink()
        current_inventory = inventory(*self.inputs, **self.options)
        scaffold(current_inventory)
        function, = current_inventory["profiles"][0]["functions"]
        sidecar.write_text(sidecar.read_text().replace("//@ status pending\n" + stub(function)[0],
            "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing\n" + stub(function)[0]))
        after, after_contracts, _ = source_inputs(*self.inputs, **self.options)
        self.assertEqual(before_contracts["contracts"][0]["predicates"], after_contracts["contracts"][0]["predicates"])
        self.assertEqual(before["profiles"][0]["functions"][0]["body"], after["profiles"][0]["functions"][0]["body"])
        self.assertNotEqual(before["profiles"][0]["input_fingerprint"], after["profiles"][0]["input_fingerprint"])
        with self.assertRaisesRegex(VerificationError, "observing context differs"):
            assess_scalar_operand(*self.inputs, self.root / "assessment", self.tools, **self.join_options, **self.options)
