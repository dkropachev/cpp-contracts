"""Actual checker component joins; these tests do not establish an executable."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.executable.pilot import Target, assess_components, require_current_components
from cpp_contracts.inventory import inventory
from cpp_contracts.verification import ProofTools, VerificationError


ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).resolve().parents[1] / "environment"))
RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "requires actual pinned AnTT and both kernels")
class PilotTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.root = Path(retained).resolve() / "source"
        else:
            cls.temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.temporary.cleanup)
            cls.root = Path(cls.temporary.name) / "source"
        (cls.root / "src").mkdir(parents=True)
        cls.source = cls.root / "src/probe.cc"
        cls.source.write_text("unsigned probe() { return 16; }\n")
        cls.database = cls.root / "compile_commands.json"
        cls.database.write_text(json.dumps([{"directory": str(cls.root), "file": "src/probe.cc",
                                             "arguments": ["clang++", "-c", "src/probe.cc"]}]))
        cls.inputs = (cls.root, cls.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
        cls.options = {"selected_profiles": ["c++23-dev"], "include_prefixes": ["src"]}
        original = inventory(*cls.inputs, **cls.options)
        cls.assert_inventory(original)
        scaffold(original)
        entry = original["profiles"][0]["functions"][0]
        cls.sidecar = cls.root / "src/probe.cc.contracts.hpp"
        cls.sidecar.write_text(cls.sidecar.read_text().replace(
            "//@ status pending\n" + stub(entry)[0],
            "//@ status ready\n//@ requires true\n//@ ensures result == 16\n"
            "//@ throws false\n//@ modifies nothing\n" + stub(entry)[0]))
        for args in (["init", "-q"], ["add", "."],
                     ["-c", "commit.gpgsign=false", "-c", "user.name=PilotFixture",
                      "-c", "user.email=pilot@example.invalid", "commit", "-qm", "Record pilot fixture"]):
            subprocess.run(["git", "-C", str(cls.root), *args], check=True, timeout=30)
        cls.targets = (Target("c++23-dev", entry["id"], "integration-probe"),)
        cls.tools = ProofTools(RATTLE, ANTT, CORE, Path("/unused-bazel"), timeout=120)
        cls.output = cls.root / "build/pilot"
        cls.report = assess_components(*cls.inputs, cls.output, cls.tools,
                                       targets=cls.targets, **cls.options)

    @classmethod
    def assert_inventory(cls, report):
        if report["profiles"][0]["status"] != "inventoried":
            raise AssertionError(report)

    def test_real_component_proofs_preserve_unproved_executable_scope(self):
        report = self.report
        self.assertEqual(report["outcome"], "unproved")
        self.assertIsNone(report["executable"])
        target = report["targets"][0]
        self.assertEqual(target["source_contract"]["source_contract"]["exit_code"], 0)
        core = target["source_contract"]["source_contract_kernel"]
        self.assertEqual(core["exit_code"], 0)
        self.assertIn("axioms: none", Path(core["log"]).read_text())
        self.assertEqual(target["source_contract"]["ir_to_rattle_mir"]["status"], "unproved")
        self.assertTrue(target["ast_model_to_ir"])
        for relation in target["ast_model_to_ir"]:
            self.assertEqual(relation["status"], "checked")
            self.assertEqual(relation["checks"]["both_kernels"]["exit_code"], 0)
        self.assertEqual(sum(p["status"] == "unexamined" for p in report["profiles"]), 5)
        manifest = json.loads((self.output / "run.json").read_text())
        self.assertEqual((manifest["state"], manifest["exit_code"]), ("completed", 1))
        self.assertTrue(require_current_components(self.output, *self.inputs, self.tools, targets=self.targets, **self.options))

    def test_relabelled_or_rehashed_component_join_cannot_replace_selected_evidence(self):
        other = (Target("c++23-dev", self.targets[0].target_id, "stateful-pilot"),)
        with self.assertRaisesRegex(VerificationError, "selection"):
            require_current_components(self.output, *self.inputs, self.tools, targets=other, **self.options)
        record, manifest = self.output / "pilot.json", self.output / "run.json"
        original, run = record.read_bytes(), manifest.read_bytes()
        try:
            for change in (lambda r: r.update(pending_edges=[]),
                           lambda r: r["targets"][0].update(executable_outcome="proved"),
                           lambda r: r["targets"][0].update(ast_model_to_ir=[]),
                           lambda r: r.update(external_assumptions=["substituted"])):
                data = json.loads(original)
                change(data)
                record.write_text(json.dumps(data))
                updated = json.loads(run)
                updated["artifacts"]["pilot.json"] = hashlib.sha256(record.read_bytes()).hexdigest()
                manifest.write_text(json.dumps(updated))
                with self.assertRaisesRegex(VerificationError, "selection"):
                    require_current_components(self.output, *self.inputs, self.tools, targets=self.targets, **self.options)
        finally:
            record.write_bytes(original)
            manifest.write_bytes(run)

    def test_wrong_source_contract_is_checked_refusal_not_executable_violation(self):
        original = self.sidecar.read_text()
        try:
            self.sidecar.write_text(original.replace("ensures result == 16", "ensures result == 17"))
            wrong = assess_components(*self.inputs, self.root / "build/wrong-contract", self.tools,
                                      targets=self.targets, **self.options)
            check = wrong["targets"][0]["source_contract"]["source_contract"]
            self.assertEqual((check["status"], check["exit_code"]), ("unproved", 1))
            self.assertEqual(wrong["outcome"], "unproved")
            self.assertIsNone(wrong["executable"])
        finally:
            self.sidecar.write_text(original)

    def test_changed_source_contract_context_and_retained_theorem_invalidate(self):
        theorem = next((self.output / "source-preservation").glob("*/src/Lib.antt"))
        for path, transform in (
            (self.source, lambda s: s.replace("16", "17")),
            (self.sidecar, lambda s: s.replace("ensures result == 16", "ensures true")),
            (self.database, lambda s: s.replace('"-c"', '"-DCHANGED=1", "-c"')),
            (theorem, lambda s: s + "\n-- changed retained theorem\n"),
        ):
            with self.subTest(path=path):
                original = path.read_text()
                try:
                    path.write_text(transform(original))
                    with self.assertRaises(VerificationError):
                        require_current_components(self.output, *self.inputs, self.tools, targets=self.targets, **self.options)
                finally:
                    path.write_text(original)

    def test_existing_outputs_and_unexamined_targets_do_not_reuse_success(self):
        with self.assertRaises((ValueError, FileExistsError)):
            assess_components(*self.inputs, self.output, self.tools, targets=self.targets, **self.options)
        with self.assertRaises(VerificationError):
            assess_components(*self.inputs, self.root / "build/unexamined", self.tools,
                              targets=(Target("c++26-release", self.targets[0].target_id, "integration-probe"),),
                              **self.options)
        manifest = json.loads((self.root / "build/unexamined/run.json").read_text())
        self.assertEqual(manifest["state"], "tool-error")
        self.assertFalse((self.root / "build/unexamined/pilot.json").exists())


if __name__ == "__main__":
    unittest.main()
