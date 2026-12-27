"""Actual checker component joins; these tests do not establish an executable."""

from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.executable.pilot import Target, assess_components, require_current_components
from cpp_contracts.executable.pilot import check as pilot
from cpp_contracts.inventory import inventory
from cpp_contracts.preservation import check as preservation
from cpp_contracts.verification import ProofTools, VerificationError
from cpp_contracts.verification import check as verification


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
        # Component bindings require a real source revision.
        subprocess.run(["git", "init", "-q", cls.root], check=True)
        subprocess.run(["git", "-C", cls.root, "add", "."], check=True)
        subprocess.run(["git", "-C", cls.root, "-c", "user.name=Pilot fixture",
                        "-c", "user.email=pilot@example.invalid", "commit", "--no-gpg-sign",
                        "-qm", "Record pilot source"], check=True)
        cls.inputs = (cls.root, cls.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
        cls.options = {"selected_profiles": ["c++23-dev"], "include_prefixes": ["src"]}
        cls.sidecar = cls.root / "src/probe.cc.contracts.hpp"
        cls.targets = cls.write_probe_contract(cls.inputs, **cls.options)
        cls.tools = ProofTools(RATTLE, ANTT, CORE, Path("/unused-bazel"), timeout=120)
        cls.output = cls.root / "build/pilot"
        cls.report = assess_components(*cls.inputs, cls.output, cls.tools,
                                       targets=cls.targets, **cls.options)

    @classmethod
    def write_probe_contract(cls, inputs, **options):
        report = inventory(*inputs, **options)
        if report["profiles"][0]["status"] != "inventoried":
            raise AssertionError(report)
        scaffold(report)
        entry = report["profiles"][0]["functions"][0]
        cls.sidecar.write_text(cls.sidecar.read_text().replace(
            "//@ status pending\n" + stub(entry)[0],
            "//@ status ready\n//@ requires true\n//@ ensures result == 16\n"
            "//@ throws false\n//@ modifies nothing\n" + stub(entry)[0]))
        return (Target("c++23-dev", entry["id"], "integration-probe"),)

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
        with (patch.object(pilot, "source_inputs", wraps=pilot.source_inputs) as source,
              patch.object(preservation, "source_inputs", wraps=preservation.source_inputs) as bridge):
            self.assertTrue(require_current_components(self.output, *self.inputs, self.tools,
                                                       targets=self.targets, **self.options))
            self.assertEqual((source.call_count, bridge.call_count), (1, 1))

    def test_default_scalar_freshness_shares_only_the_final_source_capture(self):
        profiles = self.root / "build/dev.json"
        data = json.loads(self.inputs[2].read_text())
        data.update(dialects=["c++23"], modes={"dev": data["modes"]["dev"]})
        profiles.write_text(json.dumps(data))
        inputs = self.root, self.database, profiles, self.inputs[3]
        self.addCleanup(self.sidecar.write_bytes, self.sidecar.read_bytes())
        self.sidecar.unlink()
        targets = self.write_probe_contract(inputs)
        output = self.root / "build/default-pilot"
        with (patch.object(pilot, "source_inputs", wraps=pilot.source_inputs) as source,
              patch.object(verification, "source_inputs", wraps=verification.source_inputs) as proof,
              patch.object(preservation, "source_inputs", wraps=preservation.source_inputs) as bridge,
              patch.object(preservation, "capture", wraps=preservation.capture) as ast):
            report = assess_components(*inputs, output, self.tools, targets=targets)
            self.assertEqual(report["outcome"], "unproved")
            self.assertEqual((source.call_count, proof.call_count, bridge.call_count, ast.call_count),
                             (0, 2, 3, 3))
            self.assertTrue(require_current_components(output, *inputs, self.tools, targets=targets))
            self.assertEqual((source.call_count, proof.call_count, bridge.call_count, ast.call_count),
                             (0, 2, 4, 4))

        lock = json.loads(inputs[3].read_text())
        changed_lock = self.root / "build/changed.lock.json"
        for field, value in (("rattle", None), ("antt", {}), ("rattle", "invalid"), ("rust_toolchain", None)):
            with self.subTest(field=field, value=value):
                changed = dict(lock)
                if value is None:
                    del changed[field]
                else:
                    changed[field] = value
                changed_lock.write_text(json.dumps(changed))
                with self.assertRaisesRegex(VerificationError, "toolchain lock"):
                    require_current_components(output, *inputs[:3], changed_lock, self.tools, targets=targets)

        # Build resources affect the source binding but not the independent AnTT tools.
        changed = replace(self.tools, build_resources=replace(self.tools.build_resources, jobs=1))
        with self.assertRaisesRegex(VerificationError, "pilot target differs"):
            require_current_components(output, *inputs, changed, targets=targets)

        original = self.sidecar.read_text()
        identity = ProofTools.identity

        def edit_during_lookup(tools, *args, **kwargs):
            result = identity(tools, *args, **kwargs)
            self.sidecar.write_text(original.replace("ensures result == 16", "ensures true"))
            return result

        with patch.object(ProofTools, "identity", edit_during_lookup), self.assertRaisesRegex(VerificationError, "stale"):
            require_current_components(output, *inputs, self.tools, targets=targets)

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
