"""Actual selected source maps and stale-input refusal, without proof jobs."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.executable.pilot import (Target, assess_source_scope, require_current_source_scope,
                                           check_composition_inputs)
from cpp_contracts.inventory import inventory
from cpp_contracts.verification import VerificationError


class PilotScopeTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / "src").mkdir()
        self.header = self.root / "support.hh"
        self.header.write_text("inline unsigned plus(unsigned n) { return n + 2u; }\n")
        (self.root / "src/entry.cc").write_text('#include "../support.hh"\nunsigned entry(unsigned n) { return plus(n); }\n')
        database = self.root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(self.root), "file": "src/entry.cc",
                                         "arguments": ["clang++", "-c", "src/entry.cc"]}]))
        environment = Path(__file__).resolve().parents[1] / "environment"
        self.inputs = self.root, database, environment / "profiles.json", environment / "toolchain.lock.json"
        self.options = {"selected_profiles": ["c++23-dev"], "include_prefixes": ["src"]}
        original = inventory(*self.inputs, **self.options)
        self.assertEqual(original["profiles"][0]["status"], "inventoried", original)
        self.entry, = original["profiles"][0]["functions"]
        self.selected = tuple(sorted({r["id"] for r in self.entry["references"]}))
        self.assertEqual(len(self.selected), 1)
        scaffold(original)
        self.sidecar = self.root / "src/entry.cc.contracts.hpp"
        declaration = stub(self.entry)[0]
        self.sidecar.write_text(self.sidecar.read_text().replace("//@ status pending\n" + declaration,
            "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing\n" + declaration))
        self.targets = (Target("c++23-dev", self.entry["id"], "stateful-pilot"),)

    def test_explicit_supporting_source_is_retained_without_a_proof_claim(self):
        output = self.root / "build/scope"
        report = assess_source_scope(*self.inputs, output, targets=self.targets,
                                     selected_definitions=self.selected, **self.options)
        self.assertEqual(report["outcome"], "unproved")
        self.assertEqual(report["checked_theorems"], [])
        self.assertIsNone(report["executable"])
        target, = report["targets"]
        self.assertEqual({f["id"] for f in target["observed_definitions"]},
                         {self.entry["id"], *self.selected})
        self.assertEqual(target["unselected_references"], [])
        self.assertEqual(target["contract"]["status"], "ready")
        self.assertEqual(json.loads((output / "run.json").read_text())["exit_code"], 1)
        self.assertTrue(require_current_source_scope(output, *self.inputs, targets=self.targets,
            selected_definitions=self.selected, **self.options))
        with self.assertRaises(VerificationError):
            require_current_source_scope(output, *self.inputs, targets=self.targets, **self.options)
        for path, change in (
            (self.root / "src/entry.cc", lambda s: s.replace("plus(n)", "plus(n) + 1u")),
            (self.header, lambda s: s.replace("2u", "3u")),
            (self.sidecar, lambda s: s.replace("ensures true", "ensures false")),
            (self.inputs[1], lambda s: s.replace('"-c"', '"-DCHANGED=1", "-c"')),
        ):
            with self.subTest(path=path):
                original = path.read_text()
                try:
                    path.write_text(change(original))
                    with self.assertRaises(VerificationError):
                        require_current_source_scope(output, *self.inputs, targets=self.targets,
                            selected_definitions=self.selected, **self.options)
                finally:
                    path.write_text(original)
        self.assertTrue(require_current_source_scope(output, *self.inputs, targets=self.targets,
            selected_definitions=self.selected, **self.options))

    def test_rehashed_artifacts_and_relabelled_selection_do_not_replace_actual_inputs(self):
        output = self.root / "build/replay"
        assess_source_scope(*self.inputs, output, targets=self.targets, **self.options)
        other = (Target("c++23-dev", self.entry["id"], "integration-probe"),)
        with self.assertRaises(VerificationError):
            require_current_source_scope(output, *self.inputs, targets=other, **self.options)
        manifest = output / "run.json"
        original = manifest.read_bytes()
        for name, field, replacement in (
            ("input-ir.json", "profiles", []),
            ("input-contracts.json", "profiles", []),
            ("scope.json", "pending_edges", []),
            ("scope.json", "progress", "proved"),
            ("scope.json", "trusted_components", ["substituted"]),
        ):
            with self.subTest(name=name, field=field):
                path = output / name
                data = path.read_bytes()
                path.write_text(json.dumps({**json.loads(data), field: replacement}))
                updated = json.loads(original)
                updated["artifacts"][name] = hashlib.sha256(path.read_bytes()).hexdigest()
                manifest.write_text(json.dumps(updated))
                with self.assertRaisesRegex(VerificationError, name):
                    require_current_source_scope(output, *self.inputs, targets=self.targets, **self.options)
                path.write_bytes(data)
                manifest.write_bytes(original)

    def test_missing_support_is_unselected_instead_of_an_assumed_callee(self):
        report = assess_source_scope(*self.inputs, self.root / "build/missing", targets=self.targets, **self.options)
        target, = report["targets"]
        self.assertEqual({r["id"] for r in target["unselected_references"]}, set(self.selected))
        self.assertEqual(target["function"]["closure_status"], "incomplete")
        self.assertEqual(report["checked_theorems"], [])

    def test_unexamined_target_has_no_completed_source_map(self):
        output = self.root / "build/unexamined"
        with self.assertRaises(VerificationError):
            assess_source_scope(*self.inputs, output, targets=(Target("c++26-release", self.entry["id"], "stateful-pilot"),),
                                **self.options)
        self.assertEqual(json.loads((output / "run.json").read_text())["state"], "tool-error")
        self.assertFalse((output / "scope.json").exists())


class PilotCompositionPolicyTests(unittest.TestCase):
    def test_another_source_target_cannot_supply_the_pilot_relation(self):
        # Even an asserted top-level proved status cannot rename a source edge.
        report = {"outcome": "proved", "components": {"source_operand": {"source_binding": {
            "profile_id": "c++23-dev", "target_id": "clang:" + "a" * 64}}}}
        target = Target("c++23-dev", "clang:" + "b" * 64, "stateful-pilot")
        check = check_composition_inputs(report, target=target)
        self.assertFalse(check["current"])
        self.assertEqual(check["outcome"], "unproved")
        self.assertIsNone(check["executable"])


if __name__ == "__main__":
    unittest.main()
