"""Typed input/freshness tests with synthetic files, never proof evidence."""

from dataclasses import replace
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.executable.composition import CompositionError
from cpp_contracts.executable.composition.selected import (
    Scalar, SelectedAbi, prepare_selected_composition, revalidate_selected,
    selected_signatures,
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class SelectedCompositionTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.project = self.root / "project"
        self.project.mkdir()
        inputs = {"leaf/src/lib.rt": "pub fn verified(p0: u32) -> u32 { p0 }\n",
                  "bridge/src/lib.rt": "pub fn forward(p0: u32) -> u32 { leaf::verified(p0) }\n",
                  "src/main.rt": "fn main() -> u8 { 0u8 }\n"}
        inputs.update({"stimulus-" + str(i): "synthetic input\n" for i in range(11)})
        for name, text in inputs.items():
            path = self.project / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        self.source = self.root / "source"
        self.source.mkdir()
        (self.source / "input").write_text("synthetic source binding\n")
        materialized = {"source_project": str(self.source), "source_binding": {}, "source_manifest": {},
                        "generated_inputs": {name: digest(self.project / name) for name in inputs},
                        "observed_inputs": {"input": digest(self.source / "input")}}
        (self.project / "materialization.json").write_text(json.dumps(materialized))
        self.execution = self.root / "execution"
        self.execution.mkdir()
        bodies = ["runtime/" + name + ".rtb" for name in
                  ("core", "os", "access", "global", "alloc", "heap", "std", "leaf", "bridge", "calls")]
        for name in bodies:
            path = self.execution / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("synthetic MIR input " + name)
        action = {"mnemonic": "RattleVerdict", "targetId": 1,
                  "arguments": ["rattle", "verdict", *[word for name in bodies for word in ("--bodies", name)]]}
        self.run = self.root / "run"
        self.run.mkdir()
        (self.run / "actions.json").write_text(json.dumps({"targets": [{"id": 1, "label": "//:calls"}], "actions": [action]}))
        artifacts = {}
        for name in ("calls", "calls.verdict", "calls.theorem", "calls.mir"):
            path = self.run / name
            path.write_text("synthetic artifact bytes")
            artifacts[name] = {"path": str(path), "sha256": digest(path)}
        receipt = {"materialization": str(self.project / "materialization.json"),
                   "selected_verdict_action": action, "execution_root": str(self.execution), "artifacts": artifacts}
        (self.run / "status.json").write_text(json.dumps(receipt))
        statement = self.root / "Program.statement.txt"
        statement.write_text('"Program.theorem" : "RattleGuarantees.Verified.IsVerified" '
                             '"RattleLanguage.Target.x86_64" "Quoted-calls.code" '
                             '"Quoted-bridge.code" "Quoted-leaf.code" (\\nat 1) '
                             '("Rattle-calls-contracts.main-guarantee")\n')
        self.audit = self.root / "audit.json"
        self.audit.write_text(json.dumps({"selected_roots": [{"name": "Program.theorem", "statement_file": str(statement),
                                                              "statement_sha256": digest(statement)}]}))
        self.models = self.root / "models"
        self.models.mkdir()
        path = self.models / "rattle/compiler/backend/object/specs/Object.antt"
        path.parent.mkdir(parents=True)
        path.write_text("-- model freshness stimulus\n")
        for argv in (["init", "-q"], ["add", "."], ["-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                     "-c", "commit.gpgsign=false", "commit", "-qm", "fixture"]):
            subprocess.run(["git", "-C", str(self.models), *argv], check=True, capture_output=True)
        revision = subprocess.check_output(["git", "-C", str(self.models), "rev-parse", "HEAD"], text=True).strip()
        # Let a synthetic clean repository exercise freshness. No resulting
        # report can say proved, and no mathematical checker is mocked.
        self.patched_revision = patch("cpp_contracts.executable.composition.selected.RATTLE_REVISION", revision)
        self.patched_revision.start()
        self.addCleanup(self.patched_revision.stop)
        self.arguments = dict(positive_run=self.run, kernel_audit=self.audit, rattle_root=self.models)

    def prepare(self):
        return prepare_selected_composition(**self.arguments, directory=self.root / "assessment")

    def test_typed_route_rejects_changed_widths_and_extra_internal_function(self):
        for text in ("pub fn verified(p0: u64) -> u32 { 0u32 }\n",
                     "pub fn verified(p0: u32) -> u32 { p0 }\nfn missing() -> u32 { 0u32 }\n"):
            (self.project / "leaf/src/lib.rt").write_text(text)
            with self.assertRaises(CompositionError):
                selected_signatures(self.project)
        with self.assertRaises(CompositionError):
            Scalar(True)

    def test_preparation_exposes_conditional_edges_and_never_promotes_status(self):
        report = self.prepare()
        self.assertEqual(report["applicability"], "conditional")
        self.assertEqual(report["outcome"], "unproved")
        self.assertEqual(report["checked_model_theorems"], [])
        self.assertTrue(revalidate_selected(report, **self.arguments)["current"])
        report["outcome"] = "proved"
        self.assertEqual(revalidate_selected(report, **self.arguments)["outcome"], "unproved")
        self.assertTrue(any("CanLink" in edge for edge in report["conditional_edges"]))

    def test_saved_report_round_trip_preserves_freshness_and_rejects_changes(self):
        report = self.prepare()
        saved = json.loads((self.root / "assessment/report.json").read_text())
        self.assertEqual(report, saved)
        self.assertEqual(saved["inputs"]["signatures"], {
            "leaf": {"parameters": [{"bits": 32}], "result": {"bits": 32}},
            "bridge": {"parameters": [{"bits": 32}], "result": {"bits": 32}},
            "main": {"parameters": [], "result": {"bits": 8}},
        })
        self.assertTrue(revalidate_selected(saved, **self.arguments)["current"])
        self.assertFalse(revalidate_selected(saved, **self.arguments,
                                            abi=replace(SelectedAbi(), stack_pointer_mod_16=0))["current"])
        saved["inputs"]["signatures"]["leaf"]["parameters"][0]["bits"] = 8
        self.assertFalse(revalidate_selected(saved, **self.arguments)["current"])

    def test_actual_runtime_bytes_link_order_abi_and_external_model_invalidate(self):
        report = self.prepare()
        runtime = self.execution / "runtime/core.rtb"
        original = runtime.read_bytes()
        runtime.write_bytes(original + b"changed")
        self.assertFalse(revalidate_selected(report, **self.arguments)["current"])
        runtime.write_bytes(original)
        self.assertFalse(revalidate_selected(report, **self.arguments,
                                           abi=replace(SelectedAbi(), stack_pointer_mod_16=0))["current"])
        external = self.root / "external.antt"
        external.write_text("-- explicit extra model\n")
        self.assertFalse(revalidate_selected(report, **self.arguments,
                                           external_models={"extra": external})["current"])
        graph_path = self.run / "actions.json"
        graph = json.loads(graph_path.read_text())
        graph["actions"][0]["arguments"][3], graph["actions"][0]["arguments"][5] = (
            graph["actions"][0]["arguments"][5], graph["actions"][0]["arguments"][3])
        graph_path.write_text(json.dumps(graph))
        self.assertFalse(revalidate_selected(report, **self.arguments)["current"])

    def test_object_and_assembler_model_sources_are_in_freshness_scope(self):
        report = self.prepare()
        path = self.models / "rattle/compiler/backend/x86/assembler/specs/Extra.antt"
        path.parent.mkdir(parents=True)
        path.write_text("-- newly added ABI support model\n")
        self.assertFalse(revalidate_selected(report, **self.arguments)["current"])


if __name__ == "__main__":
    unittest.main()
