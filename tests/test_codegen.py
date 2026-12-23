"""Parser/freshness regressions, not backend preservation proof fixtures."""

import copy
import json
from pathlib import Path
import re
import struct
import tempfile
import unittest

from cpp_contracts.executable.codegen.actions import (
    BackendError, action_graph, input_snapshot, mir_arguments, notes_arguments, sha256, verdict_action)
from cpp_contracts.verification.check import snapshot
from cpp_contracts.executable.codegen import EntryConfig, ObservableScalarStrategy
from cpp_contracts.executable.encoding import checksum


def graph_fixture():
    return {
        "targets": [{"id": "1", "label": "//:checked"}],
        "pathFragments": [{"id": "1", "label": "bin"},
            {"id": "2", "label": "checked.verdict", "parentId": "1"},
            {"id": "3", "label": "checked.theorem", "parentId": "1"},
            {"id": "4", "label": "logic"}],
        "artifacts": [{"id": "1", "pathFragmentId": "2"},
            {"id": "2", "pathFragmentId": "3"}, {"id": "3", "pathFragmentId": "4"}],
        "depSetOfFiles": [{"id": "1", "directArtifactIds": ["2"]},
            {"id": "2", "directArtifactIds": ["3"], "transitiveDepSetIds": ["1"]}],
        "actions": [{"mnemonic": "RattleVerdict", "targetId": "1", "outputIds": ["1"],
            "arguments": ["tool", "verdict", "--output", "bin/checked.verdict", "--no-fallback", "-O3", "--whole-program", "bin/checked.theorem"],
            "inputDepSetIds": ["2"], "environmentVariables": [{"key": "MALLOC_CONF", "value": "test"}]}]}


class CodegenActionsTests(unittest.TestCase):
    def test_entry_has_only_explicit_machine_domain_values(self):
        for arguments in ([41], (True,), (-1,), ("41",)):
            with self.subTest(arguments=arguments), self.assertRaises(ValueError):
                EntryConfig(arguments)
        strategy = ObservableScalarStrategy(EntryConfig((41,)))
        other = ObservableScalarStrategy(EntryConfig((42,)))
        self.assertNotEqual(strategy.identity(), other.identity())

    def test_graph_preserves_actual_preset_and_transitive_inputs(self):
        action = verdict_action(action_graph("INFO: capture\n" + json.dumps(graph_fixture())))
        self.assertEqual(action["inputs"], ["bin/checked.theorem", "logic"])
        self.assertEqual(action["environment"], {"MALLOC_CONF": "test"})
        original = copy.deepcopy(action)
        command = mir_arguments(action, "/tmp/fresh-codegen-mir")
        self.assertEqual(command[-1], "--mir")
        for flag in ("-O3", "--whole-program", "--no-fallback"):
            self.assertIn(flag, command)
        self.assertEqual(command[3], "/tmp/fresh-codegen-mir")
        self.assertEqual(action, original)
        notes = notes_arguments(action, "/tmp/fresh-codegen-elf")
        self.assertEqual(notes.count("--notes"), 1)
        self.assertNotIn("--mir", notes)
        self.assertEqual(notes[3], "/tmp/fresh-codegen-elf")
        self.assertEqual(action, original)

    def test_partial_and_foreign_verdicts_are_rejected(self):
        for flag in ("--unproved", "--image", "--axiom", "--trial", "--only", "--sliced"):
            with self.subTest(flag=flag):
                graph = graph_fixture()
                graph["actions"][0]["arguments"].append(flag)
                with self.assertRaises(BackendError):
                    verdict_action(graph)

    def test_missing_ambiguous_or_cyclic_graph_is_rejected(self):
        graph = graph_fixture()
        graph["actions"].append(copy.deepcopy(graph["actions"][0]))
        with self.assertRaises(BackendError):
            verdict_action(graph)
        graph = graph_fixture()
        graph["depSetOfFiles"][0]["transitiveDepSetIds"] = ["2"]
        with self.assertRaises(BackendError):
            verdict_action(graph)
        graph = graph_fixture()
        graph["pathFragments"][0]["parentId"] = "2"
        with self.assertRaises(BackendError):
            verdict_action(graph)
        for text in ("no graph", "{}"):
            with self.assertRaises(BackendError):
                verdict_action(action_graph(text))

    def test_mir_capture_cannot_replace_an_existing_mir_action(self):
        action = verdict_action(graph_fixture())
        action["arguments"].append("--mir")
        with self.assertRaises(BackendError):
            mir_arguments(action, "/tmp/new-mir")

    def test_directory_inputs_and_external_symlinks_remain_bound(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            execution = root / "execution"
            execution.mkdir()
            (execution / "bin").mkdir()
            (execution / "bin/checked.theorem").write_text("retained theorem bytes, no proof claim")
            external = root / "external-logic"
            external.mkdir()
            (external / "model.antt").write_text("first")
            (execution / "logic").symlink_to(external, target_is_directory=True)
            action = verdict_action(graph_fixture())
            before = input_snapshot(execution, action)
            self.assertEqual(before["logic"]["resolved"], str(external))
            (external / "model.antt").write_text("second")
            self.assertNotEqual(before, input_snapshot(execution, action))
            changed = input_snapshot(execution, action)
            (external / "new.antt").write_text("new imported model")
            self.assertNotEqual(changed, input_snapshot(execution, action))
