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
from cpp_contracts.executable.codegen.certificate import prepare_compilation_certificate
from cpp_contracts.executable.encoding import checksum
from cpp_contracts.executable.codegen.mir import mir_envelope, mir_interface_goal, reify_mir_function, scalar_arithmetic_goal, scalar_call_sources


class LiteralMirInterfaceTests(unittest.TestCase):
    """Untrusted span extraction, not full-file or Program proof fixtures."""

    @staticmethod
    def envelope(function_id=123, copies=1, terms=b"\x00"):
        # Nongeneric []→u8; one packed u32 variable uses encoded count2.
        payload = bytes([0]) + terms + bytes([0, 6, 0, 2, 2, 0, 0, 0, 6, 2, 0, 0])
        named = (function_id.to_bytes(8, "little") + bytes([4]) + b"main"
                 + len(payload).to_bytes(4, "little") + payload)
        return (bytes([128, 0, 0, 0]) + function_id.to_bytes(8, "little")
                + bytes([1, copies]) + named * copies + bytes(10))

    def test_raw_count_and_canonical_header_use_exact_pinned_conventions(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.mir"
            path.write_bytes(self.envelope())
            candidate = reify_mir_function(path, function_id=123)
            self.assertEqual(candidate["variables"], ["Ty.Int IntTy.U32"])
            self.assertEqual(candidate["body_count"], 0)
            self.assertEqual(candidate["interface_bytes"], [8, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0])
            goal = mir_interface_goal(candidate, expected_id=123)
            self.assertIn("selected.result ≡ Ty.Int IntTy.U8", goal)
            self.assertIn("format.read item_bytes ≡ some (selected, [])", goal)
            self.assertEqual(candidate["status"], "unproved")

    def test_duplicate_truncated_and_oversized_selected_spans_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.mir"
            for data, limit in ((self.envelope(copies=2), 65536),
                                (self.envelope()[:25], 65536),
                                (self.envelope(), 10)):
                path.write_bytes(data)
                with self.subTest(length=len(data), limit=limit), self.assertRaises(BackendError):
                    reify_mir_function(path, function_id=123, max_span=limit)

    def test_other_file_bytes_do_not_become_proved_membership(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.mir"
            data = bytearray(self.envelope())
            path.write_bytes(data)
            before = reify_mir_function(path, function_id=123)
            data[-1] = 255
            path.write_bytes(data)
            after = reify_mir_function(path, function_id=123)
            self.assertNotEqual(before["sha256"], after["sha256"])
            self.assertEqual(before["named_bytes"], after["named_bytes"])
            self.assertEqual(after["status"], "unproved")
            goal = mir_interface_goal(after, expected_id=124)
            self.assertIn("named.id ≡ 124", goal)
            self.assertIn("id = 123;", goal)

    def test_type_terms_are_retained_and_unsupported_terms_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.mir"
            raw_terms = bytes([2, 3, 0, 0, 0, 0, 6, 2])
            path.write_bytes(self.envelope(terms=raw_terms))
            candidate = reify_mir_function(path, function_id=123)
            self.assertEqual(candidate["generic_parameter_count"], 0)
            self.assertEqual(candidate["terms"], ["Term.«Type» (Ty.Int IntTy.U32)"])
            self.assertIn(raw_terms, bytes(candidate["interface_bytes"]))
            goal = scalar_arithmetic_goal(candidate, expected_id=123)
            self.assertIn("terms = [ Term.«Type» (Ty.Int IntTy.U32) ]", goal)
            self.assertIn("generics.terms ≡ [ type_term (int u32) ]", goal)
            path.write_bytes(self.envelope(terms=raw_terms[:5] + bytes([1, 6, 2])))
            with self.assertRaises(BackendError):
                reify_mir_function(path, function_id=123)
            data = bytearray(self.envelope())
            path.write_bytes(data)
            before = reify_mir_function(path, function_id=123)
            data[before["item_offset"] + 4] = 1
            path.write_bytes(data)
            with self.assertRaises(BackendError):
                reify_mir_function(path, function_id=123)

    def test_semantic_expected_operands_are_independent_of_candidates(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.mir"
            path.write_bytes(self.envelope())
            candidate = reify_mir_function(path, function_id=123)
            kwargs = dict(caller_id=123, callee_id=456, arithmetic_id=789,
                          argument=41, increment=1)
            sources = scalar_call_sources(candidate, candidate, **kwargs)
            self.assertEqual(set(sources), {"Interface.antt", "Callee.antt", "Semantic.antt"})
            self.assertIn("named.id ≡ 456", sources["Callee.antt"])
            self.assertIn("function 456 []", sources["Semantic.antt"])
            self.assertIn("constant (int u32) 41", sources["Semantic.antt"])
            changed = scalar_call_sources(candidate, candidate, **dict(kwargs, argument=40))
            self.assertEqual(sources["Interface.antt"], changed["Interface.antt"])
            self.assertEqual(sources["Callee.antt"], changed["Callee.antt"])
            self.assertNotEqual(sources["Semantic.antt"], changed["Semantic.antt"])
            for field, bad in (("argument", 2**32), ("increment", -1),
                               ("arithmetic_id", True), ("caller_id", 2**64)):
                with self.subTest(field=field), self.assertRaises(BackendError):
                    scalar_call_sources(candidate, candidate, **dict(kwargs, **{field: bad}))


class CertificateBindingTests(unittest.TestCase):
    """Artifact reification tests, not Compiles witnesses or semantic acceptance."""

    @staticmethod
    def literal_values(text):
        definitions = {}
        for line in text.splitlines():
            if " = " not in line:
                continue
            name, body = line.split(" = ", 1)
            if body.startswith("["):
                definitions[name] = bytes(map(int, re.findall(r"\d+", body)))
            elif " ++ " in body:
                first, second = body.split(" ++ ")
                definitions[name] = definitions[first] + definitions[second]
            else:
                definitions[name] = definitions[body]
        return definitions

    def test_literal_goal_binds_every_byte_and_cannot_reuse_changed_artifact(self):
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            models = root / "models"
            models.mkdir()
            (models / "antt-project.json").write_text('{"name":"synthetic_model"}')
            tools = SimpleNamespace(antt_root=root / "antt")
            for name in ("lib", "lib/native"):
                (tools.antt_root / name).mkdir(parents=True, exist_ok=True)
            mir, elf = root / "input.mir", root / "output.elf"
            # Cross literal and append boundaries; include all possible byte values.
            mir.write_bytes(bytes(range(256)) * 5 + b"\x00\xff")
            elf.write_bytes(b"\x7fELF" + bytes(range(255, -1, -1)) * 3)
            inputs = []
            for index in range(3):
                plan = prepare_compilation_certificate(mir, elf, "record {}",
                    {"Rattle.codegen": models}, root / str(index), tools)
                self.assertEqual(plan["outcome"], "unproved")
                text = (root / str(index) / "inputs/src/Lib.antt").read_text()
                values = self.literal_values(text)
                self.assertEqual(values["mir_bytes"], mir.read_bytes())
                self.assertEqual(values["elf_bytes"], elf.read_bytes())
                inputs.append(text)
                gate = (root / str(index) / "gate/src/Lib.antt").read_text()
                self.assertIn("pub checked_compiles : Compiles mir_bytes elf_bytes", gate)
                self.assertIn("checked_compiles = compiled", gate)
                self.assertIn("pub checked_built : IsBuiltFrom", gate)
                self.assertNotIn("record {}", gate)
                if index == 0:
                    mir.write_bytes(mir.read_bytes()[:-1] + b"\xfe")
                else:
                    elf.write_bytes(elf.read_bytes()[:-1] + b"\x01")
            self.assertNotEqual(inputs[0], inputs[1])
            self.assertNotEqual(inputs[1], inputs[2])

    def test_certificate_cannot_replace_goal_modules_or_standard_library(self):
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in ("std", "native", "artifact_inputs", "artifact_gate", "artifact_candidate"):
                with self.subTest(name=name), self.assertRaises(BackendError):
                    prepare_compilation_certificate(root / "mir", root / "elf", "record {}",
                        {name: root}, root / "output", SimpleNamespace(antt_root=root))
            self.assertFalse((root / "output").exists())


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
