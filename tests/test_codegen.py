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
from cpp_contracts.executable.codegen.check import assess, implementation_identity, require_current_artifacts
from cpp_contracts.verification.check import snapshot
from cpp_contracts.executable.codegen import EntryConfig, ObservableScalarStrategy
from cpp_contracts.executable.codegen.certificate import prepare_compilation_certificate
from cpp_contracts.executable.codegen.elf import (
    elf_parser_goal, raw_instruction_goal, reify_elf, scalar_abi_goal,
    scalar_body_goal, scalar_cpu_goal, scalar_fragment_sources, scalar_object_goal)
from cpp_contracts.executable.encoding import checksum
from cpp_contracts.executable.codegen.mir import mir_envelope, mir_interface_goal, reify_mir_function, scalar_arithmetic_goal, scalar_call_sources


class PresetCacheTests(unittest.TestCase):
    def test_cache_is_new_private_and_discarded_on_failure(self):
        from cpp_contracts.verification.backend import BackendConfig
        from cpp_contracts.verification.check import _fresh_dependency_cache, _dependency_arguments

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve() / "presets"
            dev = BackendConfig()
            o3 = BackendConfig(preset="o3", whole_program=True)
            project = root / "dev" / "target"
            self.assertEqual(_dependency_arguments(project, dev), [])
            with self.assertRaisesRegex(RuntimeError, "interrupted"):
                with _fresh_dependency_cache(root, by_preset=True):
                    args = _dependency_arguments(project, dev)
                    self.assertIn("--remote_download_outputs=all", args)
                    self.assertEqual(args, _dependency_arguments(root / "o3" / "target", o3))
                    self.assertEqual(_dependency_arguments(project, o3), [])
                    self.assertEqual(_dependency_arguments(root.parent / "dev" / "target", dev), [])
                    cache = Path(args[0].removeprefix("--disk_cache="))
                    (cache / "sentinel").touch()
                    raise RuntimeError("interrupted")
            self.assertFalse(cache.exists())
            self.assertEqual(_dependency_arguments(project, dev), [])
            with _fresh_dependency_cache(root, by_preset=True):
                self.assertNotEqual(_dependency_arguments(project, dev), args)


class ProgramContextTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cache = self.root / "cache"
        self.cache.mkdir()
        self.layers = [{"crate": name, "lower": level}
                       for name, level in (("checked", None), ("checked", 0), ("heap", None))]
        self.mir = {"main": 42, "max_type_depth": 128,
                    "layer_match": {"main": 42, "ordered_layers": self.layers}}
        self.module("Quoted-checked")
        self.module("Quoted-checked-lower0")
        self.module("Quoted-heap", ".piece'64")

    def module(self, name, suffix="", **changes):
        module = name + suffix
        item = {"name": "code", "private": False, "axiom": False, "kind": "def",
                "kernel": {"def": module + ".code"}, **changes}
        interface = {"exports": [{"spelling": "code", "global": 0, "pub": True}], "globals": [item]}
        path = self.cache / (module + ".oantt")
        path.write_text(f"--@ module {module}\n--@ library {name}\n--@ interface {json.dumps(interface)}\n")
        return path

    def test_piece_is_a_unique_public_definition_in_its_own_library(self):
        from cpp_contracts.executable.codegen.program import _statement

        expected = _statement(self.cache, self.mir)
        self.assertIn('"Quoted-heap.piece\'64.code"', expected)
        extra = self.module("Quoted-heap")
        with self.assertRaisesRegex(BackendError, "ambiguous"):
            _statement(self.cache, self.mir)
        extra.unlink()
        for change in ({"private": True}, {"axiom": True}, {"kernel": {"def": "Quoted-heap.code"}}):
            self.module("Quoted-heap", ".piece'64", **change)
            with self.assertRaisesRegex(BackendError, "invalid quoted"):
                _statement(self.cache, self.mir)
        path = self.module("Quoted-heap", ".piece'64")
        path.write_text(path.read_text().replace("library Quoted-heap", "library Quoted-core"))
        with self.assertRaisesRegex(BackendError, "quotation module"):
            _statement(self.cache, self.mir)

    def test_shared_program_requires_identical_files_command_and_validated_dev_run(self):
        from types import SimpleNamespace
        from unittest.mock import patch
        from cpp_contracts.executable.codegen import program

        tools = SimpleNamespace(antt_core=self.root / "core", timeout=60)
        tools.antt_core.touch()
        core = {"file": str(tools.antt_core.resolve()), "sha256": sha256(tools.antt_core)}
        command = program._command(core["file"], ["cache"])
        dev = {"run": {"command": command, "cwd": "/dev-root", "exit_code": 0, "status": "checked"},
               "inputs": input_snapshot(self.root, {"inputs": ["cache"]})}
        dev["inputs"]["cache"]["resolved"] = "/dev-root/cache"
        with (patch.object(program, "kernel_cache_closure", return_value={"kernel_inputs": ["cache"]}),
              patch.object(program, "invoke", return_value=dict(dev["run"], cwd=str(self.root))) as invoke,
              patch.object(program, "_read", return_value={}) as read):
            def check(candidate):
                return program.check_program({}, self.root, self.mir, tools, self.root, dev=candidate)

            shared = check(dev)
            invoke.assert_not_called()
            read.assert_called_once_with(self.root, ["cache"], self.mir, dev["run"], verdict_cache="cache")
            backend = {"execution_root": str(self.root), "program": shared}
            program.require_current_program(backend, {}, core, self.mir, dev=dev)
            tools.antt_core.unlink()
            with self.assertRaises(FileNotFoundError):
                program.require_current_program(backend, {}, core, self.mir, dev=dev)
            tools.antt_core.touch()
            for candidate in (None, dict(dev, run=dict(dev["run"], cwd="/another-root")),
                              dict(dev, run=dict(dev["run"], command=command + ["extra"]))):
                with self.assertRaisesRegex(BackendError, "shared Program"):
                    program.require_current_program(backend, {}, core, self.mir, dev=candidate)
            self.assertNotIn("reused_from", check(None))
            self.assertNotIn("reused_from", check(dict(dev, run=dict(dev["run"], command=command + ["extra"]))))
            (self.cache / "Quoted-heap.piece'64.oantt").write_text("changed")
            self.assertNotIn("reused_from", check(dev))
            self.assertEqual(invoke.call_count, 3)
            with self.assertRaisesRegex(BackendError, "changed Program inputs"):
                program.require_current_program(backend, {}, core, self.mir, dev=dev)

    def test_context_mutations_with_fresh_log_hashes_fail(self):
        from cpp_contracts.executable.codegen.program import _read, _statement

        log = self.root / "program.log"
        summary = ('"cache": 3 modules checked; not checked: 0 files with statements alone, '
                   '0 second files with the same items; not read: 0 other files')
        def read(statement):
            lines = ["kernel: new", summary, "kernel: proved", summary, "checked: 9 items", statement,
                     "-- it rests on 7 other items; items that took an answer from native code: 1; axioms: none"]
            log.write_text("\n".join(lines) + "\n")
            return _read(self.root, ["cache"], self.mir,
                         {"log": str(log), "log_sha256": sha256(log), "exit_code": 0})

        statement = _statement(self.cache, self.mir)
        self.assertEqual(read(statement)["outcome"], "unproved")
        for old, new in (("x86_64", "aarch64"), ("128", "64"), ("42", "43"), ("linux_loader", "other"),
                         ("main-guarantee", "other"), ("piece'64", "piece'63"), ("lower0", "lower1")):
            with self.subTest(old=old), self.assertRaisesRegex(BackendError, "Program statement"):
                read(statement.replace(old, new))
        self.layers.reverse()
        with self.assertRaisesRegex(BackendError, "Program statement"):
            read(statement)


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


class LiteralElfTests(unittest.TestCase):
    """Untrusted reification boundaries; actual semantic checks are separate."""

    @staticmethod
    def minimal_elf():
        data = bytearray(4096)
        data[:7] = b"\x7fELF\x02\x01\x01"
        struct.pack_into("<HHIQQQIHHHHHH", data, 16,
            3, 62, 1, 256, 64, 0, 0, 64, 56, 1, 64, 0, 0)
        struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 0, 0, 0, 4096, 4096, 4096)
        return data

    def test_entry_requires_each_statement_and_adjacent_axiom_free_census(self):
        from cpp_contracts.executable.codegen.observation import ROOTS, _checked
        lines = ["kernel: new", "kernel: proved"]
        for name in ROOTS:
            lines += [f'"artifact_entry.{name}" : fixture',
                      "-- it rests on 1 other items; items that took an answer from native code: 0; axioms: none"]
        lines.append("passed")
        self.assertTrue(_checked("\n".join(lines)))
        for i in range(len(lines)):
            with self.subTest(missing=i):
                self.assertFalse(_checked("\n".join(lines[:i] + lines[i+1:])))
        for row in (lines[2], "axioms: imported", "unexpected line"):
            self.assertFalse(_checked("\n".join(lines[:3] + [row] + lines[3:])))
        self.assertFalse(_checked("\n".join(lines).replace("axioms: none", "axioms: A", 1)))

    def test_full_literal_includes_bytes_outside_selected_code(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "example.elf"
            data = self.minimal_elf()
            path.write_bytes(data)
            first, before = elf_parser_goal(path)
            data[-1] = 255
            path.write_bytes(data)
            second, after = elf_parser_goal(path)
            self.assertEqual(first["segments"], second["segments"])
            self.assertNotEqual(first["sha256"], second["sha256"])
            self.assertNotEqual(before, after)
            self.assertIn("parse (file_of elf_bytes) ≡ some expected", after)

    def test_unsupported_target_and_writable_code_fail_explicitly(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "example.elf"
            for offset, value in ((18, 183), (68, 7), (16, 2)):
                data = self.minimal_elf()
                data[offset] = value
                path.write_bytes(data)
                with self.subTest(offset=offset), self.assertRaises(BackendError):
                    reify_elf(path)

    def test_truncation_is_not_a_candidate_parse_certificate(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "example.elf"
            data = self.minimal_elf()
            for length in (0, 63, 100, 4095):
                path.write_bytes(data[:length])
                with self.subTest(length=length), self.assertRaises(BackendError):
                    reify_elf(path)

    def test_body_expected_result_does_not_follow_changed_immediate(self):
        model = {"symbols": [{"name": "checked::main", "offset": 12288,
            "size": 6, "bytes": [184, 41, 0, 0, 0, 195]}]}
        source = scalar_body_goal(model, result=42)
        self.assertIn("MovAbs Rax 42", source)
        self.assertIn("184, 41, 0, 0, 0, 195", source)
        self.assertNotIn("MovAbs Rax 41", source)

    def test_fragment_bundle_includes_every_declared_module_and_full_literal(self):
        data = self.minimal_elf()
        data[256:262] = bytes([184, 42, 0, 0, 0, 195])
        # Three section records: null, symbol names and one function symbol.
        struct.pack_into("<Q", data, 40, 1024)
        struct.pack_into("<H", data, 60, 3)
        names = b"\x00checked::main\x00"
        data[768:768 + len(names)] = names
        struct.pack_into("<IIQQQQIIQQ", data, 1088, 0, 3, 0, 0, 768, len(names), 0, 0, 1, 0)
        struct.pack_into("<IIQQQQIIQQ", data, 1152, 0, 2, 0, 0, 800, 24, 1, 0, 8, 24)
        struct.pack_into("<IBBHQQ", data, 800, 1, 2, 0, 1, 256, 6)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "fragment.elf"
            path.write_bytes(data)
            model, sources = scalar_fragment_sources(path, function_id=123, result=42)
            declared = re.findall(r"pub mod (\w+)", sources["Lib.antt"])
            self.assertEqual({name + ".antt" for name in declared}, set(sources) - {"Lib.antt"})
            self.assertIn("execute_return", sources["Cpu.antt"])
            self.assertIn("HasReturned", sources["Cpu.antt"])
            self.assertIn("HasBody 123 none code", sources["Object.antt"])
            self.assertIn("interface = interface", sources["Object.antt"])
            data[-1] = 255
            path.write_bytes(data)
            changed, after = scalar_fragment_sources(path, function_id=123, result=42)
            self.assertNotEqual(model["sha256"], changed["sha256"])
            self.assertNotEqual(sources["Elf.antt"], after["Elf.antt"])
            self.assertEqual(sources["Cpu.antt"], after["Cpu.antt"])

    def test_fragment_rejects_ambiguous_rx_view_and_non_u8_main(self):
        body = {"name": "checked::main", "address": 256, "offset": 256,
                "size": 6, "bytes": [184, 42, 0, 0, 0, 195]}
        segment = {"executable": True, "addr": 0, "fileSize": 4096, "offset": 0}
        model = {"symbols": [body], "segments": [segment, dict(segment)]}
        with self.assertRaises(BackendError):
            raw_instruction_goal(model)
        for result in (True, -1, 256, "42"):
            with self.subTest(result=result), self.assertRaises(BackendError):
                scalar_cpu_goal(model, result=result)
        for function_id in (True, -1, 2**64):
            with self.subTest(function_id=function_id), self.assertRaises(BackendError):
                scalar_object_goal(model, function_id=function_id)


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

    def test_public_assessment_requires_the_real_concrete_driver(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            with self.assertRaises(BackendError):
                assess(root, root / "compile_commands.json", root / "profiles.json",
                       root / "lock.json", root / "new-output", object())
            self.assertFalse((root / "new-output").exists())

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

    def test_large_directory_snapshot_keeps_order_and_reads_every_file_again(self):
        import hashlib
        from unittest.mock import patch

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            cache = root / "logic"
            cache.mkdir()
            expected = {}
            for i in range(137):  # Include a partial final batch.
                name = f"{i:03}.oantt"
                data = str(i).encode()
                (cache / name).write_bytes(data)
                expected[name] = hashlib.sha256(data).hexdigest()
            action = {"inputs": ["logic"]}
            files = input_snapshot(root, action)["logic"]["files"]
            self.assertEqual(list(files.items()), list(expected.items()))
            (cache / "136.oantt").write_bytes(b"new")
            self.assertNotEqual(input_snapshot(root, action)["logic"]["files"], files)
            with patch("cpp_contracts.executable.codegen.actions.sha256", side_effect=OSError("read failed")):
                with self.assertRaisesRegex(OSError, "read failed"):
                    input_snapshot(root, action)

    def test_byte_input_flag_and_compiler_mutations_invalidate_retained_metadata(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            project = root / "project"
            for name in ("BUILD.bazel", "MODULE.bazel", "antt/antt-project.json", "src/main.rt"):
                path = project / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("synthetic metadata test, no theorem")
            execution = root / "execution"
            execution.mkdir()
            (execution / "input").write_bytes(b"backend input")
            compiler = execution / "tool"
            compiler.write_bytes(b"synthetic compiler identity")
            output = root / "output"
            output.write_bytes(b"retained bytes; never executed")
            graph = graph_fixture()
            graph["actions"][0]["arguments"][3] = "bazel-out/k8/bin/checked.verdict"
            graph["pathFragments"][3]["label"] = "input"
            graph["depSetOfFiles"][1]["transitiveDepSetIds"] = []
            graph_path = project / "rattle-actions.json"
            graph_path.write_text(json.dumps(graph))
            action = verdict_action(graph)
            backend = {"project": str(project), "generated_inputs": snapshot(project),
                "execution_root": str(execution), "action": action, "backend_inputs": input_snapshot(execution, action),
                "compiler": {"file": str(compiler), "sha256": sha256(compiler)},
                "artifacts": {"executable": {"file": str(output), "sha256": sha256(output)},
                              "action_graph": {"file": str(graph_path), "sha256": sha256(graph_path)}}, "checks": {}}
            report = {"kind": "codegen-development-assessment", "outcome": "unproved", "implementation": implementation_identity(),
                "configurations": [{"preset": "o3", "profiles": [{"functions": [{"backend": backend}]}]}]}
            self.assertTrue(require_current_artifacts(report))
            report["configurations"][0]["preset"] = "dev"
            with self.assertRaisesRegex(BackendError, "preset"):
                require_current_artifacts(report)
            report["configurations"][0]["preset"] = "o3"
            action["arguments"].remove("-O3")
            with self.assertRaisesRegex(BackendError, "compiler action"):
                require_current_artifacts(report)
            backend["action"] = verdict_action(json.loads(graph_path.read_text()))
            for path in (project / "BUILD.bazel", project / "src/main.rt", execution / "input", compiler, output):
                original = path.read_bytes()
                path.write_bytes(original + b"mutation")
                with self.subTest(path=path), self.assertRaises(BackendError):
                    require_current_artifacts(report)
                path.write_bytes(original)
            mir = root / "verified.mir"
            payload = LiteralMirInterfaceTests.envelope()[:-8]
            mir.write_bytes(payload + checksum(payload))
            artifact = {"file": str(mir), **mir_envelope(mir)}
            backend["artifacts"]["verified_mir"] = artifact
            with self.assertRaisesRegex(BackendError, "capture disagree"):
                require_current_artifacts(report)
            report["outcome"] = "proved"
            with self.assertRaises(BackendError):
                require_current_artifacts(report)


if __name__ == "__main__":
    unittest.main()
