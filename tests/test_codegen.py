"""Parser/freshness regressions, not backend preservation proof fixtures."""

import copy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import struct
import tempfile
import unittest

from cpp_contracts.executable.codegen.actions import (
    BackendError, action_graph, input_snapshot, mir_arguments, notes_arguments, sha256, verdict_action)
from cpp_contracts.executable.codegen.check import assess, implementation_identity, require_current_artifacts
from cpp_contracts.verification.check import snapshot
from cpp_contracts.executable.codegen import EntryConfig, ObservableScalarStrategy, kernel_cache_closure
from cpp_contracts.executable.codegen.certificate import prepare_compilation_certificate
from cpp_contracts.executable.codegen.elf import (
    elf_parser_goal, raw_instruction_goal, reify_elf, scalar_abi_goal,
    scalar_body_goal, scalar_cpu_goal, scalar_fragment_sources, scalar_object_goal)
from cpp_contracts.executable.codegen.mir import mir_interface_goal, reify_mir_function, scalar_arithmetic_goal, scalar_call_sources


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
            compiler = root / "compiler"
            compiler.write_bytes(b"synthetic compiler identity")
            output = root / "output"
            output.write_bytes(b"retained bytes; never executed")
            action = {"inputs": ["input"], "arguments": ["tool", "verdict"], "environment": {}}
            backend = {"project": str(project), "generated_inputs": snapshot(project),
                "execution_root": str(execution), "action": action, "backend_inputs": input_snapshot(execution, action),
                "compiler": {"file": str(compiler), "sha256": sha256(compiler)},
                "artifacts": {"executable": {"file": str(output), "sha256": sha256(output)}}, "checks": {}}
            report = {"kind": "codegen-development-assessment", "outcome": "unproved", "implementation": implementation_identity(),
                "configurations": [{"profiles": [{"functions": [{"backend": backend}]}]}]}
            self.assertTrue(require_current_artifacts(report))
            for path in (project / "BUILD.bazel", project / "src/main.rt", execution / "input", compiler, output):
                original = path.read_bytes()
                path.write_bytes(original + b"mutation")
                with self.subTest(path=path), self.assertRaises(BackendError):
                    require_current_artifacts(report)
                path.write_bytes(original)
            report["outcome"] = "proved"
            with self.assertRaises(BackendError):
                require_current_artifacts(report)


@unittest.skipUnless(os.environ.get("CODEGEN_REAL_TOOLS") == "1", "requires pinned real Clang/AnTT environment")
class ObservableEntryProofTests(unittest.TestCase):
    """Actual extraction and kernel checks; these do not check machine code."""

    @classmethod
    def setUpClass(cls):
        from cpp_contracts.contracts import lint, scaffold
        from cpp_contracts.contracts.sidecars import stub
        from cpp_contracts.inventory import inventory
        from cpp_contracts.ir import extract_ir
        from cpp_contracts.verification import ProofTools
        artifacts = Path(os.environ["CPP_CONTRACTS_TEST_ARTIFACTS"])
        artifacts.mkdir(parents=True, exist_ok=False)
        cls.root = artifacts / "source"
        shutil.copytree(Path(__file__).parent / "fixtures/codegen", cls.root)
        database = cls.root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(cls.root), "file": "observable.cc",
                                        "arguments": ["clang++", "-c", "observable.cc"]}]))
        environment = Path(os.environ["CPP_CONTRACTS_ENVIRONMENT"])
        cls.inputs = (cls.root, database, environment / "profiles.json", environment / "toolchain.lock.json")
        cls.options = {"selected_profiles": ["c++23-dev"], "include_prefixes": ["."]}
        captured = inventory(*cls.inputs, **cls.options)
        scaffold(captured)
        for function in captured["profiles"][0]["functions"]:
            path = cls.root / (function["owner"]["file"] + ".contracts.hpp")
            declaration = stub(function)[0]
            path.write_text(path.read_text().replace("//@ status pending\n" + declaration,
                "//@ status ready\n//@ requires x < 4294967295\n//@ ensures result == x + 1\n"
                "//@ throws false\n//@ modifies nothing\n" + declaration))
        cls.contracts = lint(captured)
        if cls.contracts["status"] != "passed":
            raise AssertionError(cls.contracts)
        subprocess.run(["git", "init", "-q", cls.root], check=True)
        subprocess.run(["git", "-C", cls.root, "add", "."], check=True)
        subprocess.run(["git", "-C", cls.root, "-c", "commit.gpgsign=false", "-c", "user.name=Codegen fixture",
                        "-c", "user.email=codegen@example.invalid", "commit", "-qm", "Record observable source contract"], check=True)
        cls.ir = extract_ir(*cls.inputs, **cls.options)
        cls.profile = cls.ir["profiles"][0]
        cls.function = cls.profile["functions"][0]
        cls.contract = next(c for c in cls.contracts["contracts"] if c["target_id"] == cls.function["id"])
        cls.artifacts = artifacts
        cls.tools = ProofTools(Path(os.environ["RATTLE_SOURCE"]), Path(os.environ["ANTT"]),
                               Path(os.environ["ANTT_CORE"]), Path(os.environ["BAZEL"]), timeout=120)
        for name, data in (("input-ir.json", cls.ir), ("input-contracts.json", cls.contracts)):
            (artifacts / name).write_text(json.dumps(data, indent=2) + "\n")
        cls.identity = cls.tools.identity(json.loads(cls.inputs[3].read_text()), proof_scope="source-contracts")

    def generate(self, name, arguments):
        project = self.artifacts / name
        manifest = ObservableScalarStrategy(EntryConfig(arguments)).generate(
            self.ir, self.profile["id"], self.function["id"], self.contract,
            self.contracts, project, self.tools.rattle_root, self.tools.antt_root)
        return project, manifest

    def test_entry_source_contract_is_checked_by_both_kernels(self):
        project, manifest = self.generate("valid-entry", (41,))
        result = self.tools.check(project, manifest=manifest, proof_scope="source-contracts")
        (project / "result.json").write_text(json.dumps({"tools": self.identity, **result}, indent=2) + "\n")
        for name in ("source_contract", "source_contract_kernel", "kernel:obligations.entry_precondition",
                     "kernel:obligations.entry_contract"):
            self.assertEqual(result["checks"][name]["status"], "checked", result)
        self.assertEqual(result["outcome"], "unproved")
        program = (project / "src/main.rt").read_text()
        self.assertIn("let observed = verified(41u32)", program)
        self.assertIn("ensures { result ≡ specs.source p0 }", program)
        self.assertNotIn("fn main() {}", program)

    def test_entry_outside_source_precondition_is_rejected_by_actual_checker(self):
        project, manifest = self.generate("false-entry-precondition", (4294967295,))
        result = self.tools.check(project, manifest=manifest, proof_scope="source-contracts")
        (project / "result.json").write_text(json.dumps({"tools": self.identity, **result}, indent=2) + "\n")
        self.assertEqual(result["outcome"], "unproved")
        self.assertEqual(result["checks"]["source_contract"]["exit_code"], 1)
        diagnostic = (project / "antt.log").read_text()
        self.assertIn("NoProofFound", diagnostic)
        self.assertNotIn("Scope:", diagnostic)
        self.assertNotIn("source_contract_kernel", result["checks"])

    def test_entry_cannot_narrow_original_argument_domain(self):
        with self.assertRaises(ValueError):
            self.generate("out-of-domain-entry", (2 ** 32,))
        with self.assertRaises(ValueError):
            self.generate("missing-entry-argument", ())


@unittest.skipUnless(os.environ.get("CODEGEN_RETAINED_PROJECT"), "requires actual completed Rattle target")
class ExecutionRootRegressionTests(unittest.TestCase):
    def test_actual_retained_graph_keeps_every_producer_cache(self):
        project = Path(os.environ["CODEGEN_RETAINED_PROJECT"])
        graph = action_graph((project / "rattle-actions.json").read_text())
        closure = kernel_cache_closure(graph)
        self.assertEqual(len(closure["actions"]), 38)
        self.assertEqual(len(closure["edges"]), 300)
        self.assertEqual(len(closure["kernel_inputs"]), 17)
        self.assertTrue(closure["kernel_inputs"][0].endswith("/checked_linux_logic"))
        for library in ("core", "os", "access", "global", "alloc", "heap", "std"):
            for step in ("contracts", "theorem"):
                self.assertTrue(any(name.endswith(f"/{library}.{step}.cache")
                                    for name in closure["kernel_inputs"]))
        self.assertIn("bazel-out/k8-fastbuild/bin/checked.theorem.cache", closure["kernel_inputs"])
        self.assertIn("bazel-out/k8-fastbuild/bin/checked.verdict.cache", closure["kernel_inputs"])
        self.assertTrue(closure["identical_producer_aliases"])
        # A differing producer must not silently replace the original action.
        duplicate = copy.deepcopy(graph)
        duplicate["actions"].append(copy.deepcopy(graph["actions"][0]))
        duplicate["actions"][-1]["actionKey"] = "different producer"
        with self.assertRaises(BackendError):
            kernel_cache_closure(duplicate)
        cyclic = copy.deepcopy(graph)
        selected = closure["selected_root_action_index"]
        cyclic["depSetOfFiles"].append({"id": "self-cycle", "directArtifactIds":
                                        [cyclic["actions"][selected]["outputIds"][0]]})
        cyclic["actions"][selected]["inputDepSetIds"].append("self-cycle")
        with self.assertRaises(BackendError):
            kernel_cache_closure(cyclic)

    def test_actual_retained_target_execution_root(self):
        from cpp_contracts.executable.codegen.check import _execution_root_arguments
        from cpp_contracts.verification import ProofTools
        from cpp_contracts.verification.check import invoke
        project = Path(os.environ["CODEGEN_RETAINED_PROJECT"])
        output = Path(os.environ["CODEGEN_REGRESSION_OUTPUT"])
        output.mkdir(exist_ok=False)
        tools = ProofTools(Path(os.environ["RATTLE_SOURCE"]), Path(os.environ["ANTT"]),
                           Path(os.environ["ANTT_CORE"]), Path(os.environ["BAZEL"]), timeout=60)
        before = snapshot(project)
        graph_hash = sha256(project / "rattle-actions.json")
        result = invoke(_execution_root_arguments(tools, project), project, output / "info.log", timeout=60)
        (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        self.assertEqual(result["status"], "checked", result)
        roots = [Path(line) for line in (output / "info.log").read_text().splitlines()
                 if line.startswith("/") and Path(line).is_dir()]
        self.assertEqual(len(roots), 1)
        self.assertTrue(roots[0].is_relative_to(project / "bazel-output"))
        self.assertEqual(before, snapshot(project))
        self.assertEqual(graph_hash, sha256(project / "rattle-actions.json"))


if __name__ == "__main__":
    unittest.main()
