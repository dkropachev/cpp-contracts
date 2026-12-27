"""Soundness, freshness, mutation-invalidation, and visibility guards for #16."""

import copy
import json
import os
from pathlib import Path
import struct
import sys
import tempfile
from types import SimpleNamespace
import unittest

if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from cpp_contracts.executable.codegen import (
    EntryConfig, kernel_cache_closure, prepare_compilation_certificate,
    require_current_artifacts, require_current_certificate,
)
from cpp_contracts.executable.codegen.actions import (
    BackendError, input_snapshot, mir_arguments, notes_arguments, sha256, verdict_action,
)
from cpp_contracts.executable.codegen.check import _notes_summary, implementation_identity
from cpp_contracts.executable.codegen.declarations import compare_mir_declaration
from cpp_contracts.executable.codegen.elf import reify_elf, scalar_body_goal
from cpp_contracts.executable.codegen.mir import mir_envelope, mir_interface_goal, reify_mir_function
from cpp_contracts.executable.codegen.observation import (
    PENDING, ROOTS, SCOPE, _checked, _goal, _inputs, _models, require_current_observation,
)
from cpp_contracts.executable.codegen.program import _quoted, _statement, require_current_program
from cpp_contracts.executable.codegen.runtime import runtime_roots
from cpp_contracts.executable.codegen.theorem import theorem_layers, verdict_mir
from cpp_contracts.executable.codegen.transcript import _GLOBAL, kernel_observations
from cpp_contracts.executable.encoding import checksum
from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.check import snapshot

import test_codegen
from test_codegen import graph_fixture
from test_codegen_envelope import payload as mir_payload
from test_codegen_theorem import MAIN, counted, layer, named, proof, sealed, word
from test_codegen_transcript import GUARD, LINES, read as read_transcript
from test_runtime_exports import example as runtime_example


class ActionsAndClosureGuards(unittest.TestCase):
    def test_verdict_action_rejects_attached_and_baseline_fallback_flags(self):
        forbidden = (
            "--unproved=1", "--unproved-module=foo", "--image=bar", "--axiom=Prim.Axiom.ac",
            "--trial=1", "--only=main", "--sliced=1", "--baseline", "--baseline=1",
            "--mir", "--mir=1", "--fallback", "--fallback=1", "--output=other",
        )
        for flag in forbidden:
            graph = graph_fixture()
            graph["actions"][0]["arguments"].append(flag)
            with self.subTest(flag=flag), self.assertRaises(BackendError):
                verdict_action(graph)

        for bad_output in ([], ["--no-fallback"]):
            graph = graph_fixture()
            graph["actions"][0]["arguments"] = ["tool", "verdict", "--output", *bad_output]
            with self.subTest(bad_output=bad_output), self.assertRaises(BackendError):
                verdict_action(graph)

    def test_verdict_action_rejects_duplicate_ids_and_env_keys(self):
        for section in ("pathFragments", "artifacts", "targets", "depSetOfFiles"):
            graph = graph_fixture()
            graph[section].append(copy.deepcopy(graph[section][0]))
            with self.subTest(section=section), self.assertRaisesRegex(BackendError, "duplicate"):
                verdict_action(graph)
        graph = graph_fixture()
        graph["actions"][0]["environmentVariables"].append({"key": "MALLOC_CONF", "value": "override"})
        with self.assertRaisesRegex(BackendError, "duplicate"):
            verdict_action(graph)

    def test_input_snapshot_follows_nested_dir_symlinks_and_rejects_cycles_or_dangling(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            execution = root / "execution"
            (execution / "logic").mkdir(parents=True)
            nested_target = root / "nested-target"
            nested_target.mkdir()
            nested_file = nested_target / "deep.antt"
            nested_file.write_text("v1")
            (execution / "logic/sub").symlink_to(nested_target, target_is_directory=True)
            action = {"inputs": ["logic"]}
            before = input_snapshot(execution, action)
            self.assertIn("sub/deep.antt", before["logic"]["files"])
            nested_file.write_text("v2")
            after = input_snapshot(execution, action)
            self.assertNotEqual(before, after)

            # Dangling symlink inside directory must fail instead of being skipped.
            (execution / "logic/broken").symlink_to(root / "does-not-exist")
            with self.assertRaisesRegex(BackendError, "dangling|cyclic"):
                input_snapshot(execution, action)
            (execution / "logic/broken").unlink()

            # Symlink cycle inside directory must fail.
            (nested_target / "loop").symlink_to(execution / "logic", target_is_directory=True)
            with self.assertRaisesRegex(BackendError, "cyclic"):
                input_snapshot(execution, action)
            (nested_target / "loop").unlink()

            # Non-regular file (FIFO) must fail.
            fifo = execution / "logic/pipe"
            os.mkfifo(fifo)
            with self.assertRaisesRegex(BackendError, "regular file"):
                input_snapshot(execution, action)
            fifo.unlink()

            # Noncanonical / traversal paths must fail.
            for bad_name in ("/etc/passwd", "../escape", "logic//sub", ".", ""):
                with self.subTest(bad_name=bad_name), self.assertRaisesRegex(BackendError, "noncanonical"):
                    input_snapshot(execution, {"inputs": [bad_name]})

    def test_closure_rejects_distinct_artifact_ids_for_same_path_with_conflicting_producers(self):
        graph = {
            "targets": [{"id": "1", "label": "//:checked"}, {"id": "2", "label": "//:logic"}],
            "pathFragments": [
                {"id": "1", "label": "checked.verdict"},
                {"id": "2", "label": "checked_linux_logic"},
                {"id": "3", "label": "checked_linux_logic"},
            ],
            "artifacts": [
                {"id": "1", "pathFragmentId": "1"},
                {"id": "2", "pathFragmentId": "2"},
                {"id": "3", "pathFragmentId": "3"},
            ],
            "depSetOfFiles": [{"id": "1", "directArtifactIds": ["2"]}],
            "actions": [
                {"mnemonic": "RattleLogic", "targetId": "2", "outputIds": ["2"], "actionKey": "a"},
                {"mnemonic": "RattleLogic", "targetId": "2", "outputIds": ["3"], "actionKey": "b"},
                {"mnemonic": "RattleVerdict", "targetId": "1", "outputIds": ["1"],
                 "arguments": ["rattle", "verdict", "--checked-logic", "checked_linux_logic"],
                 "inputDepSetIds": ["1"]},
            ],
        }
        with self.assertRaisesRegex(BackendError, "ambiguous artifact producer"):
            kernel_cache_closure(graph)

        # Identical producer actions remain valid aliases.
        graph["actions"][1] = copy.deepcopy(graph["actions"][0])
        graph["actions"][1]["outputIds"] = ["2"]
        closure = kernel_cache_closure(graph)
        self.assertEqual(closure["kernel_inputs"], ["checked_linux_logic"])
        self.assertEqual(len(closure["identical_producer_aliases"]), 1)

        # Attached --checked-logic= flag is rejected.
        bad = copy.deepcopy(graph)
        bad["actions"][2]["arguments"].append("--checked-logic=other")
        with self.assertRaisesRegex(BackendError, "checked logic"):
            kernel_cache_closure(bad)


class TranscriptAndProgramGuards(unittest.TestCase):
    def test_transcript_accepts_passed_and_rejects_injected_trailing_lines(self):
        report = read_transcript(LINES + ["", "passed"], code=0)
        self.assertEqual(report["outcome"], "unproved")
        self.assertFalse(report["global_rejection"])
        self.assertEqual(len(report["root_records"]), 2)

        report_global = read_transcript(LINES + ["", GUARD], code=1)
        self.assertTrue(report_global["global_rejection"])

        for code, tail in (
            (0, ["unexpected line", "passed"]),
            (0, ["unexpected line"]),
            (1, ["some non-prefixed failure", GUARD]),
            (1, ["passed", GUARD]),
        ):
            with self.subTest(code=code, tail=tail), self.assertRaises(BackendError):
                read_transcript(LINES + tail, code=code)

    def test_program_guards_duplicate_headers_layers_and_malformed_evidence(self):
        with tempfile.TemporaryDirectory() as temporary:
            cache = Path(temporary)
            oantt = cache / "Quoted-checked.oantt"
            item = {"name": "code", "private": False, "axiom": False, "kind": "def",
                    "kernel": {"def": "Quoted-checked.code"}}
            interface = json.dumps({"exports": [{"spelling": "code", "global": 0, "pub": True}], "globals": [item]})
            good = f"--@ module Quoted-checked\n--@ library Quoted-checked\n--@ interface {interface}\n"
            oantt.write_text(good + f"--@ interface {interface}\n")
            with self.assertRaisesRegex(BackendError, "duplicate quotation interface"):
                _quoted(cache, {"crate": "checked", "lower": None})

            oantt.write_text("--@ module Quoted-checked\n--@ library Quoted-checked\n--@ interface {bad json\n")
            with self.assertRaisesRegex(BackendError, "invalid quotation interface"):
                _quoted(cache, {"crate": "checked", "lower": None})

            oantt.write_text(good)
            mir = {
                "main": 42, "max_type_depth": 128,
                "layer_match": {"main": 42, "ordered_layers": [
                    {"crate": "checked", "lower": None},
                    {"crate": "checked", "lower": None},
                ]},
            }
            with self.assertRaisesRegex(BackendError, "duplicate quoted"):
                _statement(cache, mir)

            bad_mir = copy.deepcopy(mir)
            bad_mir["main"] = True
            bad_mir["layer_match"]["main"] = True
            bad_mir["layer_match"]["ordered_layers"] = [{"crate": "checked", "lower": None}]
            with self.assertRaisesRegex(BackendError, "inconsistent Program main"):
                _statement(cache, bad_mir)

            # require_current_program wraps missing keys as BackendError.
            graph = {
                "targets": [{"id": "1", "label": "//:checked"}, {"id": "2", "label": "//:logic"}],
                "pathFragments": [{"id": "1", "label": "checked.verdict"}, {"id": "2", "label": "logic"}],
                "artifacts": [{"id": "1", "pathFragmentId": "1"}, {"id": "2", "pathFragmentId": "2"}],
                "depSetOfFiles": [{"id": "1", "directArtifactIds": ["2"]}],
                "actions": [
                    {"mnemonic": "RattleLogic", "targetId": "2", "outputIds": ["2"]},
                    {"mnemonic": "RattleVerdict", "targetId": "1", "outputIds": ["1"],
                     "arguments": ["rattle", "verdict", "--checked-logic", "logic"],
                     "inputDepSetIds": ["1"]},
                ],
            }
            (cache / "logic").write_text("logic")
            backend = {
                "execution_root": str(cache),
                "program": {"inputs": input_snapshot(cache, {"inputs": ["logic"]}), "run": {}},
            }
            with self.assertRaisesRegex(BackendError, "changed Program evidence"):
                require_current_program(backend, graph, {"file": str(cache / "core"), "sha256": "0"}, mir)


class TheoremElfMirDeclarationRuntimeGuards(unittest.TestCase):
    def test_theorem_rejects_indented_axiom_and_typing_inputs_in_verdict_mir(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            main_unit = counted(named(MAIN, "checked::main")) + bytes(1)
            app = root / "checked.theorem"
            raw = proof(layer("checked", main_unit))
            app.write_bytes(raw.replace(b"std test", b"  axiom:hidden"))
            with self.assertRaisesRegex(BackendError, "axiom"):
                theorem_layers(app)

            app.write_bytes(raw)
            mir_path = root / "result.mir"
            mir_path.write_bytes(sealed(word(128, 4) + word(MAIN) + counted(main_unit) + bytes(1)))
            base_action = {
                "arguments": ["rattle", "verdict", "--crate-name", "checked", app.name],
                "inputs": [app.name],
            }
            self.assertEqual(verdict_mir(mir_path, root, base_action)["main"], MAIN)
            for bad_action in (
                {"arguments": ["rattle", "verdict", "--crate-name", "checked", "--crate-name=other", app.name],
                 "inputs": [app.name]},
                {"arguments": ["rattle", "verdict", "--crate-name", "-bad", app.name], "inputs": [app.name]},
                {"arguments": ["rattle", "verdict", "--crate-name", "checked", app.name],
                 "inputs": [app.name, "extra.typing"]},
            ):
                with self.subTest(bad_action=bad_action), self.assertRaises(BackendError):
                    verdict_mir(mir_path, root, bad_action)

    def test_elf_rejects_repeated_gnu_stack_exec_and_sht_relr_and_bad_body_candidate(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "example.elf"
            # Two PT_GNU_STACK headers: first executable (PF_R|PF_W|PF_X=7), second non-executable (6).
            data = test_codegen.LiteralElfTests.minimal_elf()
            struct.pack_into("<H", data, 56, 3)  # e_phnum = 3
            struct.pack_into("<IIQQQQQQ", data, 64 + 56, 0x6474E551, 7, 0, 0, 0, 0, 0, 16)
            struct.pack_into("<IIQQQQQQ", data, 64 + 112, 0x6474E551, 6, 0, 0, 0, 0, 0, 16)
            path.write_bytes(data)
            with self.assertRaisesRegex(BackendError, "executable stack"):
                reify_elf(path)

            # SHT_RELR (type 19) with non-zero size must be rejected.
            data = test_codegen.LiteralElfTests.minimal_elf()
            struct.pack_into("<Q", data, 40, 1024)  # e_shoff
            struct.pack_into("<H", data, 60, 2)  # e_shnum
            struct.pack_into("<IIQQQQIIQQ", data, 1024 + 64, 0, 19, 0, 0, 512, 16, 0, 0, 8, 8)
            path.write_bytes(data)
            with self.assertRaisesRegex(BackendError, "relocation"):
                reify_elf(path)

        for bad_model in (
            {"symbols": [{"name": "checked::main", "offset": 0, "size": 6, "bytes": [184, 42, 0, 0, 0]}]},
            {"symbols": [{"name": "checked::main", "offset": -1, "size": 6, "bytes": [184, 42, 0, 0, 0, 195]}]},
            {"symbols": [{"name": "checked::main", "offset": 0, "size": 6, "bytes": [184, 42, 0, 0, 0, 256]}]},
        ):
            with self.subTest(bad_model=bad_model), self.assertRaises(BackendError):
                scalar_body_goal(bad_model, result=42)

    def test_mir_and_declaration_and_runtime_guards(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "program.mir"
            # Absurd hint run count fails fast.
            raw = mir_payload(hints=b"\xff" + (1_000_000).to_bytes(4, "little"))
            path.write_bytes(raw + checksum(raw))
            with self.assertRaisesRegex(BackendError, "hint run count"):
                mir_envelope(path)

            # Body count 0 (encoded compact 1) with non-empty body bytes must fail.
            bad_body = bytes([0, 0, 0, 6, 0, 0, 0, 1, 2, 0, 0, 0, 99, 99])
            named_fn = (123).to_bytes(8, "little") + b"\x04main" + len(bad_body).to_bytes(4, "little") + bad_body
            path.write_bytes(bytes([128, 0, 0, 0]) + (123).to_bytes(8, "little") + b"\x01\x01" + named_fn + b"\x00")
            with self.assertRaisesRegex(BackendError, "empty MIR body count"):
                reify_mir_function(path, function_id=123)

            # Candidate integer/byte validation in mir_interface_goal.
            path.write_bytes(test_codegen.LiteralMirInterfaceTests.envelope())
            cand = reify_mir_function(path, function_id=123)
            for field, val in (("id", True), ("body_count", -1), ("named_bytes", [300])):
                broken = dict(cand, **{field: val})
                with self.subTest(field=field), self.assertRaises(BackendError):
                    mir_interface_goal(broken, expected_id=123)

            # compare_mir_declaration rejects bool function_id.
            with self.assertRaisesRegex(BackendError, "unsigned64"):
                compare_mir_declaration(path, function_id=True,
                                        declaration={"symbol": ["Function", 1], "name": [102], "interface": []})

        # runtime_roots guards.
        view, spec = runtime_example("A")
        with self.assertRaises(BackendError):
            runtime_roots("not-a-list", {"A": spec})
        bad_spec = copy.deepcopy(spec)
        bad_spec["public"]["Matches.byte"] = "fieldfn"
        with self.assertRaises(BackendError):
            runtime_roots([view], {"A": bad_spec})
        bad_fields = copy.deepcopy(spec)
        bad_fields["fields"]["Matches"] = ["bad.name"]
        with self.assertRaises(BackendError):
            runtime_roots([view], {"A": bad_fields})
        bad_priv = copy.deepcopy(view)
        bad_priv["all_actual_InterfaceJSON"]["globals"][0]["private"] = 0
        with self.assertRaises(BackendError):
            runtime_roots([bad_priv], {"A": spec})


class ObservationGuards(unittest.TestCase):
    @staticmethod
    def valid_lines():
        lines = ["kernel: new", "kernel: proved"]
        for name in ROOTS:
            lines += [
                f'"artifact_entry.{name}" : fixture',
                "-- it rests on 1 other items; items that took an answer from native code: 0; axioms: none",
            ]
        lines.append("passed")
        return lines

    def test_checked_rejects_reordered_pre_proved_diagnostic_and_partial_logs(self):
        lines = self.valid_lines()
        self.assertTrue(_checked("\n".join(lines)))

        # Not starting with kernel: new.
        self.assertFalse(_checked("\n".join(["noise", *lines])))

        # Root printed before kernel: proved.
        pre_proved = [lines[0], lines[2], lines[3], lines[1], *lines[4:]]
        self.assertFalse(_checked("\n".join(pre_proved)))

        # Roots out of requested order.
        swapped = [*lines[:2], lines[4], lines[5], lines[2], lines[3], *lines[6:]]
        self.assertFalse(_checked("\n".join(swapped)))

        # antt-core diagnostic line present.
        self.assertFalse(_checked("\n".join([*lines[:-1], "antt-core: warning", "passed"])))

        # Non-zero statements-alone summary line.
        partial = [
            lines[0],
            '"cache": 1 module checked; not checked: 1 file with statements alone, 0 second files with the same items; not read: 0 other files',
            *lines[1:],
        ]
        self.assertFalse(_checked("\n".join(partial)))

        # Empty statement body after colon.
        empty_stmt = list(lines)
        empty_stmt[2] = f'"artifact_entry.{ROOTS[0]}" :   '
        self.assertFalse(_checked("\n".join(empty_stmt)))

    def test_require_current_observation_revalidates_command_exit_and_kernel_log(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            # Build minimal ELF with checked::main (6 bytes) and _start (>=20 bytes) in same RX segment.
            data = test_codegen.LiteralElfTests.minimal_elf()
            data[256:262] = bytes([184, 42, 0, 0, 0, 195])
            struct.pack_into("<Q", data, 24, 300)  # entry = _start address = 300
            struct.pack_into("<Q", data, 40, 1024)
            struct.pack_into("<H", data, 60, 3)
            names = b"\x00checked::main\x00_start\x00"
            data[768:768 + len(names)] = names
            struct.pack_into("<IIQQQQIIQQ", data, 1088, 0, 3, 0, 0, 768, len(names), 0, 0, 1, 0)
            struct.pack_into("<IIQQQQIIQQ", data, 1152, 0, 2, 0, 0, 800, 48, 1, 0, 8, 24)
            struct.pack_into("<IBBHQQ", data, 800, 1, 2, 0, 1, 256, 6)
            struct.pack_into("<IBBHQQ", data, 824, 15, 2, 0, 1, 300, 30)
            elf = root / "checked"
            elf.write_bytes(data)

            # Minimal generated project matching _goal expectations.
            project = root / "project"
            for rel, text in (
                ("BUILD.bazel", "build"),
                ("MODULE.bazel", "mod"),
                ("antt/antt-project.json", "{}"),
                ("antt/src/Lib.antt", "-- source obligations\n"),
                ("specification/src/Lib.antt", "from cpp_contracts_checked.Scalar use source\n"),
                ("specification/src/Scalar.antt", "-- scalar\n"),
                ("specs/Lib.antt",
                 "from Rattle.checked.specs.Scalar use source\n\nabbrev pub entry_status : ℕ\nentry_status = (source 41) % 256\n"),
                ("specs/Scalar.antt", "-- scalar\n"),
                ("src/main.rt", "fn main() {}\n"),
            ):
                p = project / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(text)

            model_root = root / "x86-model"
            for name in ("x86", "x86-user"):
                p = model_root / name / "antt"
                p.mkdir(parents=True)
                (p / "antt-project.json").write_text("{}\n")
                (p / "A.antt").write_text("-- model\n")

            obs_dir = root / "observation"
            (obs_dir / "src").mkdir(parents=True)
            goal = _goal(project, reify_elf(elf), EntryConfig((41,)))
            (obs_dir / "src/Lib.antt").write_text(goal)
            antt_log = obs_dir / "antt.log"
            antt_log.write_text("ok\n")
            kernel_log = obs_dir / "kernel.log"
            kernel_log.write_text("\n".join(self.valid_lines()) + "\n")
            show = [arg for r in ROOTS for arg in ("--show", "artifact_entry." + r)]
            backend = {
                "project": str(project),
                "generated_inputs": snapshot(project),
                "artifacts": {"checked": {"file": str(elf), "sha256": sha256(elf)}},
            }
            obs = {
                "outcome": "unproved",
                "scope": SCOPE,
                "pending": list(PENDING),
                "model_root": str(model_root),
                "model_digest": _models(model_root),
                "directory": str(obs_dir),
                "source_inputs": digest(backend["generated_inputs"]),
                "inputs": _inputs(obs_dir),
                "arguments": [41],
                "elf_sha256": sha256(elf),
                "checks": {
                    "elaboration": {
                        "status": "checked", "exit_code": 0, "cwd": str(obs_dir),
                        "command": ["/usr/local/bin/antt", "check", "src"],
                        "log": str(antt_log), "log_sha256": sha256(antt_log),
                    },
                    "both_kernels": {
                        "status": "checked", "exit_code": 0, "cwd": str(obs_dir),
                        "command": ["/usr/local/bin/antt-core", "--kernel", "both",
                                    "--allow-native-ext", "nat", *show, str(obs_dir / "cache")],
                        "log": str(kernel_log), "log_sha256": sha256(kernel_log),
                    },
                },
            }
            require_current_observation(obs, backend, [41])

            # Forged kernel log (even with matching log_sha256) must fail!
            bad_log = obs_dir / "forged-kernel.log"
            bad_log.write_text("kernel: new\npassed\n")
            forged = copy.deepcopy(obs)
            forged["checks"]["both_kernels"]["log"] = str(bad_log)
            forged["checks"]["both_kernels"]["log_sha256"] = sha256(bad_log)
            with self.assertRaisesRegex(BackendError, "root or axiom"):
                require_current_observation(forged, backend, [41])

            # Status contradicting exit code must fail.
            bad_exit = copy.deepcopy(obs)
            bad_exit["checks"]["both_kernels"]["exit_code"] = 1
            with self.assertRaisesRegex(BackendError, "contradicts exit"):
                require_current_observation(bad_exit, backend, [41])

            # Altered kernel command (dropping a root) must fail.
            bad_cmd = copy.deepcopy(obs)
            bad_cmd["checks"]["both_kernels"]["command"] = bad_cmd["checks"]["both_kernels"]["command"][:-3] + [str(obs_dir / "cache")]
            with self.assertRaisesRegex(BackendError, "kernel command"):
                require_current_observation(bad_cmd, backend, [41])


class CertificateGuards(unittest.TestCase):
    def test_certificate_mount_validation_and_require_current_certificate(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            models = root / "models"
            models.mkdir()
            (models / "antt-project.json").write_text('{"name":"synthetic_model"}')
            tools = SimpleNamespace(antt_root=root / "antt")
            for name in ("lib", "lib/native"):
                (tools.antt_root / name).mkdir(parents=True, exist_ok=True)
            mir, elf = root / "input.mir", root / "output.elf"
            mir.write_bytes(b"mir-payload")
            elf.write_bytes(b"\x7fELF" + b"\x00" * 60)

            for bad_mount in ("Rattle\nbad", "X86 bad", "Other.model"):
                with self.subTest(bad_mount=bad_mount), self.assertRaises(BackendError):
                    prepare_compilation_certificate(mir, elf, "record {}", {bad_mount: models}, root / "bad", tools)

            cert_dir = root / "cert"
            plan = prepare_compilation_certificate(mir, elf, "record {}", {"Rattle.codegen": models}, cert_dir, tools)
            cache = cert_dir / "fresh-certificate-cache"
            cache.mkdir()
            elab_log = cert_dir / "elaboration.log"
            elab_log.write_text("ok\n")
            kernel_log = cert_dir / "both-kernels.log"
            summary = (f'"{cache}": 2 modules checked; not checked: 0 files with statements alone, '
                       '0 second files with the same items; not read: 0 other files')
            census = "-- it rests on 10 other items; items that took an answer from native code: 1; axioms: none"
            log_lines = [
                "kernel: new", summary, "kernel: proved", summary, "checked: 12 items",
                '"artifact_gate.checked_compiles" : T1', census,
                '"artifact_gate.checked_built" : T2', census,
                "passed",
            ]
            kernel_log.write_text("\n".join(log_lines) + "\n")
            obs = kernel_observations(
                kernel_log.read_bytes(), directories=[str(cache)],
                roots=["artifact_gate.checked_compiles", "artifact_gate.checked_built"], whole_exit=0,
            )
            fake_bin = root / "fake-core"
            fake_bin.write_bytes(b"core")
            result = {
                **plan,
                "tools": {"binaries": {"antt-core": {"file": str(fake_bin), "sha256": sha256(fake_bin)}}},
                "checks": {
                    "elaboration": {"status": "checked", "exit_code": 0, "log": str(elab_log), "log_sha256": sha256(elab_log)},
                    "both_kernels": {
                        "status": "checked", "exit_code": 0, "cwd": str(cert_dir),
                        "command": [str(fake_bin), "--kernel", "both", "-j", "2",
                                    "--allow-native-ext", "nat,list,char,string",
                                    "--show", "artifact_gate.checked_compiles",
                                    "--show", "artifact_gate.checked_built", str(cache)],
                        "log": str(kernel_log), "log_sha256": sha256(kernel_log),
                        "observations": obs,
                    },
                },
            }
            self.assertTrue(require_current_certificate(result))

            # Global ac/lem rejection stays unproved and valid when status is unproved & exit_code is 1.
            global_log = cert_dir / "both-kernels-global.log"
            global_log.write_text("\n".join(log_lines[:-1] + [_GLOBAL]) + "\n")
            obs_global = kernel_observations(
                global_log.read_bytes(), directories=[str(cache)],
                roots=["artifact_gate.checked_compiles", "artifact_gate.checked_built"], whole_exit=1,
            )
            global_result = copy.deepcopy(result)
            global_result["checks"]["both_kernels"].update(
                status="unproved", exit_code=1, log=str(global_log),
                log_sha256=sha256(global_log), observations=obs_global,
            )
            self.assertTrue(require_current_certificate(global_result))

            # Forging status="checked" on exit_code=1 must fail.
            forged_status = copy.deepcopy(global_result)
            forged_status["checks"]["both_kernels"]["status"] = "checked"
            with self.assertRaisesRegex(BackendError, "contradicts exit"):
                require_current_certificate(forged_status)

            # Mutating copied output.elf must fail.
            original_copy = (cert_dir / "output.elf").read_bytes()
            (cert_dir / "output.elf").write_bytes(original_copy + b"x")
            with self.assertRaisesRegex(BackendError, "MIR or ELF bytes changed"):
                require_current_certificate(result)
            (cert_dir / "output.elf").write_bytes(original_copy)

            # Mutating tool binary must fail.
            fake_bin.write_bytes(b"core-v2")
            with self.assertRaisesRegex(BackendError, "tool binary changed"):
                require_current_certificate(result)
            fake_bin.write_bytes(b"core")

            # Missing both_kernels after checked elaboration must fail.
            missing_k = copy.deepcopy(result)
            del missing_k["checks"]["both_kernels"]
            with self.assertRaisesRegex(BackendError, "both-kernel check"):
                require_current_certificate(missing_k)


class CheckFreshnessAndNotesGuards(unittest.TestCase):
    def test_implementation_identity_covers_verification_backend_and_binary_hashing(self):
        files = implementation_identity()["files"]
        self.assertIn("../../verification/backend.py", files)
        self.assertIn("../../verification/check.py", files)

    def test_notes_summary_and_extended_require_current_artifacts(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            project = root / "project"
            for name in ("BUILD.bazel", "MODULE.bazel", "antt/antt-project.json", "src/main.rt"):
                path = project / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("synthetic metadata test")
            execution = root / "execution"
            execution.mkdir()
            (execution / "input").write_bytes(b"backend input")
            compiler = execution / "tool"
            compiler.write_bytes(b"synthetic compiler")
            verdict_elf = root / "checked.verdict"
            verdict_elf.write_bytes(b"\x7fELF" + b"\x00" * 60)
            noted_elf = root / "noted.elf"
            noted_elf.write_bytes(verdict_elf.read_bytes())
            notes_log = root / "backend-notes.log"
            notes_log.write_text("\n".join(f"note: fallback {i}" for i in range(70)) + "\n")

            graph = graph_fixture()
            graph["actions"][0]["arguments"][3] = "bazel-out/k8/bin/checked.verdict"
            graph["pathFragments"][3]["label"] = "input"
            graph["depSetOfFiles"][1]["transitiveDepSetIds"] = []
            graph_path = project / "rattle-actions.json"
            graph_path.write_text(json.dumps(graph))
            action = verdict_action(graph)

            notes_check = {
                "status": "checked", "exit_code": 0, "cwd": str(execution),
                "command": notes_arguments(action, noted_elf),
                "log": str(notes_log), "log_sha256": sha256(notes_log),
            }
            artifacts = {
                "action_graph": {"file": str(graph_path), "sha256": sha256(graph_path)},
                "checked.verdict": {"file": str(verdict_elf), "sha256": sha256(verdict_elf)},
                "noted_executable": {"file": str(noted_elf), "sha256": sha256(noted_elf)},
            }
            summary = _notes_summary(notes_check, artifacts)
            self.assertEqual(summary["diagnostic_count"], 70)
            self.assertEqual(len(summary["diagnostics"]), 64)
            self.assertTrue(summary["truncated"])
            self.assertIsNone(summary["matches_checked_executable"])
            self.assertIn("--notes replay", summary["attribution"])

            dev_dir = root / "dev"
            pres_dir = root / "ast-preservation"
            dev_dir.mkdir()
            pres_dir.mkdir()
            for d in (dev_dir, pres_dir):
                (d / "report.json").write_text('{"ok": true}\n')
                (d / "input-ir.json").write_text('{"ir": 1}\n')
                (d / "input-contracts.json").write_text('{"c": 1}\n')

            backend = {
                "project": str(project),
                "generated_inputs": snapshot(project),
                "execution_root": str(execution),
                "action": action,
                "backend_inputs": input_snapshot(execution, action),
                "compiler": {"file": str(compiler), "sha256": sha256(compiler)},
                "artifacts": artifacts,
                "backend_notes": summary,
                "checks": {"backend_notes_capture": notes_check},
            }
            report = {
                "kind": "codegen-development-assessment",
                "outcome": "unproved",
                "implementation": implementation_identity(),
                "configurations": [{
                    "preset": "o3",
                    "source_report": str(dev_dir / "report.json"),
                    "source_report_sha256": sha256(dev_dir / "report.json"),
                    "input_ir_sha256": sha256(dev_dir / "input-ir.json"),
                    "input_contracts_sha256": sha256(dev_dir / "input-contracts.json"),
                    "tools": {
                        "backend": {"preset": "o3", "whole_program": True, "fallback": False},
                        "binaries": {"rattle": {"file": str(compiler), "sha256": sha256(compiler)}},
                    },
                    "profiles": [{"functions": [{"backend": backend}]}],
                }],
                "source_preservation": {
                    "file": str(pres_dir / "report.json"),
                    "file_sha256": sha256(pres_dir / "report.json"),
                    "input_ir_sha256": sha256(pres_dir / "input-ir.json"),
                    "input_contracts_sha256": sha256(pres_dir / "input-contracts.json"),
                },
            }
            self.assertTrue(require_current_artifacts(report))

            # Changing tool policy (fallback=True) invalidates.
            bad_policy = copy.deepcopy(report)
            bad_policy["configurations"][0]["tools"]["backend"]["fallback"] = True
            with self.assertRaisesRegex(BackendError, "backend policy"):
                require_current_artifacts(bad_policy)

            # Mismatch between verdict compiler and pinned rattle binary invalidates.
            other_bin = root / "other-rattle"
            other_bin.write_bytes(b"different compiler")
            bad_rattle = copy.deepcopy(report)
            bad_rattle["configurations"][0]["tools"]["binaries"]["rattle"] = {
                "file": str(other_bin), "sha256": sha256(other_bin),
            }
            with self.assertRaisesRegex(BackendError, "pinned Rattle binary"):
                require_current_artifacts(bad_rattle)

            # Tampering backend_notes diagnostics invalidates.
            bad_notes = copy.deepcopy(report)
            bad_notes["configurations"][0]["profiles"][0]["functions"][0]["backend"]["backend_notes"]["diagnostics"] = []
            with self.assertRaisesRegex(BackendError, "backend notes"):
                require_current_artifacts(bad_notes)

            # Notes capture / noted_executable disagreement invalidates.
            bad_noted = copy.deepcopy(report)
            del bad_noted["configurations"][0]["profiles"][0]["functions"][0]["backend"]["artifacts"]["noted_executable"]
            with self.assertRaisesRegex(BackendError, "noted executable and notes capture"):
                require_current_artifacts(bad_noted)

            # Stripping backend_inputs while keeping artifacts invalidates!
            stripped = copy.deepcopy(report)
            del stripped["configurations"][0]["profiles"][0]["functions"][0]["backend"]["backend_inputs"]
            with self.assertRaisesRegex(BackendError, "missing retained inputs"):
                require_current_artifacts(stripped)

            # Failed backend without backend_inputs still validates its check log hash!
            failed_log = root / "exec-root.log"
            failed_log.write_text("failed\n")
            failed_report = copy.deepcopy(report)
            failed_report["configurations"][0]["profiles"][0]["functions"][0]["backend"] = {
                "outcome": "unproved",
                "checks": {"execution_root": {"status": "unproved", "log": str(failed_log), "log_sha256": sha256(failed_log)}},
            }
            self.assertTrue(require_current_artifacts(failed_report))
            failed_log.write_text("tampered\n")
            with self.assertRaisesRegex(BackendError, "retained backend log changed"):
                require_current_artifacts(failed_report)

            # Divergence of input-ir.json between dev and ast-preservation invalidates!
            (pres_dir / "input-ir.json").write_text('{"ir": 2}\n')
            with self.assertRaisesRegex(BackendError, "preservation input IR changed"):
                require_current_artifacts(report)
            bad_cross = copy.deepcopy(report)
            bad_cross["source_preservation"]["input_ir_sha256"] = sha256(pres_dir / "input-ir.json")
            with self.assertRaisesRegex(BackendError, "differ across preservation boundaries"):
                require_current_artifacts(bad_cross)


if __name__ == "__main__":
    unittest.main()
