"""Compiler and kernel checks requiring the pinned tools or retained project."""

import copy
from dataclasses import replace
import json
import os
from pathlib import Path
import shutil
import subprocess
import unittest

from cpp_contracts.executable.codegen import EntryConfig, ObservableScalarStrategy, kernel_cache_closure
from cpp_contracts.executable.codegen.actions import BackendError, action_graph, sha256
from cpp_contracts.verification.check import _fresh_dependency_cache, snapshot


@unittest.skipUnless(os.environ.get("CODEGEN_REAL_TOOLS") == "1" or os.environ.get("CPP_CONTRACTS_EXECUTION_IMAGE"),
                     "requires pinned real Clang/AnTT environment")
class ObservableEntryProofTests(unittest.TestCase):
    """Actual source, kernel and literal instruction checks without process execution."""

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
        environment = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).resolve().parents[1] / "environment"))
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
        cls.tools = ProofTools(Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle")),
                               Path(os.environ.get("ANTT", "/usr/local/bin/antt")),
                               Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core")),
                               Path(os.environ.get("BAZEL", "/usr/local/bin/bazel")), timeout=120)
        for name, data in (("input-ir.json", cls.ir), ("input-contracts.json", cls.contracts)):
            (artifacts / name).write_text(json.dumps(data, indent=2) + "\n")
        cls.identity = cls.tools.identity(json.loads(cls.inputs[3].read_text()), proof_scope="source-contracts")

    def generate(self, name, arguments):
        project = self.artifacts / name
        manifest = ObservableScalarStrategy(EntryConfig(arguments)).generate(
            self.ir, self.profile["id"], self.function["id"], self.contract,
            self.contracts, project, self.tools.rattle_root, self.tools.antt_root)
        return project, manifest

    def test_observable_entry_both_presets(self):
        from cpp_contracts.executable.codegen import assess, require_current_artifacts
        from cpp_contracts.verification import BuildResources

        tools = replace(self.tools, timeout=3600, build_resources=BuildResources(
            jobs=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_JOBS", "2")),
            memory_mb=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_MEMORY_MB", "12000"))))
        presets = self.artifacts / "presets"
        with _fresh_dependency_cache(presets, by_preset=True):
            report = assess(*self.inputs, presets, tools, entry=EntryConfig((41,)),
                            share_program_checks=True, **self.options)
        self.assertEqual(report["outcome"], "unproved", report.get("reason"))
        self.assertEqual([c["preset"] for c in report["configurations"]], ["dev", "o3"])
        identities = []
        for config in report["configurations"]:
            with self.subTest(preset=config["preset"]):
                function, = [f for p in config["profiles"] for f in p["functions"]]
                self.assertEqual(function["target_id"], self.function["id"])
                self.assertEqual(function["source_outcome"], "proved", config["source_report"])
                backend = function["backend"]
                for check in ("execution_root", "verified_mir_capture", "backend_notes_capture"):
                    self.assertEqual(backend["checks"][check]["status"], "checked", backend["checks"][check])
                graph = action_graph(Path(backend["artifacts"]["action_graph"]["file"]).read_text())
                target, = [t["id"] for t in graph["targets"] if t["label"] == "//:checked"]
                actions = [a for a in graph["actions"] if a["targetId"] == target and a["mnemonic"].startswith("Rattle")]
                self.assertIn("RattleVerdict", [a["mnemonic"] for a in actions])
                for action in actions:
                    self.assertIn("no-cache", [item["key"] for item in action["executionInfo"]], action["mnemonic"])
                observation = backend["observation"]
                self.assertEqual(observation["outcome"], "unproved", observation.get("reason"))
                self.assertEqual(observation["checks"]["elaboration"]["status"], "checked")
                self.assertEqual(observation["checks"]["both_kernels"]["status"], "checked")
                artifacts = backend["artifacts"]
                self.assertEqual(observation["elf_sha256"], artifacts["checked"]["sha256"])
                for key in ("checked.verdict", "noted_executable"):
                    self.assertEqual(artifacts[key]["sha256"], artifacts["checked"]["sha256"])
                program = (Path(backend["project"]) / "src/main.rt").read_text()
                self.assertIn("let observed = verified(41u32)", program)
                mir = artifacts["verified_mir"]
                self.assertEqual(mir["layer_match"]["theorems"][-1]["sha256"], artifacts["checked.theorem"]["sha256"])
                program_check = backend["program"]
                self.assertEqual(program_check["run"]["command"][1:9],
                                 ["--kernel", "both", "-j", "4", "--process-memory", "10GiB",
                                  "--step-limit", "200000000"])
                self.assertEqual(len(program_check["inputs"]), 17)
                self.assertEqual(program_check["result"]["outcome"], "unproved")
                statement, = program_check["result"]["root_records"]
                self.assertEqual(statement["name"], "Program.theorem")
                self.assertEqual(len(mir["layer_match"]["ordered_layers"]), 14)
                self.assertEqual(program_check["result"]["kernel_exit"], 0)
                self.assertIs(program_check["result"]["global_rejection"], False)
                self.assertEqual(program_check["run"]["exit_code"], 0)
                self.assertIs(program_check["constructive_isolation"]["allow_axioms_flags_used"], False)
                identities.append((config["source_inputs_fingerprint"], mir["main"],
                                   [layer["unit_sha256"] for layer in mir["layer_match"]["ordered_layers"]]))
        self.assertEqual(len(identities), 2)
        self.assertEqual(*identities)
        dev_program, o3_program = [c["profiles"][0]["functions"][0]["backend"]["program"]
                                   for c in report["configurations"]]
        self.assertNotIn("reused_from", dev_program)
        self.assertEqual(o3_program["reused_from"], "dev")
        self.assertEqual(o3_program["run"], dev_program["run"])
        preservation = json.loads(Path(report["source_preservation"]["file"]).read_text())
        source, = [f for p in preservation["profiles"] for f in p["functions"]]
        self.assertEqual(source["target_id"], self.function["id"])
        self.assertTrue(source["relations"])
        for relation in source["relations"]:
            self.assertEqual(relation["checks"]["both_kernels"]["status"], "checked")
        self.assertTrue(require_current_artifacts(report))
        from cpp_contracts.executable.codegen.elf import reify_elf
        from unittest.mock import patch
        from cpp_contracts.executable.codegen import observation as proof

        # Only the negative cases share dependencies. Keep each rejected module
        # and its declaration records with its log, outside the next check.
        dependencies = self.artifacts / "mutation-dependencies"
        dependencies.mkdir()

        def check_mutation(backend, executable, name, expected):
            directory = self.artifacts / name
            with patch.object(proof, "_fresh_cache", return_value=dependencies):
                result = proof.check_observation(backend["project"], executable, EntryConfig((41,)), tools, directory)
            check = result["checks"]["elaboration"]
            self.assertEqual(check["exit_code"], 1)
            self.assertIn(f"TypeMismatch: in `{expected}`", Path(check["log"]).read_text())
            self.assertNotIn("both_kernels", result["checks"])
            cache = directory / "cache"
            (cache / "records").mkdir(parents=True)
            for relative in ("artifact_entry.oantt", "records/artifact_entry.decls.oantt"):
                (dependencies / relative).rename(cache / relative)

        dev, o3 = report["configurations"]
        for config, name, offset, declined in (
            (dev, "checked::main", 1, "decodes_load"),
            (o3, "checked::main", 5, "decodes_return"),
            (dev, "_start", -19, "decodes_call"),
            (o3, "_start", -11, "decodes_exit"),
        ):
            function, = [f for p in config["profiles"] for f in p["functions"]]
            backend = function["backend"]
            executable = Path(backend["artifacts"]["checked"]["file"])
            with self.assertRaisesRegex(BackendError, "relabelled"):
                proof.require_current_observation(dict(backend["observation"], pending=[]), backend, [41])
            symbol, = [s for s in reify_elf(executable)["symbols"] if s["name"] == name]
            if offset < 0:
                offset += symbol["size"]
            changed = bytearray(executable.read_bytes())
            changed[symbol["offset"] + offset] ^= 1
            path = self.artifacts / (declined + ".elf")
            path.write_bytes(changed)
            check_mutation(backend, path, declined, declined)

        # Change one model assumption or claim at a time, keeping all ELF and source bytes intact.
        backend = dev["profiles"][0]["functions"][0]["backend"]
        altered = copy.deepcopy(backend["program"])
        altered["result"]["root_records"][0]["statement"] += " changed"
        from cpp_contracts.executable.codegen.program import require_current_program
        graph = action_graph(Path(backend["artifacts"]["action_graph"]["file"]).read_text())
        with self.assertRaisesRegex(BackendError, "changed Program evidence"):
            require_current_program(dict(backend, program=altered), graph, dev["tools"]["binaries"]["antt-core"],
                                    backend["artifacts"]["verified_mir"],
                                    antt_root=self.tools.antt_root,
                                    antt_binary=dev["tools"]["binaries"]["antt"],
                                    expected_antt_library=dev["tools"]["antt_library"])
        stack = proof.STACK.read_text()
        saved = "saved_ip = Loc-place slot (ofNat 64 (ELF_ET_DYN_BASE + site_address + 5))"
        task = "KernelTask-new 0 (1 # 64) (0 # 64) (0 # 64)"
        denied = "record (" + task + ") { seccomp = λ _ _. some X86User.Linux.State.SeccompAction.killProcess }"
        for name, expected, replacement in (
            ("wrong-stack", saved, saved.replace("+ 5", "+ 6")),
            ("denied-exit", task, denied),
            ("wrong-status", "(last x).status ≡ some (ExitStatus.exited (ofNat 8 status))",
             "(last x).status ≡ some (ExitStatus.exited (ofNat 8 (status + 1)))"),
        ):
            with self.subTest(mutation=name):
                damaged = self.artifacts / (name + ".antt")
                self.assertEqual(stack.count(expected), 1)
                damaged.write_text(stack.replace(expected, replacement))
                with patch.object(proof, "STACK", damaged):
                    check_mutation(backend, backend["artifacts"]["checked"]["file"], name, "stack_result")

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
