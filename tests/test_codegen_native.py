"""Compiler and kernel checks requiring the pinned tools or retained project."""

import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import unittest

from cpp_contracts.executable.codegen import EntryConfig, ObservableScalarStrategy, kernel_cache_closure
from cpp_contracts.executable.codegen.actions import BackendError, action_graph, sha256
from cpp_contracts.verification.check import snapshot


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
