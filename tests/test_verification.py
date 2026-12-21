"""Actual Clang input, generated semantics and real proof-tool regressions.

Proof checks are skipped when their executable is absent. Such a partial run is
never acceptance evidence for #9; final acceptance requires the pinned image.
"""

import copy
import errno
from dataclasses import replace
import json
import os
import signal
import sys
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.inventory import inventory
from cpp_contracts.ir import extract_ir
from cpp_contracts.ir.execute import execute
from cpp_contracts.verification.check import ProofTools, provenance, source_inputs
from cpp_contracts.verification import (assess_source_contracts, BackendConfig, backend_identity, BuildResources,
                                       GeneratedProject, rattle_build_file, ScalarStrategy, VerificationError, verify)
from cpp_contracts.verification.backend import validate_verdict_action_graph
from cpp_contracts.verification.strategy import select_backend, validate_manifest, verification_input_fingerprint
from cpp_contracts.verification.generate import generate, generate_counterexample, Unsupported


ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))
RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
ANTT_CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
BAZEL = Path(os.environ.get("BAZEL", "/usr/local/bin/bazel"))
TEST_BUILD_RESOURCES = BuildResources(
    jobs=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_JOBS", "2")),
    memory_mb=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_MEMORY_MB", "12000")))


def proof_tools(*arguments, **keywords):
    """One explicit scheduling policy for every real tool invocation in this suite."""
    return ProofTools(*arguments, build_resources=TEST_BUILD_RESOURCES, **keywords)


def checker_identity(pid):
    text = Path(f"/proc/{pid}/stat").read_text()
    fields = text[text.rfind(")") + 2:].split()
    return {"pid": pid, "start_ticks": fields[19], "state": fields[0]}


def mutate_live_checker(process, identity, mutation, *, timeout=5):
    """Hold this owned invocation across mutation; stale log text is insufficient."""
    if process.poll() is not None:
        raise AssertionError("checker already exited before mutation")
    descriptor = os.pidfd_open(process.pid)
    try:
        current = checker_identity(process.pid)
        if (identity["pid"] != process.pid or current["start_ticks"] != identity["start_ticks"]
                or os.getpgid(process.pid) != process.pid):
            raise AssertionError("checker process identity or owned session changed")
        signal.pidfd_send_signal(descriptor, signal.SIGSTOP)
        try:
            deadline = time.monotonic() + timeout
            while True:
                before = checker_identity(process.pid)
                if before["start_ticks"] != identity["start_ticks"] or before["state"] == "Z":
                    raise AssertionError("checker exited or changed before mutation")
                if before["state"] == "T":
                    break
                if time.monotonic() >= deadline:
                    raise TimeoutError("checker did not acknowledge stop within the local bound")
                time.sleep(0.01)
            began = time.time_ns()
            mutation()
            ended = time.time_ns()
            after = checker_identity(process.pid)
            if after["start_ticks"] != identity["start_ticks"] or after["state"] != "T":
                raise AssertionError("checker was not held across mutation")
            return {"before": before, "after": after, "mutation_begin_ns": began,
                    "mutation_end_ns": ended, "command": list(map(str, process.args))}
        finally:
            try:
                signal.pidfd_send_signal(descriptor, signal.SIGCONT)
            except ProcessLookupError:
                pass
    finally:
        os.close(descriptor)


CONDITIONS = {
    "identity": ("true", "result == old(x)"),
    "larger": ("true", "result >= x && result >= y"),
    "increment": ("x < 4294967295", "result == x + 1"),
    "wrap": ("true", "result == machine(x + 1)"),
    "product": ("x <= 100 && y <= 100", "result == x * y"),
    "conditional": ("true", "result == (x != 0 ? x : y)"),
    "narrow": ("true", "result < 4294967296"),
    "broken": ("x < 4294967294", "result == x + 1"),
}


class SourceOnlyScalarStrategy(ScalarStrategy):
    """Exercise honest component-only generation without an executable emitter."""

    @staticmethod
    def generate(*arguments):
        raise Unsupported("independent executable emitter is not available")

    @staticmethod
    def generate_source_contracts(ir, profile_id, function_id, contract, contracts, directory, rattle_root, antt_root):
        manifest = ScalarStrategy.generate(ir, profile_id, function_id, contract, contracts,
                                           directory, rattle_root, antt_root)
        retained = tuple(name for name in manifest.files if name.startswith(("antt/", "specification/")))
        for name in set(manifest.files) - set(retained):
            (Path(directory) / name).unlink()
        return replace(manifest, files=retained)


class VerificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        artifacts = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        cls.keep_artifacts = bool(artifacts)
        if artifacts:
            Path(artifacts).mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="verification-", dir=artifacts, delete=not cls.keep_artifacts)
        cls.root = Path(cls.temporary.name) / "source"
        shutil.copytree(Path(__file__).parent / "fixtures/verification", cls.root)
        cls.database = cls.root / "compile_commands.json"
        cls.database.write_text(json.dumps([{"directory": str(cls.root), "file": "src/cases.cc",
                                            "arguments": ["clang++", "-c", "src/cases.cc"]}]))
        subprocess.run(["git", "init", "-q", str(cls.root)], check=True)
        subprocess.run(["git", "-C", str(cls.root), "add", "."], check=True)
        subprocess.run(["git", "-C", str(cls.root), "-c", "commit.gpgsign=false", "-c", "user.name=Verification fixture",
                        "-c", "user.email=verification@example.invalid", "commit", "-qm", "Record actual C++ proof fixtures"], check=True)
        cls.inputs = (cls.root, cls.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
        cls.options = {"selected_profiles": ["c++23-dev"], "include_prefixes": ["src"]}
        cls.inventory = inventory(*cls.inputs, **cls.options)
        if cls.inventory["profiles"][0]["status"] != "inventoried":
            raise AssertionError(cls.inventory)
        scaffold(cls.inventory)
        for entry in cls.inventory["profiles"][0]["functions"]:
            name = entry["qualified_name"].split("::")[-1]
            pre, post = CONDITIONS.get(name, ("true", "true"))
            path = cls.root / (entry["owner"]["file"] + ".contracts.hpp")
            declaration = stub(entry)[0]
            path.write_text(path.read_text().replace("//@ status pending\n" + declaration,
                "//@ status ready\n//@ requires " + pre + "\n//@ ensures " + post +
                "\n//@ throws false\n//@ modifies nothing\n" + declaration))
        cls.contracts = lint(cls.inventory)
        if cls.contracts["status"] != "passed":
            raise AssertionError(cls.contracts["diagnostics"])
        cls.ir = extract_ir(*cls.inputs, **cls.options)
        cls.profile = cls.ir["profiles"][0]
        cls.functions = {f["qualified_name"].split("::")[-1]: f for f in cls.profile["functions"]}
        cls.joined = {entry["target_id"]: entry for entry in cls.contracts["contracts"]}
        cls.native = Path(cls.temporary.name) / "native"
        subprocess.run(["clang++", "-std=c++23", "-O1", cls.root / "src/cases.cc", cls.root / "driver.cc", "-o", cls.native], check=True)

    @classmethod
    def tearDownClass(cls):
        if not cls.keep_artifacts:
            cls.temporary.cleanup()

    def project(self, name):
        root = Path(tempfile.mkdtemp(dir=self.temporary.name))
        project = root / "project"
        function = self.functions[name]
        ScalarStrategy.generate(self.ir, self.profile["id"], function["id"], self.joined[function["id"]],
                                self.contracts, project, RATTLE, RATTLE.parent / "antt")
        return project

    def test_strategy_manifest_cannot_supply_a_verdict_or_change_the_semantics(self):
        function = self.functions["identity"]
        contract = self.joined[function["id"]]
        project = Path(tempfile.mkdtemp(dir=self.temporary.name)) / "project"
        manifest = ScalarStrategy.generate(self.ir, self.profile["id"], function["id"], contract,
                                           self.contracts, project, RATTLE, RATTLE.parent / "antt")
        expected = verification_input_fingerprint(self.ir, self.profile["id"], function["id"], contract, self.contracts)
        validate_manifest(manifest, semantics=self.ir["semantics"], input_fingerprint=expected, project=project)
        for invalid in ({"outcome": "proved"}, replace(manifest, semantics="other.v1"),
                        replace(manifest, input_fingerprint="stale"), replace(manifest, source_contracts=("std.Nat.add_comm",)),
                        replace(manifest, files=("../unrelated.antt",))):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                validate_manifest(invalid, semantics=self.ir["semantics"], input_fingerprint=expected, project=project)
        build = project / "BUILD.bazel"
        build.write_text(build.read_text().replace('name = "checked",', 'name = "checked", proved = False,'))
        with self.assertRaises(ValueError):
            validate_manifest(manifest, semantics=self.ir["semantics"], input_fingerprint=expected, project=project)

    def test_backend_selection_binds_exact_safe_build_and_rejects_flag_mutations(self):
        for invalid in ({"preset": "baseline"}, {"preset": "dev", "whole_program": True},
                        {"fallback": 1}, {"whole_program": "false"}, {"preset": "o3 --unproved"}):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                BackendConfig(**invalid)
        with self.assertRaises(ValueError):
            backend_identity({"preset": "o3", "status": "checked"})
        function = self.functions["identity"]
        contract = self.joined[function["id"]]
        for config in (BackendConfig(), BackendConfig("o3"), BackendConfig("o3", True), BackendConfig("o3", True, True)):
            with self.subTest(config=config):
                project = Path(tempfile.mkdtemp(dir=self.temporary.name)) / "project"
                manifest = ScalarStrategy.generate(self.ir, self.profile["id"], function["id"], contract,
                                                   self.contracts, project, RATTLE, RATTLE.parent / "antt")
                arguments = dict(semantics=self.ir["semantics"], project=project,
                                 input_fingerprint=manifest.input_fingerprint)
                selected = select_backend(manifest, backend=config, **arguments)
                self.assertEqual(selected.backend, config)
                self.assertEqual((project / "BUILD.bazel").read_text(), rattle_build_file(config))
                self.assertNotEqual(backend_identity(config)["fingerprint"], backend_identity(replace(config, fallback=not config.fallback))["fingerprint"])
                for injection in ('proved = False, ', 'axioms = ["Prim.Axiom.lem"], ',
                                  'unproved = ["verified"], ', 'baseline = True, '):
                    (project / "BUILD.bazel").write_text(rattle_build_file(config).replace('name = "checked", ', 'name = "checked", ' + injection))
                    with self.assertRaises(ValueError):
                        select_backend(selected, backend=config, **arguments)
                    with self.assertRaises(VerificationError):
                        proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL, backend=config).check(project, manifest=selected)
                (project / "BUILD.bazel").write_text(rattle_build_file(config))
                with self.assertRaises(VerificationError):
                    proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL, backend=replace(config, fallback=not config.fallback)).check(project, manifest=selected)
                module = project / "MODULE.bazel"
                module.write_text(module.read_text().replace(str(RATTLE.resolve()), "/unrelated/compiler"))
                with self.assertRaises(VerificationError):
                    proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL, backend=config).check(project, manifest=selected)
        # Missing or unrelated action captures cannot certify a backend association.
        graph = Path(self.temporary.name) / "invalid-actions.json"
        for data in ({}, {"actions": [{"mnemonic": "RattleVerdict", "arguments": ["rattle", "verdict"]}]}):
            graph.write_text(json.dumps(data))
            with self.assertRaises(ValueError):
                validate_verdict_action_graph(graph, BackendConfig())

    def antt(self, project, *, counterexample=False):
        tools = proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL)
        if counterexample:
            return tools.check_counterexample(project)
        cache = project / "proof-cache"
        cache.mkdir()
        process = subprocess.run([ANTT, "check", "src"], cwd=project / "antt", capture_output=True, text=True,
                                 env={**os.environ, "ANTT_CACHE_DIR": str(cache)}, timeout=120)
        return process, cache

    def test_interrupted_checker_is_terminated_with_its_descendant(self):
        directory = Path(tempfile.mkdtemp(dir=self.temporary.name))
        marker = directory / "processes.json"
        checker = directory / "checker.py"
        checker.write_text("import json, os, pathlib, subprocess, sys, time\n"
            "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
            "marker = pathlib.Path(sys.argv[1])\n"
            "pending = marker.with_suffix('.pending')\n"
            "record = json.dumps([os.getpid(), child.pid])\n"
            "with pending.open('w') as output:\n"
            "    output.write(record[:1]); output.flush()\n"
            "    time.sleep(0.05)\n"
            "    output.write(record[1:])\n"
            "pending.replace(marker)\n"
            "time.sleep(60)\n")
        driver = directory / "driver.py"
        driver.write_text("import pathlib, sys\nfrom cpp_contracts.verification.check import invoke\n"
            "try:\n    invoke([sys.executable, sys.argv[1], sys.argv[2]], pathlib.Path(sys.argv[1]).parent, "
            "pathlib.Path(sys.argv[1]).with_suffix('.log'), timeout=30)\n"
            "except KeyboardInterrupt:\n    raise SystemExit(42)\n")
        processes = []
        process = subprocess.Popen([sys.executable, driver, checker, marker], start_new_session=True,
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        def running(pid):
            try:
                text = Path(f"/proc/{pid}/stat").read_text()
            except FileNotFoundError:
                return False
            return text[text.rfind(")") + 2:].split()[0] != "Z"
        try:
            deadline = time.monotonic() + 10
            while not marker.exists() and time.monotonic() < deadline:
                if process.poll() is not None:
                    self.fail("checker driver exited before starting its child")
                time.sleep(0.01)
            self.assertTrue(marker.exists(), "checker did not start within the local bound")
            processes = json.loads(marker.read_text())
            self.assertEqual(os.getpgid(processes[0]), processes[0])
            process.send_signal(signal.SIGINT)
            self.assertEqual(process.wait(timeout=10), 42)
            deadline = time.monotonic() + 5
            while any(running(pid) for pid in processes) and time.monotonic() < deadline:
                time.sleep(0.01)
            self.assertFalse(any(running(pid) for pid in processes), processes)
        finally:
            try:
                if process.poll() is None:
                    process.send_signal(signal.SIGINT)
                    try:
                        process.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait(timeout=5)
            finally:
                if not processes and marker.exists():
                    try:
                        processes = json.loads(marker.read_text())
                    except (OSError, ValueError):
                        pass
                if processes:
                    try:
                        os.killpg(processes[0], signal.SIGKILL)
                    except ProcessLookupError:
                        pass

    @unittest.skipUnless(RATTLE.is_dir(), "requires pinned proof repository identity")
    def test_actual_declaration_groups_are_unsupported_at_top_and_nested_scopes(self):
        directory = Path(tempfile.mkdtemp(dir=self.temporary.name))
        root = directory / "source"
        (root / "src").mkdir(parents=True)
        source = root / "src/declarations.cc"
        source.write_text("unsigned top(unsigned x) { unsigned y = (throw x, 0u); }\n"
                          "unsigned nested(unsigned x) { { unsigned y = (throw x, 0u); } }\n")
        subprocess.run(["clang++", "-std=c++23", "-fsyntax-only", source], check=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        database = root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(root), "file": "src/declarations.cc",
                                         "arguments": ["clang++", "-c", "src/declarations.cc"]}]))
        inputs = (root, database, *self.inputs[2:])
        original = inventory(*inputs, **self.options)
        scaffold(original)
        for function in original["profiles"][0]["functions"]:
            path = root / (function["owner"]["file"] + ".contracts.hpp")
            declaration = stub(function)[0]
            path.write_text(path.read_text().replace("//@ status pending\n" + declaration,
                "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing\n" + declaration))
        ir, contracts, joined = source_inputs(*inputs, **self.options)
        functions = ir["profiles"][0]["functions"]
        self.assertEqual(len(functions), 2)
        for function in functions:
            self.assertEqual(function["closure_status"], "extracted")
            body = function["body"]
            if function["qualified_name"] == "nested":
                body = body["statements"][0]
            self.assertIsInstance(body["statements"][0], list)
            with self.subTest(function=function["qualified_name"]), self.assertRaisesRegex(Unsupported, "declaration groups"):
                generate(function, joined["c++23-dev", function["id"]], directory / function["qualified_name"],
                         RATTLE, RATTLE.parent / "antt")
        report = verify(*inputs, directory / "verification", proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL), **self.options)
        self.assertEqual(report["status"], "incomplete")
        self.assertEqual([f["outcome"] for f in report["profiles"][0]["functions"]], ["unsupported", "unsupported"])
        self.assertTrue((directory / "verification/report.json").is_file())

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file(), "requires actual source checker receipt")
    def test_missing_optional_counterexample_generator_retains_completed_receipt(self):
        # UNIT control flow only: the synthetic MIR marker below is not proof
        # evidence. It never contributes to genuine MIR acceptance counts.
        class NoCounterexampleStrategy:
            protocol_version = ScalarStrategy.protocol_version
            semantics = ScalarStrategy.semantics
            schema_version = ScalarStrategy.schema_version
            extension = None
            external_assumptions = ()
            identity = staticmethod(ScalarStrategy.identity)
            generate = staticmethod(ScalarStrategy.generate)

        tools = proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL)
        completed = tools.check(self.project("broken"), proof_scope="source-contracts")
        self.assertEqual(completed["outcome"], "unproved")
        self.assertEqual(completed["checks"]["source_contract"]["exit_code"], 1)
        self.assertEqual(completed["checks"]["ir_to_rattle_mir"]["status"], "unproved")
        completed["checks"]["ir_to_rattle_mir"] = {
            "status": "checked", "reason": "UNIT-ONLY synthetic branch marker; no MIR proof ran"}
        directory = Path(tempfile.mkdtemp(dir=self.temporary.name)) / "unit-only-report"
        with patch.object(ProofTools, "check", side_effect=lambda *args, **kwargs: copy.deepcopy(completed)):
            report = verify(*self.inputs, directory, tools, strategy=NoCounterexampleStrategy(),
                            counterexamples={self.functions["broken"]["id"]: [0]}, **self.options)
        target = next(f for f in report["profiles"][0]["functions"] if f["target_id"] == self.functions["broken"]["id"])
        self.assertEqual(target["outcome"], "unproved")
        self.assertEqual(target["counterevidence"], {"status": "unproved", "reason": "strategy has no counterexample generator"})
        retained = json.loads((directory / target["binding"]["fingerprint"] / "result.json").read_text())
        self.assertEqual(retained["checks"], completed["checks"])
        self.assertEqual(retained["outcome"], "unproved")
        self.assertEqual(retained["counterevidence"], target["counterevidence"])
        self.assertIn("obligations", retained)
        self.assertEqual(report["status"], "incomplete")

    def test_generate_exact_ir_and_universal_correspondence_clause(self):
        for name in CONDITIONS:
            with self.subTest(name=name):
                project = self.project(name)
                program = (project / "src/main.rt").read_text()
                self.assertIn("ensures { result ≡ specs.source", program)
                self.assertNotIn("requires", program)
                self.assertNotIn("unproved", (project / "BUILD.bazel").read_text())
                self.assertIn("run program", (project / "specs/Lib.antt").read_text())
                self.assertEqual((project / "specs/Scalar.antt").read_bytes(),
                                 (project / "specification/src/Scalar.antt").read_bytes())

    def test_incomplete_and_unsupported_dependencies_never_become_axioms(self):
        for name in ("caller", "incomplete", "missing", "loop"):
            function = self.functions[name]
            with self.subTest(name=name), self.assertRaises(Unsupported):
                generate(function, self.joined[function["id"]], Path(self.temporary.name) / name, RATTLE, RATTLE.parent / "antt")

    def test_signed_or_mathematical_subtraction_are_explicitly_unsupported(self):
        function = copy.deepcopy(self.functions["identity"])
        function["result_type"]["signed"] = True
        with self.assertRaises(Unsupported):
            generate(function, self.joined[function["id"]], Path(self.temporary.name) / "signed", RATTLE, RATTLE.parent / "antt")
        from cpp_contracts.contracts import parse_expression
        contract = copy.deepcopy(self.joined[self.functions["identity"]["id"]])
        contract["predicates"]["ensures"] = [parse_expression("result == x - 1", {"x": self.functions["identity"]["result_type"], "result": self.functions["identity"]["result_type"]}, {})]
        with self.assertRaises(Unsupported):
            generate(self.functions["identity"], contract, Path(self.temporary.name) / "subtraction", RATTLE, RATTLE.parent / "antt")

    def test_native_differential_traces_are_from_original_compiled_bodies(self):
        samples = {"identity": [[0], [4294967295]], "larger": [[0, 1], [9, 2], [5, 5]],
                   "increment": [[0], [4294967294]], "wrap": [[4294967295]], "product": [[7, 9]],
                   "conditional": [[0, 7], [4, 9]], "narrow": [[0], [4294967295], [4294967296], [4294967297], [18446744073709551615]], "broken": [[0]]}
        for name, inputs in samples.items():
            for values in inputs:
                with self.subTest(name=name, inputs=values):
                    result = execute(self.ir, self.profile["id"], self.functions[name]["id"], values)
                    self.assertEqual(result["outcome"]["kind"], "normal")
                    actual = subprocess.run([self.native, name, *map(str, values + [0] * (2 - len(values)))],
                                            check=True, text=True, capture_output=True)
                    self.assertEqual(int(actual.stdout), result["outcome"]["value"])

    def test_binding_changes_for_contract_model_profile_tool_and_implementation(self):
        function = self.functions["identity"]
        contract = self.joined[function["id"]]
        def binding(ir=self.ir, profile=self.profile, function=function, contract=contract, contracts=self.contracts, tools=None):
            return provenance(ir, profile, function, contract, contracts, tools or {"checker_binary_sha256": "a"})["fingerprint"]
        original = binding()
        for key in ("source_fingerprint", "dependency_fingerprint", "ir_fingerprint"):
            self.assertNotEqual(original, binding(function={**function, key: "changed"}))
        self.assertNotEqual(original, binding(contract={**contract, "contract_fingerprint": "changed"}))
        self.assertNotEqual(original, binding(contract={**contract, "models": {"unproved": {}}}))
        self.assertNotEqual(original, binding(profile={**self.profile, "input_fingerprint": "changed"}))
        self.assertNotEqual(original, binding(tools={"checker_binary_sha256": "b"}))
        self.assertNotEqual(original, binding(ir={**self.ir, "implementation": {"fingerprint": "changed"}}))
        class ConditionalScalarStrategy(ScalarStrategy):
            external_assumptions = ("explicit-strategy-boundary-v1",)
        conditional = provenance(self.ir, self.profile, function, contract, self.contracts, {},
                                 strategy=ConditionalScalarStrategy())
        self.assertIn("explicit-strategy-boundary-v1", conditional["external_assumptions"])

    def test_stale_source_and_contract_join_is_rejected(self):
        root = Path(self.temporary.name) / "changed-source"
        shutil.copytree(self.root, root)
        database = root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(root), "file": "src/cases.cc", "arguments": ["clang++", "-c", "src/cases.cc"]}]))
        path = root / "src/cases.cc"
        path.write_text(path.read_text().replace("return x + 1u;", "return x + 3u;"))
        from cpp_contracts.verification import VerificationError
        with self.assertRaises(VerificationError):
            source_inputs(root, database, *self.inputs[2:], **self.options)

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file(), "requires real pinned AnTT tools")
    def test_actual_high_level_component_assessment_never_certifies_missing_mir(self):
        output = Path(tempfile.mkdtemp(dir=self.temporary.name)) / "assessment"
        tools = proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL)
        report = assess_source_contracts(*self.inputs, output, tools, **self.options,
                                        counterexamples={self.functions["broken"]["id"]: [0]})
        self.assertEqual(report["kind"], "source-contract-assessment")
        self.assertEqual(report["status"], "unproved")
        functions = {f["qualified_name"].split("::")[-1]: f for f in report["profiles"][0]["functions"]}
        for name in CONDITIONS.keys() - {"broken"}:
            item = functions[name]
            self.assertEqual(item["outcome"], "unproved", item)
            self.assertEqual(item["checks"]["source_contract"]["status"], "checked", item)
            self.assertEqual(item["checks"]["source_contract_kernel"]["status"], "checked", item)
            self.assertEqual(item["checks"]["ir_to_rattle_mir"]["status"], "unproved", item)
        self.assertEqual(functions["broken"]["outcome"], "unproved")
        self.assertNotIn("counterevidence", functions["broken"])
        self.assertFalse(any(f["outcome"] in {"proved", "violated"} for f in functions.values()))
        self.assertTrue((output / "report.json").is_file())
        self.assertEqual(report["profiles"][1]["status"], "unexamined")
        self.assertEqual(report["strategy"]["semantics"], self.ir["semantics"])
        with self.assertRaises(VerificationError):
            assess_source_contracts(*self.inputs, output, tools, **self.options)

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file(), "requires real pinned AnTT tools")
    def test_actual_source_only_strategy_needs_no_placeholder_rattle_program(self):
        output = Path(tempfile.mkdtemp(dir=self.temporary.name)) / "source-only"
        strategy = SourceOnlyScalarStrategy()
        report = assess_source_contracts(*self.inputs, output, proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL),
                                        strategy=strategy, **self.options)
        self.assertEqual(report["status"], "unproved")
        identity = next(f for f in report["profiles"][0]["functions"] if f["qualified_name"] == "checked::identity")
        project = output / identity["binding"]["fingerprint"]
        self.assertEqual(identity["outcome"], "unproved")
        self.assertEqual(identity["checks"]["source_contract_kernel"]["status"], "checked", identity)
        self.assertFalse((project / "src/main.rt").exists())
        self.assertFalse((project / "BUILD.bazel").exists())
        self.assertFalse((project / "rattle.log").exists())
        with self.assertRaises(Unsupported):
            strategy.generate()
        with self.assertRaises(ValueError):
            validate_manifest(GeneratedProject(**identity["manifest"]), semantics=self.ir["semantics"],
                              input_fingerprint=identity["manifest"]["input_fingerprint"], project=project)

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file(), "requires real pinned AnTT tools")
    def test_actual_o3_component_assessment_binds_configuration_without_claiming_codegen(self):
        output = Path(tempfile.mkdtemp(dir=self.temporary.name)) / "o3-assessment"
        config = BackendConfig("o3", True, False)
        tools = proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL, backend=config)
        report = assess_source_contracts(*self.inputs, output, tools, **self.options)
        self.assertEqual(report["status"], "unproved")
        self.assertEqual(report["backend"], backend_identity(config))
        identity = next(f for f in report["profiles"][0]["functions"] if f["qualified_name"] == "checked::identity")
        self.assertEqual(identity["outcome"], "unproved")
        self.assertEqual(identity["checks"]["source_contract_kernel"]["status"], "checked")
        self.assertEqual(identity["binding"]["tools"]["backend"], backend_identity(config))
        self.assertEqual(identity["manifest"]["backend"], {"preset": "o3", "whole_program": True, "fallback": False})
        self.assertEqual((output / identity["binding"]["fingerprint"] / "BUILD.bazel").read_text(), rattle_build_file(config))
        self.assertNotIn("backend_action_graph", identity["checks"])
        self.assertNotIn("artifacts", identity["checks"]["ir_to_rattle_mir"])
        self.assertNotEqual(tools.identity(json.loads(self.inputs[3].read_text()), proof_scope="source-contracts"),
                            replace(tools, backend=BackendConfig()).identity(json.loads(self.inputs[3].read_text()), proof_scope="source-contracts"))

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file(), "requires real pinned AnTT tools")
    def test_actual_antt_contracts_and_both_kernels(self):
        for name in ("identity", "larger", "increment", "wrap", "product", "conditional", "narrow"):
            with self.subTest(name=name):
                project = self.project(name)
                checked, cache = self.antt(project)
                self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                core = subprocess.run([ANTT_CORE, "--kernel", "both", "--allow-native-ext", "nat", "--show", "obligations.source_contract", cache],
                                      capture_output=True, text=True, timeout=120)
                self.assertEqual(core.returncode, 0, core.stdout + core.stderr)
                self.assertIn("obligations.source_contract", core.stdout)

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file(), "requires real pinned AnTT tools")
    def test_incorrect_contract_rejected_and_counterevidence_checked(self):
        project = self.project("broken")
        checked, _ = self.antt(project)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        function = self.functions["broken"]
        # A genuinely checked proof of a different implementation cannot
        # certify this actual C++ body, even when attached as a nearby proof.
        unrelated = self.project("increment")
        accepted, _ = self.antt(unrelated)
        self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
        from cpp_contracts.verification.check import file_hash
        proof_file = unrelated / "antt/src/Lib.antt"
        contract = copy.deepcopy(self.joined[function["id"]])
        contract["proof"] = {"file": "handwritten.antt", "sha256": file_hash(proof_file), "status": "unproved"}
        counterpart = Path(tempfile.mkdtemp(dir=self.temporary.name)) / "counterpart"
        generate(function, contract, counterpart, RATTLE, RATTLE.parent / "antt")
        (counterpart / "handwritten.antt").write_text(proof_file.read_text())
        refused, _ = self.antt(counterpart)
        self.assertEqual(refused.returncode, 1, refused.stdout + refused.stderr)
        evidence = generate_counterexample(function, self.joined[function["id"]], project, [0], RATTLE.parent / "antt")
        result = self.antt(evidence, counterexample=True)
        self.assertEqual(result["status"], "checked", result)
        with self.assertRaises(ValueError):
            generate_counterexample(function, self.joined[function["id"]], project, [2 ** 32], RATTLE.parent / "antt")

    def _fresh_race_inputs(self):
        directory = Path(tempfile.mkdtemp(dir=self.temporary.name))
        root = directory / "source"
        (root / "src").mkdir(parents=True)
        source = root / "src/identity.cc"
        source.write_text("unsigned identity(unsigned x) noexcept { return x; }\n")
        database = root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(root), "file": "src/identity.cc",
                                         "arguments": ["clang++", "-c", "src/identity.cc"]}]))
        subprocess.run(["git", "init", "-q", root], check=True)
        subprocess.run(["git", "-C", root, "add", "."], check=True)
        subprocess.run(["git", "-C", root, "-c", "commit.gpgsign=false", "-c", "user.name=Verification fixture",
                        "-c", "user.email=verification@example.invalid", "commit", "-qm", "Record source freshness fixture"], check=True)
        inputs = (root, database, *self.inputs[2:])
        report = inventory(*inputs, **self.options)
        scaffold(report)
        entry = report["profiles"][0]["functions"][0]
        annotation = root / (entry["owner"]["file"] + ".contracts.hpp")
        declaration = stub(entry)[0]
        annotation.write_text(annotation.read_text().replace("//@ status pending\n" + declaration,
            "//@ status ready\n//@ requires true\n//@ ensures result == old(x)\n//@ throws false\n//@ modifies nothing\n" + declaration))
        self.assertEqual(lint(report)["status"], "passed")
        return inputs, source, directory / "verification"

    def _check_actual_freshness_race(self, inputs, output, tools, mutation):
        stop, triggered = threading.Event(), threading.Event()
        failures, registered, handshakes = [], [], []
        original_popen = subprocess.Popen
        def capture_checker(arguments, *positional, **keywords):
            process = original_popen(arguments, *positional, **keywords)
            try:
                log = getattr(keywords.get("stdout"), "name", None)
                if log and Path(log).name == "rattle.log" and Path(log).parent.parent == output:
                    command = list(map(str, arguments))
                    if command[0] != str(tools.bazel) or "build" not in command or command[-1] != "//:checked":
                        raise AssertionError("unexpected checker command for the freshness handshake")
                    registered.append((process, checker_identity(process.pid)))
            except BaseException:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.wait(timeout=5)
                raise
            return process
        def watch_actual_checker():
            deadline = time.monotonic() + tools.timeout
            while not stop.wait(0.05):
                try:
                    started = any("Analyzing:" in path.read_text(errors="replace")
                                  for path in output.glob("*/rattle.log"))
                    if started:
                        if len(registered) != 1:
                            raise AssertionError("expected exactly one owned checker invocation")
                        handshakes.append(mutate_live_checker(*registered[0], mutation))
                        triggered.set()
                        return
                    if time.monotonic() >= deadline:
                        raise TimeoutError("Bazel build invocation did not emit analysis output")
                except Exception as error:
                    failures.append(repr(error))
                    return
        watcher = threading.Thread(target=watch_actual_checker, daemon=True)
        with patch("cpp_contracts.verification.check.subprocess.Popen", side_effect=capture_checker):
            watcher.start()
            try:
                with self.assertRaises(VerificationError):
                    verify(*inputs, output, tools, **self.options)
            finally:
                stop.set()
                watcher.join(timeout=10)
        self.assertFalse(watcher.is_alive())
        self.assertTrue(triggered.is_set(), failures)
        self.assertFalse(failures)
        self.assertFalse((output / "report.json").exists())
        results = [json.loads(path.read_text()) for path in output.glob("*/result.json")]
        # The actual proof checked the captured input; the final freshness
        # check refused to issue a report for the changed input or tool.
        self.assertEqual(len(results), 1)
        self.assertEqual(results[0]["outcome"], "proved", results)
        self.assertEqual(results[0]["checks"]["ir_to_rattle_mir"]["status"], "checked")
        self.assertEqual(len(handshakes), 1)
        (output / "freshness-test.json").write_text(json.dumps({"mutation_during_live_bazel_build_invocation": True,
            "bazel_build_handshake": handshakes[0],
            "final_verification_rejected": True, "global_report_exists": False,
            "captured_input_result": results[0]["binding"]["fingerprint"]}, indent=2))

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file() and (RATTLE / "build/rattle").is_file() and BAZEL.is_file(), "requires fully bootstrapped pinned Rattle")
    def test_actual_during_bazel_build_source_change_invalidates_fresh_report(self):
        inputs, source, output = self._fresh_race_inputs()
        def mutation():
            source.write_text(source.read_text().replace("return x;", "return 0u;"))
        self._check_actual_freshness_race(inputs, output,
            proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL, timeout=3600), mutation)
        self.assertIn("return 0u;", source.read_text())

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file() and (RATTLE / "build/rattle").is_file() and BAZEL.is_file(), "requires fully bootstrapped pinned Rattle")
    def test_actual_during_bazel_build_tool_change_invalidates_fresh_report(self):
        from cpp_contracts.verification.check import file_hash
        inputs, source, output = self._fresh_race_inputs()
        copied_tool = output.parent / "antt-private-copy"
        shutil.copy2(ANTT, copied_tool)
        before = file_hash(copied_tool)
        self.assertEqual(before, file_hash(ANTT))
        def mutation():
            replacement = copied_tool.with_suffix(".replacement")
            replacement.write_bytes(copied_tool.read_bytes() + b"\0")
            replacement.chmod(copied_tool.stat().st_mode & 0o777)
            replacement.replace(copied_tool)
        self._check_actual_freshness_race(inputs, output,
            proof_tools(RATTLE, copied_tool, ANTT_CORE, BAZEL, timeout=3600), mutation)
        self.assertNotEqual(before, file_hash(copied_tool))
        self.assertEqual(before, file_hash(ANTT))
        (output / "tool-mutation.json").write_text(json.dumps({"original_sha256": before,
            "mutated_copy_sha256": file_hash(copied_tool), "shared_original_unchanged": True}, indent=2))

    @unittest.skipUnless(RATTLE.is_dir(), "requires pinned Rattle source")
    def test_missing_checker_reports_tool_error_without_proof(self):
        project = self.project("identity")
        absent = project / "absent-antt"
        result = proof_tools(RATTLE, absent, ANTT_CORE, BAZEL).check(project, proof_scope="source-contracts")
        self.assertEqual(result["outcome"], "tool-error")
        self.assertEqual(result["checks"]["source_contract"]["status"], "tool-error")
        self.assertIsNone(result["checks"]["source_contract"]["exit_code"])
        self.assertEqual(result["checks"]["source_contract"]["errno"], errno.ENOENT)
        self.assertNotIn("source_contract_kernel", result["checks"])
        self.assertEqual(result["checks"]["ir_to_rattle_mir"]["status"], "unproved")
        (project / "result.json").write_text(json.dumps(result, indent=2))

    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file() and (RATTLE / "build/rattle").is_file() and BAZEL.is_file(), "requires fully bootstrapped pinned Rattle")
    def test_actual_rattle_correspondence_and_program_encoding_mutations(self):
        tools = proof_tools(RATTLE, ANTT, ANTT_CORE, BAZEL, timeout=3600)
        report_directory = Path(tempfile.mkdtemp(dir=self.temporary.name)) / "full-verification"
        report = verify(*self.inputs, report_directory, tools, **self.options)
        results = {f["qualified_name"].split("::")[-1]: f for f in report["profiles"][0]["functions"]}
        for name in ("identity", "larger", "increment", "wrap", "product", "conditional", "narrow"):
            with self.subTest(correct_fixture=name):
                checked = results[name]
                self.assertEqual(checked["outcome"], "proved", checked)
                self.assertIn("bazel-bin/checked.verdict", checked["checks"]["ir_to_rattle_mir"]["artifacts"])
                self.assertEqual(checked["checks"]["backend_action_graph"]["status"], "checked")
                for relative, expected in checked["checks"]["ir_to_rattle_mir"]["retained_artifacts"].items():
                    from cpp_contracts.verification.check import file_hash
                    artifact = report_directory / checked["binding"]["fingerprint"] / relative
                    self.assertFalse(artifact.is_symlink())
                    self.assertEqual(file_hash(artifact), expected)
        self.assertEqual(results["broken"]["outcome"], "unproved")
        self.assertEqual(results["broken"]["checks"]["ir_to_rattle_mir"]["status"], "checked")
        for name in ("caller", "incomplete", "missing", "loop"):
            self.assertEqual(results[name]["outcome"], "unsupported", results[name])
        self.assertEqual(report["status"], "incomplete")

        # A failed contract alone did not establish a violation. Check the same
        # original body again with a concrete, kernel-checked counterexample.
        annotations = list(self.root.rglob("*.contracts.hpp"))
        saved = {path: path.read_bytes() for path in annotations}
        try:
            for path in annotations:
                text = path.read_text()
                for function in self.inventory["profiles"][0]["functions"]:
                    if function["id"] != self.functions["broken"]["id"]:
                        declaration = stub(function)[0]
                        # Only annotation readiness changes; no target is
                        # removed from inventory or the global report.
                        start = text.find(declaration)
                        if start >= 0:
                            marker = text.rfind("//@ status ready", 0, start)
                            if marker >= 0:
                                text = text[:marker] + text[marker:].replace("//@ status ready", "//@ status pending", 1)
                path.write_text(text)
            negative_directory = Path(tempfile.mkdtemp(dir=self.temporary.name)) / "checked-counterexample"
            negative = verify(*self.inputs, negative_directory, tools, **self.options,
                              counterexamples={self.functions["broken"]["id"]: [0]})
            broken = next(f for f in negative["profiles"][0]["functions"] if f["target_id"] == self.functions["broken"]["id"])
            self.assertEqual(broken["outcome"], "violated", broken)
            self.assertEqual(broken["counterevidence"]["status"], "checked")
            self.assertEqual(negative["status"], "incomplete")
        finally:
            for path, content in saved.items():
                path.write_bytes(content)
        optimized = replace(tools, backend=BackendConfig("o3", True))
        project = self.project("identity")
        checked = optimized.check(project)
        (project / "result.json").write_text(json.dumps(checked, indent=2))
        self.assertEqual(checked["outcome"], "proved", checked)
        self.assertEqual(checked["backend"], backend_identity(optimized.backend))
        for mutation in ("program", "encoding"):
            with self.subTest(mutation=mutation):
                project = self.project("identity")
                if mutation == "program":
                    path = project / "src/main.rt"
                    path.write_text(path.read_text().replace("return p0;", "return 0u32;"))
                if mutation == "encoding":
                    for path in (project / "specs/Lib.antt", project / "specification/src/Lib.antt"):
                        path.write_text(path.read_text().replace("(parameter 0)", "(literal 0)"))
                checked = tools.check(project)
                (project / "result.json").write_text(json.dumps(checked, indent=2))
                self.assertEqual(checked["outcome"], "proved" if mutation is None else "unproved", checked)
                self.assertEqual(checked["checks"]["ir_to_rattle_mir"]["status"], "checked" if mutation is None else "unproved")


class CheckerHandshakeTests(unittest.TestCase):
    def setUp(self):
        artifacts = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if artifacts:
            Path(artifacts).mkdir(parents=True, exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(prefix="checker-handshake-", dir=artifacts,
                                                     delete=not bool(artifacts))
        if not artifacts:
            self.addCleanup(self.temporary.cleanup)
        self.directory = Path(self.temporary.name)
        self.children = []
        self.identities = {}
        self.addCleanup(self.cleanup_children)

    def cleanup_children(self):
        receipts = []
        for process in self.children:
            if process.poll() is None:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            process.wait(timeout=5)
            receipts.append({**self.identities[process.pid], "exit_code": process.returncode, "reaped": True})
        (self.directory / "processes.json").write_text(json.dumps(receipts, indent=2))

    def start_checker(self, program):
        process = subprocess.Popen([sys.executable, "-c", program, str(self.directory)], start_new_session=True,
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.children.append(process)
        identity = checker_identity(process.pid)
        self.identities[process.pid] = identity
        return process, identity

    def test_delayed_watcher_rejects_completed_checker_despite_analysis_log(self):
        process, identity = self.start_checker("import pathlib, sys; "
            "(pathlib.Path(sys.argv[1]) / 'rattle.log').write_text('Analyzing: retained\\n')")
        self.assertEqual(process.wait(timeout=5), 0)
        self.assertIn("Analyzing:", (self.directory / "rattle.log").read_text())
        changed = []
        with self.assertRaisesRegex(AssertionError, "already exited"):
            mutate_live_checker(process, identity, lambda: changed.append(True))
        self.assertEqual(changed, [])

    def test_live_checker_is_held_across_mutation_then_completes(self):
        process, identity = self.start_checker("import pathlib, sys, time\n"
            "root = pathlib.Path(sys.argv[1])\n"
            "(root / 'rattle.log').write_text('Analyzing: live\\n')\n"
            "deadline = time.monotonic() + 10\n"
            "while not (root / 'mutation').exists():\n"
            "    if time.monotonic() >= deadline: raise SystemExit(3)\n"
            "    time.sleep(0.01)\n"
            "(root / 'observed').write_text((root / 'mutation').read_text())\n")
        deadline = time.monotonic() + 5
        while not (self.directory / "rattle.log").exists() and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertTrue((self.directory / "rattle.log").exists())
        receipt = mutate_live_checker(process, identity,
            lambda: (self.directory / "mutation").write_text("changed while invocation held"))
        self.assertEqual(receipt["before"]["state"], "T")
        self.assertEqual(receipt["before"], receipt["after"])
        self.assertEqual(process.wait(timeout=5), 0)
        self.assertEqual((self.directory / "observed").read_text(), "changed while invocation held")
        (self.directory / "handshake.json").write_text(json.dumps(receipt, indent=2))

    def test_mutation_failure_resumes_owned_checker_before_cleanup(self):
        process, identity = self.start_checker("import time; time.sleep(30)")
        def fail():
            self.assertEqual(checker_identity(process.pid)["state"], "T")
            raise RuntimeError("mutation failed")
        with self.assertRaisesRegex(RuntimeError, "mutation failed"):
            mutate_live_checker(process, identity, fail)
        deadline = time.monotonic() + 5
        while checker_identity(process.pid)["state"] == "T" and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertNotEqual(checker_identity(process.pid)["state"], "T")

    def test_wrong_process_start_identity_rejects_mutation(self):
        process, identity = self.start_checker("import time; time.sleep(30)")
        changed = []
        for wrong in ({**identity, "start_ticks": "wrong"}, {**identity, "pid": process.pid + 1}):
            with self.subTest(identity=wrong), self.assertRaisesRegex(AssertionError, "identity"):
                mutate_live_checker(process, wrong, lambda: changed.append(True))
        self.assertEqual(changed, [])
        self.assertNotEqual(checker_identity(process.pid)["state"], "T")


if __name__ == "__main__":
    unittest.main()
