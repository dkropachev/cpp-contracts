"""Rust suite selection, reporting and refusal tests with real compiler inputs."""

from dataclasses import replace
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.cli import main
from cpp_contracts.reports import overview, render_text, summarize
from cpp_contracts.runs import RunError
from cpp_contracts.rust_frontend import ensure_driver_built, extract_rust_shared_input
from cpp_contracts.suites import Case, Suite, SuiteError
from cpp_contracts.suites.rust import _check_case, run_rust_suite
from cpp_contracts.verification import ProofTools
from cpp_contracts.verification.check import (
    _bazel_project, _check_bazel_inputs, _fresh_dependency_cache, _dependency_arguments,
    snapshot, VerificationError,
)
from cpp_contracts.verification.backend import validate_verdict_action_graph

ROOT = Path(__file__).resolve().parents[1]


class RustSuiteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.temp.cleanup)
        cls.root = Path(cls.temp.name)
        cls.manifest = cls.root / "Cargo.toml"
        cls.manifest.write_text(
            '[package]\nname="suite_fixture"\nversion="0.1.0"\nedition="2021"\n'
            f'[dependencies]\ncpp-contracts-macros={{path="{ROOT / "rust/contracts-macros"}"}}\n'
        )
        (cls.root / ".gitignore").write_text("/target/\n/build/\n/Cargo.lock\n")
        (cls.root / "src").mkdir()
        (cls.root / "src/lib.rs").write_text("""
use cpp_contracts_macros::contract;
#[contract(ensures(result == a))]
pub fn correct(a: u32) -> u32 { a }
#[contract(ensures(result == a))]
pub fn incorrect(a: u32) -> u32 { a.wrapping_add(1) }
pub fn pending(a: u32) -> u32 { a }
""")
        for args in (["init", "-q"], ["add", "."],
                     ["-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "fixture"]):
            subprocess.run(["git", *args], cwd=cls.root, check=True)
        cls.lock = ROOT / "environment/toolchain.lock.json"
        cls.driver, _ = ensure_driver_built()
        cls.selection = dict(package="suite_fixture", target_dir=cls.root / "target",
                             driver_binary=cls.driver, declared_profiles=["rust-release"])
        cls.bundle = extract_rust_shared_input(cls.manifest, **cls.selection)
        cls.profile = cls.bundle["profiles"][0]
        cls.good, cls.bad = cls.profile["units"]
        cls.suite = Suite("test", ("identity",), (
            Case("positive", cls.good["target_id"], "rust-dev", ("identity",)),
            Case("negative", cls.bad["target_id"], "rust-dev", ("identity",), "violated"),
        ))
        cls.tools = ProofTools(*(cls.root / name for name in ("rattle", "antt", "antt-core", "bazel")))
        cls.witnesses = {cls.bad["target_id"]: [1]}

    def test_identity_language_profile_and_witness_checks(self):
        self.suite.validate(language="rust")
        with self.assertRaises(SuiteError):
            self.suite.validate()
        for changes in ({"target_id": "clang:" + "d" * 64}, {"target_id": "rustc:xyz"}):
            with self.assertRaises(SuiteError):
                replace(self.suite, cases=(replace(self.suite.cases[0], **changes),
                                           self.suite.cases[1])).validate(language="rust")
        with self.assertRaisesRegex(SuiteError, "concrete arguments"):
            run_rust_suite(self.suite, self.manifest, self.lock, self.root / "build/no-witness",
                           self.tools, counterexamples={}, **self.selection)
        wrong = replace(self.suite, cases=tuple(replace(c, profile_id="rust-release") for c in self.suite.cases))
        with self.assertRaisesRegex(SuiteError, "missing selected"):
            run_rust_suite(wrong, self.manifest, self.lock, self.root / "build/wrong",
                           self.tools, counterexamples=self.witnesses, **self.selection)

    def test_missing_tool_cli_preserves_coverage_without_acceptance(self):
        plan = self.root / "build/plan.json"
        plan.parent.mkdir(exist_ok=True)
        rows = [{k: v for k, v in vars(c).items() if v is not None} for c in self.suite.cases]
        plan.write_text(json.dumps(dict(name="test", required_areas=["identity"], cases=rows)))
        witnesses = plan.with_name("witnesses.json")
        witnesses.write_text(json.dumps(self.witnesses))
        output = self.root / "build/cli"
        args = ["verify-rust", "--suite", str(plan), "--counterexamples", str(witnesses),
                "--manifest-path", str(self.manifest), "--package", "suite_fixture",
                "--declared-profile", "rust-release", "--toolchain-lock", str(self.lock),
                "--target-dir", str(self.root / "target"), "--driver-binary", str(self.driver),
                "--output-directory", str(output)]
        for tool in ("rattle-root", "antt", "antt-core", "bazel"):
            args.extend(["--" + tool, str(self.root / tool)])
        self.assertEqual(main(args), 2)
        summary = summarize(output)
        suite = summary["artifacts"]["suite.json"]
        self.assertFalse(suite["passed"])
        self.assertTrue(all(c["outcome"] == "tool-error" for c in suite["cases"]))
        self.assertFalse(suite["progress"]["discharged_by_safety_suite"])
        text = render_text(summary)
        self.assertIn("suite case negative: incomplete", text)
        self.assertIn("rust-release: unexamined", text)
        self.assertIn("pending=1", text)
        with self.assertRaises(RunError):
            overview({**suite, "passed": True})

    def test_partial_checks_and_changed_configuration_fail(self):
        case, unit = self.suite.cases[0], self.good
        binding = {"unit_fingerprint": unit["unit_fingerprint"], "source_receipt": unit["source_receipt"],
                   "profile_id": case.profile_id, "profile_configuration": self.profile["configuration"],
                   "external_assumptions": []}
        row = {"target_id": case.target_id, "outcome": "proved", "binding": binding,
               "evidence_stages": {"source_to_model": {"status": "checked", "receipt": unit["source_receipt"]},
                                   "ir_to_rattle_mir": {"status": "unproved"}}}
        self.assertFalse(_check_case(case, unit, row, self.profile)[0])
        wrong = {**self.profile, "configuration": {**self.profile["configuration"], "features": ["other"]}}
        self.assertIn("binding", _check_case(case, unit, row, wrong)[1])
        row["evidence_stages"]["ir_to_rattle_mir"] = {
            "status": "checked", "retained_artifacts": {"test": "test"}, "selected_verdict": "test"}
        row["checks"] = {"ir_to_rattle_mir": {"status": "checked", "source": "compiled-trace-supplement"}}
        self.assertFalse(_check_case(case, unit, row, self.profile)[0])

    def test_build_cache_is_scoped_to_fresh_suite(self):
        root = self.root / "projects"
        with _fresh_dependency_cache(root, suite=True):
            args = _dependency_arguments(root / "first", self.tools.backend)
            self.assertEqual(args, _dependency_arguments(root / "second", self.tools.backend))
            self.assertEqual([], _dependency_arguments(root.parent / "other", self.tools.backend))
            cache = Path(args[0].removeprefix("--repository_cache=")).parent
            self.assertTrue(cache.is_dir())
        self.assertFalse(cache.exists())

    def test_suite_builds_distinct_packages_and_checks_both_input_copies(self):
        root = self.root / "workspace-root"
        with _fresh_dependency_cache(root, suite=True):
            workspace = None
            for digit in ("1", "2"):
                project = root / (digit * 64)
                (project / "src").mkdir(parents=True)
                (project / "antt").mkdir()
                (project / "antt/antt-project.json").write_text("{}")
                (project / "MODULE.bazel").write_text("module()")
                (project / "BUILD.bazel").write_text("test")
                (project / "src/main.rt").write_text(digit)
                inputs = snapshot(project)
                directory, output, package = _bazel_project(project, inputs)
                self.assertEqual(package, project.name)
                if workspace is not None:
                    self.assertEqual(workspace, directory)
                    self.assertEqual(output_root, output)
                workspace, output_root = directory, output
                self.assertEqual(snapshot(directory / package), inputs)
            self.assertEqual((directory / ("1" * 64) / "src/main.rt").read_text(), "1")
            (directory / package / "src/main.rt").write_text("changed")
            with self.assertRaisesRegex(VerificationError, "inputs differ"):
                _check_bazel_inputs(directory, package, inputs)
            (directory / package / "src/main.rt").write_text("2")
            (directory / "MODULE.bazel").write_text("different")
            with self.assertRaisesRegex(VerificationError, "inputs differ"):
                _check_bazel_inputs(directory, package, inputs)
        self.assertFalse(workspace.exists())
        self.assertEqual(_bazel_project(project, inputs), (project, project / "bazel-output", ""))

    def test_suite_rejects_a_sibling_verdict_or_output(self):
        package = "a" * 64
        graph = self.root / "actions.json"
        args = ["rattle", "verdict", "--no-fallback", "--output",
                "bazel-out/k8-fastbuild/bin/" + package + "/checked.verdict"]
        data = {"targets": [{"id": 1, "label": "//" + package + ":checked"}],
                "actions": [{"targetId": 1, "mnemonic": "RattleVerdict", "arguments": args}]}
        graph.write_text(json.dumps(data))
        check = lambda name: validate_verdict_action_graph(graph, self.tools.backend, package=name)
        self.assertEqual(check(package)["target"], "//" + package + ":checked")
        with self.assertRaises(ValueError):
            check("b" * 64)
        args[-1] = args[-1].replace(package, "b" * 64)
        graph.write_text(json.dumps(data))
        with self.assertRaises(ValueError):
            check(package)
