"""Bounded original-source CLI checks with actual MIR and both kernels."""

from contextlib import chdir
import json
import os
import shutil
from pathlib import Path
import sys
import tempfile
import unittest

from cli_process import run_owned

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.inventory import inventory
from cpp_contracts.runs import load_run


ROOT = Path(__file__).resolve().parents[1]
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", ROOT / "environment"))
RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
BAZEL = Path(os.environ.get("BAZEL", "/usr/local/bin/bazel"))
AUXILIARY_TIMEOUT = 60


def run_auxiliary(arguments, *, env=None):
    """Bound Git/report invocations and clean their owned descendants on exit."""
    return run_owned(arguments, timeout=AUXILIARY_TIMEOUT, env=env)


@unittest.skipUnless(ANTT.is_file() and CORE.is_file() and BAZEL.is_file()
                     and (RATTLE / "build/rattle").is_file(), "requires accepted full Rattle environment")
class CliProofTests(unittest.TestCase):
    def setUp(self):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            Path(retained).mkdir(parents=True, exist_ok=True)
        temporary = tempfile.TemporaryDirectory(prefix="cli-proof-", dir=retained, delete=not bool(retained))
        self.addCleanup(temporary.cleanup if not retained else lambda: None)
        self.root = Path(temporary.name)
        self.source = self.root / "src/identity.cc"
        self.source.parent.mkdir()
        self.original_source = "unsigned identity(unsigned x) noexcept { return x; }\n"
        self.source.write_text(self.original_source)
        database = self.root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(self.root), "file": "src/identity.cc",
            "arguments": ["clang++", "-c", "src/identity.cc"]}]))
        for args in (("init", "-q"), ("add", "."), ("commit", "-qm", "Record original source")):
            run_auxiliary(["git", "-C", str(self.root), "-c", "commit.gpgsign=false", "-c", "user.name=CLI fixture",
                            "-c", "user.email=cli@example.invalid", *args]).check_returncode()
        inputs = (self.root, database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
        original = inventory(*inputs, selected_profiles=["c++23-dev"], include_prefixes=["src"])
        scaffold(original)
        function = original["profiles"][0]["functions"][0]
        self.target_id = function["id"]
        self.annotation = self.source.with_name(self.source.name + ".contracts.hpp")
        self.ready_annotation = self.annotation.read_text().replace("//@ status pending\n" + stub(function)[0],
            "//@ status ready\n//@ requires x < 4294967295\n//@ ensures result == old(x)\n"
            "//@ throws false\n//@ modifies nothing\n" + stub(function)[0])
        self.annotation.write_text(self.ready_annotation)
        self.common_arguments = [
            "--source-root", self.root, "--compilation-database", database, "--profiles", inputs[2],
            "--toolchain-lock", inputs[3], "--profile", "c++23-dev", "--include-prefix", "src",
            "--rattle-root", RATTLE, "--antt", ANTT, "--antt-core", CORE, "--bazel", BAZEL, "--timeout", "3600",
            "--build-jobs", os.environ.get("CPP_CONTRACTS_TEST_BUILD_JOBS", "2"),
            "--build-memory-mb", os.environ.get("CPP_CONTRACTS_TEST_BUILD_MEMORY_MB", "12000"),
        ]

    def invoke(self, name, expected, *extra):
        output = self.root / "build" / name
        result = run_owned([sys.executable, "-m", "cpp_contracts", "verify", *map(str, self.common_arguments),
            "--output-directory", str(output), *map(str, extra)],
            timeout=3900, env={**os.environ, "PYTHONPATH": str(ROOT), "PYTHONDONTWRITEBYTECODE": "1"})
        (self.root / (name + ".stdout.log")).write_text(result.stdout)
        (self.root / (name + ".stderr.log")).write_text(result.stderr)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return output, load_run(output)

    def check_verdict_layers(self, positive, proved):
        """Replay the positive fixture's exact verdict to retain its MIR and layer correspondence."""
        from cpp_contracts.executable.codegen.actions import (
            action_graph, input_snapshot, mir_arguments, sha256, verdict_action)
        from cpp_contracts.executable.codegen.theorem import verdict_mir

        project = positive / "proofs" / proved["binding"]["fingerprint"]
        graph = project / "rattle-actions.json"
        capture = proved["checks"]["backend_action_graph"]
        self.assertEqual(sha256(graph), capture["log_sha256"])
        action = verdict_action(action_graph(graph.read_text()))
        self.assertEqual(action["arguments"], capture["selected_verdict"]["arguments"])
        verdict = project / "bazel-bin/checked.verdict"
        relative = Path(capture["selected_verdict"]["output"])
        root = verdict.resolve(strict=True).parents[len(relative.parts) - 1]
        self.assertTrue(root.is_relative_to((project / "bazel-output").resolve(strict=True)))
        self.assertTrue((root / relative).samefile(verdict))
        before = input_snapshot(root, action)
        destination = self.root / "build/verdict-layers"
        destination.mkdir()
        output = destination / "verified.mir"
        arguments = mir_arguments(action, output)
        with chdir(root):
            result = run_owned(arguments, timeout=600, env={**os.environ, **action["environment"]})
        (destination / "mir.log").write_text(result.stdout + result.stderr)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(sha256(graph), capture["log_sha256"])
        self.assertEqual(input_snapshot(root, action), before)
        # Keep the library theorems outside the disposable Bazel tree so a
        # failed structural comparison can be reproduced without a rebuild.
        for index, name in enumerate(arg for arg in action["arguments"] if arg.endswith(".theorem")):
            saved = destination / f"{index:03d}-{Path(name).name}"
            shutil.copyfile(root / name, saved)
            self.assertEqual(sha256(saved), before[name]["files"][""])
        evidence = verdict_mir(output, root, action)
        (destination / "layers.json").write_text(json.dumps(evidence, indent=2) + "\n")
        self.assertEqual(evidence["outcome"], "unproved")
        self.assertEqual(len(evidence["crates"]), 14)
        self.assertEqual(len(evidence["layer_match"]["ordered_layers"]), 14)
        self.assertEqual(evidence["layer_match"]["theorems"][-1]["sha256"],
                         proved["checks"]["ir_to_rattle_mir"]["artifacts"]["bazel-bin/checked.theorem"])

    def test_real_cli_positive_and_freshness(self):
        positive, (manifest, artifacts) = self.invoke("positive", 0)
        self.assertEqual(manifest["state"], "completed")
        proved = artifacts["verification.json"]["profiles"][0]["functions"][0]
        self.assertEqual(proved["outcome"], "proved")
        for check in ("source_contract", "source_contract_kernel", "ir_to_rattle_mir", "backend_action_graph"):
            self.assertEqual(proved["checks"][check]["status"], "checked")
        self.assertEqual(sum(p["status"] == "unexamined" for p in artifacts["verification.json"]["profiles"]), 5)
        self.check_verdict_layers(positive, proved)
        component, (_, component_artifacts) = self.invoke("source-components", 1, "--source-components")
        assessment = component_artifacts["verification.json"]
        self.assertEqual(assessment["kind"], "source-contract-assessment")
        self.assertEqual(assessment["status"], "unproved")
        self.assertEqual(assessment["profiles"][0]["functions"][0]["checks"]["ir_to_rattle_mir"]["status"], "unproved")
        rendered = run_auxiliary([sys.executable, "-m", "cpp_contracts", "report", "--run", str(component)],
            env={**os.environ, "PYTHONPATH": str(ROOT)})
        self.assertEqual(rendered.returncode, 1, rendered.stderr)
        self.assertIn("proof scope: source-contracts", rendered.stdout)
        self.assertIn("identity: unproved; annotation=ready; dependencies=extracted", rendered.stdout)
        self.assertIn("obligation source_contract:", rendered.stdout)
        self.assertIn("revision:", rendered.stdout)
        self.source.write_text(self.original_source.replace("return x;", "return 0u;"))
        _, (manifest, artifacts) = self.invoke("stale-source", 1)
        self.assertEqual(manifest["state"], "completed")
        self.assertEqual(artifacts["lint.json"]["status"], "failed")
        self.assertNotIn("verification.json", artifacts)
        self.source.write_text(self.original_source)
        _, (manifest, artifacts) = self.invoke("missing-tool", 2, "--antt", self.root / "no-such-checker")
        self.assertEqual(manifest["state"], "tool-error")
        self.assertNotIn("verification.json", artifacts)
        historical = run_auxiliary([sys.executable, "-m", "cpp_contracts", "report", "--run", str(positive), "--format", "json"],
            env={**os.environ, "PYTHONPATH": str(ROOT)})
        historical.check_returncode()
        self.assertEqual(json.loads(historical.stdout)["current_proof_status"], "unproved")

    def test_real_cli_checked_violation(self):
        self.annotation.write_text(self.ready_annotation.replace("result == old(x)", "result == x + 1"))
        counterexamples = self.root / "counterexamples.json"
        counterexamples.write_text(json.dumps({self.target_id: [0]}))
        _, (manifest, artifacts) = self.invoke("wrong", 1, "--counterexamples", counterexamples)
        wrong = artifacts["verification.json"]["profiles"][0]["functions"][0]
        self.assertEqual(manifest["state"], "completed")
        self.assertEqual(wrong["outcome"], "violated")
        self.assertEqual(wrong["counterevidence"]["status"], "checked")
        self.assertEqual(wrong["checks"]["ir_to_rattle_mir"]["status"], "checked")


if __name__ == "__main__":
    unittest.main()
