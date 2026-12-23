"""Real Clang and Git histories exercise the unified PR completion gate."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts import cli
from cpp_contracts.contracts import scaffold, sidecars
from contract_fixture import refresh_bindings
from cpp_contracts.coverage import bootstrap
from cpp_contracts.coverage.policy import digest
from cpp_contracts.inventory import inventory
from cpp_contracts.runs import Run, RunError, load_run


REPOSITORY = Path(__file__).resolve().parents[1]
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", REPOSITORY / "environment"))


class CliTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        shutil.copytree(Path(__file__).parent / "fixtures/coverage", self.root, dirs_exist_ok=True)
        self.git("init", "-q")
        self.git("add", ".")
        self.git("commit", "-qm", "Initial library source")
        synchronized = self.git("rev-parse", "HEAD").strip()
        self.database = self.root / "compile_commands.json"
        self.database.write_text(json.dumps([{"directory": str(self.root), "file": "api.cc",
                                             "arguments": ["clang++", "-I.", "-c", "api.cc"]}]))
        self.current = self.inventory()
        baseline, _ = bootstrap(self.current, {"baseline": {"repository": "fixture/library", "sha": synchronized},
                                               "upstream": {"sha": synchronized}, "synchronization": {"method": "fast-forward"}})
        self.baseline_path = self.root / "annotations.json"
        self.baseline_path.write_text(json.dumps(baseline))
        self.git("add", ".")
        self.git("commit", "-qm", "Retain reviewed initial annotation backlog")
        self.base = self.git("rev-parse", "HEAD").strip()
        self.sequence = 0

    def git(self, *args):
        return subprocess.check_output(["git", "-c", "commit.gpgsign=false", "-c", "user.name=Fixture",
                                        "-c", "user.email=fixture@example.invalid", "-C", str(self.root), *args],
                                       text=True, stderr=subprocess.STDOUT, timeout=30)

    def inventory(self):
        return inventory(self.root, self.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                         selected_profiles=["c++23-dev"])

    def output(self):
        self.sequence += 1
        return self.root / "build" / ("run-" + str(self.sequence))

    def invoke(self, command, *args, expected=0):
        environment = {**os.environ, "PYTHONPATH": str(REPOSITORY), "PYTHONDONTWRITEBYTECODE": "1"}
        result = subprocess.run([sys.executable, "-m", "cpp_contracts", command, *map(str, args)],
                                cwd=self.root, env=environment, text=True, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def source_args(self, output):
        return ["--source-root", self.root, "--compilation-database", self.database,
                "--profiles", ENVIRONMENT / "profiles.json", "--toolchain-lock", ENVIRONMENT / "toolchain.lock.json",
                "--profile", "c++23-dev", "--output-directory", output]

    def check(self, *, expected=0):
        output = self.output()
        self.invoke("check", *self.source_args(output), "--base-revision", self.base,
                    "--baseline-path", "annotations.json", expected=expected)
        return output, load_run(output)

    def refresh_bindings(self, current, *, ready=False):
        refresh_bindings(self.root, current, ready=ready)

    def test_inventory_scaffold_lint_and_historical_report(self):
        output = self.output()
        self.invoke("inventory", *self.source_args(output))
        manifest, artifacts = load_run(output)
        self.assertEqual(manifest["state"], "completed")
        self.assertEqual(artifacts["inventory.json"]["profiles"][0]["status"], "inventoried")
        existing = self.root / "api.hh.contracts.hpp"
        saved = existing.read_bytes()
        missing = self.root / "api.cc.contracts.hpp"
        missing.unlink()
        scaffold_output = self.output()
        self.invoke("scaffold", "--inventory", output / "inventory.json", "--output-directory", scaffold_output)
        self.assertTrue(missing.exists())
        self.assertEqual(existing.read_bytes(), saved)
        lint_output = self.output()
        self.invoke("lint", "--inventory", output / "inventory.json", "--output-directory", lint_output)
        rendered = self.invoke("report", "--run", lint_output, "--format", "json")
        report = json.loads(rendered.stdout)
        self.assertEqual(report["evidence_state"], "recorded-not-revalidated")
        self.assertEqual(report["current_proof_status"], "unproved")
        self.assertEqual(sum(p["status"] == "unexamined" for p in report["stages"][0]["profiles"]), 5)
        stage = next(p for p in report["stages"] if p["kind"] == "contract-lint")
        self.assertEqual(stage["profiles"][0]["annotations"], {"pending": 4, "ready": 0})

    def test_unchanged_backlog_passes_without_becoming_proof(self):
        output, (_, artifacts) = self.check()
        self.assertEqual(artifacts["coverage.json"]["counts"]["backlog"], 4)
        self.assertTrue(all(f["proof_status"] == "unproved" for f in artifacts["coverage.json"]["functions"]))
        self.assertEqual(artifacts["baseline.json"]["revision"], self.base)
        self.assertIn("current source and proofs have not been revalidated", self.invoke("report", "--run", output).stdout)

    def test_check_recovers_source_once_after_baseline_lookup(self):
        def check_once(expected, *, combined=False):
            output = self.output()
            args = self.source_args(output)
            if combined:
                index = args.index("--compilation-database")
                args[index:index + 2] = ["--configuration", "c++23-dev=" + str(self.database)]
            with patch.object(sidecars, "source_types", wraps=sidecars.source_types) as recover, patch("sys.stdout"):
                code = cli.main(["check", *map(str, args), "--base-revision", self.base,
                                 "--baseline-path", "annotations.json"])
            self.assertEqual(recover.call_count, 1)
            self.assertEqual(code, expected)
            return load_run(output)[1]

        artifacts = check_once(0)
        self.assertEqual(artifacts["lint.json"]["status"], "passed")
        self.assertEqual(artifacts["coverage.json"]["counts"]["backlog"], 4)

        trusted_baseline = cli.trusted_baseline

        def remove_binding(*args):
            baseline = trusted_baseline(*args)
            (self.root / "api.cc.contracts.hpp").unlink()
            return baseline

        with patch.object(cli, "trusted_baseline", side_effect=remove_binding):
            artifacts = check_once(1, combined=True)
        self.assertEqual(artifacts["coverage.json"]["lint"], artifacts["lint.json"])
        self.assertIn("missing", {row["code"] for row in artifacts["lint.json"]["diagnostics"]})

    def test_missing_stale_and_reviewed_changed_pending_are_rejected(self):
        path = self.root / "api.cc.contracts.hpp"
        before = path.read_bytes()
        path.unlink()
        _, (_, artifacts) = self.check(expected=1)
        self.assertIn("missing", {d["code"] for d in artifacts["lint.json"]["diagnostics"]})
        path.write_bytes(before)
        source = self.root / "api.cc"
        source.write_text(source.read_text().replace("value + 1", "value + 2"))
        _, (_, artifacts) = self.check(expected=1)
        self.assertIn("stale", {d["code"] for d in artifacts["lint.json"]["diagnostics"]})
        self.refresh_bindings(self.inventory())
        _, (_, artifacts) = self.check(expected=1)
        self.assertIn("completion-required", {d["code"] for d in artifacts["coverage.json"]["diagnostics"]})
        self.refresh_bindings(self.inventory(), ready=True)
        _, (_, artifacts) = self.check()
        self.assertEqual(artifacts["coverage.json"]["annotation_completeness"], "complete-in-inventoried-inputs")
        self.assertEqual(artifacts["coverage.json"]["proof_status"], "unproved")

    def test_new_pending_function_and_head_policy_reset_cannot_pass(self):
        source = self.root / "api.cc"
        (self.root / "new.hh").write_text("inline int added() { return 42; }\n")
        source.write_text(source.read_text() + '\n#include "new.hh"\n')
        current = self.inventory()
        scaffold(current)
        self.refresh_bindings(current)
        corrupted = json.loads(self.baseline_path.read_text())
        corrupted["functions"] = []
        corrupted["baseline_fingerprint"] = digest({k: v for k, v in corrupted.items() if k != "baseline_fingerprint"})
        self.baseline_path.write_text(json.dumps(corrupted))
        _, (_, artifacts) = self.check(expected=1)
        self.assertTrue(any(f["name"] == "added" and f["completion"] == "required" for f in artifacts["coverage.json"]["functions"]))
        expected = hashlib.sha256(self.git("show", self.base + ":annotations.json").encode()).hexdigest()
        self.assertEqual(artifacts["baseline.json"]["sha256"], expected)

    def test_model_and_compile_context_changes_invalidate_completion(self):
        path = self.root / "api.cc.contracts.hpp"
        path.write_text(path.read_text().replace("//@ status pending", "//@ status pending\n//@ model stable(value) -> bool = true"))
        _, (_, artifacts) = self.check(expected=1)
        self.assertTrue(any(f["review_status"] == "invalidated" for f in artifacts["coverage.json"]["functions"]))
        commands = json.loads(self.database.read_text())
        commands[0]["arguments"].append("-DCHANGED_CONTEXT=1")
        self.database.write_text(json.dumps(commands))
        self.refresh_bindings(self.inventory())
        _, (_, artifacts) = self.check(expected=1)
        self.assertTrue(all(f["completion"] == "required" for f in artifacts["coverage.json"]["functions"]))

    def test_tool_error_is_distinct_and_previous_success_is_historical(self):
        old, _ = self.check()
        self.database.write_text("not JSON")
        failed = self.output()
        self.invoke("inventory", *self.source_args(failed), expected=2)
        manifest, artifacts = load_run(failed)
        self.assertEqual(manifest["state"], "tool-error")
        self.assertEqual(artifacts, {})
        self.invoke("report", "--run", failed, expected=2)
        self.invoke("inventory", *self.source_args(old), expected=2)
        historical = json.loads(self.invoke("report", "--run", old, "--format", "json").stdout)
        self.assertEqual(historical["current_source_status"], "not-revalidated")

    def test_profile_and_toolchain_inputs_cannot_reuse_pending_completion(self):
        for field in ("profiles", "toolchain-lock"):
            with self.subTest(field=field):
                original = ENVIRONMENT / ("profiles.json" if field == "profiles" else "toolchain.lock.json")
                changed = self.root / (field + ".json")
                contents = json.loads(original.read_text())
                if field == "profiles":
                    contents["modes"]["dev"].append("-DPROFILE_CHANGED=1")
                else:
                    contents["fixture_revision"] = "changed toolchain identity"
                changed.write_text(json.dumps(contents))
                current = inventory(self.root, self.database, changed if field == "profiles" else ENVIRONMENT / "profiles.json",
                                    changed if field == "toolchain-lock" else ENVIRONMENT / "toolchain.lock.json",
                                    selected_profiles=["c++23-dev"])
                self.refresh_bindings(current)
                output = self.output()
                args = self.source_args(output)
                args[args.index("--" + field) + 1] = changed
                self.invoke("check", *args, "--base-revision", self.base, "--baseline-path", "annotations.json", expected=1)
                covered = load_run(output)[1]["coverage.json"]
                self.assertTrue(all(f["completion"] == "required" for f in covered["functions"]))

    def test_absent_real_proof_tools_produce_no_verification_success(self):
        output = self.output()
        missing = self.root / "absent-tool"
        self.invoke("verify", *self.source_args(output), "--rattle-root", missing, "--antt", missing,
                    "--antt-core", missing, "--bazel", missing, expected=2)
        manifest, artifacts = load_run(output)
        self.assertEqual(manifest["state"], "tool-error")
        self.assertNotIn("verification.json", artifacts)

    def test_verify_annotation_rejection_retains_functional_lint_failure(self):
        source = self.root / "api.cc"
        sidecar = self.root / "api.cc.contracts.hpp"
        original_source, original_contract = source.read_text(), sidecar.read_text()
        missing_tool = self.root / "absent-tool"
        for failure in ("missing", "stale", "invalid-predicate"):
            with self.subTest(failure=failure):
                source.write_text(original_source)
                sidecar.write_text(original_contract)
                if failure == "missing":
                    sidecar.unlink()
                elif failure == "stale":
                    source.write_text(original_source.replace("value + 1", "value + 2"))
                else:
                    sidecar.write_text(original_contract.replace("//@ status pending", "//@ status ready\n//@ requires unknown_parameter\n//@ ensures true\n//@ throws false\n//@ modifies nothing"))
                output = self.output()
                self.invoke("verify", *self.source_args(output), "--rattle-root", missing_tool, "--antt", missing_tool,
                            "--antt-core", missing_tool, "--bazel", missing_tool, expected=1)
                manifest, artifacts = load_run(output)
                self.assertEqual(manifest["state"], "completed")
                self.assertEqual(manifest["exit_code"], 1)
                self.assertIn(failure, {row["code"] for row in artifacts["lint.json"]["diagnostics"]})
                self.assertNotIn("verification.json", artifacts)
                self.assertFalse((output / "proofs").exists())

    def test_unexamined_selected_profile_is_not_cli_success(self):
        generated = self.root / "build" / "probe.cc"
        generated.parent.mkdir(exist_ok=True)
        generated.write_text('#include "../api.hh"\n')
        self.database.write_text(json.dumps([{"directory": str(self.root), "file": str(generated),
                                             "arguments": ["clang++", "-c", str(generated)]}]))
        output = self.output()
        self.invoke("inventory", *self.source_args(output), expected=1)
        self.assertEqual(load_run(output)[1]["inventory.json"]["profiles"][0]["status"], "unexamined")

    def test_unsupported_source_is_a_completed_failure_not_a_tool_error(self):
        (self.root / "api.cc").write_text("int malformed( { return 1; }\n")
        output = self.output()
        self.invoke("inventory", *self.source_args(output), expected=1)
        self.assertEqual(load_run(output)[1]["inventory.json"]["profiles"][0]["status"], "unsupported")
        for command in ("lint", "scaffold"):
            checked = self.output()
            self.invoke(command, "--inventory", output / "inventory.json", "--output-directory", checked, expected=1)
            manifest, artifacts = load_run(checked)
            self.assertEqual(manifest["state"], "completed")
            self.assertNotIn("verification.json", artifacts)

    def test_distinct_actual_databases_keep_profile_boundaries(self):
        other = self.root / "release-commands.json"
        commands = json.loads(self.database.read_text())
        commands[0]["arguments"].append("-DRELEASE_DATABASE=1")
        other.write_text(json.dumps(commands))
        output = self.output()
        args = self.source_args(output)
        index = args.index("--compilation-database")
        del args[index:index + 2]
        args += ["--profile", "c++26-release", "--configuration", "c++23-dev=" + str(self.database),
                 "--configuration", "c++26-release=" + str(other)]
        self.invoke("inventory", *args)
        _, artifacts = load_run(output)
        profiles = artifacts["inventory.json"]["profiles"]
        self.assertEqual(sum(p["status"] == "inventoried" for p in profiles), 2)
        self.assertEqual(sum(p["status"] == "unexamined" for p in profiles), 4)
        self.assertEqual(len(artifacts["inventory.json"]["configuration_reports"]), 2)
        self.assertTrue(all("RELEASE_DATABASE" not in " ".join(tu["arguments"]) for tu in profiles[0]["translation_units"]))
        self.assertTrue(any("RELEASE_DATABASE" in " ".join(tu["arguments"]) for tu in profiles[-1]["translation_units"]))

    def test_unfinished_or_corrupt_run_cannot_surface_complete_evidence(self):
        output = self.output()
        run = Run(output, self.root, "inventory")
        self.assertEqual(json.loads(self.invoke("report", "--run", output, "--format", "json", expected=2).stdout)["evidence_state"], "incomplete-run")
        run.fail("interrupted", interrupted=True)
        self.invoke("report", "--run", output, expected=130)
        complete, _ = self.check()
        artifact = complete / "inventory.json"
        artifact.write_text(artifact.read_text() + " ")
        self.invoke("report", "--run", complete, expected=2)

    def test_malformed_reports_and_unreachable_base_are_tool_errors(self):
        output = self.output()
        self.invoke("check", *self.source_args(output), "--base-revision", "0" * 40,
                    "--baseline-path", "annotations.json", expected=2)
        manifest, artifacts = load_run(output)
        self.assertEqual(manifest["state"], "tool-error")
        self.assertEqual(artifacts["lint.json"]["status"], "passed")
        self.assertNotIn("baseline.json", artifacts)
        malformed = self.root / "malformed.json"
        malformed.write_text("[]")
        self.invoke("lint", "--inventory", malformed, "--output-directory", self.output(), expected=2)
        with self.assertRaises(RunError):
            Run(self.root / "outside", self.root, "inventory")

    def test_lint_failure_takes_precedence_over_unreachable_base(self):
        (self.root / "api.cc.contracts.hpp").unlink()
        output = self.output()
        self.invoke("check", *self.source_args(output), "--base-revision", "0" * 40,
                    "--baseline-path", "annotations.json", expected=1)
        manifest, artifacts = load_run(output)
        self.assertEqual(manifest["state"], "completed")
        self.assertEqual(set(artifacts), {"inventory.json", "lint.json"})
        self.assertIn("missing", {row["code"] for row in artifacts["lint.json"]["diagnostics"]})

    def test_comparison_error_retains_lint_and_trusted_base(self):
        baseline = json.loads(self.baseline_path.read_text())
        del baseline["functions"]
        del baseline["baseline_fingerprint"]
        baseline["baseline_fingerprint"] = digest(baseline)
        self.baseline_path.write_text(json.dumps(baseline))
        self.git("commit", "-qam", "Omit function list from coverage baseline")
        self.base = self.git("rev-parse", "HEAD").strip()
        _, (manifest, artifacts) = self.check(expected=2)
        self.assertEqual(manifest["state"], "tool-error")
        self.assertEqual(artifacts["lint.json"]["status"], "passed")
        self.assertEqual(artifacts["baseline.json"]["revision"], self.base)
        self.assertNotIn("coverage.json", artifacts)

    def test_backend_and_strategy_arguments_fail_before_proof_execution(self):
        for extra in (("--whole-program",), ("--async-factor-target", "function-id"),
                      ("--build-jobs", "0"), ("--build-memory-mb", "127")):
            output = self.output()
            result = self.invoke("verify", *self.source_args(output), "--rattle-root", self.root,
                "--antt", self.root / "absent", "--antt-core", self.root / "absent-core",
                "--bazel", self.root / "absent-bazel", *extra, expected=2)
            self.assertIn("tool-error", result.stderr)
            manifest, artifacts = load_run(output)
            self.assertEqual(manifest["state"], "tool-error")
            self.assertFalse(artifacts)

    def test_annotation_baseline_requires_commit_object_not_tag_identity(self):
        self.git("-c", "tag.gpgsign=false", "tag", "-a", "policy-base", "-m", "Annotated policy base", self.base)
        tag = self.git("rev-parse", "refs/tags/policy-base").strip()
        self.assertNotEqual(tag, self.base)
        output = self.output()
        result = self.invoke("check", *self.source_args(output), "--base-revision", tag,
                             "--baseline-path", "annotations.json", expected=2)
        self.assertIn("commit object", result.stderr)
        self.assertEqual(load_run(output)[0]["state"], "tool-error")


if __name__ == "__main__":
    unittest.main()
