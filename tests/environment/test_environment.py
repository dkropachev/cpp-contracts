"""Failure and identity checks for the environment evidence runner."""

import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


runner = load("environment_smoke", ROOT / "environment/smoke.py")
cli = load("environment_cli", ROOT / "scripts/environment.py")


class EvidenceTests(unittest.TestCase):
    def test_invalid_lock_invalidates_existing_smoke_success(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            report = path / "environment-report.json"
            report.write_text('{"status":"passed","environment_cache_key":"stale"}')
            argv = ["environment.py", "smoke", "--output", directory]
            with patch.object(sys, "argv", argv), patch.object(cli, "identity", side_effect=ValueError("invalid lock")):
                with self.assertRaises(ValueError):
                    cli.main()
            result = json.loads(report.read_text())
            self.assertEqual(result["status"], "tool-error")
            self.assertNotIn("environment_cache_key", result)

    def test_report_replacement_does_not_require_old_file_writable(self):
        with tempfile.TemporaryDirectory() as directory:
            report = Path(directory) / "environment-report.json"
            report.write_text('{"status":"passed"}')
            report.chmod(0o444)
            cli.publish(report, {"status": "running"})
            self.assertEqual(json.loads(report.read_text())["status"], "running")

    def test_failed_profile_preserves_previous_and_unexamined_states(self):
        profiles = json.loads((ROOT / "environment/profiles.json").read_text())
        report = {"checks": [], "profile_results": runner.profile_results(profiles)}
        timeout = subprocess.TimeoutExpired(["clang++"], 60)
        with tempfile.TemporaryDirectory() as directory:
            report_path = Path(directory) / "report.json"
            with patch.object(runner, "extract_profile", side_effect=[{"status": "passed"}, timeout]):
                with self.assertRaises(subprocess.TimeoutExpired):
                    runner.extract(Path(directory), profiles, None, report, report_path)
            saved = json.loads(report_path.read_text())
        self.assertEqual(len(saved["checks"]), 1)
        self.assertEqual([item["status"] for item in saved["profile_results"]],
                         ["passed", "tool-error", "unexamined", "unexamined", "unexamined", "unexamined"])

    def test_host_docker_waits_have_working_deadlines(self):
        # Exercise actual subprocess timeouts with a stalled daemon shim.
        for blocked in ["image", "run", "rm"]:
            with self.subTest(blocked=blocked), tempfile.TemporaryDirectory() as directory:
                path = Path(directory)
                docker = path / "docker"
                docker.write_text(f"#!{sys.executable}\nimport sys, time, json\nfrom pathlib import Path\n"
                                  f"if sys.argv[1] == {blocked!r}: time.sleep(30)\n"
                                  "if sys.argv[1] == 'image': print('sha256:test')\n"
                                  "if sys.argv[1] == 'run':\n"
                                  f"    directory = Path({str(path / 'output')!r})\n"
                                  "    report = json.loads((directory / 'environment-report.json').read_text())\n"
                                  "    report['status'] = 'partial'\n"
                                  "    (directory / sys.argv[sys.argv.index('--report-name') + 1]).write_text(json.dumps(report))\n")
                docker.chmod(0o755)
                args = SimpleNamespace(output=path / "output", extraction_only=True, seastar=None)
                with patch.dict(os.environ, {"PATH": str(path) + os.pathsep + os.environ["PATH"]}), \
                        patch.object(cli, "PROBE_TIMEOUT", 0.05), \
                        patch.object(cli, "RUN_TIMEOUT", 0.05), \
                        patch.object(cli, "CLEANUP_TIMEOUT", 0.05):
                    with self.assertRaises((subprocess.TimeoutExpired, RuntimeError)):
                        cli.smoke(args, {"base_image": "test", "platform": "linux/amd64"}, "test")
                report = json.loads((args.output / "environment-report.json").read_text())
                self.assertEqual(report["status"], "tool-error")
                self.assertNotIn("environment_cache_key", report)
                self.assertEqual(len(report["profile_results"]), 6)

    def test_late_container_success_cannot_replace_cancellation(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            args = SimpleNamespace(output=path, extraction_only=True, seastar=None)
            receipt = None

            def docker(command, **kwargs):
                nonlocal receipt
                if command[1] == "run":
                    receipt = path / command[command.index("--report-name") + 1]
                    self.assertEqual(command[command.index("--user") + 1], f"{os.getuid()}:{os.getgid()}")
                    self.assertNotIn("--rm", command)
                    raise subprocess.TimeoutExpired(command, 1)
                self.assertEqual(command[1], "rm")
                # Simulate the independent container writer completing during host cleanup.
                saved = json.loads((path / "environment-report.json").read_text())
                self.assertEqual(saved["status"], "running")
                saved["profile_results"][0]["status"] = "running"
                saved.update(status="passed", environment_cache_key="late-success")
                receipt.write_text(json.dumps(saved))
                return subprocess.CompletedProcess(command, 0, "removed", "")

            with patch.object(cli.subprocess, "check_output", return_value="test"), \
                    patch.object(cli.subprocess, "run", side_effect=docker):
                with self.assertRaises(subprocess.TimeoutExpired):
                    cli.smoke(args, {"base_image": "test", "platform": "linux/amd64"}, "test")
            saved = json.loads((path / "environment-report.json").read_text())
            self.assertEqual(saved["status"], "tool-error")
            self.assertNotIn("environment_cache_key", saved)
            self.assertEqual(saved["profile_results"][0]["status"], "tool-error")
            # Further independent receipt publication still cannot alter the current report.
            receipt.write_text('{"status":"passed"}')
            self.assertEqual(json.loads((path / "environment-report.json").read_text())["status"], "tool-error")

    def test_prompt_docker_cleanup_error_invalidates_success(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            args = SimpleNamespace(output=path, extraction_only=True, seastar=None)

            def docker(command, **kwargs):
                if command[1] == "run":
                    receipt = path / command[command.index("--report-name") + 1]
                    saved = json.loads((path / "environment-report.json").read_text())
                    saved.update(status="partial", environment_cache_key="candidate")
                    receipt.write_text(json.dumps(saved))
                    return subprocess.CompletedProcess(command, 0)
                self.assertEqual(command[1], "rm")
                return subprocess.CompletedProcess(command, 1, "", "Cannot connect to the Docker daemon")

            with patch.object(cli.subprocess, "check_output", return_value="test"), \
                    patch.object(cli.subprocess, "run", side_effect=docker):
                with self.assertRaisesRegex(RuntimeError, "Container cleanup failed"):
                    cli.smoke(args, {"base_image": "test", "platform": "linux/amd64"}, "test")
            saved = json.loads((path / "environment-report.json").read_text())
            self.assertEqual(saved["status"], "tool-error")
            self.assertIn("Cannot connect to the Docker daemon", saved["error"])
            self.assertNotIn("environment_cache_key", saved)

    def test_rejection_cannot_be_replaced_by_a_tool_error(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            evidence = runner.run([sys.executable, "-c", "raise SystemExit(1)"], path, "refusal", expected=1)
            self.assertEqual(evidence["exit_code"], 1)
            with self.assertRaisesRegex(RuntimeError, "received 2"):
                runner.run([sys.executable, "-c", "raise SystemExit(2)"], path, "tool-error", expected=1)

    def test_malformed_setup_never_publishes_null_report(self):
        for malformed in ["modes", "lock", "receipt"]:
            with self.subTest(malformed=malformed), tempfile.TemporaryDirectory() as directory:
                path = Path(directory)
                (path / "environment").mkdir()
                profiles = json.loads((ROOT / "environment/profiles.json").read_text())
                if malformed == "modes":
                    profiles["modes"] = None
                (path / "environment/profiles.json").write_text(json.dumps(profiles))
                lock = {"base_image": "test", "platform": "linux/amd64"}
                if malformed == "lock":
                    del lock["base_image"]
                args = SimpleNamespace(output=path, extraction_only=True, seastar=None)

                def docker(command, **kwargs):
                    if command[1] == "run":
                        (path / command[command.index("--report-name") + 1]).write_text("null")
                        return subprocess.CompletedProcess(command, 0)
                    return subprocess.CompletedProcess(command, 1, "", "Error response from daemon: No such container: test")

                with patch.object(cli, "ROOT", path), \
                        patch.object(cli.subprocess, "check_output", return_value="test"), \
                        patch.object(cli.subprocess, "run", side_effect=docker):
                    with self.assertRaises((TypeError, KeyError, RuntimeError)):
                        cli.smoke(args, lock, "test")
                saved = json.loads((path / "environment-report.json").read_text())
                self.assertIsInstance(saved, dict)
                self.assertEqual(saved["status"], "tool-error")
                self.assertNotIn("environment_cache_key", saved)

    def test_success_exit_required_and_failure_output_preserved(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            with self.assertRaises(RuntimeError):
                runner.run([sys.executable, "-c", "import sys; print('bad proof', file=sys.stderr); sys.exit(1)"], path, "failed")
            self.assertIn("bad proof", (path / "failed.stderr").read_text())

    def test_wait_has_a_local_deadline(self):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaises(subprocess.TimeoutExpired):
                runner.run([sys.executable, "-c", "import time; time.sleep(30)"], Path(directory), "blocked", timeout=0.05)

    def test_failed_run_overwrites_previous_success(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            report = path / "environment-report.json"
            report.write_text('{"status":"passed","environment_cache_key":"stale"}')
            argv = ["smoke.py", "--output", directory, "--image-id", "test", "--infrastructure-revision", "test"]
            with patch.object(sys, "argv", argv), patch.object(runner, "digest", side_effect=OSError("missing tool")):
                self.assertEqual(runner.main(), 2)
            result = json.loads(report.read_text())
            self.assertEqual(result["status"], "tool-error")
            self.assertNotIn("environment_cache_key", result)

    def test_image_identity_changes_when_build_recipe_changes(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            (path / "environment").mkdir()
            lock = path / "environment/toolchain.lock.json"
            lock.write_text('{"schema_version":1}')
            dockerfile = path / "environment/Dockerfile"
            dockerfile.write_text("FROM example@sha256:aaa\n")
            with patch.object(cli, "ROOT", path), patch.object(cli, "LOCK", lock):
                first = cli.identity()
                dockerfile.write_text("FROM example@sha256:bbb\n")
                second = cli.identity()
                lock.write_text('{"schema_version":2}')
                third = cli.identity()
            self.assertNotEqual(first[2], second[2])
            self.assertNotEqual(second[1:], third[1:])


if __name__ == "__main__":
    unittest.main()
