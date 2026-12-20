"""Failure and identity checks for the environment evidence runner."""

import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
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
    def test_rejection_cannot_be_replaced_by_a_tool_error(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            evidence = runner.run([sys.executable, "-c", "raise SystemExit(1)"], path, "refusal", expected=1)
            self.assertEqual(evidence["exit_code"], 1)
            with self.assertRaisesRegex(RuntimeError, "received 2"):
                runner.run([sys.executable, "-c", "raise SystemExit(2)"], path, "tool-error", expected=1)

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
