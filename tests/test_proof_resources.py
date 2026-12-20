"""Resource guards reject insufficient hosts and cleanup requires exact ownership."""

import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from proof_resources import GIB, evaluate
import run_proof_ci


class ResourceTests(unittest.TestCase):
    def group(self, maximum=12 * GIB, current=0, cpu="200000 100000"):
        return {"memory.max": str(maximum), "memory.current": str(current), "cpu.max": cpu}

    def test_host_requires_reserve_disk_and_effective_ancestor_capacity(self):
        good = evaluate(16 * GIB, 4, [self.group(maximum=16 * GIB)], "host", 40 * GIB)
        self.assertEqual(good["failures"], [])
        for available, groups, disk in ((12 * GIB, [], 40 * GIB),
                (16 * GIB, [self.group(maximum=16 * GIB, current=4 * GIB)], 40 * GIB),
                (16 * GIB, [], 40 * GIB - 1),
                (16 * GIB, [self.group(cpu="100000 100000")], 40 * GIB)):
            with self.subTest(available=available, groups=groups, disk=disk):
                self.assertTrue(evaluate(available, 4, groups, "host", disk)["failures"])

    def test_container_checks_limit_without_demanding_host_reserve(self):
        self.assertEqual(evaluate(12 * GIB, 2, [self.group()], "container")["failures"], [])
        for groups in ([], [self.group(8 * GIB)], [self.group(), self.group(8 * GIB)]):
            self.assertTrue(evaluate(16 * GIB, 2, groups, "container")["failures"])

    def test_recovery_rejects_foreign_container_and_ambiguous_nonce(self):
        with tempfile.TemporaryDirectory() as temporary:
            control = Path(temporary)
            (control / "nonce").write_text("owned")
            (control / "container.id").write_text("a" * 64)
            row = {"Id": "a" * 64, "Image": run_proof_ci.IMAGE_ID,
                   "Config": {"Labels": {run_proof_ci.LABEL: "foreign"}}}
            with patch.object(run_proof_ci, "container_rows", return_value=["a" * 64]), \
                 patch.object(run_proof_ci, "command", side_effect=["a" * 64, json.dumps([row])]), \
                 patch.object(run_proof_ci.subprocess, "run") as remove:
                with self.assertRaisesRegex(ValueError, "mismatched ownership"):
                    run_proof_ci.recover(control)
                remove.assert_not_called()
            with patch.object(run_proof_ci, "container_rows", return_value=["a" * 64, "b" * 64]):
                with self.assertRaisesRegex(ValueError, "multiple containers"):
                    run_proof_ci.recover(control)

    def test_lost_create_response_recovers_only_exact_nonce(self):
        with tempfile.TemporaryDirectory() as temporary:
            control = Path(temporary)
            (control / "nonce").write_text("owned")
            cid = "a" * 64
            row = {"Id": cid, "Image": run_proof_ci.IMAGE_ID,
                   "Config": {"Labels": {run_proof_ci.LABEL: "owned"}}}
            with patch.object(run_proof_ci, "container_rows", side_effect=[[cid], []]), \
                 patch.object(run_proof_ci, "command", side_effect=[cid, json.dumps([row]), ""]), \
                 patch.object(run_proof_ci.subprocess, "run") as remove:
                result = run_proof_ci.recover(control)
                remove.assert_called_once_with(["docker", "rm", "-f", cid], check=True, capture_output=True, timeout=60)
                self.assertEqual(result["status"], "completed")
                self.assertTrue(result["exact_nonce_absent"])

    def test_daemon_failure_remains_unresolved(self):
        with tempfile.TemporaryDirectory() as temporary:
            control = Path(temporary)
            (control / "nonce").write_text("owned")
            with patch.object(run_proof_ci, "container_rows", side_effect=RuntimeError("daemon unavailable")):
                with self.assertRaisesRegex(RuntimeError, "daemon unavailable"):
                    run_proof_ci.recover(control)
            self.assertFalse((control / "cleanup.json").exists())


if __name__ == "__main__":
    unittest.main()
