"""Resource guards reject insufficient hosts and cleanup requires exact ownership."""

import json
from pathlib import Path
from queue import SimpleQueue
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from proof_resources import GIB, evaluate
import run_proof_ci


class ResourceTests(unittest.TestCase):
    def group(self, maximum=12 * GIB, current=0, cpu="200000 100000"):
        return {"memory.max": str(maximum), "memory.current": str(current), "cpu.max": cpu}

    def test_host_requires_reserve_disk_and_effective_ancestor_capacity(self):
        good = evaluate(16 * GIB, 4, [self.group(maximum=16 * GIB)], "host", 50 * GIB)
        self.assertEqual(good["failures"], [])
        for available, groups, disk in ((12 * GIB, [], 50 * GIB),
                (16 * GIB, [self.group(maximum=16 * GIB, current=4 * GIB)], 50 * GIB),
                (16 * GIB, [], 50 * GIB - 1),
                (16 * GIB, [self.group(cpu="100000 100000")], 50 * GIB)):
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

    def test_monitor_persistence_failure_survives_stale_successful_receipt(self):
        with tempfile.TemporaryDirectory() as temporary:
            control = Path(temporary)
            stop = threading.Event()
            failures = SimpleQueue()
            calls = 0
            real_save = run_proof_ci.save
            def save_then_fail(path, report):
                nonlocal calls
                calls += 1
                if calls == 2:
                    raise OSError('atomic receipt replacement failed')
                real_save(path, report)
            row = {'State': {'Pid': 123, 'OOMKilled': False}}
            # No actual Docker/cgroup calls. One healthy persisted sample is
            # followed by the exact formerly-unreported worker exception.
            with patch.object(run_proof_ci, 'command', return_value=json.dumps([row])), \
                    patch.object(run_proof_ci, 'cgroup_snapshot', return_value=[{}]), \
                    patch.object(run_proof_ci, 'save', side_effect=save_then_fail), \
                    patch.object(stop, 'wait', return_value=False):
                watcher = threading.Thread(target=run_proof_ci.monitor, args=('owned', control, stop, failures))
                watcher.start()
                watcher.join(timeout=2)
                self.assertFalse(watcher.is_alive())
                messages = run_proof_ci.finish_monitor(stop, watcher, failures)
            previous = json.loads((control / 'memory-monitor.json').read_text())
            self.assertEqual(previous['samples'], 1)
            self.assertEqual(previous['errors'], [])
            self.assertTrue(previous['last_running'])
            self.assertEqual(messages, ['OSError: atomic receipt replacement failed'])

    def test_persistent_receipt_failure_does_not_skip_owned_cleanup(self):
        with tempfile.TemporaryDirectory() as temporary:
            control = Path(temporary) / 'control'
            arguments = ['run_proof_ci.py', '--control-directory', str(control),
                         '--output-directory', str(Path(temporary) / 'output')]
            with patch.object(sys, 'argv', arguments), \
                    patch.object(run_proof_ci, 'frozen', return_value={}), \
                    patch.object(run_proof_ci, 'save', side_effect=OSError('storage unavailable')), \
                    patch.object(run_proof_ci, 'terminal_observation', side_effect=OSError('storage unavailable')), \
                    patch.object(run_proof_ci, 'recover') as recover, \
                    patch.object(run_proof_ci.signal, 'signal'):
                # The final exit receipt cannot be persisted either. This is
                # non-success, but cleanup has still been attempted exactly once.
                with self.assertRaisesRegex(OSError, 'storage unavailable'):
                    run_proof_ci.main()
                recover.assert_called_once_with(control)

    def test_unstarted_monitor_is_diagnostic_not_cleanup_exception(self):
        watcher = threading.Thread(target=lambda: None)
        failures = run_proof_ci.finish_monitor(threading.Event(), watcher, SimpleQueue())
        self.assertEqual(len(failures), 1)
        self.assertIn('memory monitor join failed: RuntimeError:', failures[0])

    def test_controller_rejects_zero_child_exit_after_monitor_failure(self):
        with tempfile.TemporaryDirectory() as temporary:
            control = Path(temporary) / 'control'
            arguments = ['run_proof_ci.py', '--control-directory', str(control),
                         '--output-directory', str(Path(temporary) / 'output')]
            def command(argv, timeout=60):
                if argv[:3] == ['docker', 'image', 'inspect']:
                    return run_proof_ci.IMAGE_ID
                if argv[:2] == ['docker', 'create']:
                    return 'a' * 64
                if argv[-1] == '--git-common-dir':
                    return str(Path(__file__).resolve().parents[1] / '.git')
                return ''
            with patch.object(sys, 'argv', arguments), \
                    patch.object(run_proof_ci, 'frozen', return_value={}), \
                    patch.object(run_proof_ci, 'command', side_effect=command), \
                    patch.object(run_proof_ci, 'inspect_resources', return_value={'status': 'passed'}), \
                    patch.object(run_proof_ci.subprocess, 'Popen') as popen, \
                    patch.object(run_proof_ci.threading, 'Thread') as thread, \
                    patch.object(run_proof_ci, 'terminal_observation'), \
                    patch.object(run_proof_ci, 'recover') as recover, \
                    patch.object(run_proof_ci.signal, 'signal'):
                def monitor_failed():
                    run_proof_ci.save(control / 'memory-monitor.json', {
                        'errors': [], 'last_running': {'state': {'Pid': 123}}, 'max_oom_kill_events': 0})
                    thread.call_args.kwargs['args'][-1].put('OSError: replacement failed')
                thread.return_value.start.side_effect = monitor_failed
                thread.return_value.is_alive.return_value = False
                popen.return_value.wait.return_value = 0
                popen.return_value.poll.return_value = 0
                self.assertEqual(run_proof_ci.main(), 2)
                recover.assert_called_once_with(control)
            result = json.loads((control / 'exit.json').read_text())
            self.assertEqual(result['exit_code'], 2)
            self.assertEqual(result['monitor_failures'], ['OSError: replacement failed'])


if __name__ == "__main__":
    unittest.main()
