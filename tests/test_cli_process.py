"""Benign subprocess-only cleanup checks; no compiler or proof tools."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap
import time
import unittest
from unittest.mock import patch

from cli_process import run_owned


class CliProcessTests(unittest.TestCase):
    def test_cli_result_retains_output_and_exit_code(self):
        result = run_owned([sys.executable, '-c',
            'import sys; print("out"); print("err", file=sys.stderr); sys.exit(7)'], timeout=5)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (7, 'out\n', 'err\n'))

    def check_descendant_cleanup(self, *, timeout):
        with tempfile.TemporaryDirectory() as temporary:
            pidfile = Path(temporary) / 'checker.pid'
            sleeper = 'import time; time.sleep(60)'
            program = ('import pathlib, subprocess, sys, time; '
                f'p = subprocess.Popen([sys.executable, "-c", {sleeper!r}], start_new_session=True, '
                + ('' if timeout else 'stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, ') + '); '
                f'pathlib.Path({str(pidfile)!r}).write_text(str(p.pid)); '
                + ('time.sleep(60)' if timeout else 'sys.exit(0)'))
            arguments = [sys.executable, '-c', program]
            if timeout:
                with self.assertRaises(subprocess.TimeoutExpired):
                    run_owned(arguments, timeout=0.5)
            else:
                result = run_owned(arguments, timeout=0.5)
                self.assertEqual(result.returncode, 0)
            pid = int(pidfile.read_text())
            with self.assertRaises(ProcessLookupError):
                os.kill(pid, 0)

    def test_timeout_reaps_new_session_descendant(self):
        self.check_descendant_cleanup(timeout=True)

    def test_normal_exit_reaps_new_session_descendant(self):
        self.check_descendant_cleanup(timeout=False)

    def test_cancellation_reaps_new_session_descendant(self):
        with tempfile.TemporaryDirectory() as temporary:
            pidfile = Path(temporary) / 'checker.pid'
            program = ('import pathlib, subprocess, sys, time; '
                'p = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"], start_new_session=True); '
                f'pathlib.Path({str(pidfile)!r}).write_text(str(p.pid)); time.sleep(60)')
            supervisor = subprocess.Popen([sys.executable, str(Path(__file__).with_name('cli_process.py')),
                '--timeout', '60', '--', sys.executable, '-c', program],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            try:
                deadline = time.monotonic() + 5
                while not pidfile.exists() and time.monotonic() < deadline:
                    time.sleep(0.01)
                self.assertTrue(pidfile.exists())
                pid = int(pidfile.read_text())
                supervisor.terminate()
                supervisor.communicate(timeout=15)
                self.assertNotEqual(supervisor.returncode, 0)
                with self.assertRaises(ProcessLookupError):
                    os.kill(pid, 0)
            finally:
                if supervisor.poll() is None:
                    supervisor.terminate()
                    supervisor.communicate(timeout=15)

    def test_cancellation_inside_spawn_cleans_child_before_handle_assignment(self):
        # Each isolated driver signals itself after the real fork, before the
        # patched Popen returns. Its pidfd proves cleanup without PID matching;
        # its finally also removes the benign child if the assertion fails.
        driver = textwrap.dedent('''
            import os, select, signal, subprocess, sys
            from unittest.mock import patch
            sys.path.insert(0, sys.argv[1])
            import cli_process
            real_popen = subprocess.Popen
            owned = []
            def spawn(*arguments, **options):
                child = real_popen(*arguments, **options)
                owned.append((child, os.pidfd_open(child.pid)))
                os.kill(os.getpid(), signal.SIGTERM if sys.argv[2] == 'supervise' else signal.SIGINT)
                return child
            def exited(fd):
                poll = select.poll()
                poll.register(fd, select.POLLIN)
                return bool(poll.poll(0))
            try:
                try:
                    with patch.object(cli_process.subprocess, 'Popen', side_effect=spawn):
                        command = [sys.executable, '-c', 'import time; time.sleep(60)']
                        if sys.argv[2] == 'supervise':
                            cli_process.supervise(command, 60)
                        else:
                            cli_process.run_owned(command, timeout=60)
                except KeyboardInterrupt:
                    assert len(owned) == 1
                    assert exited(owned[0][1]), 'spawned child still alive after cancellation'
                else:
                    raise AssertionError('cancellation was not propagated')
                print('owned spawn cleaned')
            finally:
                for child, fd in owned:
                    if not exited(fd):
                        signal.pidfd_send_signal(fd, signal.SIGKILL)
                    child.wait(timeout=5)
                    os.close(fd)
        ''')
        for mode in ('supervise', 'caller'):
            with self.subTest(mode=mode):
                result = subprocess.run([sys.executable, '-c', driver,
                    str(Path(__file__).resolve().parent), mode], capture_output=True, text=True, timeout=20)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual(result.stdout, 'owned spawn cleaned\n')

    def test_spawn_failure_preserves_error_and_signal_handlers(self):
        import signal
        previous = {number: signal.getsignal(number) for number in (signal.SIGINT, signal.SIGTERM)}
        previous_mask = signal.pthread_sigmask(signal.SIG_BLOCK, set())
        with patch('cli_process.subprocess.Popen', side_effect=OSError('spawn failed')):
            with self.assertRaisesRegex(OSError, 'spawn failed'):
                run_owned([sys.executable, '-c', 'pass'], timeout=5)
        self.assertEqual({number: signal.getsignal(number) for number in previous}, previous)
        self.assertEqual(signal.pthread_sigmask(signal.SIG_BLOCK, set()), previous_mask)


if __name__ == '__main__':
    unittest.main()
