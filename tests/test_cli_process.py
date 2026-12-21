"""Benign subprocess-only cleanup checks; no compiler or proof tools."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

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


if __name__ == '__main__':
    unittest.main()
