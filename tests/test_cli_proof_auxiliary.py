"""Bounded benign-process checks for proof-test auxiliary invocations."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import test_cli_proof


class AuxiliaryProcessTests(unittest.TestCase):
    def test_auxiliary_preserves_text_status_and_finite_deadline(self):
        with patch.object(test_cli_proof, 'run_owned', wraps=test_cli_proof.run_owned) as owned:
            result = test_cli_proof.run_auxiliary([sys.executable, '-c',
                'import sys; print("report"); print("diagnostic", file=sys.stderr); sys.exit(1)'])
        self.assertEqual((result.returncode, result.stdout, result.stderr), (1, 'report\n', 'diagnostic\n'))
        self.assertEqual(owned.call_args.kwargs['timeout'], 60)
        with self.assertRaises(subprocess.CalledProcessError):
            result.check_returncode()

    def test_auxiliary_timeout_reaps_new_session_descendant(self):
        with tempfile.TemporaryDirectory() as temporary:
            pidfile = Path(temporary) / 'child.pid'
            program = ('import pathlib, subprocess, sys, time; '
                'p = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"], start_new_session=True); '
                f'pathlib.Path({str(pidfile)!r}).write_text(str(p.pid)); time.sleep(60)')
            with patch.object(test_cli_proof, 'AUXILIARY_TIMEOUT', 0.5):
                with self.assertRaises(subprocess.TimeoutExpired):
                    test_cli_proof.run_auxiliary([sys.executable, '-c', program])
            with self.assertRaises(ProcessLookupError):
                os.kill(int(pidfile.read_text()), 0)


if __name__ == '__main__':
    unittest.main()
