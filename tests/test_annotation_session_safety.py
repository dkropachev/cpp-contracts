"""Pure receipt boundaries and test-process ownership; no C++ parsing."""

import json
from pathlib import Path
import sys
import tempfile
import tracemalloc
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cpp_contracts import annotation_session as adapter
from isolated_case import _record, run_case, run_supervised
import isolated_case


class ReceiptBoundTests(unittest.TestCase):
    def writer(self, directory):
        # This is a writer/validator unit fixture, not inventory or currentness
        # evidence. No operation, native capture or source observation exists.
        writer = adapter.AnnotationSession('unused-unit-fixture', directory)
        writer.output.mkdir()
        writer._identity = adapter.adapter_identity()
        writer._stored = SimpleNamespace(artifact_identity='a' * 64)
        writer._report_hash = 'b' * 64
        return writer

    def test_exact_bound_validates_and_over_bound_keeps_incomplete_marker(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            reference = self.writer(root / 'reference')
            reference._receipt('complete')
            size = (reference.output / 'transaction.json').stat().st_size
            exact = self.writer(root / 'exact')
            with patch.object(adapter, '_TRANSACTION_LIMIT', size):
                exact._receipt('complete')
                self.assertEqual(adapter.validate_session_receipt(exact.output)['status'], 'complete')
            refused = self.writer(root / 'refused')
            refused._receipt('incomplete', 'existing incomplete state')
            marker = (refused.output / 'transaction.json').read_bytes()
            (refused.output / 'raw-preserved').write_bytes(b'retained raw evidence')
            with patch.object(adapter, '_TRANSACTION_LIMIT', size - 1):
                with self.assertRaisesRegex(adapter.AnnotationSessionError, 'exceeds its bound'):
                    refused._receipt('complete')
            self.assertEqual((refused.output / 'transaction.json').read_bytes(), marker)
            self.assertLessEqual((refused.output / 'transaction.json.writing').stat().st_size, size - 1)
            self.assertEqual((refused.output / 'raw-preserved').read_bytes(), b'retained raw evidence')
            with self.assertRaises(adapter.AnnotationSessionError):
                adapter.validate_session_receipt(refused.output)

    def test_utf8_serialization_and_final_newline_count_toward_bound(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            writer = self.writer(root / 'reference')
            writer._receipt('incomplete', 'é\n')
            content = (writer.output / 'transaction.json').read_bytes()
            self.assertEqual(json.loads(content)['error'], 'é\n')
            refused = self.writer(root / 'refused')
            with patch.object(adapter, '_TRANSACTION_LIMIT', len(content) - 1):
                with self.assertRaisesRegex(adapter.AnnotationSessionError, 'exceeds its bound'):
                    refused._receipt('incomplete', 'é\n')
            self.assertFalse((refused.output / 'transaction.json').exists())


class ProcessIsolationTests(unittest.TestCase):
    def assert_settled(self, pid):
        record = _record(pid)
        self.assertTrue(record is None or record['state'] == 'Z', record)

    def test_unheld_process_never_widens_descendant_scope(self):
        records = {101: {'pid': 101, 'parent': 100, 'group': 101, 'start': 1, 'state': 'S'},
                   102: {'pid': 102, 'parent': 101, 'group': 102, 'start': 2, 'state': 'S'}}
        known = {(100, 0): {'pid': 100, 'start': 0, 'fd': 'unit-fixture'}}
        with patch.object(isolated_case, '_ADOPTED_PARENT', None), patch.object(isolated_case, '_alive', return_value=True), \
                patch.object(Path, 'iterdir', return_value=[Path('/proc/101'), Path('/proc/102')]), \
                patch.object(isolated_case, '_record', side_effect=records.get), \
                patch.object(isolated_case, '_hold', return_value=None) as hold:
            self.assertTrue(isolated_case._observe(known))
        self.assertEqual(set(known), {(100, 0)})
        hold.assert_called_once_with(records[101])

    def test_initial_hold_failure_terminates_and_reaps_only_owned_root(self):
        popen = isolated_case.subprocess.Popen
        for failure in (None, OSError('injected hold failure')):
            started = []
            def launch(*args, **kwargs):
                child = popen(*args, **kwargs)
                started.append(child)
                return child
            options = {'side_effect': failure} if isinstance(failure, BaseException) else {'return_value': None}
            with self.subTest(failure=failure), patch.object(isolated_case.subprocess, 'Popen', side_effect=launch), \
                    patch.object(isolated_case, '_hold', **options):
                with self.assertRaises((OSError, RuntimeError)):
                    isolated_case.run_command([sys.executable, '-B', '-c', 'import threading;threading.Event().wait(60)'], timeout=1)
            self.assertEqual(len(started), 1)
            self.assertIsNotNone(started[0].returncode)
            self.assert_settled(started[0].pid)
        with patch.object(isolated_case.os, 'pidfd_open', side_effect=OSError('unavailable')), \
                patch.object(isolated_case.subprocess, 'Popen') as launch:
            with self.assertRaisesRegex(OSError, 'unavailable'):
                isolated_case.run_command([sys.executable, '-B', '-c', 'pass'], timeout=1)
            launch.assert_not_called()

    def test_owned_timeout_stops_native_style_independent_group_and_worker(self):
        with tempfile.TemporaryDirectory() as temporary:
            marker = Path(temporary) / 'pids.json'
            script = ('import json,os,subprocess,sys,threading; '
                'p=subprocess.Popen([sys.executable,"-B","-c","import threading;threading.Event().wait(60)"],start_new_session=True); '
                'open(sys.argv[1],"w").write(json.dumps([os.getpid(),p.pid])); '
                'print("retained timeout witness",flush=True);threading.Event().wait(60)')
            with self.assertRaises((TimeoutError, AssertionError)) as failure:
                run_supervised([sys.executable, '-B', '-c', script, str(marker)], timeout=2)
            self.assertIn('retained timeout witness', '\n'.join(getattr(failure.exception, '__notes__', ())) + str(failure.exception))
            pids = json.loads(marker.read_text())
            for pid in pids:
                self.assert_settled(pid)

    def test_subreaper_settles_orphaned_native_group_on_worker_assertion(self):
        with tempfile.TemporaryDirectory() as temporary:
            marker = Path(temporary) / 'child'
            script = ('import subprocess,sys; '
                'p=subprocess.Popen([sys.executable,"-B","-c","import threading;threading.Event().wait(60)"],start_new_session=True); '
                'open(sys.argv[1],"w").write(str(p.pid));raise AssertionError("owned worker failure")')
            with self.assertRaisesRegex(AssertionError, 'owned worker failure'):
                run_supervised([sys.executable, '-B', '-c', script, str(marker)], timeout=3)
            self.assert_settled(int(marker.read_text()))

    def test_success_and_nonzero_exit_are_preserved(self):
        self.assertEqual(run_supervised([sys.executable, '-B', '-c', 'print("owned success")'], timeout=3)['stdout'], 'owned success\n')
        with self.assertRaisesRegex(AssertionError, 'owned failure'):
            run_supervised([sys.executable, '-B', '-c', 'raise AssertionError("owned failure")'], timeout=3)

    def test_serializer_measurement_preserves_outer_trace_and_peak(self):
        was_tracing = tracemalloc.is_tracing()
        if not was_tracing:
            tracemalloc.start()
        try:
            retained = bytearray(9 * 1024 * 1024)
            before = tracemalloc.get_traced_memory()[1]
            run_case('test_durable_inventory.DurableStorageTests.test_stream_hash_does_not_accumulate_the_logical_json_string', timeout=30)
            self.assertTrue(tracemalloc.is_tracing())
            self.assertGreaterEqual(tracemalloc.get_traced_memory()[1], before)
            self.assertEqual(len(retained), 9 * 1024 * 1024)
        finally:
            if not was_tracing:
                tracemalloc.stop()


if __name__ == '__main__':
    unittest.main()
