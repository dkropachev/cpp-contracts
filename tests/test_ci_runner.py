"""Pure fixture-lifecycle checks for retained manual-suite evidence."""

import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import subprocess
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import ci
from ci import RetainedTestSuite, retained_proof_evidence


class RetainedRunnerTests(unittest.TestCase):
    def fixture(self, name, events, *, exclusive, fail_setup=False, fail_teardown=False):
        class Fixture(unittest.TestCase):
            @classmethod
            def setUpClass(cls):
                cls.path = Path(os.environ['CPP_CONTRACTS_TEST_ARTIFACTS'])
                cls.path.mkdir(parents=True, exist_ok=not exclusive)
                (cls.path / 'receipt.json').write_text(name)
                events.append((name, 'setup', cls.path))
                cls.addClassCleanup(lambda: events.append((name, 'cleanup', Path(os.environ['CPP_CONTRACTS_TEST_ARTIFACTS']))))
                if fail_setup:
                    raise RuntimeError('deliberate setup failure')

            @classmethod
            def tearDownClass(cls):
                events.append((name, 'teardown', Path(os.environ['CPP_CONTRACTS_TEST_ARTIFACTS'])))
                if fail_teardown:
                    raise RuntimeError('deliberate teardown failure')

            def test_first(self):
                self.assertEqual(Path(os.environ['CPP_CONTRACTS_TEST_ARTIFACTS']), self.path)
                events.append((name, 'test-first', self.path))

            def test_second(self):
                self.assertEqual(Path(os.environ['CPP_CONTRACTS_TEST_ARTIFACTS']), self.path)
                events.append((name, 'test-second', self.path))

        Fixture.__name__ = name
        Fixture.__qualname__ = name
        return Fixture

    def test_classes_keep_distinct_roots_through_setup_teardown_and_retention(self):
        events = []
        with tempfile.TemporaryDirectory() as temporary, patch.dict(os.environ, {'CPP_CONTRACTS_TEST_ARTIFACTS': 'prior-value'}):
            directory = Path(temporary)
            classes = [self.fixture('VerificationStyle', events, exclusive=False),
                       self.fixture('LifetimeStyle', events, exclusive=True),
                       self.fixture('AsyncStyle', events, exclusive=True)]
            nested = unittest.TestSuite(unittest.defaultTestLoader.loadTestsFromTestCase(cls) for cls in classes)
            suite = RetainedTestSuite(nested, directory / 'proof-evidence')
            self.assertEqual(suite.countTestCases(), 6)
            result = unittest.TestResult()
            suite.run(result)
            self.assertTrue(result.wasSuccessful(), result.errors + result.failures)
            self.assertEqual(result.testsRun, 6)
            self.assertEqual(os.environ['CPP_CONTRACTS_TEST_ARTIFACTS'], 'prior-value')
            self.assertEqual(len(set(suite.class_directories.values())), 3)
            for cls in classes:
                stages = [(stage, path) for name, stage, path in events if name == cls.__name__]
                self.assertEqual([stage for stage, _ in stages], ['setup', 'test-first', 'test-second', 'teardown', 'cleanup'])
                self.assertEqual({path for _, path in stages}, {suite.class_directories[cls]})
            class Run:
                pass
            run = Run()
            run.directory = directory
            retained = retained_proof_evidence(run)
            self.assertEqual(len(retained), 3)
            self.assertEqual({(directory / path).read_text() for path in retained}, {cls.__name__ for cls in classes})

    def test_setup_and_teardown_failures_restore_environment_after_class_cleanup(self):
        for failure in ('setup', 'teardown'):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory() as temporary:
                events = []
                cls = self.fixture('BrokenFixture', events, exclusive=True,
                                   fail_setup=failure == 'setup', fail_teardown=failure == 'teardown')
                with patch.dict(os.environ):
                    os.environ.pop('CPP_CONTRACTS_TEST_ARTIFACTS', None)
                    suite = RetainedTestSuite(unittest.defaultTestLoader.loadTestsFromTestCase(cls), Path(temporary) / 'evidence')
                    result = unittest.TestResult()
                    suite.run(result)
                    self.assertEqual(len(result.errors), 1)
                    self.assertNotIn('CPP_CONTRACTS_TEST_ARTIFACTS', os.environ)
                    self.assertEqual(events[-1], ('BrokenFixture', 'cleanup', suite.class_directories[cls]))


class SourceRegistrationTests(unittest.TestCase):
    def test_source_selection_covers_durable_native_and_annotation_features(self):
        required = {"test_durable_inventory.py", "test_native_macro_owners.py", "test_native_query_session.py",
                    "test_annotation_session.py", "test_annotation_session_safety.py"}
        self.assertTrue(required <= set(ci.SOURCE_FILES))
        self.assertEqual(len(ci.SOURCE_FILES), len(set(ci.SOURCE_FILES)))
        self.assertTrue({"isolated_case.py", "fixtures/coverage/api.cc", "fixtures/coverage/api.hh",
                         "fixtures/contracts/api.cc", "fixtures/contracts/api.hh"} <= set(ci.SUPPORT['source']))
        self.assertNotIn("test_annotation_session.py", ci.BOUNDED_PROOF_TESTS)

    def test_registered_inputs_bind_helpers_and_refuse_a_missing_required_feature(self):
        with tempfile.TemporaryDirectory() as temporary, patch.object(ci, 'ROOT', Path(temporary)):
            root = Path(temporary) / 'tests'
            for name in (*ci.SOURCE_FILES, *ci.SUPPORT['source']):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes((name + " fixture bytes").encode())
            files = ci.registered_inputs('source')
            self.assertEqual(files['isolated_case.py'], hashlib.sha256(b'isolated_case.py fixture bytes').hexdigest())
            self.assertEqual(set(files), set(ci.SOURCE_FILES) | set(ci.SUPPORT['source']))
            helper = root / 'isolated_case.py'
            helper.write_bytes(b'changed implementation')
            self.assertNotEqual(ci.registered_inputs('source'), files)
            (root / 'test_annotation_session.py').unlink()
            with self.assertRaisesRegex(ValueError, 'test_annotation_session.py'):
                ci.registered_inputs('source')

    def test_missing_input_fails_runner_before_discovery(self):
        with tempfile.TemporaryDirectory() as temporary, patch.object(ci, 'ROOT', Path(temporary)), \
                patch.object(sys, 'argv', ['ci.py', 'source', '--output-directory', str(Path(temporary) / 'build/output')]), \
                patch.object(ci.unittest.TestLoader, 'discover', side_effect=AssertionError('must not dispatch')):
            self.assertEqual(ci.main(), 2)
            record = json.loads((Path(temporary) / 'build/output/run.json').read_text())
            self.assertIn('required regression input', record['diagnostic'])
            self.assertEqual(record['state'], 'tool-error')

    def test_empty_required_module_is_a_tool_error_before_other_tests(self):
        with tempfile.TemporaryDirectory() as temporary, patch.object(ci, 'ROOT', Path(temporary)), \
                patch.object(sys, 'argv', ['ci.py', 'source', '--output-directory', str(Path(temporary) / 'build/output')]), \
                patch.object(ci, 'registered_inputs', return_value={}), \
                patch.object(ci.unittest.TestLoader, 'discover', return_value=unittest.TestSuite()) as discover:
            self.assertEqual(ci.main(), 2)
            self.assertEqual(discover.call_count, 1)
            record = json.loads((Path(temporary) / 'build/output/run.json').read_text())
            self.assertIn('required regression module contains no tests', record['diagnostic'])

    def test_execution_retains_actual_ids_and_refuses_changed_support_input(self):
        for mutate in (False, True):
            with self.subTest(mutate=mutate), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                (root / 'tests').mkdir()
                (root / 'tests/test_small.py').write_text('# small discovery fixture')
                helper = root / 'tests/isolated_case.py'
                helper.write_text('# original helper identity')
                (root / 'environment').mkdir()
                (root / 'environment/toolchain.lock.json').write_text('{}')
                class Small(unittest.TestCase):
                    def test_actual(self):
                        if mutate:
                            helper.write_text('# changed helper identity')
                test = Small('test_actual')
                with patch.object(ci, 'ROOT', root), patch.dict(ci.SUITES, {'source': ('test_small.py',)}), \
                        patch.dict(ci.SUPPORT, {'source': ('isolated_case.py',)}), \
                        patch.object(sys, 'argv', ['ci.py', 'source', '--output-directory', str(root / 'build/output')]), \
                        patch.object(ci.unittest.TestLoader, 'discover', return_value=unittest.TestSuite([test])), \
                        patch.object(ci.subprocess, 'run', side_effect=[subprocess.CompletedProcess([], 0, 'a' * 40), subprocess.CompletedProcess([], 0, '')]):
                    self.assertEqual(ci.main(), 2 if mutate else 0)
                record = json.loads((root / 'build/output/run.json').read_text())
                if mutate:
                    self.assertEqual(record['state'], 'tool-error')
                    self.assertIn('inputs changed during execution', record['diagnostic'])
                    self.assertFalse((root / 'build/output/tests.json').exists())
                else:
                    evidence = json.loads((root / 'build/output/tests.json').read_text())
                    self.assertEqual(evidence['selected_test_ids'], [test.id()])
                    self.assertEqual(evidence['tests_selected'], evidence['tests_run'])
                    self.assertEqual(evidence['skipped'], [])
                    self.assertEqual(evidence['test_files']['isolated_case.py'], hashlib.sha256(b'# original helper identity').hexdigest())


if __name__ == '__main__':
    unittest.main()
