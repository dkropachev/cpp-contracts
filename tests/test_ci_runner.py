"""Pure fixture-lifecycle checks for retained manual-suite evidence."""

import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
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


if __name__ == '__main__':
    unittest.main()
