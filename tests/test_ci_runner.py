"""Pure fixture-lifecycle checks for retained manual-suite evidence."""

from contextlib import ExitStack, redirect_stderr, redirect_stdout
import errno
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import subprocess
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import ci
import run_proof_ci
import isolated_case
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

    def test_proof_shards_run_each_exclusive_class_in_one_block(self):
        # Keep the real selection order, replacing costly proofs with fixtures
        # that require the same exclusive setup as NativeLifetimeTests.
        for shard, selection in ci.PROOF_SHARDS.items():
            with self.subTest(shard=shard), tempfile.TemporaryDirectory() as tmp:
                names = [test.rsplit('.', 1)[0] for test in selection]
                classes = {name: self.fixture(name, [], exclusive=True) for name in set(names)}
                tests = unittest.TestSuite(classes[name]('test_first') for name in names)
                result = unittest.TestResult()
                RetainedTestSuite(tests, Path(tmp) / 'proof-evidence').run(result)
                self.assertTrue(result.wasSuccessful(), result.errors + result.failures)
                self.assertEqual(result.testsRun, len(selection))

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

    def test_retention_prunes_private_trees_and_keeps_only_ordered_regular_files(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            origin = directory / 'proof-evidence'
            root = origin / 'class-0000'
            private = (root / '.git', root / 'build/bazel-output')
            for path in private:
                path.mkdir(parents=True)
                (path / 'private').write_text('excluded')
            (root / '.gitignore').write_bytes(b'')
            (root / 'bazel-log').write_text('excluded')
            (root / 'build/checked.theorem').write_bytes(b'proof' * 100000)
            (root / 'summary').write_text('passed')
            (root / 'alias').symlink_to(root / 'summary')
            (root / 'indirect').symlink_to(root / 'build', target_is_directory=True)
            os.mkfifo(root / 'pipe')

            scan = os.scandir

            def checked_scan(path):
                self.assertNotIn(Path(path), private)
                return scan(path)

            with patch.object(os, 'scandir', checked_scan):
                evidence = retained_proof_evidence(Mock(directory=directory))
            names = ['.gitignore', 'build/checked.theorem', 'summary']
            expected = {'retained/proof-evidence/class-0000/' + name:
                        hashlib.sha256((root / name).read_bytes()).hexdigest() for name in names}
            self.assertEqual(list(evidence.items()), list(expected.items()))
            for path, digest in evidence.items():
                self.assertEqual(hashlib.sha256((directory / path).read_bytes()).hexdigest(), digest)

            indirect = directory / 'other-run'
            indirect.mkdir()
            (indirect / 'proof-evidence').symlink_to(origin, target_is_directory=True)
            self.assertEqual(retained_proof_evidence(Mock(directory=indirect)), {})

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


class IsolatedProcessObservationTests(unittest.TestCase):
    record = {'pid': 1234, 'start': 70}

    def test_esrch_read_is_absent(self):
        with patch.object(isolated_case.Path, 'read_text', side_effect=ProcessLookupError(errno.ESRCH, 'gone')):
            self.assertIsNone(isolated_case._record(1234))

    def test_hold_closes_acquired_pidfd_after_esrch_read(self):
        with patch.object(isolated_case.os, 'pidfd_open', return_value=42) as opened, \
             patch.object(isolated_case.os, 'close') as close, \
             patch.object(isolated_case.Path, 'read_text', side_effect=ProcessLookupError(errno.ESRCH, 'gone')):
            self.assertIsNone(isolated_case._hold(self.record))
        opened.assert_called_once_with(1234)
        close.assert_called_once_with(42)

    def test_enoent_still_absent(self):
        with patch.object(isolated_case.Path, 'read_text', side_effect=FileNotFoundError(errno.ENOENT, 'gone')):
            self.assertIsNone(isolated_case._record(1234))

    def test_hold_closes_on_preexisting_enoent(self):
        with patch.object(isolated_case.os, 'pidfd_open', return_value=42), \
             patch.object(isolated_case.os, 'close') as close, \
             patch.object(isolated_case.Path, 'read_text', side_effect=FileNotFoundError(errno.ENOENT, 'gone')):
            self.assertIsNone(isolated_case._hold(self.record))
        close.assert_called_once_with(42)

    def test_reused_pid_start_mismatch_refused(self):
        fields = ['R', '1', '1234'] + ['0'] * 16 + ['71']
        with patch.object(isolated_case.os, 'pidfd_open', return_value=42), \
             patch.object(isolated_case.os, 'close') as close, \
             patch.object(isolated_case.Path, 'read_text', return_value='1234 (child) ' + ' '.join(fields)):
            self.assertIsNone(isolated_case._hold(self.record))
        close.assert_called_once_with(42)

    def test_permission_error_propagates(self):
        error = PermissionError(errno.EACCES, 'denied')
        with patch.object(isolated_case.Path, 'read_text', side_effect=error):
            with self.assertRaises(PermissionError) as caught:
                isolated_case._record(1234)
        self.assertIs(caught.exception, error)

    def test_other_oserror_propagates_and_closes_pidfd(self):
        error = OSError(errno.EIO, 'io')
        with patch.object(isolated_case.os, 'pidfd_open', return_value=42), \
             patch.object(isolated_case.os, 'close') as close, \
             patch.object(isolated_case.Path, 'read_text', side_effect=error):
            with self.assertRaises(OSError) as caught:
                isolated_case._hold(self.record)
        self.assertIs(caught.exception, error)
        close.assert_called_once_with(42)

    def test_vanished_before_pidfd_has_no_close(self):
        with patch.object(isolated_case.os, 'pidfd_open', side_effect=ProcessLookupError(errno.ESRCH, 'gone')), \
             patch.object(isolated_case.os, 'close') as close:
            self.assertIsNone(isolated_case._hold(self.record))
        close.assert_not_called()


class SourceRegistrationTests(unittest.TestCase):
    def test_source_selection_covers_durable_native_and_annotation_features(self):
        required = {"test_inventory_instantiated.py", "test_durable_inventory.py", "test_native_macro_owners.py", "test_native_query_session.py",
                    "test_annotation_encoding.py", "test_annotation_session.py", "test_annotation_session_safety.py",
                    "test_shared_interface.py", "test_shared_cpp_adapter.py", "test_incremental_verification.py",
                    "test_cli.py", "test_cli_options.py", "test_cli_suites.py", "test_cli_durable.py",
                    "test_reports.py", "test_ci_runner.py"}
        self.assertTrue(required <= set(ci.SOURCE_FILES))
        self.assertEqual(len(ci.SOURCE_FILES), len(set(ci.SOURCE_FILES)))
        self.assertEqual(len(ci.FULL_PROOF_FILES), len(set(ci.FULL_PROOF_FILES)))
        self.assertIn("test_shared_cpp_adapter_proof.py", ci.FULL_PROOF_FILES)
        self.assertTrue({"isolated_case.py", "fixtures/coverage/api.cc", "fixtures/coverage/api.hh",
                         "fixtures/contracts/api.cc", "fixtures/contracts/api.hh",
                         "fixtures/verification/driver.cc", "fixtures/verification/src/cases.cc"} <= set(ci.SUPPORT['source']))
        self.assertNotIn("test_annotation_session.py", ci.BOUNDED_PROOF_TESTS)
        for suite_name in ci.SUITES:
            if suite_name == "proof":
                for selection in ci.PROOF_SELECTIONS:
                    self.assertTrue(ci.registered_inputs("proof", proof_selection=selection))
            else:
                self.assertTrue(ci.registered_inputs(suite_name))
        # Modules in SOURCE_FILES run in the Clang-only base image with zero skips allowed;
        # they must not guard tests on Rust nightly or AnTT/Rattle proof tools.
        for name in ("test_shared_cpp_adapter.py", "test_incremental_verification.py"):
            source = (ci.ROOT / "tests" / name).read_text()
            self.assertNotIn("HAVE_RUST_NIGHTLY", source, name)
            self.assertNotIn("requires pinned AnTT", source, name)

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

    def test_parallel_source_run_preserves_module_fixtures_and_fails_on_a_skip(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'tests').mkdir()
            (root / 'environment').mkdir()
            (root / 'environment/toolchain.lock.json').write_text('{}')
            (root / 'tests/test_parallel_fixture.py').write_text(
                'import unittest\n'
                'def setUpModule():\n'
                '    global setup_complete\n'
                '    setup_complete = True\n'
                'class Fixture(unittest.TestCase):\n'
                '    def test_setup(self):\n'
                '        self.assertTrue(setup_complete)\n')
            (root / 'tests/test_parallel_skip.py').write_text(
                'import unittest\n'
                'class Skip(unittest.TestCase):\n'
                '    def test_skipped(self):\n'
                '        self.skipTest("required fixture skipped")\n')
            modules = ('test_parallel_fixture.py', 'test_parallel_skip.py')
            output = root / 'build/output'
            arguments = ['ci.py', 'source', '--source-workers', '2', '--output-directory', str(output)]
            git = [subprocess.CompletedProcess([], 0, 'a' * 40), subprocess.CompletedProcess([], 0, '')]
            with patch.object(ci, 'ROOT', root), patch.dict(ci.SUITES, {'source': modules}), \
                    patch.dict(ci.SUPPORT, {'source': ()}), patch.object(sys, 'argv', arguments), \
                    patch.object(sys, 'path', sys.path.copy()), patch.object(ci.subprocess, 'run', side_effect=git), \
                    redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                self.assertEqual(ci.main(), 1)
            record = json.loads((output / 'tests.json').read_text())
            self.assertEqual(record['selected_test_ids'],
                             ['test_parallel_fixture.Fixture.test_setup', 'test_parallel_skip.Skip.test_skipped'])
            self.assertEqual(record['source_workers'], 2)
            self.assertEqual(record['tests_run'], 2)
            self.assertEqual(record['errors'], [])
            self.assertEqual(record['failures'], [])
            self.assertEqual([entry['reason'] for entry in record['skipped']], ['required fixture skipped'])


class ProofSelectionTests(unittest.TestCase):
    TOOL = 'test_verification.VerificationTests.test_actual_during_bazel_build_tool_change_invalidates_fresh_report'
    EXCEPTIONAL = 'test_preservation_full_mir.PreservationFullMirTests.test_original_exceptional_complete_state_to_actual_mir'
    SHARDS = {
        'cli-positive': (
            'test_cli_proof.CliProofTests.test_real_cli_positive_and_freshness',
            'test_lifetime_native.NativeLifetimeTests.test_caller_owned_unsigned_update_and_cleanup',
            'test_lifetime_native.NativeLifetimeTests.test_actual_body_closure_cleanup_and_independent_emitter',
            'test_lifetime_native.NativeLifetimeTests.test_four_source_cleanup_paths_have_checked_nonvacuous_outcomes',
            'test_lifetime_native.NativeLifetimeTests.test_native_double_cleanup_has_checked_model_witness_and_wrong_outcome_rejects',
            'test_getter_proof.GetterProofTests.test_getter_and_wrong_field',
        ),
        'closed-calls': (
            'test_composition_native.ClosedCallTests.test_selected_call_verdict_and_baseline_objects',
        ),
        'cli-violation': (
            'test_cli_proof.CliProofTests.test_real_cli_checked_violation',
            'test_pilot.PilotTests.test_real_component_proofs_preserve_unproved_executable_scope',
            'test_pilot.PilotTests.test_relabelled_or_rehashed_component_join_cannot_replace_selected_evidence',
            'test_pilot.PilotTests.test_wrong_source_contract_is_checked_refusal_not_executable_violation',
            'test_pilot.PilotTests.test_changed_source_contract_context_and_retained_theorem_invalidate',
            'test_pilot.PilotTests.test_existing_outputs_and_unexamined_targets_do_not_reuse_success',
        ),
        'source-freshness': (
            'test_verification.VerificationTests.test_actual_during_bazel_build_source_change_invalidates_fresh_report',
            'test_verification.VerificationTests.test_missing_checker_reports_tool_error_without_proof',
            'test_cpp_replay.HeaderReplay.test_single_header_edit_invalidates_checked_result',
        ),
        'codegen': (
            'test_codegen_native.ObservableEntryProofTests.test_observable_entry_both_presets',
        ),
    }

    def test_finite_selections_cover_the_same_proofs_as_the_local_bounded_suite(self):
        self.assertEqual(ci.PROOF_SHARDS, self.SHARDS)
        bounded = tuple(test for shard in self.SHARDS.values() for test in shard)
        self.assertEqual(ci.BOUNDED_PROOF_TESTS, bounded)
        self.assertEqual(ci.PROOF_SELECTIONS, {'bounded': bounded, **self.SHARDS,
            'tool-freshness': (self.TOOL,), 'preservation-exceptional': (self.EXCEPTIONAL,)})
        self.assertEqual(set(run_proof_ci.PROOF_SELECTIONS), set(ci.PROOF_SELECTIONS))
        self.assertEqual(ci.SUITES['proof'], ('test_cli_proof.py', 'test_verification.py', 'test_pilot.py'))

    def test_cleanup_selection_retains_both_sources_and_the_shared_generator(self):
        required = {"test_lifetime_native.py", "test_lifetime_components.py",
                    "fixtures/lifetime-borrowed/src/cases.cc",
                    "fixtures/lifetime-native/src/cases.cc", "fixtures/lifetime-native/support.hh"}
        for selection in ("bounded", "cli-positive"):
            self.assertTrue(required <= set(ci.registered_inputs("proof", proof_selection=selection)))

    def proof_fixture(self, root, selection, *, skipped=False, wrong_id=False, mutate_support=False):
        (root / 'environment').mkdir()
        (root / 'environment/toolchain.lock.json').write_bytes(b'{}')
        (root / 'tests').mkdir()
        for name in (*ci.SUITES['proof'], *ci.SUPPORT['proof'], *ci.PROOF_SELECTION_INPUTS.get(selection or "bounded", ())):
            (root / 'tests' / name).parent.mkdir(parents=True, exist_ok=True)
            (root / 'tests' / name).write_text('# synthetic input identity: ' + name)
        expected = ci.PROOF_SELECTIONS[selection or 'bounded']
        class Selected(unittest.TestCase):
            def __init__(self, identifier):
                super().__init__('runTest')
                self.identifier = identifier

            def id(self):
                return self.identifier

            def runTest(self):
                if mutate_support:
                    (root / 'tests/fixtures/lifetime/src/cases.cc').write_text('changed actual support input')
                if skipped:
                    self.skipTest('required-case refusal fixture')
        tests = unittest.TestSuite(Selected('wrong-method' if wrong_id else name) for name in expected)
        installed = Path('/opt/cpp-contracts/toolchain.lock.json')
        original_file, original_read = Path.is_file, Path.read_bytes
        def is_file(path):
            return True if path == installed else original_file(path)
        def read(path):
            return b'{}' if path == installed else original_read(path)
        argv = ['ci.py', 'proof', '--output-directory', str(root / 'build/proof')]
        if selection:
            argv += ['--proof-selection', selection]
        with ExitStack() as stack:
            stack.enter_context(patch.object(ci, 'ROOT', root))
            stack.enter_context(patch.object(sys, 'argv', argv))
            stack.enter_context(patch.object(Path, 'is_file', is_file))
            stack.enter_context(patch.object(Path, 'read_bytes', read))
            stack.enter_context(patch.object(ci, 'inspect_resources', return_value={'status': 'passed', 'effective_memory_limit_bytes': 12 * 1024 ** 3}))
            load = stack.enter_context(patch.object(ci.unittest.TestLoader, 'loadTestsFromNames', return_value=tests))
            stack.enter_context(patch.object(ci.subprocess, 'run', side_effect=[subprocess.CompletedProcess([], 0, 'a' * 40), subprocess.CompletedProcess([], 0, '')]))
            stack.enter_context(redirect_stderr(io.StringIO()))
            stack.enter_context(redirect_stdout(io.StringIO()))
            code = ci.main()
        load.assert_called_once_with(expected)
        return code, root / 'build/proof'

    def test_actual_dispatch_retains_exact_count_ids_and_selection(self):
        for selection in (None, *self.SHARDS, 'tool-freshness', 'preservation-exceptional'):
            with self.subTest(selection=selection), tempfile.TemporaryDirectory() as temporary:
                code, output = self.proof_fixture(Path(temporary), selection)
                self.assertEqual(code, 0)
                evidence = json.loads((output / 'tests.json').read_text())
                mode = selection or 'bounded'
                self.assertEqual(evidence['proof_selection'], mode)
                self.assertEqual(evidence['selected_test_ids'], list(ci.PROOF_SELECTIONS[mode]))
                self.assertEqual(evidence['tests_selected'], len(ci.PROOF_SELECTIONS[mode]))
                self.assertEqual(evidence['tests_run'], evidence['tests_selected'])
                self.assertEqual(evidence['skipped'], [])
                self.assertEqual(len(evidence['class_artifact_directories']), 1)
                self.assertIn('cli_process.py', evidence['test_files'])

    def test_required_case_skip_fails_and_wrong_selected_id_never_runs(self):
        for mode, wrong in ((mode, wrong) for mode in (*self.SHARDS, 'tool-freshness', 'preservation-exceptional') for wrong in (False, True)):
            with self.subTest(selection=mode, wrong_id=wrong), tempfile.TemporaryDirectory() as temporary:
                code, output = self.proof_fixture(Path(temporary), mode, skipped=not wrong, wrong_id=wrong)
                self.assertEqual(code, 2 if wrong else 1)
                record = json.loads((output / 'run.json').read_text())
                if wrong:
                    self.assertEqual(record['state'], 'tool-error')
                    self.assertIn('exact proof selection', record['diagnostic'])
                    self.assertFalse((output / 'tests.json').exists())
                else:
                    evidence = json.loads((output / 'tests.json').read_text())
                    self.assertEqual(evidence['status'], 'failed')
                    self.assertEqual(len(evidence['skipped']), len(ci.PROOF_SELECTIONS[mode]))
                    self.assertEqual(evidence['tests_run'], len(ci.PROOF_SELECTIONS[mode]))

    def test_invalid_or_nonproof_selection_refuses_before_run_or_container(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for suite, mode in (('proof', 'arbitrary.import'), ('source', 'tool-freshness'), ('full', 'tool-freshness'), ('source', 'preservation-exceptional'), ('full', 'preservation-exceptional')):
                with self.subTest(suite=suite, selection=mode), patch.object(sys, 'argv',
                        ['ci.py', suite, '--output-directory', str(root / 'output'), '--proof-selection', mode]), \
                        patch.object(ci, 'Run') as run, redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as failure:
                    ci.main()
                self.assertEqual(failure.exception.code, 2)
                run.assert_not_called()
            control = root / 'control'
            with patch.object(sys, 'argv', ['run_proof_ci.py', '--control-directory', str(control),
                    '--output-directory', str(root / 'output'), '--proof-selection', 'arbitrary.import']), \
                    patch.object(run_proof_ci, 'command') as command, redirect_stderr(io.StringIO()), \
                    self.assertRaises(SystemExit) as failure:
                run_proof_ci.main()
            self.assertEqual(failure.exception.code, 2)
            command.assert_not_called()
            self.assertFalse(control.exists())

    def test_production_runner_forwards_only_finite_choice_and_preserves_caps_and_cleanup(self):
        cases = ((None, 4, '4', 1, 12000), ('closed-calls', 4, '4', 1, 12000),
                 ('preservation-exceptional', 8, '4', 1, 12000), ('codegen', 3.5, '3', 1, 12000),
                 ('tool-freshness', 2.5, '2', 1, 12000), ('cli-positive', 3.9, '3', 1, 12000),
                 ('cli-positive', 4, '4', 2, 8192), ('cli-violation', 4, '4', 2, 8192),
                 ('source-freshness', 4, '4', 2, 8192), ('tool-freshness', 8, '4', 2, 8192),
                 ('codegen', 4, '4', 2, 8192))
        for selection, host_cpus, expected_cpus, jobs, memory in cases:
            with self.subTest(selection=selection, host_cpus=host_cpus), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                control, output = root / 'control', root / 'output'
                cid = 'b' * 64
                captured = []
                def command(arguments, **_options):
                    if arguments[:2] == ['docker', 'create']:
                        captured.append(arguments)
                        return cid
                    if arguments[:3] == ['docker', 'image', 'inspect']:
                        return run_proof_ci.IMAGE_ID
                    if arguments[0] == 'git' and arguments[-1] == '--git-common-dir':
                        return '/unit/common.git'
                    if arguments[0] == 'git' and arguments[-2:] == ['status', '--porcelain']:
                        return ''
                    raise AssertionError('unexpected mocked command: ' + repr(arguments))
                client = Mock()
                client.wait.return_value = 0
                client.poll.return_value = 0
                watcher = Mock()
                watcher.is_alive.return_value = False
                argv = ['run_proof_ci.py', '--control-directory', str(control), '--output-directory', str(output)]
                if selection:
                    argv += ['--proof-selection', selection]
                with patch.object(sys, 'argv', argv), patch.object(run_proof_ci.signal, 'signal'), \
                        patch.object(run_proof_ci, 'command', side_effect=command), \
                        patch.object(run_proof_ci, 'frozen', return_value={'head': 'synthetic', 'files': {}}), \
                        patch.object(run_proof_ci, 'inspect_resources', return_value={'status': 'passed', 'effective_cpus': host_cpus}), \
                        patch.object(run_proof_ci.subprocess, 'Popen', return_value=client), \
                        patch.object(run_proof_ci.threading, 'Thread', return_value=watcher), \
                        patch.object(run_proof_ci, 'final_monitor_errors', return_value=[]), \
                        patch.object(run_proof_ci, 'terminal_observation'), patch.object(run_proof_ci, 'recover') as recover:
                    self.assertEqual(run_proof_ci.main(), 0)
                self.assertEqual(len(captured), 1)
                arguments = captured[0]
                self.assertEqual(arguments[-1], selection or 'bounded')
                self.assertEqual(arguments[-2], str(output))
                self.assertEqual(arguments[-4], 'mkdir -p "$HOME"; exec python3 scripts/ci.py proof --proof-selection "$2" --output-directory "$1"')
                for option, value in (('--cpus', expected_cpus), ('--memory', '12g'), ('--memory-swap', '12g'), ('--pids-limit', '1024')):
                    self.assertEqual(arguments[arguments.index(option) + 1], value)
                self.assertIn(f'CPP_CONTRACTS_TEST_BUILD_JOBS={jobs}', arguments)
                self.assertIn(f'CPP_CONTRACTS_TEST_BUILD_MEMORY_MB={memory}', arguments)
                client.wait.assert_called_once_with(timeout=5400)
                recover.assert_called_once_with(control)
                record = json.loads((control / 'command.json').read_text())
                self.assertEqual(record['proof_selection'], selection or 'bounded')
                self.assertEqual(record['timeout_seconds'], 5400)


    def test_exceptional_support_is_registered_and_missing_or_changed_input_refuses(self):
        required = {'test_preservation_full_mir.py', 'test_lifetime_components.py',
            'fixtures/lifetime/driver.cc', 'fixtures/lifetime/src/cases.cc',
            'fixtures/preservation/exceptional-scope.json', 'fixtures/preservation/exceptional-contracts.nonbinding.hpp'}
        self.assertEqual(set(ci.PROOF_SELECTION_INPUTS['preservation-exceptional']), required)
        self.assertTrue(required <= set(ci.registered_inputs('proof', proof_selection='preservation-exceptional')))
        self.assertEqual(required.intersection(ci.registered_inputs('proof')), {'test_lifetime_components.py'})
        with tempfile.TemporaryDirectory() as temporary:
            code, output = self.proof_fixture(Path(temporary), 'preservation-exceptional', mutate_support=True)
            self.assertEqual(code, 2)
            self.assertIn('inputs changed', json.loads((output / 'run.json').read_text())['diagnostic'])
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in (*ci.SUITES['proof'], *ci.SUPPORT['proof'], *required):
                path = root / 'tests' / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('synthetic registered input')
            (root / 'tests/fixtures/preservation/exceptional-scope.json').unlink()
            with patch.object(ci, 'ROOT', root), self.assertRaisesRegex(ValueError, 'exceptional-scope.json'):
                ci.registered_inputs('proof', proof_selection='preservation-exceptional')

    def test_exceptional_workflow_is_manual_only_and_excludes_other_jobs(self):
        workflow = (Path(__file__).parents[1] / '.github/workflows/contract-checks.yml').read_text()
        condition = "github.event_name != 'workflow_dispatch' || inputs.proof_selection != 'preservation-exceptional'"
        ordinary = '    if: ${{ ' + condition + ' }}'
        selected = "    if: ${{ github.event_name == 'workflow_dispatch' && inputs.proof_selection == 'preservation-exceptional' }}"
        for job in ('source-regressions', 'tool-freshness-regression', *('proof-' + name for name in self.SHARDS)):
            self.assertIn('  ' + job + ':\n' + ordinary, workflow)
        self.assertIn('  proof-regressions:\n    if: ${{ always() && (' + condition + ') }}', workflow)
        self.assertIn('  exceptional-preservation:\n' + selected, workflow)
        self.assertIn('default: standard', workflow)
        self.assertIn('options: [standard, preservation-exceptional]', workflow)
        for event, selection, ordinary_runs, exceptional_runs in (
                ('pull_request', '', True, False), ('push', '', True, False),
                ('workflow_dispatch', 'standard', True, False),
                ('workflow_dispatch', 'preservation-exceptional', False, True)):
            self.assertEqual(event != 'workflow_dispatch' or selection != 'preservation-exceptional', ordinary_runs)
            self.assertEqual(event == 'workflow_dispatch' and selection == 'preservation-exceptional', exceptional_runs)
        job = workflow.split('  exceptional-preservation:\n', 1)[1]
        for text in ('runs-on: ubuntu-24.04', 'timeout-minutes: 120', '--proof-selection preservation-exceptional',
                     '5700s python3 scripts/run_proof_ci.py', '--recover --control-directory build/ci/preservation-exceptional-control',
                     'build/ci/preservation-exceptional/retained', '837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e',
                     run_proof_ci.IMAGE_ID):
            self.assertIn(text, job)
        self.assertNotIn('--proof-selection bounded', job)
        self.assertNotIn('scripts/ci.py full', job)

    def test_proof_workflow_gates_each_shard_and_retains_distinct_records(self):
        workflows = Path(__file__).parents[1] / '.github/workflows'
        workflow = (workflows / 'contract-checks.yml').read_text()
        reusable = (workflows / 'proof-shard.yml').read_text()
        for selection in self.SHARDS:
            caller = workflow.split(f'  proof-{selection}:\n', 1)[1].split('\n\n', 1)[0]
            self.assertIn('uses: ./.github/workflows/proof-shard.yml', caller)
            self.assertIn(f'selection: {selection}', caller)
        gate = workflow.split('  proof-regressions:\n', 1)[1].split('\n\n', 1)[0]
        needs = ', '.join('proof-' + name for name in self.SHARDS)
        self.assertIn(f'needs: [{needs}]', gate)
        self.assertIn("PROOF_RESULTS: ${{ join(needs.*.result, ' ') }}", gate)
        script = gate.split('        run: ', 1)[1]
        successes = ['success'] * len(self.SHARDS)
        for first, expected_exit in (('success', 0), ('failure', 1), ('cancelled', 1), ('skipped', 1), ('', 1)):
            results = ' '.join([first, *successes[1:]]).strip()
            with self.subTest(results=results):
                result = subprocess.run(['bash', '-c', script], env={**os.environ, 'PROOF_RESULTS': results})
                self.assertEqual(result.returncode, expected_exit)
        for text in ('workflow_call:', '--proof-selection "$PROOF_SELECTION"',
                     'PROOF_SELECTION: ${{ inputs.selection }}', 'contract-proof-${{ inputs.selection }}-',
                     '--recover --control-directory build/ci/proof-control', 'build/ci/proof/retained',
                     'persist-credentials: false', run_proof_ci.IMAGE_ID):
            self.assertIn(text, reusable)

    def positive_retention_fixture(self, root):
        directory, control = root / 'output', root / 'control'
        directory.mkdir(); control.mkdir()
        (control / 'nonce').write_text('a' * 32)
        (control / 'container.id').write_text('b' * 64)
        (control / 'cleanup.json').write_text(json.dumps({'status': 'completed', 'container_id': 'b' * 64, 'exact_nonce_absent': True}))
        (control / 'command.json').write_text(json.dumps({'proof_selection': 'preservation-exceptional', 'arguments': ['docker', '--name', 'cpp-contracts-proof-' + 'a' * 32, '--label', run_proof_ci.LABEL + '=' + 'a' * 32, str(directory), 'preservation-exceptional']}))
        origin = directory / 'proof-evidence/class-0000'
        origin.mkdir(parents=True)
        (origin / 'actual-input.json').write_text('retained input fixture, not a proof')
        (origin / 'bazel-output').mkdir()
        (origin / 'bazel-output/private').write_text('private cache fixture')
        (origin / 'indirect').symlink_to(origin / 'actual-input.json')
        return directory, control

    def test_positive_failure_retention_requires_completed_exact_cleanup(self):
        for change in ('absent', 'cid', 'selection', 'output', 'nonce'):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as temporary:
                directory, control = self.positive_retention_fixture(Path(temporary))
                if change in ('absent', 'cid'):
                    p = control / 'cleanup.json'; value = json.loads(p.read_text())
                    value['exact_nonce_absent' if change == 'absent' else 'container_id'] = False if change == 'absent' else 'c' * 64
                else:
                    p = control / 'command.json'; value = json.loads(p.read_text())
                    if change == 'selection': value['proof_selection'] = 'bounded'
                    elif change == 'nonce': value['arguments'][4] = run_proof_ci.LABEL + '=' + 'd' * 32
                    else: value['arguments'][-2] = str(directory.parent / 'other-output')
                p.write_text(json.dumps(value))
                with patch.object(ci, 'retained_proof_evidence') as retain, self.assertRaises(ValueError):
                    ci.retain_cleaned_positive(directory, control)
                retain.assert_not_called()

    def test_positive_failure_data_retains_without_running_or_overwriting_results(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory, control = self.positive_retention_fixture(Path(temporary))
            original = b'{"state":"failed","original_exit":137}\n'
            (directory / 'run.json').write_bytes(original)
            with patch.object(ci.subprocess, 'run', side_effect=AssertionError('no execution')):
                result = ci.retain_cleaned_positive(directory, control)
            self.assertEqual(result['proof_status'], 'unproved')
            self.assertEqual(list(result['files']), ['retained/proof-evidence/class-0000/actual-input.json'])
            self.assertEqual((directory / 'run.json').read_bytes(), original)
            self.assertFalse((directory / 'tests.json').exists())
            (directory / 'tests.json').write_text(json.dumps({'proof_evidence': result['files']}))
            with patch.object(ci, 'retained_proof_evidence') as retain:
                ci.retain_cleaned_positive(directory, control)
            retain.assert_not_called()
            (directory / next(iter(result['files']))).write_text('changed artifact')
            with self.assertRaisesRegex(ValueError, 'artifact changed'):
                ci.retain_cleaned_positive(directory, control)

    def test_independent_workflow_job_uses_existing_runner_identity_bounds_and_valid_shell(self):
        workflows = Path(__file__).parents[1] / '.github/workflows'
        workflow = (workflows / 'contract-checks.yml').read_text()
        before, separator, job = workflow.partition('\n  tool-freshness-regression:\n')
        self.assertTrue(separator)
        self.assertNotIn('--proof-selection', before)
        for text in ('runs-on: ubuntu-24.04', 'timeout-minutes: 120', 'persist-credentials: false',
                     '--proof-selection tool-freshness', '5700s python3 scripts/run_proof_ci.py',
                     '1200s docker pull', '--kill-after=180s', '120s python3 scripts/run_proof_ci.py',
                     '--recover --control-directory build/ci/tool-freshness-control',
                     'name: contract-tool-freshness-', 'build/ci/tool-freshness/retained',
                     'build/ci/tool-freshness-preflight.json', '837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e',
                     run_proof_ci.IMAGE_ID):
            self.assertIn(text, job)
        for text in ('self-hosted', 'secrets.', '--privileged', 'docker.sock'):
            self.assertNotIn(text, job)
        blocks, current = [], None
        shell_workflows = workflow + '\n' + (workflows / 'proof-shard.yml').read_text()
        for line in shell_workflows.splitlines():
            if line == '        run: |':
                if current is not None:
                    blocks.append('\n'.join(current))
                current = []
            elif current is not None and line.startswith('          '):
                current.append(line[10:])
            elif current is not None:
                blocks.append('\n'.join(current))
                current = None
        if current is not None:
            blocks.append('\n'.join(current))
        self.assertEqual(len(blocks), 11)
        for block in blocks:
            subprocess.run(['bash', '-n'], input=block, text=True, check=True, timeout=5)


if __name__ == '__main__':
    unittest.main()
