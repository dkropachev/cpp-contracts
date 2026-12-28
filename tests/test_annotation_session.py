"""Actual typed-data reuse and drift refusal; run only in the pinned image."""

import copy
import contextvars
import gzip
import json
import os
from pathlib import Path
import shutil
import tempfile
import threading
import unittest
import weakref
from unittest.mock import patch

from cpp_contracts import annotation_session as adapter
from cpp_contracts.contracts import scaffold, lint
from cpp_contracts.contracts import source as source_module
from cpp_contracts.coverage import bootstrap, check
import test_durable_inventory as fixtures
from isolated_case import is_child, run_case


class AnnotationSessionTests(unittest.TestCase):
    # Reuse the actual two-TU fixture builder, not its tests or fake reports.
    git = fixtures.DurableInventoryTests.git
    extract = fixtures.DurableInventoryTests.extract
    read_report = fixtures.DurableInventoryTests.read_report

    @classmethod
    def setUpClass(cls):
        cls._initial = None

    def initial_inventory(self):
        # Keep the actual extraction for artifact runs, including failures.
        if os.environ.get('CPP_CONTRACTS_ANNOTATION_SESSION_ARTIFACTS'):
            self.fresh_sources()
            self.extract(durable=True)
            return

        # The manifest binds absolute paths. Restore fresh files at the original
        # paths, then let each session open its own journal and run all guards.
        cls = type(self)
        if cls._initial is None:
            fixture = fixtures.DurableInventoryTests()
            cls.addClassCleanup(fixture.doCleanups)
            fixture.setUp()
            fixture.extract(durable=True)
            cls._template = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
            fixture.root.rename(cls._template / fixture.root.name)
            fixture.output.rename(cls._template / fixture.output.name)
            cls._initial = fixture
        self.base, self.root = self._initial.base, self._initial.root
        self.output, self.commands_path = self._initial.output, self._initial.commands_path
        self.sync = copy.deepcopy(self._initial.sync)
        self.addCleanup(self.clear_workspace, self.base)
        shutil.copytree(self._template, self.base, dirs_exist_ok=True)

    @staticmethod
    def clear_workspace(base):
        for item in base.iterdir():
            if item.is_dir() and not item.is_symlink():
                shutil.rmtree(item)
            else:
                item.unlink()

    def fresh_sources(self):
        fixtures.DurableInventoryTests.setUp(self)
        destination = os.environ.get('CPP_CONTRACTS_ANNOTATION_SESSION_ARTIFACTS')
        if destination:
            def retain():
                output = Path(destination) / self._testMethodName
                output.parent.mkdir(parents=True, exist_ok=True)
                shutil.copytree(self.base, output, symlinks=True)
            # LIFO: preserve actual inputs/receipts before temporary cleanup.
            self.addCleanup(retain)

    def session(self):
        return adapter.AnnotationSession(self.output, self.base / 'session')

    def test_full_outputs_equal_with_one_type_recovery_and_fresh_guards(self):
        self.initial_inventory()
        report = self.read_report()
        scaffold(report)
        expected_baseline, expected_created = bootstrap(report, self.sync)
        expected_lint = lint(report)
        expected_check = check(report, expected_baseline)
        original = (adapter.sidecars.source_types, source_module.Clang, adapter.native_roles._capture_query)
        with patch.object(source_module, 'canonical_identity', wraps=source_module.canonical_identity) as canonical:
            with self.session() as session:
                actual_baseline, created = session.bootstrap(self.sync)
                first_count = canonical.call_count
                self.assertGreater(first_count, 0)
                self.assertEqual(actual_baseline, expected_baseline)
                self.assertEqual(created, expected_created)
                self.assertEqual(session.lint(), expected_lint)
                self.assertEqual(session.check(actual_baseline), expected_check)
                self.assertEqual(canonical.call_count, first_count)
                self.assertEqual(len(session._contexts), 2)
        self.assertEqual((adapter.sidecars.source_types, source_module.Clang, adapter.native_roles._capture_query), original)
        receipt = adapter.validate_session_receipt(self.base / 'session')
        self.assertEqual([r['operation'] for r in receipt['operations']], ['bootstrap', 'lint', 'check'])
        self.assertGreater(len(receipt['captures']), 2)
        self.assertTrue(receipt['metadata_fingerprint'])

    def test_durable_commands_are_reloaded_and_checked_in_order(self):
        self.initial_inventory()
        records = self.read_report()['profiles'][0]['translation_units']
        references = []

        class TrackedRecord(dict):
            pass

        decode = fixtures.durable._decode_record

        def track(payload, expected):
            value = decode(payload, expected)
            if isinstance(value, dict) and value.get('status') == 'parsed' and 'native_roles' in value:
                value = TrackedRecord(value)
                references.append(weakref.ref(value))
            return value

        with patch.object(fixtures.durable, '_decode_record', track), self.session() as session:
            self.assertGreaterEqual(len(references), 2)
            self.assertTrue(all(ref() is None for ref in references))
            self.assertEqual(session._locators, tuple(
                (0, i, adapter.stream_digest(record)) for i, record in enumerate(records)))
            for i, record in enumerate(records):
                command = session._command(i)
                self.assertEqual(command, record)
                command['arguments'].append('-DCHANGED')
                self.assertEqual(session._command(i), record)
                del command
            self.assertTrue(all(ref() is None for ref in references))
            with self.assertRaisesRegex(adapter.AnnotationSessionError, 'order/context'):
                session._next_recovery(self.root / records[1]['file'], records[1]['arguments'])
            with self.assertRaisesRegex(adapter.AnnotationSessionError, 'order/context'):
                session._next_recovery(self.root / records[0]['file'], records[0]['arguments'] + ['-DCHANGED'])
            with patch.object(session, '_locators', session._locators[::-1]):
                with self.assertRaisesRegex(adapter.AnnotationSessionError, 'implementation changed'):
                    session._check()
            with patch.object(session, '_tu_arrays', (records,)):
                with self.assertRaisesRegex(adapter.AnnotationSessionError, 'journal was replaced'):
                    session._check()
            for replacement in (records[1], {**records[0], 'status': 'excluded'},
                                {**records[0], 'native_roles': None}):
                with patch.object(fixtures._DiskList, '__getitem__', return_value=replacement):
                    with self.assertRaisesRegex(adapter.AnnotationSessionError, 'original TU record changed'):
                        session._command(0)

    def test_bootstrap_and_check_keep_all_four_guard_rounds(self):
        self.initial_inventory()
        report = self.read_report()
        metadata = source_module.source_types(report)
        with self.session() as session:
            baseline, _ = session.bootstrap(self.sync)
            self.assertEqual(session._metadata, metadata)
            session.check(baseline)
        receipt = adapter.validate_session_receipt(self.base / 'session')
        self.assertEqual(receipt['metadata_recoveries'], 1)
        captures = [json.loads(gzip.decompress((session.output / item['files']['receipt.json.gz']).read_bytes()))
                    for item in receipt['captures']]
        self.assertEqual([item['transport']['id'] for item in captures],
                         ['associated-roles-v1'] * 2 + [adapter.GUARD_TRANSPORT] * 8)
        self.assertEqual([adapter.stream_digest(adapter._context(item)) for item in captures],
                         session._contexts * 5)

    def test_annotation_edits_are_fresh_and_never_contaminate_cached_types(self):
        self.initial_inventory()
        with self.session() as session:
            baseline, _ = session.bootstrap(self.sync)
            sealed = copy.deepcopy(session._metadata)
            path = self.root / 'api.cc.contracts.hpp'
            original = path.read_text()
            header = self.root / 'api.hh.contracts.hpp'
            header_original = header.read_text()
            identifier = next(e['id'] for e in session._report['profiles'][0]['functions']
                              if e['qualified_name'] == 'Counter::get')
            lines = header_original.splitlines()
            for index, line in enumerate(lines):
                if line.startswith('//@ bind ') and json.loads(line.removeprefix('//@ bind '))['id'] == identifier:
                    lines.insert(index + 2, '//@ pure')
                    break
            header.write_text('\n'.join(lines) + '\n')
            path.write_text(original.replace('//@ status pending', '//@ status pending\n//@ model stable(value) -> bool = true'))
            changed = session.check(baseline)
            self.assertEqual(changed['status'], 'failed')
            self.assertIn('completion-required', {d['code'] for d in changed['diagnostics']})
            self.assertEqual(session._metadata, sealed)
            path.write_text(original)
            header.write_text(header_original)
            unchanged = session.check(baseline)
            self.assertEqual(unchanged['status'], 'passed', unchanged)
            self.assertEqual(unchanged['proof_status'], 'unproved')
            self.assertEqual(session._metadata, sealed)

    def test_missing_entry_still_fails(self):
        self.initial_inventory()
        with self.session() as session:
            baseline, _ = session.bootstrap(self.sync)
            (self.root / 'api.cc.contracts.hpp').unlink()
            result = session.check(baseline)
            self.assertEqual(result['status'], 'failed')
            self.assertIn('missing', {d['code'] for d in result['diagnostics']})

    def test_new_include_availability_refuses_unchanged_original_source_bytes(self):
        self.fresh_sources()
        with (self.root / 'api.cc').open('a') as f:
            f.write('\n#if __has_include("available.hh")\ninline int newly_visible() { return 4; }\n#endif\n')
        self.extract(durable=True)
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'context differs'):
            with self.session() as session:
                session.scaffold()
                (self.root / 'available.hh').write_text('// positive availability, not included\n')
                session.lint()

    def test_source_mutate_restore_is_refused_and_dispatchers_restored(self):
        self.initial_inventory()
        original = adapter.sidecars.source_types
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'mutate/restore'):
            with self.session() as session:
                session.scaffold()
                path = self.root / 'api.hh'
                content = path.read_bytes()
                path.write_bytes(content + b'\n')
                path.write_bytes(content)
                session.lint()
        self.assertIs(adapter.sidecars.source_types, original)

    def test_report_and_adapter_identity_drift_are_refused(self):
        self.initial_inventory()
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'context or implementation'):
            with self.session() as session:
                session.scaffold()
                session._report['profiles'][0]['functions'][0]['qualified_name'] = 'different'
                session.lint()

    def test_cached_metadata_seal_mutation_is_refused(self):
        self.initial_inventory()
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'metadata changed'):
            with self.session() as session:
                session.scaffold()
                session._metadata['unexpected'] = True
                session.lint()

    def test_actual_command_flag_file_drift_is_refused(self):
        self.initial_inventory()
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'input changed'):
            with self.session() as session:
                session.scaffold()
                commands = json.loads(self.commands_path.read_text())
                commands[0]['arguments'].append('-DNEW_PROFILE_INPUT=1')
                self.commands_path.write_text(json.dumps(commands))
                session.lint()

    def test_same_byte_driver_only_alias_retarget_is_refused(self):
        self.fresh_sources()
        first, second = self.root / 'first.hh', self.root / 'other.hh'
        first.write_text('// availability only\n')
        second.write_bytes(first.read_bytes())
        probe = self.root / 'available.hh'
        probe.symlink_to(first)
        with (self.root / 'api.cc').open('a') as f:
            f.write('\n#if __has_include("available.hh")\ninline int alias_presence(){return 1;}\n#endif\n')
        self.extract(durable=True)
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'context differs'):
            with self.session() as session:
                session.scaffold()
                probe.unlink()
                probe.symlink_to(second)
                session.lint()

    def test_tool_drift_is_refused_before_guard_execution(self):
        self.initial_inventory()
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'tools changed'):
            with self.session() as session:
                session.scaffold()
                with patch.object(adapter, 'driver_identity', return_value={'path': '/wrong', 'sha256': 'wrong'}):
                    session.lint()

    def test_other_thread_uses_original_source_types_and_not_session_cache(self):
        if not is_child(self.id()):
            run_case(self.id(), timeout=180)
            return
        self.fresh_sources()
        self.extract(durable=True)
        report = self.read_report()
        with self.session() as session:
            session.scaffold()
            results, errors = [], []
            def ordinary():
                try:
                    results.append(adapter.sidecars.source_types(report))
                except BaseException as error:
                    errors.append(error)
            count = len(session._captures)
            token = adapter._ACTIVE.set(session)
            try:
                inherited = contextvars.copy_context()
                worker = threading.Thread(target=lambda: inherited.run(ordinary))
                worker.start()
                worker.join(180)
            finally:
                adapter._ACTIVE.reset(token)
            self.assertFalse(worker.is_alive())
            self.assertFalse(errors, errors)
            self.assertEqual(results, [session._metadata])
            self.assertEqual(len(session._captures), count)

    def test_driver_only_embed_probe_bytes_remain_bound(self):
        self.fresh_sources()
        (self.root / 'payload.bin').write_bytes(b'\x01')
        with (self.root / 'api.cc').open('a') as f:
            f.write('\n#if __has_embed("payload.bin") == __STDC_EMBED_EMPTY__\n'
                    'inline int bytes_state() { return 2; }\n#else\n'
                    'inline int bytes_state() { return 1; }\n#endif\n')
        self.extract(durable=True)
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'input changed'):
            with self.session() as session:
                session.scaffold()
                (self.root / 'payload.bin').write_bytes(b'')
                session.lint()

    def test_no_function_owner_tus_keep_mandatory_native_roles_and_fresh_guards(self):
        self.fresh_sources()
        (self.root / 'api.cc').write_text('struct Plain { int value; }; extern Plain first;\n')
        (self.root / 'second.cc').write_text('struct Other { long value; }; extern Other second;\n')
        (self.root / 'binding.cc').write_text('int binding(int x) { return x; }\n')
        self.commands.append({'directory': str(self.root), 'file': 'binding.cc',
                              'arguments': ['clang++', '-I.', '-c', 'binding.cc']})
        self.commands_path.write_text(json.dumps(self.commands))
        self.extract(durable=True)
        profile = self.read_report()['profiles'][0]
        self.assertEqual(profile['status'], 'inventoried')
        self.assertEqual(len(profile['functions']), 1)
        self.assertEqual(profile['functions'][0]['owner']['file'], 'binding.cc')
        self.assertEqual(len(profile['translation_units']), 3)
        self.assertTrue(all(c['native_roles']['kind'] == 'native-associated-roles'
                            for c in profile['translation_units']))
        with self.session() as session:
            session.scaffold()
            def transports():
                return [json.loads(gzip.decompress((session.output / r['files']['receipt.json.gz']).read_bytes()))
                        ['transport']['id'] for r in session._captures]
            self.assertEqual(len(session._contexts), 3)
            self.assertEqual(transports(), ['associated-roles-v1'] * 3 + [adapter.GUARD_TRANSPORT] * 3)
            self.assertEqual(session.lint()['status'], 'passed')
            self.assertEqual(transports(), ['associated-roles-v1'] * 3 + [adapter.GUARD_TRANSPORT] * 9)
        # This is an in-memory malformed-command refusal, not a purported
        # producer artifact with deleted/resealed native evidence.
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'requires native-associated-roles'):
            with adapter.AnnotationSession(self.output, self.base / 'malformed-session') as session:
                original = session._command
                def malformed(index):
                    command = original(index)
                    if index == 2:
                        command['native_roles'] = {'kind': 'not-associated-role-evidence'}
                    return command
                try:
                    with patch.object(session, '_command', malformed):
                        session.scaffold()
                finally:
                    self.assertIsNone(session._metadata)
                    self.assertEqual(session._captures, [])

    def test_build_working_directory_keeps_root_relative_receipt_paths(self):
        self.fresh_sources()
        build = self.root / 'build'
        build.mkdir()
        commands = [{'directory': str(build), 'file': '../' + name,
                     'arguments': ['clang++', '-I..', '-c', '../' + name]}
                    for name in ('api.cc', 'second.cc')]
        self.commands_path.write_text(json.dumps(commands))
        self.extract(durable=True)
        with self.session() as session:
            session.scaffold()
            self.assertEqual(session.lint()['status'], 'passed')

    def test_warning_and_macro_note_context_is_preserved_by_reuse_guard(self):
        self.fresh_sources()
        with (self.root / 'api.hh').open('a') as f:
            f.write('\n#define LEGACY_API [[deprecated("legacy")]]\n'
                    'LEGACY_API inline int legacy() { return 1; }\n')
        with (self.root / 'api.cc').open('a') as f:
            f.write('\nint deprecated_call() { return legacy(); }\n')
        self.extract(durable=True)
        with self.session() as session:
            session.scaffold()
            self.assertEqual(session.lint()['status'], 'passed')
            self.assertTrue(any(json.loads(gzip.decompress((session.output / c['files']['receipt.json.gz']).read_bytes()))
                                ['compilation_diagnostics'] for c in session._captures))

    def test_raw_receipt_corruption_is_refused(self):
        self.initial_inventory()
        with self.session() as session:
            session.scaffold()
        adapter.validate_session_receipt(self.base / 'session')
        path = self.base / 'session' / '000001.raw.gz'
        path.write_bytes(gzip.compress(b'0 matches.\nchanged'))
        with self.assertRaises(ValueError):
            adapter.validate_session_receipt(self.base / 'session')


class MultiProfileAnnotationSessionTests(unittest.TestCase):
    """Multi-profile AnnotationSession over per-profile durable inventories."""

    def setUp(self):
        import subprocess
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.root = self.base / 'source'
        self.root.mkdir()
        (self.root / 'gate.hh').write_text("""#pragma once
namespace seastar {
struct Gate {
    int count = 0;
#ifdef SEASTAR_GATE_HOLDER_DEBUG
    void debug_hold() noexcept { count += 1; }
#else
    void debug_hold() noexcept { }
#endif
};
}
""")
        (self.root / 'future.hh').write_text("""#pragma once
namespace seastar {
#ifdef SEASTAR_DEBUG_PROMISE
int report_failed(int code) noexcept;
#else
inline int report_failed(int code) noexcept { return code; }
#endif
}
""")
        (self.root / 'future.cc').write_text("""#include "future.hh"
#include "gate.hh"
namespace seastar {
#ifdef SEASTAR_DEBUG_PROMISE
int report_failed(int code) noexcept { return code + 1; }
#endif
int run_entry(Gate& g, int code) noexcept {
    g.debug_hold();
    return report_failed(code);
}
}
""")
        self.dev_db = self.root / 'dev_commands.json'
        self.debug_db = self.root / 'debug_commands.json'
        self.dev_db.write_text(json.dumps([
            {'directory': str(self.root), 'file': 'future.cc',
             'arguments': ['clang++', '-I.', '-c', 'future.cc']}
        ]))
        self.debug_db.write_text(json.dumps([
            {'directory': str(self.root), 'file': 'future.cc',
             'arguments': ['clang++', '-I.', '-DSEASTAR_GATE_HOLDER_DEBUG',
                           '-DSEASTAR_DEBUG_PROMISE', '-c', 'future.cc']}
        ]))
        git = lambda *args: subprocess.check_output(
            ['git', '-c', 'commit.gpgsign=false', '-c', 'user.name=Fixture',
             '-c', 'user.email=fixture@example.invalid', '-C', str(self.root), *args],
            text=True, stderr=subprocess.STDOUT, timeout=30,
        )
        git('init', '-q')
        git('add', '.')
        git('commit', '-qm', 'Multi-profile session fixture')
        revision = git('rev-parse', 'HEAD').strip()
        self.sync = {
            'baseline': {'repository': 'fixture/seastar', 'sha': revision},
            'upstream': {'sha': revision},
            'synchronization': {'method': 'fast-forward'},
        }
        self.dev_dir = self.base / 'durable-dev'
        self.debug_dir = self.base / 'durable-debug'
        fixtures.inventory_durable(
            self.dev_dir, self.root, self.dev_db,
            fixtures.ENVIRONMENT / 'profiles.json', fixtures.ENVIRONMENT / 'toolchain.lock.json',
            selected_profiles=['c++23-dev'],
        )
        fixtures.inventory_durable(
            self.debug_dir, self.root, self.debug_db,
            fixtures.ENVIRONMENT / 'profiles.json', fixtures.ENVIRONMENT / 'toolchain.lock.json',
            selected_profiles=['c++23-debug'],
        )
        self.stores = {'c++23-dev': self.dev_dir, 'c++23-debug': self.debug_dir}

    def test_multi_profile_session_agrees_identically_with_json_combine_and_recovers_once(self):
        from cpp_contracts.coverage import combine
        with gzip.open(self.dev_dir / 'inventory.json.gz', 'rt') as s:
            dev_json = json.load(s)
        with gzip.open(self.debug_dir / 'inventory.json.gz', 'rt') as s:
            debug_json = json.load(s)
        combined_json = combine({'c++23-dev': dev_json, 'c++23-debug': debug_json})

        session_dir = self.base / 'multi-session'
        with patch.object(source_module, 'canonical_identity', wraps=source_module.canonical_identity) as canonical:
            with adapter.AnnotationSession(self.stores, session_dir) as session:
                actual_baseline, created = session.bootstrap(self.sync)
                first_count = canonical.call_count
                self.assertGreater(first_count, 0)
                actual_lint = session.lint()
                actual_check = session.check(actual_baseline)
                self.assertEqual(canonical.call_count, first_count)
                self.assertEqual(len(session._contexts), 2)

        self.assertCountEqual(created, [
            'future.cc.contracts.hpp',
            'future.hh.contracts.hpp',
            'gate.hh.contracts.hpp',
        ])
        expected_baseline, expected_created = bootstrap(combined_json, self.sync)
        self.assertEqual(expected_created, [])
        self.assertEqual(actual_baseline, expected_baseline)
        self.assertEqual(actual_lint, lint(combined_json))
        self.assertEqual(actual_check, check(combined_json, expected_baseline))
        self.assertEqual(actual_check['status'], 'passed')
        self.assertEqual(actual_check['examined_profiles'], ['c++23-dev', 'c++23-debug'])
        self.assertEqual(actual_check['unexamined_profiles'],
                         ['c++23-release', 'c++26-dev', 'c++26-debug', 'c++26-release'])
        self.assertEqual(actual_check['proof_status'], 'unproved')

        receipt = adapter.validate_session_receipt(session_dir)
        self.assertEqual([r['operation'] for r in receipt['operations']], ['bootstrap', 'lint', 'check'])
        self.assertEqual(receipt['metadata_recoveries'], 1)
        self.assertIsInstance(receipt['artifact'], dict)
        self.assertEqual(set(receipt['artifact']), {'c++23-dev', 'c++23-debug'})

        # Corrupting receipt artifact identity fails receipt validation.
        tx_path = session_dir / 'transaction.json'
        tx = json.loads(tx_path.read_text())
        tx['artifact'] = {}
        tx['fingerprint'] = adapter.stream_digest({k: v for k, v in tx.items() if k != 'fingerprint'})
        tx_path.write_text(json.dumps(tx))
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'artifact identity'):
            adapter.validate_session_receipt(session_dir)

    def test_multi_profile_session_negative_controls_fail_closed(self):
        # 1. Mutating ONLY the second profile's compile_commands.json fails closed.
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'input changed'):
            with adapter.AnnotationSession(self.stores, self.base / 'neg-db-drift') as session:
                session.scaffold()
                commands = json.loads(self.debug_db.read_text())
                commands[0]['arguments'].append('-DEXTRA_DEBUG_FLAG=1')
                self.debug_db.write_text(json.dumps(commands))
                session.lint()

        # 2. Failed (unsupported) profile in one durable store fails immediately on session enter.
        bad_cc = self.root / 'bad.cc'
        bad_cc.write_text('not_valid_cpp;\n')
        bad_db = self.root / 'bad_commands.json'
        bad_db.write_text(json.dumps([
            {'directory': str(self.root), 'file': 'bad.cc', 'arguments': ['clang++', '-c', 'bad.cc']}
        ]))
        bad_dir = self.base / 'durable-bad'
        fixtures.inventory_durable(
            bad_dir, self.root, bad_db,
            fixtures.ENVIRONMENT / 'profiles.json', fixtures.ENVIRONMENT / 'toolchain.lock.json',
            selected_profiles=['c++23-release'],
        )
        with self.assertRaisesRegex(adapter.AnnotationSessionError, 'failed source inventory'):
            with adapter.AnnotationSession({'c++23-dev': self.dev_dir, 'c++23-release': bad_dir},
                                           self.base / 'neg-failed-profile'):
                pass


if __name__ == '__main__':
    unittest.main()
