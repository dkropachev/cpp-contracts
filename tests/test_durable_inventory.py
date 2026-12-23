"""Actual multi-TU equivalence, annotation replay and durable refusal checks."""

from contextlib import contextmanager
import copy
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import tempfile
import tracemalloc
import unittest
from unittest.mock import patch
from isolated_case import is_child, run_case

from cpp_contracts import cli
from cpp_contracts.inventory import durable, inventory
from cpp_contracts.contracts import sidecars
from cpp_contracts.inventory.durable import (DurableError, DurableInventory, _Database, _DiskEntries, _DiskList,
    _Storage, _Array, _buffered_chunks, canonical_chunks, inventory_durable, open_inventory, stream_digest)
from cpp_contracts.inventory.extract import Clang, _Entries, _finish, _merge, digest
from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.contracts.durable import lint_durable, scaffold_durable
from cpp_contracts.coverage import bootstrap, check
from cpp_contracts.coverage.durable import bootstrap_durable, check_durable

ENVIRONMENT = Path(os.environ.get('CPP_CONTRACTS_ENVIRONMENT', Path(__file__).parents[1] / 'environment'))


class DurableStorageTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.database = _Database(self.root / 'records.sqlite')
        self.addCleanup(self.database.close)

    def test_exact_canonical_hash_and_ordered_complete_arrays(self):
        array = _DiskList(self.database, 'commands')
        values = [{'z': 'nonascii é\n', 'n': 1.5, 'b': [True, None]}, {'a': 'two'}]
        for value in values:
            array.append(value)
        item = {'translation_units': array, 'a': ['first']}
        expected = {'translation_units': values, 'a': ['first']}
        self.assertEqual(b''.join(canonical_chunks(item)), json.dumps(expected, sort_keys=True, separators=(',', ':')).encode())
        self.assertEqual(stream_digest(item), digest(expected))
        self.database.connection.execute("UPDATE records SET key='000000009' WHERE key='000000001'")
        self.database.connection.commit()
        with self.assertRaisesRegex(DurableError, 'order'):
            list(array)

    def test_finalize_reuses_rows_across_key_pages_and_profiles(self):
        storage = _Storage(self.database)
        entries, _ = storage.profile('dev', {})
        other, _ = storage.profile('debug', {})
        other['x'] = {'id': 'x'}
        expected = [{'id': f'clang:{i:04d}', 'line': i} for i in range(257)]
        for entry in reversed(expected):
            entries[entry['id']] = entry
        storage.checkpoint()
        functions = storage.functions('dev', entries)
        self.assertEqual(len(entries), 0)
        self.assertEqual(list(functions), expected)
        self.assertEqual(other['x'], {'id': 'x'})
        functions[128] = {**functions[128], 'profile_visibility': {'dev': 'visible'}}
        storage.flush()
        self.assertEqual(functions[128]['profile_visibility'], {'dev': 'visible'})
        self.assertEqual(functions[129], expected[129])

    def test_finalize_preserves_record_corruption_checks(self):
        storage = _Storage(self.database)
        entries, _ = storage.profile('dev', {})
        entries['x'] = {'id': 'x'}
        self.database.connection.execute("UPDATE records SET payload='{}'")
        with self.assertRaisesRegex(DurableError, 'corrupt'):
            list(storage.functions('dev', entries))

    def test_full_record_corruption_and_missing_journal_refused(self):
        array = _DiskList(self.database, 'commands')
        array.append({'all': {'receipt': [1, 2]}})
        array.flush()
        self.database.connection.execute("UPDATE records SET payload='{}'")
        self.database.connection.commit()
        with self.assertRaisesRegex(DurableError, 'corrupt'):
            list(array)
        self.database.connection.execute('DELETE FROM records')
        self.database.connection.commit()
        with self.assertRaisesRegex(DurableError, 'length'):
            list(array)

    def test_stream_hash_does_not_accumulate_the_logical_json_string(self):
        if not is_child(self.id()):
            run_case(self.id(), timeout=30)
            return
        # 64 MiB of string contents plus 193 bytes of JSON framing. This tests
        # serialization storage, not fabricated compiler inventory evidence.
        value = 'x' * (1024 * 1024)
        expected = hashlib.sha256()
        expected.update(b'[')
        for index in range(64):
            if index:
                expected.update(b',')
            expected.update(json.dumps(value).encode())
        expected.update(b']')
        tracemalloc.start()
        try:
            actual = stream_digest(_Array(value for _ in range(64)))
            _, peak = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        self.assertEqual(actual, expected.hexdigest())
        self.assertLess(peak, 8 * 1024 * 1024)

    def test_stream_hash_bounds_memory_for_many_short_tokens(self):
        if not is_child(self.id()):
            run_case(self.id(), timeout=30)
            return
        values = [None, True, False, 'é', ''] * 10000
        expected = digest(values)
        tracemalloc.start()
        try:
            actual = stream_digest(values)
            _, peak = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        self.assertEqual(actual, expected)
        self.assertLess(peak, 1024 * 1024)

    def test_finish_reuses_only_matching_command_sequences(self):
        header = {'path': 'api.hh', 'sha256': 'a'}
        extra = {'path': 'extra.hh', 'sha256': 'b'}
        rows = {'a': [header], 'b': [header, extra, extra], 'c': [header, extra, extra]}
        storage = _Storage(self.database)
        disk, dependencies = storage.profile('dev', {})
        dependencies.update(rows)
        for entries, deps, stream in ((_Entries(), rows, None), (disk, dependencies, storage.array_digest)):
            with self.subTest(durable=stream is not None):
                for key, contexts, file in (('x', ['b', 'a'], header), ('y', ['a', 'c'], header),
                                            ('z', ['a', 'b'], extra)):
                    declaration = {'location': {'file': file['path'], 'offset': 1}, 'is_definition': True}
                    entries[key] = {'id': key, 'translation_units': contexts, 'declarations': [declaration]}
                with patch.object(self.database, 'get', wraps=self.database.get) as get:
                    _finish(entries, deps, None, stream_digest=stream)
                if stream:
                    # One snapshot pass, then one read per context on each of two misses.
                    reads = [json.loads(key) for (collection, key), _ in get.call_args_list
                             if collection == dependencies.collection]
                    self.assertCountEqual(reads, ['a', 'b', 'c', 'a', 'b', 'a', 'c'])
                for key, contexts in (('x', ['a', 'b']), ('y', ['a', 'c']), ('z', ['a', 'b'])):
                    entry = entries[key]
                    self.assertEqual(entry['translation_units'], contexts)
                    self.assertEqual(entry['dependencies'], ['api.hh', 'extra.hh'])
                    self.assertEqual(entry['dependency_fingerprint'], digest([
                        {'translation_unit': context, 'files': rows[context]} for context in contexts]))
                self.assertEqual(entries['x']['source_fingerprint'], digest([header]))
                self.assertEqual(entries['z']['source_fingerprint'], digest([extra]))
                self.assertIsNot(entries['x']['dependencies'], entries['z']['dependencies'])

    def test_finish_rechecks_all_snapshot_hashes_across_profiles(self):
        entry = {'id': 'x', 'translation_units': ['a'], 'declarations': [
            {'location': {'file': 'api.hh', 'offset': 1}, 'is_definition': True}]}
        rows = {'a': [{'path': 'api.hh', 'sha256': 'old'}]}
        _finish({'x': entry}, rows, None)
        previous = entry['dependency_fingerprint']
        rows['a'][0]['sha256'] = 'new'
        _finish({'x': entry}, rows, None)
        self.assertNotEqual(entry['dependency_fingerprint'], previous)
        rows['unused'] = [{'path': 'api.hh', 'sha256': 'old'}]
        with self.assertRaisesRegex(ValueError, 'source changed between translation units'):
            _finish({'x': entry}, rows, None)

    def test_existing_merge_conflict_and_defaulted_collision_rules(self):
        disk = _DiskEntries(self.database, 'entries')
        base = {'id': 'clang:a', 'usr': 'u', 'classification': 'defaulted', 'kind': 'CXXConstructor',
                'declarations': [{'location': {'file': 'api.hh', 'offset': 1}}],
                'qualified_name': 'Counter', 'canonical_signature': 'void ()', 'qualifiers': {},
                'implicit_defaulted_exception': False, 'type_observations': [], 'macro_provenance': [],
                'references': [], 'translation_units': ['one'], 'parameters': [], 'template_parameters': [],
                'signature': 'void ()', 'result_type': ''}
        for entries in (_Entries(), disk):
            _merge(entries, copy.deepcopy(base))
            changed = {**copy.deepcopy(base), 'id': 'clang:b'}
            with self.assertRaisesRegex(ValueError, 'conflicting defaulted'):
                _merge(entries, changed)
            changed = {**copy.deepcopy(base), 'qualifiers': {'const': True}}
            with self.assertRaisesRegex(ValueError, 'conflicting canonical'):
                _merge(entries, changed)
        self.assertEqual(list(disk.values()), [base])


class DurableInventoryTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.root = self.base / 'source'
        shutil.copytree(Path(__file__).parent / 'fixtures/coverage', self.root)
        with (self.root / 'api.hh').open('a') as stream:
            stream.write('\ntemplate<class T> requires (sizeof(T)>1) int pick(T x) { return 1; }\n'
                         'template<class T> requires (sizeof(T)>2) int pick(T x) { return 2; }\n')
        (self.root / 'second.cc').write_text('#include "api.hh"\nint second(int x) { return increment(x); }\n')
        self.commands = [{'directory': str(self.root), 'file': name,
                          'arguments': ['clang++', '-I.', '-c', name]} for name in ('api.cc', 'second.cc')]
        self.commands_path = self.root / 'compile_commands.json'
        self.commands_path.write_text(json.dumps(self.commands))
        self.git('init', '-q'); self.git('add', '.')
        self.git('-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid', 'commit', '-qm', 'Fixture')
        revision = self.git('rev-parse', 'HEAD').strip()
        self.sync = {'baseline': {'repository': 'fixture/library', 'sha': revision},
                     'upstream': {'sha': revision}, 'synchronization': {'method': 'fast-forward'}}
        self.output = self.base / 'durable'

    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.root), *args], text=True)

    def extract(self, *, durable=False, **options):
        arguments = (self.root, self.commands_path, ENVIRONMENT / 'profiles.json', ENVIRONMENT / 'toolchain.lock.json')
        if durable:
            return inventory_durable(self.output, *arguments, selected_profiles=['c++23-dev'], **options)
        return inventory(*arguments, selected_profiles=['c++23-dev'], **options)

    def read_report(self):
        with gzip.open(self.output / 'inventory.json.gz', 'rt') as stream:
            return json.load(stream)

    def test_configured_profile_preserves_build_flags_through_replay(self):
        manifest = json.loads((ENVIRONMENT / 'profiles.json').read_text())
        manifest.update(dialects=['gnu++23'], modes={'dev': ['-O2']}, preserve_compilation_flags=True)
        profiles = self.base / 'configured.json'
        profiles.write_text(json.dumps(manifest))
        flags = ['-I.', '-DKEEP_ME', '--target=' + manifest['target'], '-march=' + manifest['cpu'],
                 '-O2', '-std=gnu++23', '-Wall']
        with (self.root / 'api.hh').open('a') as stream:
            stream.write('\n#if defined(__STRICT_ANSI__) || !defined(KEEP_ME)\n#error wrong profile\n#endif\n')
        for command in self.commands:
            command['arguments'] = [shutil.which('clang++'), *flags, '-o', command['file'] + '.o',
                                    '-c', command['file']]
        self.commands_path.write_text(json.dumps(self.commands))
        inputs = (self.root, self.commands_path, profiles, ENVIRONMENT / 'toolchain.lock.json')
        expected = inventory(*inputs)
        profile = expected['profiles'][0]
        self.assertEqual(profile['status'], 'inventoried', profile['reason'])
        for unit in profile['translation_units']:
            self.assertEqual(unit['arguments'][:-4], flags)
        inventory_durable(self.output, *inputs)
        with open_inventory(self.output) as stored:
            self.assertEqual(stream_digest(stored.report), digest(expected))

    def test_full_multitu_report_and_profile_fingerprint_equivalence(self):
        expected = self.extract()
        with patch('cpp_contracts.inventory.durable._buffered_chunks', wraps=_buffered_chunks) as encode:
            manifest = json.loads(self.extract(durable=True).read_text())
        reports = [value for (value,), _ in encode.call_args_list
                   if isinstance(value, dict) and value.get('kind') == 'source-inventory']
        self.assertEqual(len(reports), 1)
        with gzip.open(self.output / 'inventory.json.gz') as stream:
            self.assertEqual(manifest['logical_report_sha256'], hashlib.file_digest(stream, 'sha256').hexdigest())
        actual = self.read_report()
        self.assertEqual(expected, actual)
        self.assertEqual(actual['profiles'][0]['status'], 'inventoried', actual['profiles'][0].get('reason'))
        self.assertEqual(len(actual['profiles'][0]['translation_units']), 2)
        picks = [f for f in actual['profiles'][0]['functions'] if f['qualified_name'] == 'pick']
        self.assertEqual(len(picks), 2)
        self.assertNotEqual(picks[0]['id'], picks[1]['id'])
        with open_inventory(self.output) as stored:
            self.assertEqual(stream_digest(stored.report), digest(expected))
        with self.assertRaises(FileExistsError):
            self.extract(durable=True)

    def test_all_excluded_multitu_roundtrip(self):
        options = {"include_prefixes": ("unobserved-library",)}
        expected = self.extract(**options)
        self.extract(durable=True, **options)
        self.assertEqual(self.read_report(), expected)
        profile = expected["profiles"][0]
        self.assertEqual(profile["status"], "unexamined")
        self.assertEqual(profile["reason"], "no in-scope translation units")
        self.assertEqual(profile["functions"], [])
        self.assertEqual(profile["translation_units"], [
            {"file": name, "status": "excluded", "reason": "outside-library-prefixes"}
            for name in ("api.cc", "second.cc")])
        with open_inventory(self.output) as stored:
            self.assertEqual(stream_digest(stored.report), digest(expected))

    def test_scaffold_lint_baseline_and_current_checks_match(self):
        self.extract(durable=True)
        report = self.read_report()
        created = scaffold_durable(self.output)
        self.assertTrue(created)
        self.assertEqual(scaffold(report), [])
        self.assertEqual(lint_durable(self.output), lint(report))
        self.assertEqual(lint_durable(self.output)['status'], 'passed')
        baseline, again = bootstrap_durable(self.output, self.sync)
        regular, _ = bootstrap(report, self.sync)
        self.assertEqual(baseline, regular)
        self.assertEqual(again, [])
        self.assertEqual(check_durable(self.output, baseline), check(report, baseline))
        self.assertEqual(check_durable(self.output, baseline)['status'], 'passed')
        path = self.root / 'api.hh.contracts.hpp'
        text = path.read_text(); path.write_text(text.replace('//@ status pending', '//@ status invalid', 1))
        self.assertEqual(lint_durable(self.output)['status'], 'failed')

    def test_rich_typed_models_private_fields_and_pure_calls_match(self):
        for name in ('api.hh', 'api.cc'):
            shutil.copyfile(Path(__file__).parent / 'fixtures/contracts' / name, self.root / name)
        (self.root / 'second.cc').write_text('#include "api.hh"\nint second(int n) { return sample::overloaded(n); }\n')
        self.extract(durable=True)
        report = self.read_report()
        scaffold_durable(self.output)
        from cpp_contracts.contracts.sidecars import stub
        entries = {e['qualified_name']: e for e in report['profiles'][0]['functions']}
        path = self.root / 'api.hh.contracts.hpp'
        text = path.read_text()
        for name in ('sample::Counter::is_closed', 'sample::Counter::get_count'):
            declaration = stub(entries[name])[0]
            text = text.replace('//@ status pending\n' + declaration,
                                '//@ status pending\n//@ pure\n' + declaration)
        declaration = stub(entries['sample::Counter::enter'])[0]
        comments = ('//@ status ready\n//@ model owner(self) -> bool = true\n'
                    '//@ requires owner(self)\n//@ ensures result == !old(self.is_closed())\n'
                    '//@ ensures self.get_count() == old(self.get_count()) + (result ? 1 : 0)\n'
                    '//@ throws false\n//@ modifies self.count\n//@ ghost owns(self)\n')
        text = text.replace('//@ status pending\n' + declaration, comments + declaration)
        path.write_text(text)
        expected = lint(report)
        self.assertEqual(expected['status'], 'passed', expected['diagnostics'])
        self.assertEqual(lint_durable(self.output), expected)
        path.write_text(text.replace('//@ modifies self.count', '//@ modifies self.absent'))
        self.assertEqual(lint_durable(self.output), lint(report))
        self.assertEqual(lint_durable(self.output)['status'], 'failed')

    def test_source_header_and_native_receipt_changes_still_replay(self):
        self.extract(durable=True)
        scaffold_durable(self.output)
        with (self.root / 'api.hh').open('a') as stream:
            stream.write('\nint newly_declared();\n')
        result = lint_durable(self.output)
        self.assertEqual(result['status'], 'failed')
        self.assertIn('stale-inventory', [d['code'] for d in result['diagnostics']])

    def test_actual_cross_tu_conflict_preserves_original_failure(self):
        with (self.root / 'api.hh').open('a') as stream:
            stream.write('\n#define EXCEPTION noexcept(NOTHROW)\nstruct Explicit { Explicit() EXCEPTION = default; };\n')
        self.commands[0]['arguments'].insert(1, '-DNOTHROW=0')
        self.commands[1]['arguments'].insert(1, '-DNOTHROW=1')
        self.commands_path.write_text(json.dumps(self.commands))
        expected = self.extract()
        self.assertEqual(expected['profiles'][0]['status'], 'unsupported')
        self.assertIn('conflicting defaulted declaration type', expected['profiles'][0]['reason'])
        self.extract(durable=True)
        self.assertEqual(self.read_report(), expected)

    def test_actual_native_role_receipt_mismatch_is_not_a_storage_success(self):
        self.extract(durable=True)
        scaffold_durable(self.output)
        from cpp_contracts.contracts.source import capture_roles
        def mismatch(clang, tu, source):
            result = capture_roles(clang, tu, source)
            tu.native_role_receipt['fingerprint'] = 'not-the-observed-receipt'
            return result
        with patch('cpp_contracts.contracts.source.capture_roles', mismatch):
            result = lint_durable(self.output)
        self.assertEqual(result['status'], 'failed')
        self.assertIn('native source-role evidence differs', result['diagnostics'][0]['message'])

    def test_interruption_never_publishes_manifest_or_report(self):
        original = _Storage.profile
        def interrupt(storage, identifier, result):
            original(storage, identifier, result)
            raise KeyboardInterrupt('actual extraction interruption')
        with patch.object(_Storage, 'profile', interrupt), self.assertRaises(KeyboardInterrupt):
            self.extract(durable=True)
        self.assertTrue((self.output / 'incomplete.json').is_file())
        self.assertFalse((self.output / 'manifest.json').exists())
        self.assertFalse((self.output / 'inventory.json.gz').exists())
        with self.assertRaises(FileNotFoundError):
            open_inventory(self.output)

    def test_failed_original_parse_retains_failure_without_partial_functions(self):
        (self.root / 'second.cc').write_text('#include "api.hh"\nnot_valid_cpp;\n')
        expected = self.extract()
        self.extract(durable=True)
        self.assertEqual(self.read_report(), expected)
        with self.assertRaisesRegex(ValueError, 'failed source inventory'):
            lint_durable(self.output)

    def test_artifact_current_implementation_and_concurrent_change_refused(self):
        self.extract(durable=True)
        with patch('cpp_contracts.inventory.durable.implementation_identity', return_value=[]):
            with self.assertRaisesRegex(DurableError, 'stale'):
                open_inventory(self.output)
        path = self.output / 'records.sqlite'
        with open_inventory(self.output) as stored:
            before = path.read_bytes()
            with path.open('ab') as stream:
                stream.write(b'changed')
            with self.assertRaisesRegex(DurableError, 'changed'):
                stored.check_current()
            path.write_bytes(before)
            # A restored content hash still cannot hide a write to the held FD.
            with self.assertRaisesRegex(DurableError, 'changed while reading'):
                stored.close()

    def test_durable_cli_validates_once_and_replays_each_command(self):
        self.extract(durable=True)
        for command in ('scaffold', 'lint', 'check'):
            run = cli.Run(self.root / 'build' / command, self.root, command)
            if command == 'check':
                baseline, _ = bootstrap_durable(self.output, self.sync)
                args = [command, '--durable', '--source-root', str(self.root),
                        '--compilation-database', str(self.commands_path), '--profile', 'c++23-dev',
                        '--profiles', str(ENVIRONMENT / 'profiles.json'),
                        '--toolchain-lock', str(ENVIRONMENT / 'toolchain.lock.json'),
                        '--base-revision', self.sync['baseline']['sha'], '--baseline-path', 'baseline.json']
            else:
                args = [command, '--inventory-directory', str(self.output)]
            options = cli.parser().parse_args([*args, '--output-directory', str(run.directory)])
            with self.subTest(command=command), patch.object(durable, 'DurableInventory', wraps=DurableInventory) as opened, \
                    patch.object(durable, 'stream_digest', wraps=stream_digest) as digests, \
                    patch.object(durable, '_arguments', wraps=durable._arguments) as arguments, \
                    patch.object(sidecars, 'source_types', wraps=sidecars.source_types) as replay:
                if command == 'check':
                    with patch.object(cli, 'trusted_baseline', return_value=(baseline, {'kind': 'ci-baseline'})):
                        self.assertEqual(cli.run_durable_source(options, run), 0)
                else:
                    self.assertEqual(cli.run_durable_contracts(options, run), 0)
                opened.assert_called_once()
                # Extraction also hashes dependency arrays on the owned check path.
                reports = [value for (value,), _ in digests.call_args_list if isinstance(value, dict)]
                self.assertEqual(len(reports), 2)  # full report and one profile fingerprint
                self.assertEqual(arguments.call_count, 2 * len(self.commands))
                replay.assert_called_once()

    def test_durable_scaffold_rejects_changes_between_validation_and_publication(self):
        self.extract(durable=True, exclude_prefixes=['second.cc'])
        path = self.output / 'records.sqlite'
        before = path.read_bytes()

        def restore():
            path.write_bytes(before + b'changed')
            path.write_bytes(before)

        for mutation in ('replace', 'restore', 'consumer', 'publication', 'excluded'):
            run = cli.Run(self.root / 'build' / mutation, self.root, 'scaffold')
            options = cli.parser().parse_args(['scaffold', '--inventory-directory', str(self.output),
                                               '--output-directory', str(run.directory)])
            add = run.add

            def publish(name, value):
                add(name, value)
                if name == 'scaffold.json' and mutation == 'publication':
                    restore()
                if name != 'durable-inventory.json':
                    return
                if mutation == 'replace':
                    path.rename(self.base / 'previous')
                    shutil.copyfile(self.base / 'previous', path)
                elif mutation == 'restore':
                    restore()
                elif mutation == 'excluded':
                    excluded = self.root / 'second.cc'
                    excluded.unlink()
                    excluded.symlink_to(self.root / 'api.cc')

            def consume(report, *, library):
                if mutation == 'consumer':
                    restore()
                return []

            with self.subTest(mutation=mutation), patch.object(run, 'add', publish), \
                    patch('cpp_contracts.contracts.scaffold', side_effect=consume) as consumer:
                reason = 'command order' if mutation == 'excluded' else 'changed while reading'
                with self.assertRaisesRegex(DurableError, reason):
                    cli.run_durable_contracts(options, run)
                self.assertEqual(consumer.called, mutation in ('consumer', 'publication'))
                self.assertEqual('scaffold.json' in run.manifest['artifacts'], mutation == 'publication')

    def test_config_mutate_restore_window_refused_before_completion(self):
        checkpoint = _Storage.checkpoint
        changed = False
        def mutation(storage):
            nonlocal changed
            checkpoint(storage)
            if not changed:
                changed = True
                original = self.commands_path.read_bytes()
                self.commands_path.write_bytes(original + b' ')
                self.commands_path.write_bytes(original)
        with patch.object(_Storage, 'checkpoint', mutation), self.assertRaisesRegex(DurableError, 'changed while reading'):
            self.extract(durable=True)
        self.assertFalse((self.output / 'manifest.json').exists())

    def test_atomic_completion_failure_cannot_publish_success(self):
        replace = os.replace
        def failure(source, destination):
            if Path(destination).name == 'manifest.json':
                raise OSError('injected final publication failure')
            return replace(source, destination)
        with patch('cpp_contracts.inventory.durable.os.replace', failure), self.assertRaisesRegex(OSError, 'publication failure'):
            self.extract(durable=True)
        self.assertFalse((self.output / 'manifest.json').exists())
        with self.assertRaises(FileNotFoundError):
            open_inventory(self.output)

    def test_configuration_symlink_and_unexpected_journal_refused(self):
        alternate = self.base / 'actual-commands.json'
        self.commands_path.rename(alternate)
        self.commands_path.symlink_to(alternate)
        with self.assertRaisesRegex(DurableError, 'symlink'):
            self.extract(durable=True)
        self.commands_path.unlink(); alternate.rename(self.commands_path)
        self.output = self.base / 'clean-durable'
        self.extract(durable=True)
        (self.output / 'records.sqlite-wal').write_bytes(b'unexpected')
        with self.assertRaisesRegex(DurableError, 'unexpected durable journal'):
            open_inventory(self.output)

    def test_symlink_and_full_archive_corruption_refused(self):
        self.extract(durable=True)
        path = self.output / 'inventory.json.gz'
        alternate = self.base / 'archive'
        path.rename(alternate); path.symlink_to(alternate)
        with self.assertRaisesRegex(DurableError, 'symlink'):
            open_inventory(self.output)
        path.unlink(); alternate.rename(path)
        with path.open('ab') as stream:
            stream.write(b'corrupt')
        with self.assertRaisesRegex(DurableError, 'changed'):
            open_inventory(self.output)


class DurableProfileValidationTests(unittest.TestCase):
    def test_excluded_journal_validation_rejects_malformed_observations(self):
        # Validation-only structural inputs, not compiler/source evidence. The
        # actual producer/archive/reader roundtrip is exercised separately.
        with tempfile.TemporaryDirectory() as directory:
            definitions = {"dialects": ["c++23"], "modes": {"dev": []},
                           "target": "x86_64-unknown-linux-gnu", "cpu": "x86-64"}
            lock = {"test": "validation-only"}
            commands = [{"directory": directory, "file": name,
                         "arguments": ["clang++", "-c", name]} for name in ("first.cc", "second.cc")]
            report = {"schema_version": 1, "kind": "source-inventory", "source_root": directory,
                "scope": {"include_prefixes": ["include"], "parse_excluded_translation_units": False},
                "toolchain": {"lock_fingerprint": digest(lock), "resource_directory": "/unused-validation-only"},
                "profile_definitions": definitions,
                "profiles": [{"id": "c++23-dev", "status": "unexamined", "reason": "no in-scope translation units",
                    "functions": [], "translation_units": [{"file": command["file"], "status": "excluded",
                        "reason": "outside-library-prefixes"} for command in commands]}]}
            stored = DurableInventory.__new__(DurableInventory)
            stored.manifest = {"inputs": {"profiles": definitions, "lock": lock, "commands": commands}}
            stored.report = copy.deepcopy(report)
            stored._validate_profiles()
            mutations = {
                "functions": lambda p, r: p["functions"].append({"id": "unexpected"}),
                "parsed": lambda p, r: p["translation_units"][0].update(status="parsed", arguments=[]),
                "reason": lambda p, r: p.update(reason="not selected"),
                "parse-excluded": lambda p, r: r["scope"].update(parse_excluded_translation_units=True),
                "truncated": lambda p, r: p["translation_units"].pop(),
                "reordered": lambda p, r: p["translation_units"].reverse(),
                "exclusion": lambda p, r: p["translation_units"][0].update(reason="configured-exclusion"),
                "in-scope": lambda p, r: r["scope"].update(include_prefixes=["."]),
            }
            for name, mutate in mutations.items():
                with self.subTest(name=name):
                    stored.report = copy.deepcopy(report)
                    mutate(stored.report["profiles"][0], stored.report)
                    with self.assertRaises(DurableError):
                        stored._validate_profiles()


if __name__ == '__main__':
    unittest.main()
