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

    def reader(self):
        self.database.connection.commit()
        reader = _Database(self.database.path, readonly=True)
        self.addCleanup(reader.close)
        return reader

    def test_readonly_arrays_stream_in_order_with_constant_query_count(self):
        values = [{'receipt': [i // 2, 'é']} for i in range(129)]
        for i in reversed(range(len(values))):
            self.database.put('commands', f'{i:09d}', values[i])
        reader = self.reader()
        for name, expected in [('empty', []), ('commands', values)]:
            array = _DiskList(reader, name)
            statements = []
            reader.connection.set_trace_callback(statements.append)
            self.assertEqual(list(array), expected)
            reader.connection.set_trace_callback(None)
            self.assertEqual(len(statements), 2, statements)
            self.assertIn('count(*)', statements[-1].lower())
            self.assertEqual(stream_digest(array), digest(expected))

    def test_readonly_iterators_are_independent_and_can_close_early(self):
        values = [{'receipt': [i]} for i in range(3)]
        for i, value in enumerate(values):
            self.database.put('commands', f'{i:09d}', value)
        reader = self.reader()
        array = _DiskList(reader, 'commands')
        first, second = iter(array), iter(array)
        next(first)['receipt'].clear()
        self.assertEqual(next(second), values[0])
        self.assertEqual(array[0], values[0])
        first.close()
        self.assertEqual(list(second), values[1:])
        self.assertEqual(list(array), values)
        suspended = iter(array)
        next(suspended)
        reader.close()
        suspended.close()

    def test_readonly_arrays_check_position_before_checksum_and_decode(self):
        for name, key in [('gap', '000000002'), ('invalid', 'x'), ('empty', ''), ('null', None),
                          ('corrupt', '000000001')]:
            self.database.put(name, '000000000', {'id': 'first'})
            self.database.connection.execute('INSERT INTO records VALUES(?,?,?,?)', (name, key, '{', 'bad'))
        reader = self.reader()
        for name in ('gap', 'invalid', 'empty', 'null'):
            with self.subTest(name=name), self.assertRaisesRegex(DurableError, 'journal order'):
                list(_DiskList(reader, name))
        array = _DiskList(reader, 'corrupt')
        rows = iter(array)
        self.assertEqual(next(rows), {'id': 'first'})
        with self.assertRaisesRegex(DurableError, 'corrupt durable journal record'):
            next(rows)
        with self.assertRaisesRegex(DurableError, 'corrupt durable journal record'):
            array[1]
        with self.assertRaises(KeyError):
            reader.get('corrupt', '000000002')

    def test_writable_scan_sees_rewrites_to_upcoming_rows(self):
        array = _DiskList(self.database, 'functions')
        array.append('first')
        array.append('pending')
        rows = iter(array)
        self.assertEqual(next(rows), 'first')
        array[1] = 'updated'
        self.assertEqual(list(rows), ['updated'])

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

    def test_small_string_records_encode_together_across_buffer_boundary(self):
        row = {'sha256': 'a' * 64, 'path': 'dir/"é😀\\\n.hh'}
        encoded = json.dumps(row, sort_keys=True, separators=(',', ':')).encode()
        self.assertEqual(list(canonical_chunks(row)), [encoded])
        rows = [row] * (65536 // len(encoded) + 1)
        chunks = list(_buffered_chunks({'dependencies': _Array(iter(rows))}))
        self.assertGreater(len(chunks), 1)
        expected = json.dumps({'dependencies': rows}, sort_keys=True, separators=(',', ':')).encode()
        self.assertEqual(b''.join(chunks), expected)

    def test_large_or_custom_records_still_stream_and_validate(self):
        class Record(dict):
            def __getitem__(self, key):
                return 'observed'

        class Text(str):
            def __len__(self):
                raise AssertionError('custom text must bypass the size check')

        self.assertEqual(b''.join(canonical_chunks(Record(path='stored'))), b'{"path":"observed"}')
        for row in ({'path': 'x' * 257}, {'k' * 257: ''}, {str(i): '' for i in range(9)},
                    {Text('path'): 'file'}, {'path': Text('file')}):
            with self.subTest(row=row):
                chunks = list(canonical_chunks(row))
                self.assertGreater(len(chunks), 1)
                self.assertEqual(b''.join(chunks), json.dumps(row, sort_keys=True, separators=(',', ':')).encode())

    def test_invalid_records_fail_during_streaming(self):
        for row in ({1: 'path'}, {'path': object()}):
            with self.assertRaises(DurableError):
                stream_digest([row])
        for number in (float('nan'), float('inf'), float('-inf')):
            with self.assertRaises(ValueError):
                stream_digest([{'sha256': number}])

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
        statements = []
        connect = sqlite3.connect

        def trace(*args, **kwargs):
            connection = connect(*args, **kwargs)
            connection.set_trace_callback(statements.append)
            return connection

        with patch.object(sqlite3, 'connect', trace), open_inventory(self.output) as stored:
            reads = [sql for sql in statements if 'payload' in sql]
            self.assertEqual(sum('c++23-dev:functions' in sql for sql in reads), 1)
            self.assertEqual(sum('c++23-dev:translation_units' in sql for sql in reads), 2)
            self.assertEqual(stream_digest(stored.report), digest(expected))
        with self.assertRaises(FileExistsError):
            self.extract(durable=True)

    def test_open_defers_function_errors_until_after_profile_validation(self):
        report = self.extract()

        def invalid_report(*args, _storage, **options):
            # Seal malformed records so the reader reaches profile validation.
            result = copy.deepcopy(report)
            profile = result['profiles'][0]
            functions = profile['functions']
            functions[1]['id'] = functions[0]['id']
            if case == 'missing':
                del functions[0]['id']
            elif case == 'nonstring':
                functions[1]['id'] = None
            elif case == 'command':
                profile['translation_units'][0]['arguments'] = []
            elif case == 'incomplete':
                profile['translation_units'].pop()
            elif case == 'extra':
                profile['translation_units'].append(profile['translation_units'][0])
            elif case == 'fingerprint':
                profile['input_fingerprint'] = 'stale'
            if case != 'inline':
                for key in ('functions', 'translation_units'):
                    rows = profile[key]
                    profile[key] = _storage.array(profile['id'] + ':' + key)
                    for entry in rows:
                        profile[key].append(entry)
            return result

        for case, message in [('duplicate', 'duplicate or unordered'), ('inline', 'duplicate or unordered'),
                              ('nonstring', 'duplicate or unordered'), ('command', 'command arguments'),
                              ('incomplete', 'incomplete inventoried'), ('fingerprint', 'input fingerprint'),
                              ('extra', 'extra command'), ('missing', 'id'), ('archive', 'full JSON archive')]:
            with self.subTest(case=case), patch.object(durable, '_inventory', invalid_report):
                self.output = self.base / case
                manifest = self.extract(durable=True)
                if case == 'archive':
                    archive = self.output / 'inventory.json.gz'
                    archive.write_bytes(gzip.compress(b'{}'))
                    data = json.loads(manifest.read_text())
                    data['files'][archive.name] = hashlib.sha256(archive.read_bytes()).hexdigest()
                    del data['fingerprint']
                    data['fingerprint'] = digest(data)
                    manifest.write_text(json.dumps(data))
                with self.assertRaisesRegex(KeyError if case == 'missing' else DurableError, message):
                    open_inventory(self.output)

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
                "nonarray": lambda p, r: p.update(translation_units={}),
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


class MultiProfileDurableInventoryTests(unittest.TestCase):
    """Multi-profile durable inventories agree identically with JSON combine() without loading full archives."""

    def setUp(self):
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
        git('commit', '-qm', 'Multi-profile durable fixture')
        self.revision = git('rev-parse', 'HEAD').strip()
        self.sync = {
            'baseline': {'repository': 'fixture/seastar', 'sha': self.revision},
            'upstream': {'sha': self.revision},
            'synchronization': {'method': 'fast-forward'},
        }

    def test_multi_profile_durable_matches_json_combine_and_cli_roundtrip(self):
        from cpp_contracts.coverage import combine
        from cpp_contracts.inventory.durable import open_inventories
        from cpp_contracts.reports import summarize

        dev_dir = self.base / 'durable-dev'
        debug_dir = self.base / 'durable-debug'
        inventory_durable(dev_dir, self.root, self.dev_db, ENVIRONMENT / 'profiles.json',
                          ENVIRONMENT / 'toolchain.lock.json', selected_profiles=['c++23-dev'])
        inventory_durable(debug_dir, self.root, self.debug_db, ENVIRONMENT / 'profiles.json',
                          ENVIRONMENT / 'toolchain.lock.json', selected_profiles=['c++23-debug'])
        stores = {'c++23-dev': dev_dir, 'c++23-debug': debug_dir}

        with gzip.open(dev_dir / 'inventory.json.gz', 'rt') as s:
            dev_json = json.load(s)
        with gzip.open(debug_dir / 'inventory.json.gz', 'rt') as s:
            debug_json = json.load(s)
        combined_json = combine({'c++23-dev': dev_json, 'c++23-debug': debug_json})

        with open_inventories(stores) as stored, stored.consumer_report() as projected:
            self.assertEqual(projected['configuration_reports'], combined_json['configuration_reports'])
            self.assertEqual([p['status'] for p in projected['profiles']],
                             [p['status'] for p in combined_json['profiles']])
            for proj_p, json_p in zip(projected['profiles'], combined_json['profiles'], strict=True):
                self.assertEqual([f['profile_visibility'] for f in proj_p['functions']],
                                 [f['profile_visibility'] for f in json_p['functions']])

        created = scaffold_durable(stores)
        self.assertCountEqual(created, [
            'future.cc.contracts.hpp',
            'future.hh.contracts.hpp',
            'gate.hh.contracts.hpp',
        ])
        self.assertEqual(scaffold(combined_json), [])
        self.assertEqual(lint_durable(stores), lint(combined_json))
        self.assertEqual(lint_durable(stores)['status'], 'passed')
        durable_baseline, again = bootstrap_durable(stores, self.sync)
        json_baseline, _ = bootstrap(combined_json, self.sync)
        self.assertEqual(again, [])
        self.assertEqual(durable_baseline, json_baseline)
        self.assertEqual(check_durable(stores, durable_baseline), check(combined_json, json_baseline))
        self.assertEqual(check_durable(stores, durable_baseline)['status'], 'passed')

        # Commit baseline and run real CLI end-to-end with --durable --configuration and --configuration-directory.
        baseline_file = self.root / 'initial-backlog.json'
        baseline_file.write_text(json.dumps(durable_baseline))
        subprocess.check_output(
            ['git', '-c', 'commit.gpgsign=false', '-c', 'user.name=Fixture',
             '-c', 'user.email=fixture@example.invalid', '-C', str(self.root), 'add', 'initial-backlog.json'],
            stderr=subprocess.STDOUT, timeout=30,
        )
        subprocess.check_output(
            ['git', '-c', 'commit.gpgsign=false', '-c', 'user.name=Fixture',
             '-c', 'user.email=fixture@example.invalid', '-C', str(self.root), 'commit', '-qm', 'Commit baseline'],
            stderr=subprocess.STDOUT, timeout=30,
        )
        base_sha = subprocess.check_output(['git', '-C', str(self.root), 'rev-parse', 'HEAD'], text=True).strip()

        inv_out = self.root / 'build/cli-multi-inv'
        self.assertEqual(cli.main([
            'inventory', '--durable', '--source-root', str(self.root),
            '--configuration', f'c++23-dev={self.dev_db}',
            '--configuration', f'c++23-debug={self.debug_db}',
            '--profiles', str(ENVIRONMENT / 'profiles.json'),
            '--toolchain-lock', str(ENVIRONMENT / 'toolchain.lock.json'),
            '--profile', 'c++23-dev', '--profile', 'c++23-debug',
            '--output-directory', str(inv_out),
        ]), 0)
        summary = summarize(inv_out)
        self.assertEqual(summary['provenance']['examined_profiles'], ['c++23-debug', 'c++23-dev'])
        self.assertEqual(summary['provenance']['unexamined_profiles'],
                         ['c++23-release', 'c++26-dev', 'c++26-debug', 'c++26-release'])

        lint_out = self.root / 'build/cli-multi-lint'
        self.assertEqual(cli.main([
            'lint',
            '--configuration-directory', f'c++23-dev={inv_out / "inventory-profile-1"}',
            '--configuration-directory', f'c++23-debug={inv_out / "inventory-profile-0"}',
            '--output-directory', str(lint_out),
        ]), 0)
        self.assertEqual(json.loads((lint_out / 'lint.json').read_text())['status'], 'passed')

        check_out = self.root / 'build/cli-multi-check'
        self.assertEqual(cli.main([
            'check', '--durable', '--source-root', str(self.root),
            '--configuration', f'c++23-dev={self.dev_db}',
            '--configuration', f'c++23-debug={self.debug_db}',
            '--profiles', str(ENVIRONMENT / 'profiles.json'),
            '--toolchain-lock', str(ENVIRONMENT / 'toolchain.lock.json'),
            '--profile', 'c++23-dev', '--profile', 'c++23-debug',
            '--base-revision', base_sha, '--baseline-path', 'initial-backlog.json',
            '--output-directory', str(check_out),
        ]), 0)
        cov = json.loads((check_out / 'coverage.json').read_text())
        self.assertEqual(cov['status'], 'passed')
        self.assertEqual(cov['proof_status'], 'unproved')

    def test_multi_profile_durable_negative_controls_fail_closed(self):
        from cpp_contracts.inventory.durable import open_inventories

        dev_dir = self.base / 'neg-dev'
        debug_dir = self.base / 'neg-debug'
        scoped_dir = self.base / 'neg-scoped'
        both_dir = self.base / 'neg-both'
        inventory_durable(dev_dir, self.root, self.dev_db, ENVIRONMENT / 'profiles.json',
                          ENVIRONMENT / 'toolchain.lock.json', selected_profiles=['c++23-dev'])
        inventory_durable(debug_dir, self.root, self.debug_db, ENVIRONMENT / 'profiles.json',
                          ENVIRONMENT / 'toolchain.lock.json', selected_profiles=['c++23-debug'])
        inventory_durable(scoped_dir, self.root, self.debug_db, ENVIRONMENT / 'profiles.json',
                          ENVIRONMENT / 'toolchain.lock.json', selected_profiles=['c++23-debug'],
                          include_prefixes=('future.cc',))
        inventory_durable(both_dir, self.root, self.dev_db, ENVIRONMENT / 'profiles.json',
                          ENVIRONMENT / 'toolchain.lock.json', selected_profiles=['c++23-dev', 'c++23-release'])

        with self.assertRaisesRegex(DurableError, 'differ in source, toolchain, profiles or scope'):
            open_inventories({'c++23-dev': dev_dir, 'c++23-debug': scoped_dir})
        with self.assertRaisesRegex(DurableError, 'examine only its named profile'):
            open_inventories({'c++23-dev': both_dir, 'c++23-debug': debug_dir})
        with self.assertRaisesRegex(DurableError, 'duplicate durable inventory directory'):
            open_inventories({'c++23-dev': dev_dir, 'c++23-debug': dev_dir})
        with self.assertRaisesRegex(DurableError, 'non-empty mapping'):
            open_inventories({})

        # Excluded-only extra selected profile has status=="unexamined" with a live
        # SQLite _DiskList for translation_units; open_inventories must fail closed
        # with DurableError rather than crashing deepcopy on the SQLite journal.
        excl_dev = self.base / 'excl-dev'
        excl_debug = self.base / 'excl-debug'
        excl_extra = self.base / 'excl-extra'
        inventory_durable(excl_dev, self.root, self.dev_db, ENVIRONMENT / 'profiles.json',
                          ENVIRONMENT / 'toolchain.lock.json', selected_profiles=['c++23-dev'],
                          include_prefixes=('unobserved-library',))
        inventory_durable(excl_debug, self.root, self.debug_db, ENVIRONMENT / 'profiles.json',
                          ENVIRONMENT / 'toolchain.lock.json', selected_profiles=['c++23-debug'],
                          include_prefixes=('unobserved-library',))
        inventory_durable(excl_extra, self.root, self.dev_db, ENVIRONMENT / 'profiles.json',
                          ENVIRONMENT / 'toolchain.lock.json', selected_profiles=['c++23-dev', 'c++23-release'],
                          include_prefixes=('unobserved-library',))
        with open_inventories({'c++23-dev': excl_dev, 'c++23-debug': excl_debug}) as stored:
            by_id = {p['id']: p for p in stored.report['profiles']}
            self.assertEqual(by_id['c++23-dev']['reason'], 'no in-scope translation units')
            self.assertEqual(by_id['c++23-debug']['reason'], 'no in-scope translation units')
            self.assertEqual(by_id['c++23-release']['reason'], 'not selected')
        with self.assertRaisesRegex(DurableError, 'examine only its named profile'):
            open_inventories({'c++23-dev': excl_extra})
        with self.assertRaisesRegex(DurableError, 'examine only its named profile'):
            open_inventories({'c++23-dev': excl_extra, 'c++23-debug': excl_debug})

        # Tampering with the second store fails closed.
        with (debug_dir / 'records.sqlite').open('ab') as s:
            s.write(b'corrupt')
        with self.assertRaisesRegex(DurableError, 'changed'):
            open_inventories({'c++23-dev': dev_dir, 'c++23-debug': debug_dir})


if __name__ == '__main__':
    unittest.main()
