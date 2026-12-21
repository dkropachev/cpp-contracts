"""Actual source extraction and reference semantics; no native UB execution."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import extract_lifetime, execute
from cpp_contracts.lifetime.correspondence import compiler_correspondence


class DiscardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get('CPP_CONTRACTS_DISCARD_ARTIFACTS')
        if retained:
            cls.artifacts = Path(retained)
            cls.artifacts.mkdir(parents=True, exist_ok=False)
        else:
            temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(temporary.cleanup)
            cls.artifacts = Path(temporary.name)
        source = cls.artifacts / 'source'
        shutil.copytree(Path(__file__).parent / 'fixtures/lifetime-discard', source)
        database = source / 'compile_commands.json'
        database.write_text(json.dumps([{'directory': str(source), 'file': 'src/cases.cc',
                                        'arguments': ['clang++', '-c', 'src/cases.cc']}]))
        for arguments in (['git', 'init', '-q', str(source)], ['git', '-C', str(source), 'add', '.'],
                ['git', '-C', str(source), '-c', 'user.name=Discard fixture',
                 '-c', 'user.email=discard@example.invalid', '-c', 'commit.gpgsign=false',
                 'commit', '-qm', 'Record source-linked discarded fields and cleanup effects']):
            subprocess.run(arguments, check=True, capture_output=True, timeout=30)
        environment = Path(os.environ.get('CPP_CONTRACTS_ENVIRONMENT',
                                         Path(__file__).parents[1] / 'environment'))
        cls.ir = extract_lifetime(source, database, environment / 'profiles.json',
            environment / 'toolchain.lock.json', include_prefixes=['src'],
            selected_profiles=['c++23-dev', 'c++26-dev'])
        (cls.artifacts / 'ir.json').write_text(json.dumps(cls.ir, indent=2))
        selected = {'c++23-dev', 'c++26-dev'}
        assert {p['id'] for p in cls.ir['profiles'] if p['status'] != 'unexamined'} == selected
        for profile in cls.ir['profiles']:
            if profile['id'] not in selected:
                assert profile['status'] == 'unexamined' and profile['functions'] == [], profile
        cls.profiles = [p for p in cls.ir['profiles'] if p['id'] in selected]

    def functions(self, profile):
        return {function['qualified_name'].split('::')[-1]: function
                for function in profile['functions']}

    def test_discarded_fields_do_not_read_uninitialized_values(self):
        for profile in self.profiles:
            functions = self.functions(profile)
            for name, expected in [('discarded', 1), ('receiver_effects', 4)]:
                with self.subTest(profile=profile['id'], name=name):
                    function = functions[name]
                    self.assertEqual(function['closure_status'], 'extracted', function)
                    discards = [node for node in walk_nodes(function['body'])
                                if node['op'] == 'discard' and node['place'] is not None]
                    self.assertGreaterEqual(len(discards), 4)
                    self.assertTrue(all(node['place']['op'] == 'field' for node in discards))
                    self.assertEqual(execute(self.ir, profile['id'], function['id'], [])['outcome'],
                                     {'kind': 'normal', 'value': expected})

    def test_actual_reads_and_ended_lifetimes_still_fail(self):
        for profile in self.profiles:
            functions = self.functions(profile)
            for name in ('actual_read', 'lifetime_ended'):
                function = functions[name]
                self.assertEqual(function['closure_status'], 'extracted', function)
                result = execute(self.ir, profile['id'], function['id'], [])
                expected = 'erroneous' if name == 'actual_read' and profile['id'].startswith('c++26') else 'undefined'
                self.assertEqual(result['outcome']['kind'], expected, result)

    def test_volatile_discard_is_explicitly_unsupported(self):
        for profile in self.profiles:
            functions = self.functions(profile)
            function = functions['volatile_discarded']
            self.assertEqual(function['closure_status'], 'unsupported', function)
            self.assertTrue(any('volatile' in item['reason']
                                and item['source']['begin']['file'] == 'src/cases.cc'
                                for item in function['unsupported']), function)

    def test_source_bound_wrapped_and_allocating_cleanups_are_reported(self):
        for profile in self.profiles:
            functions = self.functions(profile)
            for name in ('wrapped_cleanup', 'allocating_cleanup'):
                function = functions[name]
                self.assertEqual(function['closure_status'], 'extracted', function)
                report = compiler_correspondence(self.ir, profile['id'], function['id'])
                self.assertEqual(report['boundary'], 'completed-result-throwing-return-cleanup')
                self.assertEqual(report['status'], 'unproved')
                self.assertFalse(report['native_binary_acceptance'])
                occurrence, = report['occurrences']
                cleanup, = occurrence['potentially_throwing_cleanup']
                self.assertEqual(cleanup['kind'], 'automatic-object')
                effect, = cleanup['effects']
                self.assertEqual(effect['kind'], 'allocation-effect' if name == 'allocating_cleanup' else 'source-throw')
                self.assertEqual(effect['source']['begin']['file'], 'src/cases.cc')
