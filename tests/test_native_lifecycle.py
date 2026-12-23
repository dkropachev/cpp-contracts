"""Actual compiler-instantiated user bodies remain distinct from CAPI cursors."""

import copy
import unittest

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import (capture_lifecycle_definitions, IRError, validate,
                              validate_lifecycle_capture_receipt)
from cpp_contracts.ir.extract import Lowerer, Unsupported
from cpp_contracts.ir.native_lifecycle import _span
from test_ir import extract
import test_selected_definitions as selected


HEADER = '''template<class Action> struct Guard {
    Action action; bool cancelled;
    explicit Guard(Action&& value) noexcept : action(static_cast<Action&&>(value)), cancelled(false) {}
    ~Guard() { if (!cancelled) { action(); } }
};
'''
SOURCE = '''struct Action {
    unsigned* count;
    explicit Action(unsigned* p) noexcept : count(p) {}
    Action(Action&& other) noexcept : count(other.count) {}
    void operator()() noexcept { *count = *count + 1u; }
};
unsigned entry() { unsigned count = 0; { Guard<Action> guard{Action(&count)}; } return count; }
'''


class NativeLifecycleTests(unittest.TestCase):
    fixture = selected.SelectedDefinitionTests.fixture
    references = selected.SelectedDefinitionTests.references

    def test_native_token_endpoints_preserve_aliased_and_distinct_macro_coordinates(self):
        shared = {'file':'source.cc','offset':20}
        separate = {'spelling':{'file':'macro.hh','offset':50}, 'expansion':{'file':'source.cc','offset':70}}
        for endpoint, raw, expected in (
                ({'spelling':shared,'expansion':shared}, {'offset':20,'tokLen':3},
                 {'spelling':{'file':'source.cc','offset':23},'expansion':{'file':'source.cc','offset':23}}),
                (separate, {'spellingLoc':{'offset':50,'tokLen':2},'expansionLoc':{'offset':70,'tokLen':5}},
                 {'spelling':{'file':'macro.hh','offset':52},'expansion':{'file':'source.cc','offset':75}})):
            original = copy.deepcopy(endpoint)
            node = {'id':'0x1','kind':'DeclRefExpr','range':{'end':raw}}
            locations = {('0x1','DeclRefExpr'):{'range':{'begin':copy.deepcopy(endpoint),'end':endpoint}}}
            result = _span(node,locations)
            self.assertEqual(result['end'],expected)
            self.assertIsNot(result['end']['spelling'],result['end']['expansion'])
            self.assertEqual(endpoint,original)

    def run_fixture(self, header=HEADER, *, extension=None, enabled=True):
        root = self.fixture(SOURCE, header)
        owner = self.references(root)['Guard']
        self.receipts = []
        report = extract(root, selected_profiles=['c++23-dev'], selected_definitions=(owner,),
                         native_lifecycle_owners=(owner,) if enabled else (), extension=extension,
                         native_lifecycle_receipts=self.receipts if enabled else None)
        return root, owner, report

    def test_actual_body_has_concrete_owner_pattern_field_and_callback_joins(self):
        _, owner, report = self.run_fixture()
        profile = report['profiles'][0]
        self.assertEqual(profile['status'], 'extracted', profile.get('reason'))
        function, = profile['native_supporting_definitions']
        definition = function['native_lifecycle_definition']
        self.assertTrue(definition['id'].startswith('native-lifecycle:'))
        self.assertNotEqual(definition['id'], definition['source_id'])
        self.assertTrue(definition['source_id'].startswith('clang:'))
        self.assertIn('Action', definition['owner']['usr'])
        self.assertEqual(definition['owner']['selected_method_id'], owner)
        self.assertEqual(definition['pattern']['relation'], 'TemplateInstantiationPattern')
        self.assertTrue(definition['is_native_definition'])
        self.assertFalse(definition['capi_cursor_available'])
        self.assertTrue(definition['mangling'])
        self.assertEqual(definition['body']['kind'], 'CompoundStmt')
        self.assertEqual({f['name'] for f in definition['fields']}, {'action', 'cancelled'})
        self.assertEqual([d['name'] for d in definition['callees']], ['operator()'])
        self.assertEqual(definition['unsupported_kinds'], [])
        self.assertEqual(definition['unresolved_references'], [])
        self.assertEqual(function['extraction_status'], 'unsupported')
        self.assertIsNone(function['body'])  # No core native-body or cleanup axiom.
        self.assertEqual(definition['proof_status'], 'unproved')
        self.assertEqual(definition['schema_version'], 2)
        self.assertNotIn('capture_fingerprint', definition)
        self.assertNotIn('capture_raw_sha256', definition)
        receipt, = self.receipts
        self.assertEqual(receipt['capture']['ast']['kind'], 'TranslationUnitDecl')
        validate_lifecycle_capture_receipt(receipt, descriptor=definition)
        self.assertNotIn('0x', str(definition['body']))
        self.assertTrue(all(p['status'] == 'unexamined' for p in report['profiles'][1:]))
        validate(report)

    def test_explicit_hook_gets_live_owner_type_and_sealed_body_not_a_cursor(self):
        seen = []

        class NativeLowerer(Lowerer):
            def lower_native(self, definition, *, owner_type):
                seen.append((definition, self.clang.string(self.clang.getTypeSpelling(owner_type))))
                raise Unsupported('test extension explicitly declines native semantics', definition['pattern']['source'])

        extension = self.extension(NativeLowerer)
        _, _, report = self.run_fixture(extension=extension)
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0].get('reason'))
        self.assertEqual(len(seen), 1)
        self.assertIsInstance(seen[0][0], dict)
        self.assertIn('Guard<Action>', seen[0][1])
        function, = report['profiles'][0]['native_supporting_definitions']
        self.assertIn('explicitly declines', function['unsupported'][0]['reason'])

    def test_historical_body_callee_source_and_context_mutations_are_refused(self):
        checked = []
        test = self

        class ReplayLowerer(Lowerer):
            def lower_native(self, definition, *, owner_type):
                expected = [definition]
                fresh = capture_lifecycle_definitions(self.clang, self.tu, self.source, self.source_context,
                    owners=tuple(self.source_context['native_lifecycle_owners']), expected=expected)
                test.assertEqual(fresh[0].descriptor['id'], definition['id'])
                for field in ('body', 'callees', 'pattern', 'source_context'):
                    bad = copy.deepcopy(definition)
                    if field == 'body': bad[field]['inner'] = []
                    elif field == 'callees': bad[field][0]['id'] = 'clang:' + '0' * 64
                    elif field == 'pattern': bad[field]['source']['begin']['offset'] += 1
                    else: bad[field]['profile_input_fingerprint'] = '0' * 64
                    bad['fingerprint'] = digest({k: v for k, v in bad.items() if k != 'fingerprint'})
                    with test.assertRaisesRegex(IRError, 'historical definition evidence differs'):
                        capture_lifecycle_definitions(self.clang, self.tu, self.source, self.source_context,
                            owners=tuple(self.source_context['native_lifecycle_owners']), expected=[bad])
                    checked.append(field)
                raise Unsupported('test replay only', definition['pattern']['source'])

        _, _, report = self.run_fixture(extension=self.extension(ReplayLowerer))
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0].get('reason'))
        self.assertEqual(checked, ['body', 'callees', 'pattern', 'source_context'])
        bad = copy.deepcopy(report)
        bad['profiles'][0]['native_supporting_definitions'][0]['native_lifecycle_definition']['body']['inner'] = []
        with self.assertRaisesRegex(IRError, 'invalid native lifecycle'):
            validate(bad, semantics=bad['semantics'])
        bad = copy.deepcopy(report)
        bad['profiles'][0]['functions'][0]['native_lifecycle_inputs'] = []
        with self.assertRaisesRegex(IRError, 'installed native lifecycle inputs'):
            validate(bad, semantics=bad['semantics'])

    def test_optional_path_does_not_capture_or_change_inventory_membership(self):
        _, _, plain = self.run_fixture(enabled=False)
        _, _, opted = self.run_fixture()
        self.assertNotIn('native_lifecycle_owners', plain)
        self.assertNotIn('native_supporting_definitions', plain['profiles'][0])
        self.assertEqual(len(plain['profiles'][0]['functions']), len(opted['profiles'][0]['functions']))
        self.assertNotEqual(plain['implementation']['fingerprint'], opted['implementation']['fingerprint'])

    def test_header_body_edit_changes_inputs_without_changing_native_endpoint(self):
        root, owner, before = self.run_fixture()
        old_receipt, = self.receipts
        old = before['profiles'][0]['native_supporting_definitions'][0]
        fresh_receipts = []
        repeated = extract(root, selected_profiles=['c++23-dev'], selected_definitions=(owner,),
                           native_lifecycle_owners=(owner,), native_lifecycle_receipts=fresh_receipts)
        self.assertEqual(repeated['profiles'][0]['status'], 'extracted', repeated['profiles'][0].get('reason'))
        self.assertEqual(before, repeated)  # Complete semantic IR, with no comparison filter.
        self.assertNotEqual(old_receipt['capture']['raw_sha256'], fresh_receipts[0]['capture']['raw_sha256'])
        self.assertNotEqual(old_receipt['fingerprint'], fresh_receipts[0]['fingerprint'])
        repeated_definition = repeated['profiles'][0]['native_supporting_definitions'][0]
        self.assertEqual(old['id'], repeated_definition['id'])
        self.assertEqual(old['native_lifecycle_definition']['body'], repeated_definition['native_lifecycle_definition']['body'])
        (root / 'support.hh').write_text(HEADER.replace('action();', 'action(); action();'))
        after = extract(root, selected_profiles=['c++23-dev'], selected_definitions=(owner,),
                        native_lifecycle_owners=(owner,), native_lifecycle_receipts=[])
        self.assertEqual(after['profiles'][0]['status'], 'extracted', after['profiles'][0].get('reason'))
        new = after['profiles'][0]['native_supporting_definitions'][0]
        self.assertEqual(old['id'], new['id'])
        self.assertNotEqual(old['source_fingerprint'], new['source_fingerprint'])
        self.assertNotEqual(old['dependency_fingerprint'], new['dependency_fingerprint'])
        self.assertNotEqual(old['native_lifecycle_definition']['body'], new['native_lifecycle_definition']['body'])
        self.assertNotEqual(old['native_lifecycle_definition']['definition_buffer'],
                            new['native_lifecycle_definition']['definition_buffer'])

    def test_raw_receipt_seal_and_semantic_bindings_reject_mutations(self):
        _, _, report = self.run_fixture()
        definition = report['profiles'][0]['native_supporting_definitions'][0]['native_lifecycle_definition']
        receipt, = self.receipts
        for field in ('ast', 'raw_sha256', 'source_context'):
            bad = copy.deepcopy(receipt)
            bad['capture'][field] = {} if field != 'raw_sha256' else '0' * 64
            with self.assertRaisesRegex(IRError, 'capture receipt'):
                validate_lifecycle_capture_receipt(bad, descriptor=definition)
        for field in ('source_context', 'implementation', 'input_fingerprint'):
            bad = copy.deepcopy(receipt)
            bad['capture'][field] = {} if field != 'input_fingerprint' else '0' * 64
            bad['capture']['fingerprint'] = digest({k: v for k, v in bad['capture'].items() if k != 'fingerprint'})
            bad['fingerprint'] = digest({k: v for k, v in bad.items() if k != 'fingerprint'})
            with self.assertRaisesRegex(IRError, 'descriptor binding'):
                validate_lifecycle_capture_receipt(bad, descriptor=definition)
        for field in ('id', 'fingerprint'):
            bad = copy.deepcopy(receipt)
            bad['definitions'][0][field] = ('native-lifecycle:' if field == 'id' else '') + '0' * 64
            bad['fingerprint'] = digest({k: v for k, v in bad.items() if k != 'fingerprint'})
            with self.assertRaisesRegex(IRError, 'descriptor binding'):
                validate_lifecycle_capture_receipt(bad, descriptor=definition)

    def test_header_only_and_actual_callee_edits_change_semantic_evidence(self):
        source = SOURCE.replace('void operator()()', 'void alternate() noexcept { *count = *count + 2u; }\n    void operator()()')
        root = self.fixture(source, HEADER)
        owner = self.references(root)['Guard']
        def fresh():
            report = extract(root, selected_profiles=['c++23-dev'], selected_definitions=(owner,),
                             native_lifecycle_owners=(owner,), native_lifecycle_receipts=[])
            self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0].get('reason'))
            return report, report['profiles'][0]['native_supporting_definitions'][0]['native_lifecycle_definition']
        before, old = fresh()
        (root / 'support.hh').write_text(HEADER + '\n// Header byte change outside the native body.\n')
        commented, comment_definition = fresh()
        self.assertEqual(old['body'], comment_definition['body'])
        self.assertEqual(old['callees'], comment_definition['callees'])
        self.assertNotEqual(old['fingerprint'], comment_definition['fingerprint'])
        self.assertNotEqual(before, commented)
        (root / 'support.hh').write_text(HEADER.replace('action();', 'action.alternate();'))
        changed, new = fresh()
        self.assertEqual(old['id'], new['id'])
        self.assertNotEqual(old['callees'], new['callees'])
        self.assertEqual([item['name'] for item in new['callees']], ['alternate'])
        self.assertNotEqual(old['fingerprint'], new['fingerprint'])
        self.assertNotEqual(before, changed)

    def test_installed_helper_and_public_record_identity_bytes_invalidate_producer(self):
        import json
        from pathlib import Path
        import shutil
        import subprocess
        import tempfile
        import os
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            shutil.copytree(Path(__file__).parents[1] / 'cpp_contracts', root / 'cpp_contracts')
            command = ['python3', '-c', 'import json; from cpp_contracts.ir.native_lifecycle import lifecycle_producer_identity; print(json.dumps(lifecycle_producer_identity()))']
            env = {**os.environ, 'PYTHONPATH': str(root), 'PYTHONDONTWRITEBYTECODE': '1'}
            def identity():
                return json.loads(subprocess.check_output(command, cwd=root, env=env, timeout=15, text=True))
            before = identity()
            helper = root / 'cpp_contracts/ir/native_lifecycle.py'
            helper.write_text(helper.read_text() + '\n# actual helper-byte mutation\n')
            changed = identity()
            self.assertNotEqual(before['fingerprint'], changed['fingerprint'])
            self.assertNotEqual(before['core']['fingerprint'], changed['core']['fingerprint'])
            record = root / 'cpp_contracts/contracts/source.py'
            record.write_text(record.read_text() + '\n# actual public record-identity-byte mutation\n')
            final = identity()
            self.assertNotEqual(changed['fingerprint'], final['fingerprint'])
            self.assertEqual(changed['core']['fingerprint'], final['core']['fingerprint'])
            binding = root / 'cpp_contracts/contracts/__init__.py'
            binding.write_text(binding.read_text() + '\n# actual public binding-byte mutation\n')
            self.assertNotEqual(final['fingerprint'], identity()['fingerprint'])

    def test_empty_selection_does_no_native_work_and_invalid_configuration_fails(self):
        from unittest.mock import patch
        with patch('cpp_contracts.ir.native.capture_native_ast', side_effect=AssertionError('no frontend')):
            self.assertEqual(capture_lifecycle_definitions(None, None, None, {}, owners=()), [])
            for invalid in ([], ('not-an-id',), ('clang:' + '0' * 64,) * 2):
                with self.assertRaises(IRError):
                    capture_lifecycle_definitions(None, None, None, {}, owners=invalid)
        root = self.fixture('int entry() { return selected(); }\n', 'inline int selected() { return 1; }\n')
        owner = self.references(root)['selected']
        for sink in (None, {}, [None]):
            with self.assertRaisesRegex(IRError, 'empty receipt list'):
                extract(root, selected_profiles=['c++23-dev'], selected_definitions=(owner,),
                        native_lifecycle_owners=(owner,), native_lifecycle_receipts=sink)
        report = extract(root, selected_profiles=['c++23-dev'], selected_definitions=(owner,),
                         native_lifecycle_owners=(owner,), native_lifecycle_receipts=[])
        self.assertEqual(report['profiles'][0]['status'], 'tool-error')
        self.assertIn('concrete constructor or method', report['profiles'][0]['reason'])

    def test_bases_multiple_destructors_and_unknown_native_body_remain_explicit(self):
        for header, reason in ((HEADER.replace('template<class Action> struct Guard {',
                 'struct Base {}; template<class Action> struct Guard : Base {'), 'bases'),
                (HEADER.replace('~Guard()', 'virtual ~Guard()'), 'virtual'),
                (HEADER.replace('~Guard() {', '~Guard() requires (sizeof(Action) > 0) {')
                 .replace('\n};', '\n ~Guard() requires (sizeof(Action) == 0) {}\n};'), 'multiple destructors')):
            with self.subTest(reason=reason):
                _, _, report = self.run_fixture(header)
                self.assertEqual(report['profiles'][0]['status'], 'tool-error')
                self.assertIn(reason, report['profiles'][0]['reason'])
                self.assertEqual(report['profiles'][0]['native_supporting_definitions'], [])
        _, _, report = self.run_fixture(HEADER.replace('if (!cancelled)', 'for (; !cancelled; cancelled = true)'))
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0].get('reason'))
        function, = report['profiles'][0]['native_supporting_definitions']
        self.assertIn('ForStmt', function['native_lifecycle_definition']['unsupported_kinds'])
        self.assertIsNone(function['body'])
        root = self.fixture(SOURCE.replace('operator()()', 'operator()(const char*)'),
                            HEADER.replace('action();', 'action("0x123");'))
        owner = self.references(root)['Guard']
        report = extract(root, selected_profiles=['c++23-dev'], selected_definitions=(owner,),
                         native_lifecycle_owners=(owner,), native_lifecycle_receipts=[])
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0].get('reason'))
        definition = report['profiles'][0]['native_supporting_definitions'][0]['native_lifecycle_definition']
        self.assertIn('StringLiteral', definition['unsupported_kinds'])
        self.assertIn('0x123', str(definition['body']))  # Source literal, never a dump handle.

    @staticmethod
    def extension(lowerer):
        class Extension:
            Lowerer = lowerer
            semantics = 'cpp-contracts.native-lifecycle-hook-test.v1'
            schema_version = 1

            @staticmethod
            def implementation_identity():
                return {'fingerprint': 'native-lifecycle-hook-test-v1'}

            @staticmethod
            def validate(report):
                return validate(report, semantics=Extension.semantics)

        return Extension
