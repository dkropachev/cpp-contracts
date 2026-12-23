"""Opt-in supporting bodies use native references without changing inventory scope."""

import copy
import json
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.inventory import (SourceContext, canonical_identity, function_cursors,
                                     selected_definition_cursors, InventoryError)
from cpp_contracts.ir import capture_native_ast, validate, IRError
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.extract import Lowerer, Unsupported
from cpp_contracts.ir.execute import execute
from test_ir import prepare, extract


class SelectedDefinitionTests(unittest.TestCase):
    def fixture(self, source, header):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        prepare(root)
        (root / 'support.hh').write_text(header)
        (root / 'src/cases.cc').write_text('#include "../support.hh"\n' + source)
        return root

    def references(self, root):
        clang = IRClang()
        source = SourceContext(root, ('src',))
        result = {}
        with clang.parse(root / 'src/cases.cc', ['-std=c++23']) as tu:
            pending = [cursor for cursor, _ in function_cursors(clang, tu, source)]
            while pending:
                node = pending.pop()
                target = clang.getCursorReferenced(node)
                if clang.kind(target) in {'FunctionDecl', 'CXXMethod', 'CXXConstructor', 'CXXDestructor', 'FunctionTemplate'}:
                    result[clang.string(clang.getCursorSpelling(target))] = canonical_identity(clang, target, source)[0]
                pending.extend(clang.children(node))
        return result

    def test_scalar_supporting_closure_is_separate_linked_and_executable(self):
        root = self.fixture('int entry(int n) { return plus(n); }\n',
                            'inline int plus(int n) { return n + 2; }\n'
                            'inline double plus(double n) { return n + 20; }\n'
                            'inline int unrelated() { return 99; }\n')
        selected = (self.references(root)['plus'],)
        baseline = extract(root, selected_profiles=['c++23-dev'])
        self.assertEqual(len(baseline['profiles'][0]['functions']), 1)
        self.assertEqual(baseline['profiles'][0]['functions'][0]['closure_status'], 'incomplete')
        report = extract(root, selected_profiles=['c++23-dev'], selected_definitions=selected)
        profile = report['profiles'][0]
        self.assertEqual(profile['status'], 'extracted', profile)
        self.assertEqual(len(profile['functions']), 1)
        self.assertEqual([f['id'] for f in profile['supporting_definitions']], list(selected))
        support = profile['supporting_definitions'][0]
        self.assertEqual(support['closure_status'], 'extracted', support)
        self.assertEqual(support['selected_definition']['signature'], 'int (int)')
        self.assertEqual(execute(report, 'c++23-dev', profile['functions'][0]['id'], [5])['outcome']['value'], 7)
        self.assertNotEqual(report['implementation']['fingerprint'], baseline['implementation']['fingerprint'])
        changed = copy.deepcopy(report)
        changed['profiles'][0]['functions'].append(copy.deepcopy(support))
        with self.assertRaisesRegex(IRError, 'duplicate canonical'):
            validate(changed)
        changed = copy.deepcopy(report)
        changed['profiles'][0]['supporting_definitions'][0]['body'] = {'bad': 'body'}
        with self.assertRaises(IRError):
            validate(changed)
        before = support['source_fingerprint'], support['dependency_fingerprint']
        (root / 'support.hh').write_text((root / 'support.hh').read_text().replace('n + 2', 'n + 3'))
        fresh = extract(root, selected_profiles=['c++23-dev'], selected_definitions=selected)
        after = fresh['profiles'][0]['supporting_definitions'][0]
        self.assertNotEqual(before[0], after['source_fingerprint'])
        self.assertNotEqual(before[1], after['dependency_fingerprint'])
        self.assertEqual(execute(fresh, 'c++23-dev', fresh['profiles'][0]['functions'][0]['id'], [5])['outcome']['value'], 8)

    def test_unknown_unreferenced_and_ambiguous_instances_fail_closed(self):
        root = self.fixture('int entry() { return choose(1) + int(choose(1.0)); }\n',
                            'template<class T> T choose(T n) { return n; }\n')
        selected = (self.references(root)['choose'],)
        clang, source = IRClang(), SourceContext(root, ('src',))
        with clang.parse(root / 'src/cases.cc', ['-std=c++23']) as tu:
            with self.assertRaisesRegex(InventoryError, 'ambiguous native instantiations'):
                selected_definition_cursors(clang, tu, source, selected)
            with self.assertRaisesRegex(InventoryError, 'not uniquely referenced'):
                selected_definition_cursors(clang, tu, source, ('clang:' + '0' * 64,))
            for invalid in ([*selected], selected * 2, ({'id': selected[0]},)):
                with self.assertRaises(InventoryError):
                    selected_definition_cursors(clang, tu, source, invalid)
        report = extract(root, selected_profiles=['c++23-dev'], selected_definitions=selected)
        self.assertEqual(report['profiles'][0]['status'], 'tool-error')
        self.assertEqual(report['profiles'][0]['functions'], [])
        self.assertEqual(report['profiles'][0]['supporting_definitions'], [])

    def test_supporting_callees_require_separate_selection_and_defaulted_has_no_invented_body(self):
        root = self.fixture('int entry(int n) { return plus(n); }\n',
                            'inline int helper(int n) { return n + 1; }\n'
                            'inline int plus(int n) { return helper(n); }\n')
        selected = (self.references(root)['plus'],)
        incomplete = extract(root, selected_profiles=['c++23-dev'], selected_definitions=selected)
        support = incomplete['profiles'][0]['supporting_definitions'][0]
        self.assertEqual(support['closure_status'], 'incomplete')
        helper = support['source_references'][0]['id']
        closed = extract(root, selected_profiles=['c++23-dev'], selected_definitions=(*selected, helper))
        self.assertTrue(all(f['closure_status'] == 'extracted' for f in closed['profiles'][0]['supporting_definitions']))
        self.assertEqual(execute(closed, 'c++23-dev', closed['profiles'][0]['functions'][0]['id'], [5])['outcome']['value'], 6)
        defaulted = self.fixture('int entry(const Copy& source) { Copy result(source); return result.value; }\n',
                                 'struct Copy { int value; Copy(const Copy&) = default; };\n')
        selected_copy = (self.references(defaulted)['Copy'],)
        clang, source = IRClang(), SourceContext(defaulted, ('src',))
        with clang.parse(defaulted / 'src/cases.cc', ['-std=c++23']) as tu:
            definitions = selected_definition_cursors(clang, tu, source, selected_copy)
            self.assertTrue(definitions[0][1]['defaulted'])
            self.assertFalse(definitions[0][1]['deleted'])
        report = extract(defaulted, selected_profiles=['c++23-dev'], selected_definitions=selected_copy)
        support = report['profiles'][0]['supporting_definitions'][0]
        self.assertEqual(support['extraction_status'], 'unsupported')
        self.assertIsNone(support['body'])

    def test_actual_std_selected_instantiation_has_native_definition_join(self):
        root = self.fixture('struct Promise {};\n'
                            'std::coroutine_handle<Promise> entry(Promise& p) {\n'
                            ' return std::coroutine_handle<Promise>::from_promise(p); }\n', '#include <coroutine>\n')
        selected = (self.references(root)['from_promise'],)
        observations = []
        test = self

        class CaptureLowerer(Lowerer):
            def lower(self, cursor):
                if self.entry['qualified_name'] == 'entry':
                    with test.assertRaisesRegex(IRError, 'selection differs'):
                        capture_native_ast(self.clang, self.tu, self.source, self.source_context,
                                           selected_definitions=())
                    observations.append(capture_native_ast(self.clang, self.tu, self.source, self.source_context))
                return super().lower(cursor)

        class Extension:
            Lowerer = CaptureLowerer
            semantics = 'cpp-contracts.test-selected-definition.v1'
            schema_version = 1

            @staticmethod
            def implementation_identity():
                return {'fingerprint': 'selected-definition-test'}

            @staticmethod
            def validate(report):
                return validate(report, semantics=Extension.semantics)

        report = extract(root, selected_profiles=['c++23-dev'], selected_definitions=selected, extension=Extension)
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0])
        self.assertEqual(len(observations), 1)
        native = observations[0]
        record = native['supporting_definitions'][0]
        self.assertEqual(record['id'], selected[0])
        self.assertNotEqual(record['selected_usr'], record['usr'])
        self.assertIn('Promise', record['canonical_signature'])
        self.assertEqual(record['annotation_exclusion'], 'system-header')
        self.assertTrue(any(join.get('target_id') == selected[0] and join['status'] == 'joined'
                            for join in native['declaration_joins']))
        self.assertFalse(native['vfs']['fallthrough'])
        support = report['profiles'][0]['supporting_definitions'][0]
        self.assertEqual(support['extraction_status'], 'unsupported')
        self.assertIsNone(support['body'])  # Core has no invented record/builtin semantics.
        self.assertEqual(json.loads(json.dumps(native['supporting_definitions'])), native['supporting_definitions'])

    def test_defaulted_declarations_reach_only_explicit_extension_hook(self):
        root = self.fixture('struct Local { int value; ~Local() = default; };\n'
                            'void entry(External* p) { p->~External(); }\n',
                            'struct External { int value; ~External() = default; };\n')
        selected = (self.references(root)['~External'],)
        baseline = extract(root, selected_profiles=['c++23-dev'], selected_definitions=selected)
        support = baseline['profiles'][0]['supporting_definitions'][0]
        self.assertFalse(support['selected_definition']['is_definition'])
        self.assertTrue(support['selected_definition']['defaulted'])
        self.assertIsNone(support['body'])
        observed, captures = [], []

        class DeclarationLowerer(Lowerer):
            @staticmethod
            def accepts_declaration(clang, cursor, entry):
                return (clang.kind(cursor) in {'CXXConstructor', 'CXXDestructor'}
                        and bool(clang.CXXMethod_isDefaulted(cursor)) and not clang.CXXMethod_isDeleted(cursor))

            def lower(self, cursor):
                if self.clang.kind(cursor) == 'CXXDestructor':
                    observed.append((self.entry['qualified_name'], bool(self.clang.isCursorDefinition(cursor))))
                    captures.append(capture_native_ast(self.clang, self.tu, self.source, self.source_context))
                    raise Unsupported('explicit declaration hook; no test language rule', self.source.extent(self.clang, cursor))
                return super().lower(cursor)

        class Extension:
            Lowerer = DeclarationLowerer
            semantics = 'cpp-contracts.test-defaulted-declaration-hook.v1'
            schema_version = 1

            @staticmethod
            def implementation_identity():
                return {'fingerprint': 'defaulted-declaration-hook-test'}

            @staticmethod
            def validate(report):
                return validate(report, semantics=Extension.semantics)

        report = extract(root, selected_profiles=['c++23-dev'], selected_definitions=selected, extension=Extension)
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0])
        self.assertEqual({name for name, _ in observed}, {'Local::~Local', 'External::~External'})
        self.assertTrue(all(not is_definition for _, is_definition in observed))
        self.assertTrue(all(capture['supporting_definitions'][0]['is_definition'] is False for capture in captures))
        self.assertIsNone(report['profiles'][0]['supporting_definitions'][0]['body'])
        DeclarationLowerer.accepts_declaration = staticmethod(lambda *_: 'truthy')
        invalid = extract(root, selected_profiles=['c++23-dev'], selected_definitions=selected, extension=Extension)
        self.assertEqual(invalid['profiles'][0]['status'], 'tool-error')
        self.assertIn('must return a boolean', invalid['profiles'][0]['reason'])
