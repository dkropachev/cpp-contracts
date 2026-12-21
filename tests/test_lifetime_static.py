"""Static member calls retain their actual discarded object expression."""
import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cpp_contracts.ir.extract import Unsupported
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import execute
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.components import generate_component
from cpp_contracts.lifetime.lower import LifetimeLowerer
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification.check import source_inputs
from test_lifetime_components import prepare_source, LifetimeComponentTests, ANTT, CORE


class StaticLoweringTests(unittest.TestCase):
    def lower_call(self, children):
        kinds = {'call': 'CallExpr', 'target': 'CXXMethod', 'member': 'MemberRefExpr',
                 'qualified': 'DeclRefExpr', 'receiver': 'CallExpr', 'wrapper': 'UnexposedExpr',
                 'unknown': 'BinaryOperator'}
        lowerer = object.__new__(LifetimeLowerer)
        lowerer.clang = SimpleNamespace(kind=lambda c: kinds[c],
            getCursorReferenced=lambda c: 'target', CXXMethod_isStatic=lambda c: True,
            children=lambda c: children.get(c, []), getCursorResultType=lambda c: 'unsigned')
        lowerer.source = None
        lowerer.call_arguments = lambda *args: [{'op': 'literal', 'value': 19}]
        lowerer.type = lambda *args: {'kind': 'integer', 'bits': 32, 'signed': False}
        lowerer.discarded = lambda c: {'op': 'discard', 'actual_receiver': c, 'type': {'kind': 'void'}}
        lowerer.node = lambda c, op, type_=None, **fields: {'op': op, 'type': type_ or {'kind': 'void'}, **fields}
        lowerer.fail = lambda c, message: (_ for _ in ()).throw(Unsupported(message, {}))
        with patch('cpp_contracts.lifetime.lower.canonical_identity', return_value=('actual-static', '', '')):
            return lowerer.ordinary_call('call')

    def test_object_effects_precede_call_without_becoming_an_argument(self):
        result = self.lower_call({'call': ['member'], 'member': ['receiver']})
        self.assertEqual(result['operator'], ',')
        self.assertEqual(result['evaluation'], 'left-before-right')
        self.assertEqual(result['left']['actual_receiver'], 'receiver')
        self.assertEqual(result['right']['target'], 'actual-static')
        self.assertEqual(result['right']['arguments'], [{'op': 'literal', 'value': 19}])

    def test_qualified_static_has_no_invented_receiver(self):
        result = self.lower_call({'call': ['qualified']})
        self.assertEqual(result['op'], 'call')
        self.assertEqual(result['arguments'], [{'op': 'literal', 'value': 19}])

    def test_wrapped_member_keeps_receiver_and_ambiguous_shapes_refuse(self):
        result = self.lower_call({'call': ['wrapper'], 'wrapper': ['member'], 'member': ['receiver']})
        self.assertEqual(result['left']['actual_receiver'], 'receiver')
        for children in ({'call': ['unknown']}, {'call': ['member'], 'member': ['receiver', 'receiver']},
                         {'call': ['wrapper'], 'wrapper': ['member', 'qualified']}):
            with self.subTest(children=children), self.assertRaises(Unsupported):
                self.lower_call(children)

    def test_discarded_record_name_identifies_storage_without_a_load(self):
        record = {'kind': 'record'}
        for type_ in (record, {'kind': 'reference', 'referent': record, 'category': 'lvalue'}):
            lowerer = object.__new__(LifetimeLowerer)
            lowerer.clang = SimpleNamespace(kind=lambda c: 'DeclRefExpr',
                getCanonicalType=lambda c: SimpleNamespace(kind=105),
                getCursorType=lambda c: 'actual-record', getCursorReferenced=lambda c: 'declaration')
            lowerer.record_value = lambda c: {'op': 'record-reference', 'variable': 'actual-variable'}
            lowerer.variable = lambda c: {'id': 'actual-variable', 'type': type_}
            lowerer.node = lambda c, op, type_=None, **fields: {'op': op, 'type': type_ or {'kind': 'void'}, **fields}
            result = lowerer.discarded('use')
            self.assertEqual(result['place'], {'op': 'variable', 'variable': 'actual-variable', 'type': type_})
            self.assertIsNone(result['expression'])


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), 'actual AnTT and both kernels required')
class StaticSourceTests(unittest.TestCase):
    check_project = LifetimeComponentTests.check_project

    @classmethod
    def setUpClass(cls):
        retained = os.environ.get('CPP_CONTRACTS_STATIC_ARTIFACTS')
        if retained:
            cls.artifacts = Path(retained); cls.artifacts.mkdir(parents=True, exist_ok=False)
        else:
            temporary = tempfile.TemporaryDirectory(); cls.addClassCleanup(temporary.cleanup)
            cls.artifacts = Path(temporary.name)
        inputs, options = prepare_source(cls.artifacts / 'source',
            fixtures=Path(__file__).parent / 'fixtures/lifetime-static',
            postconditions={'receiver_effects': 'result == 1'})
        cls.ir, cls.contracts, cls.joined = source_inputs(*inputs,
            extension=LifetimeStrategy.extension, **options)
        (cls.artifacts / 'ir.json').write_text(json.dumps(cls.ir, indent=2))
        (cls.artifacts / 'contracts.json').write_text(json.dumps(cls.contracts, indent=2))
        cls.functions = {f['qualified_name'].split('::')[-1]: f for f in cls.ir['profiles'][0]['functions']}

    def test_actual_receiver_effects_order_throws_and_temporary_cleanup(self):
        for name, expected in [('receiver_effects', 1), ('receiver_before_argument', 1),
                               ('receiver_throws', 107), ('temporary_cleanup', 102),
                               ('qualified_static', 9), ('named_receiver', 7)]:
            with self.subTest(name=name):
                function = self.functions[name]
                self.assertEqual(function['closure_status'], 'extracted', function)
                result = execute(self.ir, 'c++23-dev', function['id'], [])
                self.assertEqual(result['outcome'], {'kind': 'normal', 'value': expected}, result)
        effect = self.functions['receiver_effects']
        commas = [n for n in walk_nodes(effect['body']) if n['op'] == 'binary' and n['operator'] == ',']
        self.assertEqual(len(commas), 2)
        self.assertEqual(commas[0]['left']['expression']['op'], 'record-alias-call')
        self.assertEqual(commas[0]['right']['arguments'], [])
        self.assertEqual(commas[1]['left']['place']['op'], 'variable')
        self.assertIsNone(commas[1]['left']['expression'])
        self.assertEqual([n for n in walk_nodes(self.functions['qualified_static']['body'])
                          if n['op'] == 'binary' and n['operator'] == ','], [])

    def test_actual_static_receiver_has_four_checked_nonvacuous_source_claims(self):
        function = self.functions['receiver_effects']
        model = Reify(self.ir, 'c++23-dev', function['id'], self.contracts)
        emitter = Emit(self.ir, 'c++23-dev', function['id'], self.contracts)
        self.assertEqual(model.origins, emitter.origins)
        self.assertEqual(model.inputs, emitter.inputs)
        self.assertEqual(model.next_address, emitter.address)
        self.assertEqual(model.inputs, [])
        project = self.artifacts / 'component'
        _, theorems = generate_component(self.ir, 'c++23-dev', function['id'],
            self.joined['c++23-dev', function['id']], self.contracts, project, Path('/opt/rattle/antt'),
            outcome_cases=[{'choices': [], 'kind': 'normal', 'value': 1}])
        self.check_project(project, theorems)
        (project / 'independent.rt').write_text(emitter.render())
