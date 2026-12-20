"""Real selected compiler builtins stay separate from source-defined bodies."""

import copy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory.extract import digest
from cpp_contracts.inventory import canonical_identity
from cpp_contracts.ir import (capture_builtin_calls, builtin_producer_identity, IRError,
                              validate_builtin_call_descriptor, validate_builtin_capture_receipt)
from cpp_contracts.ir import native_builtins
from cpp_contracts.ir.extract import Lowerer
from cpp_contracts.ir.clang import IRClang
from test_ir import prepare, extract
import test_native_lifecycle as lifecycle_tests


TARGET = "clang:91e40d4cbeb382aad823fcaca47ed888c08a543c7f6af46116da4585cabe8958"
SOURCE = '#include <utility>\nunsigned capture_target() { unsigned value=3; return std::move(value); }\n'


class NativeBuiltinTests(unittest.TestCase):
    def fixture(self, source=SOURCE):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        prepare(root)
        (root / 'src/cases.cc').write_text(source)
        return root

    def observe(self, root, *, before=None, targets=(TARGET,), owner='capture_target'):
        calls = []

        class Observer(Lowerer):
            def lower(self, cursor):
                if self.entry['qualified_name'] == owner:
                    if before:
                        before(self)
                    selected = targets(self, cursor) if callable(targets) else targets
                    calls.extend(capture_builtin_calls(self.clang, self.tu, self.source, self.source_context,
                                                       selected_targets=selected))
                return super().lower(cursor)

        report = extract(root, selected_profiles=['c++23-dev'], extension=lifecycle_tests.NativeLifecycleTests.extension(Observer))
        return report, calls

    def test_actual_builtin_identity_reference_facts_and_separate_full_receipts(self):
        root = self.fixture()
        report, calls = self.observe(root)
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0].get('reason'))
        call, = calls
        descriptor = call.descriptor
        validate_builtin_call_descriptor(descriptor)
        validate_builtin_capture_receipt(call.capture_receipt, descriptor=descriptor)
        self.assertEqual(descriptor['builtin'], {'id':998,'symbol':'BImove'})
        self.assertEqual(descriptor['callee']['source_id'], TARGET)
        self.assertTrue(descriptor['callee']['selected_usr'])
        self.assertEqual(descriptor['result']['kind'], 104)
        self.assertEqual(descriptor['parameters'][0]['kind'], 103)
        self.assertEqual(descriptor['native_call']['value_category'], 'xvalue')
        self.assertEqual(descriptor['body_claim'], 'none')
        self.assertFalse(descriptor['callee']['is_definition'])
        self.assertEqual(descriptor['proof_status'], 'unproved')
        self.assertNotIn('0x', str(descriptor))
        self.assertEqual(call.capture_receipt['capture']['ast']['kind'], 'TranslationUnitDecl')
        self.assertIn('BuiltinAttr', call.capture_receipt['query']['raw_output'])
        self.assertNotIn('capture_receipt', descriptor)
        begin = descriptor['source']['begin']['expansion']['offset']
        end = descriptor['source']['end']['expansion']['offset']
        self.assertEqual((root/'src/cases.cc').read_bytes()[begin:end], b'std::move(value)')
        # Observing a builtin grants no scalar reference/call semantics.
        function, = report['profiles'][0]['functions']
        self.assertEqual(function['closure_status'], 'incomplete')
        self.assertFalse(any(item.get('used_as_axiom') for item in function['dependencies']))

    def test_two_fresh_complete_ir_and_all_descriptors_equal_with_raw_documents_retained(self):
        root = self.fixture()
        before, first = self.observe(root)
        after, second = self.observe(root)
        self.assertEqual(before, after)  # Complete reports; no projection/filter.
        self.assertEqual([item.descriptor for item in first], [item.descriptor for item in second])
        self.assertNotEqual(first[0].capture_receipt['capture']['raw_sha256'],
                            second[0].capture_receipt['capture']['raw_sha256'])
        self.assertNotEqual(first[0].capture_receipt['query']['raw_output'],
                            second[0].capture_receipt['query']['raw_output'])

    def test_actual_record_declaration_usrs_and_live_type_equality_are_required(self):
        root=self.fixture('''#include <utility>
namespace first { struct Payload { unsigned value; }; }
namespace second { struct Payload { unsigned value; }; }
unsigned capture_target() {
 first::Payload one{3}; second::Payload two{4};
 return std::move(one).value+std::move(two).value;
}
''')
        actual=set()
        def record_usrs(lowerer):
            pending=[lowerer.clang.getTranslationUnitCursor(lowerer.tu.handle)]
            while pending:
                cursor=pending.pop()
                if lowerer.clang.kind(cursor)=='StructDecl'and lowerer.clang.string(lowerer.clang.getCursorSpelling(cursor))=='Payload':
                    actual.add(lowerer.clang.string(lowerer.clang.getCursorUSR(cursor)))
                pending.extend(lowerer.clang.children(cursor))
        report,calls=self.observe(root,before=record_usrs)
        self.assertEqual(report['profiles'][0]['status'],'extracted',report['profiles'][0].get('reason'))
        self.assertEqual(len(actual),2)
        self.assertNotIn('',actual)
        self.assertEqual({item.descriptor['result']['pointee']['declaration_usr']for item in calls},actual)
        self.assertTrue(all(item.descriptor['arguments'][0]['type']['declaration_usr']==item.descriptor['result']['pointee']['declaration_usr']for item in calls))
        bind=IRClang._bind
        def contradictory(clang,name,*arguments):
            bind(clang,name,*arguments)
            if name=='equalTypes':clang.equalTypes=lambda *_:0
        with patch.object(IRClang,'_bind',contradictory):
            rejected,observed=self.observe(root)
        self.assertEqual(rejected['profiles'][0]['status'],'tool-error')
        self.assertIn('actual canonical pointee types differ',rejected['profiles'][0]['reason'])
        self.assertFalse(observed)

    def test_nested_namespace_context_relative_argument_types_and_effect_calls(self):
        root = self.fixture('''#include <utility>
namespace outer { namespace left {
struct Ticket { unsigned value; };
Ticket& changed(Ticket& input) noexcept { ++input.value; return input; }
Ticket& throwing(Ticket& input) { throw 17u; }
unsigned capture_target() {
 Ticket value{3};
 return std::move(value).value + std::move(changed(value)).value
        + std::move(throwing(value)).value;
}
} namespace right { struct Ticket { unsigned value; }; } }
''')
        records = {}
        def record_types(lowerer):
            pending = [lowerer.clang.getTranslationUnitCursor(lowerer.tu.handle)]
            while pending:
                cursor = pending.pop()
                if (lowerer.clang.kind(cursor) == 'StructDecl'
                        and lowerer.clang.string(lowerer.clang.getCursorSpelling(cursor)) == 'Ticket'):
                    type_ = lowerer.clang.getCanonicalType(lowerer.clang.getCursorType(cursor))
                    records[lowerer.clang.string(lowerer.clang.getTypeSpelling(type_))] = (
                        type_, lowerer.clang.string(lowerer.clang.getCursorUSR(cursor)))
                pending.extend(lowerer.clang.children(cursor))
        owner = 'outer::left::capture_target'
        report, calls = self.observe(root, before=record_types, owner=owner)
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0].get('reason'))
        self.assertEqual(len(calls), 3)
        first, second = self.observe(root, owner=owner)
        self.assertEqual(report, first)
        self.assertEqual([item.descriptor for item in calls], [item.descriptor for item in second])
        for item in calls:
            validate_builtin_capture_receipt(item.capture_receipt, descriptor=item.descriptor)
            fact = item.descriptor['arguments'][0]['type']
            self.assertEqual(fact['spelling'], 'Ticket')
            self.assertEqual(fact['cpp'], 'outer::left::Ticket')
            self.assertEqual(fact['declaration_usr'], records['outer::left::Ticket'][1])
            bad = copy.deepcopy(item.descriptor)
            bad['arguments'][0]['type']['declaration_usr'] = records['outer::right::Ticket'][1]
            bad['fingerprint'] = digest({k:v for k,v in bad.items() if k != 'fingerprint'})
            with self.assertRaisesRegex(IRError, 'reference signature differs'):
                validate_builtin_call_descriptor(bad)
        for field in ('qualType', 'desugaredQualType'):
            bad = copy.deepcopy(calls[0].capture_receipt)
            def substitute_native_argument(node):
                if not isinstance(node, dict):
                    return
                children = node.get('inner', [])
                if (node.get('kind') == 'CallExpr' and len(children) == 2
                        and children[0].get('castKind') == 'BuiltinFnToFnPtr'):
                    children[1]['type'][field] = 'outer::right::Ticket'
                for child in children:
                    substitute_native_argument(child)
            substitute_native_argument(bad['capture']['ast'])
            bad['capture']['fingerprint'] = digest({k:v for k,v in bad['capture'].items() if k != 'fingerprint'})
            bad['fingerprint'] = digest({k:v for k,v in bad.items() if k != 'fingerprint'})
            with self.subTest(field=field), self.assertRaisesRegex(IRError, 'argument/type/reference result differs'):
                validate_builtin_capture_receipt(bad, descriptor=calls[0].descriptor)
        # Even with the same short spelling, another real record's CType cannot
        # satisfy the live argument/parameter/result equality join.
        bind = IRClang._bind
        def substitute_argument(clang, name, *arguments):
            bind(clang, name, *arguments)
            if name == 'equalTypes':
                equal = clang.equalTypes
                count = 0
                def check(left, right):
                    nonlocal count
                    count += 1
                    return equal(left, records['outer::right::Ticket'][0] if count == 2 else right)
                clang.equalTypes = check
        # Capture the alternate live CType in this same TU, never reuse one
        # from the earlier disposed original TU.
        with patch.object(IRClang, '_bind', substitute_argument):
            rejected, observed = self.observe(root, before=record_types, owner=owner)
        self.assertEqual(rejected['profiles'][0]['status'], 'tool-error')
        self.assertIn('actual canonical argument type differs', rejected['profiles'][0]['reason'])
        self.assertFalse(observed)

    def test_header_source_context_and_historical_substitutions_refuse(self):
        root = self.fixture('#include "value.hh"\n' + SOURCE)
        header = root / 'src/value.hh'
        header.write_text('// original header\n')
        report, calls = self.observe(root)
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0].get('reason'))
        old = calls[0].descriptor
        checked = []
        def compare(lowerer):
            for field in ('builtin','callee','source','source_context','arguments','native_call'):
                bad = copy.deepcopy(old)
                if field == 'builtin':bad[field]['id'] = 999
                elif field == 'callee':bad[field]['selected_usr'] += 'different'
                elif field == 'source':bad[field]['begin']['expansion']['offset'] += 1
                elif field == 'source_context':bad[field]['profile_input_fingerprint'] = '0'*64
                elif field == 'arguments':bad[field][0]['type']['cpp'] = 'long'
                else:bad[field]['value_category'] = 'lvalue'
                bad['id'] = 'native-builtin-call:' + digest({key:bad[key]for key in ('callee','owner','source')})
                bad['fingerprint'] = digest({k:v for k,v in bad.items()if k!='fingerprint'})
                with self.assertRaisesRegex(IRError, 'historical call evidence differs'):
                    capture_builtin_calls(lowerer.clang, lowerer.tu, lowerer.source, lowerer.source_context,
                                          selected_targets=(TARGET,), expected=[bad])
                checked.append(field)
        fresh, _ = self.observe(root, before=compare)
        self.assertEqual(fresh['profiles'][0]['status'], 'extracted', fresh['profiles'][0].get('reason'))
        self.assertEqual(len(checked), 6)
        header.write_text('// changed header bytes\n')
        changed, newer = self.observe(root)
        self.assertNotEqual(old['fingerprint'], newer[0].descriptor['fingerprint'])
        self.assertNotEqual(report, changed)
        (root/'src/cases.cc').write_text(('#include "value.hh"\n'+SOURCE).replace('value=3','value=4'))
        body_changed, body_calls = self.observe(root)
        self.assertNotEqual(changed,body_changed)
        self.assertNotEqual(newer[0].descriptor['fingerprint'],body_calls[0].descriptor['fingerprint'])
        # A disk edit after the original parse cannot replace captured bytes.
        rejected, _ = self.observe(root, before=lambda _:header.write_text('// changed after parse\n'))
        self.assertEqual(rejected['profiles'][0]['status'], 'tool-error')

    def test_wrong_numeric_callee_signature_and_transport_are_not_name_admission(self):
        root = self.fixture()
        run = native_builtins.native_roles.replay._run
        for mutation in (lambda raw:raw.replace(b'Implicit 998',b'Implicit 999'),
                         lambda raw:raw.replace(b'BuiltinFnToFnPtr',b'FunctionToPointerDecay'),
                         lambda raw:raw.replace(b'BuiltinAttr',b'UnknownAttr'),
                         lambda raw:raw + b'unknown transport output\n'):
            def changed(command, **options):
                output, diagnostic = run(command, **options)
                if command[0].endswith('clang-query') and native_builtins._MATCH in command:
                    output = mutation(output)
                return output, diagnostic
            with self.subTest(mutation=mutation), patch.object(native_builtins.native_roles.replay, '_run', changed):
                report, calls = self.observe(root)
                self.assertEqual(report['profiles'][0]['status'], 'tool-error')
                self.assertFalse(calls)
        # A user function's spelling is never enough to pass the builtin join.
        fake = self.fixture('namespace ordinary { unsigned&& move(unsigned& v) { return static_cast<unsigned&&>(v); } }\n'
                            'unsigned capture_target() { unsigned v=3; return ordinary::move(v); }\n')
        report, calls = self.observe(fake)
        self.assertEqual(report['profiles'][0]['status'], 'tool-error')
        self.assertFalse(calls)

    def test_actual_other_builtin_wrong_capture_and_cached_source_mutation_refuse(self):
        def actual_targets(lowerer, cursor):
            ids, pending = set(), [cursor]
            while pending:
                node = pending.pop()
                if lowerer.clang.kind(node) == 'CallExpr':
                    ids.add(canonical_identity(lowerer.clang,lowerer.clang.getCursorReferenced(node),lowerer.source)[0])
                pending.extend(lowerer.clang.children(node))
            self.assertEqual(len(ids),1)
            return tuple(ids)
        other = self.fixture(SOURCE.replace('std::move(value)','std::forward<unsigned>(value)'))
        report, calls = self.observe(other, targets=actual_targets)
        self.assertEqual(report['profiles'][0]['status'],'tool-error')
        self.assertIn('numeric builtin identity',report['profiles'][0]['reason'])
        self.assertFalse(calls)
        root = self.fixture('#include "value.hh"\n'+SOURCE)
        header=root/'src/value.hh';header.write_text('// original\n')
        def substitutes(lowerer):
            first = capture_builtin_calls(lowerer.clang,lowerer.tu,lowerer.source,lowerer.source_context,selected_targets=(TARGET,))
            first[0].descriptor['callee']['selected_usr']='different'
            again = capture_builtin_calls(lowerer.clang,lowerer.tu,lowerer.source,lowerer.source_context,selected_targets=(TARGET,))
            self.assertNotEqual(first[0].descriptor,again[0].descriptor)
            wrong = copy.deepcopy(again[0].capture_receipt['capture'])
            wrong['ast']['inner']=[]
            with self.assertRaisesRegex(IRError,'supplied capture differs'):
                capture_builtin_calls(lowerer.clang,lowerer.tu,lowerer.source,lowerer.source_context,
                                      selected_targets=(TARGET,),native_capture=wrong)
            header.write_text('// changed after cached observation\n')
            with self.assertRaises(IRError):
                capture_builtin_calls(lowerer.clang,lowerer.tu,lowerer.source,lowerer.source_context,selected_targets=(TARGET,))
        report,_=self.observe(root,before=substitutes)
        self.assertEqual(report['profiles'][0]['status'],'tool-error')

    def test_raw_receipt_seals_bind_full_json_query_context_and_descriptor(self):
        report, calls = self.observe(self.fixture())
        self.assertEqual(report['profiles'][0]['status'], 'extracted', report['profiles'][0].get('reason'))
        call, = calls
        for field in ('ast','source_context','input_fingerprint'):
            bad = copy.deepcopy(call.capture_receipt)
            bad['capture'][field] = {} if field != 'input_fingerprint' else '0'*64
            bad['capture']['fingerprint'] = digest({k:v for k,v in bad['capture'].items()if k!='fingerprint'})
            bad['fingerprint'] = digest({k:v for k,v in bad.items()if k!='fingerprint'})
            with self.subTest(field=field), self.assertRaises(IRError):
                validate_builtin_capture_receipt(bad, descriptor=call.descriptor)
        bad=copy.deepcopy(call.capture_receipt)
        bad['query']['raw_output']=bad['query']['raw_output'].replace('Implicit 998','Implicit 999')
        import hashlib
        bad['query']['receipt']['raw_output_sha256']=hashlib.sha256(bad['query']['raw_output'].encode()).hexdigest()
        bad['query']['receipt']['fingerprint']=digest({k:v for k,v in bad['query']['receipt'].items()if k!='fingerprint'})
        bad['fingerprint']=digest({k:v for k,v in bad.items()if k!='fingerprint'})
        with self.assertRaisesRegex(IRError,'numeric builtin identity'):
            validate_builtin_capture_receipt(bad,descriptor=call.descriptor)
        bad=copy.deepcopy(call.capture_receipt)
        def substitute(node):
            if not isinstance(node,dict):return
            if node.get('mangledName')==call.descriptor['callee']['mangling']:
                node['mangledName']='different-selected-native-endpoint'
            for child in node.get('inner',[]):substitute(child)
        substitute(bad['capture']['ast'])
        bad['capture']['fingerprint']=digest({k:v for k,v in bad['capture'].items()if k!='fingerprint'})
        bad['fingerprint']=digest({k:v for k,v in bad.items()if k!='fingerprint'})
        with self.assertRaisesRegex(IRError,'declaration join differs'):
            validate_builtin_capture_receipt(bad,descriptor=call.descriptor)
        for field in ('callee','result','parameters','source_context'):
            malformed=copy.deepcopy(call.descriptor);malformed[field]=None
            malformed['fingerprint']=digest({k:v for k,v in malformed.items()if k!='fingerprint'})
            with self.subTest(field=field),self.assertRaises(IRError):
                validate_builtin_call_descriptor(malformed)
        for field in ('raw_output','receipt'):
            bad = copy.deepcopy(call.capture_receipt)
            if field == 'raw_output':bad['query'][field] += 'unmatched raw bytes'
            else:bad['query'][field]['arguments'] = ['-std=c++26']
            bad['fingerprint'] = digest({k:v for k,v in bad.items()if k!='fingerprint'})
            with self.subTest(field=field), self.assertRaises(IRError):
                validate_builtin_capture_receipt(bad, descriptor=call.descriptor)

    def test_empty_selection_no_capture_and_table_implementation_invalidation(self):
        with patch.object(native_builtins.native,'capture_native_ast',side_effect=AssertionError('unexpected capture')):
            self.assertEqual(capture_builtin_calls(None,None,None,None,selected_targets=()),[])
        original = Path.read_bytes
        def replaced(path):
            value = original(path)
            return value+b'\n'if path==native_builtins._TABLE else value
        with patch.object(Path,'read_bytes',replaced), self.assertRaisesRegex(IRError,'table bytes differ'):
            builtin_producer_identity()
        before=builtin_producer_identity()
        helper=Path(native_builtins.__file__)
        def changed_helper(path):
            value=original(path)
            return value+b'\n# helper-byte mutation\n'if path==helper else value
        with patch.object(Path,'read_bytes',changed_helper):
            self.assertNotEqual(before,builtin_producer_identity())


if __name__ == '__main__':
    unittest.main()
