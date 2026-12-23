"""Strict native endpoint transport and actual source integration tests."""
import copy
import unittest

from cpp_contracts.asynchronous.native_endpoints import EndpointError, _Buffers, join_output


class EndpointTransportTests(unittest.TestCase):
    """Small transport examples exercise rejection, not C++ proof evidence."""
    def setUp(self):
        self.buffers = _Buffers('/source', '/source', {'unit.cc': b'a\nb\nc\nd\n'})
        self.declarations = [
            {'id': 'owner', 'kind': 'FunctionDecl', 'extent': {'begin': {'file': 'unit.cc', 'offset': 0}},
             'signature': 'void ()', 'canonical_signature': 'void ()'},
            {'id': 'selected-int', 'kind': 'CXXConstructor', 'extent': {'begin': {'file': 'unit.cc', 'offset': 2}},
             'signature': 'void (int)', 'canonical_signature': 'void (int)'},
            {'id': 'other-unsigned', 'kind': 'CXXConstructor', 'extent': {'begin': {'file': 'unit.cc', 'offset': 6}},
             'signature': 'void (unsigned int)', 'canonical_signature': 'void (unsigned int)'},
        ]
        expression = {'id': 'json-expr', 'kind': 'CXXConstructExpr', 'type': {'qualType': 'Widget'}}
        point = {'file': 'unit.cc', 'offset': 4}
        self.native = {'ast': {'kind': 'TranslationUnitDecl', 'inner': [
            {'id': 'json-owner', 'kind': 'FunctionDecl', 'inner': [expression, copy.deepcopy(expression)]}]},
            'source_locations': [{'json_id': 'json-expr', 'kind': 'CXXConstructExpr',
                'range': {side: {'spelling': point, 'expansion': point} for side in ('begin', 'end')}}],
            'declaration_joins': [{'json_id': 'json-owner', 'status': 'joined', 'target_id': 'owner'}]}
        self.diag = '\n'.join('/source/unit.cc:' + str(line) + ':1: note: "' + label + '" binds here'
                              for label, line in [('callee', 2), ('expression', 3), ('owner', 1)])
        self.dump = '''Binding for "callee":
CXXConstructorDecl 0x123 </source/unit.cc:2:1> used Widget 'void (int)'

Binding for "expression":
CXXConstructExpr 0x456 </source/unit.cc:3:1> 'Widget' 'void (int)'

Binding for "owner":
FunctionDecl 0x789 </source/unit.cc:1:1, line:4:1> owner 'void ()'
'''

    def raw(self, diagnostic=None, dump=None, repeat=1):
        def section(body):
            return ''.join('\nMatch #' + str(i + 1) + ':\n\n' + body + '\n' for i in range(repeat)) + str(repeat) + (' match.\n' if repeat == 1 else ' matches.\n')
        return (section(self.diag if diagnostic is None else diagnostic) + section(self.dump if dump is None else dump)).encode()

    def join(self, raw=None, native=None, declarations=None):
        return join_output(self.raw() if raw is None else raw, self.native if native is None else native,
                           self.declarations if declarations is None else declarations, self.buffers)

    def test_selected_edge_and_repeated_opaque_object_deduplication(self):
        result = self.join(self.raw(repeat=2))
        self.assertEqual(result['raw_matches'], 2)
        self.assertEqual(len(result['endpoints']), 1)
        self.assertEqual(result['endpoints'][0]['constructor'], 'selected-int')
        self.assertNotIn('0x456', str(result['endpoints']))
        self.assertEqual(self.join(self.raw(dump=self.dump.replace('0x456', '0xabcdef'))), self.join())

    def test_missing_or_ambiguous_canonical_declaration_is_never_guessed(self):
        result = self.join(self.raw(dump=self.dump.replace("'void (int)'", "'void (double)'")))
        self.assertIsNone(result['endpoints'][0]['constructor'])
        self.assertEqual(result['endpoints'][0]['status'], 'unresolved')
        ambiguous = self.declarations + [{**self.declarations[1], 'id': 'different-canonical'}]
        with self.assertRaisesRegex(EndpointError, 'ambiguous canonical'):
            self.join(declarations=ambiguous)

    def test_distinct_underlying_objects_cannot_collapse_to_one_json_anchor(self):
        raw = self.raw(repeat=2)
        pos = raw.rfind(b'CXXConstructExpr 0x456')
        raw = raw[:pos] + raw[pos:].replace(b'0x456', b'0x987', 1)
        with self.assertRaisesRegex(EndpointError, 'distinct native expressions'):
            self.join(raw)
        ambiguous = copy.deepcopy(self.native)
        extra = copy.deepcopy(ambiguous['ast']['inner'][0]['inner'][0]); extra['id'] = 'json-other'
        ambiguous['ast']['inner'][0]['inner'].append(extra)
        extra_loc = copy.deepcopy(ambiguous['source_locations'][0]); extra_loc['json_id'] = 'json-other'
        ambiguous['source_locations'].append(extra_loc)
        with self.assertRaisesRegex(EndpointError, 'no unique owner'):
            self.join(native=ambiguous)

    def test_macro_frames_wrong_types_and_wrong_sources_fail_closed(self):
        values = [self.raw(diagnostic=self.diag + '\n/source/unit.cc:4:1: note: expanded from here'),
                  self.raw(dump=self.dump.replace("'Widget' 'void (int)'", "'Other' 'void (int)'")),
                  self.raw(diagnostic=self.diag.replace('/source/unit.cc:3:1', '/unfrozen.cc:3:1')),
                  self.raw(dump=self.dump.replace('CXXConstructorDecl', 'FunctionDecl'))]
        for raw in values:
            with self.subTest(raw=raw), self.assertRaises(EndpointError): self.join(raw)

    def test_incomplete_or_unexpected_transport_is_rejected(self):
        values = [self.raw()[:-10], self.raw() + b'unexpected\n', self.raw().replace(b'Match #1:', b'Match #2:', 1),
                  self.raw() + b'\x1b', self.raw(diagnostic=self.diag + '\n' + self.diag.splitlines()[0]),
                  self.raw(dump=self.dump + '\nBinding for "extra":\nFunctionDecl 0x77 x\n')]
        for raw in values:
            with self.subTest(raw=raw), self.assertRaises(EndpointError): self.join(raw)




# Real native tests are separate from manufactured transport examples above.
# They do not count as executed when the installed producer API is unavailable.
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
from cpp_contracts.ir import extract_ir, capture_native_ast
from cpp_contracts.lifetime import schema as lifetime_schema
from cpp_contracts.lifetime.lower import LifetimeLowerer
from cpp_contracts.inventory.extract import digest
from cpp_contracts.asynchronous.native_endpoints import capture_endpoints, _binding
from cpp_contracts.asynchronous.frame_source import lower_frame_prefix
from cpp_contracts.asynchronous.intrinsics import CompilerBuiltins
from test_asynchronous import ENVIRONMENT, FIXTURES, run
try:
    from cpp_contracts.inventory import capture_query as _installed_capture_query
except ImportError:
    _installed_capture_query = None


@unittest.skipUnless(_installed_capture_query is not None and os.environ.get('LIBCLANG_LIBRARY'),
                     'installed shared capture_query and pinned libclang required')
class ActualEndpointTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            cls.artifacts = Path(retained).resolve(); cls.artifacts.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory(); cls.addClassCleanup(cls.temporary.cleanup)
            cls.artifacts = Path(cls.temporary.name)

    def capture(self, name, *, selected_definitions=()):
        root = self.artifacts / name; root.mkdir()
        source = FIXTURES / ('src/coroutines.cc' if name.startswith('coroutines') else 'endpoints/' + name + '.cc')
        (root/'unit.cc').write_bytes(source.read_bytes())
        (root/'compile_commands.json').write_text(json.dumps([{'directory':str(root),'file':'unit.cc',
            'arguments':['clang++','-c','unit.cc']}]))
        run('git','init','-q',str(root)); run('git','-C',str(root),'add','.')
        run('git','-C',str(root),'-c','commit.gpgsign=false','-c','user.name=Endpoint fixture',
            '-c','user.email=endpoint@example.invalid','commit','-qm','Record actual native endpoint source')
        captures, failures, prefixes, builtins, alignments, compilers, builtin_negatives = [], [], [], [], [], [], []
        testcase=self
        class Capturing(LifetimeLowerer):
            def lower(self, cursor):
                if not captures:
                    native = capture_native_ast(self.clang,self.tu,self.source,self.source_context)
                    try:
                        endpoint = capture_endpoints(self.clang,self.tu,self.source,native)
                    except EndpointError as error:
                        (root/'failed-native.json').write_text(json.dumps(native,indent=2)+'\n')
                        if hasattr(error,'transaction'):
                            (root/'failed-query.txt').write_bytes(error.transaction['raw_output'])
                            (root/'failed-query-receipt.json').write_text(json.dumps(error.transaction['receipt'],indent=2)+'\n')
                        failures.append(str(error)); raise
                    captures.append((native,endpoint))
                if name.startswith('coroutines'):
                    if not compilers:
                        compilers.append(CompilerBuiltins(self.clang,self.tu,self.source,captures[0][0]))
                    compiler = compilers[0]
                    pending = [cursor]
                    while pending:
                        current = pending.pop()
                        primitive = compiler.classify(current,owner=cursor)
                        if primitive is not None:
                            builtins.append(primitive)
                            if not builtin_negatives:
                                altered=copy.deepcopy(captures[0][0])
                                pending_json=[altered['ast']]
                                while pending_json:
                                    declaration=pending_json.pop()
                                    if declaration.get('kind')=='FunctionDecl' and declaration.get('name')==primitive['name']:
                                        declaration['inner']=[child for child in declaration.get('inner',[]) if child.get('kind')!='BuiltinAttr']
                                    pending_json.extend(declaration.get('inner',[]))
                                altered['fingerprint']=digest({k:v for k,v in altered.items() if k!='fingerprint'})
                                rejected=CompilerBuiltins(self.clang,self.tu,self.source,altered)
                                with testcase.assertRaisesRegex(EndpointError.__bases__[0],'BuiltinAttr'):
                                    rejected.classify(current,owner=cursor)
                                builtin_negatives.append(primitive['operation'])
                        if self.entry.get('selected_definition') and self.clang.kind(current)=='UnaryExpr':
                            alignments.append(compiler.alignment(current,owner=cursor))
                        pending.extend(self.clang.children(current))
                if self.clang.string(self.clang.getCursorSpelling(cursor)) in {"suspend_with_owner", "suspend_with_temporary"}:
                    try:
                        prefixes.append(lower_frame_prefix(self,cursor,*captures[0]))
                    except Exception as error:
                        failures.append("frame prefix: " + type(error).__name__ + ": " + str(error)); raise
                return super().lower(cursor)
        def identity():
            value={'base':lifetime_schema.implementation_identity(),
                   'test_file':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
            return {**value,'fingerprint':digest(value)}
        class Extension:
            Lowerer=Capturing; semantics=lifetime_schema.SEMANTICS; schema_version=lifetime_schema.SCHEMA_VERSION
            implementation_identity=staticmethod(identity); validate=staticmethod(lifetime_schema.validate)
        ir=extract_ir(root,root/'compile_commands.json',ENVIRONMENT/'profiles.json',ENVIRONMENT/'toolchain.lock.json',
                      selected_profiles=['c++23-debug'],extension=Extension,selected_definitions=selected_definitions)
        if failures:
            raise EndpointError(failures[0])
        self.assertEqual(len(captures),1,ir)
        native,endpoint=captures[0]
        # Rehashed substitutions still fail exact producer/source/consumer binding.
        import base64
        original={"raw_output":base64.b64decode(endpoint["query"]["raw_base64"]),"receipt":endpoint["query"]["receipt"]}
        mutations=[lambda r:r.__setitem__("backend_fingerprint","0"*64),
                   lambda r:r.__setitem__("source","different.cc"),
                   lambda r:r["transport"]["caller"]["implementation"].__setitem__("path","/different/consumer.py"),
                   lambda r:r["transport"]["caller"]["implementation"].__setitem__("sha256","0"*64),
                   lambda r:r["dependencies"][0].__setitem__("sha256","0"*64)]
        for mutate in mutations:
            changed=copy.deepcopy(original);mutate(changed["receipt"])
            changed["receipt"]["fingerprint"]=digest({k:v for k,v in changed["receipt"].items() if k!="fingerprint"})
            with self.assertRaises(EndpointError):_binding(changed,native,root)
        (root/'native.json').write_text(json.dumps(native,indent=2)+'\n')
        (root/'endpoints.json').write_text(json.dumps(endpoint,indent=2)+'\n')
        (root/'ir.json').write_text(json.dumps(ir,indent=2)+'\n')
        (root/'builtins.json').write_text(json.dumps(builtins,indent=2)+'\n')
        (root/'alignments.json').write_text(json.dumps(alignments,indent=2)+'\n')
        self.builtins,self.alignments=builtins,alignments
        (root/'prefixes.json').write_text(json.dumps(prefixes,indent=2)+'\n')
        if name.startswith("coroutines"):
            selected=next(profile for profile in ir["profiles"] if profile["id"]=="c++23-debug")
            self.assertEqual(selected["status"],"extracted",selected)
            functions={item["id"]:item for item in selected["functions"]}
            for prefix in prefixes:
                for target in (prefix["promise"]["invocation"]["target"],prefix["promise"]["cleanup"]["invocation"]["target"]):
                    self.assertEqual(functions[target]["closure_status"],"extracted",functions[target])
                    self.assertTrue(functions[target]["body"])
                self.assertEqual(functions[prefix["function"]]["extraction_status"],"unsupported")
            self.assertEqual(len(prefixes),2)
            self.prefixes=prefixes
        return native,endpoint

    def test_overloaded_defaulted_and_implicit_selected_constructor_edges(self):
        native,endpoint=self.capture('constructors')
        declarations={item['id']:item for item in endpoint['declarations']}
        owners={item['id']:item['name'] for item in endpoint['declarations']}
        by_owner={owners[row['owner_id']]:row for row in endpoint['endpoints']}
        for name,signature in [('choose_unsigned','void (unsigned int)'),('choose_bool','void (bool)')]:
            row=by_owner[name]; self.assertEqual(row['status'],'joined')
            self.assertEqual(declarations[row['constructor']]['signature'],signature)
            self.assertFalse(declarations[row['constructor']]['deleted'])
        defaulted=by_owner['choose_defaulted']
        self.assertTrue(declarations[defaulted['constructor']]['defaulted'])
        self.assertEqual(by_owner['implicit_copy']['status'],'unresolved')
        self.assertEqual(endpoint['proof_status'],'unproved')

    def test_hidden_promise_awaiters_and_repeated_opaque_references(self):
        native,endpoint=self.capture('coroutines')
        functions={item['id']:item for item in endpoint['declarations']}
        for name in ['suspend_with_owner','suspend_with_temporary']:
            owner=next(item['id'] for item in endpoint['declarations'] if item['name']==name)
            rows=[row for row in endpoint['endpoints'] if row['owner_id']==owner]
            self.assertTrue(rows)
            promise=[row for row in rows if row['range']['begin']=={key:functions[owner]['location'][key] for key in ('file','offset')}]
            self.assertEqual(len(promise),1)
            self.assertEqual(functions[promise[0]['constructor']]['name'],'promise_type')
        for prefix in self.prefixes:
            self.assertEqual(prefix["proof_status"],"unproved")
            from cpp_contracts.ir.schema import walk_nodes
            for top in prefix["copies"]+[prefix["promise"]]:
                for node in walk_nodes(top):
                    lifetime_schema.validate_node_descriptors(node,type_validator=lifetime_schema.validate_type)
                    lifetime_schema.validate_type(node["type"])

            self.assertEqual(len(prefix["copies"]),len(prefix["parameters"]))
            self.assertEqual(len({item["frame_copy"] for item in prefix["parameter_substitutions"]}),len(prefix["copies"]))
            self.assertEqual(prefix["promise"]["invocation"]["target"],next(row["constructor"] for row in endpoint["endpoints"] if row["owner_id"]==prefix["function"] and row["constructor"]==prefix["promise"]["invocation"]["target"]))
            self.assertEqual(functions[prefix["promise"]["cleanup"]["invocation"]["target"]]["kind"],"CXXDestructor")
        self.assertGreater(endpoint['raw_matches'],len(endpoint['endpoints']))
        self.assertEqual(len({row['json_id'] for row in endpoint['endpoints']}),len(endpoint['endpoints']))

    def test_explicit_supporting_definition_has_original_native_join(self):
        selected='clang:09d8acfe43243aee48f030bd5e59dd91bc974c121da8217db07345d100f014ef'
        native,endpoint=self.capture('coroutines-selected',selected_definitions=(selected,))
        self.assertEqual([item['id'] for item in native['supporting_definitions']],[selected])
        self.assertTrue(any(row['owner_id']==selected for row in endpoint['endpoints']))
        self.assertEqual(native['supporting_definitions'][0]['definition_buffer']['path'],'/usr/include/c++/16/coroutine')
        self.assertTrue(native['supporting_definitions'][0]['selected_usr'])
        self.assertTrue({'promise','current-frame','allocation-size','allocation-address'} <= {item['operation'] for item in self.builtins})
        self.assertTrue(self.alignments)
        self.assertEqual({item['value'] for item in self.alignments},{1})

    def test_macro_source_stack_is_explicitly_rejected(self):
        with self.assertRaisesRegex(EndpointError,'source stack|nonmacro|unique owner'):
            self.capture('macros')


if __name__ == "__main__":
    unittest.main()
