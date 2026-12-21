"""Original hidden factory source initialization, without a frame-proof verdict."""
import copy
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.asynchronous.frame_source import lower_factory_initialization
from cpp_contracts.asynchronous.language import FrameLowerer, implementation_identity
from cpp_contracts.asynchronous.native_endpoints import capture_endpoints
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError, capture_native_ast, extract_ir
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import schema
from test_asynchronous import ENVIRONMENT, FIXTURES, run


@unittest.skipUnless(os.environ.get('LIBCLANG_LIBRARY'), 'pinned original Clang required')
class FactorySourceTests(unittest.TestCase):
    def test_actual_factory_result_retains_promise_and_same_caller_destination(self):
        retained = os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        temporary = None if retained else tempfile.TemporaryDirectory()
        if temporary:self.addCleanup(temporary.cleanup)
        root = Path(retained or temporary.name).resolve();root.mkdir(parents=True, exist_ok=True)
        unit = root/'unit.cc';unit.write_bytes((FIXTURES/'src/coroutines.cc').read_bytes())
        (root/'compile_commands.json').write_text(json.dumps([{'directory':str(root),'file':'unit.cc',
            'arguments':['clang++','-c','unit.cc']}]))
        run('git','init','-q',str(root));run('git','-C',str(root),'add','.')
        run('git','-C',str(root),'-c','commit.gpgsign=false','-c','user.name=Factory fixture',
            '-c','user.email=factory@example.invalid','commit','-qm','Record original coroutine factory source')
        captures=[];factories=[];negatives=[];testcase=self
        class Inspect(FrameLowerer):
            def lower(self,cursor):
                if not captures:
                    native=capture_native_ast(self.clang,self.tu,self.source,self.source_context)
                    captures.append((native,capture_endpoints(self.clang,self.tu,self.source,native)))
                if self.clang.string(self.clang.getCursorSpelling(cursor)) in {'suspend_with_owner','suspend_with_temporary'}:
                    native,endpoints=captures[0]
                    value=lower_factory_initialization(self,cursor,native,endpoints)
                    factories.append(value)
                    # Rehashed local metadata is not authority to substitute a
                    # different receiver, result occurrence, or canonical callee.
                    for mutation in ('promise-receiver','return-occurrence','callee-join'):
                        changed=copy.deepcopy(native)
                        joins={row['json_id']:row['target_id']for row in changed['declaration_joins']if row['status']=='joined'}
                        def visit(node):
                            if (node.get('kind')=='FunctionDecl' and joins.get(node.get('id'))==value['function']
                                    and any(child.get('kind')=='CoroutineBodyStmt'for child in node.get('inner',[]))):
                                body=next(child for child in node['inner']if child.get('kind')=='CoroutineBodyStmt')
                                result=body['inner'][9]
                                while result.get('kind')in{'CXXBindTemporaryExpr','ExprWithCleanups'}:result=result['inner'][0]
                                if mutation=='promise-receiver':result['inner'][0]['inner'][0]['referencedDecl']['id']='different-object'
                                elif mutation=='return-occurrence':body['inner'][10]['inner'][0]['id']='different-occurrence'
                                else:
                                    declaration=result['inner'][0]['referencedMemberDecl']
                                    for row in changed['declaration_joins']:
                                        if row['json_id']==declaration:row['target_id']='clang:'+'0'*64
                            for child in node.get('inner',[]):visit(child)
                        visit(changed['ast'])
                        changed['fingerprint']=digest({k:v for k,v in changed.items()if k!='fingerprint'})
                        changed_endpoints=copy.deepcopy(endpoints);changed_endpoints['native_capture']=changed['fingerprint']
                        changed_endpoints['fingerprint']=digest({k:v for k,v in changed_endpoints.items()if k!='fingerprint'})
                        with testcase.assertRaises(IRError):lower_factory_initialization(self,cursor,changed,changed_endpoints)
                        negatives.append({'function':value['function'],'mutation':mutation,'rejected':True})
                self.fail(cursor,'factory source decomposition only; persistent frame execution is not admitted')
        class Extension:
            Lowerer=Inspect;semantics=schema.SEMANTICS;schema_version=schema.SCHEMA_VERSION
            validate=staticmethod(schema.validate)
            @staticmethod
            def implementation_identity():
                value={'language':implementation_identity(),'test':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
                return {**value,'fingerprint':digest(value)}
        ir=extract_ir(root,root/'compile_commands.json',ENVIRONMENT/'profiles.json',ENVIRONMENT/'toolchain.lock.json',
            selected_profiles=['c++23-dev'],extension=Extension,
            selected_definitions=('clang:09d8acfe43243aee48f030bd5e59dd91bc974c121da8217db07345d100f014ef',))
        self.assertEqual(len(factories),2,ir)
        self.assertEqual(len(negatives),6)
        for factory in factories:
            self.assertEqual(factory['proof_status'],'unproved')
            self.assertTrue(factory['entry_status'].startswith('unsupported;'))
            self.assertEqual(factory['retained_objects'],[node['variable']['id']for node in factory['copies']]+[factory['promise_binding']])
            top=[*factory['copies'],factory['promise'],factory['return_statement']]
            nodes=[node for body in top for node in walk_nodes(body)]
            for node in nodes:
                schema.validate_node_descriptors(node,type_validator=schema.validate_type)
                schema.validate_type(node['type'])
            self.assertEqual(len({node['id']for node in nodes}),len(nodes))
            returned=next(node for node in nodes if node['op']=='record-return')
            initializer=returned['initializer']
            self.assertEqual(initializer['receiver']['op'],'record-result')
            self.assertEqual(initializer['prvalue']['elision'],'mandatory-same-record-prvalue')
            self.assertEqual(initializer['invocation']['target'],factory['result_callee'])
            self.assertEqual(initializer['invocation']['arguments'][0]['variable'],factory['promise_binding'])
        for name,value in [('ir',ir),('native',captures[0][0]),('endpoints',captures[0][1]),('factories',factories),('negatives',negatives)]:
            (root/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')


if __name__=='__main__':unittest.main()
