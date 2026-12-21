"""Original initial await receiver aliasing and canonical protocol source calls."""
import copy
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.asynchronous.await_source import lower_boundary_await
from cpp_contracts.asynchronous.frame_source import lower_factory_initialization, _nodes
from cpp_contracts.asynchronous.language import FrameLowerer, implementation_identity, NODE_RULES
from cpp_contracts.asynchronous.native_endpoints import capture_endpoints
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError, capture_native_ast, extract_ir
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import schema
from test_asynchronous import ENVIRONMENT, FIXTURES, run


# Each definition is selected by a real CAPI reference in the original fixture.
# The shared producer rejects missing/ambiguous IDs and binds instantiated USRs.
SELECTED=(
 'clang:09d8acfe43243aee48f030bd5e59dd91bc974c121da8217db07345d100f014ef',
 'clang:863384134bf972aac48fab80da91acaf2ceead315374d4e478a9760610cf861a',
 'clang:07e9479b72550b1a26d7ec591e1f75addd060f83fbe39f856fb15f856500ad73',
 'clang:2630236404d5fdcf442a338dfe6676ce7b7ed305da91ed8b49644d2420ade5b3',
 'clang:bca05febc5e73f94245f3177cc81b3640d6c0571e46af026ffe032fc95e36359',
 'clang:e06ef94a0956599ead0c54e0936fd1023a3987141d49522d5aef7c091a3e5239',
 'clang:c45b25caf27d6c1fc18b22b8118d06518aa15046253a36ae5731d8fc2536ab5e')


@unittest.skipUnless(os.environ.get('LIBCLANG_LIBRARY'),'pinned original Clang required')
class BoundarySourceTests(unittest.TestCase):
    def test_original_boundaries_use_one_awaiter_and_reject_receiver_substitution(self):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        temporary=None if retained else tempfile.TemporaryDirectory()
        if temporary:self.addCleanup(temporary.cleanup)
        root=Path(retained or temporary.name).resolve();root.mkdir(parents=True,exist_ok=True)
        (root/'unit.cc').write_bytes((FIXTURES/'src/coroutines.cc').read_bytes())
        (root/'compile_commands.json').write_text(json.dumps([{'directory':str(root),'file':'unit.cc',
            'arguments':['clang++','-c','unit.cc']}]))
        run('git','init','-q',str(root));run('git','-C',str(root),'add','.')
        run('git','-C',str(root),'-c','commit.gpgsign=false','-c','user.name=Await fixture',
            '-c','user.email=await@example.invalid','commit','-qm','Record original coroutine await source')
        captures=[];boundaries=[];factories=[];errors=[];negatives=[];testcase=self
        class Inspect(FrameLowerer):
            def lower(self,cursor):
                if not captures:
                    native=capture_native_ast(self.clang,self.tu,self.source,self.source_context)
                    captures.append((native,capture_endpoints(self.clang,self.tu,self.source,native)))
                if self.clang.string(self.clang.getCursorSpelling(cursor))=='suspend_with_owner':
                    try:
                        factory=lower_factory_initialization(self,cursor,*captures[0]);factories.append(factory)
                        for phase in ('initial','final'):
                            boundaries.append(lower_boundary_await(self,cursor,*captures[0],factory,phase))
                            changed=copy.deepcopy(captures[0][0])
                            joins={row['json_id']:row['target_id']for row in changed['declaration_joins']if row['status']=='joined'}
                            function=next(node for node in _nodes(changed['ast'])if node.get('kind')=='FunctionDecl'
                                and joins.get(node.get('id'))==factory['function']
                                and any(child.get('kind')=='CoroutineBodyStmt'for child in node.get('inner',[])))
                            body=next(child for child in function['inner']if child.get('kind')=='CoroutineBodyStmt')
                            await_=body['inner'][2 if phase=='initial'else 3]
                            while await_.get('kind')=='ExprWithCleanups':await_=await_['inner'][0]
                            ready=next(node for node in _nodes(await_['inner'][2])if node.get('kind')=='MemberExpr')
                            storage=next(node for node in _nodes(ready)if node.get('kind')=='MaterializeTemporaryExpr')
                            storage['id']='0xdeadbeef'
                            changed['fingerprint']=digest({k:v for k,v in changed.items()if k!='fingerprint'})
                            endpoint=copy.deepcopy(captures[0][1]);endpoint['native_capture']=changed['fingerprint']
                            endpoint['fingerprint']=digest({k:v for k,v in endpoint.items()if k!='fingerprint'})
                            replaced=copy.deepcopy(factory);replaced['native_capture']=changed['fingerprint'];replaced['endpoints']=endpoint['fingerprint']
                            replaced['fingerprint']=digest({k:v for k,v in replaced.items()if k!='fingerprint'})
                            with testcase.assertRaisesRegex(IRError,'exact single materialized awaiter'):
                                lower_boundary_await(self,cursor,changed,endpoint,replaced,phase)
                            negatives.append({'phase':phase,'substitution':'different materialized receiver','rejected':True})
                    except Exception as error:
                        errors.append(type(error).__name__+': '+str(error));raise
                self.fail(cursor,'boundary source decomposition only; persistent execution is not admitted')
        class Extension:
            Lowerer=Inspect;semantics=schema.SEMANTICS;schema_version=schema.SCHEMA_VERSION
            validate=staticmethod(schema.validate)
            @staticmethod
            def implementation_identity():
                value={'language':implementation_identity(),'test':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
                return {**value,'fingerprint':digest(value)}
        ir=extract_ir(root,root/'compile_commands.json',ENVIRONMENT/'profiles.json',ENVIRONMENT/'toolchain.lock.json',
            selected_profiles=['c++23-dev'],extension=Extension,selected_definitions=SELECTED)
        for name,value in [('ir',ir),('factories',factories),('boundaries',boundaries),('errors',errors),('negatives',negatives)]:
            (root/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')
        if captures:
            for name,value in zip(('native','endpoints'),captures[0]):(root/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')
        self.assertFalse(errors,errors)
        self.assertEqual(len(boundaries),2)
        self.assertEqual(len(negatives),2)
        self.assertEqual({boundary['phase']for boundary in boundaries},{'initial','final'})
        for boundary in boundaries:
            self.assertEqual(boundary['proof_status'],'unproved')
            self.assertEqual(boundary['construction']['variable']['id'],boundary['storage'])
            self.assertEqual(boundary['construction']['invocation']['mode'],'prvalue-call')
            for role,call in boundary['calls'].items():
                self.assertEqual(call['arguments'][0]['op'],'record-reference',role)
                self.assertEqual(call['arguments'][0]['variable'],boundary['storage'],role)
            nodes=[node for value in [boundary['construction'],*boundary['calls'].values()]for node in walk_nodes(value)]
            for node in nodes:
                schema.validate_node_descriptors(node,type_validator=schema.validate_type);schema.validate_type(node['type'])
                rule=next((rule for rule in NODE_RULES if rule.operation==node['op']),None)
                if rule is not None:rule.validate(node,function=None,role='expression')
            self.assertEqual(len({node['id']for node in nodes}),len(nodes))
            self.assertEqual(sum(node['op']=='construct'for node in nodes),1)
            self.assertTrue(any(node['op']=='coro-primitive'and node['operation']=='current-frame'for node in nodes))



if __name__=='__main__':unittest.main()
