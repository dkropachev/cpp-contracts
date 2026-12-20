"""Actual user awaits and compiler-generated parameter-copy bindings."""
import copy
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
from cpp_contracts.asynchronous.await_source import lower_user_await
from cpp_contracts.asynchronous.allocation_source import lower_frame_allocation
from cpp_contracts.asynchronous.capture import coroutine_body
from cpp_contracts.asynchronous.frame_source import lower_factory_initialization, bind_frame_parameters
from cpp_contracts.asynchronous.language import FrameLowerer, implementation_identity, NODE_RULES
from cpp_contracts.asynchronous.native_endpoints import capture_endpoints
from cpp_contracts.asynchronous.source_regions import lower_source_regions
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError, capture_native_ast, extract_ir
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import schema
from test_asynchronous import ENVIRONMENT, FIXTURES, run
from test_async_boundary_source import SELECTED


@unittest.skipUnless(os.environ.get('LIBCLANG_LIBRARY'),'pinned original Clang required')
class UserFrameSourceTests(unittest.TestCase):
    def test_real_global_replacement_does_not_acquire_default_allocation_semantics(self):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        temporary=None if retained else tempfile.TemporaryDirectory()
        if temporary:self.addCleanup(temporary.cleanup)
        root=Path(retained or temporary.name).resolve()/'replacement';root.mkdir(parents=True)
        (root/'unit.cc').write_bytes((FIXTURES/'src/coroutines.cc').read_bytes()+b'\n'
            b'void* operator new(__SIZE_TYPE__) { throw 7u; }\n'
            b'void operator delete(void*, __SIZE_TYPE__) noexcept {}\n')
        (root/'compile_commands.json').write_text(json.dumps([{'directory':str(root),'file':'unit.cc',
            'arguments':['clang++','-c','unit.cc']}]))
        run('git','init','-q',str(root));run('git','-C',str(root),'add','.')
        run('git','-C',str(root),'-c','commit.gpgsign=false','-c','user.name=Replacement frame fixture',
            '-c','user.email=frame@example.invalid','commit','-qm','Record actual source allocator replacement')
        captures=[];rejected=[];testcase=self
        class Inspect(FrameLowerer):
            def lower(self,cursor):
                if self.clang.string(self.clang.getCursorSpelling(cursor))in{'suspend_with_owner','suspend_with_temporary'}:
                    if not captures:
                        native=capture_native_ast(self.clang,self.tu,self.source,self.source_context)
                        captures.append((native,capture_endpoints(self.clang,self.tu,self.source,native)))
                    factory=lower_factory_initialization(self,cursor,*captures[0])
                    testcase.assertTrue(self.allocation_replacements)
                    with testcase.assertRaisesRegex(IRError,'replacement allocation'):
                        lower_frame_allocation(self,cursor,captures[0][0],factory)
                    rejected.append(factory['function'])
                self.fail(cursor,'replacement source capture only; no default allocator summary')
        class Extension:
            Lowerer=Inspect;semantics=schema.SEMANTICS;schema_version=schema.SCHEMA_VERSION
            validate=staticmethod(schema.validate)
            @staticmethod
            def implementation_identity():
                value={'language':implementation_identity(),'test':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
                return {**value,'fingerprint':digest(value)}
        ir=extract_ir(root,root/'compile_commands.json',ENVIRONMENT/'profiles.json',ENVIRONMENT/'toolchain.lock.json',
            selected_profiles=['c++23-dev'],extension=Extension,selected_definitions=SELECTED)
        (root/'ir.json').write_text(json.dumps(ir,indent=2)+'\n')
        (root/'rejected.json').write_text(json.dumps(rejected,indent=2)+'\n')
        if captures:
            for name,value in zip(('native','endpoints'),captures[0]):(root/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')
        self.assertEqual(len(rejected),2)

    def test_actual_scalar_frame_copies_feed_guard_and_single_user_awaiter(self):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        temporary=None if retained else tempfile.TemporaryDirectory()
        if temporary:self.addCleanup(temporary.cleanup)
        root=Path(retained or temporary.name).resolve();root.mkdir(parents=True,exist_ok=True)
        (root/'unit.cc').write_bytes((FIXTURES/'src/coroutines.cc').read_bytes())
        (root/'compile_commands.json').write_text(json.dumps([{'directory':str(root),'file':'unit.cc',
            'arguments':['clang++','-c','unit.cc']}]))
        run('git','init','-q',str(root));run('git','-C',str(root),'add','.')
        run('git','-C',str(root),'-c','commit.gpgsign=false','-c','user.name=User frame fixture',
            '-c','user.email=frame@example.invalid','commit','-qm','Record original user frame source')
        captures=[];plans=[];errors=[];negatives=[];testcase=self
        class Inspect(FrameLowerer):
            def lower(self,cursor):
                if not captures:
                    native=capture_native_ast(self.clang,self.tu,self.source,self.source_context)
                    captures.append((native,capture_endpoints(self.clang,self.tu,self.source,native)))
                name=self.clang.string(self.clang.getCursorSpelling(cursor))
                if name in{'suspend_with_owner','suspend_with_temporary'}:
                    try:
                        factory=lower_factory_initialization(self,cursor,*captures[0])
                        binding=bind_frame_parameters(self,cursor,captures[0][0],factory)
                        changed=copy.deepcopy(factory)
                        changed['parameter_substitutions'][0]['native_parameter']='0xforeign'
                        changed['fingerprint']=digest({k:v for k,v in changed.items()if k!='fingerprint'})
                        with testcase.assertRaisesRegex(IRError,'exact source copy'):
                            bind_frame_parameters(self,cursor,captures[0][0],changed)
                        negatives.append({'function':factory['function'],
                            'mutation':'rehashed original-to-copy substitution','rejected':True})
                        regions=lower_source_regions(self,cursor,*captures[0],factory)
                        before_replacements=self.allocation_replacements
                        self.allocation_replacements=True
                        try:
                            with testcase.assertRaisesRegex(IRError,'replacement allocation'):
                                lower_frame_allocation(self,cursor,captures[0][0],factory)
                        finally:self.allocation_replacements=before_replacements
                        negatives.append({'function':factory['function'],
                            'mutation':'replacement allocator declared','rejected':True})
                        guard,await_,returned=regions['body']['regions']
                        testcase.assertEqual([row['kind']for row in regions['body']['regions']],
                            ['ordinary','await','co-return'])
                        plans.append({'name':name,'factory':factory,'parameters':binding,
                            'prefix':guard['statement'],'await':await_['await'],'regions':regions})
                    except Exception as error:errors.append(type(error).__name__+': '+str(error));raise
                self.fail(cursor,'user frame source operations only; persistent execution is not admitted')
        class Extension:
            Lowerer=Inspect;semantics=schema.SEMANTICS;schema_version=schema.SCHEMA_VERSION
            validate=staticmethod(schema.validate)
            @staticmethod
            def implementation_identity():
                value={'language':implementation_identity(),'test':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
                return {**value,'fingerprint':digest(value)}
        ir=extract_ir(root,root/'compile_commands.json',ENVIRONMENT/'profiles.json',ENVIRONMENT/'toolchain.lock.json',
            selected_profiles=['c++23-dev'],extension=Extension,selected_definitions=SELECTED)
        for name,value in [('ir',ir),('plans',plans),('errors',errors),('negatives',negatives)]:
            (root/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')
        if captures:
            for name,value in zip(('native','endpoints'),captures[0]):(root/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')
        self.assertFalse(errors,errors);self.assertEqual(len(plans),2)
        self.assertEqual(len(negatives),4)
        for plan in plans:
            copy_ids={row['variable']['id']for row in plan['factory']['copies']}
            original_ids={row['id']for row in plan['factory']['parameters']}
            self.assertTrue(copy_ids.isdisjoint(original_ids))
            self.assertTrue(all(row['bound_uses']for row in plan['parameters']['bindings']))
            nodes=[node for top in [plan['prefix'],plan['await']['construction'],*plan['await']['calls'].values()]
                   for node in walk_nodes(top)]
            loads={node['place']['variable']for node in nodes if node['op']=='load'and node['place']['op']=='variable'}
            self.assertTrue(copy_ids<=loads,(copy_ids,loads));self.assertTrue(original_ids.isdisjoint(loads))
            for node in nodes:
                schema.validate_node_descriptors(node,type_validator=schema.validate_type);schema.validate_type(node['type'])
                rule=next((rule for rule in NODE_RULES if rule.operation==node['op']),None)
                if rule:rule.validate(node,function=None,role='expression')
            self.assertEqual(len({node['id']for node in nodes}),len(nodes))
            for call in plan['await']['calls'].values():
                self.assertEqual(call['arguments'][0]['variable'],plan['await']['storage'])
            mode=plan['await']['construction']['invocation']['mode']
            self.assertEqual(mode,'aggregate'if plan['name']=='suspend_with_owner'else'constructor')
            self.assertEqual(plan['await']['proof_status'],'unproved')
            regions=plan['regions']
            self.assertEqual(regions['allocation']['size']['operation'],'allocation-size')
            self.assertEqual(regions['allocation']['free']['operation'],'allocation-address')
            self.assertEqual(regions['allocation']['frame']['operation'],'current-frame')
            self.assertEqual(regions['allocation']['byte_size'],'not inferred')
            self.assertFalse(regions['allocation']['allocation_replacements'])
            self.assertEqual(regions['initial']['phase'],'initial')
            self.assertEqual(regions['final']['phase'],'final')
            for invocation in [regions['exception_handler'],regions['fallthrough'],
                               regions['body']['regions'][-1]['invocation']]:
                self.assertEqual(invocation['op'],'call')
                self.assertEqual(invocation['arguments'][0]['variable'],plan['factory']['promise_binding'])
                self.assertEqual(invocation['type'],{'kind':'void'})
            self.assertEqual(regions['fallthrough']['target'],regions['body']['regions'][-1]['invocation']['target'])


if __name__=='__main__':unittest.main()
