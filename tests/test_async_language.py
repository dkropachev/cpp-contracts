"""Actual Clang primitive lowering, common validation and checked refusal."""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.asynchronous.language import (FrameExtension, FrameReify, component_adapter,
    frame_implementation, validate)
from cpp_contracts.ir import extract_ir, IRError
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime import schema
from test_asynchronous import ENVIRONMENT, FIXTURES, run


@unittest.skipUnless(os.environ.get('LIBCLANG_LIBRARY'), 'accepted native capture and Clang required')
class PrimitiveSourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            cls.artifacts=Path(retained).resolve();cls.artifacts.mkdir(parents=True,exist_ok=False)
        else:
            cls.temporary=tempfile.TemporaryDirectory();cls.addClassCleanup(cls.temporary.cleanup)
            cls.artifacts=Path(cls.temporary.name)
        source=cls.artifacts/'source';source.mkdir()
        shutil.copyfile(FIXTURES/'endpoints/primitives.cc',source/'unit.cc')
        (source/'compile_commands.json').write_text(json.dumps([{'directory':str(source),'file':'unit.cc',
            'arguments':['clang++','-c','unit.cc']}]))
        run('git','init','-q',str(source));run('git','-C',str(source),'add','.')
        run('git','-C',str(source),'-c','user.name=Primitive fixture','-c','user.email=primitive@example.invalid',
            '-c','commit.gpgsign=false','commit','-qm','Record compiler builtin source bodies')
        cls.ir=extract_ir(source,source/'compile_commands.json',ENVIRONMENT/'profiles.json',ENVIRONMENT/'toolchain.lock.json',
            selected_profiles=['c++23-dev'],extension=FrameExtension)
        (cls.artifacts/'ir.json').write_text(json.dumps(cls.ir,indent=2)+'\n')
        cls.functions={item['qualified_name']:item for item in cls.ir['profiles'][0]['functions']}

    def test_actual_builtin_nodes_have_no_invented_external_callee(self):
        validate(self.ir)
        self.assertTrue({'primitive_done','primitive_resume','primitive_destroy',
            'primitive_promise','primitive_free','unknown_frame','ordinary','primitive_record','actual_alignment','pointer_escape'} <= set(self.functions))
        for name,function in self.functions.items():
            if name=='pointer_escape':
                self.assertEqual(function['extraction_status'],'unsupported',function)
                continue
            self.assertEqual(function['extraction_status'],'extracted',function)
            self.assertEqual(function['closure_status'],'extracted',function)
            primitives=[node for node in walk_nodes(function['body']) if node['op']=='coro-primitive']
            self.assertEqual(len(primitives),int(name.startswith('primitive_') or name=='unknown_frame'))
            self.assertFalse(function['assumptions'],function)
            if primitives:
                self.assertEqual(primitives[0]['binding']['call_source'],primitives[0]['source'])
                self.assertEqual(primitives[0]['binding']['proof_status'],'unproved')
        with self.assertRaises(IRError):schema.validate(self.ir)
        record=self.functions['primitive_record']
        operators={node['op'] for node in walk_nodes(record['body'])}
        self.assertTrue({'record-storage-address','promise-pointer-view','coro-type-alignment'} <= operators,record)
        alignment=next(node for node in walk_nodes(record['body']) if node['op']=='coro-type-alignment')
        self.assertEqual(alignment['alignment']['value'],4)

    def test_promise_pointer_cannot_escape_its_compiler_operand(self):
        ir=copy.deepcopy(self.ir)
        function=next(row for row in ir['profiles'][0]['functions'] if row['qualified_name']=='primitive_record')
        primitive=next(node for node in walk_nodes(function['body']) if node['op']=='coro-primitive')
        returned=next(node for node in walk_nodes(function['body']) if node['op']=='return')
        returned['value']=copy.deepcopy(primitive['arguments'][0])
        with self.assertRaisesRegex(IRError,'cannot escape'):validate(ir)

    def test_primitive_and_common_operand_substitutions_are_rejected(self):
        def changed():
            ir=copy.deepcopy(self.ir)
            primitive=next(node for function in ir['profiles'][0]['functions'] for node in walk_nodes(function['body'])
                if node['op']=='coro-primitive')
            return ir,primitive
        for mutation in ('operation','source','arity','requires','operand','implementation'):
            ir,node=changed()
            if mutation=='operation':node['operation']='destroy'
            elif mutation=='source':node['binding']['call_source']['begin']['offset']+=1
            elif mutation=='arity':node['binding']['arity']+=1
            elif mutation=='requires':node['requires']=[]
            elif mutation=='operand':node['arguments'][0]['place']['type']={'kind':'not-a-source-type'}
            else:node['binding']['implementation']['fingerprint']='stale'
            fact=node['binding'];fact['fingerprint']=digest({k:v for k,v in fact.items() if k!='fingerprint'})
            with self.subTest(mutation=mutation),self.assertRaises(IRError):validate(ir)

    @unittest.skipUnless(Path('/usr/local/bin/antt').is_file() and Path('/usr/local/bin/antt-core').is_file(),
                         'actual AnTT and both kernels required')
    def test_actual_unknown_frame_refuses_without_source_precondition(self):
        function=self.functions['unknown_frame']
        model=FrameReify(self.ir,'c++23-dev',function['id'],validator=validate,implementation=frame_implementation)
        root=self.artifacts/'unknown-frame';(root/'src').mkdir(parents=True)
        adapter=component_adapter()
        (root/'antt-project.json').write_text(json.dumps({'name':'cpp_contracts_checked',
            'mounts':{'std':'/opt/rattle/antt/lib','native':'/opt/rattle/antt/lib/native'},'native-extensions':['nat']}))
        for name,contents in adapter.algebra_files().items():(root/'src'/name).write_bytes(contents)
        (root/'encoding.json').write_text(json.dumps({'function':function['id'],'source_fingerprint':function['source_fingerprint'],
            'implementation':self.ir['implementation'],'program':model.encoded(),'adapter':adapter.implementation_identity()},indent=2))
        prefix='pub mod ScalarLifetime\npub mod Lifetime\nfrom Prim.Native.Nat use ℕ\nfrom std.Path use ◌≡◌\nfrom cpp_contracts_checked.Lifetime use '+', '.join(adapter.operations)+'\n'
        goal='pub actual_unknown_frame : (inputs : ℕ → ℕ) → (run '+model.encoded()+' inputs (λ index. 0)) 0 ≡ 4\nactual_unknown_frame inputs = grind only\n'
        aligned=self.functions['actual_alignment']
        alignment_model=FrameReify(self.ir,'c++23-dev',aligned['id'],validator=validate,implementation=frame_implementation)
        (root/'alignment-encoding.json').write_text(json.dumps({'function':aligned['id'],
            'source_fingerprint':aligned['source_fingerprint'],'program':alignment_model.encoded()},indent=2))
        for name,index,value in (('actual_alignment_normal',0,1),('actual_alignment_value',1,4)):
            goal+='pub '+name+' : (inputs : ℕ → ℕ) → (run '+alignment_model.encoded()+' inputs (λ index. 0)) '+str(index)+' ≡ '+str(value)+'\n'+name+' inputs = grind only\n'
        (root/'src/Lib.antt').write_text(prefix+goal)
        cache=root/'proof-cache'
        checked=subprocess.run(['/usr/local/bin/antt','check','src'],cwd=root,text=True,capture_output=True,
            env={**os.environ,'ANTT_CACHE_DIR':str(cache)},timeout=120)
        (root/'antt.log').write_text(checked.stdout+checked.stderr)
        self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)
        for name in ('actual_unknown_frame','actual_alignment_normal','actual_alignment_value'):
            checked=subprocess.run(['/usr/local/bin/antt-core','--kernel','both','--allow-native-ext','nat','--show',
                'cpp_contracts_checked.'+name,str(cache)],cwd=root,text=True,capture_output=True,timeout=120)
            (root/(name+'-core.log')).write_text(checked.stdout+checked.stderr)
            self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr);self.assertIn('axioms: none',checked.stdout)


if __name__=='__main__':unittest.main()
