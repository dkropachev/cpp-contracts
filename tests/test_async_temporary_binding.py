"""Exact created-object cleanup association, including nested materialization."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.asynchronous.temporaries import TemporaryCapture
from cpp_contracts.lifetime.algebra import Binding,Unsupported,code,lit,write


TYPE={'kind':'record','id':'record','fields':[]}


def descriptor(name,child=None):
    variable={'id':'clang:temporary/'+name,'type':copy.deepcopy(TYPE)}
    node={'id':'clang:temporary/n'+name,'op':'materialize-record','variable':variable,
          'cleanup':{'id':'clang:temporary/d'+name,'op':'destroy','receiver':{
              'id':'clang:temporary/r'+name,'op':'record-reference','variable':variable['id'],
              'type':copy.deepcopy(TYPE)}}}
    if child is not None:node['initializer']=child
    return node


class TemporaryBindingTests(unittest.TestCase):
    def nested(self):
        inner=descriptor('inner');outer=descriptor('outer',inner)
        collection=[];capture=TemporaryCapture(collection)
        first=write(40,lit(2));second=write(44,lit(4))
        collection.append(first);capture.register(inner,Binding(40,copy.deepcopy(TYPE)),collection,
            before=0,registered_before=0,call_context={'functions':['clang:owner'],'sites':[None]})
        collection.append(second);capture.register(outer,Binding(44,copy.deepcopy(TYPE)),collection,
            before=0,registered_before=0,call_context={'functions':['clang:owner'],'sites':[None]})
        return capture,collection,inner,outer,first,second

    def test_nested_descriptors_keep_actual_inner_first_object_cleanup_binding(self):
        capture,collection,inner,outer,first,second=self.nested()
        records=capture.matched([outer],collection)
        self.assertEqual([(r.node['id'],r.binding.address,r.destruction)for r in records],
                         [(inner['id'],40,first),(outer['id'],44,second)])
        # A preorder positional zip gives the opposite guard/action association.
        self.assertNotEqual([(outer['id'],first),(inner['id'],second)],
                            [(r.node['id'],r.destruction)for r in records])

    def test_missing_extra_duplicate_or_rebound_descriptor_is_refused(self):
        for mutation in('missing','extra','duplicate','rebound'):
            capture,collection,inner,outer,_,_=self.nested();nodes=[outer]
            if mutation=='missing':nodes=[inner]
            elif mutation=='extra':nodes.append(descriptor('foreign'))
            elif mutation=='duplicate':nodes.append(inner)
            else:outer['cleanup']['receiver']['variable']='clang:foreign'
            with self.subTest(mutation=mutation),self.assertRaises(Unsupported):capture.matched(nodes,collection)

    def test_cleanup_collection_or_created_address_substitution_is_refused(self):
        for mutation in('collection','cleanup','address'):
            capture,collection,inner,outer,_,_=self.nested()
            if mutation=='collection':collection=list(collection)
            elif mutation=='cleanup':collection[0]=code('skip')
            else:capture.records[0].binding.address=100
            with self.subTest(mutation=mutation),self.assertRaises(Unsupported):capture.matched([outer],collection)

    def test_duplicate_object_or_unobserved_append_is_refused(self):
        for mutation in('duplicate','append'):
            capture,collection,inner,outer,_,_=self.nested();before=len(collection);registered=len(capture.records)
            node=inner if mutation=='duplicate'else descriptor('new')
            if mutation=='append':collection.append(code('skip'))
            collection.append(code('skip'))
            with self.subTest(mutation=mutation),self.assertRaises(Unsupported):
                capture.register(node,Binding(80,copy.deepcopy(TYPE)),collection,before=before,
                                 registered_before=registered,call_context={})


# This installed test adapter changes only how one actual full-expression's
# already-registered source cleanup is retained. Every ordinary callee body is
# still traversed by the shared Reify. It is not a coroutine/MIR executor.
from cpp_contracts.asynchronous.language import FrameReify,FrameExtension,frame_implementation,validate
from cpp_contracts.asynchronous.continuation import RetainedObject,SourceContinuation
from cpp_contracts.ir import extract_ir
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime.algebra import serialize
from test_asynchronous import ENVIRONMENT,run
import shutil


class RetainedExpressionProbe(FrameReify):
    def statement(self,node):
        if not isinstance(node,dict) or node.get('id')!=self.context.get('probe_expression'):
            return super().statement(node)
        previous=self.temporary_active;self.temporary_active=[]
        try:
            with self.capture_temporary_objects()as captured:
                action=super().statement(node['body'])
                records=captured.matched([node['body']],self.temporary_active)
            if self.context.get('preorder_mutant'):
                # Reproduce the former owned positional mapping on the SAME IR.
                nodes=[n for n in walk_nodes(node['body'])if n['op']in{'materialize-record','record-argument'}]
                objects=[RetainedObject(n['variable']['id'],self.environment[n['variable']['id']].address,
                    True,d,n['source'],n['id'],n['cleanup']['id'])for n,d in zip(nodes,self.temporary_active)]
            else:
                objects=[RetainedObject(item.node['variable']['id'],item.binding.address,True,
                    item.destruction,item.node['source'],item.node['id'],item.node['cleanup']['id'],
                    item.call_context)for item in records]
            self.retention_probe=[{'node':v.node,'variable':v.variable,'address':v.address,
                'cleanup_node':v.cleanup_node,'source':v.source,'call_context':v.call_context,
                'destruction':serialize(v.destruction)}for v in objects]
            return code('cleanup',action,SourceContinuation.cleanup(objects))
        finally:self.temporary_active=previous


@unittest.skipUnless(os.environ.get('LIBCLANG_LIBRARY')and Path('/usr/local/bin/antt').is_file()
                     and Path('/usr/local/bin/antt-core').is_file(),
                     'accepted Clang and actual proof kernels required')
class NestedMaterializationSourceTests(unittest.TestCase):
    def test_actual_nested_materialization_releases_each_correct_object_and_refuses_old_mapping(self):
        retained=os.environ.get('CPP_CONTRACTS_TEMPORARY_ARTIFACTS')
        temporary=None if retained else tempfile.TemporaryDirectory()
        if temporary:self.addCleanup(temporary.cleanup)
        root=Path(retained or temporary.name).resolve();root.mkdir(parents=True,exist_ok=True)
        source=root/'source';source.mkdir()
        unit=source/'unit.cc';unit.write_bytes((Path(__file__).parent/'fixtures/asynchronous/retention/nested.cc').read_bytes())
        (source/'compile_commands.json').write_text(json.dumps([{'directory':str(source),'file':'unit.cc',
            'arguments':['clang++','-c','unit.cc']}]))
        run('git','init','-q',str(source));run('git','-C',str(source),'add','.')
        run('git','-C',str(source),'-c','commit.gpgsign=false','-c','user.name=Retention fixture',
            '-c','user.email=retention@example.invalid','commit','-qm','Record nested source materialization')
        ir=extract_ir(source,source/'compile_commands.json',ENVIRONMENT/'profiles.json',ENVIRONMENT/'toolchain.lock.json',
            selected_profiles=['c++23-dev'],extension=FrameExtension)
        (root/'ir.json').write_text(json.dumps(ir,indent=2)+'\n')
        function=next(f for f in ir['profiles'][0]['functions']if f['qualified_name']=='retention_fixture::nested')
        self.assertEqual(function['closure_status'],'extracted',function)
        expression=next(n for n in walk_nodes(function['body'])if n['op']=='full-expression'
            and any(c['op']=='record-argument'for c in walk_nodes(n)))
        nodes=[n for n in walk_nodes(expression)if n['op']in{'record-argument','materialize-record'}]
        self.assertEqual([n['op']for n in nodes],['record-argument','materialize-record'])
        declarations={f['id']:f for f in ir['profiles'][0]['functions']}
        for n in nodes:
            target=n['initializer']['invocation']['target'];self.assertEqual(declarations[target]['closure_status'],'extracted')
            self.assertIsNotNone(declarations[target]['body']);self.assertEqual(n['cleanup']['receiver']['variable'],n['variable']['id'])
        ordinary=FrameReify(ir,'c++23-dev',function['id'],validator=validate,implementation=frame_implementation)
        for mutant in(False,True):
            model=RetainedExpressionProbe(ir,'c++23-dev',function['id'],validator=validate,implementation=frame_implementation,
                context={'probe_expression':expression['id'],'preorder_mutant':mutant})
            self.assertEqual(model.inputs,ordinary.inputs);self.assertEqual(model.origins,ordinary.origins)
            self.assertEqual(len(model.retention_probe),2)
            if not mutant:self.assertEqual([x['node']for x in model.retention_probe],[nodes[1]['id'],nodes[0]['id']])
            project=root/('mutant'if mutant else'positive');(project/'src').mkdir(parents=True)
            (project/'antt-project.json').write_text(json.dumps({'name':'retention_source',
                'mounts':{'std':'/opt/rattle/antt/lib','native':'/opt/rattle/antt/lib/native'},'native-extensions':['nat']}))
            shutil.copyfile(Path(__file__).parents[1]/'cpp_contracts/lifetime/Lifetime.antt',project/'src/Lifetime.antt')
            program=model.encoded();cells=[x['address']+3 for x in model.retention_probe]
            self.assertEqual(len(model.inputs),1)
            self.assertEqual(model.inputs[0]['kind'],'parameter-destruction-at-full-expression')
            claims=[('normal',0,1),('value',1,1342),('inner_storage',23,0),('outer_storage',15,0)]
            self.assertEqual(set(cells),{15,23})
            text,roots=finite_proof_text(model.program,claims)
            (project/'universal-pending.antt').write_text(proof_text(model.program,claims))
            (project/'src/Lib.antt').write_text(text)
            (project/'encoding.json').write_text(json.dumps({'function':function['id'],'source_fingerprint':function['source_fingerprint'],
                'inputs':model.inputs,'origins':model.origins,'objects':model.retention_probe,'program':program,
                'scope':'FINITE actual ordinary source full-expression correction regression for environmental choices0/1/2 only; universal frame/source goals remain unproved'},indent=2)+'\n')
            cache=project/'proof-cache';env={**os.environ,'ANTT_CACHE_DIR':str(cache)}
            checked=subprocess.run(['/usr/local/bin/antt','check','src'],cwd=project,env=env,text=True,capture_output=True,timeout=60)
            (project/'antt.log').write_text(checked.stdout+checked.stderr)
            if mutant:
                self.assertNotEqual(checked.returncode,0);self.assertIn('NoProofFound',checked.stdout+checked.stderr)
                continue
            self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)
            for name in roots:
                checked=subprocess.run(['/usr/local/bin/antt-core','--kernel','both','--allow-native-ext','nat','--show',
                    'retention_source.'+name,str(cache)],cwd=project,text=True,capture_output=True,timeout=60)
                (project/(name+'-both.log')).write_text(checked.stdout+checked.stderr)
                self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr);self.assertIn('axioms: none',checked.stdout)
        driver=root/'driver.cc';driver.write_text('#include "source/unit.cc"\nint main(){return retention_fixture::nested()==1342u ? 0 : 1;}\n')
        built=subprocess.run(['clang++','-std=c++23','-O0',str(driver),'-o',str(root/'valid-native')],text=True,capture_output=True,timeout=60)
        (root/'native-build.log').write_text(built.stdout+built.stderr);self.assertEqual(built.returncode,0,built.stderr)
        native=subprocess.run([str(root/'valid-native')],capture_output=True,text=True,timeout=5)
        (root/'native.json').write_text(json.dumps({'argv':[str(root/'valid-native')],'exit':native.returncode,'valid_lifecycle':True})+'\n');self.assertEqual(native.returncode,0)


def _terms(value):
    if isinstance(value,tuple):
        yield value
        for child in value[1:]:yield from _terms(child)


def proof_text(program,claims):
    """Exhaust the actual Nat decision, retaining the original universal goals."""
    header='from Prim.Native.Nat use ℕ, suc, zero as zero_nat\nfrom native.Bool use eqb\nfrom std.Bool use cond\nfrom std.Path use ◌≡◌, refl, ap, sym, fun_ext, ◌∙◌\npub mod Lifetime\nfrom retention_source.Lifetime use run, Code, '+', '.join(sorted({n[0]for n in _terms(program)}))+'\n'
    text=header+'pub source : Code\nsource = '+serialize(program)+'\npub zero : ℕ → ℕ\nzero index = 0\n'
    text+='abbrev env_slot : ℕ → (ℕ → ℕ) → (ℕ → ℕ)\nenv_slot first inputs index = cond (eqb index 0) first (inputs index)\n'
    text+='pub env_slot_at : (inputs : ℕ → ℕ) (index : ℕ) → env_slot (inputs 0) inputs index ≡ inputs index\nenv_slot_at inputs zero_nat = refl\nenv_slot_at inputs (suc tail) = grind only\n'
    text+='pub env_slot_identity : (inputs : ℕ → ℕ) → env_slot (inputs 0) inputs ≡ inputs\nenv_slot_identity inputs = fun_ext (env_slot_at inputs)\n'
    for name,index,value in claims:
        text+='pub '+name+'_at : (first : ℕ) (inputs : ℕ → ℕ) → (run source (env_slot first inputs) zero) '+str(index)+' ≡ '+str(value)+'\nunfolding source zero\n'
        text+=name+'_at zero_nat inputs = grind only\n'+name+'_at (suc tail) inputs = grind only\n'
        text+='pub '+name+' : (inputs : ℕ → ℕ) → (run source inputs zero) '+str(index)+' ≡ '+str(value)+'\n'
        text+=name+' inputs = sym (ap (λ environment. (run source environment zero) '+str(index)+') (env_slot_identity inputs)) ∙ ('+name+'_at (inputs 0) inputs)\n'
    return text


# Expected complete abstract stores for this pinned minimal source fixture.
# These candidate constants are not a proof or execution substitute: the actual
# kernels must check the SAME full source Code against every store, including
# its arbitrary output-cell index. All unlisted cells are zero.
_FINAL_COMMON={0:1,1:1342,8:1342,10:1,12:4,14:1,16:8,18:1,20:4,22:1,24:8,26:1,
               28:8,36:8,38:1,40:1,48:1342,52:1,60:13,72:1,76:1}


def finite_proof_text(program,claims):
    header='from Prim.Native.Nat use ℕ\nfrom native.Bool use eqb\nfrom std.Bool use cond\nfrom std.Path use ◌≡◌, fun_ext\npub mod Lifetime\nfrom retention_source.Lifetime use run, Code, '+', '.join(sorted({n[0]for n in _terms(program)}))+'\n'
    text=header+'pub source : Code\nsource = '+serialize(program)+'\npub zero : ℕ → ℕ\nzero index = 0\n';roots=[]
    for choice in(0,1,2):
        environment='inputs_'+str(choice);expected='expected_'+str(choice)
        text+='pub '+environment+' : ℕ → ℕ\n'+environment+' index = cond (eqb index 0) '+str(choice)+' 0\n'
        cells={**_FINAL_COMMON,**({88:134}if choice==0 else{68:134})};value='0'
        for index,data in reversed(sorted(cells.items())):value='cond (eqb index '+str(index)+') '+str(data)+' ('+value+')'
        text+='pub '+expected+' : ℕ → ℕ\n'+expected+' index = '+value+'\n'
        name='full_state_'+str(choice);roots.append(name)
        text+='pub '+name+' : run source '+environment+' zero ≡ '+expected+'\nunfolding source zero '+environment+' '+expected+'\n'+name+' = fun_ext (λ index. grind only)\n'
        for label,index,value in claims:
            name=label+'_'+str(choice);roots.append(name)
            text+='pub '+name+' : (run source '+environment+' zero) '+str(index)+' ≡ '+str(value)+'\nunfolding source zero '+environment+'\n'+name+' = grind only\n'
    return text,roots


if __name__=='__main__':unittest.main()
