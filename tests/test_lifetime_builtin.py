"""An explicitly selected compiler primitive evaluates its real argument first."""
import copy
import gzip
import hashlib
import itertools
import json
import os
import subprocess
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.contracts import lint
from cpp_contracts.inventory import inventory
from cpp_contracts.ir import IRError, extract_ir, validate_builtin_capture_receipt
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import extract_lifetime, execute, current_implementation
from cpp_contracts.lifetime.builtin import ASSUMPTION, targets
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.schema import validate
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.lifetime.components import generate_component
import test_lifetime_components as components


class BuiltinLifetimeTests(unittest.TestCase):
    check_project=components.LifetimeComponentTests.check_project

    @classmethod
    def setUpClass(cls):
        retained=os.environ.get('CPP_CONTRACTS_BUILTIN_ARTIFACTS')
        if retained:
            cls.artifacts=Path(retained);cls.artifacts.mkdir(parents=True,exist_ok=False)
        else:
            temporary=tempfile.TemporaryDirectory();cls.addClassCleanup(temporary.cleanup)
            cls.artifacts=Path(temporary.name)
        cls.inputs,cls.options=components.prepare_source(cls.artifacts/'source',
            fixtures=Path(__file__).parent/'fixtures/lifetime-builtin',
            postconditions={name:'result == 1'for name in ('ordinary','effects','exceptional')})
        original=inventory(*cls.inputs,**cls.options);cls.contracts=lint(original)
        cls.targets=tuple(sorted({ref['id']for f in original['profiles'][0]['functions']
            for ref in f['references']if ref.get('external')}))
        assert len(cls.targets)==1,cls.targets
        cls.receipts=[]
        cls.ir=extract_lifetime(*cls.inputs,**cls.options,builtin_targets=cls.targets,builtin_receipts=cls.receipts)
        (cls.artifacts/'ir.json').write_text(json.dumps(cls.ir,indent=2))
        (cls.artifacts/'contracts.json').write_text(json.dumps(cls.contracts,indent=2))
        with gzip.open(cls.artifacts/'builtin-receipts.json.gz','wt')as f:json.dump(cls.receipts,f)
        assert cls.ir['profiles'][0]['status']=='extracted',cls.ir['profiles'][0].get('reason')
        cls.functions={f['qualified_name'].split('::')[-1]:f for f in cls.ir['profiles'][0]['functions']}
        cls.joined={e['target_id']:e for e in cls.contracts['contracts']if e['profile_id']=='c++23-dev'}
        assert cls.contracts['status']=='passed',cls.contracts

    def test_exact_primitive_retains_argument_effects_and_independent_layout(self):
        for name in ('ordinary','effects','exceptional'):
            f=self.functions[name];self.assertEqual(f['closure_status'],'extracted',f)
            aliases=[n for n in walk_nodes(f['body'])if n['op']=='builtin-record-alias']
            self.assertEqual(len(aliases),1)
            self.assertFalse(any(edge['target']in self.targets for edge in f['dependencies']))
            model=Reify(self.ir,'c++23-dev',f['id'],self.contracts)
            emitter=Emit(self.ir,'c++23-dev',f['id'],self.contracts)
            self.assertEqual(model.origins,emitter.origins);self.assertEqual(model.inputs,emitter.inputs)
            self.assertEqual(model.next_address,emitter.address)
            (self.artifacts/(name+'.rt')).write_text(emitter.render())
            for value in (0,19,4294967295):
                self.assertEqual(execute(self.ir,'c++23-dev',f['id'],[value])['outcome'],{'kind':'normal','value':1})
        self.assertEqual(self.ir['implementation'],current_implementation(builtin_targets=self.targets))
        strategy=LifetimeStrategy(builtin_targets=self.targets,builtin_receipts=[])
        self.assertIn(ASSUMPTION,strategy.external_assumptions)
        self.assertNotEqual(strategy.identity(),LifetimeStrategy().identity())

    @unittest.skipUnless(components.ANTT.is_file()and components.CORE.is_file(),'actual AnTT and both kernels required')
    def test_all_nat_environment_nonvacuous_source_outcomes(self):
        for name in ('ordinary','effects','exceptional'):
            f=self.functions[name];project=self.artifacts/name
            _,theorems=generate_component(self.ir,'c++23-dev',f['id'],self.joined[f['id']],self.contracts,
                project,Path('/opt/rattle/antt'),outcome_cases=([{'choices':[0],'kind':'normal','value':1},
                    {'choices':[1],'kind':'terminate'}]if name=='exceptional'else[{'choices':[],'kind':'normal','value':1}]))
            self.check_project(project,theorems)

    def test_strict_binding_and_default_refusal(self):
        for mutation in ('builtin-id','signature','callee','owner','context','argument','type','span','config','profile','revision'):
            bad=copy.deepcopy(self.ir)
            f=next(f for f in bad['profiles'][0]['functions']if f['qualified_name'].endswith('::ordinary'))
            n=next(n for n in walk_nodes(f['body'])if n['op']=='builtin-record-alias');d=n['descriptor']
            if mutation=='builtin-id':d['builtin']['id']=997
            elif mutation=='signature':d['parameters']=[]
            elif mutation=='callee':d['callee']['selected_usr']='different actual declaration'
            elif mutation=='owner':d['owner']['source_id']=self.targets[0]
            elif mutation=='context':f['observing_contexts']=[]
            elif mutation=='argument':n['argument_source']['begin']['offset']+=1
            elif mutation=='type':n['type']=copy.deepcopy(n['type']);n['type']['usr']='different record'
            elif mutation=='span':n['source']['end']['offset']+=1
            elif mutation=='profile':bad['profiles'][0]['input_fingerprint']='0'*64
            elif mutation=='revision':bad['source_revision']='different source revision'
            else:bad['implementation']['extension']['native_builtins']['targets']=[]
            with self.subTest(mutation=mutation),self.assertRaises(IRError):validate(bad)
        default=extract_lifetime(*self.inputs,**self.options)
        self.assertEqual(next(f for f in default['profiles'][0]['functions']
            if f['qualified_name'].endswith('::ordinary'))['closure_status'],'incomplete')
        for invalid in ([],(['unhashable'],),('clang:'+'0'*64,)*2):
            with self.assertRaises(IRError):targets(invalid)
        with self.assertRaises(ValueError):extract_lifetime(*self.inputs,**self.options,builtin_targets=self.targets)

    def test_two_fresh_complete_ir_equal_and_full_receipts_distinct(self):
        receipts=[];strategy=LifetimeStrategy(builtin_targets=self.targets,builtin_receipts=receipts)
        replay=extract_ir(*self.inputs,**self.options,extension=strategy.extension)
        initial_count=len(receipts)
        final=extract_ir(*self.inputs,**self.options,extension=strategy.extension)
        self.assertEqual(len(receipts),2*initial_count)
        self.assertEqual(replay,final)
        (self.artifacts/'replay-ir.json').write_text(json.dumps(replay,indent=2))
        (self.artifacts/'final-ir.json').write_text(json.dumps(final,indent=2))
        (self.artifacts/'receipt-observations.json').write_text(json.dumps({'initial_count':initial_count,
            'final_count':len(receipts)-initial_count},indent=2))
        with gzip.open(self.artifacts/'replay-builtin-receipts.json.gz','wt')as f:json.dump(receipts,f)
        self.assertEqual(self.ir,replay);self.assertNotEqual(self.receipts,receipts)
        for ir,observations in ((self.ir,self.receipts),(replay,receipts)):
            for f in ir['profiles'][0]['functions']:
                for n in walk_nodes(f['body']):
                    if n['op']=='builtin-record-alias':
                        matching=[r for r in observations if any(c['id']==n['descriptor']['id']for c in r['calls'])]
                        self.assertTrue(matching)
                        for observation in matching:validate_builtin_capture_receipt(observation,descriptor=n['descriptor'])
                        bad=copy.deepcopy(matching[0]);bad['query']['raw_output']+=' mutated'
                        with self.assertRaises(IRError):validate_builtin_capture_receipt(bad,descriptor=n['descriptor'])
        def no_raw_documents(value,path=''):
            if isinstance(value,dict):
                # Stable input receipts can contain raw_output_sha256. The
                # complete document itself belongs only in the evidence sink.
                self.assertNotIn('raw_output',value.keys(),path)
                self.assertNotIn('capture_receipt',value.keys(),path)
                for key,child in value.items():no_raw_documents(child,path+'/'+key)
            elif isinstance(value,list):
                for index,child in enumerate(value):no_raw_documents(child,path+'/'+str(index))
        no_raw_documents(self.ir)

    def test_independent_runtime_all_cells_and_valid_native_arguments(self):
        from cpp_contracts.lifetime.target import simplified_program
        rows=[]
        for name in ('ordinary','effects','exceptional'):
            emitter=Emit(self.ir,'c++23-dev',self.functions[name]['id'],self.contracts)
            original=emitter.render()
            choices={'p'+str(i)for i,item in enumerate(emitter.inputs)if item['kind']!='source-parameter'}
            simplified,_=simplified_program(original,choices,emitter.address)
            def rust(text,symbol):
                text=text.split('\n#[total]\nfn main()',1)[0].replace('#![targets("x86_64-linux")]','').replace('#[total]','')
                text=text.replace('pub fn verified(',f'fn {symbol}(')
                return '\n'.join(line for line in text.splitlines()if not line.strip().startswith('ensures'))
            checks=[];executions=0
            for value in (0,19,4294967295):
                for vector in itertools.product((0,2,18446744073709551615),repeat=len(choices)):
                    args=', '.join(map(str,(value,*vector)));status=3 if any(vector)else 1
                    checks.append(f'for cell in 0..{emitter.address+2}u64 {{assert_eq!(original({args},cell),simplified({args},cell));}}')
                    checks.append(f'assert_eq!(original({args},0),{status});')
                    if status==1:checks.append(f'assert_eq!(original({args},1),1);')
                    checks.append(f'assert_eq!(original({args},18446744073709551615),0);');executions+=1
            source=self.artifacts/(name+'.rs');binary=self.artifacts/(name+'-runtime')
            source.write_text(rust(original,'original')+'\n'+rust(simplified,'simplified')+'\nfn main(){\n'+'\n'.join(checks)+'\n}\n')
            command=['rustc','--edition=2024','-Awarnings',str(source),'-o',str(binary)]
            compiled=subprocess.run(command,text=True,capture_output=True,timeout=120)
            (self.artifacts/(name+'-runtime-build.log')).write_text(compiled.stdout+compiled.stderr)
            self.assertEqual(compiled.returncode,0,compiled.stderr)
            process=subprocess.run([binary],text=True,capture_output=True,timeout=30)
            (self.artifacts/(name+'-runtime.log')).write_text(process.stdout+process.stderr)
            self.assertEqual(process.returncode,0,process.stderr)
            rows.append({'name':name,'executions':executions,'cells':emitter.address+2,'tail':18446744073709551615,
                'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'command':command})
        driver=self.artifacts/'valid-native.cc';binary=self.artifacts/'valid-native'
        driver.write_text('#include <initializer_list>\n#include "source/src/cases.cc"\nint main(){for(unsigned x:{0u,19u,4294967295u}){'+
            ''.join(f'if(builtin_fixture::{name}(x)!=1u)return 1;'for name in ('ordinary','effects','exceptional'))+'}}\n')
        command=['clang++','-std=c++23','-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all',str(driver),'-o',str(binary)]
        process=subprocess.run(command,text=True,capture_output=True,timeout=120)
        (self.artifacts/'native-build.log').write_text(process.stdout+process.stderr);self.assertEqual(process.returncode,0,process.stderr)
        process=subprocess.run([binary],text=True,capture_output=True,timeout=30)
        (self.artifacts/'native.log').write_text(process.stdout+process.stderr);self.assertEqual(process.returncode,0,process.stderr)
        (self.artifacts/'runtime-receipts.json').write_text(json.dumps(rows,indent=2))

    @unittest.skipUnless(components.ANTT.is_file()and components.CORE.is_file(),'actual AnTT and both kernels required')
    def test_wrong_outcome_rejects_and_actual_value_has_checked_witness(self):
        f=self.functions['ordinary'];project=self.artifacts/'wrong-outcome'
        generate_component(self.ir,'c++23-dev',f['id'],self.joined[f['id']],self.contracts,project,
            Path('/opt/rattle/antt'),outcome_cases=[{'choices':[],'kind':'normal','value':2}])
        process=subprocess.run([components.ANTT,'check','src'],cwd=project/'antt',text=True,capture_output=True,
            env={**os.environ,'ANTT_CACHE_DIR':str(project/'proof-cache')},timeout=120)
        (project/'rejected.log').write_text(process.stdout+process.stderr)
        self.assertNotEqual(process.returncode,0)
        self.assertTrue(any(reason in process.stdout+process.stderr for reason in ('NoProofFound','TacticRefused')))
        evidence=project/'actual-outcome';(evidence/'src').mkdir(parents=True)
        configuration=json.loads((project/'antt/antt-project.json').read_text())
        configuration['name']='builtin_counterevidence';configuration['mounts']['cpp_contracts_checked']='../specification'
        (evidence/'antt-project.json').write_text(json.dumps(configuration,indent=2))
        (evidence/'src/Lib.antt').write_text('from native.Bool use eqb\nfrom std.Bool use true, not, ◌&&◌\n'
            'from std.Path use ◌≡◌, refl\nfrom cpp_contracts_checked use source\n'
            'actual_outcome : (eqb (source 0 0) 1 && eqb (source 0 1) 1 && not (eqb (source 0 1) 2)) ≡ true\n'
            'actual_outcome = refl\n')
        self.check_project(evidence,('builtin_counterevidence.actual_outcome',),negative=True)
