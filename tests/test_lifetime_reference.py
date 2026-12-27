"""Selected reference helpers execute their actual body and preserve record aliases."""
import copy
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
from cpp_contracts.ir.schema import IRError, walk_nodes
from cpp_contracts.lifetime import extract_lifetime, execute
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.schema import validate
from cpp_contracts.lifetime.components import generate_component
import test_lifetime_components as components


class ReferenceResultTests(unittest.TestCase):
    check_project=components.LifetimeComponentTests.check_project

    @classmethod
    def setUpClass(cls):
        retained=os.environ.get('CPP_CONTRACTS_REFERENCE_ARTIFACTS')
        if retained:
            cls.artifacts=Path(retained);cls.artifacts.mkdir(parents=True,exist_ok=False)
        else:
            temporary=tempfile.TemporaryDirectory();cls.addClassCleanup(temporary.cleanup);cls.artifacts=Path(temporary.name)
        cls.inputs,cls.options=components.prepare_source(cls.artifacts/'source',
            fixtures=Path(__file__).parent/'fixtures/lifetime-reference',
            postconditions={name:'result == 1'for name in ('ordinary','effects','selected_header','subobject_effects','exceptional')})
        original=inventory(*cls.inputs,**cls.options)
        cls.contracts=lint(original)
        cls.selection=tuple(sorted({ref['id']for f in original['profiles'][0]['functions']for ref in f['references']
            if ref.get('external')and 'header_relay'in ref['usr']}))
        cls.standard_selection=tuple(sorted({ref['id']for f in original['profiles'][0]['functions']
            if f['qualified_name'].endswith('::standard')for ref in f['references']if ref.get('external')}))
        cls.ir=extract_lifetime(*cls.inputs,**cls.options,selected_definitions=cls.selection)
        (cls.artifacts/'ir.json').write_text(json.dumps(cls.ir,indent=2))
        (cls.artifacts/'contracts.json').write_text(json.dumps(cls.contracts,indent=2))
        cls.functions={f['qualified_name'].split('::')[-1]:f for f in cls.ir['profiles'][0]['functions']}
        cls.joined={e['target_id']:e for e in cls.contracts['contracts']if e['profile_id']=='c++23-dev'}

    def test_actual_reference_results_and_internal_effects(self):
        for name in ('ordinary','effects','selected_header','subobject_effects','exceptional'):
            f=self.functions[name];self.assertEqual(f['closure_status'],'extracted',f)
            model=Reify(self.ir,'c++23-dev',f['id'],self.contracts)
            emitter=Emit(self.ir,'c++23-dev',f['id'],self.contracts)
            self.assertEqual(model.origins,emitter.origins);self.assertEqual(model.inputs,emitter.inputs)
            self.assertEqual(model.next_address,emitter.address)
            (self.artifacts/(name+'.rt')).write_text(emitter.render())
            for value in (0,19,4294967295):
                self.assertEqual(execute(self.ir,'c++23-dev',f['id'],[value])['outcome'],{'kind':'normal','value':1})
        f=self.functions['unsupported_dangling']
        self.assertEqual(f['closure_status'],'unsupported',f)
        target=self.functions['dangling'];self.assertEqual(target['extraction_status'],'unsupported')
        self.assertTrue(any('sole actual reference parameter'in item['reason']for item in target['unsupported']),target)
        self.assertTrue(any(edge['target']==target['id']for edge in f['dependencies']))
        member=self.functions['self']
        self.assertEqual(member['extraction_status'],'unsupported')
        self.assertTrue(any('receiver alias rule'in item['reason']for item in member['unsupported']),member)

    @unittest.skipUnless(components.ANTT.is_file()and components.CORE.is_file(),'actual AnTT and both kernels required')
    def test_universal_outcomes_execute_selected_body(self):
        for name in ('ordinary','effects','selected_header','subobject_effects','exceptional'):
            f=self.functions[name];project=self.artifacts/name
            _,theorems=generate_component(self.ir,'c++23-dev',f['id'],self.joined[f['id']],self.contracts,
                project,Path('/opt/rattle/antt'),outcome_cases=([{'choices':[0],'kind':'normal','value':1},
                    {'choices':[1],'kind':'terminate'}]if name=='exceptional'else[{'choices':[],'kind':'normal','value':1}]))
            self.check_project(project,theorems)

    def test_reference_receiver_and_callee_signature_mutations_reject(self):
        for mutation in ('receiver','result','argument'):
            bad=copy.deepcopy(self.ir)
            if mutation=='receiver':
                f=next(f for f in bad['profiles'][0]['functions']if f['qualified_name'].endswith('::relay'))
                next(n for n in walk_nodes(f['body'])if n['op']=='record-reference-return')['receiver']['variable']='not-the-parameter'
            else:
                f=next(f for f in bad['profiles'][0]['functions']if f['qualified_name'].endswith('::selected_header'))
                invocation=next(n for n in walk_nodes(f['body'])if n['op']=='record-alias-call')['invocation']
                if mutation=='result':invocation['type']['category']='rvalue'if invocation['type']['category']=='lvalue'else'lvalue'
                else:invocation['arguments']=[]
            with self.subTest(mutation=mutation),self.assertRaises(IRError):validate(bad)

    def test_unavailable_concrete_standard_helper_body_is_not_invented(self):
        standard=self.functions['standard']
        self.assertEqual(standard['closure_status'],'incomplete',standard)
        self.assertTrue(any(edge['target']in self.standard_selection and edge['status']=='assumption-required'
            for edge in standard['dependencies']),standard)
        report=extract_lifetime(*self.inputs,**self.options,selected_definitions=self.standard_selection)
        (self.artifacts/'standard-selection-unavailable.json').write_text(json.dumps(report,indent=2))
        profile=report['profiles'][0]
        self.assertEqual(profile['status'],'tool-error')
        self.assertIn('no authoritative native definition',profile['reason'])

    def test_independent_runtime_all_cells_and_valid_native_paths(self):
        from cpp_contracts.lifetime.target import simplified_program
        receipts=[]
        for name in ('ordinary','effects','selected_header','subobject_effects','exceptional'):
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
            receipts.append({'name':name,'executions':executions,'cells':emitter.address+2,
                'tail':18446744073709551615,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
                'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'command':command})
        driver=self.artifacts/'valid-native.cc';binary=self.artifacts/'valid-native'
        driver.write_text('#include <initializer_list>\n#include "source/src/cases.cc"\nint main(){for(unsigned x:{0u,19u,4294967295u}){'+
            ''.join(f'if(reference_fixture::{name}(x)!=1u)return 1;'for name in
                ('ordinary','effects','selected_header','subobject_effects','exceptional'))+'}}\n')
        command=['clang++','-std=c++23','-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all',str(driver),'-o',str(binary)]
        compiled=subprocess.run(command,text=True,capture_output=True,timeout=120)
        (self.artifacts/'native-build.log').write_text(compiled.stdout+compiled.stderr)
        self.assertEqual(compiled.returncode,0,compiled.stderr)
        process=subprocess.run([binary],text=True,capture_output=True,timeout=30)
        (self.artifacts/'native.log').write_text(process.stdout+process.stderr)
        self.assertEqual(process.returncode,0,process.stderr)
        (self.artifacts/'runtime-receipts.json').write_text(json.dumps(receipts,indent=2))

    @unittest.skipUnless(components.ANTT.is_file()and components.CORE.is_file(),'actual AnTT required')
    def test_changed_helper_effect_rejects_unchanged_public_outcome(self):
        bad=copy.deepcopy(self.ir)
        helper=next(f for f in bad['profiles'][0]['functions']if f['qualified_name'].endswith('::changed'))
        next(n for n in walk_nodes(helper['body'])if n['op']=='literal'and n['value']==1)['value']=2
        f=self.functions['effects'];project=self.artifacts/'mutated-helper'
        generate_component(bad,'c++23-dev',f['id'],self.joined[f['id']],self.contracts,project,Path('/opt/rattle/antt'),
            outcome_cases=[{'choices':[],'kind':'normal','value':1}])
        process=subprocess.run([components.ANTT,'check','src'],cwd=project/'antt',text=True,capture_output=True,
            env={**os.environ,'ANTT_CACHE_DIR':str(project/'proof-cache')},timeout=120)
        (project/'rejected.log').write_text(process.stdout+process.stderr)
        self.assertNotEqual(process.returncode,0)
        # A solver refusal is not semantic counterevidence. Check an explicit
        # concrete observation from the SAME mutated V with both kernels below.
        self.assertTrue(any(reason in process.stdout+process.stderr for reason in ('NoProofFound','TacticRefused')))
        evidence=project/'observed-counterexample';(evidence/'src').mkdir(parents=True)
        configuration=json.loads((project/'antt/antt-project.json').read_text())
        configuration['name']='reference_counterevidence'
        configuration['mounts']['cpp_contracts_checked']='../specification'
        (evidence/'antt-project.json').write_text(json.dumps(configuration,indent=2))
        (evidence/'src/Lib.antt').write_text('from native.Bool use eqb\nfrom std.Bool use true, ◌&&◌\n'
            'from std.Path use ◌≡◌, refl\nfrom cpp_contracts_checked use source\n'
            'changed_effect : (eqb (source 0 0) 1 && eqb (source 0 1) 0) ≡ true\nchanged_effect = refl\n')
        self.check_project(evidence,('reference_counterevidence.changed_effect',),negative=True)
