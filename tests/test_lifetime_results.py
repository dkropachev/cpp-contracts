"""Actual record-return source obligations; full MIR acceptance is separate."""
import copy
import hashlib
import json
import itertools
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from test_lifetime_components import (prepare_source, LifetimeComponentTests,
    ENVIRONMENT, ANTT, CORE, RATTLE)
from cpp_contracts.lifetime import execute
from cpp_contracts.lifetime import extract_lifetime
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.components import generate_component, generate_counterevidence
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.schema import validate
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification import ProofTools
from cpp_contracts.verification.check import source_inputs
from cpp_contracts.ir.schema import IRError


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), 'actual AnTT and both kernels required')
class RecordResultTests(unittest.TestCase):
    check_project = LifetimeComponentTests.check_project

    @classmethod
    def setUpClass(cls):
        retained = os.environ.get('CPP_CONTRACTS_RESULT_ARTIFACTS')
        if retained:
            cls.artifacts = Path(retained);cls.artifacts.mkdir(parents=True,exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory();cls.addClassCleanup(cls.temporary.cleanup)
            cls.artifacts = Path(cls.temporary.name)
        (cls.artifacts/'support.hpp').write_text('inline record_results::Ticket support_make(unsigned* count,unsigned input) '
            '{ return record_results::Ticket(count,input); }\n')
        cls.inputs,cls.options = prepare_source(cls.artifacts/'source',
            fixtures=Path(__file__).parent/'fixtures/lifetime-results',
            postconditions={name:'result == 1' for name in ('returned','temporary','return_unwind','defaulted_copy','defaulted_move',
                'by_value_copy','by_value_prvalue','selected_header','empty_result','empty_temporary',
                'nrvo_value','implicit_copy','implicit_member_copy','nrvo_failure','nrvo_before_return')})
        cls.tools = ProofTools(RATTLE,ANTT,CORE,Path('/usr/local/bin/bazel'),timeout=120)
        cls.ir,cls.contracts,cls.joined = source_inputs(*cls.inputs,
            extension=LifetimeStrategy.extension,**cls.options)
        (cls.artifacts/'ir.json').write_text(json.dumps(cls.ir,indent=2))
        cls.functions = {f['qualified_name'].split('::')[-1]:f for f in cls.ir['profiles'][0]['functions']}
        selected_target=next(reference['id']for reference in cls.functions['selected_header']['source_references']if reference['external'])
        cls.selected_ir=extract_lifetime(*cls.inputs,selected_definitions=(selected_target,),**cls.options)

    def test_actual_source_prvalues_cleanup_and_checked_outcomes(self):
        for name in ('returned','temporary','return_unwind','defaulted_copy','defaulted_move','by_value_copy','by_value_prvalue'):
            with self.subTest(name=name):
                function = self.functions[name]
                self.assertEqual(function['closure_status'],'extracted',function)
                choices = [0] if name in {'return_unwind','by_value_copy','by_value_prvalue'} else []
                cases = [{'choices':choices,'kind':'normal','value':1}]
                if choices:cases.append({'choices':[1],'kind':'terminate' if name=='return_unwind' else 'normal',
                    **({}if name=='return_unwind'else{'value':1})})
                project = self.artifacts/name
                files,theorems = generate_component(self.ir,'c++23-dev',function['id'],
                    self.joined['c++23-dev',function['id']],self.contracts,project,
                    self.tools.antt_root,outcome_cases=cases)
                self.check_project(project,theorems)
                for value in (0,19,4294967295):
                    for timing in ('callee','full-expression'):
                        trace = execute(self.ir,'c++23-dev',function['id'],[value],parameter_destruction=timing)
                        self.assertEqual(trace['outcome'],{'kind':'normal','value':1},trace)
                # Independent executable traversal must retain exactly the same
                # allocation layout and source input mapping, without reading V.
                model = Reify(self.ir,'c++23-dev',function['id'],self.contracts)
                emitter = Emit(self.ir,'c++23-dev',function['id'],self.contracts)
                self.assertEqual(emitter.address,model.next_address)
                self.assertEqual(emitter.origins,model.origins)
                self.assertEqual(emitter.inputs,model.inputs)
                (project/'independent.rt').write_text(emitter.render())

    def test_actual_source_return_cleanup_compiler_boundary_is_separate(self):
        from cpp_contracts.lifetime.correspondence import compiler_correspondence
        positive = compiler_correspondence(self.ir,'c++23-dev',self.functions['return_unwind']['id'])
        self.assertEqual(positive['boundary'],'completed-result-throwing-return-cleanup')
        self.assertEqual(positive['status'],'unproved')
        self.assertFalse(positive['native_binary_acceptance'])
        self.assertTrue(any(item['function_id']==self.functions['failing_return']['id']
                            for item in positive['occurrences']))
        ordinary = compiler_correspondence(self.ir,'c++23-dev',self.functions['returned']['id'])
        self.assertEqual(ordinary['boundary'],'not-identified')
        self.assertFalse(ordinary['native_binary_acceptance'])

    def test_same_source_missing_and_late_result_cleanup_are_checked_mutants(self):
        # Candidate formal regressions: keep the actual C++/IR/contracts intact
        # and corrupt only this source-bound reifier transition. Never execute
        # these erroneous lifecycles in C++ or use them as an emitter model.
        from cpp_contracts.lifetime.algebra import code, cell, equal, lit
        from cpp_contracts.lifetime.counterevidence import generate as witness
        function=self.functions['return_unwind'];callee=self.functions['failing_return']['id']
        contract=self.joined['c++23-dev',function['id']]
        before=json.dumps(self.ir,sort_keys=True)
        original=Reify.protect_return_cleanup
        for mutation in ('omit','after-earlier'):
            def corrupt(model,destructor):
                if not model.call_stack or model.call_stack[-1]!=callee:
                    return original(model,destructor)
                if mutation=='omit' or destructor!=model.active[0]:
                    return destructor
                destroy,_=model.expression(model.result_cleanup_node)
                completed=equal(cell(model.result_destination.address),lit(2))
                # Deliberately late: Earlier observes count before Ticket ends.
                return code('cleanup',destructor,code('branch',completed,destroy,code('skip')))
            project=self.artifacts/('result-cleanup-mutant-'+mutation)
            with patch.object(Reify,'protect_return_cleanup',corrupt):
                generate_component(self.ir,'c++23-dev',function['id'],contract,self.contracts,project,
                    self.tools.antt_root,outcome_cases=[{'choices':[0],'kind':'normal','value':1},
                                                      {'choices':[1],'kind':'terminate'}])
            cache=project/'failed-proof-cache'
            process=subprocess.run([ANTT,'check','src'],cwd=project/'antt',
                env={**os.environ,'ANTT_CACHE_DIR':str(cache)},text=True,capture_output=True,timeout=120)
            (project/'wrong-original-contract.log').write_text(process.stdout+process.stderr)
            self.assertNotEqual(process.returncode,0)
            self.assertIn('NoProofFound',process.stdout+process.stderr)
            evidence=witness(self.ir,'c++23-dev',function['id'],contract,self.contracts,project,(19,),
                             self.tools.antt_root)
            self.check_project(evidence,('counterevidence.checked_counterexample',),negative=True)
            self.assertEqual(json.dumps(self.ir,sort_keys=True),before)

    def test_empty_aggregate_and_implicit_trivial_cleanup_are_source_checked(self):
        from cpp_contracts.ir.schema import walk_nodes
        for name in ('empty_result','empty_temporary'):
            function=self.functions[name]
            self.assertEqual(function['closure_status'],'extracted',function)
            project=self.artifacts/name
            _,theorems=generate_component(self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
                self.contracts,project,self.tools.antt_root,outcome_cases=[{'choices':[],'kind':'normal','value':1}])
            self.check_project(project,theorems)
            self.assertEqual(execute(self.ir,'c++23-dev',function['id'],[19])['outcome'],{'kind':'normal','value':1})
            model=Reify(self.ir,'c++23-dev',function['id'],self.contracts)
            emitter=Emit(self.ir,'c++23-dev',function['id'],self.contracts)
            self.assertEqual(model.origins,emitter.origins)
        function=self.functions['empty_double_cleanup']
        self.assertEqual(function['closure_status'],'extracted',function)
        project=self.artifacts/'empty-negative';contract=self.joined['c++23-dev',function['id']]
        generate_component(self.ir,'c++23-dev',function['id'],contract,self.contracts,project,self.tools.antt_root)
        evidence=generate_counterevidence(project,contract,4,source_arguments=(0,))
        self.check_project(evidence,('counterevidence.checked_lifetime_counterexample',),negative=True)
        changed=copy.deepcopy(self.ir)
        node=next(node for f in changed['profiles'][0]['functions']for node in walk_nodes(f['body'])
                  if node['op']=='aggregate-initialize')
        node['receiver']['type']['trivial_destruction']['aggregate']=False
        with self.assertRaises(IRError):validate(changed)

    def test_nrvo_checks_copy_and_elision_for_all_natural_choices(self):
        for name in ('nrvo_value','implicit_copy'):
            function=self.functions[name];self.assertEqual(function['closure_status'],'extracted',function)
            cases=[{'choices':[value]if name=='nrvo_value'else[],'kind':'normal','value':1}
                   for value in ((0,1)if name=='nrvo_value'else(0,))]
            project=self.artifacts/name
            _,theorems=generate_component(self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
                self.contracts,project,self.tools.antt_root,outcome_cases=cases)
            self.check_project(project,theorems)
            model=Reify(self.ir,'c++23-dev',function['id'],self.contracts)
            emitter=Emit(self.ir,'c++23-dev',function['id'],self.contracts)
            self.assertEqual(model.origins,emitter.origins)
            self.assertEqual(model.inputs,emitter.inputs)
            self.assertEqual(model.next_address,emitter.address)
            for value in (0,19,4294967295):
                for mode in ('copy','elide'):
                    self.assertEqual(execute(self.ir,'c++23-dev',function['id'],[value],nrvo=mode)['outcome'],
                                     {'kind':'normal','value':1})
            if name=='nrvo_value':
                self.assertEqual(model.inputs[1]['kind'],'optional-nrvo-elision')
                self.assertEqual({origin['branch_context'][-1]['alternative']for origin in model.origins
                                 if 'branch_context'in origin},{'copy','elide'})

    def test_selected_trivial_subobject_and_failed_nrvo_keep_storage_ownership(self):
        for name in ('implicit_member_copy','nrvo_failure'):
            function=self.functions[name];self.assertEqual(function['closure_status'],'extracted',function)
            model=Reify(self.ir,'c++23-dev',function['id'],self.contracts)
            emitter=Emit(self.ir,'c++23-dev',function['id'],self.contracts)
            self.assertEqual(model.origins,emitter.origins);self.assertEqual(model.inputs,emitter.inputs)
            cases=[]
            for vector in itertools.product((0,1),repeat=len(model.inputs)-1):
                case={'choices':list(vector),'kind':'normal','value':1}
                if name=='nrvo_failure':
                    alternative='elide'if vector[0]else'copy'
                    storage=next(i for i,item in enumerate(model.inputs[1:])
                        if item['kind']=='exception-storage-failure'
                        and item['branch_context'][-1]['alternative']==alternative)
                    if vector[storage]:case={'choices':list(vector),'kind':'terminate'}
                cases.append(case)
            project=self.artifacts/name
            _,theorems=generate_component(self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
                self.contracts,project,self.tools.antt_root,outcome_cases=cases)
            self.check_project(project,theorems)
            for mode in ('copy','elide'):
                self.assertEqual(execute(self.ir,'c++23-dev',function['id'],[19],nrvo=mode)['outcome'],
                    {'kind':'normal','value':1})

    def test_nrvo_has_checked_unbounded_full_store_relation(self):
        function=self.functions['nrvo_value'];project=self.artifacts/'nrvo-full-store'
        strategy=LifetimeStrategy(expected_outcomes={function['id']:[
            {'choices':[n],'kind':'normal','value':1}for n in (0,1)]})
        manifest=strategy.generate(self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
            self.contracts,project,self.tools.rattle_root,self.tools.antt_root)
        self.assertIn('cpp_contracts_checked.source_form',manifest.source_contracts)
        self.assertIn('cpp_contracts_checked.source_zero_tail',manifest.source_contracts)
        self.check_project(project,manifest.source_contracts)

    def test_nrvo_candidate_unwinds_before_return_without_double_cleanup(self):
        function=self.functions['nrvo_before_return'];self.assertEqual(function['closure_status'],'extracted',function)
        model=Reify(self.ir,'c++23-dev',function['id'],self.contracts)
        emitter=Emit(self.ir,'c++23-dev',function['id'],self.contracts)
        self.assertEqual(model.origins,emitter.origins);self.assertEqual(model.inputs,emitter.inputs)
        for policy in ('copy','elide'):
            trace=execute(self.ir,'c++23-dev',function['id'],[19],nrvo=policy)
            (self.artifacts/('early-unwind-'+policy+'.json')).write_text(json.dumps(trace,indent=2))
            self.assertEqual(trace['outcome'],{'kind':'normal','value':1},trace['outcome'])
        cases=[]
        for vector in itertools.product((0,1),repeat=len(model.inputs)-1):
            alternative='elide'if vector[0]else'copy'
            active=next(i for i,item in enumerate(model.inputs[1:])
                if item['kind']=='exception-storage-failure'and item['branch_context'][-1]['alternative']==alternative)
            cases.append({'choices':list(vector),'kind':'terminate'}if vector[active]else
                         {'choices':list(vector),'kind':'normal','value':1})
        project=self.artifacts/'early-unwind'
        _,theorems=generate_component(self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
            self.contracts,project,self.tools.antt_root,outcome_cases=cases)
        self.check_project(project,theorems)

    def test_missing_canonical_callee_keeps_structured_incomplete(self):
        from cpp_contracts.ir.execute import Completion
        from cpp_contracts.lifetime.execute import LifetimeMachine
        function=self.functions['selected_header']
        self.assertEqual(execute(self.ir,'c++23-dev',function['id'],[19])['outcome']['kind'],'incomplete')
        target=next(reference['id']for reference in function['source_references']if reference['external'])
        machine=LifetimeMachine(self.ir['profiles'][0]['functions'],10000,None,'c++23')
        with self.assertRaises(Completion)as caught:machine.call(target,[])
        self.assertEqual(caught.exception.kind,'incomplete')

    def test_new_record_rules_independent_cells_and_valid_native_policies(self):
        from cpp_contracts.lifetime.target import simplified_program
        receipts=[]
        names=('empty_result','empty_temporary','nrvo_value','implicit_copy','implicit_member_copy','nrvo_failure','nrvo_before_return')
        for name in names:
            function=self.functions[name];emitter=Emit(self.ir,'c++23-dev',function['id'],self.contracts)
            original=emitter.render();choices={'p'+str(i)for i,item in enumerate(emitter.inputs)
                                               if item['kind']!='source-parameter'}
            simplified,_=simplified_program(original,choices,emitter.address)
            def native(text,symbol):
                text=text.split('\n#[total]\nfn main()',1)[0]
                text=text.replace('#![targets("x86_64-linux")]','').replace('#[total]','')
                text=text.replace('pub fn verified(',f'fn {symbol}(')
                return '\n'.join(line for line in text.splitlines()if not line.strip().startswith('ensures'))
            checks=[];count=0
            for value in (0,19,4294967295):
                for vector in itertools.product((0,2,18446744073709551615),repeat=len(emitter.inputs)-1):
                    parameters=', '.join(map(str,(value,*vector)))
                    expected=1
                    if name in {'nrvo_failure','nrvo_before_return'}:
                        alternative='elide'if vector[0]else'copy'
                        active=next(i for i,item in enumerate(emitter.inputs[1:])
                            if item['kind']=='exception-storage-failure'
                            and item['branch_context'][-1]['alternative']==alternative)
                        if vector[active]:expected=3
                    checks.append(f'for cell in 0..{emitter.address+2}u64 {{ assert_eq!(original({parameters},cell),'
                                  f'simplified({parameters},cell),"{name} cell {{}}",cell); }}')
                    checks.append(f'assert_eq!(original({parameters},18446744073709551615),0);')
                    checks.append(f'assert_eq!(original({parameters},0),{expected});')
                    if expected==1:checks.append(f'assert_eq!(original({parameters},1),1);')
                    count+=1
            source=self.artifacts/(name+'-independent.rs');binary=self.artifacts/(name+'-independent')
            source.write_text(native(original,'original')+'\n'+native(simplified,'simplified')+
                              '\nfn main(){\n'+'\n'.join(checks)+'\n}\n')
            command=['rustc','--edition=2024','-Awarnings',str(source),'-o',str(binary)]
            compiled=subprocess.run(command,text=True,capture_output=True,timeout=120)
            (self.artifacts/(name+'-build.log')).write_text(compiled.stdout+compiled.stderr)
            self.assertEqual(compiled.returncode,0,compiled.stderr)
            process=subprocess.run([binary],text=True,capture_output=True,timeout=30)
            (self.artifacts/(name+'-runtime.log')).write_text(process.stdout+process.stderr)
            self.assertEqual(process.returncode,0,process.stderr)
            receipts.append({'name':name,'command':command,'executions':count,'cells_per_execution':emitter.address+2,
                'tail':18446744073709551615,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
                'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'build_exit':compiled.returncode,
                'runtime_exit':process.returncode})
        (self.artifacts/'new-record-runtime-receipt.json').write_text(json.dumps(receipts,indent=2))
        driver=self.artifacts/'new-record-valid.cc'
        driver.write_text('#include <initializer_list>\n#include "source/src/cases.cc"\n'
            'int main(){for(unsigned x:{0u,19u,4294967295u}){'+
            ''.join(f'if(record_results::{name}(x)!=1)return 1;'for name in names)+'}}\n')
        # Every function here has a valid C++ lifecycle. The separate negative
        # double-cleanup fixtures are checked only in the modeled machine.
        for policy in ('default','no-elide'):
            binary=self.artifacts/('new-record-native-'+policy)
            command=['clang++','-std=c++23','-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all']
            if policy=='no-elide':command.append('-fno-elide-constructors')
            compiled=subprocess.run([*command,str(driver),'-o',str(binary)],text=True,capture_output=True,timeout=120)
            (self.artifacts/('new-record-native-'+policy+'-build.log')).write_text(compiled.stdout+compiled.stderr)
            self.assertEqual(compiled.returncode,0,compiled.stderr)
            process=subprocess.run([binary],text=True,capture_output=True,timeout=30)
            (self.artifacts/('new-record-native-'+policy+'.log')).write_text(process.stdout+process.stderr)
            self.assertEqual(process.returncode,0,process.stderr)

    def test_selected_header_definition_is_checked_as_an_ordinary_callee(self):
        function=self.functions['selected_header']
        self.assertEqual(function['closure_status'],'incomplete')
        target=next(reference['id']for reference in function['source_references']if reference['external'])
        selected=self.selected_ir
        routed,_,_=source_inputs(*self.inputs,extension=LifetimeStrategy.extension,
            selected_definitions=(target,),**self.options)
        self.assertEqual(routed['implementation'],selected['implementation'])
        self.assertEqual(routed['selected_definitions'],[target])
        supporting=selected['profiles'][0]['supporting_definitions']
        self.assertEqual(len(supporting),1)
        self.assertEqual(supporting[0]['id'],target)
        self.assertEqual(supporting[0]['closure_status'],'extracted',supporting)
        self.assertFalse(any(dep['used_as_axiom']for dep in supporting[0]['dependencies']))
        project=self.artifacts/'selected-header'
        _,theorems=generate_component(selected,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
            self.contracts,project,self.tools.antt_root,outcome_cases=[{'choices':[],'kind':'normal','value':1}])
        self.check_project(project,theorems)
        from cpp_contracts.lifetime import extension
        from cpp_contracts.lifetime.adapters import ComponentAdapter
        adapter=ComponentAdapter(extension(),Reify,Path(__file__).parents[1]/'cpp_contracts/lifetime/Lifetime.antt')
        adapter.validate(selected)
        adapted=self.artifacts/'selected-header-adapter'
        _,theorems=generate_component(selected,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
            self.contracts,adapted,self.tools.antt_root,adapter=adapter,
            outcome_cases=[{'choices':[],'kind':'normal','value':1}])
        self.check_project(adapted,theorems)
        emitter=Emit(selected,'c++23-dev',function['id'],self.contracts)
        model=Reify(selected,'c++23-dev',function['id'],self.contracts)
        self.assertEqual(emitter.origins,model.origins)
        (project/'ir.json').write_text(json.dumps(selected,indent=2))

    def test_independent_store_runtime_and_nonzero_parameter_policies(self):
        sources=[];checks=[]
        for index,name in enumerate(('returned','temporary','return_unwind','defaulted_copy','defaulted_move',
                                     'by_value_copy','by_value_prvalue','selected_header','double_cleanup')):
            report=self.selected_ir if name=='selected_header'else self.ir
            emitter=Emit(report,'c++23-dev',self.functions[name]['id'],self.contracts)
            text=emitter.render().split('\n#[total]\nfn main()',1)[0]
            text=text.replace('#![targets("x86_64-linux")]','').replace('#[total]','')
            text=text.replace('pub fn verified(',f'fn case{index}(')
            sources.append('\n'.join(line for line in text.splitlines()if not line.strip().startswith('ensures')))
            count=len(emitter.inputs)-1
            for value in (0,19,4294967295):
                for policy in ((0,2,18446744073709551615)if count else(0,)):
                    args=[str(value)]+[str(policy)]*count
                    status=4 if name=='double_cleanup'else 3 if name=='return_unwind'and policy else 1
                    def call(cell):return f'case{index}('+', '.join(args+[str(cell)])+')'
                    checks.append(f'assert_eq!({call(0)},{status},"{name} status");')
                    if status==1:checks.append(f'assert_eq!({call(1)},1,"{name} value");')
                    checks.append(f'assert_eq!({call(18446744073709551615)},0,"{name} tail");')
        source=self.artifacts/'independent.rs';binary=self.artifacts/'independent'
        source.write_text('\n'.join(sources)+'\nfn main(){\n'+'\n'.join(checks)+'\n}\n')
        compiled=subprocess.run(['rustc','--edition=2024','-Awarnings',str(source),'-o',str(binary)],
            text=True,capture_output=True,timeout=120)
        (self.artifacts/'independent-build.log').write_text(compiled.stdout+compiled.stderr)
        self.assertEqual(compiled.returncode,0,compiled.stderr)
        process=subprocess.run([binary],text=True,capture_output=True,timeout=30)
        (self.artifacts/'independent.log').write_text(process.stdout+process.stderr)
        self.assertEqual(process.returncode,0,process.stderr)

    def test_false_completion_and_defaulted_rule_mutants_are_rejected(self):
        function=self.functions['returned'];project=self.artifacts/'wrong-completion'
        generate_component(self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
            self.contracts,project,self.tools.antt_root,outcome_cases=[{'choices':[],'kind':'normal','value':2}])
        process=subprocess.run([ANTT,'check','src'],cwd=project/'antt',env={**os.environ,
            'ANTT_CACHE_DIR':str(project/'proof-cache')},text=True,capture_output=True,timeout=120)
        (project/'rejected.log').write_text(process.stdout+process.stderr)
        self.assertNotEqual(process.returncode,0)
        self.assertIn('NoProofFound: in `expected_outcomes`',process.stdout+process.stderr)
        from cpp_contracts.ir.schema import walk_nodes
        mutated=copy.deepcopy(self.ir)
        member=next(node for f in mutated['profiles'][0]['functions']for node in walk_nodes(f['body'])
            if node['op']=='defaulted-body'and node['declaration']['rule']=='defaulted-scalar-copy')
        member['body']['statements'][0]['value']['place']['receiver']['variable']=member['declaration']['id']+'/self'
        with self.assertRaises(IRError):validate(mutated)
        mutated=copy.deepcopy(self.ir)
        destructor=next(node for f in mutated['profiles'][0]['functions']for node in walk_nodes(f['body'])
            if node['op']=='defaulted-body'and node['declaration']['kind']=='CXXDestructor')
        destructor['declaration']['rule']='defaulted-default-constructor'
        with self.assertRaises(IRError):validate(mutated)

    def test_duplicate_result_cleanup_has_checked_counterexample(self):
        function = self.functions['double_cleanup'];project = self.artifacts/'negative'
        contract = self.joined['c++23-dev',function['id']]
        generate_component(self.ir,'c++23-dev',function['id'],contract,self.contracts,project,self.tools.antt_root)
        evidence = generate_counterevidence(project,contract,4,source_arguments=(0,))
        self.check_project(evidence,('counterevidence.checked_lifetime_counterexample',),negative=True)

    def test_optional_nrvo_and_wrong_destination_are_rejected(self):
        function = self.functions['optional_nrvo']
        self.assertEqual(function['closure_status'],'unsupported',function)
        self.assertTrue(any('optional NRVO' in reason['reason'] for reason in function['unsupported']))
        mutated = copy.deepcopy(self.ir)
        def visit(value):
            if isinstance(value,dict):
                if value.get('op') == 'record-initializer':value['prvalue']['elision']='optional'
                for child in value.values():visit(child)
            elif isinstance(value,list):
                for child in value:visit(child)
        visit(mutated)
        with self.assertRaises(IRError):validate(mutated)

    def test_valid_cpp_prvalue_lifecycles(self):
        driver = self.artifacts/'driver.cc'
        driver.write_text('#include "source/src/cases.cc"\nint main(){for(unsigned x: {0u,19u,4294967295u})'
            '{if(record_results::returned(x)!=1||record_results::temporary(x)!=1||'
            'record_results::defaulted_copy(x)!=1||record_results::defaulted_move(x)!=1||'
            'record_results::by_value_copy(x)!=1||record_results::by_value_prvalue(x)!=1||'
            'record_results::selected_header(x)!=1)return 1;}}\n')
        # This supplements the checked model. It never executes the negative
        # double-destruction fixture or a dangling-lifetime access in C++.
        driver.write_text('#include <initializer_list>\n'+driver.read_text())
        binary = self.artifacts/'native'
        compiled = subprocess.run(['clang++','-std=c++23','-O1','-fsanitize=address,undefined',
            '-fno-sanitize-recover=all',str(driver),'-o',str(binary)],text=True,capture_output=True,timeout=120)
        (self.artifacts/'native-build.log').write_text(compiled.stdout+compiled.stderr)
        self.assertEqual(compiled.returncode,0,compiled.stderr)
        process = subprocess.run([binary],text=True,capture_output=True,timeout=30)
        (self.artifacts/'native.log').write_text(process.stdout+process.stderr)
        self.assertEqual(process.returncode,0,process.stderr)

    def test_pinned_cpp_return_unwind_codegen_divergence_is_explicit(self):
        # Clang 22 omits this result destructor (LLVM #12658/#124306).
        # [except.ctor]/2 requires it before unwinding Earlier; the source
        # model above checks that normative value 1. Retain the real native
        # disagreement as a toolchain limit, not as native acceptance of it.
        source = self.artifacts/'native-return-unwind.cc'
        source.write_text('#include <cstdio>\n#include "source/src/cases.cc"\n'
            'int main(){std::printf("%u\\n",record_results::return_unwind(19));}\n')
        binary = self.artifacts/'native-return-unwind'
        compiled = subprocess.run(['clang++','-std=c++23','-O0',str(source),'-o',str(binary)],
            text=True,capture_output=True,timeout=120)
        self.assertEqual(compiled.returncode,0,compiled.stderr)
        process = subprocess.run([binary],text=True,capture_output=True,timeout=30)
        (self.artifacts/'native-return-unwind-divergence.json').write_text(json.dumps({
            'normative_model_result':1,'native_stdout':process.stdout,'native_stderr':process.stderr,
            'native_exit':process.returncode,'native_acceptance':False,
            'standard':'https://eel.is/c++draft/except.ctor#2',
            'upstream':'https://github.com/llvm/llvm-project/issues/124306'},indent=2))
        self.assertEqual(process.returncode,0,process.stderr)
        self.assertEqual(process.stdout,'0\n','update the explicit compiler limitation if it is fixed')
