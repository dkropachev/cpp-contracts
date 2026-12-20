"""Actual record-return source obligations; full MIR acceptance is separate."""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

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
                'by_value_copy','by_value_prvalue','selected_header')})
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
        # Clang 22 omits this result destructor (LLVM #51523/#124306).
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
