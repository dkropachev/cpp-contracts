"""Actual promise bare throw: dynamic payload/type, nested handlers and termination."""
import itertools
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from cpp_contracts.asynchronous.language import FrameExtension, FrameReify, component_adapter, frame_implementation, validate
from cpp_contracts.asynchronous.proofs import AsyncProofStrategy
from cpp_contracts.verification import assess_source_contracts, ProofTools
from cpp_contracts.verification.check import source_inputs
from test_asynchronous import FIXTURES
from test_lifetime_components import prepare_source, ANTT, CORE, RATTLE

NAMES=('rethrow_through_promise','nested_exception_restore','no_active_exception')


@unittest.skipUnless(ANTT.is_file() and CORE.is_file() and os.environ.get('LIBCLANG_LIBRARY'),
                     'accepted source and both proof kernels required')
class RethrowComponents(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            cls.artifacts=Path(retained).resolve();cls.artifacts.mkdir(parents=True,exist_ok=False)
        else:
            cls.temporary=tempfile.TemporaryDirectory();cls.addClassCleanup(cls.temporary.cleanup)
            cls.artifacts=Path(cls.temporary.name)
        fixture=cls.artifacts/'fixture';shutil.copytree(FIXTURES/'exceptions',fixture)
        shutil.copyfile(FIXTURES/'src/coroutines.cc',fixture/'src/coroutines.cc')
        cls.inputs,cls.options=prepare_source(cls.artifacts/'source',fixtures=fixture,
            postconditions={name:'result == input'for name in NAMES})
        cls.ir,cls.contracts,cls.joined=source_inputs(*cls.inputs,extension=FrameExtension,**cls.options)
        cls.profile=next(profile for profile in cls.ir['profiles']if profile['id']=='c++23-dev')
        cls.functions={f['qualified_name'].split('::')[-1]:f for f in cls.profile['functions']}
        cls.expected={};cls.models={}
        for name in NAMES:
            f=cls.functions[name]
            if f['closure_status']!='extracted':raise AssertionError((name,f['unsupported'],f['dependencies']))
            model=FrameReify(cls.ir,'c++23-dev',f['id'],cls.contracts,
                validator=validate,implementation=frame_implementation)
            choices=[row for row in model.inputs if row['kind']!='source-parameter']
            if any(row['kind']!='exception-storage-failure'for row in choices):raise AssertionError(choices)
            if len(choices)!={'rethrow_through_promise':1,'nested_exception_restore':2,'no_active_exception':0}[name]:
                raise AssertionError(choices)
            cases=[]
            for bits in itertools.product((0,1),repeat=len(choices)):
                case={'choices':list(bits),'kind':'terminate'}
                if name!='no_active_exception'and not any(bits):case.update(kind='normal',value={'entry':'input'})
                cases.append(case)
            cls.models[name]=model;cls.expected[f['id']]=cases
        cls.tools=ProofTools(RATTLE,ANTT,CORE,Path('/usr/local/bin/bazel'),timeout=120)
        (cls.artifacts/'inputs.json').write_text(json.dumps({'implementation':cls.ir['implementation'],
            'source_revision':cls.ir['source_revision'],'expected_outcomes':cls.expected,
            'source_inputs':{name:cls.models[name].inputs for name in NAMES}},indent=2))

    def test_actual_promise_rethrow_and_nested_restore_are_both_kernel_checked(self):
        report=assess_source_contracts(*self.inputs,self.artifacts/'assessment',self.tools,
            strategy=AsyncProofStrategy(adapter=component_adapter(),expected_outcomes=self.expected,
                factor_targets=[self.functions[name]['id']for name in NAMES]),**self.options)
        self.assertEqual(report['status'],'unproved')
        profile=next(p for p in report['profiles']if p['id']=='c++23-dev')
        for name in NAMES:
            result=next(row for row in profile['functions']if row['target_id']==self.functions[name]['id'])
            for check in ('source_contract','source_contract_kernel','kernel:obligations.safety',
                          'kernel:obligations.ownership_cleanup','kernel:obligations.expected_outcomes'):
                with self.subTest(name=name,check=check):self.assertEqual(result['checks'][check]['status'],'checked',result['checks'])
            self.assertEqual(result['checks']['ir_to_rattle_mir']['status'],'unproved')
        # The actual canonical promise source body, rather than an intrinsic,
        # contains the rethrow interpreted by the installed adapter.
        promise=next(f for f in self.profile['functions']if f['qualified_name'].endswith('::unhandled_exception'))
        from cpp_contracts.ir.schema import walk_nodes
        self.assertTrue(any(n['op']=='coro-rethrow'for n in walk_nodes(promise['body'])))
        self.assertTrue(all(self.functions[name]['closure_status']=='unsupported'for name in ('suspend_with_owner','suspend_with_temporary')))

    def test_valid_native_calls_preserve_outer_scalar_exception(self):
        source=self.artifacts/'source/src/cases.cc';driver=self.artifacts/'driver.cc'
        driver.write_text('#include '+json.dumps(str(source))+'\nint main() {\n'+
            '\n'.join('if (coroutine_fixture::'+name+'('+str(value)+'u) != '+str(value)+'u) return 1;'
                for name in NAMES[:2]for value in (0,19,4294967295))+'\n}\n')
        checked=subprocess.run(['clang++','-std=c++23','-O1',str(driver),'-o',str(self.artifacts/'valid-rethrow')],
            text=True,capture_output=True,timeout=60)
        (self.artifacts/'native-build.log').write_text(checked.stdout+checked.stderr)
        self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)

        checked=subprocess.run([str(self.artifacts/'valid-rethrow')],text=True,capture_output=True,timeout=60)
        (self.artifacts/'native-run.json').write_text(json.dumps({'exit_code':checked.returncode,'stdout':checked.stdout,'stderr':checked.stderr}))
        self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)

    def test_real_checker_refuses_wrong_payload_and_false_success(self):
        for name in ('rethrow_through_promise','no_active_exception'):
            function=self.functions[name];cases=copy.deepcopy(self.expected[function['id']])
            if name=='no_active_exception':cases=[{'choices':[],'kind':'normal','value':{'entry':'input'}}]
            else:
                for case in cases:
                    if case['kind']=='normal':case['value']=63
            project=self.artifacts/('wrong-outcome-'+name)
            AsyncProofStrategy(adapter=component_adapter(),expected_outcomes={function['id']:cases},
                factor_targets=[function['id']]).generate_source_contracts(
                    self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],self.contracts,
                    project,self.tools.rattle_root,self.tools.antt_root)
            checked=subprocess.run([ANTT,'check','src'],cwd=project/'antt',text=True,capture_output=True,
                timeout=120,env={**os.environ,'ANTT_CACHE_DIR':str(project/'failed-cache')})
            (project/'refused-outcome.log').write_text(checked.stdout+checked.stderr)
            self.assertEqual(checked.returncode,1,checked.stdout+checked.stderr)
            self.assertIn('expected_outcomes',checked.stdout+checked.stderr)


if __name__=='__main__':unittest.main()
