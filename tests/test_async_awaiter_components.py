"""Actual coroutine-fixture callees; complete suspended-frame proof is pending."""
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.asynchronous.language import FrameExtension, FrameReify, component_adapter, frame_implementation, validate
from cpp_contracts.asynchronous.proofs import AsyncProofStrategy
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.verification import assess_source_contracts, ProofTools
from cpp_contracts.verification.check import source_inputs
from test_asynchronous import FIXTURES
from test_lifetime_components import prepare_source, ANTT, CORE, RATTLE

NAMES=('awaiter_completed','awaiter_abandoned','awaiter_exception')


@unittest.skipUnless(ANTT.is_file() and CORE.is_file() and os.environ.get('LIBCLANG_LIBRARY'),
                     'actual accepted source and proof tools required')
class AwaiterComponents(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            cls.artifacts=Path(retained).resolve();cls.artifacts.mkdir(parents=True,exist_ok=False)
        else:
            cls.temporary=tempfile.TemporaryDirectory();cls.addClassCleanup(cls.temporary.cleanup)
            cls.artifacts=Path(cls.temporary.name)
        fixture=cls.artifacts/'fixture';shutil.copytree(FIXTURES/'decomposition',fixture)
        shutil.copyfile(FIXTURES/'src/coroutines.cc',fixture/'src/coroutines.cc')
        cls.inputs,cls.options=prepare_source(cls.artifacts/'source',fixtures=fixture,
            postconditions={name:'result == input' for name in NAMES})
        # The shared fixture helper marks only the cases.cc sidecar ready. The
        # original coroutine fixture bodies and sidecars retain their statuses.
        cls.ir,cls.contracts,cls.joined=source_inputs(*cls.inputs,extension=FrameExtension,**cls.options)
        cls.profile=next(profile for profile in cls.ir['profiles'] if profile['id']=='c++23-dev')
        cls.functions={f['qualified_name'].split('::')[-1]:f for f in cls.profile['functions']}
        cls.expected={};cls.models={}
        for name in NAMES:
            function=cls.functions[name]
            model=FrameReify(cls.ir,'c++23-dev',function['id'],cls.contracts,
                validator=validate,implementation=frame_implementation)
            choices=[row for row in model.inputs if row['kind']!='source-parameter']
            # Source exception 64 is executed in awaiter_exception. Guard throws
            # remain present in every environmental vector, even when unreachable.
            throws={node['id']:node for f in cls.profile['functions'] for node in walk_nodes(f['body']) if node['op']=='throw'}
            active=[i for i,row in enumerate(choices) if throws[row['node']]['value'].get('value')==64]
            if len(active)!=int(name=='awaiter_exception'):raise AssertionError('actual throw64 source occurrence differs')
            cases=[]
            for bits in itertools.product((0,1),repeat=len(choices)):
                case={'choices':list(bits)}
                if active and bits[active[0]]:case['kind']='terminate'
                else:case.update(kind='normal',value={'entry':'input'})
                cases.append(case)
            cls.models[name]=model;cls.expected[function['id']]=cases
        (cls.artifacts/'inputs.json').write_text(json.dumps({'implementation':cls.ir['implementation'],
            'source_revision':cls.ir['source_revision'],
            'original_coroutine_source_sha256':hashlib.sha256((FIXTURES/'src/coroutines.cc').read_bytes()).hexdigest(),
            'expected_outcomes':cls.expected,'source_inputs':{name:cls.models[name].inputs for name in NAMES}},indent=2))
        cls.tools=ProofTools(RATTLE,ANTT,CORE,Path('/usr/local/bin/bazel'),timeout=120)

    def assessment(self):
        cls=type(self)
        if not hasattr(cls,'report'):
            cls.report=assess_source_contracts(*self.inputs,self.artifacts/'assessment',self.tools,
                strategy=AsyncProofStrategy(adapter=component_adapter(),expected_outcomes=self.expected,
                    factor_targets=[self.functions[name]['id'] for name in NAMES]),**self.options)
        return cls.report

    def test_actual_callee_completion_cleanup_and_exception_are_checked(self):
        report=self.assessment();self.assertEqual(report['status'],'unproved')
        selected=next(profile for profile in report['profiles'] if profile['id']=='c++23-dev')
        for name in NAMES:
            item=next(row for row in selected['functions'] if row['target_id']==self.functions[name]['id'])
            for check in ('source_contract','source_contract_kernel','kernel:obligations.safety',
                          'kernel:obligations.ownership_cleanup','kernel:obligations.expected_outcomes'):
                with self.subTest(name=name,check=check):self.assertEqual(item['checks'][check]['status'],'checked',item['checks'])
            self.assertEqual(item['outcome'],'unproved')
            self.assertEqual(item['checks']['ir_to_rattle_mir']['status'],'unproved')
        # This is callee decomposition, never an upgrade of either coroutine.
        for name in ('suspend_with_owner','suspend_with_temporary'):
            self.assertEqual(self.functions[name]['extraction_status'],'unsupported')

    def test_valid_compiled_callee_supplement_matches(self):
        root=self.artifacts/'source'
        self.assertEqual((root/'src/coroutines.cc').read_bytes(),(FIXTURES/'src/coroutines.cc').read_bytes())
        driver=self.artifacts/'driver.cc';driver.write_text('#include '+json.dumps(str(root/'src/cases.cc'))+'\nint main() {\n'+
            '\n'.join('if (coroutine_fixture::'+name+'(123u) != 123u) return '+str(i+1)+';' for i,name in enumerate(NAMES))+'\n}\n')
        checked=subprocess.run(['clang++','-std=c++23','-O1',str(driver),'-o',str(self.artifacts/'valid-callees')],
            capture_output=True,text=True,timeout=60)
        (self.artifacts/'native-build.log').write_text(checked.stdout+checked.stderr)
        self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)
        checked=subprocess.run([str(self.artifacts/'valid-callees')],capture_output=True,text=True,timeout=60)
        (self.artifacts/'native-run.json').write_text(json.dumps({'exit_code':checked.returncode,'stdout':checked.stdout,'stderr':checked.stderr}))
        self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)


if __name__=='__main__':unittest.main()
