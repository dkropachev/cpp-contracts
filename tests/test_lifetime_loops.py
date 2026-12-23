"""Actual source-linked induction and rejected incomplete expansions."""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import test_lifetime_components as components
from test_lifetime_components import prepare_source, expected_cases, ANTT, CORE, RATTLE
from cpp_contracts.lifetime import extension
from cpp_contracts.lifetime.loops import nodes
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification import ProofTools
from cpp_contracts.verification.check import source_inputs
from cpp_contracts.verification.generate import Unsupported


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), 'actual AnTT and both kernels required')
class LifetimeLoopTests(unittest.TestCase):
    check_project=components.LifetimeComponentTests.check_project

    @classmethod
    def setUpClass(cls):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            cls.artifacts=Path(retained+'-loops').resolve();cls.artifacts.mkdir(exist_ok=False)
        else:
            cls.temporary=tempfile.TemporaryDirectory();cls.addClassCleanup(cls.temporary.cleanup)
            cls.artifacts=Path(cls.temporary.name)
        cls.inputs,cls.options=prepare_source(cls.artifacts/'source')
        cls.ir,cls.contracts,cls.joined=source_inputs(*cls.inputs,extension=extension(),**cls.options)
        cls.function=next(f for f in cls.ir['profiles'][0]['functions']if f['qualified_name']=='lifetime_fixture::loop_cleanup')
        cls.loop=next(node for node in nodes(cls.function['body'])if node['op']=='while')
        cls.contract=cls.joined['c++23-dev',cls.function['id']]
        cls.tools=ProofTools(RATTLE,ANTT,CORE,Path('/usr/local/bin/bazel'),timeout=120)

    def generate(self,name,bound=2,contract=None):
        project=self.artifacts/name
        strategy=LifetimeStrategy(loop_bounds={self.loop['id']:bound},
            expected_outcomes={self.function['id']:expected_cases('normal')})
        manifest=strategy.generate(self.ir,'c++23-dev',self.function['id'],contract or self.contract,
            self.contracts,project,self.tools.rattle_root,self.tools.antt_root)
        return project,manifest,strategy

    def elaborate(self,project):
        checked=subprocess.run([ANTT,'check','src'],cwd=project/'antt',text=True,capture_output=True,timeout=120,
            env={**os.environ,'ANTT_CACHE_DIR':str(project/'proof-cache')})
        (project/'loop-elaboration.log').write_text(checked.stdout+checked.stderr)
        return checked

    def test_actual_loop_has_checked_trace_and_complete_outcomes(self):
        project,manifest,_=self.generate('positive')
        self.check_project(project,manifest.source_contracts)
        self.assertIn('obligations.loop_0_trace',manifest.source_contracts)
        self.assertIn('obligations.loop_bound_complete',manifest.source_contracts)
        encoding=json.loads((project/'specification/inputs/encoding.json').read_text())
        self.assertEqual(encoding['loops'][0]['node'],self.loop['id'])
        self.assertEqual(encoding['loops'][0]['source'],self.loop['source'])
        self.assertEqual(encoding['loops'][0]['bound'],2)
        statements=(project/'antt/src/Lib.antt').read_text()
        self.assertIn('(true) ≡ true',statements)
        self.assertIn('loop_0_trace : (p0 : ℕ) (p1 : ℕ)',statements)

    def test_too_small_bound_is_unproved_and_not_a_counterexample(self):
        project,_,strategy=self.generate('short-bound',bound=1)
        checked=self.elaborate(project)
        self.assertNotEqual(checked.returncode,0)
        self.assertIn('loop_bound_complete',checked.stdout+checked.stderr)
        evidence=strategy.generate_counterexample(self.ir,'c++23-dev',self.function['id'],self.contract,
            self.contracts,project,[0],self.tools.antt_root)
        self.assertEqual(self.tools.check_counterexample(evidence)['status'],'unproved')

    def test_wrong_backedge_invariant_is_rejected(self):
        inputs,options=prepare_source(self.artifacts/'wrong-invariant-source')
        sidecar=inputs[0]/'src/cases.cc.contracts.hpp'
        text=sidecar.read_text();self.assertEqual(text.count('loop-invariant 0 : value <= 2'),1)
        sidecar.write_text(text.replace('loop-invariant 0 : value <= 2','loop-invariant 0 : value < 2'))
        for command in (['git','-C',str(inputs[0]),'add','.'],['git','-C',str(inputs[0]),'-c','user.name=Lifetime loop fixture',
                '-c','user.email=lifetime@example.invalid','-c','commit.gpgsign=false','commit','-qm','Record false backedge invariant']):
            subprocess.run(command,check=True,capture_output=True,timeout=60)
        ir,contracts,joined=source_inputs(*inputs,extension=extension(),**options)
        project=self.artifacts/'wrong-invariant'
        LifetimeStrategy(loop_bounds={self.loop['id']:2},expected_outcomes={self.function['id']:expected_cases('normal')}).generate(
            ir,'c++23-dev',self.function['id'],joined['c++23-dev',self.function['id']],contracts,project,
            self.tools.rattle_root,self.tools.antt_root)
        checked=self.elaborate(project)
        self.assertNotEqual(checked.returncode,0)
        self.assertIn('source_contract',checked.stdout+checked.stderr)

    def test_location_and_configuration_do_not_guess_a_loop(self):
        contract=copy.deepcopy(self.contract)
        contract['predicates']['loop-invariant'][0]['loop_source']['line']+=1
        with self.assertRaisesRegex(Unsupported,'original while location'):
            self.generate('wrong-location',contract=contract)
        with self.assertRaises(ValueError):LifetimeStrategy(loop_bounds={self.loop['id']:True})
        with self.assertRaises(ValueError):LifetimeStrategy(loop_bounds=False)
        with self.assertRaisesRegex(Unsupported,'original canonical while'):
            LifetimeStrategy(loop_bounds={'unknown':2}).generate_source_contracts(self.ir,'c++23-dev',self.function['id'],self.contract,
                self.contracts,self.artifacts/'unknown-loop',self.tools.rattle_root,self.tools.antt_root)
        with self.assertRaisesRegex(Unsupported,'explicit canonical-ID bound'):
            LifetimeStrategy().generate_source_contracts(self.ir,'c++23-dev',self.function['id'],self.contract,
                self.contracts,self.artifacts/'no-bound',self.tools.rattle_root,self.tools.antt_root)

    @unittest.skipUnless(shutil.which('clang++') and shutil.which('rustc'),'native image compilers required')
    def test_valid_native_loop_and_independent_target_cells(self):
        project,_,_=self.generate('native')
        main=self.artifacts/'native-main.cc'
        main.write_text('#include "source/src/cases.cc"\nint main() { for (unsigned value : {0u,1u,4294967295u}) if (lifetime_fixture::loop_cleanup(value)!=1u) return 1; }\n'.replace(
            '#include "source/src/cases.cc"','#include <initializer_list>\n#include "source/src/cases.cc"'))
        commands=[]
        def run(command):
            commands.append(list(map(str,command)))
            process=subprocess.run(command,text=True,capture_output=True,timeout=120)
            self.assertEqual(process.returncode,0,process.stdout+process.stderr)
            return process.stdout+process.stderr
        run(['clang++','-std=c++23','-fsanitize=address','-fno-omit-frame-pointer',str(main),'-o',str(self.artifacts/'native-cpp')])
        cpp=run([str(self.artifacts/'native-cpp')])
        def plain(text,name):
            text=text.split('\n#[total]\nfn main()')[0].replace('#![targets("x86_64-linux")]','').replace('#[total]','')
            text=text.replace('pub fn verified(',f'fn {name}(')
            return '\n'.join(line for line in text.splitlines()if not line.strip().startswith('ensures'))
        encoding=json.loads((project/'specification/inputs/encoding.json').read_text())
        cells=max(origin['address']+4 for origin in encoding['origins'])
        rust=self.artifacts/'native-target.rs'
        rust.write_text(plain((project/'specification/inputs/imperative.rt').read_text(),'original')+'\n'+
            plain((project/'src/main.rt').read_text(),'optimized')+f'''\nfn main() {{
for value in [0u32,1u32,u32::MAX] {{ for failure in [0u64,1u64,2u64,u64::MAX] {{
for index in 0u64..{cells+3}u64 {{ assert_eq!(original(value,failure,index),optimized(value,failure,index)); }}
assert_eq!(optimized(value,failure,0),if failure==0 {{1}} else {{2}});
if failure==0 {{ assert_eq!(optimized(value,failure,1),1); assert_eq!(optimized(value,failure,8),2); }}
}} }} }}\n''')
        run(['rustc','--edition=2024','-Awarnings',str(rust),'-o',str(self.artifacts/'native-target')])
        target=run([str(self.artifacts/'native-target')])
        (self.artifacts/'native-receipt.json').write_text(json.dumps({'commands':commands,'cpp_log':cpp,
            'target_log':target,'cell_comparisons':12*(cells+3),'scope':'valid C++ lifecycle paths and safe generated scalar machines; supplemental'},indent=2))
