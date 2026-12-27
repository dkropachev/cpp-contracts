"""Real generic-lifetime proofs. Full source/MIR verification remains unproved."""
import json
import itertools
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.inventory import inventory
from cpp_contracts.lifetime.components import generate_component, generate_counterevidence
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification import assess_source_contracts, ProofTools
from cpp_contracts.verification.check import source_inputs
from cpp_contracts.verification.generate import Unsupported

ENVIRONMENT=Path(os.environ.get('CPP_CONTRACTS_ENVIRONMENT',Path(__file__).parents[1]/'environment'))
ANTT=Path(os.environ.get('ANTT','/usr/local/bin/antt'))
CORE=Path(os.environ.get('ANTT_CORE','/usr/local/bin/antt-core'))
RATTLE=Path(os.environ.get('RATTLE_SOURCE','/opt/rattle/rattle'))
POSITIVE=('normal','transfer','nested','exceptional','allocation_catch','exception_payload','initializer_failure','destructor_exception','escaping_payload','default_override','default_defaults','default_catch','default_twice','default_observe','default_observe_twice','zero_argument_cleanup','nested_subobject','partial_record','nested_move','nested_initializer_failure','nested_destructor_exception','nested_double_exception')
POST={'nested_move':'result == 1','nested_initializer_failure':'result == 1','nested_destructor_exception':'result == 1','nested_subobject':'result == old(input)','partial_record':'result == 0','zero_argument_cleanup':'result == 1','normal':'result == 1','transfer':'result == old(value)','nested':'result == 2','exceptional':'result == 1','allocation_catch':'result <= 1','exception_payload':'result == old(value)','initializer_failure':'result == 5','destructor_exception':'result == 1','default_override':'result == old(value)','default_catch':'result == 41','default_twice':'result == 4','default_defaults':'result == 2','default_observe':'result == 1','default_observe_twice':'result == 2'}



def expected_cases(name):
    if name == 'zero_argument_cleanup':
        name = 'normal'
    if name == 'nested_double_exception':
        return [{'choices':list(choices),'kind':'terminate'} for choices in itertools.product((0,1), repeat=3)]
    if name in {'nested_move','nested_initializer_failure','nested_destructor_exception'}:
        count = 1 if name == 'nested_move' else 2
        cases=[]
        for choices in itertools.product((0,1),repeat=count):
            case={'choices':list(choices)}
            if choices[0]:case.update(kind='exception',exception_type={'kind':'external-exception','cpp':'std::bad_alloc'})
            elif count == 2 and choices[1]:case.update(kind='terminate')
            else:case.update(kind='normal',value=1)
            cases.append(case)
        return cases
    if name == 'nested_subobject':
        return [{'choices':[], 'kind':'normal', 'value':{'entry':'input'}}]
    if name == 'partial_record':
        return [{'choices':[0], 'kind':'normal', 'value':0},
                {'choices':[1], 'kind':'exception', 'exception_type':{'kind':'external-exception','cpp':'std::bad_alloc'}}]
    counts={'normal':1,'transfer':1,'nested':2,'exceptional':2,'exception_payload':2,'allocation_catch':2,'initializer_failure':2,'destructor_exception':1,'escaping_payload':1,'default_override':0,'default_catch':1,'default_twice':0,'default_defaults':0,'default_observe':0,'default_observe_twice':0}
    cases=[]
    for choices in itertools.product((0,1),repeat=counts[name]):
        case={'choices':list(choices)}
        if name in {'default_override','default_defaults','default_twice','default_observe','default_observe_twice'}:
            case.update(kind='normal',value={'entry':'value'} if name=='default_override' else
                {'default_defaults':2,'default_twice':4,'default_observe':1,'default_observe_twice':2}[name])
        elif name=='default_catch':
            case.update(kind='terminate' if choices[0] else 'normal')
            if not choices[0]:case['value']=41
        elif name=='escaping_payload':
            if choices[0]:case.update(kind='terminate')
            else:case.update(kind='exception',value={'entry':'value'},exception_type={'kind':'integer','bits':32,'signed':False,'cpp':'unsigned int'})
        elif name=='destructor_exception':
            case.update(kind='terminate' if choices[0] else 'normal')
            if not choices[0]:case['value']=1
        elif choices[0]:
            if name=='allocation_catch':case.update(kind='normal',value=0)
            else:case.update(kind='exception',exception_type={'kind':'external-exception','cpp':'std::bad_alloc'})
        elif name=='nested' and choices[1]:
            case.update(kind='exception',exception_type={'kind':'external-exception','cpp':'std::bad_alloc'})
        elif len(choices)==2 and name!='nested' and choices[1]:case.update(kind='terminate')
        else:
            values={'normal':1,'transfer':{'entry':'value'},'nested':2,'exceptional':1,'exception_payload':{'entry':'value'},'allocation_catch':1,'initializer_failure':5}
            case.update(kind='normal',value=values[name])
        cases.append(case)
    return cases


def prepare_source(root, *, fixtures=None, postconditions=None):
    shutil.copytree(fixtures or Path(__file__).parent/'fixtures/lifetime',root)
    database=root/'compile_commands.json'
    database.write_text(json.dumps([{'directory':str(root),'file':'src/cases.cc','arguments':['clang++','-c','src/cases.cc']}]))
    inputs=(root,database,ENVIRONMENT/'profiles.json',ENVIRONMENT/'toolchain.lock.json')
    options={'selected_profiles':['c++23-dev'],'include_prefixes':['src']}
    original=inventory(*inputs,**options);scaffold(original)
    path=root/'src/cases.cc.contracts.hpp';text=path.read_text()
    for function in original['profiles'][0]['functions']:
        name=function['qualified_name'].split('::')[-1];declaration=stub(function)[0]
        throws='unsigned int : exception == value' if name=='escaping_payload' else 'false' if name in {'default_override','default_defaults','default_observe','default_observe_twice','default_catch','default_twice'} else 'true'
        invariant='//@ loop-invariant 0 : value <= 2\n' if name=='loop_cleanup' else ''
        postcondition='result == 1 && value == 2' if name=='loop_cleanup' else (postconditions or POST).get(name,'true')
        text=text.replace('//@ status pending\n'+declaration,'//@ status ready\n//@ requires true\n//@ ensures '+postcondition+'\n//@ throws '+throws+'\n//@ modifies nothing\n'+invariant+declaration)
    lines=text.splitlines()
    for i,line in enumerate(lines):
        if line.startswith('//@ type '):
            cpp=json.loads(line[len('//@ type '):])['cpp']
            if cpp=='lifetime_fixture::Owner':lines[i]+='\n//@ invariant self.state <= 1\n//@ ghost owns(self.resource)'
            elif cpp=='lifetime_fixture::BrokenMove':lines[i]+='\n//@ ghost owns(self.resource)'
    path.write_text('\n'.join(lines)+'\n')
    for args in (['git','init','-q',str(root)],['git','-C',str(root),'add','.'],['git','-C',str(root),'-c','user.name=Lifetime proof fixture','-c','user.email=lifetime@example.invalid','-c','commit.gpgsign=false','commit','-qm','Record actual C++ lifetime source and typed contracts']):
        subprocess.run(args,check=True,capture_output=True,timeout=60)
    return inputs,options


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(),'actual AnTT and both kernels are required')
class LifetimeComponentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            cls.artifacts=Path(retained).resolve();cls.artifacts.mkdir(parents=True,exist_ok=False)
        else:
            cls.temporary=tempfile.TemporaryDirectory();cls.addClassCleanup(cls.temporary.cleanup);cls.artifacts=Path(cls.temporary.name)
        cls.inputs,cls.options=prepare_source(cls.artifacts/'source')
        cls.tools=ProofTools(RATTLE,ANTT,CORE,Path('/usr/local/bin/bazel'),timeout=120)
        cls.ir,cls.contracts,cls.joined=source_inputs(*cls.inputs,extension=LifetimeStrategy.extension,**cls.options)
        cls.functions={f['qualified_name'].split('::')[-1]:f for f in cls.ir['profiles'][0]['functions']}

    def test_shared_actual_assessment_keeps_mir_and_global_unproved(self):
        expectations={self.functions[name]['id']:expected_cases(name) for name in POSITIVE}
        report=assess_source_contracts(*self.inputs,self.artifacts/'assessment',self.tools,strategy=LifetimeStrategy(expected_outcomes=expectations),**self.options)
        self.assertEqual(report['status'],'unproved')
        self.assertIn('cxx-scalar-exception-unwinding-v1',report['external_assumptions'])
        targets={f['qualified_name'].split('::')[-1]:f for f in report['profiles'][0]['functions']}
        for name in POSITIVE:
            item=targets[name]
            with self.subTest(name=name):
                self.assertEqual(item['outcome'],'unproved')
                checks=item['checks']
                for check in ('source_contract','source_contract_kernel','kernel:obligations.safety','kernel:obligations.ownership_cleanup','kernel:obligations.expected_outcomes'):
                    self.assertEqual(checks[check]['status'],'checked',checks)
                self.assertEqual(checks['ir_to_rattle_mir']['status'],'unproved')
        for name in ('double_cleanup','missing_cleanup','broken_ownership','use_after_lifetime','constructor_failure','parameter_uaf','nonvoid_fallthrough','default_uninitialized','nested_broken_ownership','nested_double_cleanup'):
            self.assertEqual(targets[name]['outcome'],'unproved')
            self.assertEqual(targets[name]['checks']['source_contract']['status'],'unproved')

    def test_source_layout_and_repeated_call_contexts_are_explicit(self):
        from cpp_contracts.lifetime.algebra import Reify
        model=Reify(self.ir,'c++23-dev',self.functions['default_twice']['id'],self.contracts)
        records=[record for record in model.record_layout() if record['usr'].endswith('@DefaultMembers')]
        self.assertEqual(len(records),2)
        self.assertEqual(records[0]['node'],records[1]['node'])
        self.assertNotEqual(records[0]['call_context']['sites'],records[1]['call_context']['sites'])
        for record in records:
            self.assertEqual(list(record['fields']),['first','second','cleanups','value'])
            self.assertEqual(record['call_context']['functions'][0],self.functions['default_twice']['id'])
            for field in record['fields'].values():
                self.assertEqual(field['source']['begin']['file'],'src/cases.cc')
                origin=next(origin for origin in model.origins if origin['address']==field['address'])
                self.assertEqual(origin['call_context'],record['call_context'])
        for binding in model.call_bindings:
            for parameter in binding['parameters']:
                if parameter['alias']:continue
                origin=next(origin for origin in model.origins if origin['address']==parameter['address'])
                self.assertEqual(origin['parameter']['parameter_id'],parameter['id'])
                self.assertEqual(origin['parameter']['index'],parameter['index'])
                self.assertEqual(origin['call_context'],binding['call_context'])

    def test_nested_field_paths_and_unbounded_environmental_statements(self):
        from cpp_contracts.lifetime.algebra import Reify
        model=Reify(self.ir,'c++23-dev',self.functions['nested_subobject']['id'],self.contracts)
        inner=next(record for record in model.record_layout() if record['usr'].endswith('@Inner'))
        value=next(origin for origin in model.origins if origin['address']==inner['fields']['value']['address'])
        self.assertEqual(len(value['field_path']),2)
        self.assertEqual([step['field_usr'].rsplit('@FI@',1)[-1] for step in value['field_path']],['inner','value'])
        self.assertEqual(value['root_address'],inner['root_address'])
        self.assertEqual(value['parent_address'],inner['address'])
        function=self.functions['normal'];project=self.artifacts/'unbounded-environment'
        files,theorems=generate_component(self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
            self.contracts,project,self.tools.antt_root,outcome_cases=expected_cases('normal'))
        statements=(project/'antt/src/Lib.antt').read_text()
        for name in ('source_contract','safety','ownership_cleanup','expected_outcomes'):
            statement=next(line for line in statements.splitlines() if line.startswith(name+' :'))
            self.assertIn('(p1 : ℕ)',statement)
            self.assertNotIn('p1 <',statement)
        self.assertIn('(suc failure1)',statements)
        self.check_project(project,theorems)

    def test_exact_normal_outcome_excludes_always_terminate_vacuity(self):
        function=self.functions['normal'];contract=self.joined['c++23-dev',function['id']]
        def outcomes(model,params,state):
            tag=model.type_tag({'kind':'external-exception','cpp':'std::bad_alloc'})
            return {'exact_outcome':f'(cond (eqb p1 0) (eqb ({state} 0) 1 && eqb ({state} 1) 1) (eqb ({state} 0) 2 && eqb ({state} 3) {tag}))'}
        project=self.artifacts/'exact-outcome'
        files,theorems=generate_component(self.ir,'c++23-dev',function['id'],contract,self.contracts,project,self.tools.antt_root,extra_claims=outcomes)
        self.check_project(project,theorems)

    def test_double_exception_has_checked_terminating_outcome(self):
        function=self.functions['double_exception'];contract=self.joined['c++23-dev',function['id']]
        def outcome(model,params,state):return {'double_unwind_terminates':f'eqb ({state} 0) 3'}
        project=self.artifacts/'double-unwind'
        files,theorems=generate_component(self.ir,'c++23-dev',function['id'],contract,self.contracts,project,self.tools.antt_root,extra_claims=outcome)
        self.check_project(project,theorems)

    def check_project(self,project,theorems,*,negative=False):
        cache=project/'proof-cache';cwd=project if negative else project/'antt'
        try:
            process=subprocess.run([ANTT,'check','src'],cwd=cwd,env={**os.environ,'ANTT_CACHE_DIR':str(cache)},text=True,capture_output=True,timeout=120)
        except subprocess.TimeoutExpired as error:
            def decoded(value):return value.decode(errors='replace') if isinstance(value,bytes) else value or ''
            (project/'antt-component.log').write_text(decoded(error.stdout)+decoded(error.stderr))
            (project/'antt-component-timeout.json').write_text(json.dumps({'timeout_seconds':120,'scope':'resource-unproved'}))
            raise
        (project/'antt-component.log').write_text(process.stdout+process.stderr)
        self.assertEqual(process.returncode,0,process.stderr)
        # A kernel invocation checks the whole cache. Ask it to print every
        # obligation together instead of repeating that same expensive check.
        command=[CORE,'--kernel','both','-j','2','--allow-native-ext','nat']
        for theorem in theorems:command+=['--show',theorem]
        command.append(str(cache))
        (project/'antt-core-components-command.json').write_text(json.dumps(list(map(str,command)),indent=2))
        checked=subprocess.run(command,cwd=project,text=True,capture_output=True,timeout=120)
        (project/'antt-core-components.log').write_text(checked.stdout+checked.stderr)
        self.assertEqual(checked.returncode,0,checked.stderr)
        self.assertIn('kernel: new',checked.stdout)
        self.assertIn('kernel: proved',checked.stdout)
        for theorem in theorems:
            self.assertRegex(checked.stdout,'"'+theorem.replace('.','\\.')+'"[^\\n]*\\n--[^\\n]*axioms: none')

    def test_checked_concrete_negative_witnesses(self):
        for name,status,leak in [('double_cleanup',4,False),('missing_cleanup',1,True),('broken_ownership',5,False),('use_after_lifetime',4,False),('constructor_failure',1,True),('parameter_uaf',4,False),('nonvoid_fallthrough',4,False),('default_uninitialized',4,False),('nested_broken_ownership',5,False),('nested_double_cleanup',4,False)]:
            with self.subTest(name=name):
                function=self.functions[name];contract=self.joined['c++23-dev',function['id']];project=self.artifacts/('witness-'+name)
                generate_component(self.ir,'c++23-dev',function['id'],contract,self.contracts,project,self.tools.antt_root)
                negative=generate_counterevidence(project,contract,status,source_arguments=tuple(0 for _ in function["parameters"]),require_leak=leak)
                self.check_project(negative,('counterevidence.checked_lifetime_counterexample',),negative=True)
                evidence=LifetimeStrategy().generate_counterexample(self.ir,'c++23-dev',function['id'],contract,
                    self.contracts,project,[0 for _ in function['parameters']],self.tools.antt_root)
                checked=self.tools.check_counterexample(evidence)
                self.assertEqual(checked['status'],'checked',checked)

    def test_false_counterexample_remains_unproved(self):
        function=self.functions['normal'];contract=self.joined['c++23-dev',function['id']]
        project=self.artifacts/'false-counterexample'
        generate_component(self.ir,'c++23-dev',function['id'],contract,self.contracts,project,self.tools.antt_root)
        evidence=LifetimeStrategy().generate_counterexample(self.ir,'c++23-dev',function['id'],contract,
            self.contracts,project,[0],self.tools.antt_root)
        self.assertEqual(self.tools.check_counterexample(evidence)['status'],'unproved')

    def test_nonvoid_fallthrough_rejects_normal_completion_claim(self):
        function=self.functions['nonvoid_fallthrough'];contract=self.joined['c++23-dev',function['id']]
        project=self.artifacts/'wrong-fallthrough-outcome'
        generate_component(self.ir,'c++23-dev',function['id'],contract,self.contracts,project,self.tools.antt_root,
            outcome_cases=[{'choices':[],'kind':'normal','value':0}])
        process=subprocess.run([ANTT,'check','src'],cwd=project/'antt',
            env={**os.environ,'ANTT_CACHE_DIR':str(project/'proof-cache')},text=True,capture_output=True,timeout=120)
        (project/'antt-rejected.log').write_text(process.stdout+process.stderr)
        self.assertNotEqual(process.returncode,0,'undefined fallthrough must not satisfy a normal outcome')
        self.assertIn('NoProofFound: in `expected_outcomes`',process.stdout+process.stderr)

    def test_full_strategy_emits_independent_executable_and_same_specification(self):
        function=self.functions['normal'];contract=self.joined['c++23-dev',function['id']]
        project=self.artifacts/'full-generation'
        manifest=LifetimeStrategy(expected_outcomes={function['id']:expected_cases('normal')}).generate(
            self.ir,'c++23-dev',function['id'],contract,self.contracts,project,self.tools.rattle_root,self.tools.antt_root)
        self.assertIn('src/main.rt',manifest.files)
        self.assertIn('specs/Lifetime.antt',manifest.files)
        executable=(project/'src/main.rt').read_text()
        self.assertIn('ensures { result ≡ specs.source p0 p1 cell_index }',executable)
        self.assertNotIn('__READ',executable)
        self.assertNotIn('__WRITE',executable)
        self.assertNotIn('__CHECKPOINT',executable)
        self.assertEqual((project/'specs/Lifetime.antt').read_bytes(),(project/'specification/src/Lifetime.antt').read_bytes())
        self.assertEqual((project/'specs/Lib.antt').read_text().split('abbrev pub program : Code\nprogram = ',1)[1].split('\n\n',1)[0],
            (project/'specification/src/Lib.antt').read_text().split('abbrev pub program : Code\nprogram = ',1)[1].split('\n\n',1)[0])
        # Generation itself is never an actual proof verdict.
        self.assertFalse(hasattr(manifest,'outcome'))
        self.assertIn('cpp_contracts_checked.source_form',manifest.source_contracts)
        self.assertIn('cpp_contracts_checked.source_zero_tail',manifest.source_contracts)
        self.check_project(project,manifest.source_contracts)

    def check_full_store(self,name):
        function=self.functions[name];contract=self.joined['c++23-dev',function['id']]
        project=self.artifacts/('full-state-'+name)
        manifest=LifetimeStrategy(expected_outcomes={function['id']:expected_cases(name)}).generate(
            self.ir,'c++23-dev',function['id'],contract,self.contracts,project,self.tools.rattle_root,self.tools.antt_root)
        self.check_project(project,manifest.source_contracts)

    # Each original target retains its entire model/domain and obligations.
    # Separate tests permit bounded scheduling without a combined timeout.
    def test_transfer_full_store(self):self.check_full_store('transfer')
    def test_exceptional_full_store(self):self.check_full_store('exceptional')
    def test_repeated_calls_full_store(self):self.check_full_store('default_observe_twice')
    def test_escaping_payload_full_store(self):self.check_full_store('escaping_payload')
    def test_nested_move_full_store(self):self.check_full_store('nested_move')

    def test_recursive_subobject_has_checked_full_store_relation(self):
        function=self.functions['nested_subobject'];project=self.artifacts/'full-state-nested-subobject'
        manifest=LifetimeStrategy(expected_outcomes={function['id']:expected_cases('nested_subobject')}).generate(
            self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
            self.contracts,project,self.tools.rattle_root,self.tools.antt_root)
        self.check_project(project,manifest.source_contracts)

    def test_return_bridge_supports_context_universes_and_unbounded_selectors(self):
        # This checks the generic proof utility, not C++/MIR correspondence.
        # Its context is in Type l while its observation is in Type 0, just
        # like the actual MIR return goal. Coverage includes an arbitrary tail.
        from cpp_contracts.lifetime.fullstate import RETURN_BRIDGE_RULES
        project=self.artifacts/'return-bridge-rules';source=project/'antt/src'
        source.mkdir(parents=True)
        (project/'antt/antt-project.json').write_text(json.dumps({'name':'bridge_test',
            'mounts':{'std':str(self.tools.antt_root/'lib'),
                      'native':str(self.tools.antt_root/'lib/native')},
            'native-extensions':['nat']}))
        (source/'Lib.antt').write_text('''from Prim.Native.Nat use ℕ, zero, suc, ◌<◌, ◌≤◌
from std.Path use ◌≡◌, refl, ap
'''+RETURN_BRIDGE_RULES+'''
pub record Context {𝓁} (A : Type 𝓁) : Type 𝓁 where
  opaque : A
  index : ℕ
abbrev pub goal {𝓁} : (A : Type 𝓁) → Type 𝓁
goal A = (known : Context A) → known.index ≡ known.index
pub selected {𝓁} : {A : Type 𝓁} → (index : ℕ) → restricted (goal A) refl (λ known. known.index ≡ index)
unfolding restricted
selected index known is = refl
pub tail {𝓁} : {A : Type 𝓁} → restricted (goal A) refl (λ known. 3 ≤ known.index)
unfolding restricted
tail known outside = refl
pub all_selectors {𝓁} : {A : Type 𝓁} → goal A
unfolding restricted
all_selectors known = coverage 3 known.index _ (λ index small is. selected index known is) (λ outside. tail known outside)
''')
        self.check_project(project,('bridge_test.all_selectors','bridge_test.coverage'))

    def test_parameter_free_source_cleanup_has_checked_full_store_relation(self):
        # This real source entry checks helper/constructor/destructor closure
        # and both allocation outcomes without source-parameter hypotheses.
        function = self.functions['zero_argument_cleanup']
        self.assertEqual(function['parameters'], [])
        project = self.artifacts/'full-state-zero-argument'
        manifest = LifetimeStrategy(expected_outcomes={function['id']:expected_cases('zero_argument_cleanup')}).generate(
            self.ir, 'c++23-dev', function['id'], self.joined['c++23-dev', function['id']],
            self.contracts, project, self.tools.rattle_root, self.tools.antt_root)
        self.check_project(project, manifest.source_contracts)

    def test_wrong_full_store_summary_is_rejected(self):
        function=self.functions['normal'];contract=self.joined['c++23-dev',function['id']]
        project=self.artifacts/'wrong-full-store-summary'
        LifetimeStrategy().generate(self.ir,'c++23-dev',function['id'],contract,self.contracts,
            project,self.tools.rattle_root,self.tools.antt_root)
        path=project/'specification/src/Lib.antt';text=path.read_text()
        needle='(cond (eqb cell_index 0) 1 '
        self.assertIn(needle,text)
        path.write_text(text.replace(needle,'(cond (eqb cell_index 0) 2 ',1))
        process=subprocess.run([ANTT,'check','src'],cwd=project/'specification',
            env={**os.environ,'ANTT_CACHE_DIR':str(project/'proof-cache')},text=True,capture_output=True,timeout=120)
        (project/'antt-rejected.log').write_text(process.stdout+process.stderr)
        self.assertNotEqual(process.returncode,0)
        self.assertIn('source_form',process.stdout+process.stderr)

    @unittest.skipUnless(shutil.which('rustc'),'the accepted image Rust compiler is required')
    def test_independent_executable_native_outcomes(self):
        # The emitted store machine contains only safe unsigned scalar code.
        # Even negative modeled paths execute no native dangling-pointer access.
        from cpp_contracts.lifetime.rattle import Emit
        from cpp_contracts.lifetime.target import simplified_program
        sources=[];checks=[];cases=0;groups=[]
        names=(*POSITIVE,'double_cleanup','missing_cleanup','broken_ownership','use_after_lifetime',
            'constructor_failure','parameter_uaf','nonvoid_fallthrough','default_uninitialized','nested_broken_ownership','nested_double_cleanup')
        for index,name in enumerate(names):
            source_begin,check_begin,case_begin=len(sources),len(checks),cases
            function=self.functions[name];emitter=Emit(self.ir,'c++23-dev',function['id'],self.contracts)
            original=emitter.render()
            choices={'p'+str(i)for i,item in enumerate(emitter.inputs)if item['kind']!='source-parameter'}
            simplified,_=simplified_program(original,choices,emitter.address)
            def native(text,function_name):
                code=text.split('\n#[total]\nfn main()',1)[0]
                code=code.replace('#![targets("x86_64-linux")]','').replace('#[total]','')
                code=code.replace('pub fn verified(',f'fn {function_name}(')
                return '\n'.join(line for line in code.splitlines()if not line.strip().startswith('ensures'))
            code=native(original,f'case{index}')
            sources.append(code)
            sources.append(native(simplified,f'simplified{index}'))
            for value in (0,19,4294967295):
                arguments=['false' if p['type']['kind']=='bool'else str(value) for p in function['parameters']]
                outcomes=expected_cases(name)if name in POSITIVE else [{'choices':[0]*(len(emitter.inputs)-len(arguments))}]
                for outcome in outcomes:
                    failure_value=1 if value==0 else 2 if value==19 else 18446744073709551615
                    params=arguments+[str(failure_value if v else 0) for v in outcome['choices']]
                    def call(cell):return f'case{index}('+', '.join(params+[str(cell)])+')'
                    for cell in (*range(emitter.address+2),18446744073709551615):
                        candidate=f'simplified{index}('+', '.join(params+[str(cell)])+')'
                        checks.append(f'assert_eq!({call(cell)},{candidate},"full store {name} cell {cell}");')
                    if name in POSITIVE:
                        status={'normal':1,'exception':2,'terminate':3}[outcome['kind']]
                        checks.append(f'assert_eq!({call(0)},{status});')
                        if 'value'in outcome:
                            expected=value if isinstance(outcome['value'],dict)else outcome['value']
                            checks.append(f'assert_eq!({call(1)},{expected});')
                        if outcome['kind']=='exception':
                            tag=emitter.tags[json.dumps(outcome['exception_type'],sort_keys=True)]
                            checks.append(f'assert_eq!({call(3)},{tag});')
                    else:
                        status={'double_cleanup':4,'missing_cleanup':1,'broken_ownership':5,'use_after_lifetime':4,
                            'constructor_failure':1,'parameter_uaf':4,'nonvoid_fallthrough':4,'default_uninitialized':4,
                            'nested_broken_ownership':5,'nested_double_cleanup':4}[name]
                        checks.append(f'assert_eq!({call(0)},{status});')
                    cases+=1
            groups.append({'name':name,'sources':sources[source_begin:],'checks':checks[check_begin:],
                           'cases':cases-case_begin})
        source=self.artifacts/'independent-executable.rs';binary=self.artifacts/'independent-executable'
        source.write_text('\n'.join(sources)+'\nfn main() {\n'+'\n'.join(checks)+f'\nprintln!("{cases} modeled executions");\n}}\n')
        # Retain the byte-identical whole corpus, but compile small independent
        # groups so ordinary native checking fits the 8GiB development limit.
        # Every emitted/simplified body and every original assertion appears
        # once in a fresh batch; no previous target executable is reused.
        manifest=[];build_logs=[];native_logs=[]
        compiler=Path(subprocess.check_output(['rustup','which','rustc'],text=True,timeout=30).strip())
        tool={'path':str(compiler),'sha256':hashlib.sha256(compiler.read_bytes()).hexdigest(),
              'version':subprocess.check_output(['rustc','-vV'],text=True,timeout=30)}
        for start in range(0,len(groups),4):
            batch=groups[start:start+4];stem=self.artifacts/f'independent-executable-{start//4}'
            batch_source=stem.with_suffix('.rs')
            count=sum(group['cases']for group in batch)
            batch_source.write_text('\n'.join(text for group in batch for text in group['sources'])+
                '\nfn main() {\n'+'\n'.join(text for group in batch for text in group['checks'])+
                f'\nprintln!("{count} modeled executions");\n}}\n')
            compiled=subprocess.run(['rustc','--edition=2024','-Awarnings',str(batch_source),'-o',str(stem)],
                text=True,capture_output=True,timeout=120)
            stem.with_suffix('.build.log').write_text(compiled.stdout+compiled.stderr)
            self.assertEqual(compiled.returncode,0,f'{batch_source}: {compiled.stderr}')
            process=subprocess.run([stem],text=True,capture_output=True,timeout=60)
            stem.with_suffix('.native.log').write_text(process.stdout+process.stderr)
            self.assertEqual(process.returncode,0,f'{batch_source}: {process.stderr}')
            build_logs.append(compiled.stdout+compiled.stderr);native_logs.append(process.stdout+process.stderr)
            manifest.append({'targets':[group['name']for group in batch],'cases':count,
                'assertions':sum(len(group['checks'])for group in batch),'tool':tool,
                'source_sha256':hashlib.sha256(batch_source.read_bytes()).hexdigest(),
                'executable_sha256':hashlib.sha256(stem.read_bytes()).hexdigest(),
                'build_exit':compiled.returncode,'native_exit':process.returncode})
        self.assertEqual([name for batch in manifest for name in batch['targets']],list(names))
        self.assertEqual(sum(batch['cases']for batch in manifest),cases)
        self.assertEqual(sum(batch['assertions']for batch in manifest),len(checks))
        (self.artifacts/'independent-executable-batches.json').write_text(json.dumps(manifest,indent=2))
        (self.artifacts/'independent-executable-build.log').write_text(''.join(build_logs))
        (self.artifacts/'independent-executable-native.log').write_text(''.join(native_logs))
