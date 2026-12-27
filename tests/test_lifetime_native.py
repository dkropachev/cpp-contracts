"""The actual instantiated body runs ordinary callees, never a template axiom."""
import copy
import json
import os
import subprocess
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.contracts import lint
from cpp_contracts.inventory import inventory, SourceContext, canonical_identity, function_cursors
from cpp_contracts.ir import IRError, validate_lifecycle_capture_receipt
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import extract_lifetime, execute, current_implementation
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.schema import validate
from cpp_contracts.lifetime.components import generate_component, generate_counterevidence
import test_lifetime_components as component_tests
from test_lifetime_components import prepare_source, ANTT, CORE


class NativeLifetimeTests(unittest.TestCase):
    check_project=component_tests.LifetimeComponentTests.check_project

    @classmethod
    def setUpClass(cls):
        retained=(os.environ.get('CPP_CONTRACTS_NATIVE_LIFETIME_ARTIFACTS')
                  or os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS'))
        if retained:
            cls.artifacts=Path(retained);cls.artifacts.mkdir(parents=True,exist_ok=False)
        else:
            temporary=tempfile.TemporaryDirectory();cls.addClassCleanup(temporary.cleanup)
            cls.artifacts=Path(temporary.name)
        cls.inputs,cls.options=prepare_source(cls.artifacts/'source',
            fixtures=Path(__file__).parent/'fixtures/lifetime-native')
        c=IRClang();source=SourceContext(cls.inputs[0],('src',))
        selected=set();owners=set()
        with c.parse(cls.inputs[0]/'src/cases.cc',['-std=c++23']) as tu:
            pending=[cursor for cursor,_ in function_cursors(c,tu,source)]
            while pending:
                node=pending.pop();target=c.getCursorReferenced(node)
                if c.kind(target)in{'CXXConstructor','CXXMethod'} and source.extent(c,target)['begin']['file']=='support.hh':
                    identity=canonical_identity(c,target,source)[0];selected.add(identity)
                    if c.kind(target)=='CXXConstructor':owners.add(identity)
                pending.extend(c.children(node))
        cls.selection=tuple(sorted(selected));cls.owners=(sorted(owners)[0],)
        cls.capture_receipts=[]
        cls.ir=extract_lifetime(*cls.inputs,**cls.options,selected_definitions=cls.selection,
            native_lifecycle_owners=cls.owners,native_lifecycle_receipts=cls.capture_receipts)
        (cls.artifacts/'ir.json').write_text(json.dumps(cls.ir,indent=2))
        (cls.artifacts/'capture-receipts.json').write_text(json.dumps(cls.capture_receipts,indent=2))
        cls.contracts=lint(inventory(*cls.inputs,**cls.options))
        (cls.artifacts/'contracts.json').write_text(json.dumps(cls.contracts,indent=2))
        cls.functions={f['qualified_name']:f for f in cls.ir['profiles'][0]['functions']}
        cls.joined={e['target_id']:e for e in cls.contracts['contracts'] if e['profile_id']=='c++23-dev'}
        assert cls.contracts['status']=='passed',cls.contracts

    @unittest.skipUnless(ANTT.is_file() and CORE.is_file(), 'actual AnTT and both kernels required')
    def test_caller_owned_unsigned_update_and_cleanup(self):
        inputs, options = prepare_source(
            self.artifacts / 'count-source', fixtures=Path(__file__).parent / 'fixtures/lifetime-borrowed',
            postconditions={'update_count': 'result == (old(allowed) ? machine(old(initial) + 1) : old(initial))'})
        ir = extract_lifetime(*inputs, **options)
        contracts = lint(inventory(*inputs, **options))
        self.assertEqual(contracts['status'], 'passed')
        caller, = [f for f in ir['profiles'][0]['functions'] if f['qualified_name'] == 'update_count']
        contract, = [c for c in contracts['contracts'] if c['target_id'] == caller['id']
                     and c['profile_id'] == 'c++23-dev']

        def claims(model, params, state):
            self.assertEqual([(p['name'], p['type']['bits']) for p in model.inputs],
                             [('initial', 64), ('allowed', 1)])
            self.assertIsNone(model.entry_layout)
            record, = model.record_layout()
            root = record['address']
            count = record['fields']['count']['address']
            untouched = record['fields']['untouched']['address']
            # Observe retained model cells, never a C++ read after destruction.
            # State 4 is destroyed. Both scalar lifetime flags and all three
            # storage flags must be clear when the caller returns.
            released = [(root, 4), (root + 3, 0), (count + 1, 0), (count + 3, 0),
                        (untouched + 1, 0), (untouched + 3, 0)]
            boundary = '(source 18446744073709551615 1)'
            return {
                'normal_count': (f'eqb ({state} 0) 1 && eqb ({state} {count}) ({state} 1)'
                                 f' && eqb ({state} {untouched}) 17'),
                'released': ' && '.join(f'eqb ({state} {cell}) {expected}' for cell, expected in released),
                'wrap': (f'eqb ({boundary} 0) 1 && eqb ({boundary} 1) 0'
                         f' && not (eqb ({boundary} 1) (18446744073709551615 + 1))'),
            }

        project = self.artifacts / 'count-proof'
        _, theorems = generate_component(ir, 'c++23-dev', caller['id'], contract, contracts, project,
                                         Path('/opt/rattle/antt'), extra_claims=claims)
        self.assertEqual(set(theorems), {'obligations.' + name for name in
                         ('source_contract', 'safety', 'ownership_cleanup', 'normal_count', 'released', 'wrap')})
        self.check_project(project, theorems)

    def test_actual_body_closure_cleanup_and_independent_emitter(self):
        p=self.ir['profiles'][0]
        self.assertEqual(p['status'],'extracted',p.get('reason'))
        native,=p['native_supporting_definitions'];self.assertEqual(native['closure_status'],'extracted',native)
        d=native['native_lifecycle_definition'];self.assertNotEqual(d['id'],d['source_id'])
        self.assertTrue(any(n['op']=='native-lifecycle-body' for n in walk_nodes(native['body'])))
        self.assertTrue(all(not edge['used_as_axiom'] for edge in native['dependencies']))
        for name,delta in [('native_normal',1),('native_cancel',0),('native_move',1),('native_exception',1)]:
            f=self.functions[name];self.assertEqual(f['closure_status'],'extracted',f)
            model=Reify(self.ir,'c++23-dev',f['id'],self.contracts)
            emitter=Emit(self.ir,'c++23-dev',f['id'],self.contracts)
            self.assertEqual(model.origins,emitter.origins);self.assertEqual(model.inputs,emitter.inputs)
            self.assertEqual(model.next_address,emitter.address)
            (self.artifacts/(name+'.rt')).write_text(emitter.render())
            for value in (0,19,2**32-1):
                result=execute(self.ir,'c++23-dev',f['id'],[value])
                self.assertEqual(result['outcome'],{'kind':'normal','value':(value+delta)%2**32})
                self.assertFalse(result['live_resources'])
        self.assertEqual(self.ir['implementation'],current_implementation(
            selected_definitions=self.selection,native_lifecycle_owners=self.owners))
        self.assertNotEqual(self.ir['implementation'],current_implementation(selected_definitions=self.selection))

    def test_translation_receiver_field_and_cleanup_mutations_are_rejected(self):
        for mutation in ('condition','callback','binding','cleanup','owner','parameters'):
            bad=copy.deepcopy(self.ir);native=bad['profiles'][0]['native_supporting_definitions'][0]
            wrapper=next(n for n in walk_nodes(native['body'])if n['op']=='native-lifecycle-body')
            if mutation=='condition':
                node=next(n for n in walk_nodes(wrapper['body'])if n['op']=='unary');node['operator']='+'
            elif mutation=='callback':
                next(n for n in walk_nodes(wrapper['body'])if n['op']=='call')['target']='clang:'+'0'*64
            elif mutation=='binding':wrapper['definition_fingerprint']='0'*64
            elif mutation=='cleanup':native['body']['cleanups']=[]
            elif mutation=='parameters':native['parameters']=[]
            else:
                caller=next(f for f in bad['profiles'][0]['functions']if f['qualified_name']=='native_normal')
                record=next(n['variable']['type']for n in walk_nodes(caller['body'])if n['op']=='construct')
                record['destructor']='native-lifecycle:'+'0'*64
            with self.subTest(mutation=mutation),self.assertRaises(IRError):validate(bad)

    def test_fresh_semantic_ir_equal_and_both_full_capture_receipts_retained(self):
        receipts=[]
        replay=extract_lifetime(*self.inputs,**self.options,selected_definitions=self.selection,
            native_lifecycle_owners=self.owners,native_lifecycle_receipts=receipts)
        (self.artifacts/'replay-ir.json').write_text(json.dumps(replay,indent=2))
        (self.artifacts/'replay-capture-receipts.json').write_text(json.dumps(receipts,indent=2))
        self.assertEqual(self.ir,replay)
        self.assertEqual(len(self.capture_receipts),1)
        self.assertEqual(len(receipts),1)
        descriptor=self.ir['profiles'][0]['native_supporting_definitions'][0]['native_lifecycle_definition']
        for receipt in [*self.capture_receipts,*receipts]:
            validate_lifecycle_capture_receipt(receipt,descriptor=descriptor)
            bad=copy.deepcopy(receipt);bad['fingerprint']='0'*64
            with self.assertRaises(IRError):validate_lifecycle_capture_receipt(bad,descriptor=descriptor)
        self.assertNotEqual(self.capture_receipts,receipts)
        self.assertNotIn('capture_receipt',json.dumps(self.ir))

    @unittest.skipUnless(ANTT.is_file()and CORE.is_file(),'actual AnTT and both kernels required')
    def test_four_source_cleanup_paths_have_checked_nonvacuous_outcomes(self):
        for name in ('native_observe','native_observe_cancel','native_observe_move','native_observe_exception'):
            f=self.functions[name];self.assertEqual(f['closure_status'],'extracted',f)
            choices=Reify(self.ir,'c++23-dev',f['id'],self.contracts).inputs[1:]
            self.assertEqual(len(choices),1 if name=='native_observe_exception' else 0)
            cases=[{'choices':[],'kind':'normal','value':1}]
            if choices:cases=[{'choices':[0],'kind':'normal','value':1},{'choices':[1],'kind':'terminate'}]
            project=self.artifacts/name
            _,theorems=generate_component(self.ir,'c++23-dev',f['id'],self.joined[f['id']],self.contracts,
                project,Path('/opt/rattle/antt'),outcome_cases=cases)
            self.check_project(project,theorems)

    @unittest.skipUnless(ANTT.is_file()and CORE.is_file(),'actual AnTT and both kernels required')
    def test_native_double_cleanup_has_checked_model_witness_and_wrong_outcome_rejects(self):
        f=self.functions['native_double_cleanup'];contract=self.joined[f['id']]
        project=self.artifacts/'double-cleanup-witness'
        generate_component(self.ir,'c++23-dev',f['id'],contract,self.contracts,project,Path('/opt/rattle/antt'))
        evidence=generate_counterevidence(project,contract,4,source_arguments=(0,))
        self.check_project(evidence,('counterevidence.checked_lifetime_counterexample',),negative=True)
        f=self.functions['native_observe'];project=self.artifacts/'wrong-outcome'
        generate_component(self.ir,'c++23-dev',f['id'],self.joined[f['id']],self.contracts,project,
            Path('/opt/rattle/antt'),outcome_cases=[{'choices':[],'kind':'normal','value':2}])
        process=subprocess.run([ANTT,'check','src'],cwd=project/'antt',
            env={**os.environ,'ANTT_CACHE_DIR':str(project/'proof-cache')},text=True,capture_output=True,timeout=120)
        (project/'rejected.log').write_text(process.stdout+process.stderr)
        self.assertNotEqual(process.returncode,0)
        self.assertIn('NoProofFound',process.stdout+process.stderr)
        self.assertIn('expected_outcomes',process.stdout+process.stderr)

    def test_valid_native_and_independent_runtime_keep_cleanup_outcomes(self):
        from cpp_contracts.lifetime.target import simplified_program
        import hashlib
        import itertools
        receipts=[]
        for name,delta in [('native_normal',1),('native_cancel',0),('native_move',1),('native_exception',1)]:
            emitter=Emit(self.ir,'c++23-dev',self.functions[name]['id'],self.contracts)
            original=emitter.render();choices={'p'+str(i)for i,item in enumerate(emitter.inputs)if item['kind']!='source-parameter'}
            simplified,_=simplified_program(original,choices,emitter.address)
            def rust(text,symbol):
                text=text.split('\n#[total]\nfn main()',1)[0]
                text=text.replace('#![targets("x86_64-linux")]','').replace('#[total]','')
                text=text.replace('pub fn verified(',f'fn {symbol}(')
                return '\n'.join(line for line in text.splitlines()if not line.strip().startswith('ensures'))
            checks=[];executions=0
            for value in (0,19,4294967295):
                for vector in itertools.product((0,2,18446744073709551615),repeat=len(emitter.inputs)-1):
                    args=', '.join(map(str,(value,*vector)));status=3 if any(vector)else 1
                    checks.append(f'for cell in 0..{emitter.address+2}u64 {{assert_eq!(original({args},cell),simplified({args},cell));}}')
                    checks.append(f'assert_eq!(original({args},0),{status});')
                    if status==1:checks.append(f'assert_eq!(original({args},1),{(value+delta)%2**32});')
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
            receipts.append({'name':name,'executions':executions,'cells_per_execution':emitter.address+2,
                'tail':18446744073709551615,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
                'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'command':command})
        driver=self.artifacts/'valid-native.cc';binary=self.artifacts/'valid-native'
        driver.write_text('#include <initializer_list>\n#include "source/src/cases.cc"\n'
            'int main(){for(unsigned x:{0u,19u,4294967295u}){'+
            ''.join(f'if({name}(x)!=x+{delta}u)return 1;'for name,delta in
                [('native_normal',1),('native_cancel',0),('native_move',1),('native_exception',1)])+'}}\n')
        command=['clang++','-std=c++23','-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all',str(driver),'-o',str(binary)]
        compiled=subprocess.run(command,text=True,capture_output=True,timeout=120)
        (self.artifacts/'native-build.log').write_text(compiled.stdout+compiled.stderr)
        self.assertEqual(compiled.returncode,0,compiled.stderr)
        process=subprocess.run([binary],text=True,capture_output=True,timeout=30)
        (self.artifacts/'native.log').write_text(process.stdout+process.stderr)
        self.assertEqual(process.returncode,0,process.stderr)
        (self.artifacts/'runtime-receipt.json').write_text(json.dumps(receipts,indent=2))


class NativeGetterTests(unittest.TestCase):
    def test_instantiated_conversion_and_private_base(self):
        from cpp_contracts.inventory.extract import digest
        from cpp_contracts.lifetime.borrowed_capture import BorrowedCapture
        from cpp_contracts.lifetime.borrowed_paths import observe_borrowed_getter

        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'read.cc'
            path.write_text("""
                struct Base { bool flag; bool read() const noexcept { return flag; } };
                template<class T> struct Box : private Base {
                    explicit operator bool() const noexcept { return this->read(); }
                };
                struct Owner {
                    virtual ~Owner() {}
                    Box<int> member;
                    bool get() const noexcept { return bool(member); }
                };
                bool use(const Owner& o) { return o.get(); }
            """)
            c = IRClang()

            def visit(node):
                yield node
                for child in c.children(node):
                    yield from visit(child)

            with c.parse(path, ['-std=c++23']) as tu:
                self.assertFalse(tu.diagnostics())
                cap = BorrowedCapture(c, tu, SourceContext(directory, ('read.cc',)))
                owner, = [x for x in c.children(c.getTranslationUnitCursor(tu.handle))
                          if c.string(c.getCursorSpelling(x)) == 'Owner']
                getter, = [x for x in c.children(owner) if c.kind(x) == 'CXXMethod']
                root = cap.method(getter)
                method = getter
                for i in range(2):
                    call, = [x for x in visit(method) if c.kind(x) == 'CallExpr']
                    method = c.getCursorDefinition(c.getCursorReferenced(call))
                    cap.method(method)
                    if i == 0:
                        base = cap.record(cap.base(c.getCursorSemanticParent(method), 'Base'))
                bodies = list(cap.bodies.values())
                calls = [n['occurrence_id'] for _, b in bodies for n in b['nodes'] if n['kind'] == 'CallExpr']
                member, = cap.records[root]['fields']
                field, = cap.records[base]['fields']
                leaf = bodies[-1][1]['nodes'][-1]

            def observe():
                return observe_borrowed_getter(
                    cap.records, cap.buffers, receiver=root, scalar='bool', bodies=bodies,
                    path=[('field', member['usr']), ('base', base), ('field', field['usr'])],
                    reviewed_digest=digest(cap.records), reviewed_body_digests=list(map(digest, bodies)),
                    call_occurrences=calls, field_occurrences=[leaf['occurrence_id']])

            self.assertEqual(observe()['offset_bytes'], 8)
            leaf['referenced'] = member
            with self.assertRaises(IRError):
                observe()
