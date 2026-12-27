"""Pure borrowed-entry unit tests over explicitly constructed IR operands.

No frontend, proof tool, C++ target, source capture or acceptance is run here.
Production extraction validation is not replaced by these test operands.
"""
import copy
import json
import tempfile
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cpp_contracts.lifetime.algebra import Reify, Unsupported, code, expr, lit
from cpp_contracts.lifetime.borrowed import PredicateEntry
from cpp_contracts.lifetime.components import predicate
from cpp_contracts.lifetime.entry import describe, field_binding, getter_expression, static_store_bound
from cpp_contracts.lifetime.fullstate import generate as fullstate
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.target import Parser, execute as execute_target

U32={'kind':'integer','bits':32,'signed':False,'cpp':'unsigned int'}
BOOL={'kind':'bool','bits':1,'signed':False}
SOURCE={'begin':{'file':'src/cases.cc','line':7,'column':5,'offset':0},
        'end':{'file':'src/cases.cc','line':7,'column':40,'offset':35}}
RECORD={'kind':'record','id':'unit-record','usr':'unit-record-usr','cpp':'Counter',
        'fields':[{'name':name,'usr':'unit-field-'+name,'type':U32,'source':SOURCE}
                  for name in ('value','untouched')], 'destructor':'unit-destructor'}
REFERENCE={'kind':'reference','referent':RECORD,'category':'lvalue'}


def node(op,type_=None,**data):
    return {'op':op,'type':type_ or {'kind':'void'},'id':'unit-'+op,'source':SOURCE,**data}


def operands():
    receiver={'id':'unit-self','name':'self','type':REFERENCE,'source':SOURCE}
    argument={'id':'unit-input','name':'input','type':U32,'source':SOURCE}
    ref=node('record-reference',RECORD,variable=receiver['id'])
    field=node('field',U32,receiver=ref,name='value',requires=[])
    value=node('load',U32,place=node('variable',U32,variable=argument['id']),requires=[])
    assigned=node('assign',U32,operator='=',place=field,value=value)
    body=node('scope',statements=[node('evaluate',expression=assigned),
        node('return',value=node('load',U32,place=field,requires=[]))],cleanup={})
    root={'id':'unit-set','parameters':[receiver,argument],'result_type':U32,
          'body':body,'noexcept':True,'closure_status':'extracted',
          'source_fingerprint':'unit-source','dependency_fingerprint':'unit-deps'}
    getter_self={**receiver,'id':'unit-get-self'}
    getter_field=node('field',U32,receiver=node('record-reference',RECORD,variable=getter_self['id']),
                      name='value',requires=[])
    getter={'id':'unit-get','parameters':[getter_self],'result_type':U32,
        'body':node('scope',statements=[node('return',value=node('load',U32,place=getter_field,requires=[]))],cleanup={}),
        'noexcept':True,'closure_status':'extracted','source_fingerprint':'unit-get-source',
        'dependency_fingerprint':'unit-get-deps'}
    contracts={'types':[],'contracts':[{'target_id':getter['id'],'profile_id':'unit-profile',
        'pure':True,'status':'pending','source_fingerprint':getter['source_fingerprint'],
        'dependency_fingerprint':getter['dependency_fingerprint']}]}
    for function in (root,getter):function.update(owner=SOURCE['begin'],observing_contexts=[],source_references=[])
    report={'implementation':{'test':'explicit unit operand'},'source_revision':'unit-only-not-Git',
        'source_root':'/unit-fixture','profiles':[{'id':'unit-profile','input_fingerprint':'unit-only',
        'status':'extracted','functions':[root,getter]}]}
    return report,contracts


def reify(report,contracts):
    # Explicit unit-only adapter callbacks; no report is certified or passed to
    # the installed high-level verifier with this synthetic implementation.
    return Reify(report,'unit-profile','unit-set',contracts,validator=lambda _:None,
                 implementation=lambda:report['implementation'])


class BorrowedEntryTests(unittest.TestCase):
    def models(self):
        report,contracts=operands()
        return reify(report,contracts),Emit(report,'unit-profile','unit-set',contracts)

    def test_independent_import_associations_and_no_borrowed_cleanup(self):
        model,target=self.models()
        self.assertEqual(model.origins,target.origins)
        self.assertEqual(model.inputs,target.inputs)
        self.assertEqual(model.next_address,target.address)
        receiver=model.entry_bindings['unit-self']
        self.assertIs(model.root_bindings['unit-self'],receiver)
        self.assertEqual(model.inputs[0]['kind'],'entry-state')
        self.assertEqual(model.inputs[1]['kind'],'entry-lifetime')
        self.assertEqual(model.inputs[model.parameter_inputs['unit-input']]['parameter'],'unit-input')
        self.assertEqual(model.origins[0]['entry_parameter']['id'],'unit-self')
        # The independent generated store must retain the borrowed lifetime;
        # a different initial initialization bit is a universal input, not zero.
        text=target.render(); start=text.index('\n{\nlet mut m0')
        parser=Parser(text[start:text.index('\n}\n\n#[total]',start)+2].strip())
        statements=parser.block()
        initial={f'p{i}':('bool',False)if item['type']['kind']=='bool'and item['kind']!='proof-observation-selector'
                 else ('num',0) for i,item in enumerate(target.inputs)}
        for i,item in enumerate(target.inputs):
            if item['kind']=='entry-state':initial[f'p{i}']=('num',2)
            elif item['kind']in {'entry-lifetime','entry-storage'}:initial[f'p{i}']=('bool',True)
        initial['p'+str(target.parameter_inputs['unit-input'])]=('num',37);initial['cell_index']=('num',receiver.address+3)
        result=execute_target(statements,initial,{})
        self.assertEqual(result['$result'],('num',1))
        initial['cell_index']=('num',receiver.fields['value'].address)
        self.assertEqual(execute_target(statements,initial,{})['$result'],('num',37))
        initial['cell_index']=('num',receiver.fields['value'].address+2)
        self.assertEqual(execute_target(statements,initial,{})['$result'],('num',1))

    def test_all_object_metadata_is_input_and_damaged_storage_is_not_assumed_live(self):
        model,target=self.models()
        self.assertEqual(len(model.entry_layout['objects']),3)
        for start in (0,4,8):
            kinds=[item['kind']for item in model.inputs[start:start+4]]
            self.assertEqual(kinds[1:],['entry-lifetime','entry-initialized','entry-storage'])
        self.assertEqual(model.inputs[0]['kind'],'entry-state')
        self.assertEqual(model.inputs[4]['kind'],'entry-value')
        for damaged in ('entry-state','entry-lifetime','entry-storage'):
            text=target.render();start=text.index('\n{\nlet mut m0')
            parser=Parser(text[start:text.index('\n}\n\n#[total]',start)+2].strip())
            statements=parser.block();initial={}
            for i,item in enumerate(target.inputs):
                if item['type']['kind']=='bool'and item['kind']!='proof-observation-selector':
                    initial[f'p{i}']=('bool',True)
                else:initial[f'p{i}']=('num',2 if item['kind']=='entry-state'else 0)
                if item['kind']==damaged and (not item.get('path')if damaged=='entry-state'
                        else item.get('path')==model.entry_layout['fields'][0]['path']):
                    initial[f'p{i}']=('num',0)if damaged=='entry-state'else ('bool',False)
            initial['cell_index']=('num',0)
            self.assertEqual(execute_target(statements,initial,{})['$result'],('num',4),damaged)

    def test_tail_value_is_not_zero_and_all_selectors_remain(self):
        model,target=self.models();text=target.render()
        self.assertIn('else {p'+str(target.frame_input)+'}',text)
        executable,proof,mirror=fullstate(text,target.inputs,target.address)
        self.assertIn('else {p'+str(target.frame_input)+'}',executable)
        self.assertIn('pub source_frame_tail',proof)
        self.assertIn(' ≡ p'+str(target.frame_input),proof)
        self.assertIn('pub source_form',proof)
        self.assertIn('pub selector_tail',mirror)
        self.assertIn('source_frame_tail',mirror)
        self.assertNotIn('source_zero_tail',mirror)

    def test_old_and_exit_snapshots_use_different_stores(self):
        model,target=self.models();params=['p'+str(i)for i in range(len(model.inputs))]
        view=PredicateEntry(model,params,'(source_main '+ ' '.join(params)+')')
        symbol={'op':'symbol','name':'self','type':{'kind':'record','id':RECORD['id']}}
        field={'op':'field','base':symbol,'name':'value','type':U32}
        current=predicate(field,{}, {},'0',resolver=view.resolve)
        old=predicate({'op':'old','value':field}, {}, {},'0',resolver=view.resolve)
        self.assertIn('source_main',current)
        self.assertIn('entry_state',old)
        self.assertNotEqual(current,old)
        self.assertIn('predicate_definedness',view.getter_claims())
        footprint=view.footprint([field])
        root=model.entry_bindings['unit-self'];changed=root.fields['value'].address
        self.assertNotIn(f' {changed})',footprint)
        self.assertIn(f' {changed+1})',footprint)
        self.assertIn(f' {root.fields["untouched"].address})',footprint)

    def test_getter_uses_actual_pending_body_and_requires_purity_obligations(self):
        model,target=self.models();params=['p'+str(i)for i in range(len(model.inputs))]
        view=PredicateEntry(model,params,'(source_main '+' '.join(params)+')')
        call={'op':'model-call','dependency':'unit-get','arguments':[],
              'self':{'op':'symbol','name':'self','type':{'kind':'record','id':RECORD['id']}},'type':U32}
        for old in (True,False):
            view.resolve(call,old);target.observe_getter(call,entry=old)
        self.assertEqual(model.origins,target.origins)
        self.assertEqual(model.inputs,target.inputs)
        self.assertEqual(len(model.observations),2)
        self.assertEqual(model.observations[0]['target'],'unit-get')
        self.assertEqual(model.observations[0]['value'],expr('cell',lit(model.entry_bindings['unit-self'].fields['value'].address)))
        self.assertIn('getter_0_normal',view.getter_claims())
        self.assertIn('getter_1_pure',view.getter_claims())
        view.footprint([{'op':'empty-footprint'}]);view.finalize()
        self.assertIn('source_framed',view.declarations('0'))
        self.assertIn('(frame : ℕ → ℕ)',view.frame_obligation([],['pre'],'true'))
        text=target.render()
        self.assertIn(' == 1u64 {',text)
        self.assertIn(' == 2u64 {',text)
        self.assertEqual(view.encoding()['status'],'obligations emitted; no checked verdict')

    def test_repeated_getter_still_requires_the_original_typed_receiver(self):
        call = {'op': 'model-call', 'dependency': 'unit-get', 'arguments': [], 'type': U32,
                'self': {'op': 'symbol', 'name': 'self', 'type': {'kind': 'record', 'id': RECORD['id']}}}
        for encoder in self.models():
            original = encoder.observe_getter(call)
            self.assertIs(encoder.observe_getter(copy.deepcopy(call)), original)
            for edit in ({'arguments': [call]}, {'type': BOOL}, {'self': None},
                         {'self': dict(call['self'], name='input')},
                         {'self': dict(call['self'], type={'kind': 'record', 'id': 'other'})}):
                with self.subTest(encoder=type(encoder).__name__, edit=edit), self.assertRaises(Unsupported):
                    encoder.observe_getter({**call, **edit})
            self.assertEqual(encoder.observations, [original])

    def test_incorrect_independent_write_changes_the_differential_trace(self):
        report,contracts=operands()
        class WrongWrite(Emit):
            def function(self,identity,*args,**options):
                self.corrupt=identity=='unit-set'
                self.mutant_address=self.entry_bindings['unit-self'].fields['value'].address
                return super().function(identity,*args,**options)
            def write(self,address,value):
                if getattr(self,'corrupt',False)and address==self.mutant_address:
                    value=f'({value}).wrapping_add(1u64)'
                return super().write(address,value)
        for target,expected in [(Emit(report,'unit-profile','unit-set',contracts),37),
                                (WrongWrite(report,'unit-profile','unit-set',contracts),38)]:
            text=target.render();start=text.index('\n{\nlet mut m0')
            parser=Parser(text[start:text.index('\n}\n\n#[total]',start)+2].strip())
            statements=parser.block()
            initial={f'p{i}':('bool',True)if item['type']['kind']=='bool'and item['kind']!='proof-observation-selector'
                     else ('num',0)for i,item in enumerate(target.inputs)}
            for i,item in enumerate(target.inputs):
                if item['kind']=='entry-state':initial[f'p{i}']=('num',2)
                elif item['kind']in {'entry-lifetime','entry-storage'}:initial[f'p{i}']=('bool',True)
            initial['p'+str(target.parameter_inputs['unit-input'])]=('num',37);initial['cell_index']=('num',target.entry_bindings['unit-self'].fields['value'].address)
            self.assertEqual(execute_target(statements,initial,{})['$result'],('num',expected))
        # This is a generator differential negative, not a checked source or
        # MIR violation. Its retained original IR operand was never modified.
        self.assertEqual(report['profiles'][0]['functions'][0]['body']['statements'][0]['expression']['operator'],'=')

    def test_pure_marker_cannot_admit_a_mutating_or_missing_getter(self):
        report,contracts=operands();getter=report['profiles'][0]['functions'][1]
        mutated=copy.deepcopy(getter)
        mutated['body']['statements'].insert(0,node('evaluate',expression=node('literal',U32,value=9)))
        with self.assertRaisesRegex(Unsupported,'effects'):
            getter_expression(mutated,contracts['contracts'][0],RECORD)
        absent=copy.deepcopy(getter);absent['closure_status']='incomplete'
        with self.assertRaisesRegex(Unsupported,'complete original source'):
            getter_expression(absent,contracts['contracts'][0],RECORD)
        stale=copy.deepcopy(contracts['contracts'][0]);stale['dependency_fingerprint']='different'
        with self.assertRaises(Unsupported):getter_expression(getter,stale,RECORD)

    def test_full_generator_emits_all_required_observer_and_frame_obligations(self):
        from cpp_contracts.lifetime.rattle import generate
        from cpp_contracts.lifetime.components import generate_component
        report,contracts=operands()
        original=Reify
        symbol={'op':'symbol','name':'self','type':{'kind':'record','id':RECORD['id']}}
        getter={'op':'model-call','dependency':'unit-get','arguments':[],'self':symbol,'type':U32}
        count={'op':'field','base':symbol,'name':'value','type':U32}
        result={'op':'symbol','name':'result','type':U32}
        contract={'target_id':'unit-set','profile_id':'unit-profile','status':'ready','models':{},'proof':None,
            'source_fingerprint':'unit-source','dependency_fingerprint':'unit-deps',
            'predicates':{'requires':[{'op':'literal','type':BOOL,'value':True}],
                'ensures':[{'op':'==','type':BOOL,'left':getter,'right':result}],
                'modifies':[count],'throws':[{'op':'literal','type':BOOL,'value':False}],
                'ghost':[],'loop-invariant':[]}}
        contracts['contracts'].append(contract);contracts['status']='passed'
        def unit_reifier(ir,profile,target,policy,**options):
            return original(ir,profile,target,policy,context=options.get('context'),validator=lambda _:None,
                implementation=lambda:ir['implementation'])
        # Dispatch is mocked explicitly; generators and independent traversal
        # are real. These are generator inputs, never source/proof evidence.
        with tempfile.TemporaryDirectory() as directory,patch('cpp_contracts.lifetime.components.Reify',side_effect=unit_reifier):
            project=Path(directory)/'project'
            files,theorems=generate(report,'unit-profile','unit-set',contract,contracts,project,
                Path('/unit-rattle'),Path('/unit-ant'))
            self.assertIn('obligations.external_footprint',theorems)
            for suffix in ('normal','value','pure'):
                self.assertIn('obligations.getter_0_'+suffix,theorems)
            self.assertIn('obligations.borrowed_frame',theorems)
            self.assertIn('cpp_contracts_checked.source_form',theorems)
            self.assertIn('cpp_contracts_checked.source_frame_tail',theorems)
            encoding=json.loads((project/'specification/inputs/encoding.json').read_text())
            self.assertEqual(encoding['borrowed_entry']['observations'][0]['target'],'unit-get')
            self.assertEqual(encoding['borrowed_entry']['status'],'obligations emitted; no checked verdict')
            source=(project/'specification/src/Lib.antt').read_text()
            self.assertIn('source_main',source);self.assertIn('source_observer_0',source)
            self.assertIn('source_framed',source)
            self.assertIn('selector_tail',(project/'proofs/Lib.antt').read_text())
            with self.assertRaisesRegex(Unsupported,'cannot replace required'):
                generate_component(report,'unit-profile','unit-set',contract,contracts,Path(directory)/'bad',
                    Path('/unit-ant'),extra_claims=lambda *_:{'external_footprint':'true'})

    def test_named_owner_models_still_refuse_and_scalar_parameter_order_is_exact(self):
        report,contracts=operands()
        contracts['types']=[{'type_id':RECORD['id'],'profile_id':'unit-profile',
            'models':{'on_owner_shard':{'antt':True}},'proof':None}]
        with self.assertRaisesRegex(Unsupported,'explicit correspondence adapter'):
            reify(report,contracts)
        report,contracts=operands();report['profiles'][0]['functions'][0]['parameters'].reverse()
        model=reify(report,contracts);target=Emit(report,'unit-profile','unit-set',contracts)
        self.assertEqual(model.parameter_inputs['unit-input'],0)
        self.assertEqual(model.inputs,target.inputs)
        self.assertEqual(model.origins,target.origins)
        self.assertEqual(model.root_arguments[0],expr('input',0))
        self.assertIs(model.root_arguments[1],model.entry_bindings['unit-self'])

    def test_nested_field_paths_keep_parent_identity_and_borrowed_child_lifetime(self):
        report,contracts=operands();root=report['profiles'][0]['functions'][0]
        parent={'kind':'record','id':'unit-parent','usr':'unit-parent-usr','cpp':'Outer',
            'destructor':'unit-parent-destructor','fields':[{'name':'child','usr':'unit-child-field',
                                                          'type':copy.deepcopy(RECORD),'source':SOURCE}]}
        root['parameters']=root['parameters'][:1]
        root['parameters'][0]['type']={'kind':'reference','referent':parent,'category':'lvalue'}
        root['body']=node('scope',statements=[node('return',value=node('literal',U32,value=0))],cleanup={})
        model=reify(report,contracts);target=Emit(report,'unit-profile','unit-set',contracts)
        self.assertEqual(model.origins,target.origins)
        self.assertEqual(model.inputs,target.inputs)
        path=model.entry_layout['fields'][0]['path']
        self.assertEqual([step['field_usr']for step in path],['unit-child-field','unit-field-value'])
        child=model.entry_bindings['unit-self'].fields['child']
        self.assertIs(field_binding(model.entry_bindings['unit-self'],path),child.fields['value'])
        self.assertEqual(child.root_address,model.entry_bindings['unit-self'].address)
        self.assertNotIn('unit-parent-destructor',str(model.program))
        self.assertNotIn('unit-destructor',str(model.program))

    def test_pinned_capi_base_spelling_refuses_before_field_or_cleanup_observation(self):
        from cpp_contracts.inventory.clang import Cursor
        from cpp_contracts.lifetime.lower import LifetimeLowerer
        from cpp_contracts.ir.extract import Unsupported as ExtractionUnsupported
        from unittest.mock import Mock, patch
        base=Cursor();base.kind=44  # Exact pinned Index.h enum, no native call.
        lowerer=object.__new__(LifetimeLowerer)
        def kind(cursor):
            self.assertEqual(cursor.kind,44)
            return 'C++ base class specifier'
        lowerer.clang=SimpleNamespace(children=lambda _:[base],kind=kind,
            CXXMethod_isVirtual=Mock(side_effect=AssertionError('base must refuse first')))
        lowerer.fail=lambda cursor,message:(_ for _ in ()).throw(ExtractionUnsupported(message,{}))
        with patch('cpp_contracts.lifetime.traits.fields')as fields, patch('cpp_contracts.lifetime.traits.record_fact')as cleanup:
            with self.assertRaisesRegex(ExtractionUnsupported,'base subobjects'):
                lowerer.record_fields('declaration','use',{})
            fields.assert_not_called();cleanup.assert_not_called()
        lowerer.clang.CXXMethod_isVirtual.assert_not_called()

    def test_actual_lowerer_keeps_virtual_base_and_union_refusals(self):
        from cpp_contracts.lifetime.lower import LifetimeLowerer
        from cpp_contracts.ir.extract import Unsupported as ExtractionUnsupported
        for kind,reason in [('CXXDestructor','virtual dispatch'),('C++ base class specifier','base subobjects')]:
            lowerer=object.__new__(LifetimeLowerer)
            lowerer.clang=SimpleNamespace(children=lambda _:['child'],kind=lambda _:kind,CXXMethod_isVirtual=lambda _:True)
            lowerer.fail=lambda _,message:(_ for _ in ()).throw(ExtractionUnsupported(message,{}))
            with self.assertRaisesRegex(ExtractionUnsupported,reason):
                lowerer.record_fields('declaration','use',{})
        lowerer=object.__new__(LifetimeLowerer)
        lowerer.clang=SimpleNamespace(getCanonicalType=lambda value:value,getTypeDeclaration=lambda _: 'union',
            getCursorDefinition=lambda value:value,kind=lambda _: 'UnionDecl')
        lowerer.fail=lambda _,message:(_ for _ in ()).throw(ExtractionUnsupported(message,{}))
        with self.assertRaisesRegex(ExtractionUnsupported,'union'):
            lowerer.record_declaration('type','use')

    def test_alias_field_identity_and_unsupported_boundaries_refuse(self):
        model,_=self.models();root=model.entry_bindings['unit-self'];layout=model.entry_layout
        self.assertIs(field_binding(root,layout['fields'][0]['path']),root.fields['value'])
        wrong=copy.deepcopy(layout['fields'][0]['path']);wrong[0]['field_usr']='other'
        with self.assertRaisesRegex(Unsupported,'actual source declaration'):field_binding(root,wrong)
        duplicate=copy.deepcopy(operands()[0]['profiles'][0]['functions'][0]['parameters'])
        duplicate.append({**duplicate[0],'id':'another-root'})
        with self.assertRaisesRegex(Unsupported,'overlap/alias'):describe(duplicate)
        pointer=copy.deepcopy(duplicate[:1]);pointer[0]['type']['referent']['fields'][0]['type']={
            'kind':'pointer','bits':64,'pointee':U32}
        with self.assertRaisesRegex(Unsupported,'provenance'):describe(pointer)
        with self.assertRaisesRegex(Unsupported,'statically bounded'):
            static_store_bound(code('write',expr('input',0),lit(1)),20)
        with self.assertRaisesRegex(Unsupported,'statically bounded'):
            static_store_bound(code('write',lit(20),lit(1)),20)
        static_store_bound(code('write',expr('add',2**64,lit(8),lit(2)),lit(1)),20)
        with self.assertRaisesRegex(Unsupported,'antt-predicate'):
            predicate({'op':'antt-predicate'}, {}, {},'0')


if __name__=='__main__':unittest.main()
