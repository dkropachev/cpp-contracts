"""Pure typed-entry/producer policy regressions; no frontend or proof execution."""
import copy
import json
import tempfile
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime import schema
from cpp_contracts.lifetime.boundary import (OPERATION, describe, declared_field,
    parameters_description, validate_descriptor, validate_node, wrap)
from cpp_contracts.lifetime.admissibility import (SIDECAR, analyze, diagnose,
    contract_obligations, require_source_entry)
from cpp_contracts.lifetime.algebra import Unsupported
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.target import Parser, execute
from test_lifetime_entry import operands, reify, SOURCE, node


def boundary_function(function):
    descriptions=parameters_description(function['parameters']);facts=[]
    for p in descriptions:
        facts.append({'parameter_id':p['id'],'path':[],'const':False,'volatile':None,'mutable':None,
                      'origin':'implicit-object-declaration'})
        for f in p['fields']:
            facts.append({'parameter_id':p['id'],'path':f['path'],'const':False,'volatile':False,
                          'mutable':False,'origin':'field-declaration'})
    descriptor=describe(function['id'],function['parameters'],SOURCE,
        {'profile_id':'unit-profile','source_revision':'unit-only-not-Git'},facts)
    function['body']=node(OPERATION,body=function['body'],descriptor=descriptor)
    return function


def values(model):
    result=[]
    for data in model.inputs:
        result.append(2 if data['kind']=='entry-state' else 1 if data['kind']in
            {'entry-lifetime','entry-storage'}or (data['kind']=='entry-initialized'and not data['path'])else 0)
    result[model.parameter_inputs['unit-input']]=37
    return result


def target_cell(target, vals, index):
    text=target.render();start=text.index('\n{\nlet mut m0');end=text.index('\n}\n\n#[total]',start)+2
    parser=Parser(text[start:end].strip());statements=parser.block()
    inputs={f'p{i}':('bool',bool(v))if d['type']['kind']=='bool'and d['kind']!='proof-observation-selector'
            else ('num',v)for i,(d,v)in enumerate(zip(target.inputs,vals))}
    inputs['cell_index']=('num',index)
    return execute(statements,inputs,{})['$result']


class AdmissibilityTests(unittest.TestCase):
    def models(self):
        ir,contracts=operands()
        for function in ir['profiles'][0]['functions']:boundary_function(function)
        return ir,contracts,reify(ir,contracts),Emit(ir,'unit-profile','unit-set',contracts)

    def test_node_descriptor_binds_actual_parameter_field_and_source_context(self):
        ir,_,model,target=self.models();function=ir['profiles'][0]['functions'][0]
        validate_node(function['body'],function=function)
        self.assertEqual(model.entry_analysis,target.entry_analysis)
        self.assertIn('eqb p0 2',model.ordinary_complete_relation)
        self.assertIn('p0 == 2u64',target.ordinary_complete_relation)
        self.assertEqual(model.inputs,target.inputs)
        for mutation in ('parameter','field','source','digest'):
            altered=copy.deepcopy(function['body']['descriptor'])
            if mutation=='parameter':altered['parameters'][0]['id']='other'
            elif mutation=='field':altered['parameters'][0]['fields'][0]['path'][0]['field_usr']='other'
            elif mutation=='source':altered['parameters'][0]['source']['begin']['line']+=1
            else:altered['fingerprint']='wrong'
            if mutation!='digest':altered['fingerprint']=digest({k:v for k,v in altered.items()if k!='fingerprint'})
            with self.subTest(mutation=mutation),self.assertRaises(IRError):
                validate_descriptor(altered,function=function)

    def test_boundary_metadata_does_not_filter_or_change_raw_source_target_execution(self):
        original,contracts=operands();before=reify(original,contracts)
        target_before=Emit(original,'unit-profile','unit-set',contracts)
        changed=copy.deepcopy(original)
        for function in changed['profiles'][0]['functions']:boundary_function(function)
        after=reify(changed,contracts);target_after=Emit(changed,'unit-profile','unit-set',contracts)
        self.assertEqual(before.program,after.program)
        self.assertEqual(before.inputs,after.inputs)
        self.assertEqual(target_before.render(),target_after.render())
        for tag in (0,1,2,3,4,2**32-1):
            v=values(after);v[0]=tag
            self.assertEqual(target_cell(target_before,v,0),target_cell(target_after,v,0))
            self.assertEqual(target_cell(target_before,v,2**64-1),target_cell(target_after,v,2**64-1))

    def test_nonborrowed_preflight_does_not_reinterpret_scalar_loop_configuration(self):
        from cpp_contracts.lifetime.verification import LifetimeStrategy
        strategy=LifetimeStrategy(loop_bounds={'source-loop':2})
        for role in ('functions','supporting_definitions','native_supporting_definitions'):
            profile={'id':'p','functions':[]};profile[role]=[{'id':'f','parameters':[]}]
            with patch('cpp_contracts.lifetime.algebra.Reify')as reifier:
                strategy._require_entry({'profiles':[profile]},'p','f',{}, {},Path('/unused-host-test'))
            reifier.assert_not_called()

    def test_production_schema6_validates_boundary_and_refuses_stale_profile_context(self):
        ir,_=operands();root=ir['profiles'][0]['functions'][0]
        root.update(body=node('nop'),result_type={'kind':'void'},extraction_status='extracted',
                    proof_status='unproved',ir_fingerprint='explicit-unit-only',observing_contexts=['unit-context'])
        boundary_function(root)
        context={'profile_id':'unit-profile','profile_input_fingerprint':'unit-only',
            'source_revision':'unit-only-not-Git','source_dirty':False,'toolchain':{},'context':'unit-context'}
        descriptor=root['body']['descriptor'];descriptor['source_context']=context
        descriptor['fingerprint']=digest({k:v for k,v in descriptor.items()if k!='fingerprint'})
        ir.update(schema_version=6,kind='verification-ir',semantics=schema.SEMANTICS,
                  source_dirty=False,toolchain={},implementation={'fingerprint':'explicit-unit-only','extension':{}})
        ir['profiles'][0]['functions']=[root]
        schema.validate(ir)
        for key in ('profile_id','profile_input_fingerprint','source_revision','toolchain','context'):
            changed=copy.deepcopy(ir);desc=changed['profiles'][0]['functions'][0]['body']['descriptor']
            desc['source_context'][key]='wrong'
            desc['fingerprint']=digest({k:v for k,v in desc.items()if k!='fingerprint'})
            with self.subTest(key=key),self.assertRaisesRegex(IRError,'source/profile context'):
                schema.validate(changed)

    def test_declared_CV_and_mutable_use_actual_CAPI_without_spelling(self):
        queries=[]
        class Clang:
            def getCursorType(self,cursor):return 'actual-field-type'
            def isConstQualifiedType(self,t):queries.append(('const',t));return 1
            def isVolatileQualifiedType(self,t):queries.append(('volatile',t));return 0
            def CXXField_isMutable(self,c):queries.append(('mutable',c));return 1
        self.assertEqual(declared_field(Clang(),'actual-cursor'),{'const':True,'volatile':False,'mutable':True})
        self.assertEqual(queries,[('const','actual-field-type'),('volatile','actual-field-type'),('mutable','actual-cursor')])
        class Missing(Clang):
            CXXField_isMutable=None
        # A callable returning no observation remains unknown, never False.
        missing=Missing();missing.CXXField_isMutable=lambda _:None
        self.assertIsNone(declared_field(missing,'actual-cursor')['mutable'])

    def test_owned_lowerer_wraps_body_without_inventing_runtime_evidence(self):
        ir,_=operands();function=ir['profiles'][0]['functions'][0];params=function['parameters'];body=function['body']
        class Clang:
            def kind(self,_):return 'CXXMethod'
        lowerer=SimpleNamespace(clang=Clang(),entry={'id':function['id'],'qualifiers':{'const':False}},
            source=SimpleNamespace(extent=lambda *_:SOURCE),self_variable=params[0],
            source_context={'profile_id':'unit-profile'},entry_declared_fields={},
            node=lambda _,op,**kw:node(op,**kw))
        output=wrap(lowerer,'cursor',(params,function['result_type'],body))
        self.assertIs(output[2]['body'],body)
        descriptor=output[2]['descriptor'];self.assertEqual(descriptor['external_caller'],'unresolved')
        self.assertIsNone(descriptor['declared_facts'][0]['volatile'])
        self.assertTrue(all(f['const']is None for f in descriptor['declared_facts'][1:]))

    def test_scalar_uninitialized_values_remain_in_complete_candidate_and_set_initializes(self):
        _,_,model,target=self.models();v=values(model)
        for first in (0,1):
            for second in (0,1):
                for i,d in enumerate(model.inputs):
                    if d['kind']=='entry-initialized'and d['path']:
                        v[i]=first if d['path'][-1]['name']=='value'else second
                result=diagnose(model.entry_analysis,v)
                self.assertTrue(result['ordinary_complete_numeric_candidate'])
                self.assertEqual(result['decision'],'unresolved')
                self.assertEqual(target_cell(target,v,0),('num',1))
                self.assertEqual(target_cell(target,v,12),('num',37))
                self.assertEqual(target_cell(target,v,14),('num',1))
                self.assertEqual(target_cell(target,v,18),('num',second))

    def test_declared_const_or_mutable_never_establishes_runtime_writability(self):
        ir,contracts=operands()
        for function in ir['profiles'][0]['functions']:boundary_function(function)
        root=ir['profiles'][0]['functions'][0]
        for fact in root['body']['descriptor']['declared_facts']:
            fact.update(const=True,volatile=False,mutable=True)
        descriptor=root['body']['descriptor']
        descriptor['fingerprint']=digest({k:v for k,v in descriptor.items()if k!='fingerprint'})
        model=reify(ir,contracts)
        result=diagnose(model.entry_analysis,values(model))
        self.assertEqual(result['decision'],'unresolved')
        self.assertIn('runtime-object-cv',[o['kind']for o in result['unresolved_obligations']])
        self.assertFalse(result['source_acceptance'])

    def test_absent_root_is_expected_model_refusal_not_a_source_bug(self):
        _,_,model,target=self.models();v=values(model);v[0]=0
        result=diagnose(model.entry_analysis,v)
        self.assertEqual(result['decision'],'incompatible');self.assertFalse(result['source_bug'])
        self.assertFalse(result['checked_witness']);self.assertEqual(target_cell(target,v,0),('num',4))

    def test_phase_dead_child_inconsistent_root_and_unknown_world_are_not_assumed_valid(self):
        _,_,model,_=self.models()
        for kind in ('entry-state','entry-lifetime','entry-storage','entry-initialized'):
            v=values(model)
            if kind=='entry-state':v[0]=1
            else:
                i=next(i for i,d in enumerate(model.inputs)if d['kind']==kind and not d.get('path'))
                v[i]=0
            result=diagnose(model.entry_analysis,v)
            self.assertEqual(result['decision'],'unresolved')
            self.assertFalse(result['ordinary_complete_numeric_candidate'])
        v=values(model)
        for flags in ('runtime-object-cv','typed-storage-provenance','caller-reference-alias','caller-lifetime-phase'):
            self.assertIn(flags,[o['kind']for o in diagnose(model.entry_analysis,v)['unresolved_obligations']])
        self.assertEqual(diagnose(model.entry_analysis,v)['decision'],'unresolved')
        self.assertFalse(diagnose(model.entry_analysis,v)['source_acceptance'])

    def test_full_typed_assignment_required_no_missing_flags_or_domain_coercion(self):
        _,_,model,_=self.models();v=values(model)
        for candidate in (v[:-1],{str(i):x for i,x in enumerate(v)},[True,*v[1:]],[-1,*v[1:]],v[:4]+[2**32]+v[5:]):
            with self.assertRaises(IRError):diagnose(model.entry_analysis,candidate)

    def test_original_getter_read_of_uninitialized_field_still_fails(self):
        ir,contracts,_,_=self.models();target=Emit(ir,'unit-profile','unit-get',contracts)
        v=[]
        for d in target.inputs:
            v.append(2 if d['kind']=='entry-state'else 1 if d['kind']in {'entry-lifetime','entry-storage'}or
                     (d['kind']=='entry-initialized'and not d['path'])else 0)
        self.assertTrue(diagnose(target.entry_analysis,v)['ordinary_complete_numeric_candidate'])
        self.assertEqual(target_cell(target,v,0),('num',4))

    def test_mandatory_production_gate_retains_all_obligations_and_unchanged_user_contract(self):
        _,_,model,_=self.models()
        contract={'target_id':'unit-set','profile_id':'unit-profile','status':'ready','models':[],
            'predicates':{'requires':[{'op':'literal','value':True}],'ensures':[{'op':'model-call','dependency':'unit-get','arguments':[]}],
                          'ghost':[],'modifies':[]},'proof':None}
        before=copy.deepcopy(contract)
        with tempfile.TemporaryDirectory()as directory:
            with self.assertRaisesRegex(Unsupported,'entry remains unresolved'):
                require_source_entry(model,contract,directory)
            report=json.loads((Path(directory)/SIDECAR).read_text())
        self.assertEqual(contract,before);self.assertFalse(report['source_acceptance'])
        roots=[r['root']for r in report['required_roots']]
        for expected in ('obligations.entry_representation','obligations.entry_case_coverage',
            'obligations.getter_0_entry','obligations.borrowed_frame','cpp_contracts_checked.source_form'):
            self.assertIn(expected,roots)
        self.assertEqual(report['user_entry']['predicates']['requires'],before['predicates']['requires'])
        self.assertEqual(schema.SCHEMA_VERSION,6)

    def test_named_owner_and_pending_callee_are_unresolved_obligations_not_truth(self):
        _,_,model,_=self.models()
        contract={'models':['owner-model'],'predicates':{'requires':[],'ensures':[],'ghost':[{'op':'owns'}]}}
        report=contract_obligations(model.entry_analysis,contract)
        self.assertIn('user-owner/model-interpretation',[o['kind']for o in report['unresolved_obligations']])
        self.assertFalse(report['source_acceptance']);self.assertEqual(report['language_case_coverage'],'unresolved')


if __name__=='__main__':unittest.main()
