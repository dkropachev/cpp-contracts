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


class AdmissibilityTests(unittest.TestCase):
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
