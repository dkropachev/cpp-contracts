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
