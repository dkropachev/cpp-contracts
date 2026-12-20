"""Actual typed frame-node extraction candidate; no frame execution verdict.

The resource harness can run initial, final and validation phases independently
with CPP_CONTRACTS_FRAME_EVIDENCE_PHASE. Every phase uses the same installed
extension bytes and original source; complete reports and observations are kept.
"""
import copy
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.asynchronous.evidence import FrameEvidence,validate_evidence
from cpp_contracts.asynchronous.frame_source import lower_factory_initialization
from cpp_contracts.asynchronous.source_regions import lower_source_regions
from cpp_contracts.asynchronous.frame_nodes import build_frame_node
from cpp_contracts.asynchronous.language import FrameLowerer,NODE_RULES,SEMANTICS,implementation_identity
from cpp_contracts.asynchronous.native_endpoints import capture_endpoints
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError,capture_native_ast,extract_ir
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import schema
from test_asynchronous import ENVIRONMENT,FIXTURES,run
from test_async_boundary_source import SELECTED

CANDIDATE_SEMANTICS=SEMANTICS+'.source-nodes-development'


def validate(report):
    return schema.validate(report,semantics=CANDIDATE_SEMANTICS,schema_version=1,node_rules=NODE_RULES)


def candidate(evidence):
    captures=[]
    class Inspect(FrameLowerer):
        frame_evidence=evidence
        def lower(self,cursor):
            if self.clang.string(self.clang.getCursorSpelling(cursor))in{'suspend_with_owner','suspend_with_temporary'}:
                if not captures:
                    native=capture_native_ast(self.clang,self.tu,self.source,self.source_context)
                    captures.append((native,capture_endpoints(self.clang,self.tu,self.source,native)))
                factory=lower_factory_initialization(self,cursor,*captures[0])
                regions=lower_source_regions(self,cursor,*captures[0],factory)
                return factory['parameters'],factory['result_type'],build_frame_node(self,cursor,factory,regions,
                    native=captures[0][0],endpoints=captures[0][1])
            self.fail(cursor,'source-node candidate only; persistent interpreter is not installed')
    class Extension:
        Lowerer=Inspect;semantics=CANDIDATE_SEMANTICS;schema_version=1
        validate=staticmethod(validate)
        @staticmethod
        def implementation_identity():
            value={'language':implementation_identity(),'evidence':evidence.identity(),
                   'test':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
            return {**value,'fingerprint':digest(value)}
    Extension.evidence=evidence
    return Extension


def prepare(root):
    source=root/'source';source.mkdir()
    (source/'unit.cc').write_bytes((FIXTURES/'src/coroutines.cc').read_bytes())
    (source/'compile_commands.json').write_text(json.dumps([{'directory':str(source),'file':'unit.cc',
        'arguments':['clang++','-c','unit.cc']}]))
    run('git','init','-q',str(source));run('git','-C',str(source),'add','.')
    run('git','-C',str(source),'-c','commit.gpgsign=false','-c','user.name=Source frame node fixture',
        '-c','user.email=frame@example.invalid','commit','-qm','Record original frame-node source')


def capture(root,stage):
    source=root/'source';evidence=FrameEvidence();evidence.begin_stage(stage)
    ir=extract_ir(source,source/'compile_commands.json',ENVIRONMENT/'profiles.json',ENVIRONMENT/'toolchain.lock.json',
        selected_profiles=['c++23-dev'],extension=candidate(evidence),selected_definitions=SELECTED)
    (root/(stage+'-ir.json')).write_text(json.dumps(ir,indent=2)+'\n')
    # Retain before validation, including any incomplete source observation.
    (root/(stage+'-evidence.json')).write_text(json.dumps(evidence.snapshot(),separators=(',',':'))+'\n')


@unittest.skipUnless(os.environ.get('LIBCLANG_LIBRARY'),'pinned original Clang required')
class FrameNodeTests(unittest.TestCase):
    def test_actual_nodes_retain_source_full_expressions_and_reject_foreign_receivers(self):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        temporary=None if retained else tempfile.TemporaryDirectory()
        if temporary:self.addCleanup(temporary.cleanup)
        root=Path(retained or temporary.name).resolve();root.mkdir(parents=True,exist_ok=True)
        phase=os.environ.get('CPP_CONTRACTS_FRAME_EVIDENCE_PHASE','all')
        self.assertIn(phase,('all','initial','final','validate'))
        if phase in('all','initial'):prepare(root);capture(root,'initial')
        if phase in('all','final'):capture(root,'final')
        if phase in('initial','final'):return
        reports=[json.loads((root/(stage+'-ir.json')).read_text())for stage in('initial','final')]
        self.assertEqual(reports[0],reports[1])
        ir=reports[0]
        stages=[json.loads((root/(stage+'-evidence.json')).read_text())for stage in('initial','final')]
        self.assertEqual(stages[0]['producer'],stages[1]['producer'])
        receipt={**stages[0],'stages':stages[0]['stages']+stages[1]['stages']}
        receipt['fingerprint']=digest({k:v for k,v in receipt.items()if k!='fingerprint'})
        for stage in('initial','final'):validate_evidence(receipt,report=ir,stage=stage)
        observations=[step['contexts'][0]['observations'][0]['native']['fingerprint']for step in receipt['stages']]
        self.assertNotEqual(observations[0],observations[1])
        (root/'freshness.json').write_text(json.dumps({'complete_ir_equal':True,
            'semantic_ir_fingerprint':digest(ir),'native_observations':observations,
            'initial_stage_retained_exactly':receipt['stages'][0]==stages[0]['stages'][0],
            'scope':'typed source-node freshness only; persistent interpreter and source-frame theorem pending'},indent=2)+'\n')
        functions=[f for p in ir['profiles']for f in p['functions']if f['extraction_status']=='extracted']
        self.assertEqual(len(functions),2,[(f['qualified_name'],f['unsupported'])for p in ir['profiles']for f in p['functions']])
        negatives=[]
        for function in functions:
            self.assertEqual(function['body']['op'],'coro-frame')
            self.assertEqual(function['closure_status'],'unsupported')
            self.assertEqual([n['phase']for n in walk_nodes(function['body'])if n['op']=='coro-await'],
                ['initial','body/0','final'])
            for mutation in('co-return-promise','suspend-receiver','missing-full-expression'):
                changed=copy.deepcopy(ir)
                target=next(f for p in changed['profiles']for f in p['functions']if f['id']==function['id'])
                node=target['body']
                if mutation=='co-return-promise':
                    next(n for n in walk_nodes(node['body'])if n['op']=='coro-return')['promise']='foreign-promise'
                elif mutation=='suspend-receiver':
                    node['initial']['body']['suspend']['arguments'][0]['variable']='foreign-awaiter'
                else:node['initial']=node['initial']['body']
                with self.assertRaises(IRError):validate(changed)
                negatives.append({'function':function['id'],'mutation':mutation,'rejected':True})
        (root/'negatives.json').write_text(json.dumps(negatives,indent=2)+'\n')
        self.assertEqual(len(negatives),6)


if __name__=='__main__':unittest.main()
