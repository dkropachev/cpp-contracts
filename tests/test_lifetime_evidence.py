"""Actual producer transport, separate from proof authority and semantic IR."""
import copy
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory import inventory, SourceContext, canonical_identity, function_cursors, selected_definition_cursors
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.lifetime.evidence import LifetimeEvidence
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification import assess_source_contracts, ProofTools, VerificationError
from cpp_contracts.verification.check import source_inputs
from cpp_contracts.verification.evidence import (EvidenceError, capture_evidence, stage_reference, validate_history)
import test_verification_evidence as transport_tests
import test_lifetime_components as components


class TransportCollector(transport_tests.UnitCollector):
    """Synthetic callback conformance fixture; never a native producer."""
    def __init__(self, mode=None):
        super().__init__();self.mode=mode

    def identity(self):
        value={'unit':super().identity(),'mode':self.mode}
        return {**value,'fingerprint':digest(value)}

    def ingest_extractor_evidence(self, kind, observations):
        if kind!='native-lifecycle':raise ValueError('unknown unit transport')
        if self.mode=='mutate':observations.clear()
        elif self.mode=='verdict':return 'proved'
        elif self.mode=='changed':self.ingest_extractor_evidence=self.alternate
        elif self.mode=='failure':raise ValueError('synthetic callback failure')
        elif self.mode=='raw-file':self.raw_file.write_text('[]')
        elif self.mode=='ir':self.ir['mutated']=True
        self.rows[-1]['contexts'].append(copy.deepcopy(observations))

    def alternate(self, kind, observations):
        pass


class ExtractorEvidenceConformanceTests(unittest.TestCase):
    def setUp(self):
        temporary=tempfile.TemporaryDirectory();self.addCleanup(temporary.cleanup)
        self.root=Path(temporary.name)

    def test_ingestion_is_detached_retained_and_cannot_mutate_or_grant_verdict(self):
        for mode,reason in [('mutate','modified its input'),('verdict','never a verdict'),
                            ('changed','callback or configuration changed'),('failure','synthetic callback failure'),
                            ('raw-file','retained extractor evidence changed'),('ir','modified its input or IR')]:
            collector=TransportCollector(mode);extension=transport_tests.unit_extension(collector)
            observations=[{'synthetic_unit_only':True}]
            with self.subTest(mode=mode),self.assertRaisesRegex((EvidenceError,ValueError),reason):
                with capture_evidence(collector,extension,mode,self.root/mode) as stage:
                    stage.ir={'profiles':[]}
                    collector.ir=stage.ir
                    collector.raw_file=self.root/mode/'extractor-native-lifecycle.json'
                    stage.ingest_extractor_evidence('native-lifecycle',observations)
            self.assertEqual(observations,[{'synthetic_unit_only':True}])
            if mode!='raw-file':
                self.assertEqual(json.loads((self.root/mode/'extractor-native-lifecycle.json').read_text()),observations)
            self.assertEqual(json.loads((self.root/mode/'receipt.json').read_text())['proof_status'],'unproved')

    def test_adjacent_raw_file_hash_and_symlink_escape_are_rejected(self):
        for mode in ('rewrite','symlink'):
            collector=TransportCollector();extension=transport_tests.unit_extension(collector)
            references=[]
            for name in ('initial','final'):
                with capture_evidence(collector,extension,name,self.root/mode/name) as stage:
                    stage.ir={'profiles':[]}
                    stage.ingest_extractor_evidence('native-lifecycle',[{'synthetic_unit_only':name}])
                references.append(stage_reference(self.root/mode/name))
            validate_history(*references)
            path=self.root/mode/'initial/extractor-native-lifecycle.json'
            if mode=='rewrite':path.write_text('[]')
            else:
                outside=self.root/mode/'outside.json';outside.write_bytes(path.read_bytes())
                path.unlink();path.symlink_to(outside)
            with self.assertRaisesRegex(EvidenceError,'extractor evidence|regular local file'):
                validate_history(*references)

    def test_unknown_transport_and_missing_collector_fail_before_extraction(self):
        collector=TransportCollector();extension=transport_tests.unit_extension(collector)
        with self.assertRaisesRegex(EvidenceError,'unknown extractor'):
            with capture_evidence(collector,extension,'unknown',self.root/'unknown') as stage:
                stage.ir={'profiles':[]};stage.ingest_extractor_evidence('unknown',[])
        with self.assertRaisesRegex(VerificationError,'installed source evidence ingestion'):
            source_inputs('not-read','not-read','not-read','not-read',native_lifecycle_owners=('clang:'+'0'*64,))


class EmitterEvidenceBoundaryTests(unittest.TestCase):
    def test_only_installed_base_reifier_algebra_and_operations_can_reach_emitter(self):
        from cpp_contracts.lifetime import extension
        from cpp_contracts.lifetime.adapters import ComponentAdapter, BASE_OPERATIONS
        from cpp_contracts.lifetime.algebra import Reify, Unsupported
        from cpp_contracts.lifetime.rattle import generate
        class OtherReifier(Reify):
            pass
        class ReachedComponent(Exception):
            pass
        temporary=tempfile.TemporaryDirectory();self.addCleanup(temporary.cleanup);root=Path(temporary.name)
        model=Path(__file__).parents[1]/'cpp_contracts/lifetime/Lifetime.antt'
        auxiliary=root/'Extra.antt';auxiliary.write_text('')
        copied=root/'Lifetime.antt';copied.write_bytes(model.read_bytes())
        valid=LifetimeStrategy(source_evidence=LifetimeEvidence()).component_adapter
        with patch('cpp_contracts.lifetime.components.generate_component',side_effect=ReachedComponent) as component:
            for adapter in (None,valid):
                with self.assertRaises(ReachedComponent):
                    generate({},'p','f',{}, {},root/'not-created',root,root,source_adapter=adapter)
                self.assertIs(component.call_args.kwargs['adapter'],adapter)
            invalid=[object(),ComponentAdapter(extension(),OtherReifier,model),
                ComponentAdapter(extension(),Reify,model,operations=(*BASE_OPERATIONS,'extra')),
                ComponentAdapter(extension(),Reify,copied),
                ComponentAdapter(extension(),Reify,model,configuration={'changed':True}),
                ComponentAdapter(extension(),Reify,model,algebra_dependencies={'Extra.antt':auxiliary})]
            for adapter in invalid:
                component.reset_mock()
                with self.assertRaises(Unsupported):
                    generate({},'p','f',{}, {},root/'not-created',root,root,source_adapter=adapter)
                component.assert_not_called()
        from dataclasses import replace
        strategy=LifetimeStrategy(source_evidence=LifetimeEvidence())
        before=strategy.identity()
        strategy.component_adapter=replace(strategy.component_adapter,configuration={'changed':True})
        self.assertNotEqual(before,strategy.identity())


@unittest.skipUnless(components.ANTT.is_file()and components.CORE.is_file(),'actual AnTT and both kernels required')
class ActualLifetimeEvidenceTests(unittest.TestCase):
    def test_genuine_lifecycle_and_builtin_highlevel_stages_and_source_claims(self):
        retained=os.environ.get('CPP_CONTRACTS_LIFETIME_EVIDENCE_ARTIFACTS')
        if retained:
            artifacts=Path(retained);artifacts.mkdir(parents=True,exist_ok=False)
        else:
            temporary=tempfile.TemporaryDirectory();self.addCleanup(temporary.cleanup);artifacts=Path(temporary.name)
        import shutil
        fixture=artifacts/'fixture';shutil.copytree(Path(__file__).parent/'fixtures/lifetime-native',fixture)
        header=fixture/'support.hh'
        header.write_text('#include <utility>\n'+header.read_text().replace('static_cast<Action&&>(value)','std::move(value)')
                          .replace('static_cast<Action&&>(other.action)','std::move(other.action)'))
        inputs,options=components.prepare_source(artifacts/'source',fixtures=fixture)
        original=inventory(*inputs,**options);functions={f['qualified_name']:f for f in original['profiles'][0]['functions']}
        c=IRClang();source=SourceContext(inputs[0],('src',));selected=set();owners=set();builtins=set()
        with c.parse(inputs[0]/'src/cases.cc',['-std=c++23']) as tu:
            pending=[cursor for cursor,_ in function_cursors(c,tu,source)]
            while pending:
                node=pending.pop();target=c.getCursorReferenced(node)
                if c.kind(target)in{'CXXConstructor','CXXMethod'}and source.extent(c,target)['begin']['file']=='support.hh':
                    identity=canonical_identity(c,target,source)[0];selected.add(identity)
                    if c.kind(target)=='CXXConstructor':owners.add(identity)
                pending.extend(c.children(node))
            for cursor,_ in selected_definition_cursors(c,tu,source,tuple(sorted(selected))):
                pending=[cursor]
                while pending:
                    node=pending.pop();target=c.getCursorReferenced(node)
                    if c.kind(node)=='CallExpr'and c.kind(target)=='FunctionDecl':
                        builtins.add(canonical_identity(c,target,source)[0])
                    pending.extend(c.children(node))
        self.assertEqual(len(builtins),1)
        owner=(sorted(owners)[0],);builtin_targets=tuple(sorted(builtins));selection=tuple(sorted(selected))
        evidence=LifetimeEvidence(native_lifecycle_owners=owner,builtin_targets=builtin_targets)
        expected={functions[name]['id']:[{'choices':[],'kind':'normal','value':1}]
                  for name in ('native_observe','native_observe_cancel','native_observe_move')}
        expected[functions['native_observe_exception']['id']]=[
            {'choices':[0],'kind':'normal','value':1},{'choices':[1],'kind':'terminate'}]
        strategy=LifetimeStrategy(expected_outcomes=expected,builtin_targets=builtin_targets,source_evidence=evidence)
        tools=ProofTools(components.RATTLE,components.ANTT,components.CORE,Path('/usr/local/bin/bazel'),timeout=120)
        import cpp_contracts.verification.check as driver
        actual_extract=driver.extract_ir;sinks=[]
        def observe_extract(*arguments,**keywords):
            self.assertEqual(keywords['native_lifecycle_owners'],owner)
            sink=keywords['native_lifecycle_receipts'];self.assertEqual(sink,[])
            self.assertIs(type(sink),list);sinks.append(sink)
            return actual_extract(*arguments,**keywords)
        with patch.object(driver,'extract_ir',side_effect=observe_extract):
            report=assess_source_contracts(*inputs,artifacts/'assessment',tools,strategy=strategy,
                selected_definitions=selection,native_lifecycle_owners=owner,source_evidence=evidence,**options)
        self.assertEqual(len(sinks),2);self.assertIsNot(sinks[0],sinks[1])
        self.assertEqual(report['status'],'unproved')
        self.assertEqual(report['native_lifecycle_owners'],list(owner))
        by_id={f['target_id']:f for f in report['profiles'][0]['functions']}
        for target in expected:
            item=by_id[target];self.assertEqual(item['outcome'],'unproved')
            for name in ('source_contract','source_contract_kernel','kernel:obligations.safety',
                         'kernel:obligations.ownership_cleanup','kernel:obligations.expected_outcomes'):
                self.assertEqual(item['checks'][name]['status'],'checked',item)
            self.assertEqual(item['checks']['ir_to_rattle_mir']['status'],'unproved')
        references=report['source_evidence'];self.assertEqual(references['initial']['ir_fingerprint'],references['final']['ir_fingerprint'])
        validate_history(references['initial'],references['final'])
        snapshot=evidence.snapshot();self.assertEqual([row['name']for row in snapshot['stages']],['initial','final'])
        self.assertTrue(all(row['native_lifecycle']and row['builtins']for row in snapshot['stages']))
        ir=json.loads((artifacts/'assessment/input-ir.json').read_text())
        evidence.validate(snapshot,ir,stage='final')
        from cpp_contracts.lifetime.algebra import Unsupported
        evidence.native_lifecycle_owners=()
        with self.assertRaisesRegex(Unsupported,'implementation changed'):strategy.component_adapter.validate(ir)
        evidence.native_lifecycle_owners=owner
        for kind in ('native_lifecycle','builtins'):
            bad=copy.deepcopy(snapshot);bad['stages'][-1][kind]=[]
            bad['fingerprint']=digest({k:v for k,v in bad.items()if k!='fingerprint'})
            with self.assertRaisesRegex(IRError,'full producer packet'):evidence.validate(bad,ir,stage='final')
        raw_initial=json.loads(Path(references['initial']['extractor_evidence']['native-lifecycle']['file']).read_text())
        raw_final=json.loads(Path(references['final']['extractor_evidence']['native-lifecycle']['file']).read_text())
        self.assertNotEqual(raw_initial,raw_final)
        (artifacts/'terminal.json').write_text(json.dumps({'status':'source-component-checked','global':'unproved',
            'mir':'unproved','owner':owner,'builtin_targets':builtin_targets,'selected':selection},indent=2))
