"""Fresh complete IR and independently retained original native observations."""
import copy
import json
import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.asynchronous.evidence import FrameEvidence, validate_evidence
from cpp_contracts.asynchronous.language import frame_extension
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import extract_ir, IRError
from test_asynchronous import ENVIRONMENT, run


def reseal(value):
    value['fingerprint'] = digest({k:v for k,v in value.items() if k != 'fingerprint'})


@unittest.skipUnless(os.environ.get('LIBCLANG_LIBRARY'), 'pinned actual Clang required')
class NativeEvidenceTests(unittest.TestCase):
    def test_two_fresh_complete_ir_reports_and_full_receipt_substitutions(self):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            root=Path(retained).resolve();root.mkdir(parents=True,exist_ok=False)
        else:
            temporary=tempfile.TemporaryDirectory();self.addCleanup(temporary.cleanup);root=Path(temporary.name)
        source=root/'source';source.mkdir()
        (source/'layout.hh').write_text('struct alignas(4) Aligned { unsigned value; };\n')
        (source/'unit.cc').write_text('#include "layout.hh"\nunsigned actual_alignment() { return alignof(Aligned); }\n'
            'bool actual_builtin(void* pointer) { return __builtin_coro_done(pointer); }\n')
        (source/'compile_commands.json').write_text(json.dumps([{'directory':str(source),'file':'unit.cc',
            'arguments':['clang++','-c','unit.cc']}]))
        run('git','init','-q',str(source));run('git','-C',str(source),'add','.')
        run('git','-C',str(source),'-c','commit.gpgsign=false','-c','user.name=Native evidence fixture',
            '-c','user.email=evidence@example.invalid','commit','-qm','Record original native evidence source')
        evidence=FrameEvidence();extension=frame_extension(evidence=evidence)
        def extract(stage):
            evidence.begin_stage(stage)
            result=extract_ir(source,source/'compile_commands.json',ENVIRONMENT/'profiles.json',
                ENVIRONMENT/'toolchain.lock.json',selected_profiles=['c++23-dev'],extension=extension)
            (root/(stage+'-ir.json')).write_text(json.dumps(result,indent=2)+'\n')
            self.assertTrue(all(f['extraction_status']=='extracted' for f in result['profiles'][0]['functions']),result)
            return result
        first=extract('initial');last=extract('final')
        self.assertEqual(first,last)
        receipt=evidence.snapshot()
        for stage in ('initial','final'):validate_evidence(receipt,report=first,stage=stage)
        observations=[step['contexts'][0]['observations'][0]['native']for step in receipt['stages']]
        self.assertEqual(observations[0]['input_fingerprint'],observations[1]['input_fingerprint'])
        self.assertNotEqual(observations[0]['fingerprint'],observations[1]['fingerprint'])
        self.assertEqual([len(step['contexts'])for step in receipt['stages']],[1,1])
        self.assertEqual([len(step['contexts'][0]['observations'])for step in receipt['stages']],[1,1])
        (root/'evidence.json').write_text(json.dumps(receipt,indent=2)+'\n')
        negatives=[]
        for mutation in ('seal','context','tool','builtin','witness','drop-final','boolean-schema'):
            changed=copy.deepcopy(receipt)
            observation=changed['stages'][0]['contexts'][0]['observations'][0];native=observation['native']
            if mutation=='seal':native['raw_sha256']='0'*64
            elif mutation=='context':native['source_context']['arguments'].append('-DWRONG=1');reseal(native)
            elif mutation=='tool':native['source_context']['toolchain']['driver_executable']['sha256']='0'*64;reseal(native)
            elif mutation=='builtin':
                def alter(node):
                    if node.get('kind')=='FunctionDecl' and node.get('name')=='__builtin_coro_done':
                        node['inner']=[child for child in node.get('inner',[])if child.get('kind')!='BuiltinAttr']
                    for child in node.get('inner',[]):alter(child)
                alter(native['ast']);reseal(native)
            elif mutation=='witness':observation['bindings'][0]['witness']['node']='0x0'
            elif mutation=='drop-final':changed['stages'].pop()
            else:changed['schema_version']=True
            reseal(changed)
            with self.subTest(mutation=mutation),self.assertRaises(IRError):
                validate_evidence(changed,report=first,stage='final')
            negatives.append(mutation)
        diagnostic=FrameEvidence();diagnostic.begin_stage('refused-binding')
        diagnostic.observe(observations[0]);diagnostic_packet=diagnostic.snapshot()
        validate_evidence(diagnostic_packet)
        self.assertEqual(diagnostic_packet['stages'][0]['contexts'][0]['observations'][0]['association'],'diagnostic-only')
        (root/'diagnostic-evidence.json').write_text(json.dumps(diagnostic_packet,separators=(',',':'))+'\n')
        (source/'layout.hh').write_text('struct alignas(8) Aligned { unsigned value; };\n')
        stale=extract('changed-header')
        self.assertNotEqual(first,stale)
        with self.assertRaises(IRError):validate_evidence(receipt,report=stale,stage='initial')
        negatives.append('actual-changed-header')
        (root/'result.json').write_text(json.dumps({'complete_ir_equal':True,'initial_ir':digest(first),
            'final_ir':digest(last),'raw_observations_differ':True,'negative_substitutions':negatives,
            'scope':'source evidence freshness only; no coroutine semantics or MIR theorem'},indent=2)+'\n')


if __name__=='__main__':unittest.main()
