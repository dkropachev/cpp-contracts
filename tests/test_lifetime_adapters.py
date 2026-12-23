"""Installed adapter identities, fail-closed boundaries and real kernel checks."""

import copy
from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.ir import IRError
from cpp_contracts.lifetime import extension
from cpp_contracts.lifetime.adapters import ComponentAdapter, BASE_OPERATIONS
from cpp_contracts.lifetime.algebra import Reify, Unsupported
from cpp_contracts.lifetime.lower import LifetimeLowerer
from cpp_contracts.lifetime import schema as lifetime_schema
from cpp_contracts.lifetime.components import generate_component
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification import assess_source_contracts, ProofTools, verification_input_fingerprint
from cpp_contracts.verification.check import source_inputs
from cpp_contracts.verification.generate import Unsupported as BackendUnsupported
from test_lifetime_components import prepare_source, ANTT, CORE, RATTLE

FIXTURES = Path(__file__).parent / 'fixtures/lifetime_adapter'


class ConfiguredReify(Reify):
    def expression(self, node):
        self.expression_visits = getattr(self, 'expression_visits', 0) + 1
        return super().expression(node)

    def encoded(self):
        enabled = self.context['configuration']['enabled']
        if type(enabled) is not bool or not self.expression_visits:
            raise Unsupported('installed adapter needs boolean configuration and actual expression traversal')
        return '(sequence (require (literal '+str(int(enabled))+')) (adapter_guard '+super().encoded()+'))'


class MutatingReify(ConfiguredReify):
    def encoded(self):
        self.context['configuration']['enabled'] = False
        return super().encoded()


class IdentityLowerer(LifetimeLowerer):
    def expression(self, cursor, place=False):
        result=super().expression(cursor,place=place)
        if not place and result['type']['kind']=='integer':
            return self.node(cursor,'identity-observation',type_=result['type'],operand=result)
        return result


def validate_identity_node(node, *, function, role):
    if role!='expression' or node['type']!=node['operand']['type']:
        raise IRError('identity observation must preserve its actual operand type')


IDENTITY_RULE=lifetime_schema.NodeRule('identity-observation',frozenset({'operand'}),
    {'operand':'expression'},frozenset({'expression'}),validate_identity_node)


def validate_identity(report):
    return lifetime_schema.validate(report,semantics='cpp-contracts.test-identity.v1',schema_version=1,
        node_rules=(IDENTITY_RULE,))


def identity_implementation():
    return {'fingerprint':hashlib.sha256((Path(__file__).read_text()+
        lifetime_schema.implementation_identity()['fingerprint']).encode()).hexdigest()}


class IdentityExtension:
    Lowerer=IdentityLowerer
    semantics='cpp-contracts.test-identity.v1'
    schema_version=1
    validate=staticmethod(validate_identity)
    implementation_identity=staticmethod(identity_implementation)


class IdentityReify(Reify):
    def expression(self,node):
        if node['op']=='identity-observation':return self.expression(node['operand'])
        return super().expression(node)


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), 'actual AnTT and both kernels are required')
class LifetimeAdapterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            cls.artifacts = Path(retained+'-adapters').resolve(); cls.artifacts.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory(); cls.addClassCleanup(cls.temporary.cleanup)
            cls.artifacts = Path(cls.temporary.name)
        cls.inputs, cls.options = prepare_source(cls.artifacts/'source', fixtures=FIXTURES,
            postconditions={'adapter_target':'result == old(value)'})
        cls.ir, cls.contracts, cls.joined = source_inputs(*cls.inputs, extension=extension(), **cls.options)
        cls.function = cls.ir['profiles'][0]['functions'][0]
        cls.function_id = cls.function['id']; cls.contract = cls.joined['c++23-dev',cls.function_id]
        cls.tools = ProofTools(RATTLE, ANTT, CORE, Path('/usr/local/bin/bazel'), timeout=120)

    def adapter(self, **options):
        data = dict(extension=extension(), Reifier=ConfiguredReify, algebra_source=FIXTURES/'Lifetime.antt',
            operations=BASE_OPERATIONS+('adapter_guard',), configuration={'enabled':True},
            algebra_dependencies={'Guard.antt':FIXTURES/'Guard.antt',
                'ScalarLifetime.antt':Path(__file__).parents[1]/'cpp_contracts/lifetime/Lifetime.antt'})
        data.update(options)
        return ComponentAdapter(**data)

    def generate(self, path, adapter=None, **options):
        return generate_component(self.ir,'c++23-dev',self.function_id,self.contract,self.contracts,
            path,self.tools.antt_root,adapter=adapter,**options)

    def test_additive_nodes_keep_common_roles_and_actual_kernel_checks(self):
        from cpp_contracts.ir.schema import walk_nodes
        ir,contracts,joined=source_inputs(*self.inputs,extension=IdentityExtension,**self.options)
        adapter=ComponentAdapter(IdentityExtension,IdentityReify,
            Path(__file__).parents[1]/'cpp_contracts/lifetime/Lifetime.antt')
        strategy=LifetimeStrategy(adapter=adapter,expected_outcomes={self.function_id:[
            {'choices':[],'kind':'normal','value':{'entry':'value'}}]})
        report=assess_source_contracts(*self.inputs,self.artifacts/'identity-assessment',self.tools,
            strategy=strategy,**self.options)
        target=report['profiles'][0]['functions'][0]
        self.assertEqual(target['outcome'],'unproved')
        for name in ('source_contract','source_contract_kernel','kernel:obligations.safety',
                     'kernel:obligations.ownership_cleanup','kernel:obligations.expected_outcomes'):
            self.assertEqual(target['checks'][name]['status'],'checked',target['checks'])
        validate_identity(ir)
        with self.assertRaises(IRError):lifetime_schema.validate(ir)
        changed=copy.deepcopy(ir)
        wrapper=next(node for node in walk_nodes(changed['profiles'][0]['functions'][0]['body'])
                     if node['op']=='identity-observation')
        wrapper['operand']['requires']=[]
        with self.assertRaises(IRError):validate_identity(changed)
        changed=copy.deepcopy(ir)
        wrapper=next(node for node in walk_nodes(changed['profiles'][0]['functions'][0]['body'])
                     if node['op']=='identity-observation')
        wrapper['type']={'kind':'bool','bits':1,'signed':False}
        with self.assertRaises(IRError):validate_identity(changed)
        overriding=lifetime_schema.NodeRule('call',frozenset(),{},frozenset({'expression'}),validate_identity_node)
        with self.assertRaises(IRError):lifetime_schema.validate(ir,semantics=IdentityExtension.semantics,
            schema_version=1,node_rules=(overriding,))

    def test_actual_installed_adapter_checked_by_shared_assessor(self):
        adapter=self.adapter();strategy=LifetimeStrategy(adapter=adapter,
            expected_outcomes={self.function_id:[{'choices':[],'kind':'normal','value':{'entry':'value'}}]})
        report=assess_source_contracts(*self.inputs,self.artifacts/'assessment',self.tools,strategy=strategy,**self.options)
        self.assertEqual(report['status'],'unproved')
        target=report['profiles'][0]['functions'][0];self.assertEqual(target['outcome'],'unproved')
        for name in ('source_contract','source_contract_kernel','kernel:obligations.safety',
                     'kernel:obligations.ownership_cleanup','kernel:obligations.expected_outcomes'):
            self.assertEqual(target['checks'][name]['status'],'checked',target['checks'])
        self.assertEqual(target['checks']['ir_to_rattle_mir']['status'],'unproved')
        project=self.artifacts/'assessment'/target['binding']['fingerprint']
        for suffix in ('','-1','-2','-3'):
            self.assertIn('axioms: none',(project/('antt-core'+suffix+'.log')).read_text())
        encoding=json.loads((project/'specification/inputs/encoding.json').read_text())
        self.assertEqual(encoding['context']['input_fingerprint'],verification_input_fingerprint(self.ir,'c++23-dev',self.function_id,self.contract,self.contracts))
        self.assertEqual(encoding['context']['configuration'],{'enabled':True})
        self.assertEqual(encoding['context']['observing_contexts'],self.function['observing_contexts'])
        self.assertEqual(encoding['context']['source_references'],self.function['source_references'])
        self.assertIn('adapter_guard',encoding['encoded'])
        self.assertIn('program = '+encoding['encoded'],(project/'specification/src/Lib.antt').read_text())
        self.assertIn('adapter_guard',(project/'specification/src/Lib.antt').read_text())
        for name,content in adapter.algebra_files().items():
            self.assertEqual((project/'specification/src'/name).read_bytes(),content)
        self.assertEqual(json.loads((project/'specification/inputs/adapter.json').read_text())['fingerprint'],adapter.implementation_identity()['fingerprint'])

    def test_adapter_model_configuration_changes_checked_behavior(self):
        project=self.artifacts/'disabled-guard';self.generate(project,self.adapter(configuration={'enabled':False}))
        process=subprocess.run([ANTT,'check','src'],cwd=project/'antt',text=True,capture_output=True,
            env={**os.environ,'ANTT_CACHE_DIR':str(project/'proof-cache')},timeout=120)
        (project/'antt-rejected.log').write_text(process.stdout+process.stderr)
        self.assertNotEqual(process.returncode,0)
        self.assertIn('NoProofFound: in `safety`',process.stdout+process.stderr)

    def test_adapter_identity_covers_configuration_code_and_algebra_dependencies(self):
        adapter=self.adapter();identity=adapter.implementation_identity()
        self.assertNotEqual(identity['fingerprint'],replace(adapter,configuration={'enabled':False}).implementation_identity()['fingerprint'])
        self.assertNotEqual(identity['fingerprint'],replace(adapter,Reifier=MutatingReify).implementation_identity()['fingerprint'])
        actual=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        self.assertTrue(any(s['name']=='ConfiguredReify' and s['sha256']==actual for s in identity['sources']))
        self.assertTrue(any(s['name']=='ConfiguredReify.encoded' and s['sha256']==actual for s in identity['reifier_methods']))
        copied=self.artifacts/'Guard.antt';shutil.copyfile(FIXTURES/'Guard.antt',copied)
        changed=replace(adapter,algebra_dependencies={**adapter.algebra_dependencies,'Guard.antt':copied})
        self.assertEqual(identity['fingerprint'],changed.implementation_identity()['fingerprint'])
        copied.write_text('from Prim.Native.Nat use ℕ\nabbrev pub guard : ℕ\nguard = 0\n')
        self.assertNotEqual(identity['fingerprint'],changed.implementation_identity()['fingerprint'])
        self.assertNotEqual(LifetimeStrategy(adapter=adapter).identity()['fingerprint'],LifetimeStrategy(adapter=changed).identity()['fingerprint'])

    def test_unknown_protocol_dialect_and_mutation_are_rejected(self):
        for options in ({'protocol_version':2},{'Reifier':object},{'operations':('Code','run')},
                        {'operations':BASE_OPERATIONS+({},)}, {'configuration':{'bad':float('nan')}},
                        {'algebra_dependencies':{'../escape.antt':FIXTURES/'Guard.antt'}},
                        {'algebra_dependencies':{'Lib.antt':FIXTURES/'Guard.antt'}}):
            with self.subTest(options=options),self.assertRaises(Unsupported):self.adapter(**options)
        with self.assertRaises(Unsupported):self.generate(self.artifacts/'json-selected',{'Reifier':'arbitrary.module'})
        invalid=self.artifacts/'Invalid.antt';invalid.write_bytes(b'\xff')
        with self.assertRaises(Unsupported):self.adapter(algebra_source=invalid)
        changed=copy.deepcopy(self.ir);changed['semantics']='unknown'
        with self.assertRaises(IRError):Reify(changed,'c++23-dev',self.function_id,self.contracts)
        with self.assertRaises(Unsupported):self.adapter().validate(changed)
        changed=copy.deepcopy(self.ir);changed['implementation']['fingerprint']='0'*64
        with self.assertRaises(Unsupported):self.adapter().validate(changed)
        destination=self.artifacts/'mutated'
        with self.assertRaisesRegex(Unsupported,'changed during generation'):self.generate(destination,self.adapter(Reifier=MutatingReify))
        self.assertFalse(destination.exists())
        with self.assertRaisesRegex(Unsupported,'cannot replace'):self.generate(self.artifacts/'replaced-claim',extra_claims=lambda *_:{'safety':'true'})
        with self.assertRaisesRegex(Unsupported,'cannot replace'):self.generate(self.artifacts/'false-completion',extra_claims=lambda *_:{'expected_outcomes':'true'})
        with self.assertRaises(BackendUnsupported):
            LifetimeStrategy(adapter=self.adapter()).generate(self.ir,'c++23-dev',self.function_id,self.contract,
                self.contracts,self.artifacts/'unsupported-executable',self.tools.rattle_root,self.tools.antt_root)
