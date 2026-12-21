"""Actual selected standard-library bodies exercise generic record rules."""
import copy
import json
import itertools
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory import (SourceContext, canonical_identity,
    function_cursors, selected_definition_cursors)
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.schema import IRError, walk_nodes
from cpp_contracts.lifetime import execute
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.components import generate_component
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.schema import validate
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification import ProofTools
from cpp_contracts.verification.check import source_inputs
from test_lifetime_components import (prepare_source, LifetimeComponentTests,
    ANTT, CORE, RATTLE)


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), 'actual AnTT and both kernels required')
class SelectedTrivialTests(unittest.TestCase):
    check_project = LifetimeComponentTests.check_project

    def test_actual_selected_handle_body_uses_generic_record_language_rules(self):
        self.check_selected_case()

    def test_multiple_selected_specializations_have_exact_mangled_native_parent(self):
        self.check_selected_case(source_text='#include <coroutine>\nunsigned standard_handle(unsigned input) {\n    auto typed = std::coroutine_handle<unsigned>::from_address(nullptr);\n    std::coroutine_handle<> erased = typed;\n    if (typed) return 0u;\n    if (erased) return 0u;\n    return input == input ? 1u : 0u;\n}\n',expected_choices=2)

    def check_selected_case(self, source_text=None, expected_choices=1):
        retained = os.environ.get('CPP_CONTRACTS_TRAIT_ARTIFACTS')
        if retained:
            artifacts = Path(retained) / self._testMethodName
            artifacts.mkdir(parents=True, exist_ok=False)
        else:
            temporary = tempfile.TemporaryDirectory();self.addCleanup(temporary.cleanup)
            artifacts = Path(temporary.name)
        fixture=Path(__file__).parent/'fixtures/lifetime-trivial'
        if source_text is not None:
            fixture=artifacts/'fixture';(fixture/'src').mkdir(parents=True)
            (fixture/'src/cases.cc').write_text(source_text)
        inputs,options=prepare_source(artifacts/'source',
            fixtures=fixture,
            postconditions={'standard_handle':'result == 1'})
        root=inputs[0];clang=IRClang();source=SourceContext(root,('src',))
        wanted=set();seen=set()
        callable_kinds={'FunctionDecl','FunctionTemplate','CXXMethod','CXXConstructor','CXXDestructor','CXXConversion'}
        with clang.parse(root/'src/cases.cc',['-std=c++23']) as tu:
            pending=[cursor for cursor,_ in function_cursors(clang,tu,source)]
            while pending:
                node=pending.pop();target=clang.getCursorReferenced(node)
                if clang.kind(target) in callable_kinds and not clang.CXXMethod_isDefaulted(target):
                    identity=canonical_identity(clang,target,source)[0]
                    if identity not in seen:
                        seen.add(identity)
                        extent=source.extent(clang,target)
                        if extent['begin']['file']!='src/cases.cc':
                            wanted.add(identity)
                            pending.extend(cursor for cursor,_ in selected_definition_cursors(
                                clang,tu,source,tuple(sorted(wanted))))
                pending.extend(clang.children(node))
        selected=tuple(sorted(wanted))
        (artifacts/'selected.json').write_text(json.dumps(selected,indent=2))
        ir,contracts,joined=source_inputs(*inputs,extension=LifetimeStrategy.extension,
            selected_definitions=selected,**options)
        (artifacts/'ir.json').write_text(json.dumps(ir,indent=2))
        profile=ir['profiles'][0];function=profile['functions'][0]
        self.assertEqual(function['closure_status'],'extracted',function)
        self.assertTrue(profile['supporting_definitions'])
        self.assertTrue(all(f['closure_status']=='extracted' for f in profile['supporting_definitions']),
                        profile['supporting_definitions'])
        model=Reify(ir,'c++23-dev',function['id'],contracts)
        emitter=Emit(ir,'c++23-dev',function['id'],contracts)
        self.assertEqual(model.origins,emitter.origins)
        self.assertEqual(model.inputs,emitter.inputs)
        self.assertEqual(model.next_address,emitter.address)
        choices=[item for item in model.inputs if item['kind']=='optional-nrvo-elision']
        self.assertEqual(len(choices),expected_choices,model.inputs)
        project=artifacts/'component';tools=ProofTools(RATTLE,ANTT,CORE,Path('/usr/local/bin/bazel'),timeout=120)
        _,theorems=generate_component(ir,'c++23-dev',function['id'],joined['c++23-dev',function['id']],
            contracts,project,tools.antt_root,
            outcome_cases=[{'choices':list(vector),'kind':'normal','value':1} for vector in itertools.product((0,1),repeat=expected_choices)])
        self.check_project(project,theorems)
        for policy in ('copy','elide'):
            self.assertEqual(execute(ir,'c++23-dev',function['id'],[19],nrvo=policy)['outcome'],
                             {'kind':'normal','value':1})
        (project/'independent.rt').write_text(emitter.render())
        changed=copy.deepcopy(ir)
        record=next(n['variable']['type'] for n in walk_nodes(changed['profiles'][0]['functions'][0]['body'])
                    if n['op']=='construct')
        self.assertEqual(record['trivial_destruction']['binding']['kind'],'canonical-method-parent')
        record['trivial_destruction']['record_usr']='wrong-specialization'
        with self.assertRaises(IRError):validate(changed)


class TraitArtifactTests(unittest.TestCase):
    def test_retained_cases_use_distinct_fresh_directories(self):
        with tempfile.TemporaryDirectory() as directory:
            paths = []
            def stop_before_source(root, **options):
                paths.append(root)
                raise RuntimeError('stop before source preparation')
            with patch.dict(os.environ, {'CPP_CONTRACTS_TRAIT_ARTIFACTS': directory}), \
                    patch('test_lifetime_traits.prepare_source', side_effect=stop_before_source):
                for name in ('test_actual_selected_handle_body_uses_generic_record_language_rules',
                             'test_multiple_selected_specializations_have_exact_mangled_native_parent'):
                    case = SelectedTrivialTests(name)
                    with self.assertRaisesRegex(RuntimeError, 'stop before source preparation'):
                        case.check_selected_case()
            self.assertEqual(len(set(paths)), 2)
            self.assertTrue(all(path.parent.is_dir() for path in paths))
            self.assertEqual({path.parent.name for path in paths}, {
                'test_actual_selected_handle_body_uses_generic_record_language_rules',
                'test_multiple_selected_specializations_have_exact_mangled_native_parent'})
