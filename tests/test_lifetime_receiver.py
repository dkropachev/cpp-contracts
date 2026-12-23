"""Actual receiver aliases and compiler-owned implicit member parameters."""
import json
import itertools
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory import SourceContext, canonical_identity, function_cursors, selected_definition_cursors, inventory
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.extract import Unsupported
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import execute
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.components import generate_component
from cpp_contracts.lifetime.lower import LifetimeLowerer
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification.check import source_inputs
import test_lifetime_components as component_tests
from test_lifetime_components import prepare_source, ANTT, CORE


SOURCE = '''#include <coroutine>
struct Receiver {
    unsigned value;
    explicit Receiver(unsigned input) : value(input) {}
    ~Receiver() {}
    unsigned read() { return (*this).value; }
    unsigned indirect(Receiver* other) { return (*other).value; }
};
unsigned receiver(unsigned input) { Receiver owner(input); return owner.read(); }
unsigned selected_copy(unsigned input) {
    auto first = std::coroutine_handle<unsigned>::from_address(nullptr);
    auto second = first;
    void* address = second.address();
    return address == nullptr ? input : 0u;
}
'''


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), 'actual AnTT and both kernels required')
class ReceiverTests(unittest.TestCase):
    check_project = component_tests.LifetimeComponentTests.check_project

    @classmethod
    def setUpClass(cls):
        retained = os.environ.get('CPP_CONTRACTS_RECEIVER_ARTIFACTS')
        if retained:
            cls.artifacts = Path(retained);cls.artifacts.mkdir(parents=True, exist_ok=False)
        else:
            temporary = tempfile.TemporaryDirectory();cls.addClassCleanup(temporary.cleanup)
            cls.artifacts = Path(temporary.name)
        fixture = cls.artifacts/'fixture';(fixture/'src').mkdir(parents=True)
        (fixture/'src/cases.cc').write_text(SOURCE)
        cls.inputs, cls.options = prepare_source(cls.artifacts/'source', fixtures=fixture,
            postconditions={'receiver':'result == input', 'selected_copy':'result == input'})
        cls.inventory = inventory(*cls.inputs, **cls.options)
        c = IRClang();source = SourceContext(cls.inputs[0], ('src',));wanted = set()
        with c.parse(cls.inputs[0]/'src/cases.cc', ['-std=c++23']) as tu:
            pending = [node for node,_ in function_cursors(c,tu,source)]
            while pending:
                node = pending.pop();target = c.getCursorReferenced(node)
                if c.kind(target) in {'FunctionDecl','CXXMethod','CXXConstructor','CXXConversion','CXXDestructor'}:
                    identity = canonical_identity(c,target,source)[0]
                    if source.extent(c,target)['begin']['file'] != 'src/cases.cc' and identity not in wanted:
                        wanted.add(identity)
                        pending.extend(cursor for cursor,_ in selected_definition_cursors(c,tu,source,tuple(sorted(wanted))))
                pending.extend(c.children(node))
        cls.selected = tuple(sorted(wanted))
        cls.ir,cls.contracts,cls.joined = source_inputs(*cls.inputs, extension=LifetimeStrategy.extension,
            selected_definitions=cls.selected, **cls.options)
        (cls.artifacts/'ir.json').write_text(json.dumps(cls.ir,indent=2))
        cls.functions = {f['qualified_name'].split('::')[-1]:f for f in cls.ir['profiles'][0]['functions']}

    def test_real_receiver_and_implicit_copy_have_checked_exact_outcomes(self):
        for name in ('receiver','selected_copy'):
            function = self.functions[name]
            self.assertEqual(function['closure_status'],'extracted',function)
            model = Reify(self.ir,'c++23-dev',function['id'],self.contracts)
            emitter = Emit(self.ir,'c++23-dev',function['id'],self.contracts)
            self.assertEqual(model.origins,emitter.origins)
            self.assertEqual(model.inputs,emitter.inputs)
            choice_count = sum(item['kind']!='source-parameter' for item in model.inputs)
            cases = [{'choices':list(vector),'kind':'normal','value':{'entry':'input'}}
                     for vector in itertools.product((0,1),repeat=choice_count)]
            project = self.artifacts/name
            _,theorems = generate_component(self.ir,'c++23-dev',function['id'],self.joined['c++23-dev',function['id']],
                self.contracts,project,Path('/opt/rattle/antt'),outcome_cases=cases)
            self.check_project(project,theorems)
            for value in (0,19,4294967295):
                for policy in ('copy','elide'):
                    self.assertEqual(execute(self.ir,'c++23-dev',function['id'],[value],nrvo=policy)['outcome'],
                                     {'kind':'normal','value':value})
            (project/'independent.rt').write_text(emitter.render())
        copies = [f for f in self.ir['profiles'][0]['supporting_definitions'] if f['body'] and
                  any(n['op']=='defaulted-body' and n['declaration']['rule']=='defaulted-scalar-copy' for n in walk_nodes(f['body']))]
        self.assertEqual(len(copies),1)
        self.assertEqual(len(copies[0]['parameters']),2)
        self.assertEqual(copies[0]['parameters'][1]['name'],'')
        self.assertEqual(self.functions['indirect']['closure_status'],'unsupported')

    def test_actual_argument_formals_and_receiver_type_fail_closed(self):
        c = IRClang();source = SourceContext(self.inputs[0],('src',))
        with c.parse(self.inputs[0]/'src/cases.cc',['-std=c++23']) as tu:
            entries = {entry['id']:entry for entry in self.inventory['profiles'][0]['functions']}
            functions = [(node,entries[canonical_identity(c,node,source)[0]])
                         for node,_ in function_cursors(c,tu,source)]
            current,entry = next((node,entry) for node,entry in functions if entry['qualified_name']=='Receiver::read')
            lowerer = LifetimeLowerer(c,tu,source,entry)
            lowerer.lower(current)
            pending = c.children(current);this = None;other = None
            while pending:
                node = pending.pop()
                if c.kind(node)=='CXXThisExpr':this = node
                pending.extend(c.children(node))
            self.assertIsNotNone(this)
            lowerer.record_value(this)
            receiver = lowerer.self_variable
            lowerer.self_variable = {**receiver,'type':{'referent':{**receiver['type']['referent'],'id':'wrong-record'}}}
            with self.assertRaisesRegex(Unsupported,'exact receiver record'):lowerer.record_value(this)
            lowerer.self_variable = None
            with self.assertRaisesRegex(Unsupported,'represented receiver'):lowerer.record_value(this)
            lowerer.self_variable = receiver
            indirect = next(node for node,e in functions if e['qualified_name']=='Receiver::indirect')
            pending = c.children(indirect)
            while pending:
                node = pending.pop()
                if c.kind(node)=='UnaryOperator' and c.operator(node,'Unary')=='*':other = node
                pending.extend(c.children(node))
            with self.assertRaisesRegex(Unsupported,'explicit alias/lifetime rule'):lowerer.record_value(other)
            copies = [(node,e) for node,e in selected_definition_cursors(c,tu,source,self.selected)
                      if c.kind(node)=='CXXConstructor' and c.CXXConstructor_isCopyConstructor(node)]
            self.assertEqual(len(copies),1)
            target,_ = copies[0];children = c.children(target)
            self.assertFalse(any(c.kind(ch)=='ParmDecl' for ch in children))
            formals = lowerer.member_formals(target,children)
            self.assertEqual(len(formals),1)
            self.assertEqual(c.kind(formals[0]),'ParmDecl')
            self.assertEqual(c.string(c.getCursorUSR(formals[0])),'')
            foreign = c.Cursor_getArgument(next(node for node,e in functions if e['qualified_name']=='receiver'),0)
            for replacement in (foreign,target):
                with patch.object(c,'Cursor_getArgument',return_value=replacement):
                    with self.assertRaisesRegex(Unsupported,'actual owned declarations'):lowerer.member_formals(target,children)
            with patch.object(c,'Cursor_getNumArguments',return_value=2),patch.object(c,'Cursor_getArgument',return_value=formals[0]):
                with self.assertRaisesRegex(Unsupported,'distinct actual owned declarations'):lowerer.member_formals(target,children)
            with patch.object(c,'Cursor_getNumArguments',return_value=-1):
                with self.assertRaisesRegex(Unsupported,'unavailable'):lowerer.member_formals(target,children)
