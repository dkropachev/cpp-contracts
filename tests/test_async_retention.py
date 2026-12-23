"""Checked generic retained-object cleanup; no C++/MIR theorem is implied."""
import json
import os
from pathlib import Path
import subprocess
import unittest

from cpp_contracts.asynchronous.continuation import RetainedObject,SourceContinuation
from cpp_contracts.asynchronous.frame_runtime import FrameRuntime,FrameInstance
from cpp_contracts.lifetime.algebra import Unsupported,block,both,cell,code,equal,expr,lit,seq,serialize,write
from test_async_frame_runtime import instance,layout
import test_async_frame_code as frame_tests


class CompletedFrameStoreTests(unittest.TestCase):
    def test_completed_store_retains_reserved_objects_and_rejects_result_aliases(self):
        original=layout(instance());runtime=FrameRuntime();runtime.reserve(original)
        with self.assertRaises(Unsupported):
            runtime.complete(original,continuation=code('skip'),destruction=code('skip'),release=code('skip'),
                             object_cells=frozenset({200}))
        completed=runtime.complete(original,continuation=code('skip'),destruction=code('skip'),release=code('skip'),
                                   object_cells=original.object_cells|frozenset(range(200,204)))
        self.assertIs(type(completed),FrameInstance)
        for address in range(200,204):
            with self.assertRaises(Unsupported):runtime.result_cell(address)
        with self.assertRaises(Unsupported):
            runtime.complete(original,continuation=code('skip'),destruction=code('skip'),release=code('skip'))


@unittest.skipUnless(Path('/usr/local/bin/antt').is_file()and Path('/usr/local/bin/antt-core').is_file(),
                     'actual installed proof tools required')
class RetainedCleanupProofs(unittest.TestCase):
    setUpClass=classmethod(frame_tests.FrameRuleTests.setUpClass.__func__)
    project=frame_tests.FrameRuleTests.project
    check=frame_tests.FrameRuleTests.check

    def declarations(self,*,omit_storage=False,reverse_order=True):
        destruction=seq(write(8,lit(4)),write(11,lit(0)),write(40,lit(1)))
        record=RetainedObject('clang:generic/record',8,True,destruction,{'generic':True})
        scalar=RetainedObject('clang:generic/scalar',12,False,write(40,lit(1)),{'generic':True})
        record_code=record.cleanup()if not omit_storage else code('branch',equal(cell(8),lit(2)),destruction,code('skip'))
        condition=both(equal(cell(8),lit(2)),equal(cell(11),lit(1)))
        scalar_condition=both(equal(cell(13),lit(1)),equal(cell(15),lit(1)))
        claims=[]
        def claim(name,program,index,expected):
            statement=f'(run {serialize(program)} inputs (put inputs 0 0)) {index} ≡ {expected}'
            claims.append((name,f'pub {name} : (inputs : ℕ → ℕ) → {statement}\n{name} inputs = grind only\n'))
        for name,program,index,expected in(
            ('retained_record_effect',record_code,40,expr('select',condition,lit(1),cell(40))),
            ('retained_scalar_effect',scalar.cleanup(),40,expr('select',scalar_condition,lit(1),cell(40))),
            ('retained_record_end_state',record_code,8,expr('select',condition,lit(4),cell(8))),
            ('retained_record_end_storage',record_code,11,expr('select',condition,lit(0),cell(11)))):
            claim(name,program,index,'eval '+serialize(expected)+' inputs (put inputs 0 0)')
        claim('retained_cleanup_once',seq(record_code,record_code),40,
              '(run '+serialize(record_code)+' inputs (put inputs 0 0)) 40')
        outer=RetainedObject('clang:generic/outer',8,True,write(40,lit(9)),{'generic':True})
        inner=RetainedObject('clang:generic/inner',12,True,write(40,lit(3)),{'generic':True})
        ordered=SourceContinuation.cleanup([outer,inner]if reverse_order else[inner,outer])
        claim('retained_reverse_construction_order',seq(block(8,value=2),block(12,value=2),ordered),40,'9')
        header='from Prim.Native.Nat use ℕ\nfrom std.Path use ◌≡◌\nfrom cpp_contracts_checked.Lifetime use run, eval, put, sequence, write, branch, cleanup, literal, cell, equal, both, select, skip\n'
        return header+'\n'.join(text for _,text in claims),[name for name,_ in claims]

    def test_all_natural_object_states_and_completed_cleanup_are_both_kernel_checked(self):
        root,proof=self.project('retained-positive');text,roots=self.declarations()
        (proof/'src/Lib.antt').write_text(text);checked=self.check(root,proof)
        self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)
        for index,name in enumerate(roots):
            checked=subprocess.run(['/usr/local/bin/antt-core','--kernel','both','--allow-native-ext','nat','--show',
                'frame_rules.'+name,str(root/'proof-cache')],cwd=proof,text=True,capture_output=True,timeout=120)
            (root/f'core-{index}.log').write_text(checked.stdout+checked.stderr)
            self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr);self.assertIn('axioms: none',checked.stdout)
        (root/'scope.json').write_text(json.dumps({'roots':roots,'domain':'all natural-valued store inputs',
            'scope':'generic Code cleanup equations only; source factory/compiler and MIR not established'},indent=2))

    def test_missing_storage_guard_is_refused(self):
        root,proof=self.project('retained-missing-storage');text,_=self.declarations(omit_storage=True)
        (proof/'src/Lib.antt').write_text(text);checked=self.check(root,proof)
        self.assertNotEqual(checked.returncode,0);self.assertIn('retained_record_effect',checked.stdout+checked.stderr)

    def test_reversing_actual_cleanup_order_is_refused(self):
        root,proof=self.project('retained-wrong-order');text,_=self.declarations(reverse_order=False)
        (proof/'src/Lib.antt').write_text(text);checked=self.check(root,proof)
        self.assertNotEqual(checked.returncode,0);self.assertIn('retained_reverse_construction_order',checked.stdout+checked.stderr)


if __name__=='__main__':unittest.main()
