"""Checked Code dispatch equations; these are not C++ frame correspondence."""
from dataclasses import replace
import json
import os
from pathlib import Path
import subprocess
import unittest

from cpp_contracts.asynchronous.frame_code import FrameSlots
from cpp_contracts.asynchronous.frame_runtime import FrameLayout, FrameInstance, FrameRuntime
from cpp_contracts.lifetime.algebra import Unsupported, cell, code, lit, seq, serialize, write
import test_async_frame_code as frame_tests


def instance():
    slots = FrameSlots('clang:actual-source', 'clang:actual-source/frame', 11,16,17,7)
    return FrameInstance(slots,8,20,21,8,18,frozenset(range(8,12)) | frozenset(range(20,28)),
        seq(write(100,lit(73)),slots.suspend(1)), write(101,lit(1)),write(102,lit(1)))


def layout(frame):
    return FrameLayout(**{name:getattr(frame,name)for name in FrameLayout.__dataclass_fields__})


class LayoutTests(unittest.TestCase):
    def test_deferred_links_require_complete_same_observation_callbacks(self):
        frame=instance();reserved=layout(frame);runtime=FrameRuntime();runtime.reserve(reserved)
        resume=runtime.dispatch('resume',(lit(8),),40)
        with self.assertRaisesRegex(Unsupported,'uncompleted'):runtime.resolve(resume)
        with self.assertRaises(Unsupported):runtime.complete(layout(frame),continuation=frame.continuation,
            destruction=frame.destruction,release=frame.release)
        runtime.complete(reserved,continuation=frame.continuation,destruction=frame.destruction,release=frame.release)
        with self.assertRaises(Unsupported):runtime.complete(reserved,continuation=frame.continuation,
            destruction=frame.destruction,release=frame.release)
        self.assertEqual(runtime.resolve(resume),runtime.dispatch('resume',(lit(8),),40))
        with self.assertRaisesRegex(Unsupported,'another compiler observation'):FrameRuntime().resolve(resume)
        self.assertEqual(runtime.current(reserved,40),runtime.current(runtime.frames[0],40))

    def test_recursive_callback_is_refused_without_induction(self):
        frame=instance();reserved=layout(frame);runtime=FrameRuntime();runtime.reserve(reserved)
        resume=runtime.dispatch('resume',(lit(8),),40)
        runtime.complete(reserved,continuation=resume,destruction=frame.destruction,release=frame.release)
        with self.assertRaisesRegex(Unsupported,'induction'):runtime.resolve(resume)

    def test_registered_allocations_and_results_do_not_alias(self):
        frame=instance(); runtime=FrameRuntime(); runtime.register(frame)
        for address in frame.reserved_cells:
            with self.subTest(address=address),self.assertRaises(Unsupported):
                runtime.dispatch('done',(lit(8),),address)
        with self.assertRaises(Unsupported):runtime.register(frame)
        with self.assertRaises(Unsupported):runtime.register(replace(frame,slots=replace(frame.slots,node=frame.slots.node+'2')))
        for changes in ({'promise_alive':22},{'address':9},{'heap_flag':20},
                        {'object_cells':frozenset(range(8,12))}):
            with self.subTest(changes=changes),self.assertRaises(Unsupported):replace(frame,**changes)
        with self.assertRaises(Unsupported):runtime.current(replace(frame),40)


@unittest.skipUnless(Path('/usr/local/bin/antt').is_file() and Path('/usr/local/bin/antt-core').is_file(),
                     'accepted installed AnTT and both kernels required')
class RuntimeProofTests(unittest.TestCase):
    setUpClass=classmethod(frame_tests.FrameRuleTests.setUpClass.__func__)
    project=frame_tests.FrameRuleTests.project
    check=frame_tests.FrameRuleTests.check

    def source(self, *, wrong_resume=False):
        frame=instance(); runtime=FrameRuntime();runtime.register(frame)
        linked=FrameRuntime();reserved=layout(frame);linked.reserve(reserved)
        linked_resume=linked.dispatch('resume',(lit(8),),40)
        linked_destroy=linked.dispatch('destroy',(lit(8),),40)
        linked.complete(reserved,continuation=frame.continuation,destruction=frame.destruction,release=frame.release)
        rows=[]
        def claim(name,body,index,value,*,state=2,heap=1,promise=1):
            initial=seq(write(11,lit(1)),write(16,lit(state)),write(17,lit(1)),
                        write(18,lit(heap)),write(21,lit(promise)))
            term=serialize(seq(initial,body))
            rows.append(f'pub {name} : (inputs : ℕ → ℕ) → (run {term} inputs (λ index. 0)) {index} ≡ {value}\n'
                        f'{name} inputs = grind only\n')
        claim('resume_retains_source_callback',runtime.dispatch('resume',(lit(8),),40),100,74 if wrong_resume else 73)
        claim('resume_uses_callback_pc',runtime.dispatch('resume',(lit(8),),40),17,1)
        claim('unknown_pointer_refused',runtime.dispatch('resume',(lit(800),),40),0,4)
        claim('destroy_retains_object_cleanup',runtime.dispatch('destroy',(lit(8),),40),101,1)
        claim('destroy_retains_release',runtime.dispatch('destroy',(lit(8),),40),102,1)
        claim('destroy_releases_storage',runtime.dispatch('destroy',(lit(8),),40),11,0)
        claim('second_destroy_refused',seq(runtime.dispatch('destroy',(lit(8),),40),runtime.dispatch('destroy',(lit(8),),40)),0,4)
        claim('done_at_final',runtime.dispatch('done',(lit(8),),40),40,1,state=4)
        claim('done_at_nonfinal',runtime.dispatch('done',(lit(8),),40),40,0)
        claim('done_while_running_refused',runtime.dispatch('done',(lit(8),),40),0,4,state=3)
        claim('promise_to_frame',runtime.dispatch('promise',(lit(20),lit(8),lit(1)),40),40,8)
        claim('frame_to_promise',runtime.dispatch('promise',(lit(8),lit(8),lit(0)),40),40,20)
        claim('wrong_alignment_refused',runtime.dispatch('promise',(lit(20),lit(4),lit(1)),40),0,4)
        claim('dead_promise_refused',runtime.dispatch('promise',(lit(20),lit(8),lit(1)),40),0,4,promise=0)
        claim('heap_free_returns_address',runtime.dispatch('allocation-address',(lit(8),),40),40,8)
        claim('elided_free_returns_null',runtime.dispatch('allocation-address',(lit(8),),40),40,0,heap=0)
        claim('current_frame',runtime.current(frame,40),40,8)
        claim('linked_resume_retains_actual_callback',linked.resolve(linked_resume),100,73)
        claim('linked_destroy_retains_actual_cleanup',linked.resolve(linked_destroy),101,1)
        claim('linked_destroy_retains_actual_release',linked.resolve(linked_destroy),102,1)
        return ('from Prim.Native.Nat use ℕ\nfrom std.Path use ◌≡◌\n'
                'from cpp_contracts_checked.Lifetime use '+', '.join(('run','literal','input','cell','sequence','write','require','branch','equal','both','select','frame_resume','frame_suspend','frame_destroy','cleanup','frame_done'))+'\n\n'+'\n'.join(rows)),[row.split()[1] for row in rows]

    def test_dispatch_effects_and_guards_are_checked_by_both_kernels(self):
        root,proof=self.project('dispatch-positive');text,roots=self.source()
        (proof/'src/Lib.antt').write_text(text)
        checked=self.check(root,proof);self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)
        for index,name in enumerate(roots):
            checked=subprocess.run(['/usr/local/bin/antt-core','--kernel','both','--allow-native-ext','nat','--show',
                'frame_rules.'+name,str(root/'proof-cache')],cwd=proof,text=True,capture_output=True,timeout=120)
            (root/f'core-{index}.log').write_text(checked.stdout+checked.stderr)
            self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)
            self.assertIn('axioms: none',checked.stdout)
        (root/'scope.json').write_text(json.dumps({'roots':roots,'scope':'generic dispatch only; no source/global/MIR/progress result'}))

    def test_wrong_continuation_effect_is_refused(self):
        root,proof=self.project('dispatch-wrong-effect');text,_=self.source(wrong_resume=True)
        (proof/'src/Lib.antt').write_text(text)
        checked=self.check(root,proof);self.assertNotEqual(checked.returncode,0)
        self.assertIn('resume_retains_source_callback',checked.stdout+checked.stderr)


if __name__=='__main__':unittest.main()
