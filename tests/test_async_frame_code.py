"""Real kernel checks of generic frame Code operations, not source correspondence."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.asynchronous.frame_code import FrameSlots
from cpp_contracts.lifetime.algebra import Unsupported, code

PACKAGE=Path(__file__).resolve().parents[1]/'cpp_contracts'
ROOTS=('retained_suspended','retained_final','destroyed_resume_refused','final_resume_refused',
       'resume_changes_lifecycle','suspend_false_resumes','suspend_throw_resumes_and_rethrows',
       'active_scope_destroys','suspend_true_retains','suspend_void_retains','done_at_final_suspend',
       'done_at_body_suspend','done_while_running_refused','false_cannot_resume_destroyed','destroyed_destroy_refused',
       'step_retains_suspended_pc','step_advances_unchanged_running_pc','step_retains_reentered_pc',
       'false_resumes_same_continuation','false_cannot_resume_later_continuation',
       'true_leaves_published_frame_untouched','throw_cannot_resume_later_continuation')


class FrameSlotTests(unittest.TestCase):
    def test_invalid_aliasing_and_control_cell_layouts_are_rejected(self):
        for storage,state,pc in [(0,9,10),(8,8,10),(8,9,9),(True,9,10)]:
            with self.subTest(storage=storage,state=state,pc=pc),self.assertRaises(Unsupported):
                FrameSlots('clang:source','clang:source/frame',storage,state,pc,7)
        slots=FrameSlots('clang:source','clang:source/frame',8,9,10,7)
        for continuation in [-1,7,True]:
            with self.assertRaises(Unsupported):slots.suspend(continuation)
        with self.assertRaises(Unsupported):slots.await_suspend(code('skip'),result_cell=9)
        for continuation in [-1,8,True]:
            with self.assertRaises(Unsupported):slots.await_suspend(code('skip'),continuation=continuation)


@unittest.skipUnless(Path('/usr/local/bin/antt').is_file() and Path('/usr/local/bin/antt-core').is_file(),
                     'accepted installed AnTT and both kernels required')
class FrameRuleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained=os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            cls.artifacts=Path(retained).resolve();cls.artifacts.mkdir(parents=True,exist_ok=False)
        else:
            cls.temporary=tempfile.TemporaryDirectory();cls.addClassCleanup(cls.temporary.cleanup)
            cls.artifacts=Path(cls.temporary.name)

    def project(self,name):
        root=self.artifacts/name
        model=root/'model';(model/'src').mkdir(parents=True)
        mounts={'std':'/opt/rattle/antt/lib','native':'/opt/rattle/antt/lib/native'}
        (model/'antt-project.json').write_text(json.dumps({'name':'cpp_contracts_checked','mounts':mounts,'native-extensions':['nat']}))
        shutil.copyfile(PACKAGE/'lifetime/Lifetime.antt',model/'src/ScalarLifetime.antt')
        shutil.copyfile(PACKAGE/'asynchronous/FrameLifetime.antt',model/'src/Lifetime.antt')
        (model/'src/Lib.antt').write_text('pub mod ScalarLifetime\npub mod Lifetime\n')
        proof=root/'proof';(proof/'src').mkdir(parents=True)
        (proof/'antt-project.json').write_text(json.dumps({'name':'frame_rules','mounts':{**mounts,'cpp_contracts_checked':'../model'},'native-extensions':['nat']}))
        shutil.copyfile(PACKAGE/'asynchronous/FrameRules.antt',proof/'src/Lib.antt')
        return root,proof

    def check(self,root,proof):
        process=subprocess.run(['/usr/local/bin/antt','check','src'],cwd=proof,text=True,capture_output=True,timeout=120,
            env={**os.environ,'ANTT_CACHE_DIR':str(root/'proof-cache')})
        (root/'antt.log').write_text(process.stdout+process.stderr)
        return process

    def test_generic_frame_operations_are_checked_by_both_kernels(self):
        root,proof=self.project('positive')
        checked=self.check(root,proof);self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)
        for index,name in enumerate(ROOTS):
            checked=subprocess.run(['/usr/local/bin/antt-core','--kernel','both','--allow-native-ext','nat','--show',
                'frame_rules.'+name,str(root/'proof-cache')],cwd=proof,text=True,capture_output=True,timeout=120)
            (root/f'core-{index}.log').write_text(checked.stdout+checked.stderr)
            self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)
            self.assertIn('axioms: none',checked.stdout)
        (root/'scope.json').write_text(json.dumps({'roots':ROOTS,'scope':'generic Code semantics; no source-frame/global/MIR/progress result'}))

    def test_skipping_all_cleanup_is_refused(self):
        root,proof=self.project('bad-cleanup')
        path=root/'model/src/Lifetime.antt';text=path.read_text()
        start=text.index('frame_scope_cleanup state destruction =')
        end=text.index('\nabbrev pub frame_destroy',start)
        path.write_text(text[:start]+'frame_scope_cleanup state destruction = skip\n'+text[end:])
        checked=self.check(root,proof)
        self.assertNotEqual(checked.returncode,0)
        self.assertIn('active_scope_destroys',checked.stdout+checked.stderr)

    def test_overwriting_a_suspended_or_reentered_pc_is_refused(self):
        root,proof=self.project('bad-step-pc')
        path=root/'model/src/Lifetime.antt';text=path.read_text()
        start=text.index('frame_step state pc current next body =')
        end=text.index('\nabbrev pub frame_suspend',start)
        path.write_text(text[:start]+'''frame_step state pc current next body =
  branch (both (equal (cell (literal state)) (literal 3))
               (equal (cell (literal pc)) (literal current)))
    (sequence body (write (literal pc) (literal next))) skip
'''+text[end:])
        checked=self.check(root,proof)
        self.assertNotEqual(checked.returncode,0)
        self.assertIn('step_retains_suspended_pc',checked.stdout+checked.stderr)

    def test_discarding_the_await_continuation_binding_is_refused(self):
        root,proof=self.project('bad-await-continuation')
        path=root/'model/src/Lifetime.antt';text=path.read_text()
        guard='(equal (cell (literal pc)) (literal continuation))'
        self.assertEqual(text.count(guard),2)
        path.write_text(text.replace(guard,'(literal 1)'))
        checked=self.check(root,proof)
        self.assertNotEqual(checked.returncode,0)
        self.assertIn('false_cannot_resume_later_continuation',checked.stdout+checked.stderr)


if __name__=='__main__':unittest.main()
