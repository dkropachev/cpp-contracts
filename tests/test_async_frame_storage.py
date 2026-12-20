"""Universal generic allocation Code checks; not source-frame correspondence."""
import json
import os
from pathlib import Path
import subprocess
import unittest

from cpp_contracts.lifetime.algebra import code,expr,lit,seq,serialize,write
from test_async_frame_runtime import instance,layout
import test_async_frame_code as frame_tests


@unittest.skipUnless(Path('/usr/local/bin/antt').is_file()and Path('/usr/local/bin/antt-core').is_file(),
                     'accepted installed AnTT and both kernels required')
class FrameStorageProofs(unittest.TestCase):
    setUpClass=classmethod(frame_tests.FrameRuleTests.setUpClass.__func__)
    project=frame_tests.FrameRuleTests.project
    check=frame_tests.FrameRuleTests.check

    def source(self,*,wrong_elision=False,wrong_release=False):
        frame=layout(instance());elided=expr('input',0);failure=expr('input',1)
        program=frame.allocate_default(elided=lit(0)if wrong_elision else elided,
            failure=failure,bad_alloc_tag=7)
        select=lambda a,b:expr('select',elided,lit(a),expr('select',failure,lit(b),lit(a)))
        success=select(1,0)
        expected={0:select(0,2),1:lit(0),2:lit(0),3:select(0,7),8:lit(0),9:success,
                  10:success,11:success,16:success,17:lit(0),
                  18:expr('select',elided,lit(0),expr('select',failure,lit(0),lit(1))),30:lit(0)}
        roots=[];declarations=[]
        def claim(name,body,index,value):
            roots.append(name)
            declarations.append(f'pub {name} : (inputs : ℕ → ℕ) → (run {serialize(body)} inputs (λ index. 0)) {index} ≡ eval {serialize(value)} inputs (λ index. 0)\n{name} inputs = grind only\n')
        for index,value in expected.items():claim('default_allocation_cell_'+str(index),program,index,value)
        release=write(frame.address+1,lit(0))if wrong_release else frame.release_default()
        for index in (frame.address+1,frame.address+3):
            claim('default_release_cell_'+str(index),seq(program,release),index,lit(0))
        text=('from Prim.Native.Nat use ℕ\nfrom std.Path use ◌≡◌\n'
            'from cpp_contracts_checked.Lifetime use run, eval, literal, input, sequence, write, branch, finish, select\n\n'
            +'\n'.join(declarations))
        return text,roots,program

    def test_all_natural_allocation_choices_and_release_are_both_kernel_checked(self):
        root,proof=self.project('default-storage-positive');text,roots,program=self.source()
        (proof/'src/Lib.antt').write_text(text)
        checked=self.check(root,proof);self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr)
        for index,name in enumerate(roots):
            checked=subprocess.run(['/usr/local/bin/antt-core','--kernel','both','--allow-native-ext','nat','--show',
                'frame_rules.'+name,str(root/'proof-cache')],cwd=proof,text=True,capture_output=True,timeout=120)
            (root/f'core-{index}.log').write_text(checked.stdout+checked.stderr)
            self.assertEqual(checked.returncode,0,checked.stdout+checked.stderr);self.assertIn('axioms: none',checked.stdout)
        (root/'scope.json').write_text(json.dumps({'roots':roots,'program':program,
            'domain':'all natural-valued inputs, no source-parameter restrictions',
            'scope':'generic default allocation/storage Code only; source elision eligibility, frame/body interpretation and independent correspondence pending'},indent=2))

    def test_omitting_a_permitted_allocation_choice_is_refused(self):
        root,proof=self.project('default-storage-wrong-elision');text,_,_=self.source(wrong_elision=True)
        (proof/'src/Lib.antt').write_text(text);checked=self.check(root,proof)
        self.assertNotEqual(checked.returncode,0);self.assertIn('default_allocation_cell_0',checked.stdout+checked.stderr)

    def test_missing_storage_release_is_refused(self):
        root,proof=self.project('default-storage-wrong-release');text,_,_=self.source(wrong_release=True)
        (proof/'src/Lib.antt').write_text(text);checked=self.check(root,proof)
        self.assertNotEqual(checked.returncode,0);self.assertIn('default_release_cell_11',checked.stdout+checked.stderr)


if __name__=='__main__':unittest.main()
