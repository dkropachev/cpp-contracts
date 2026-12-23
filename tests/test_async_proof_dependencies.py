"""HOST-only decorator checks; no source fixture or proof process is run."""
import os
from pathlib import Path
import runpy
import subprocess
import unittest
from unittest.mock import patch


class ProofDependencyTests(unittest.TestCase):
    def test_nested_source_class_requires_clang_elaborator_and_kernel(self):
        original = Path.is_file
        source = Path(__file__).with_name('test_async_temporary_binding.py')
        for clang, elaborator, kernel in ((False, True, True), (True, False, True),
                                          (True, True, False), (True, True, True)):
            def is_file(path):
                if str(path) == '/usr/local/bin/antt':
                    return elaborator
                if str(path) == '/usr/local/bin/antt-core':
                    return kernel
                return original(path)

            with self.subTest(clang=clang, elaborator=elaborator, kernel=kernel), patch.dict(
                    os.environ, {'LIBCLANG_LIBRARY': 'configured' if clang else ''}), patch.object(
                    Path, 'is_file', is_file), patch.object(subprocess, 'Popen',
                    side_effect=AssertionError('dependency guard dispatched a tool')):
                module = runpy.run_path(str(source))
                test_class = module['NestedMaterializationSourceTests']
                self.assertEqual(bool(getattr(test_class, '__unittest_skip__', False)),
                                 not (clang and elaborator and kernel))


if __name__ == '__main__':
    unittest.main()
