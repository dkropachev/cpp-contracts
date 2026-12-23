"""Check the exact generated getter specification, including the frame lemma."""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest

from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime.getter_mir import generate
import test_getter_mir
import test_lifetime_components as components


class GetterProofTests(unittest.TestCase):
    check_project = components.LifetimeComponentTests.check_project

    def test_getter_and_wrong_field(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            group, read = test_getter_mir.capture(root)
            project = root / "project"
            manifest = generate(group, read, reviewed_digest=digest(group), directory=project,
                                rattle_root=components.RATTLE, antt_root=components.RATTLE.parent / "antt")
            self.check_project(project, manifest.source_contracts)
            spec = project / "specification/src/Lib.antt"
            original = spec.read_text()
            self.assertEqual(original.count("(cell (literal 24))"), 1)
            spec.write_text(original.replace("(cell (literal 24))", "(cell (literal 16))"))
            check = subprocess.run([components.ANTT, "check", "src"], cwd=project / "antt",
                                   env={**os.environ, "ANTT_CACHE_DIR": str(root / "negative-cache")},
                                   text=True, capture_output=True, timeout=120)
            self.assertEqual(check.returncode, 1)
            self.assertIn("TypeMismatch: in `source_contract`:", check.stdout + check.stderr)
