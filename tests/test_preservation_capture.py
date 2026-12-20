"""Actual Clang capture regression: unrelated pseudo/dependent types need no layout."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from cpp_contracts.preservation.generate import AstModel, Unsupported

ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


class CaptureTests(unittest.TestCase):
    def test_bound_member_and_dependent_types_preserve_selected_scalar_capture(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "source"
            root.mkdir()
            shutil.copyfile(Path(__file__).parent / "fixtures/preservation/capture/context.cc", root / "context.cc")
            database = root / "compile_commands.json"
            database.write_text(json.dumps([{"directory": str(root), "file": "context.cc", "arguments": ["clang++", "-c", "context.cc"]}]))
            # Isolate the foreign parser so a bad native layout query fails the
            # regression rather than terminating the entire test runner.
            script = """import json,sys
from cpp_contracts.preservation.ast import capture
report=capture(*sys.argv[1:],selected_profiles=['c++23-dev'])
print(json.dumps(report))
"""
            process = subprocess.run([sys.executable, "-X", "faulthandler", "-c", script, str(root), str(database),
                str(ENVIRONMENT / "profiles.json"), str(ENVIRONMENT / "toolchain.lock.json")], capture_output=True, text=True, timeout=60)
            self.assertEqual(process.returncode, 0, process.stderr)
            report = json.loads(process.stdout)
            profile = report["profiles"][0]
            self.assertEqual(profile["status"], "inventoried")
            inventory = {f["qualified_name"]: f for f in report["inventory"]["profiles"][0]["functions"]}
            observations = {o["target_id"]: o for o in profile["observations"]}
            selected = observations[inventory["selected"]["id"]]
            self.assertEqual(selected["result_type"]["bytes"], 4)
            model = AstModel(selected)
            self.assertEqual(model.statement(model.body), "(compound (return_value (constant 16)))")
            for name in ("unrelated", "dependent"):
                observation = observations[inventory[name]["id"]]
                with self.assertRaises(Unsupported):
                    AstModel(observation)
                def nodes(node):
                    yield node
                    for child in node["children"]:
                        yield from nodes(child)
                unknown = [n["type"] for n in nodes(observation["tree"]) if n["type"]["clang_kind"] not in {3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,101}]
                self.assertTrue(unknown)
                self.assertTrue(all(type_["bytes"] is None for type_ in unknown))

    def test_independent_state_model_rejects_actual_nonvoid_fallthrough(self):
        from cpp_contracts.preservation.state import AstState
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            shutil.copyfile(Path(__file__).parent / "fixtures/preservation/capture/fallthrough.cc", root / "fallthrough.cc")
            database = root / "compile_commands.json"
            database.write_text(json.dumps([{"directory": str(root), "file": "fallthrough.cc", "arguments": ["clang++", "-c", "fallthrough.cc"]}]))
            script = """import json,sys
from cpp_contracts.preservation.ast import capture
print(json.dumps(capture(*sys.argv[1:],selected_profiles=['c++23-dev'])))
"""
            process = subprocess.run([sys.executable, "-X", "faulthandler", "-c", script, str(root), str(database),
                str(ENVIRONMENT / "profiles.json"), str(ENVIRONMENT / "toolchain.lock.json")], capture_output=True, text=True, timeout=60)
            self.assertEqual(process.returncode, 0, process.stderr)
            report = json.loads(process.stdout)
            self.assertEqual(report["profiles"][0]["status"], "inventoried")
            names = {f["id"]: f["qualified_name"] for f in report["inventory"]["profiles"][0]["functions"]}
            observations = {names[o["target_id"]]: o for o in report["profiles"][0]["observations"]}
            for name in ("direct_fallthrough", "conditional_fallthrough", "handler_fallthrough"):
                with self.subTest(name=name), self.assertRaisesRegex(Unsupported, "may fall through"):
                    AstState(observations[name])
            # Fully returned and throwing control are admitted under the same
            # original unsigned input domain, without adding a precondition.
            for name in ("completed", "thrown"):
                self.assertTrue(AstState(observations[name]).program)
